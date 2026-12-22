import Attain

/-! The algorithm of a narrow plan needs at most `r` columns in each request: a forward request
gives the next increment, and a backward request carries the new functions. It returns the
same frame as the algorithm that asks for every direction. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

namespace Narrow
variable {r m w : ℕ} {p : Plan r m w} (q : Narrow p) {n d : ℕ}

/-- Computed increments of one row, from forward replies `Y` and left directions `b`. -/
noncomputable def incr (d : ℕ) (Y : ℕ → Matrix (Fin n) (Fin r) ℝ) (b : ℕ → Fin n → ℝ) (a : Fin n)
    (j : Fin (m + 1)) : Fin r → ℝ :=
  fun s => Y j a s - √d * ∑ l ∈ Finset.range ((m + 1) * w), b l a * q.part j l s

/-- Next left direction. -/
noncomputable def leftStep (d : ℕ) (ω : Fin n → unitInterval) (Y : ℕ → Matrix (Fin n) (Fin r) ℝ)
    (k : ℕ) (b : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  if k < w then 0 else gs k b fun a => q.g k (ω a, q.incr d Y b a)

/-- Left directions from forward replies. -/
noncomputable def lefts (x : (Fin n → unitInterval) × Reply n d r) (k : ℕ) : Fin n → ℝ :=
  link (q.leftStep d x.1 x.2.1) k

/-- The backward reply for direction `k`. -/
def back (w : ℕ) (h : Reply n d r) (k : ℕ) : Fin d → ℝ := fun a =>
  if e : (k - w) % w < r then h.2 ((k - w) / w) a ⟨(k - w) % w, e⟩ else 0

/-- Right directions from backward replies. -/
noncomputable def right (w : ℕ) (h : Reply n d r) (k : ℕ) : Fin d → ℝ := Plan.rights w (back w h) k

lemma measurable_lefts (k : ℕ) :
    Measurable fun x : (Fin n → unitInterval) × Reply n d r => q.lefts x k := by
  refine measurable_link (F := fun x : (Fin n → unitInterval) × Reply n d r =>
    q.leftStep d x.1 x.2.1) (fun k => ?_) k
  unfold leftStep
  split_ifs
  · exact measurable_const
  refine measurable_gs k measurable_snd (measurable_pi_iff.2 fun a => ?_)
  refine (q.meas k).comp (((measurable_pi_apply a).comp
    (measurable_fst.comp measurable_fst)).prodMk ?_)
  refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun s => ?_
  unfold incr
  have e1 : Measurable fun x : ((Fin n → unitInterval) × Reply n d r) × (ℕ → Fin n → ℝ) =>
      x.1.2.1 j a s := measurable_entry ((measurable_pi_apply j.1).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))) a s
  refine e1.sub ((Finset.measurable_sum _ fun l _ => ?_).const_mul _)
  exact ((measurable_pi_apply a).comp ((measurable_pi_apply l).comp measurable_snd)).mul_const _

lemma measurable_right (k : ℕ) : Measurable fun h : Reply n d r => right w h k := by
  refine (Plan.measurable_rights w k).comp (measurable_pi_iff.2 fun k =>
    measurable_pi_iff.2 fun a => ?_)
  unfold back
  split_ifs
  · exact measurable_entry ((measurable_pi_apply _).comp measurable_snd) _ _
  · exact measurable_const

/-- The algorithm with `r` columns per request. -/
noncomputable def procedure (n : ℕ) (hr : r ≤ d) : Procedure (Fin n → unitInterval) n d r r where
  forward j x := fun a s => ∑ l ∈ Finset.range ((m + 1) * w), right w x.2 l a * q.part j l s
  backward j x := fun a i => q.lefts x ((j + 1) * w + i) a
  frame x := p.finish (right w x.2)
  forward_meas _ := measurable_matrix fun a _ => Finset.measurable_sum _ fun _ _ =>
    ((measurable_pi_apply a).comp ((measurable_right _).comp measurable_snd)).mul_const _
  backward_meas _ := measurable_matrix fun a _ =>
    (measurable_pi_apply a).comp (q.measurable_lefts _)
  frame_meas := p.measurable_finish fun k => (measurable_right k).comp measurable_snd
  orth _ := p.finish_orth hr _

lemma incr_congr {Y : ℕ → Matrix (Fin n) (Fin r) ℝ} {b b' : ℕ → Fin n → ℝ} {t : ℕ}
    (h : ∀ l < t * w, b l = b' l) (hw : 0 < w) (a : Fin n) (j : Fin (m + 1)) (hj : j.1 < t) :
    q.incr d Y b a j = q.incr d Y b' a j := by
  funext s
  unfold incr
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hp : q.part j l = 0
  · rw [hp, Pi.zero_apply, mul_zero, mul_zero]
  · rw [h l ((Nat.div_lt_iff_lt_mul hw).1 ((q.lower j l hp).trans_lt hj))]

lemma lefts_eq (hw : 0 < w) (x : (Fin n → unitInterval) × Reply n d r) (k : ℕ) :
    q.lefts x k = if k < w then 0 else gs k (q.lefts x)
      fun a => q.g k (x.1 a, q.incr d x.2.1 (q.lefts x) a) := by
  have h1 : ∀ l < k, chain (q.leftStep d x.1 x.2.1) k l = q.lefts x l :=
    fun l hl => chain_of_lt _ hl
  change (if k < w then 0 else gs k (chain (q.leftStep d x.1 x.2.1) k)
    fun a => q.g k (x.1 a, q.incr d x.2.1 (chain (q.leftStep d x.1 x.2.1) k) a)) = _
  split_ifs
  · rfl
  · rw [gs_congr h1]
    congr 1
    funext a
    exact q.dep k _ _ _ fun j hj => q.incr_congr
      (fun l hl => h1 l (hl.trans_le (Plan.block_le w k))) hw a j hj

/-- Directions that are not used stay zero. -/
lemma dirs_zero (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) {k : ℕ}
    (h : p.φ k = 0) : (p.dirs ω M k).1 = 0 := by
  rw [p.dirs_left]
  split_ifs
  · rfl
  · have : p.rows ω (fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) k = 0 := by
      funext a; unfold Plan.rows; rw [h]; rfl
    rw [this, gs, mulVec_zero]
    simp [nrm]

section replay
variable (hr : r ≤ d) (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ)

/-- The values of a function on the rows, from the increments. -/
lemma rows_eq (hw : 0 < w) {Y : ℕ → Matrix (Fin n) (Fin r) ℝ} {v : ℕ → Fin d → ℝ}
    {b : ℕ → Fin n → ℝ} {k : ℕ} (hY : ∀ j < k / w, ∀ a s, Y j a s =
      ∑ l ∈ Finset.range ((m + 1) * w), (M *ᵥ v l) a * q.part j l s) (a : Fin n) :
    p.rows ω (fun l => M *ᵥ v l - √d • b l) k a = q.g k (ω a, q.incr d Y b a) := by
  unfold Plan.rows
  rw [q.eq]
  refine q.dep k _ _ _ fun j hj => ?_
  funext s
  rw [Finset.sum_apply]
  unfold incr
  rw [hY j hj, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hp : q.part j l = 0
  · rw [hp, Pi.zero_apply]; ring
  · have h1 : l.1 < k / w * w :=
      (Nat.div_lt_iff_lt_mul hw).1 ((q.lower j l hp).trans_lt hj)
    simp only [trim, if_pos h1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The directions computed from the replies are those of the matrix. -/
lemma replies_dirs (hw : 0 < w) (k : ℕ) :
    (∀ x : Reply n d r, (∀ j < k / w, x.1 j = M * (q.procedure n hr).forward j
      (ω, (q.procedure n hr).replies ω M j)) → q.lefts (ω, x) k = (p.dirs ω M k).1) ∧
    (∀ x : Reply n d r, (∀ j < k / w, x.2 j = Mᵀ * (q.procedure n hr).backward j
      (ω, (q.procedure n hr).half ω M j)) → right w x k = (p.dirs ω M k).2) := by
  set P := q.procedure n hr with hP
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have mono : ∀ {l}, l < k → l / w ≤ k / w := fun h => Nat.div_le_div_right h.le
    have hL : ∀ x : Reply n d r, (∀ j < k / w, x.1 j = M * P.forward j
        (ω, P.replies ω M j)) → q.lefts (ω, x) k = (p.dirs ω M k).1 := by
      intro x hx
      rw [q.lefts_eq hw, p.dirs_left]
      split_ifs with hk
      · rfl
      have h1 : ∀ l < k, q.lefts (ω, x) l = (p.dirs ω M l).1 := fun l hl =>
        (ih l hl).1 x fun j hj => hx j (hj.trans_le (mono hl))
      rw [gs_congr h1]
      congr 1
      funext a
      rw [q.rows_eq ω M hw (Y := x.1) (v := fun l => (p.dirs ω M l).2)]
      · exact q.dep k _ _ _ fun j hj => q.incr_congr
          (fun l hl => h1 l (hl.trans_le (Plan.block_le w k))) hw a j hj
      · intro j hj a s
        rw [hx j hj, Matrix.mul_apply]
        have h2 : ∀ c, P.forward j (ω, P.replies ω M j) c s =
            ∑ l ∈ Finset.range ((m + 1) * w), (p.dirs ω M l).2 c * q.part j l s := by
          intro c
          change ∑ l ∈ Finset.range ((m + 1) * w),
            right w (P.replies ω M j) l c * q.part j l s = _
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hp : q.part j l = 0
          · rw [hp, Pi.zero_apply, mul_zero, mul_zero]
          · have h3 := q.lower j l hp
            have h4 : l < k := ((Nat.div_lt_iff_lt_mul hw).1 (h3.trans_lt hj)).trans_le
              (Plan.block_le w k)
            rw [(ih l h4).2 (P.replies ω M j) fun i hi => by
              rw [P.replies_snd, if_pos (hi.trans_le h3)]]
        simp only [h2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    refine ⟨hL, fun x hx => ?_⟩
    have h1 : ∀ l < k, right w x l = (p.dirs ω M l).2 := fun l hl =>
      (ih l hl).2 x fun j hj => hx j (hj.trans_le (mono hl))
    rw [p.dirs_right, ← gs_congr h1, right, Plan.rights_eq]
    congr 1
    split_ifs with hk
    · rfl
    have hk1 : w ≤ k := not_lt.1 hk
    have e1 : (k - w) / w = k / w - 1 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [Nat.add_sub_cancel_left, Nat.add_div_left t hw]
      rfl
    have e2 : (k - w) % w = k % w := (Nat.mod_eq_sub_mod hk1).symm
    have e3 : 0 < k / w := Nat.div_pos hk1 hw
    by_cases hs : (k - w) % w < r
    · have h2 : x.2 ((k - w) / w) = Mᵀ * P.backward (k / w - 1) (ω, P.half ω M (k / w - 1)) := by
        rw [e1]; exact hx _ (by omega)
      funext c
      rw [back, dif_pos hs, h2, Matrix.mul_apply, mulVec, dotProduct]
      rw [← hL (P.half ω M (k / w - 1)) fun j hj => P.half_fst ω M (by omega)]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      change q.lefts _ ((k / w - 1 + 1) * w + (k - w) % w) a = _
      rw [e2, Nat.sub_add_cancel e3, Nat.div_add_mod']
    · rw [dirs_zero ω M (q.small k (by omega)), mulVec_zero]
      funext c
      rw [back, dif_neg hs, Pi.zero_apply]

/-- Both algorithms return the same frame. -/
theorem output_eq : (q.procedure n hr).output m ω M = (p.procedure n hr).output m ω M := by
  rw [p.output_eq]
  refine p.finish_congr fun k hk => ?_
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  refine (q.replies_dirs hr ω M hw k).2 _ fun j hj => ?_
  rw [Procedure.replies_snd, if_pos]
  have : k / w < m + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  omega

end replay

end Narrow

end Access

#print axioms Access.Narrow.output_eq
