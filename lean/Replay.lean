import Plan

/-! The algorithm of a plan, run on a matrix, finds the directions of a simulated transcript. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

namespace Procedure
variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ} (P : Procedure Ω n d w r)

lemma replies_fst (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (i j : ℕ) : (P.replies ω X i).1 j =
    if j < i then X * P.forward j (ω, P.replies ω X j) else 0 := by
  induction i with
  | zero => simp [replies]
  | succ i ih =>
    change Function.update (P.replies ω X i).1 i (X * P.forward i (ω, P.replies ω X i)) j = _
    rcases eq_or_ne j i with rfl | h
    · simp
    · rw [Function.update_of_ne h, ih]
      have : j < i + 1 ↔ j < i := by omega
      simp only [this]

lemma replies_snd (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (i j : ℕ) : (P.replies ω X i).2 j =
    if j < i then Xᵀ * P.backward j (ω, P.half ω X j) else 0 := by
  induction i with
  | zero => simp [replies]
  | succ i ih =>
    change Function.update (P.replies ω X i).2 i (Xᵀ * P.backward i (ω, P.half ω X i)) j = _
    rcases eq_or_ne j i with rfl | h
    · simp
    · rw [Function.update_of_ne h, ih]
      have : j < i + 1 ↔ j < i := by omega
      simp only [this]

lemma half_fst (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) {i j : ℕ} (h : j ≤ i) :
    (P.half ω X i).1 j = X * P.forward j (ω, P.replies ω X j) := by
  change Function.update (P.replies ω X i).1 i (X * P.forward i (ω, P.replies ω X i)) j = _
  rcases eq_or_ne j i with rfl | h1
  · simp
  · rw [Function.update_of_ne h1, replies_fst, if_pos (by omega)]

end Procedure

namespace Plan
variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ}

lemma rows_congr (ω : Fin n → unitInterval) {g g' : ℕ → Fin n → ℝ} {k : ℕ}
    (h : ∀ l < k / w * w, g l = g' l) : p.rows ω g k = p.rows ω g' k := by
  funext a
  unfold rows
  congr 2
  funext l
  unfold trim
  split_ifs with h1
  · exact congrFun (h _ h1) a
  · rfl

/-- One step of the algorithm on the matrix `M`, for a left and a right direction. -/
noncomputable def pairStep (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ)
    (q : ℕ → (Fin n → ℝ) × (Fin d → ℝ)) : (Fin n → ℝ) × (Fin d → ℝ) :=
  let b := if k < w then 0 else
    gs k (fun l => (q l).1) (p.rows ω (fun l => M *ᵥ (q l).2 - √d • (q l).1) k)
  (b, gs k (fun l => (q l).2) (if k < w then axis d k else Mᵀ *ᵥ b))

/-- Left and right directions of the algorithm on the matrix `M`. -/
noncomputable def dirs (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    (Fin n → ℝ) × (Fin d → ℝ) := link (p.pairStep ω M) k

lemma block_le (w k : ℕ) : k / w * w ≤ k := Nat.div_mul_le_self k w

lemma dirs_left (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    (p.dirs ω M k).1 = if k < w then 0 else gs k (fun l => (p.dirs ω M l).1)
      (p.rows ω (fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) k) := by
  change (if k < w then 0 else gs k (fun l => (chain (p.pairStep ω M) k l).1)
    (p.rows ω (fun l => M *ᵥ (chain (p.pairStep ω M) k l).2 -
      √d • (chain (p.pairStep ω M) k l).1) k)) = _
  split_ifs
  · rfl
  · have h1 : ∀ l < k, chain (p.pairStep ω M) k l = p.dirs ω M l := fun l hl => chain_of_lt _ hl
    rw [gs_congr fun l hl => congrArg Prod.fst (h1 l hl), p.rows_congr ω fun l hl => by
      rw [h1 l (hl.trans_le (block_le w k))]]

lemma dirs_right (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ) (k : ℕ) :
    (p.dirs ω M k).2 = gs k (fun l => (p.dirs ω M l).2)
      (if k < w then axis d k else Mᵀ *ᵥ (p.dirs ω M k).1) := by
  have h1 : ∀ l < k, chain (p.pairStep ω M) k l = p.dirs ω M l := fun l hl => chain_of_lt _ hl
  change gs k (fun l => (chain (p.pairStep ω M) k l).2)
    (if k < w then axis d k else Mᵀ *ᵥ (p.dirs ω M k).1) = _
  exact gs_congr (fun l hl => congrArg Prod.snd (h1 l hl)) _

lemma lefts_eq (ω : Fin n → unitInterval) (g : ℕ → Fin n → ℝ) (k : ℕ) :
    p.lefts d ω g k = if k < w then 0 else gs k (p.lefts d ω g)
      (p.rows ω (fun l => g l - √d • p.lefts d ω g l) k) := by
  have h1 : ∀ l < k, chain (p.leftStep d ω g) k l = p.lefts d ω g l := fun l hl => chain_of_lt _ hl
  change (if k < w then 0 else gs k (chain (p.leftStep d ω g) k)
    (p.rows ω (fun l => g l - √d • chain (p.leftStep d ω g) k l) k)) = _
  split_ifs
  · rfl
  · rw [gs_congr h1, p.rows_congr ω fun l hl => by rw [h1 l (hl.trans_le (block_le w k))]]

lemma rights_eq (z : ℕ → Fin d → ℝ) (k : ℕ) :
    rights w z k = gs k (rights w z) (if k < w then axis d k else z k) := by
  have h1 : ∀ l < k, chain (rightStep w z) k l = rights w z l := fun l hl => chain_of_lt _ hl
  change gs k (chain (rightStep w z) k) (if k < w then axis d k else z k) = _
  exact gs_congr h1 _

lemma measurable_dirs (ω : Fin n → unitInterval) (k : ℕ) :
    Measurable fun M : Matrix (Fin n) (Fin d) ℝ => p.dirs ω M k := by
  refine measurable_link (F := fun M => p.pairStep ω M) (fun k => ?_) k
  have h1 : ∀ l, Measurable fun q : Matrix (Fin n) (Fin d) ℝ × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) =>
      q.2 l := fun l => (measurable_pi_apply l).comp measurable_snd
  have h2 : Measurable fun q : Matrix (Fin n) (Fin d) ℝ × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) =>
      fun l => q.1 *ᵥ (q.2 l).2 - √d • (q.2 l).1 := by
    refine measurable_pi_iff.2 fun l => ?_
    have e1 := measurable_mvec (measurable_fst (α := Matrix (Fin n) (Fin d) ℝ)
      (β := ℕ → (Fin n → ℝ) × (Fin d → ℝ))) (measurable_snd.comp (h1 l))
    have e2 : Measurable fun q : Matrix (Fin n) (Fin d) ℝ × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) =>
        √(d : ℝ) • (q.2 l).1 := by
      refine measurable_pi_iff.2 fun a => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ((measurable_pi_apply a).comp (measurable_fst.comp (h1 l))).const_mul _
    exact e1.sub e2
  have h3 : Measurable fun q : Matrix (Fin n) (Fin d) ℝ × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) =>
      (if k < w then (0 : Fin n → ℝ) else
        gs k (fun l => (q.2 l).1) (p.rows ω (fun l => q.1 *ᵥ (q.2 l).2 - √d • (q.2 l).1) k)) := by
    split_ifs
    · exact measurable_const
    · refine measurable_gs k (measurable_pi_iff.2 fun l => measurable_fst.comp (h1 l)) ?_
      exact (p.measurable_rows (n := n) k).comp (measurable_const.prodMk h2)
  refine h3.prodMk (measurable_gs k (measurable_pi_iff.2 fun l => measurable_snd.comp (h1 l)) ?_)
  by_cases hk : k < w
  · simp only [if_pos hk]; exact measurable_const
  · simp only [if_neg hk] at h3 ⊢
    exact measurable_mvec (measurable_mtrans measurable_fst) h3

section procedure
variable (hr : r ≤ d) (ω : Fin n → unitInterval) (M : Matrix (Fin n) (Fin d) ℝ)

/-- Columns of a product are images of columns. -/
lemma column_mul {n' : ℕ} (A : Matrix (Fin n') (Fin d) ℝ) {H : ℕ → Matrix (Fin n') (Fin w) ℝ}
    {V : Matrix (Fin d) (Fin w) ℝ} {k : ℕ} (hk : k % w < w) (h : H (k / w) = A * V) :
    column w H k = A *ᵥ fun a => V a ⟨k % w, hk⟩ := by
  funext a
  rw [column, dif_pos hk, h]
  rfl

/-- The directions computed from the replies are those of the matrix. -/
lemma replies_dirs (hw : 0 < w) (k : ℕ) :
    (∀ x : Reply n d w, (∀ j < k / w, x.1 j = M * (p.procedure n hr).forward j
      (ω, (p.procedure n hr).replies ω M j)) → p.leftsOf (ω, x) k = (p.dirs ω M k).1) ∧
    (∀ x : Reply n d w, (∀ j < k / w, x.2 j = Mᵀ * (p.procedure n hr).backward j
      (ω, (p.procedure n hr).half ω M j)) → rightsOf x k = (p.dirs ω M k).2) := by
  set P := p.procedure n hr with hP
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have mono : ∀ {l}, l < k → l / w ≤ k / w := fun h => Nat.div_le_div_right h.le
    have hL : ∀ x : Reply n d w, (∀ j < k / w, x.1 j = M * P.forward j
        (ω, P.replies ω M j)) → p.leftsOf (ω, x) k = (p.dirs ω M k).1 := by
      intro x hx
      rw [leftsOf, lefts_eq, dirs_left]
      split_ifs with hk
      · rfl
      have h1 : ∀ l < k, p.lefts d ω (column w x.1) l = (p.dirs ω M l).1 := fun l hl =>
        (ih l hl).1 x fun j hj => hx j (hj.trans_le (mono hl))
      rw [gs_congr h1]
      congr 1
      refine p.rows_congr ω fun l hl => ?_
      have hlk := hl.trans_le (block_le w k)
      have hl' : l / w < k / w := (Nat.div_lt_iff_lt_mul hw).2 hl
      rw [h1 l hlk, column_mul M (Nat.mod_lt l hw) (hx _ hl')]
      congr 2
      have h2 := (ih l hlk).2 (P.replies ω M (l / w)) fun j hj => by
        rw [P.replies_snd, if_pos hj]
      rw [← h2]
      funext a
      change rightsOf _ (l / w * w + l % w) a = _
      rw [Nat.div_add_mod']
    refine ⟨hL, fun x hx => ?_⟩
    have h1 : ∀ l < k, rightsOf x l = (p.dirs ω M l).2 := fun l hl =>
      (ih l hl).2 x fun j hj => hx j (hj.trans_le (mono hl))
    rw [dirs_right, ← gs_congr h1, rightsOf, rights_eq]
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
    have h2 : x.2 ((k - w) / w) = Mᵀ * P.backward (k / w - 1) (ω, P.half ω M (k / w - 1)) := by
      rw [e1]; exact hx _ (by omega)
    rw [column_mul Mᵀ (Nat.mod_lt _ hw) h2]
    congr 1
    rw [← hL (P.half ω M (k / w - 1)) fun j hj => P.half_fst ω M (by omega)]
    funext a
    change p.leftsOf _ ((k / w - 1 + 1) * w + (k - w) % w) a = _
    rw [e2, Nat.sub_add_cancel e3, Nat.div_add_mod']

lemma combine_congr {v v' : ℕ → Fin d → ℝ} (h : ∀ k < (m + 1) * w, v k = v' k) :
    p.combine v = p.combine v' := by
  ext a s
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

lemma finish_congr {v v' : ℕ → Fin d → ℝ} (h : ∀ k < (m + 1) * w, v k = v' k) :
    p.finish v = p.finish v' := by
  rw [finish, finish, p.combine_congr h]

/-- The frame returned by the procedure of a plan. -/
theorem output_eq : (p.procedure n hr).output m ω M = p.finish fun k => (p.dirs ω M k).2 := by
  refine p.finish_congr fun k hk => ?_
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  refine (p.replies_dirs hr ω M hw k).2 _ fun j hj => ?_
  rw [Procedure.replies_snd, if_pos]
  have : k / w < m + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  omega

end procedure

section machine

/-- The requests of a plan, one at a time. -/
noncomputable def machine (ω : Fin n → unitInterval) (k : ℕ) : Query (Fin n) (Fin d) where
  back := decide (w ≤ k)
  y s := p.rows ω (fun l => s.2.2 *ᵥ (p.dirs ω s.2.2 l).2 - √d • (p.dirs ω s.2.2 l).1) k
  x _ := axis d k
  my := by
    have h1 : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => fun l =>
        M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1 := by
      refine measurable_pi_iff.2 fun l => ?_
      have e1 := measurable_mvec (measurable_id (α := Matrix (Fin n) (Fin d) ℝ))
        (measurable_snd.comp (p.measurable_dirs ω l))
      have e2 : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => √(d : ℝ) • (p.dirs ω M l).1 := by
        refine measurable_pi_iff.2 fun a => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ((measurable_pi_apply a).comp
          (measurable_fst.comp (p.measurable_dirs ω l))).const_mul _
      exact e1.sub e2
    have h2 := (p.measurable_rows (n := n) k).comp ((measurable_const (a := ω)).prodMk h1)
    exact h2.comp (measurable_snd.comp measurable_snd)
  mx := measurable_const

variable (ω : Fin n → unitInterval) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- The answer to a left request, read from any matrix agreeing with the transcript. -/
lemma answer_left (q : ℕ → Query (Fin n) (Fin d)) {k : ℕ} {M : Matrix (Fin n) (Fin d) ℝ}
    (h : Fits (sim q ξ (k + 1)) M) :
    Mᵀ *ᵥ lft q ξ k = ansL (sim q ξ k) (lft q ξ k) (ξ k).1 := by
  have hs := valid_sim q ξ k
  have hc := closed_sim q ξ k
  rw [h.left (valid_sim q ξ (k + 1)) (A_lft q ξ (Nat.lt_succ_self k))]
  have h1 : (sim q ξ (k + 1)).2.2 = (sim q ξ k).2.2 + vecMulVec (img q ξ k) (rgt q ξ k) :=
    congrArg (fun s => s.2.2) ((q k).draw_eq hs hc (ξ k))
  have h2 : ansL (sim q ξ k) (lft q ξ k) (ξ k).1 =
      (sim q ξ k).2.2ᵀ *ᵥ lft q ξ k + len q ξ k • rgt q ξ k :=
    congrArg (fun x => (sim q ξ k).2.2ᵀ *ᵥ lft q ξ k + x) ((q k).fresh_eq hs hc (ξ k).1)
  have h3 : (lft q ξ k ⬝ᵥ lft q ξ k) * len q ξ k = len q ξ k := by
    rcases lft_unit q ξ k with h | h
    · have : len q ξ k = 0 := by
        have h' : (q k).left (sim q ξ k) = 0 := h
        simp [len, Query.len, Query.fresh, h']
      simp [this]
    · rw [h, one_mul]
  have h4 := (rgt_unit q ξ k).smul_self
  rw [h1, h2, transpose_add, add_mulVec, transpose_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_comm (img q ξ k), lft_img q ξ le_rfl, mul_comm (len q ξ k), h3, mul_comm,
    ← smul_smul, h4]

lemma sum_gram (q : ℕ → Query (Fin n) (Fin d)) (k : ℕ) :
    rgt q ξ k = nrm ((1 - ∑ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l)) *ᵥ
      (if (q k).back then ansL (sim q ξ k) (lft q ξ k) (ξ k).1 else (q k).x (sim q ξ k))) := by
  rw [← sim_C]; rfl

/-- On a matrix agreeing with the transcript, the algorithm finds its directions. -/
theorem dirs_eq (k : ℕ) : ∀ M : Matrix (Fin n) (Fin d) ℝ,
    (∀ i ≤ k + 1, Fits (sim (p.machine ω) ξ i) M) →
      p.dirs ω M k = (lft (p.machine ω) ξ k, rgt (p.machine ω) ξ k) := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hM
    have h1 : ∀ l < k, p.dirs ω M l = (lft q ξ l, rgt q ξ l) := fun l hl =>
      ih l hl M fun i hi => hM i (by omega)
    set s := sim q ξ k with hs
    have h2 : ∀ l < k, p.dirs ω s.2.2 l = (lft q ξ l, rgt q ξ l) := fun l hl =>
      ih l hl s.2.2 fun i hi => fits_sim q ξ (by omega)
    have h3 : ∀ l < k, M *ᵥ rgt q ξ l = s.2.2 *ᵥ rgt q ξ l := fun l hl =>
      (hM k (by omega)).right (C_rgt q ξ hl)
    -- the left directions agree
    have hb : (q k).back = decide (w ≤ k) := rfl
    have hL : (p.dirs ω M k).1 = lft q ξ k := by
      rw [dirs_left, lft, Query.left, hb]
      by_cases hk : k < w
      · rw [if_pos hk, if_neg (by simpa using hk)]
      · rw [if_neg hk, if_pos (by simpa using hk), gs_congr fun l hl => by rw [h1 l hl], gs,
          ← hs, hs, sim_A, ← hs]
        congr 2
        change _ = p.rows ω (fun l => s.2.2 *ᵥ (p.dirs ω s.2.2 l).2 -
          √d • (p.dirs ω s.2.2 l).1) k
        refine p.rows_congr ω fun l hl => ?_
        have hl' := hl.trans_le (block_le w k)
        rw [h1 l hl', h2 l hl']
        simp only
        rw [h3 l hl']
    refine Prod.ext hL ?_
    change (p.dirs ω M k).2 = rgt q ξ k
    rw [dirs_right, hL, sum_gram, gs_congr fun l hl => by rw [h1 l hl], gs, hb]
    congr 2
    by_cases hk : k < w
    · rw [if_pos hk, if_neg (by simpa using hk)]; rfl
    · rw [if_neg hk, if_pos (by simpa using hk), answer_left ξ q (hM (k + 1) le_rfl)]

/-- The algorithm on the completed matrix returns a frame built from the transcript, whose
image is known. -/
theorem output_known (hr : r ≤ d) (X : Matrix (Fin n) (Fin d) ℝ) :
    fill (sim (p.machine ω) ξ ((m + 1) * w)) X *
      (p.procedure n hr).output m ω (fill (sim (p.machine ω) ξ ((m + 1) * w)) X) =
    fill (sim (p.machine ω) ξ ((m + 1) * w)) X * p.finish (rgt (p.machine ω) ξ) := by
  rw [output_eq]
  congr 1
  refine p.finish_congr fun k hk => ?_
  rw [p.dirs_eq ω ξ k _ fun i hi => fits_fill _ ξ (by omega) X]

/-- Rows of the image when the combination is orthonormal. -/
lemma image_rows (X : Matrix (Fin n) (Fin d) ℝ)
    (h : (p.combine (rgt (p.machine ω) ξ))ᵀ * p.combine (rgt (p.machine ω) ξ) = 1) (a : Fin n) :
    (fill (sim (p.machine ω) ξ ((m + 1) * w)) X * p.finish (rgt (p.machine ω) ξ)) a =
      ∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  rw [finish, if_pos h]
  funext s
  rw [Matrix.mul_apply, Finset.sum_apply]
  simp only [combine, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 := (fits_fill q ξ (le_refl ((m + 1) * w)) X).right (C_rgt q ξ (Finset.mem_range.1 hk))
  rw [K_rgt q ξ (Finset.mem_range.1 hk)] at h1
  have h2 : (rgt q ξ k ⬝ᵥ rgt q ξ k) • img q ξ k = img q ξ k := by
    rcases rgt_unit q ξ k with h | h
    · rw [img_eq]; simp [h]
    · rw [h, one_smul]
  rw [h2] at h1
  rw [Pi.smul_apply, smul_eq_mul, ← congrFun h1 a, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end machine

end Plan

end Access

#print axioms Access.Plan.output_eq
#print axioms Access.Plan.dirs_eq
#print axioms Access.Plan.output_known
