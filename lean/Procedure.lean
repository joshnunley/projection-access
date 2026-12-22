import Persist

/-! Procedures which learn about a matrix through rounds of products, and the adaptive
sequence of single requests that carries out all of them. -/

open MeasureTheory ProbabilityTheory Matrix

namespace Access

open Exposure

/-- Replies to the forward and backward requests of all rounds, zero where nothing has been
requested yet. -/
abbrev Reply (n d w : ℕ) :=
  (ℕ → Matrix (Fin n) (Fin w) ℝ) × (ℕ → Matrix (Fin d) (Fin w) ℝ)

/-- A procedure with a seed. In round `j` it requests `X V` for a matrix `V` depending on the
seed and the replies so far, then `Xᵀ H` for a matrix `H` depending also on the new reply. At
the end it returns an orthonormal frame. All choices are arbitrary measurable functions. -/
structure Procedure (Ω : Type*) [MeasurableSpace Ω] (n d w r : ℕ) where
  forward : ℕ → Ω × Reply n d w → Matrix (Fin d) (Fin w) ℝ
  backward : ℕ → Ω × Reply n d w → Matrix (Fin n) (Fin w) ℝ
  frame : Ω × Reply n d w → Matrix (Fin d) (Fin r) ℝ
  forward_meas : ∀ j, Measurable (forward j)
  backward_meas : ∀ j, Measurable (backward j)
  frame_meas : Measurable frame
  orth : ∀ h, (frame h)ᵀ * frame h = 1

namespace Procedure

variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ} (P : Procedure Ω n d w r)

/-- Add the reply to the forward request of round `j`. -/
def ahead (j : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (h : Reply n d w) : Reply n d w :=
  (Function.update h.1 j (X * P.forward j (ω, h)), h.2)

/-- Add the reply to the backward request of round `j`. -/
def behind (j : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (h : Reply n d w) : Reply n d w :=
  (h.1, Function.update h.2 j (Xᵀ * P.backward j (ω, h)))

/-- Replies of the first `j` rounds. -/
def replies (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : ℕ → Reply n d w
  | 0 => (0, 0)
  | j + 1 => P.behind j ω X (P.ahead j ω X (replies ω X j))

/-- Replies of the first `j` rounds and of the next forward request. -/
def half (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) : Reply n d w :=
  P.ahead j ω X (P.replies ω X j)

/-- The frame returned after `m` rounds. -/
def output (m : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  P.frame (ω, P.replies ω X m)

section measurability

lemma measurable_update {α V : Type*} [MeasurableSpace α] [MeasurableSpace V] {f : α → ℕ → V}
    {g : α → V} (hf : Measurable f) (hg : Measurable g) (j : ℕ) :
    Measurable fun a => Function.update (f a) j (g a) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h; simpa using hg
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp hf

lemma measurable_ahead (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω}
    {X : α → Matrix (Fin n) (Fin d) ℝ} {h : α → Reply n d w} (ha : Measurable a)
    (hX : Measurable X) (hh : Measurable h) :
    Measurable fun x => P.ahead j (a x) (X x) (h x) := by
  have h1 : Measurable fun x => X x * P.forward j (a x, h x) :=
    measurable_mmul hX ((P.forward_meas j).comp (ha.prodMk hh))
  exact (measurable_update (measurable_fst.comp hh) h1 j).prodMk (measurable_snd.comp hh)

lemma measurable_behind (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω}
    {X : α → Matrix (Fin n) (Fin d) ℝ} {h : α → Reply n d w} (ha : Measurable a)
    (hX : Measurable X) (hh : Measurable h) :
    Measurable fun x => P.behind j (a x) (X x) (h x) := by
  have h1 : Measurable fun x => (X x)ᵀ * P.backward j (a x, h x) :=
    measurable_mmul (measurable_mtrans hX) ((P.backward_meas j).comp (ha.prodMk hh))
  exact (measurable_fst.comp hh).prodMk (measurable_update (measurable_snd.comp hh) h1 j)

lemma measurable_replies (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω}
    {X : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hX : Measurable X) :
    Measurable fun x => P.replies (a x) (X x) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact P.measurable_behind j ha hX (P.measurable_ahead j ha hX ih)

lemma measurable_half (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω}
    {X : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hX : Measurable X) :
    Measurable fun x => P.half (a x) (X x) j :=
  P.measurable_ahead j ha hX (P.measurable_replies j ha hX)

lemma measurable_output (m : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω}
    {X : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hX : Measurable X) :
    Measurable fun x => P.output m (a x) (X x) :=
  P.frame_meas.comp (ha.prodMk (P.measurable_replies m ha hX))

end measurability

/-- Request `i` of block `j`. A block has the backward request of the round before, the forward
request of its own round, and in the last block the returned frame. -/
def request (m : ℕ) (ω : Ω) (j i : ℕ) : Query (Fin n) (Fin d) where
  back := decide (i < w ∧ 0 < j)
  y := fun s a => if h : i < w then P.backward (j - 1) (ω, P.half ω s.2.2 (j - 1)) a ⟨i, h⟩ else 0
  x := fun s a => if h : w ≤ i ∧ i < 2 * w ∧ j < m then
      P.forward j (ω, P.replies ω s.2.2 j) a ⟨i - w, by omega⟩
    else if h : 2 * w ≤ i ∧ i < 2 * w + r ∧ j = m then
      P.frame (ω, P.replies ω s.2.2 m) a ⟨i - 2 * w, by omega⟩ else 0
  my := by
    refine measurable_pi_iff.2 fun a => ?_
    split_ifs with h
    · exact measurable_entry ((P.backward_meas _).comp (measurable_const.prodMk
        (P.measurable_half _ measurable_const (measurable_snd.comp measurable_snd)))) _ _
    · exact measurable_const
  mx := by
    refine measurable_pi_iff.2 fun a => ?_
    split_ifs with h h
    · exact measurable_entry ((P.forward_meas _).comp (measurable_const.prodMk
        (P.measurable_replies _ measurable_const (measurable_snd.comp measurable_snd)))) _ _
    · exact measurable_entry (P.frame_meas.comp (measurable_const.prodMk
        (P.measurable_replies _ measurable_const (measurable_snd.comp measurable_snd)))) _ _
    · exact measurable_const

/-- Number of single requests in a block. -/
def width (_ : Procedure Ω n d w r) : ℕ := 2 * w + r

/-- All requests in order. -/
def machine (m : ℕ) (ω : Ω) (k : ℕ) : Query (Fin n) (Fin d) :=
  P.request m ω (k / P.width) (k % P.width)

lemma machine_eq (m : ℕ) (ω : Ω) (j : ℕ) {i : ℕ} (hi : i < P.width) :
    P.machine m ω (j * P.width + i) = P.request m ω j i := by
  have h1 : (j * P.width + i) / P.width = j := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  have h2 : (j * P.width + i) % P.width = i := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [machine, h1, h2]

section run
variable (m : ℕ) (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

lemma mul_fits {s : State (Fin n) (Fin d)} {M : Matrix (Fin n) (Fin d) ℝ} (h : Fits s M) {c : ℕ}
    {V : Matrix (Fin d) (Fin c) ℝ} (hV : ∀ i, s.2.1 *ᵥ (fun a => V a i) = fun a => V a i) :
    M * V = s.2.2 * V := by
  ext a i
  exact congrFun (h.right (hV i)) a

lemma tmul_fits {s : State (Fin n) (Fin d)} (hs : Valid s) {M : Matrix (Fin n) (Fin d) ℝ}
    (h : Fits s M) {c : ℕ} {H : Matrix (Fin n) (Fin c) ℝ}
    (hH : ∀ i, s.1 *ᵥ (fun a => H a i) = fun a => H a i) : Mᵀ * H = s.2.2ᵀ * H := by
  ext a i
  exact congrFun (h.left hs (hH i)) a

/-- Replies computed from any matrix agreeing with the transcript are the actual ones. -/
lemma persist (j : ℕ) (hj : j ≤ m) :
    (∀ k, j * P.width + w ≤ k → ∀ M, Fits (sim (P.machine m ω) ξ k) M →
      P.replies ω M j = P.replies ω (sim (P.machine m ω) ξ k).2.2 j) ∧
    (j < m → ∀ k, j * P.width + 2 * w ≤ k → ∀ M, Fits (sim (P.machine m ω) ξ k) M →
      P.half ω M j = P.half ω (sim (P.machine m ω) ξ k).2.2 j) := by
  set q := P.machine m ω with hq
  have key : ∀ j < m, (∀ k, j * P.width + w ≤ k → ∀ M, Fits (sim q ξ k) M →
      P.replies ω M j = P.replies ω (sim q ξ k).2.2 j) →
      ∀ k, j * P.width + 2 * w ≤ k → ∀ M, Fits (sim q ξ k) M →
        P.half ω M j = P.half ω (sim q ξ k).2.2 j := by
    intro j hj ih k hk M hM
    have h1 := ih k (by omega) M hM
    rw [half, half, h1, ahead, ahead]
    congr 2
    refine mul_fits hM fun i => ?_
    have hi := i.2
    have hw : w + i.1 < P.width := by unfold width; omega
    have hl : j * P.width + (w + i.1) < k := by omega
    have h2 : q (j * P.width + (w + i.1)) = P.request m ω j (w + i.1) := P.machine_eq m ω j hw
    have h3 := asked_right q ξ hl (by rw [h2]; simp [request])
    have h4 : (q (j * P.width + (w + i.1))).x (sim q ξ (j * P.width + (w + i.1))) =
        fun a => P.forward j (ω, P.replies ω (sim q ξ k).2.2 j) a i := by
      rw [h2, ih (j * P.width + (w + i.1)) (by omega) _ (fits_sim q ξ hl.le)]
      funext a
      have h5 : w ≤ w + i.1 ∧ w + i.1 < 2 * w ∧ j < m := by omega
      simp only [request, dif_pos h5]
      congr 1
      exact Fin.ext (by simp)
    rwa [h4] at h3
  have main : ∀ j ≤ m, ∀ k, j * P.width + w ≤ k → ∀ M, Fits (sim q ξ k) M →
      P.replies ω M j = P.replies ω (sim q ξ k).2.2 j := by
    intro j
    induction j with
    | zero => intro _ k _ M _; rfl
    | succ j ih =>
      intro hj k hk M hM
      have hj' : j < m := by omega
      have hW : (j + 1) * P.width = j * P.width + P.width := by ring
      have hW2 : P.width = 2 * w + r := rfl
      have half1 := key j hj' (ih (by omega))
      have h1 := half1 k (by omega) M hM
      have e : ∀ M', P.replies ω M' (j + 1) = P.behind j ω M' (P.half ω M' j) := fun _ => rfl
      rw [e, e, h1, behind, behind]
      congr 2
      refine tmul_fits (valid_sim q ξ k) hM fun i => ?_
      have hi := i.2
      have hw : i.1 < P.width := by omega
      have hl : (j + 1) * P.width + i.1 < k := by omega
      have h2 : q ((j + 1) * P.width + i.1) = P.request m ω (j + 1) i.1 := P.machine_eq m ω _ hw
      have h3 := asked_left q ξ hl (by rw [h2]; simp [request])
      have h4 : (q ((j + 1) * P.width + i.1)).y (sim q ξ ((j + 1) * P.width + i.1)) =
          fun a => P.backward j (ω, P.half ω (sim q ξ k).2.2 j) a i := by
        rw [h2, half1 ((j + 1) * P.width + i.1) (by omega) _ (fits_sim q ξ hl.le)]
        funext a
        simp [request]
      rwa [h4] at h3
  exact ⟨main j hj, fun h => key j h (main j hj)⟩

/-- The total number of requests. -/
def total (m : ℕ) : ℕ := (m + 1) * P.width

/-- The returned frame lies in the known right span at the end. -/
lemma frame_known (i : Fin r) :
    (sim (P.machine m ω) ξ (P.total m)).2.1 *ᵥ
      (fun a => P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 a i) =
      fun a => P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 a i := by
  set q := P.machine m ω with hq
  have hW : P.total m = m * P.width + P.width := by unfold total; ring
  have hW2 : P.width = 2 * w + r := rfl
  have hi := i.2
  have hl : m * P.width + (2 * w + i.1) < P.total m := by omega
  have h2 : q (m * P.width + (2 * w + i.1)) = P.request m ω m (2 * w + i.1) :=
    P.machine_eq m ω m (by omega)
  have h3 := asked_right q ξ hl (by rw [h2]; simp [request]; omega)
  have h4 : (q (m * P.width + (2 * w + i.1))).x (sim q ξ (m * P.width + (2 * w + i.1))) =
      fun a => P.output m ω (sim q ξ (P.total m)).2.2 a i := by
    rw [h2, output, (P.persist m ω ξ m le_rfl).1 (m * P.width + (2 * w + i.1)) (by omega) _
      (fits_sim q ξ hl.le)]
    funext a
    have h5 : ¬(w ≤ 2 * w + i.1 ∧ 2 * w + i.1 < 2 * w ∧ m < m) := by omega
    have h6 : 2 * w ≤ 2 * w + i.1 ∧ 2 * w + i.1 < 2 * w + r ∧ m = m := by omega
    refine (dif_neg h5).trans ((dif_pos h6).trans ?_)
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  rwa [h4] at h3

/-- On the completed matrix the procedure returns the frame found from the transcript, and
the image of that frame is known. -/
lemma output_fill (X : Matrix (Fin n) (Fin d) ℝ) :
    fill (sim (P.machine m ω) ξ (P.total m)) X *
      P.output m ω (fill (sim (P.machine m ω) ξ (P.total m)) X) =
      (sim (P.machine m ω) ξ (P.total m)).2.2 *
        P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 := by
  have hW : P.total m = m * P.width + P.width := by unfold total; ring
  have hW2 : P.width = 2 * w + r := rfl
  have hf := fits_fill (P.machine m ω) ξ (le_refl (P.total m)) X
  have h1 : P.output m ω (fill (sim (P.machine m ω) ξ (P.total m)) X) =
      P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 := by
    rw [output, output, (P.persist m ω ξ m le_rfl).1 _ (by omega) _ hf]
  rw [h1]
  exact mul_fits hf (P.frame_known m ω ξ)

lemma lft_first {k : ℕ} (hk : k < P.width) : lft (P.machine m ω) ξ k = 0 := by
  have h1 := P.machine_eq m ω 0 hk
  rw [zero_mul, zero_add] at h1
  rw [lft, h1, Query.left]
  simp [request]

/-- The left directions of a block are fixed before the block. -/
lemma known_block {j : ℕ} (hj : j < m + 1) :
    Known (P.machine m ω) (j * P.width) ((j + 1) * P.width) := by
  intro ξ ζ h k
  set q := P.machine m ω with hq
  have hW : (j + 1) * P.width = j * P.width + P.width := by ring
  have hW2 : P.width = 2 * w + r := rfl
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases le_or_gt k (j * P.width) with h1 | h1
    · exact lft_congr q fun l hl => h l (hl.trans_le h1)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1.le
    have hi : i < P.width := by omega
    have h2 : q (j * P.width + i) = P.request m ω j i := P.machine_eq m ω j hi
    by_cases h3 : i < w ∧ 0 < j
    · have hA : (sim q ξ (j * P.width + i)).1 = (sim q ζ (j * P.width + i)).1 := by
        rw [sim_A, sim_A]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        rw [ih l hl' (by omega)]
      have hp : (j - 1) * P.width + 2 * w ≤ j * P.width := by
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3.2.ne'
        have : (j' + 1) * P.width = j' * P.width + P.width := by ring
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        omega
      have hh : ∀ η : ℕ → (Fin d → ℝ) × (Fin n → ℝ),
          P.half ω (sim q η (j * P.width + i)).2.2 (j - 1) =
          P.half ω (sim q η (j * P.width)).2.2 (j - 1) := fun η =>
        (P.persist m ω η (j - 1) (by omega)).2 (by omega) _ hp _
          (fits_sim q η (Nat.le_add_right _ _))
      have hs : sim q ξ (j * P.width) = sim q ζ (j * P.width) := sim_congr q h
      rw [lft, lft, h2, Query.left, Query.left, hA]
      congr 3
      funext a
      simp only [request]
      rw [hh, hh, hs]
    · have hb : (P.request m ω j i).back = false := by simp only [request, decide_eq_false h3]
      rw [lft, lft, h2, Query.left, Query.left, hb]
      simp

end run

end Procedure

end Access

#print axioms Access.Procedure.output_fill
#print axioms Access.Procedure.known_block
