import Procedure
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Survey.lean.
/-! Procedures that ask for one linear functional of the data at a time. Rounds of matrix products are a special case. -/
open MeasureTheory ProbabilityTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Access (Procedure Reply)
open Access.Exposure

/-- The exact answer `tr (Aᵀ X)` to the question `A`. -/
def answer {n d : ℕ} (A X : Matrix (Fin n) (Fin d) ℝ) : ℝ := (Aᵀ * X).trace

theorem answer_sum {n d : ℕ} (A X : Matrix (Fin n) (Fin d) ℝ) : answer A X = ∑ j, ∑ i, A i j * X i j := by
  simp only [answer, trace, diag, Matrix.mul_apply, transpose_apply]

theorem answer_meas {n d : ℕ} {α : Type*} [MeasurableSpace α] {A X : α → Matrix (Fin n) (Fin d) ℝ} (hA : Measurable A) (hX : Measurable X) :
    Measurable fun a => answer (A a) (X a) := by
  simp_rw [answer_sum]
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => (measurable_entry hA i j).mul (measurable_entry hX i j)

variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ}

/-- The first `N` answers to questions which depend on the seed and the earlier answers. Later entries are zero. -/
def tell (q : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | N + 1 => Function.update (tell q ω X N) N (answer (q N (ω, tell q ω X N)) X)

theorem tell_ge (q : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) {N i : ℕ} (h : N ≤ i) : tell q ω X N i = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tell, Function.update_of_ne (by omega), ih (by omega)]

theorem tell_lt (q : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) {N i : ℕ} (h : i < N) :
    tell q ω X N i = answer (q i (ω, tell q ω X i)) X := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [tell]
    rcases eq_or_ne i N with rfl | h1
    · rw [Function.update_self]
    · rw [Function.update_of_ne h1, ih (by omega)]

theorem tell_meas {q : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ} (hq : ∀ j, Measurable (q j)) (N : ℕ) :
    Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => tell q x.1 x.2 N := by
  induction N with
  | zero => exact measurable_const
  | succ N ih => exact Procedure.measurable_update ih (answer_meas ((hq N).comp (measurable_fst.prodMk ih)) measurable_snd) N

/-- A procedure with a seed that asks scalar questions. Question `j` is a matrix chosen from the seed and the earlier
answers, and the answer is exact. At the end the procedure returns an orthonormal frame. All choices are arbitrary
measurable functions. -/
structure Survey (Ω : Type*) [MeasurableSpace Ω] (n d r : ℕ) where
  ask : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ
  frame : Ω × (ℕ → ℝ) → Matrix (Fin d) (Fin r) ℝ
  ask_meas : ∀ j, Measurable (ask j)
  frame_meas : Measurable frame
  orth : ∀ x, (frame x)ᵀ * frame x = 1

/-- The frame returned after `N` questions. -/
def Survey.output (S : Survey Ω n d r) (N : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin r) ℝ := S.frame (ω, tell S.ask ω X N)

theorem Survey.output_meas (S : Survey Ω n d r) (N : ℕ) : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => S.output N x.1 x.2 :=
  S.frame_meas.comp (measurable_fst.prodMk (tell_meas S.ask_meas N))

/-- A quantity can be computed from `N` adaptive questions. -/
def Reads {R : Type*} [MeasurableSpace R] (N : ℕ) (f : Ω → Matrix (Fin n) (Fin d) ℝ → R) : Prop :=
  ∃ (q : ℕ → Ω × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ) (D : Ω × (ℕ → ℝ) → R), (∀ j, Measurable (q j)) ∧ Measurable D ∧ ∀ ω X, D (ω, tell q ω X N) = f ω X

section reads
variable {R R' : Type*} [MeasurableSpace R] [MeasurableSpace R']

theorem reads_const (c : R) : Reads (Ω := Ω) (n := n) (d := d) 0 fun _ _ => c :=
  ⟨fun _ _ => 0, fun _ => c, fun _ => measurable_const, measurable_const, fun _ _ => rfl⟩

theorem Reads.map {N : ℕ} {f : Ω → Matrix (Fin n) (Fin d) ℝ → R} (h : Reads N f) {g : Ω × R → R'} (hg : Measurable g) : Reads N fun ω X => g (ω, f ω X) := by
  obtain ⟨q, D, hq, hD, h1⟩ := h
  exact ⟨q, fun x => g (x.1, D x), hq, hg.comp (measurable_fst.prodMk hD), fun ω X => congrArg (fun y => g (ω, y)) (h1 ω X)⟩

/-- Keep the first `N` answers. -/
def keep (N : ℕ) (a : ℕ → ℝ) : ℕ → ℝ := fun i => if i < N then a i else 0

theorem keep_meas (N : ℕ) : Measurable (keep N) := measurable_pi_iff.2 fun i => by
  unfold keep; split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

/-- A further block of questions, chosen from what is known before the block. -/
theorem Reads.more {N K : ℕ} {f : Ω → Matrix (Fin n) (Fin d) ℝ → R} (h : Reads N f) {A : Fin K → Ω × R → Matrix (Fin n) (Fin d) ℝ} (hA : ∀ i, Measurable (A i)) :
    Reads (N + K) fun ω X => (f ω X, fun i => answer (A i (ω, f ω X)) X) := by
  obtain ⟨q, D, hq, hD, h1⟩ := h
  let q' (j : ℕ) (x : Ω × (ℕ → ℝ)) : Matrix (Fin n) (Fin d) ℝ := if h' : j < N then q j x else if h : j < N + K then A ⟨j - N, by omega⟩ (x.1, D (x.1, keep N x.2)) else 0
  have hk : Measurable fun x : Ω × (ℕ → ℝ) => D (x.1, keep N x.2) := hD.comp (measurable_fst.prodMk ((keep_meas N).comp measurable_snd))
  have e1 (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) {j : ℕ} (hj : j ≤ N) : tell q' ω X j = tell q ω X j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [tell, tell, ih (by omega)]
      have : q' j = q j := by funext x; exact dif_pos (by omega)
      rw [this]
  have e2 (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) {M : ℕ} (hM : N ≤ M) : keep N (tell q' ω X M) = tell q ω X N := by
    funext i
    unfold keep
    split_ifs with hi
    · rw [tell_lt q' ω X (hi.trans_le hM), tell_lt q ω X hi, e1 ω X hi.le]
      have : q' i = q i := by funext x; exact dif_pos hi
      rw [this]
    · rw [tell_ge q ω X (not_lt.1 hi)]
  refine ⟨q', fun x => (D (x.1, keep N x.2), fun i => x.2 (N + i)), fun j => ?_, hk.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd), fun ω X => ?_⟩
  · by_cases h2 : j < N
    · have : q' j = q j := by funext x; exact dif_pos h2
      rw [this]; exact hq j
    by_cases h3 : j < N + K
    · have : q' j = fun x => A ⟨j - N, by omega⟩ (x.1, D (x.1, keep N x.2)) := by
        funext x; simp only [q', dif_neg h2, dif_pos h3]
      rw [this]; exact (hA _).comp (measurable_fst.prodMk hk)
    · have : q' j = fun _ => 0 := by funext x; simp only [q', dif_neg h2, dif_neg h3]
      rw [this]; exact measurable_const
  · refine Prod.ext ?_ (funext fun i => ?_)
    · change D (ω, keep N (tell q' ω X (N + K))) = f ω X
      rw [e2 ω X (Nat.le_add_right _ _), h1]
    · change tell q' ω X (N + K) (N + i) = answer (A i (ω, f ω X)) X
      rw [tell_lt q' ω X (Nat.add_lt_add_left i.2 N)]
      have h2 : ¬ N + (i:ℕ) < N := by omega
      have h3 : N + (i:ℕ) < N + K := Nat.add_lt_add_left i.2 N
      have e3 : keep N (tell q' ω X (N + i)) = tell q ω X N := e2 ω X (Nat.le_add_right _ _)
      simp only [q', dif_neg h2, dif_pos h3, Nat.add_sub_cancel_left, Fin.eta]
      rw [← h1 ω X, ← e3]
end reads

/-- The entries of `X V` as scalar questions. -/
def rowAsk (V : Matrix (Fin d) (Fin w) ℝ) (p : Fin n × Fin w) : Matrix (Fin n) (Fin d) ℝ := fun i j => if i = p.1 then V j p.2 else 0
/-- The entries of `Xᵀ H` as scalar questions. -/
def colAsk (H : Matrix (Fin n) (Fin w) ℝ) (p : Fin d × Fin w) : Matrix (Fin n) (Fin d) ℝ := fun i j => if j = p.1 then H i p.2 else 0

theorem rowAsk_answer (X : Matrix (Fin n) (Fin d) ℝ) (V : Matrix (Fin d) (Fin w) ℝ) (p : Fin n × Fin w) : answer (rowAsk V p) X = (X * V) p.1 p.2 := by
  rw [answer_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowAsk, mul_comm]
theorem colAsk_answer (X : Matrix (Fin n) (Fin d) ℝ) (H : Matrix (Fin n) (Fin w) ℝ) (p : Fin d × Fin w) : answer (colAsk H p) X = (Xᵀ * H) p.1 p.2 := by
  rw [answer_sum, Matrix.mul_apply, Finset.sum_eq_single p.1 (fun j _ hj => by simp [colAsk, hj]) (by simp)]
  simp [colAsk, mul_comm]

variable (P : Procedure Ω n d w r)

/-- The replies of `m` rounds of products can be computed from `m (n w + d w)` questions. -/
theorem replies_read (m : ℕ) : Reads (m * (n * w + d * w)) fun ω X => P.replies ω X m := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact reads_const _
  | succ m ih =>
    have a1 (i : Fin (n * w)) : Measurable fun x : Ω × Reply n d w => rowAsk (n := n) (P.forward m x) (finProdFinEquiv.symm i) :=
      measurable_matrix fun a b => by
        unfold rowAsk; split_ifs
        · exact measurable_entry (P.forward_meas m) _ _
        · exact measurable_const
    have g1 : Measurable fun x : Ω × (Reply n d w × (Fin (n * w) → ℝ)) =>
        ((Function.update x.2.1.1 m fun a b => x.2.2 (finProdFinEquiv (a, b)), x.2.1.2) : Reply n d w) := by
      refine (Procedure.measurable_update (measurable_fst.comp (measurable_fst.comp measurable_snd)) ?_ m).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))
      exact measurable_matrix fun a b => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have h1 := (ih.more a1).map g1
    have e1 : (fun (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) => ((Function.update (P.replies ω X m).1 m fun a b =>
        answer (rowAsk (P.forward m (ω, P.replies ω X m)) (finProdFinEquiv.symm (finProdFinEquiv (a, b)))) X, (P.replies ω X m).2) : Reply n d w)) =
        fun ω X => P.half ω X m := by
      funext ω X
      simp only [Equiv.symm_apply_apply, rowAsk_answer]
      rfl
    have h2 : Reads (m * (n * w + d * w) + n * w) fun ω X => P.half ω X m := by rw [← e1]; exact h1
    have a2 (i : Fin (d * w)) : Measurable fun x : Ω × Reply n d w => colAsk (d := d) (P.backward m x) (finProdFinEquiv.symm i) :=
      measurable_matrix fun a b => by
        unfold colAsk; split_ifs
        · exact measurable_entry (P.backward_meas m) _ _
        · exact measurable_const
    have g2 : Measurable fun x : Ω × (Reply n d w × (Fin (d * w) → ℝ)) =>
        ((x.2.1.1, Function.update x.2.1.2 m fun a b => x.2.2 (finProdFinEquiv (a, b))) : Reply n d w) := by
      refine (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (Procedure.measurable_update (measurable_snd.comp (measurable_fst.comp measurable_snd)) ?_ m)
      exact measurable_matrix fun a b => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have h3 := (h2.more a2).map g2
    have e2 : (fun (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) => (((P.half ω X m).1, Function.update (P.half ω X m).2 m fun a b =>
        answer (colAsk (P.backward m (ω, P.half ω X m)) (finProdFinEquiv.symm (finProdFinEquiv (a, b)))) X) : Reply n d w)) =
        fun ω X => P.replies ω X (m + 1) := by
      funext ω X
      simp only [Equiv.symm_apply_apply, colAsk_answer]
      rfl
    have e3 : (m + 1) * (n * w + d * w) = m * (n * w + d * w) + n * w + d * w := by ring
    rw [e3, ← e2]; exact h3

/-- **Rounds of products as scalar questions.** `m` rounds with `w` columns ask `m (n w + d w)` questions. -/
theorem survey_exists (m : ℕ) : ∃ S : Survey Ω n d r, ∀ ω X, S.output (m * (n * w + d * w)) ω X = P.output m ω X := by
  obtain ⟨q, D, hq, hD, h⟩ := replies_read P m
  refine ⟨⟨q, fun x => P.frame (x.1, D x), hq, P.frame_meas.comp (measurable_fst.prodMk hD), fun x => P.orth _⟩, fun ω X => ?_⟩
  change P.frame (ω, D (ω, tell q ω X _)) = P.frame (ω, P.replies ω X m)
  rw [h]
end Multi
#print axioms Multi.survey_exists
