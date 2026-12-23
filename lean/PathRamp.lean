import PathMotion
import PathLimit

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathRamp.lean.

/-! A price that starts near a weighted sum of matrices and increases by each weight just before a
date. Its cost dominates the weighted second moments and errors at the dates, and its budget is
close to the weighted bounds. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
namespace Band

variable {r k : ℕ}

/-- The function that rises linearly from zero to one on `[τ - h, τ]`. -/
def climb (τ h t : ℝ) : ℝ := max 0 (min 1 ((t - (τ - h)) / h))

lemma climb_cont (τ h : ℝ) : Continuous (climb τ h) := by unfold climb; fun_prop

lemma climb_mono {τ h : ℝ} (hh : 0 < h) : Monotone (climb τ h) := fun s t hst =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hh.le))

lemma climb_nonneg (τ h t : ℝ) : 0 ≤ climb τ h t := le_max_left _ _

lemma climb_after {τ h t : ℝ} (hh : 0 < h) (ht : τ ≤ t) : climb τ h t = 1 := by
  rw [climb, min_eq_left ((one_le_div hh).2 (by linarith)), max_eq_right zero_le_one]

lemma climb_before {τ h t : ℝ} (hh : 0 < h) (ht : t ≤ τ - h) : climb τ h t = 0 := by
  have h1 : (t - (τ - h)) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  rw [climb, max_eq_left ((min_le_right _ _).trans h1)]

/-- The price with weight `B i` at the date `τ i`. -/
def climbPrice (B : Fin k → Matrix (Fin r) (Fin r) ℝ) (hB : ∀ i, (B i).PosSemidef) (τ : Fin k → ℝ)
    {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) : PathPrice r where
  val t := ε • 1 + ∑ i, climb (τ i) h t • B i
  cont := continuous_const.add (continuous_finsetSum _ fun i _ =>
    (climb_cont (τ i) h).smul continuous_const)
  mono s t hst := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [← sub_smul]
    exact (hB i).smul (sub_nonneg.2 (climb_mono hh hst))
  pos t := (PosDef.one.smul hε).add_posSemidef
    (posSemidef_sum _ fun i _ => (hB i).smul (climb_nonneg _ _ _))

lemma tracePair_sum_right {ι : Type*} (s : Finset ι) (A : Matrix (Fin r) (Fin r) ℝ)
    (F : ι → Matrix (Fin r) (Fin r) ℝ) : tracePair A (∑ i ∈ s, F i) = ∑ i ∈ s, tracePair A (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tracePair_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tracePair_add_right, ih]

/-- Sums over the cells of a grid. -/
lemma climb_cells {τ : Fin k → ℝ} {h : ℝ} (hh : 0 < h) (N : ℕ) (hτ : ∀ i, τ i ≤ 1) (x : Fin k → ℝ) :
    ∑ i, climb (τ i) h 0 * x i + ∑ l ∈ Finset.range (N + 1),
      ∑ i, (climb (τ i) h (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) -
        climb (τ i) h ((l : ℝ) / ((N : ℝ) + 1))) * x i = ∑ i, x i := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, cells_sum N (climb (τ i) h), climb_after hh (hτ i)]
  ring

variable {B : Fin k → Matrix (Fin r) (Fin r) ℝ} (hB : ∀ i, (B i).PosSemidef) {τ : Fin k → ℝ}
  {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
include hB

lemma climbPrice_diff (A : Matrix (Fin r) (Fin r) ℝ) (s t : ℝ) :
    tracePair A ((climbPrice B hB τ hh hε).val t - (climbPrice B hB τ hh hε).val s) =
      ∑ i, (climb (τ i) h t - climb (τ i) h s) * tracePair A (B i) := by
  simp only [climbPrice]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, tracePair_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, tracePair_smul_right]

lemma climbPrice_zero (A : Matrix (Fin r) (Fin r) ℝ) :
    tracePair ((climbPrice B hB τ hh hε).val 0) A =
      ε * A.trace + ∑ i, climb (τ i) h 0 * tracePair A (B i) := by
  rw [tracePair_comm]
  simp only [climbPrice]
  rw [tracePair_add_right, tracePair_smul_right, tracePair_comm A 1, tracePair_one_left,
    tracePair_sum_right]
  congr 1
  exact Finset.sum_congr rfl fun i _ => tracePair_smul_right _ _ _

/-- **The cost dominates the weighted errors at the dates.** -/
lemma climbPrice_cost {S : PathSchedule r} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : PathMotion S P) {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P)
    (hτ : ∀ i, τ i ≤ 1) {X : Fin k → Matrix (Fin r) (Fin r) ℝ}
    (h0 : ∀ i, (secondMoment P D - X i).PosSemidef)
    (h1 : ∀ i, ∀ t, 0 ≤ t → t < τ i → (M.miss D t - X i).PosSemidef) :
    ∑ i, tracePair (B i) (X i) ≤ M.cost (climbPrice B hB τ hh hε) D := by
  have h2 := ((climbPrice B hB τ hh hε).integral_tendsto (M.miss_tame hD) (θ := 0) le_rfl
    zero_le_one).const_add (tracePair ((climbPrice B hB τ hh hε).val 0) (secondMoment P D))
  refine ge_of_tendsto' h2 fun N => ?_
  rw [← climb_cells hh N hτ fun i => tracePair (B i) (X i), climbPrice_zero hB]
  have h3 : 0 ≤ ε * (secondMoment P D).trace := mul_nonneg hε.le (secondMoment_psd hD).trace_nonneg
  have h4 : ∑ i, climb (τ i) h 0 * tracePair (B i) (X i) ≤
      ∑ i, climb (τ i) h 0 * tracePair (secondMoment P D) (B i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((tracePair_comm _ _).trans_le (tracePair_mono_left (h0 i) (hB i))) (climb_nonneg _ _ _)
  refine add_le_add (h4.trans (le_add_of_nonneg_left h3)) (Finset.sum_le_sum fun l _ => ?_)
  rw [climbPrice_diff hB, add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_or_ge ((l : ℝ) / ((N : ℝ) + 1)) (τ i) with h5 | h5
  · exact mul_le_mul_of_nonneg_left ((tracePair_comm _ _).trans_le
      (tracePair_mono_left (h1 i _ (by positivity) h5) (hB i))) (sub_nonneg.2 (climb_mono hh (cell_le N l)))
  · rw [climb_after hh h5, climb_after hh (h5.trans (cell_le N l)), sub_self, zero_mul, zero_mul]

/-- **The budget is at most the weighted bounds just before the dates.** -/
lemma climbPrice_budget (S : PathSchedule r) (hτ : ∀ i, τ i ≤ 1) :
    S.budget (climbPrice B hB τ hh hε) ≤
      ε * r + ∑ i, tracePair (B i) (1 - S.val (clip (τ i - h))) := by
  rw [S.budget_parts]
  have h2 := ((climbPrice B hB τ hh hε).integral_tendsto
    (Gentle.of_cont (continuous_const.sub S.cont) : Gentle fun t => 1 - S.val t) (θ := 1)
    zero_le_one le_rfl).const_add (tracePair ((climbPrice B hB τ hh hε).val 0) 1)
  refine le_of_tendsto' h2 fun N => ?_
  rw [← climb_cells hh N hτ fun i => tracePair (B i) (1 - S.val (clip (τ i - h))),
    climbPrice_zero hB, trace_one, Fintype.card_fin, add_assoc]
  refine add_le_add_right (add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_le_sum fun l _ => ?_)) _
  · rcases le_or_gt 0 (τ i - h) with h5 | h5
    · rw [climb_before hh h5, zero_mul, zero_mul]
    · have h6 : clip (τ i - h) = 0 := by
        rw [clip, max_eq_left ((min_le_right _ _).trans h5.le)]
      rw [h6, S.zero, sub_zero, tracePair_comm]
  · rw [climbPrice_diff hB]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) (τ i - h) with h5 | h5
    · rw [climb_before hh h5, climb_before hh ((cell_le N l).trans h5), sub_self, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (climb_mono hh (cell_le N l)))
      rw [tracePair_comm (B i)]
      refine tracePair_mono_left ?_ (hB i)
      rw [sub_sub_sub_cancel_left]
      refine S.mono _ _ ?_
      rw [← Nat.cast_add_one]
      exact max_le (by positivity) ((min_le_right _ _).trans h5.le)

end Band

#print axioms Band.climbPrice_budget
