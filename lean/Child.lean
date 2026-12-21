import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-! Child averaging even when the common multiplier depends on the entire
tree. X i is a test of the ith fresh increment. The integration is over
the probability space on which the path predictors were chosen. -/
noncomputable section
namespace Access.Tree
open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory
variable {ι Ω : Type} [Fintype ι] [Nonempty ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def average (X : ι → Ω → ℝ) (w : Ω) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i w

theorem centered_test {X T : Ω → ℝ} {a : ℝ}
    (hx : MemLp X 2 μ) (ht : AEStronglyMeasurable T μ)
    (hb : ∀ᵐ w ∂μ, ‖T w‖ ≤ a) :
    (∫ w, T w * (X w - ∫ u, X u ∂μ) ∂μ)^2 ≤ a^2 * variance X μ := by
  let Y := fun w => X w - ∫ u, X u ∂μ
  have hy : MemLp Y 2 μ := hx.sub (memLp_const _)
  have hb' : MemLp T 2 μ := MemLp.of_bound ht a hb
  let Z := fun w => T w * Y w
  have hz : MemLp Z 2 μ := by
    apply (hy.norm.const_mul a).mono' (ht.mul hy.aestronglyMeasurable)
    filter_upwards [hb] with w hw
    change ‖T w * Y w‖ ≤ a * ‖Y w‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hl := variance_nonneg Z μ
  rw [variance_eq_sub hz] at hl
  rw [variance_eq_integral hx.aemeasurable, ← integral_const_mul]
  apply (sub_nonneg.mp hl).trans
  apply integral_mono_ae hz.integrable_sq (hy.integrable_sq.const_mul _)
  filter_upwards [hb] with w hw
  change (T w * Y w)^2 ≤ a^2 * Y w ^ 2
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Real.norm_eq_abs] at hw
  simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2

theorem common_test {X : ι → Ω → ℝ} {T : Ω → ℝ} {m a b : ℝ}
    (hm : ∀ i, AEStronglyMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ w ∂μ, ‖X i w‖ ≤ b) (he : ∀ i, ∫ w, X i w ∂μ = m)
    (ind : iIndepFun X μ)
    (ht : AEStronglyMeasurable T μ) (ha : ∀ᵐ w ∂μ, ‖T w‖ ≤ a) :
    (∫ w, T w * (average X w - m) ∂μ)^2 ≤ a^2 * b^2 / Fintype.card ι := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hx (i) : MemLp (X i) 2 μ := MemLp.of_bound (hm i) b (hb i)
  have hv (i) : variance (X i) μ ≤ b^2 := by
    apply (variance_le_expectation_sq (hm i)).trans
    have h := integral_mono_ae (hx i).integrable_sq (integrable_const (μ := μ) (b^2)) (by
      filter_upwards [hb i] with w hw
      rw [Real.norm_eq_abs] at hw
      simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2)
    simpa using h
  have hi (i) : Integrable (X i) μ := (hx i).integrable (by norm_num)
  have hX : MemLp (average X) 2 μ :=
    (memLp_finsetSum univ fun i _ => hx i).const_mul _
  have hE : (∫ w, average X w ∂μ) = m := by
    unfold average
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    simp only [he, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']
  have hp : variance (average X) μ ≤ b^2 / Fintype.card ι := by
    unfold average
    rw [variance_const_mul]
    have e : (fun w => ∑ i, X i w) = ∑ i, X i := by ext; simp
    rw [e, IndepFun.variance_sum (fun i _ => hx i) (by intro i hi j hj h; exact ind.indepFun h)]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hv i) (sq_nonneg _)) ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    linarith
  rw [← hE, mul_div_assoc]
  exact (centered_test hX ht ha).trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

end Access.Tree
#print axioms Access.Tree.centered_test
#print axioms Access.Tree.common_test
