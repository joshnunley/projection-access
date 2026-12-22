import Reveal
import Mathlib.Probability.Moments.Basic

/-! Exponential tails of the squared length and of linear forms of a Gaussian vector. -/

open MeasureTheory ProbabilityTheory Matrix Real

namespace Access.Exposure

variable {ι : Type*} [Fintype ι]

lemma integral_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, exp (t * x ^ 2) ∂(gaussianReal 0 1) = √(1 / (1 - 2 * t)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • exp (t * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(1 / 2 - t) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have : (1 / 2 - t) ≠ 0 := by linarith
  have h2 : (1 - 2 * t) ≠ 0 := by linarith
  field_simp

lemma integral_exp_dot {t : ℝ} (ht : t < 1 / 2) :
    ∫ z, exp (t * (z ⬝ᵥ z)) ∂(gv ι) = √(1 / (1 - 2 * t)) ^ Fintype.card ι := by
  have h : ∀ z : ι → ℝ, exp (t * (z ⬝ᵥ z)) = ∏ i, exp (t * z i ^ 2) := by
    intro z
    rw [← exp_sum, dotProduct, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [h, gv]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => exp (t * x ^ 2)), integral_exp_sq ht]

lemma integrable_exp_dot {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun z => exp (t * (z ⬝ᵥ z))) (gv ι) := by
  by_contra h
  have h1 := integral_exp_dot (ι := ι) ht
  rw [integral_undef h] at h1
  have : 0 < √(1 / (1 - 2 * t)) ^ Fintype.card ι :=
    pow_pos (Real.sqrt_pos.2 (by apply div_pos one_pos; linarith)) _
  linarith

/-- Exponential rate for the squared length of a Gaussian vector at ratio `s`. -/
noncomputable def rate (s : ℝ) : ℝ := (s - 1 - log s) / 2

lemma rate_pos {s : ℝ} (hs : 0 < s) (h1 : s ≠ 1) : 0 < rate s := by
  have := log_lt_sub_one_of_pos hs h1
  unfold rate; linarith

lemma chernoff_value {s : ℝ} (hs : 0 < s) (n : ℕ) :
    exp (-((s - 1) / (2 * s)) * (s * n)) * √(1 / (1 - 2 * ((s - 1) / (2 * s)))) ^ n =
      exp (-(n * rate s)) := by
  have h1 : 1 / (1 - 2 * ((s - 1) / (2 * s))) = s := by
    have : 1 - 2 * ((s - 1) / (2 * s)) = 1 / s := by field_simp; ring
    rw [this, one_div_one_div]
  have h2 : √s = exp (log s / 2) := by
    rw [Real.exp_half, exp_log hs]
  rw [h1, h2, ← exp_nat_mul, ← exp_add]
  congr 1
  unfold rate
  field_simp
  ring

lemma chi_upper {s : ℝ} (hs : 1 < s) :
    (gv ι).real {z | s * Fintype.card ι ≤ z ⬝ᵥ z} ≤ exp (-(Fintype.card ι * rate s)) := by
  have h0 : 0 < s := one_pos.trans hs
  have ht : (s - 1) / (2 * s) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  refine (measure_ge_le_exp_mul_mgf (X := fun z => z ⬝ᵥ z) (s * Fintype.card ι)
    (div_nonneg (by linarith) (by positivity)) (integrable_exp_dot ht)).trans ?_
  rw [mgf, integral_exp_dot ht, chernoff_value h0]

lemma chi_lower {s : ℝ} (h0 : 0 < s) (hs : s < 1) :
    (gv ι).real {z | z ⬝ᵥ z ≤ s * Fintype.card ι} ≤ exp (-(Fintype.card ι * rate s)) := by
  have ht : (s - 1) / (2 * s) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  refine (measure_le_le_exp_mul_mgf (X := fun z => z ⬝ᵥ z) (s * Fintype.card ι)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (integrable_exp_dot ht)).trans ?_
  rw [mgf, integral_exp_dot ht, chernoff_value h0]

/-- Moment generating function of a linear form. -/
lemma integral_exp_linear (a : ι → ℝ) :
    ∫ z, exp (z ⬝ᵥ a) ∂(gv ι) = exp (a ⬝ᵥ a / 2) := by
  have h : ∀ z : ι → ℝ, exp (z ⬝ᵥ a) = ∏ i, exp (a i * z i) := by
    intro z
    rw [← exp_sum, dotProduct]
    exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [h, gv]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (a i * x))]
  have h1 : ∀ i, ∫ x, exp (a i * x) ∂(gaussianReal 0 1) = exp (a i ^ 2 / 2) := by
    intro i
    have := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1)
      (by simp) (a i)
    simpa [mgf] using this
  simp_rw [h1]
  rw [← exp_sum, dotProduct, Finset.sum_div]
  exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)

lemma integrable_exp_linear (a : ι → ℝ) : Integrable (fun z => exp (z ⬝ᵥ a)) (gv ι) := by
  by_contra h
  have h1 := integral_exp_linear a
  rw [integral_undef h] at h1
  exact (exp_pos _).ne h1

end Access.Exposure

#print axioms Access.Exposure.chi_upper
#print axioms Access.Exposure.chi_lower
#print axioms Access.Exposure.integral_exp_linear
