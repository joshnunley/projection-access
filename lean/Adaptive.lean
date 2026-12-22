import Past
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Multivariate
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Adaptive.lean.
/-! Sums of Gaussian steps with adaptive coefficients. The coefficient of each step may depend on the earlier steps. The
exponential moments are those of a Gaussian variable with the realized variance. When the realized variance is constant,
the sum is a standard Gaussian vector. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Complex
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Simulate
open Access.Exposure (glue measurable_glue glue_lt glue_ge glue_law lintegral_glue)
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Independent standard Gaussian vectors. -/
def coins (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] : Measure (ℕ → Z) :=
  Measure.infinitePi fun _ => stdGaussian Z

instance : IsProbabilityMeasure (coins Z) := by unfold coins; infer_instance

/-- A sequence of vectors, each chosen from the earlier coins. -/
structure Predictable {V : Type*} [MeasurableSpace V] (a : ℕ → (ℕ → Z) → V) : Prop where
  meas : ∀ i, Measurable (a i)
  past : ∀ i ξ ζ, (∀ l < i, ξ l = ζ l) → a i ξ = a i ζ

theorem coin_law (i : ℕ) : (coins Z).map (fun ξ => ξ i) = stdGaussian Z := Measure.infinitePi_map_eval (fun _ : ℕ => stdGaussian Z) i

theorem exp_one (a : Z) : ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, z⟫ - ‖a‖ ^ 2 / 2)) ∂(stdGaussian Z) = 1 := by
  have h1 : (stdGaussian Z).map (fun z => ⟪a, z⟫) = gaussianReal 0 (‖a‖₊ ^ 2) := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have h2 := charFun_stdGaussian (E := Z) (t • a)
    rw [charFun_apply] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (h2.trans ?_)
    · simp only [real_inner_smul_right, real_inner_comm z a]; simp [mul_comm]
    · rw [norm_smul]; congr 1; push_cast; rw [Real.norm_eq_abs, mul_pow, ← ofReal_pow, sq_abs]; push_cast; ring
  have h3 : ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a, z⟫ - ‖a‖ ^ 2 / 2)) ∂(stdGaussian Z) = ∫⁻ x, ENNReal.ofReal (Real.exp (x - ‖a‖ ^ 2 / 2)) ∂(gaussianReal 0 (‖a‖₊ ^ 2)) := by
    rw [← h1, lintegral_map (by fun_prop) (by fun_prop)]
  have h4 := mgf_id_gaussianReal (μ := 0) (v := ‖a‖₊ ^ 2)
  have h5 := congrFun h4 1
  have h6 : Integrable (fun x => Real.exp (1 * x)) (gaussianReal 0 (‖a‖₊ ^ 2)) := integrable_exp_mul_gaussianReal 1
  rw [h3]
  have e (x : ℝ) : Real.exp (x - ‖a‖ ^ 2 / 2) = Real.exp (-(‖a‖ ^ 2 / 2)) * Real.exp (1 * x) := by rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (h6.const_mul _) (Eventually.of_forall fun x => by positivity), integral_const_mul]
  have h7 : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 (‖a‖₊ ^ 2)) = Real.exp (‖a‖ ^ 2 / 2) := by
    have : mgf id (gaussianReal 0 (‖a‖₊ ^ 2)) 1 = ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 (‖a‖₊ ^ 2)) := rfl
    rw [← this, h5]; simp
  rw [h7, ← Real.exp_add]; simp

variable {a : ℕ → (ℕ → Z) → Z}

theorem Predictable.glue_eq {V : Type*} [MeasurableSpace V] {a : ℕ → (ℕ → Z) → V} (ha : Predictable a) {i M : ℕ} (hi : i ≤ M) (ξ ζ : ℕ → Z) : a i (glue M (ξ, ζ)) = a i ξ :=
  ha.past i _ _ fun _ hl => glue_lt (hl.trans_le hi) _

/-- **Exponential moments of an adaptive sum.** -/
theorem exp_sum (ha : Predictable a) (M : ℕ) : ∫⁻ ξ, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range M, (⟪a i ξ, ξ i⟫ - ‖a i ξ‖ ^ 2 / 2))) ∂(coins Z) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hm (N : ℕ) : Measurable fun ξ : ℕ → Z => ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, (⟪a i ξ, ξ i⟫ - ‖a i ξ‖ ^ 2 / 2))) := by
      have := ha.meas; fun_prop
    rw [coins, lintegral_glue _ M (hm _), ← coins]
    refine Eq.trans (lintegral_congr fun ξ => ?_) ih
    have e (ζ : ℕ → Z) : ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (M + 1), (⟪a i (glue M (ξ, ζ)), glue M (ξ, ζ) i⟫ - ‖a i (glue M (ξ, ζ))‖ ^ 2 / 2))) =
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range M, (⟪a i ξ, ξ i⟫ - ‖a i ξ‖ ^ 2 / 2))) * ENNReal.ofReal (Real.exp (⟪a M ξ, ζ M⟫ - ‖a M ξ‖ ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ, ha.glue_eq le_rfl, glue_ge le_rfl]
      congr 3
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [ha.glue_eq hi.le, glue_lt hi]
    simp_rw [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    have h1 : ∫⁻ ζ : ℕ → Z, ENNReal.ofReal (Real.exp (⟪a M ξ, ζ M⟫ - ‖a M ξ‖ ^ 2 / 2)) ∂(coins Z) = ∫⁻ z, ENNReal.ofReal (Real.exp (⟪a M ξ, z⟫ - ‖a M ξ‖ ^ 2 / 2)) ∂(stdGaussian Z) := by
      rw [← coin_law M, lintegral_map (by fun_prop) (by fun_prop)]
    rw [h1, exp_one, mul_one]

/-- The characteristic function of an adaptive sum, for bounded realized variance. -/
theorem char_sum (ha : Predictable a) {C : ℝ} (M : ℕ) (hC : ∀ ξ, ∑ i ∈ Finset.range M, ‖a i ξ‖ ^ 2 ≤ C) :
    ∫ ξ, cexp (∑ i ∈ Finset.range M, ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ))) ∂(coins Z) = 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hm (N : ℕ) : Measurable fun ξ : ℕ → Z => cexp (∑ i ∈ Finset.range N, ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ))) := by
      have := ha.meas
      refine Complex.measurable_exp.comp (Finset.measurable_sum _ fun i _ => ?_)
      exact ((Complex.measurable_ofReal.comp (by fun_prop)).mul_const _).add (Complex.measurable_ofReal.comp (by fun_prop))
    have hint : Integrable (fun ξ : ℕ → Z => cexp (∑ i ∈ Finset.range (M + 1), ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ)))) (coins Z) := by
      refine (integrable_const (Real.exp (C / 2))).mono' (hm _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h1 := hC ξ
      have h2 : (∑ i ∈ Finset.range (M + 1), ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ)) : ℂ).re = (∑ i ∈ Finset.range (M + 1), ‖a i ξ‖ ^ 2) / 2 := by
        rw [Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; simp
      rw [h2]; linarith
    have hg : ((coins Z).prod (coins Z)).map (glue M) = coins Z := glue_law _ M
    have hint2 : Integrable (fun p : (ℕ → Z) × (ℕ → Z) => cexp (∑ i ∈ Finset.range (M + 1), ((⟪a i (glue M p), glue M p i⟫ : ℝ) * I + (‖a i (glue M p)‖ ^ 2 / 2 : ℝ)))) ((coins Z).prod (coins Z)) := by
      rw [← hg] at hint
      exact (integrable_map_measure (hm _).aestronglyMeasurable (measurable_glue M).aemeasurable).1 hint
    conv_lhs => rw [← hg]
    rw [integral_map (measurable_glue M).aemeasurable (hm _).aestronglyMeasurable, integral_prod _ hint2]
    have hC' (ξ : ℕ → Z) : ∑ i ∈ Finset.range M, ‖a i ξ‖ ^ 2 ≤ C := by
      have := hC ξ
      rw [Finset.sum_range_succ] at this
      linarith [sq_nonneg ‖a M ξ‖]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_)) (ih hC')
    have e (ζ : ℕ → Z) : cexp (∑ i ∈ Finset.range (M + 1), ((⟪a i (glue M (ξ, ζ)), glue M (ξ, ζ) i⟫ : ℝ) * I + (‖a i (glue M (ξ, ζ))‖ ^ 2 / 2 : ℝ))) =
        cexp (∑ i ∈ Finset.range M, ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ))) * cexp ((‖a M ξ‖ ^ 2 / 2 : ℝ)) * cexp ((⟪ζ M, a M ξ⟫ : ℝ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, Finset.sum_range_succ, ha.glue_eq le_rfl, glue_ge le_rfl, real_inner_comm (a M ξ)]
      have : ∑ i ∈ Finset.range M, (((⟪a i (glue M (ξ, ζ)), glue M (ξ, ζ) i⟫ : ℝ) : ℂ) * I + ((‖a i (glue M (ξ, ζ))‖ ^ 2 / 2 : ℝ) : ℂ)) =
          ∑ i ∈ Finset.range M, (((⟪a i ξ, ξ i⟫ : ℝ) : ℂ) * I + ((‖a i ξ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        rw [ha.glue_eq hi.le, glue_lt hi]
      rw [this]; congr 1; ring
    simp only
    simp_rw [e]
    rw [integral_const_mul]
    have h1 : ∫ ζ : ℕ → Z, cexp ((⟪ζ M, a M ξ⟫ : ℝ) * I) ∂(coins Z) = cexp (-‖a M ξ‖ ^ 2 / 2) := by
      rw [← charFun_stdGaussian, charFun_apply, ← coin_law M, integral_map (measurable_pi_apply M).aemeasurable (by fun_prop)]
    rw [h1, mul_assoc, ← Complex.exp_add]
    have : (((‖a M ξ‖ ^ 2 / 2 : ℝ) : ℂ)) + -(‖a M ξ‖ : ℂ) ^ 2 / 2 = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

section law
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F']

theorem char_const (ha : Predictable a) (M : ℕ) {c : ℝ} (hc : ∀ ξ, ∑ i ∈ Finset.range M, ‖a i ξ‖ ^ 2 = c) {f : (ℕ → Z) → ℝ} (hf : ∀ ξ, f ξ = ∑ i ∈ Finset.range M, ⟪a i ξ, ξ i⟫) :
    ∫ ξ, cexp (f ξ * I) ∂(coins Z) = cexp (-c / 2) := by
  have h := char_sum ha M fun ξ => (hc ξ).le
  have e (ξ : ℕ → Z) : cexp (∑ i ∈ Finset.range M, ((⟪a i ξ, ξ i⟫ : ℝ) * I + (‖a i ξ‖ ^ 2 / 2 : ℝ))) = cexp (f ξ * I) * cexp (c / 2) := by
    rw [← Complex.exp_add, hf, ← hc ξ, Finset.sum_add_distrib]; push_cast; rw [Finset.sum_mul, Finset.sum_div]
  simp_rw [e] at h
  rw [integral_mul_const] at h
  rw [neg_div, Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

/-- **An adaptive sum with constant variance is standard Gaussian.** -/
theorem law_one {X : (ℕ → Z) → F} (hX : Measurable X) (M : ℕ)
    (h : ∀ b, ∃ a : ℕ → (ℕ → Z) → Z, Predictable a ∧ (∀ ξ, ⟪b, X ξ⟫ = ∑ i ∈ Finset.range M, ⟪a i ξ, ξ i⟫) ∧ ∀ ξ, ∑ i ∈ Finset.range M, ‖a i ξ‖ ^ 2 = ‖b‖ ^ 2) :
    (coins Z).map X = stdGaussian F := by
  have : IsProbabilityMeasure ((coins Z).map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  refine Measure.ext_of_charFun (funext fun b => ?_)
  obtain ⟨a, ha, h1, h2⟩ := h b
  rw [charFun_stdGaussian, charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  have := char_const ha M h2 (f := fun ξ => ⟪X ξ, b⟫) fun ξ => by rw [real_inner_comm, h1]
  rw [this]; push_cast; rfl

/-- Two adaptive sums are independent and standard Gaussian when the joint variance is that of independent vectors. -/
theorem law_two {X : (ℕ → Z) → F} {Y : (ℕ → Z) → F'} (hX : Measurable X) (hY : Measurable Y) (M : ℕ)
    (h : ∀ b c, ∃ a : ℕ → (ℕ → Z) → Z, Predictable a ∧ (∀ ξ, ⟪b, X ξ⟫ + ⟪c, Y ξ⟫ = ∑ i ∈ Finset.range M, ⟪a i ξ, ξ i⟫) ∧ ∀ ξ, ∑ i ∈ Finset.range M, ‖a i ξ‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2) :
    (coins Z).map (fun ξ => (X ξ, Y ξ)) = (stdGaussian F).prod (stdGaussian F') := by
  have h1 : (coins Z).map X = stdGaussian F := law_one hX M fun b => by
    obtain ⟨a, ha, h1, h2⟩ := h b 0; exact ⟨a, ha, by simpa using h1, by simpa using h2⟩
  have h2 : (coins Z).map Y = stdGaussian F' := law_one hY M fun b => by
    obtain ⟨a, ha, h1, h2⟩ := h 0 b; exact ⟨a, ha, by simpa using h1, by simpa using h2⟩
  have h3 : IndepFun X Y (coins Z) := by
    refine (indepFun_iff_charFun_prod hX.aemeasurable hY.aemeasurable).2 fun t => ?_
    obtain ⟨a, ha, g1, g2⟩ := h t.fst t.snd
    rw [h1, h2, charFun_stdGaussian, charFun_stdGaussian, charFun_apply, integral_map (by fun_prop) (by fun_prop), ← Complex.exp_add]
    have := char_const ha M g2 (f := fun ξ => ⟪toLp 2 (X ξ, Y ξ), t⟫) fun ξ => by
      rw [WithLp.prod_inner_apply, real_inner_comm, real_inner_comm _ (Y ξ), ← g1]; rfl
    rw [this]; congr 1; push_cast; simp only [WithLp.fst, WithLp.snd]; ring
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h3, h1, h2]
end law
end Simulate
#print axioms Simulate.law_two
