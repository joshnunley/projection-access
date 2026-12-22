import Micro
import Triangle
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Gaussian concentration around a set, by the interpolation argument of Maurey and Pisier.
Most points are near any set whose probability is not exponentially small. The constant is not
the best one. The first part, up to `difference_moment`, is taken from the companion of the paper
on Gaussian projection pursuit. -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal NNReal Topology Convolution

noncomputable section

namespace Access.Blow

theorem jensen_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  by_cases h : Integrable (fun x => Real.exp (f x)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _) hf h)
  · have hm : AEStronglyMeasurable (fun x => Real.exp (f x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable hf.1
    have : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ = ⊤ := by
      by_contra hne
      exact h ⟨hm, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr (lt_top_iff_ne_top.mpr hne)⟩
    rw [this]; exact le_top

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem map_dual_stdGaussian (L : StrongDual ℝ E) :
    (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]

theorem lintegral_exp_dual (L : StrongDual ℝ E) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (L y)) ∂(stdGaussian E) =
      ENNReal.ofReal (Real.exp (‖L‖ ^ 2 / 2)) := by
  have h : ∫⁻ y, ENNReal.ofReal (Real.exp (L y)) ∂(stdGaussian E) =
      ∫⁻ t, ENNReal.ofReal (Real.exp t) ∂(gaussianReal 0 (‖L‖ ^ 2).toNNReal) := by
    rw [← map_dual_stdGaussian, lintegral_map (by fun_prop) L.continuous.measurable]
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) 1
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) 1
  simp only [one_mul] at hi
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg ‖L‖)] using hm

/-- The rotated point and its velocity. -/
def arc (t : ℝ) (p : E × E) : E := Real.cos t • p.1 + Real.sin t • p.2
def vel (t : ℝ) (p : E × E) : E := -Real.sin t • p.1 + Real.cos t • p.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_deriv (p : E × E) (t : ℝ) : HasDerivAt (fun s => arc s p) (vel t p) t := by
  unfold arc vel
  exact ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)

theorem rotated_law (t : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => (arc t p, vel t p)) =
      (stdGaussian E).prod (stdGaussian E) := by
  have h := IsGaussian.map_rotation_eq_self (μ := stdGaussian E) (by simp) t
  convert h using 2
  funext p
  simp [ContinuousLinearMap.rotation_apply, arc, vel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_continuous : Continuous (fun q : ℝ × (E × E) => arc q.1 q.2) := by unfold arc; fun_prop
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem vel_continuous : Continuous (fun q : ℝ × (E × E) => vel q.1 q.2) := by unfold vel; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_chain {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => f (arc s p)) (fderiv ℝ f (arc t p) (vel t p)) t := by
  have h := (hf.differentiable one_ne_zero (arc t p)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun s => arc s p) t h (arc_deriv p t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_speed {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) :
    Continuous (fun t : ℝ => fderiv ℝ f (arc t p) (vel t p)) := by
  have h₀ : Continuous (fun t : ℝ => arc t p) := by unfold arc; fun_prop
  have h₂ : Continuous (fun t : ℝ => vel t p) := by unfold vel; fun_prop
  have h₁ : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact (Continuous.comp h₁ h₀).clm_apply h₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_between {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) (a b : ℝ) :
    ∫ t in a..b, fderiv ℝ f (arc t p) (vel t p) = f (arc b p) - f (arc a p) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => arc_chain hf p t)
    ((arc_speed hf p).intervalIntegrable _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_start (p : E × E) : arc 0 p = p.1 := by simp [arc]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_stop (p : E × E) : arc (Real.pi / 2) p = p.2 := by simp [arc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem arc_integral {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) :
    f p.2 - f p.1 = ∫ t in (0:ℝ)..(Real.pi / 2), fderiv ℝ f (arc t p) (vel t p) := by
  rw [arc_between hf p, arc_start, arc_stop]

/-- Exponential moment of the difference of two independent copies, smooth case. -/
theorem smooth_difference {f : E → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hL : LipschitzWith L f) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
  set γ := stdGaussian E
  set h : ℝ := Real.pi / 2 with hh
  have hpos : 0 < h := by positivity
  let ν : Measure ℝ := (ENNReal.ofReal h)⁻¹ • (volume.restrict (Ioc 0 h))
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top⟩
  let D : E → StrongDual ℝ E := fderiv ℝ f
  have hD : Continuous D := hf.continuous_fderiv one_ne_zero
  let G (q : ℝ × (E × E)) : ℝ := h * D (arc q.1 q.2) (vel q.1 q.2)
  have hG : Continuous G := by
    have h₁ : Continuous (fun q : ℝ × (E × E) => D (arc q.1 q.2)) := hD.comp arc_continuous
    exact continuous_const.mul (h₁.clm_apply vel_continuous)
  have hint (p : E × E) : f p.2 - f p.1 = ∫ t, G (t, p) ∂ν := by
    have hi := arc_integral hf p
    rw [← hh, intervalIntegral.integral_of_le hpos.le] at hi
    rw [integral_smul_measure, integral_const_mul, ← hi, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpos.le, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  have hpt (p : E × E) : ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (G (t, p))) ∂ν := by
    rw [hint p]
    apply jensen_exp
    have hc : Continuous (fun t => G (t, p)) := hG.comp (continuous_id.prodMk continuous_const)
    exact ((hc.integrableOn_Icc (a := 0) (b := h)).mono_set Ioc_subset_Icc_self).smul_measure
      (by simpa using hpos)
  have hm : Measurable (fun q : ℝ × (E × E) => ENNReal.ofReal (Real.exp (G q))) :=
    (Real.continuous_exp.comp hG).measurable.ennreal_ofReal
  have hslice (t : ℝ) : ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
    have hr : Measurable (fun p : E × E => ENNReal.ofReal (Real.exp ((h • D p.1) p.2))) := by
      have : Continuous (fun p : E × E => (h • D p.1) p.2) :=
        ((hD.comp continuous_fst).const_smul h).clm_apply continuous_snd
      exact (Real.continuous_exp.comp this).measurable.ennreal_ofReal
    have hmap : Measurable (fun p : E × E => (arc t p, vel t p)) := by
      unfold arc vel; fun_prop
    calc ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ)
        = ∫⁻ p, ENNReal.ofReal (Real.exp ((h • D p.1) p.2)) ∂(γ.prod γ) := by
          conv_rhs => rw [← rotated_law (E := E) t]
          rw [lintegral_map hr hmap]
          rfl
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp ((h • D x) y)) ∂γ ∂γ :=
          lintegral_prod _ hr.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) ∂γ := by
          apply lintegral_mono
          intro x
          change ∫⁻ y, ENNReal.ofReal (Real.exp ((h • D x) y)) ∂γ ≤ _
          rw [lintegral_exp_dual]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hb : ‖D x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow, hh]
          have := pow_le_pow_left₀ (norm_nonneg _) hb 2
          nlinarith [sq_nonneg Real.pi]
      _ = _ := by simp
  calc ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂(γ.prod γ)
      ≤ ∫⁻ p, ∫⁻ t, ENNReal.ofReal (Real.exp (G (t, p))) ∂ν ∂(γ.prod γ) := lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ) ∂ν :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) ∂ν := lintegral_mono hslice
    _ = _ := by simp

/-- A Lipschitz function is a uniform limit of smooth functions with the same constant. -/
theorem mollify {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ ∀ x, |g x - f x| ≤ L * δ := by
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let vol : Measure E := volume
  let g := φ.normed vol ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol] f
  have hc := hL.continuous
  have hsupp : HasCompactSupport (φ.normed vol) := φ.hasCompactSupport_normed
  have hex (x : E) : Integrable (fun t => φ.normed vol t • f (x - t)) vol := by
    have := (hsupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed
      (hc.locallyIntegrable (μ := vol))) x
    exact this
  refine ⟨g, hsupp.contDiff_convolution_left _ φ.contDiff_normed hc.locallyIntegrable, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : g x - g y = ∫ t, φ.normed vol t • (f (x - t) - f (y - t)) ∂vol := by
      simp only [smul_sub]
      rw [integral_sub (hex x) (hex y)]
      rfl
    rw [Real.dist_eq, e, ← Real.norm_eq_abs]
    calc ‖∫ t, φ.normed vol t • (f (x - t) - f (y - t)) ∂vol‖
        ≤ ∫ t, φ.normed vol t * (L * dist x y) ∂vol := by
          apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
          refine Eventually.of_forall fun t => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
          have := hL.dist_le_mul (x - t) (y - t)
          rwa [dist_sub_right, Real.dist_eq] at this
      _ = L * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    rw [← Real.dist_eq]
    apply φ.dist_normed_convolution_le hc.aestronglyMeasurable
    intro y hy
    exact (hL.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le L.2)

theorem difference_moment {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
  set I := ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E))
  have key (δ : ℝ) (hδ : 0 < δ) :
      I ≤ ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8)) := by
    obtain ⟨g, hg, hl, hd⟩ := mollify hL hδ
    calc I ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (2 * L * δ)) *
          ENNReal.ofReal (Real.exp (g p.2 - g p.1)) ∂((stdGaussian E).prod (stdGaussian E)) := by
          apply lintegral_mono
          intro p
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have h₁ := abs_le.mp (hd p.1)
          have h₂ := abs_le.mp (hd p.2)
          linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      _ = ENNReal.ofReal (Real.exp (2 * L * δ)) *
          ∫⁻ p, ENNReal.ofReal (Real.exp (g p.2 - g p.1)) ∂((stdGaussian E).prod (stdGaussian E)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (2 * L * δ)) * ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) :=
          mul_le_mul_right (smooth_difference hg hl) _
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)))) := by
    have : Continuous (fun δ : ℝ =>
        ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := this.tendsto 0
    simp only [mul_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

/-- Few points are far from a set of substantial probability. -/
theorem blowup {A : Set E} (hA : MeasurableSet A) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussian E A * stdGaussian E {x | s ≤ Metric.infDist x A} ≤
      ENNReal.ofReal (Real.exp (-(2 * s ^ 2 / Real.pi ^ 2))) := by
  have hπ := Real.pi_pos
  set t : ℝ := 4 * s / Real.pi ^ 2 with ht
  have t0 : 0 ≤ t := by positivity
  let f : E → ℝ := fun x => t * Metric.infDist x A
  have hf : LipschitzWith t.toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ t0, ← mul_sub, abs_mul, abs_of_nonneg t0, ← Real.dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ t0
    simpa using (Metric.lipschitz_infDist_pt A).dist_le_mul x y
  have h1 := difference_moment hf
  rw [Real.coe_toNNReal _ t0] at h1
  set B : Set E := {x | s ≤ Metric.infDist x A} with hB
  have mB : MeasurableSet B := measurableSet_le measurable_const
    (Metric.continuous_infDist_pt A).measurable
  have h2 : ENNReal.ofReal (Real.exp (t * s)) * (stdGaussian E A * stdGaussian E B) ≤
      ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1))
        ∂((stdGaussian E).prod (stdGaussian E)) := by
    rw [← Measure.prod_prod, ← setLIntegral_const]
    refine (setLIntegral_mono_ae' (hA.prod mB) (Eventually.of_forall fun p hp => ?_)).trans
      (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 : f p.1 = 0 := by simp only [f]; rw [Metric.infDist_zero_of_mem hp.1, mul_zero]
    rw [h3, sub_zero]
    exact mul_le_mul_of_nonneg_left hp.2 t0
  have h4 := h2.trans h1
  have h5 : ENNReal.ofReal (Real.exp (-(t * s))) * ENNReal.ofReal (Real.exp (t * s)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal (Real.exp (-(t * s))) * (ENNReal.ofReal (Real.exp (t * s)) *
        (stdGaussian E A * stdGaussian E B)) := by rw [← mul_assoc, h5, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * s))) *
        ENNReal.ofReal (Real.exp (Real.pi ^ 2 * t ^ 2 / 8)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [ht]
      field_simp
      ring

section matrices
open Exposure
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A point of Euclidean space as a matrix. -/
def toMat (x : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ := fun i j => x (i, j)

omit [Fintype ι] [Fintype κ] in
lemma measurable_toMat : Measurable (toMat : EuclideanSpace ℝ (ι × κ) → Matrix ι κ ℝ) :=
  measurable_matrix fun i j => by unfold toMat; fun_prop

lemma toMat_law : (stdGaussian (EuclideanSpace ℝ (ι × κ))).map toMat = gmat ι κ := by
  let μ : Measure (ι → κ → ℝ) := (stdGaussian (EuclideanSpace ℝ (ι × κ))).map toMat
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_toMat.aemeasurable
  refine ext_char (μ := μ) (ν := gm ι κ) fun a => ?_
  rw [char_gm]
  refine (integral_map (φ := (toMat : _ → ι → κ → ℝ)) measurable_toMat.aemeasurable
    (continuous_char a).aestronglyMeasurable).trans ?_
  have h := charFun_stdGaussian (E := EuclideanSpace ℝ (ι × κ))
    (WithLp.toLp 2 fun p : ι × κ => a p.1 p.2)
  rw [charFun_apply] at h
  have e1 : ∀ x : EuclideanSpace ℝ (ι × κ), (∑ i, toMat x i ⬝ᵥ a i : ℝ) =
      inner ℝ x (WithLp.toLp 2 fun p : ι × κ => a p.1 p.2) := fun x => by
    simp only [PiLp.inner_apply, toMat, dotProduct, Fintype.sum_prod_type, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e2 : ‖(WithLp.toLp 2 fun p : ι × κ => a p.1 p.2 : EuclideanSpace ℝ (ι × κ))‖ ^ 2 =
      ∑ i, a i ⬝ᵥ a i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, Fintype.sum_prod_type, sq]
  simp_rw [e1]
  rw [h]
  congr 2
  rw [← e2]
  push_cast
  rfl

/-- Few matrices are far from every member of a set of substantial probability. -/
theorem blowup_mat {A : Set (Matrix ι κ ℝ)} (hA : MeasurableSet A) {s : ℝ} (hs : 0 ≤ s) :
    gmat ι κ A * gmat ι κ {X | ∀ Y ∈ A, s ^ 2 ≤ ∑ i, (X i - Y i) ⬝ᵥ (X i - Y i)} ≤
      ENNReal.ofReal (Real.exp (-(2 * s ^ 2 / Real.pi ^ 2))) := by
  rcases A.eq_empty_or_nonempty with h | ⟨Y₀, hY₀⟩
  · rw [h, measure_empty, zero_mul]; exact zero_le
  have mA : MeasurableSet (toMat ⁻¹' A : Set (EuclideanSpace ℝ (ι × κ))) := measurable_toMat hA
  have hne : (toMat ⁻¹' A : Set (EuclideanSpace ℝ (ι × κ))).Nonempty :=
    ⟨WithLp.toLp 2 fun p => Y₀ p.1 p.2, hY₀⟩
  have h1 : gmat ι κ A = stdGaussian (EuclideanSpace ℝ (ι × κ)) (toMat ⁻¹' A) := by
    rw [← toMat_law, Measure.map_apply measurable_toMat hA]
  let e : EuclideanSpace ℝ (ι × κ) ≃ᵐ Matrix ι κ ℝ :=
    { toFun := toMat
      invFun := fun M => WithLp.toLp 2 fun p => M p.1 p.2
      left_inv := fun x => rfl
      right_inv := fun M => rfl
      measurable_toFun := measurable_toMat
      measurable_invFun := by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun p => ?_)
        exact measurable_entry measurable_id p.1 p.2 }
  have h2 : ∀ S : Set (Matrix ι κ ℝ),
      gmat ι κ S = stdGaussian (EuclideanSpace ℝ (ι × κ)) (toMat ⁻¹' S) := fun S => by
    rw [← toMat_law]
    exact e.map_apply S
  rw [h1, h2]
  refine le_trans (mul_le_mul_right (measure_mono fun x hx => ?_) _) (blowup mA hs)
  refine (Metric.le_infDist hne).2 fun y hy => ?_
  have h3 := hx (toMat y) hy
  rw [EuclideanSpace.dist_eq]
  refine Real.le_sqrt_of_sq_le (h3.trans_eq ?_)
  simp only [dotProduct, Fintype.sum_prod_type, toMat, Pi.sub_apply, Real.dist_eq, sq,
    abs_mul_abs_self]

end matrices

end Access.Blow

#print axioms Access.Blow.blowup_mat
