import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

-- Copied from the empty-bands companion, commit 454d7fe, lean/Isogauss.lean.

/-! Centered Gaussian variables indexed by a Hilbert space, with covariance the inner product, and
a Brownian motion. The construction follows the module `Isonormal` of the repository
gaussian-projection-pursuit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal NNReal
namespace Band

section Char
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma mean_norm_le (f : Lp ℝ 2 P) : ∫ ω, ‖f ω‖ ∂P ≤ ‖f‖ := by
  have hf := Lp.aestronglyMeasurable f
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two hf)

/-- The characteristic function of a square integrable variable. -/
def wave (f : Lp ℝ 2 P) (t : ℝ) : ℂ := ∫ ω, Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ)) ∂P

lemma wave_int (f : Lp ℝ 2 P) (t : ℝ) :
    Integrable (fun ω => Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ))) P := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · have h1 : Continuous fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) := by fun_prop
    exact h1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma wave_close (f g : Lp ℝ 2 P) (t : ℝ) : ‖wave f t - wave g t‖ ≤ |t| * ‖f - g‖ := by
  rw [wave, wave, ← integral_sub (wave_int f t) (wave_int g t)]
  have h1 : Integrable (fun ω => |t| * ‖(f - g) ω‖) P :=
    ((Lp.memLp (f - g)).integrable one_le_two).norm.const_mul _
  refine (norm_integral_le_of_norm_le h1 ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub f g] with ω hω
    rw [hω, Pi.sub_apply]
    have e : Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((t * g ω : ℝ) : ℂ)) =
        Complex.exp (((t * g ω : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * (f ω - g ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one, mul_comm ((t * g ω : ℝ) : ℂ) Complex.I]
      congr 2
      push_cast; ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mean_norm_le _) (abs_nonneg t)

lemma wave_continuous (t : ℝ) : Continuous fun f : Lp ℝ 2 P => wave f t := by
  refine LipschitzWith.continuous (K := ⟨|t|, abs_nonneg t⟩)
    (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [dist_eq_norm, dist_eq_norm]; exact wave_close f g t

end Char

section Build
variable {ι : Type*}

/-- Independent standard Gaussians. -/
def white (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (white ι) := by unfold white; infer_instance

lemma white_eval (i : ι) :
    MeasurePreserving (fun ω : ι → ℝ => ω i) (white ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi _ i

lemma white_memLp (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (white ι) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (white_eval i)

/-- A coordinate. -/
def axis (i : ι) : Lp ℝ 2 (white ι) := (white_memLp i).toLp _

lemma white_indep : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (white ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x)
    fun _ => measurable_id

lemma white_mean (i : ι) : ∫ ω, ω i ∂(white ι) = 0 := by
  have h1 : ∫ x, x ∂((white ι).map fun ω => ω i) = ∫ ω, ω i ∂(white ι) :=
    integral_map (white_eval i).measurable.aemeasurable (by fun_prop)
  rw [← h1, (white_eval i).map_eq, integral_id_gaussianReal]

lemma axis_inner (i j : ι) : ⟪axis i, axis j⟫ = ∫ ω, ω i * ω j ∂(white ι) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(white_memLp i).coeFn_toLp, (white_memLp j).coeFn_toLp] with ω h1 h2
  rw [axis, axis, h1, h2]
  simp [mul_comm]

lemma axis_orthonormal : Orthonormal ℝ (axis : ι → Lp ℝ 2 (white ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [axis_inner]
  split_ifs with h
  · subst h
    have h1 : ∫ x, x * x ∂((white ι).map fun ω => ω i) = ∫ ω, ω i * ω i ∂(white ι) :=
      integral_map (white_eval i).measurable.aemeasurable (by fun_prop)
    rw [← h1, (white_eval i).map_eq]
    have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at h2
    simp only [id_eq, integral_id_gaussianReal, Pi.pow_apply] at h2
    simpa [pow_two] using h2
  · have h1 := (white_indep.indepFun h).integral_fun_mul_eq_mul_integral
      (white_memLp i).aestronglyMeasurable (white_memLp j).aestronglyMeasurable
    rw [h1, white_mean, zero_mul]

lemma wave_sum (s : Finset ι) (c : ι → ℝ) (t : ℝ) : wave (∑ i ∈ s, c i • axis i) t =
    Complex.exp (-((t ^ 2 * (∑ i ∈ s, c i ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : (∑ i ∈ s, c i • axis i : Lp ℝ 2 (white ι)) =ᵐ[white ι]
      fun ω => ∑ i ∈ s, c i * ω i := by
    have h2 : ∀ i ∈ s, (c i • axis i : Lp ℝ 2 (white ι)) =ᵐ[white ι] fun ω => c i * ω i :=
      fun i _ => by
        filter_upwards [Lp.coeFn_smul (c i) (axis i), (white_memLp i).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, axis, h4, smul_eq_mul]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [(ae_ball_iff s.countable_toSet).2 h2] with ω h6
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl h6
  have hcm : ∀ i : ι, Measurable fun ω : ι → ℝ => c i * ω i := fun i =>
    (measurable_const_mul (c i)).comp (measurable_pi_apply i)
  have h2 : wave (∑ i ∈ s, c i • axis i) t =
      charFun ((white ι).map fun ω => ∑ i ∈ s, c i * ω i) t := by
    have hm : Measurable fun ω : ι → ℝ => ∑ i ∈ s, c i * ω i :=
      Finset.measurable_fun_sum _ fun i _ => hcm i
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), wave]
    refine integral_congr_ae ?_
    filter_upwards [h1] with ω hω
    rw [hω, mul_comm Complex.I]
    simp
  have h3 : iIndepFun (fun (i : ι) (ω : ι → ℝ) => c i * ω i) (white ι) :=
    white_indep.comp (fun i x => c i * x) fun i => measurable_const_mul (c i)
  rw [h2, (h3.restrict s).charFun_map_fun_finsetSum_eq_prod fun i _ => (hcm i).aemeasurable]
  have h4 : ∀ i : ι, charFun ((white ι).map fun ω => c i * ω i) t =
      Complex.exp (-((t ^ 2 * c i ^ 2 / 2 : ℝ) : ℂ)) := fun i => by
    have h5 : (white ι).map (fun ω => c i * ω i) = (gaussianReal 0 1).map (c i * ·) := by
      rw [← (white_eval i).map_eq, Measure.map_map (measurable_const_mul _)
        (white_eval i).measurable]
      rfl
    rw [h5, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp
    ring
  rw [Finset.prod_apply]
  refine (Finset.prod_congr rfl fun i _ => h4 i).trans ?_
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]

end Build

/-- Gaussian variables indexed by a Hilbert space. -/
theorem exists_isogauss (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      ∀ h t, wave (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let V := (axis_orthonormal (ι := w)).orthogonalFamily
  let Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 (white w) := V.linearIsometry.comp b.repr.toLinearIsometry
  have hb : ∀ i : w, Ψ (b i) = axis i := fun i => by
    change V.linearIsometry (b.repr (b i)) = _
    rw [b.repr_self, V.linearIsometry_apply_single]
    simp
  refine ⟨w → ℝ, inferInstance, white w, inferInstance, Ψ, fun h t => ?_⟩
  have h1 := b.hasSum_repr h
  have h2 : Tendsto (fun s : Finset w => wave (Ψ (∑ i ∈ s, b.repr h i • b i)) t) atTop
      (𝓝 (wave (Ψ h) t)) := (((wave_continuous t).comp Ψ.continuous).tendsto h).comp h1
  have h3 : Tendsto (fun s : Finset w => Complex.exp
      (-((t ^ 2 * ‖∑ i ∈ s, b.repr h i • b i‖ ^ 2 / 2 : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hc : Continuous fun x : H => Complex.exp (-((t ^ 2 * ‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      fun_prop
    exact (hc.tendsto h).comp h1
  refine tendsto_nhds_unique h2 (h3.congr fun s => ?_)
  have e : ‖∑ i ∈ s, b.repr h i • b i‖ ^ 2 = ∑ i ∈ s, b.repr h i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [pow_two]
  rw [e, map_sum, ← wave_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb]

section Process
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Type*}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 P}
  (hΨ : ∀ h t, wave (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))
include hΨ

lemma isogauss_law (h : H) : P.map (Ψ h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  have hm : Measurable (Ψ h) := (Lp.stronglyMeasurable _).measurable
  have := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 := hΨ h t
  have e : ∀ ω : Ω, ((⟪Ψ h ω, t⟫ : ℝ) : ℂ) * Complex.I =
      Complex.I * ((t * Ψ h ω : ℝ) : ℂ) := fun ω => by simp [mul_comm]
  simp_rw [e]
  rw [wave] at h1
  rw [h1]
  congr 1
  push_cast
  simp
  ring

lemma isogauss_mean (h : H) : ∫ ω, Ψ h ω ∂P = 0 := by
  have hm : Measurable (Ψ h) := (Lp.stronglyMeasurable _).measurable
  have h1 : ∫ x, x ∂(P.map (Ψ h)) = ∫ ω, Ψ h ω ∂P := integral_map hm.aemeasurable (by fun_prop)
  rw [← h1, isogauss_law hΨ, integral_id_gaussianReal]

lemma isogauss_cov (g h : H) : cov[Ψ g, Ψ h; P] = ⟪g, h⟫ := by
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), isogauss_mean hΨ, zero_mul, sub_zero,
    ← Ψ.inner_map_map, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [mul_comm]

lemma isogauss_process : IsGaussianProcess (fun h => (Ψ h : Ω → ℝ)) P where
  hasGaussianLaw I := by
    classical
    have hm : Measurable fun ω => I.restrict fun h => Ψ h ω :=
      measurable_pi_iff.2 fun i => (Lp.stronglyMeasurable _).measurable
    refine ⟨isGaussian_of_map_eq_gaussianReal fun L =>
      ⟨0, ‖∑ i : I, L (Pi.single i 1) • (i : H)‖₊ ^ 2, ?_⟩⟩
    rw [Measure.map_map L.continuous.measurable hm, ← isogauss_law hΨ]
    refine Measure.map_congr ?_
    have h2 : ∀ i ∈ (Finset.univ : Finset I), Ψ (L (Pi.single i 1) • (i : H)) =ᵐ[P]
        fun ω => L (Pi.single i 1) * Ψ (i : H) ω := fun i _ => by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (L (Pi.single i 1)) (Ψ (i : H))] with ω a1
      rw [a1, Pi.smul_apply, smul_eq_mul]
    rw [map_sum]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : I => Ψ (L (Pi.single i 1) • (i : H)),
      (ae_ball_iff (Finset.univ : Finset I).countable_toSet).2 h2] with ω a1 a2
    rw [a1, Finset.sum_apply, Function.comp_apply]
    have e : (I.restrict fun h => Ψ h ω : I → ℝ) =
        ∑ i : I, Ψ (i : H) ω • (Pi.single i 1 : I → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [a2 i hi, map_smul, smul_eq_mul, mul_comm]

end Process

/-- The indicator of the interval from zero to `x`. -/
def stair (x : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := x)) (by simp) 1

lemma stair_inner {x y : ℝ≥0} (hxy : x ≤ y) : ⟪stair x, stair y⟫ = x := by
  rw [stair, stair, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ (by simp)
    (by simp), Ioc_inter_Ioc, sup_idem, min_eq_left (by exact_mod_cast hxy)]
  simp

/-- **There is a Brownian motion**, in the sense of finite dimensional laws. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (B t)) ∧
      IsPreBrownianReal B P := by
  obtain ⟨Ω, m, P, hP, Ψ, hΨ⟩ := exists_isogauss (Lp ℝ 2 (volume : Measure ℝ))
  refine ⟨Ω, m, P, hP, fun t => Ψ (stair t), fun t => (Lp.stronglyMeasurable _).measurable,
    IsGaussianProcess.isPreBrownianReal_of_covariance ((isogauss_process hΨ).comp_right stair)
      (fun t => isogauss_mean hΨ _) fun s t hst => ?_⟩
  rw [isogauss_cov hΨ, stair_inner hst]

end Band

#print axioms Band.exists_isogauss
#print axioms Band.exists_brownian
