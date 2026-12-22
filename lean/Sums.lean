import Past
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.SubGaussian

/-! Weighted sums of Gaussian columns, and a bound for their empirical characteristic
function given the past. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma dual_eq_dot (L : StrongDual ℝ (ι → ℝ)) [DecidableEq ι] (x : ι → ℝ) :
    L x = x ⬝ᵥ fun i => L (Pi.single i 1) := by
  have h : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

lemma continuous_vec_char (t : ι → ℝ) :
    Continuous fun x : ι → ℝ => cexp ((x ⬝ᵥ t : ℝ) * I) := by
  unfold dotProduct; fun_prop

lemma charFunDual_dot (μ : Measure (ι → ℝ)) (L : StrongDual ℝ (ι → ℝ)) [DecidableEq ι] :
    charFunDual μ L = ∫ x, cexp ((x ⬝ᵥ fun i => L (Pi.single i 1) : ℝ) * I) ∂μ := by
  rw [charFunDual_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg (fun t : ℝ => cexp ((t : ℂ) * I)) (dual_eq_dot L x))

/-- Finite measures on vectors agree when their characteristic integrals agree. -/
lemma ext_vec {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : ι → ℝ, ∫ x, cexp ((x ⬝ᵥ t : ℝ) * I) ∂μ = ∫ x, cexp ((x ⬝ᵥ t : ℝ) * I) ∂ν) :
    μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_dot, charFunDual_dot]
  exact h _

lemma char_gv_smul (c : ℝ) (t : ι → ℝ) :
    ∫ x, cexp ((x ⬝ᵥ t : ℝ) * I) ∂((gv ι).map (c • ·)) =
      cexp (-((c ^ 2 * (t ⬝ᵥ t) : ℝ) : ℂ) / 2) := by
  rw [integral_map (by fun_prop) (continuous_vec_char t).aestronglyMeasurable]
  have h : ∀ x : ι → ℝ, (c • x) ⬝ᵥ t = x ⬝ᵥ (c • t) := fun x => by
    rw [smul_dotProduct, dotProduct_smul]
  simp_rw [h, char_gv]
  congr 4
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- A weighted sum of independent Gaussian columns. -/
lemma law_sum (K : Finset ℕ) (a : ℕ → ℝ) :
    (noise ι κ).map (fun ξ => ∑ k ∈ K, a k • (ξ k).2) =
      (gv ι).map (√(∑ k ∈ K, a k ^ 2) • ·) := by
  classical
  have hind : iIndepFun (fun k (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) => a k • (ξ k).2) (noise ι κ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (gv κ).prod (gv ι))
      (X := fun k x => a k • x.2) (fun _ => by fun_prop)
  have hm : Measurable fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) => ∑ k ∈ K, a k • (ξ k).2 := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := noise ι κ) hm.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := gv ι)
    (f := (√(∑ k ∈ K, a k ^ 2) • ·)) (by fun_prop)
  apply Measure.ext_of_charFunDual
  ext L
  have h1 := congrFun (iIndepFun.charFunDual_map_fun_finsetSum_eq_prod (s := K)
    (fun k _ => (by fun_prop : Measurable fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) =>
      a k • (ξ k).2).aemeasurable) (hind.restrict _)) L
  rw [h1, Finset.prod_apply, charFunDual_dot, char_gv_smul]
  set t : ι → ℝ := fun i => L (Pi.single i 1)
  have h2 : ∀ k, charFunDual ((noise ι κ).map fun ξ => a k • (ξ k).2) L =
      cexp (-((a k ^ 2 * (t ⬝ᵥ t) : ℝ) : ℂ) / 2) := by
    intro k
    have e : (noise ι κ).map (fun ξ => a k • (ξ k).2) = (gv ι).map (a k • ·) := by
      rw [← noise_snd (κ := κ) k, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [e, charFunDual_dot, char_gv_smul]
  simp_rw [h2]
  rw [← Complex.exp_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
  congr 1
  rw [ofReal_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_div]

lemma cos_gauss (x s : ℝ) :
    ∫ z, Real.cos (x + s * z) ∂(gaussianReal 0 1) = Real.exp (-(s ^ 2) / 2) * Real.cos x := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) s
  rw [charFun_apply_real] at h
  have hi : Integrable (fun z : ℝ => cexp ((x : ℂ) * I) * cexp (s * z * I)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul,
      show (s : ℂ) * z * I = ((s * z : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have h2 : ∀ z : ℝ, Real.cos (x + s * z) = (cexp ((x : ℂ) * I) * cexp (s * z * I)).re := by
    intro z
    rw [← Complex.exp_add, ← add_mul, show (x : ℂ) + s * z = ((x + s * z : ℝ) : ℂ) by push_cast; rfl,
      exp_ofReal_mul_I_re]
  simp_rw [h2]
  refine (reCLM.integral_comp_comm hi).trans ?_
  have h3 : ∫ z : ℝ, cexp ((x : ℂ) * I) * cexp (s * z * I) ∂(gaussianReal 0 1) =
      cexp ((x : ℂ) * I) * ((Real.exp (-(s ^ 2) / 2) : ℝ) : ℂ) := by
    rw [integral_const_mul, h]
    congr 1
    push_cast
    congr 1
    simp; ring
  rw [h3]
  simp only [reCLM_apply, re_mul_ofReal, exp_ofReal_mul_I_re]
  ring

/-- Hoeffding bound for an empirical characteristic integral with fixed shifts. -/
lemma hoeffding_gv (x : ι → ℝ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (gv ι) {z | t * Fintype.card ι ≤ |∑ i, (Real.cos (x i + s * z i) -
      Real.exp (-(s ^ 2) / 2) * Real.cos (x i))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(Fintype.card ι * t ^ 2 / 2))) := by
  let Y : ι → ℝ → ℝ := fun i z => Real.cos (x i + s * z) - Real.exp (-(s ^ 2) / 2) * Real.cos (x i)
  have hY : ∀ i, HasSubgaussianMGF (Y i) 1 (gaussianReal 0 1) := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (X := fun z => Real.cos (x i + s * z))
      (μ := gaussianReal 0 1) (a := -1) (b := 1) (by fun_prop)
      (Filter.Eventually.of_forall fun z => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    rw [cos_gauss] at h
    have e : (‖(1 : ℝ) - -1‖₊ / 2) ^ 2 = 1 := by
      have : ‖(1 : ℝ) - -1‖₊ = 2 := by
        ext; norm_num
      rw [this]; simp
    rwa [e] at h
  have hind : iIndepFun (fun i (z : ι → ℝ) => Y i (z i)) (gv ι) :=
    iIndepFun_pi (X := Y) fun i => by unfold Y; fun_prop
  have hY' : ∀ i, HasSubgaussianMGF (fun z : ι → ℝ => Y i (z i)) 1 (gv ι) := by
    intro i
    have hp := measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i
    have := hY i
    rw [← hp.map_eq] at this
    exact HasSubgaussianMGF.of_map (Y := fun z : ι → ℝ => z i)
      (measurable_pi_apply i).aemeasurable this
  have hcard : (0 : ℝ) ≤ t * Fintype.card ι := by positivity
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (c := fun _ => 1) (s := Finset.univ)
    (fun i _ => hY' i) hcard
  have hind2 : iIndepFun (fun i (z : ι → ℝ) => -Y i (z i)) (gv ι) :=
    iIndepFun_pi (X := fun i z => -Y i z) fun i => by unfold Y; fun_prop
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2 (c := fun _ => 1) (s := Finset.univ)
    (fun i _ => (hY' i).neg) hcard
  have hval : Real.exp (-(t * Fintype.card ι) ^ 2 / (2 * ∑ i : ι, ((1 : NNReal) : ℝ))) ≤
      Real.exp (-(Fintype.card ι * t ^ 2 / 2)) := by
    rw [Real.exp_le_exp]
    simp only [NNReal.coe_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
    · rw [h0]; simp
    · apply le_of_eq; field_simp
  push_cast at h1 h2
  have hsub : {z : ι → ℝ | t * Fintype.card ι ≤ |∑ i, (Real.cos (x i + s * z i) -
      Real.exp (-(s ^ 2) / 2) * Real.cos (x i))|} ⊆
      {z | t * Fintype.card ι ≤ ∑ i, Y i (z i)} ∪ {z | t * Fintype.card ι ≤ ∑ i, -Y i (z i)} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    rcases le_abs.1 hz with h | h
    · exact Or.inl h
    · right
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
      exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_toReal (measure_ne_top (gv ι) _)]
    exact ENNReal.ofReal_le_ofReal (h1.trans (by simpa using hval))
  · rw [← ENNReal.ofReal_toReal (measure_ne_top (gv ι) _)]
    exact ENNReal.ofReal_le_ofReal (h2.trans (by simpa using hval))

/-- The test of a new Gaussian sum against shifts chosen before it. -/
lemma past_test (p m : ℕ) (a : ℕ → ℝ) (x : (ℕ → (κ → ℝ) × (ι → ℝ)) → ι → ℝ)
    (hx : Measurable x) (had : ∀ ξ ζ, (∀ l < p, ξ l = ζ l) → x ξ = x ζ) {t : ℝ} (ht : 0 ≤ t) :
    (noise ι κ) {ξ | t * Fintype.card ι ≤ |∑ i, (Real.cos (x ξ i +
      (∑ k ∈ Finset.Ico p m, a k • (ξ k).2) i) -
      Real.exp (-(∑ k ∈ Finset.Ico p m, a k ^ 2) / 2) * Real.cos (x ξ i))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(Fintype.card ι * t ^ 2 / 2))) := by
  refine measure_glue_le _ p (measurableSet_le measurable_const ?_) fun ξ => ?_
  · refine Measurable.abs (Finset.measurable_sum _ fun i _ => ?_)
    have h1 : Measurable fun ξ => x ξ i := (measurable_pi_apply i).comp hx
    have h2 : Measurable fun ξ : ℕ → (κ → ℝ) × (ι → ℝ) =>
        (∑ k ∈ Finset.Ico p m, a k • (ξ k).2) i := by
      simp only [Finset.sum_apply, Pi.smul_apply]; fun_prop
    fun_prop
  · have e1 : ∀ ζ : ℕ → (κ → ℝ) × (ι → ℝ), x (glue p (ξ, ζ)) = x ξ := fun ζ =>
      had _ _ fun l hl => glue_lt hl _
    have e2 : ∀ ζ : ℕ → (κ → ℝ) × (ι → ℝ), ∑ k ∈ Finset.Ico p m, a k • (glue p (ξ, ζ) k).2 =
        ∑ k ∈ Finset.Ico p m, a k • (ζ k).2 := fun ζ =>
      Finset.sum_congr rfl fun k hk => by rw [glue_ge (Finset.mem_Ico.1 hk).1]
    simp only [Set.mem_ofPred_eq, e1, e2]
    set σ := √(∑ k ∈ Finset.Ico p m, a k ^ 2) with hσ
    have hs : ∑ k ∈ Finset.Ico p m, a k ^ 2 = σ ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hs]
    have hm : Measurable fun z : ι → ℝ => |∑ i, (Real.cos (x ξ i + z i) -
        Real.exp (-(σ ^ 2) / 2) * Real.cos (x ξ i))| := by fun_prop
    have h3 : (noise ι κ) {ζ | t * Fintype.card ι ≤ |∑ i, (Real.cos (x ξ i +
        (∑ k ∈ Finset.Ico p m, a k • (ζ k).2) i) -
        Real.exp (-(σ ^ 2) / 2) * Real.cos (x ξ i))|} =
        ((noise ι κ).map fun ζ => ∑ k ∈ Finset.Ico p m, a k • (ζ k).2)
          {z | t * Fintype.card ι ≤ |∑ i, (Real.cos (x ξ i + z i) -
            Real.exp (-(σ ^ 2) / 2) * Real.cos (x ξ i))|} := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_le measurable_const hm)]
      rfl
    rw [show Measure.infinitePi (fun _ : ℕ => (gv κ).prod (gv ι)) = noise ι κ from rfl, h3,
      law_sum, Measure.map_apply (by fun_prop) (measurableSet_le measurable_const hm)]
    exact hoeffding_gv (x ξ) σ ht

end Access.Exposure

#print axioms Access.Exposure.law_sum
#print axioms Access.Exposure.past_test
