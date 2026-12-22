import Peak
import Mathlib.Probability.CDF

/-! Upper quantiles of the standard normal law. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Access.Peak

/-- The upper tail of a standard normal variable. -/
noncomputable def upper (z : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi z)

lemma upper_eq (z : ℝ) : upper z = 1 - cdf (gaussianReal 0 1) z := by
  rw [upper, cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

lemma pdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg (x - 0)
    simp only [NNReal.coe_one, mul_one]
    linarith
  have h2 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  exact mul_le_one₀ h2 (Real.exp_pos _).le h1

lemma continuous_upper : Continuous upper := by
  have h : ∀ x y : ℝ, x ≤ y → upper x ≤ upper y + (y - x) := by
    intro x y hxy
    have h1 : Set.Ioi x = Set.Ioc x y ∪ Set.Ioi y := (Set.Ioc_union_Ioi_eq_Ioi hxy).symm
    have h2 : (gaussianReal 0 1).real (Set.Ioc x y) ≤ y - x := by
      rw [measureReal_def, gaussianReal_apply 0 one_ne_zero]
      refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
      calc ∫⁻ t in Set.Ioc x y, gaussianPDF 0 1 t ≤ ∫⁻ _ in Set.Ioc x y, 1 := by
            refine lintegral_mono fun t => ?_
            rw [gaussianPDF]
            exact ENNReal.ofReal_le_one.2 (pdf_le t)
        _ = _ := by rw [setLIntegral_const, one_mul, Real.volume_Ioc]
    have h3 := measureReal_union_le (μ := gaussianReal 0 1) (Set.Ioc x y) (Set.Ioi y)
    rw [← h1] at h3
    simp only [upper]
    linarith
  have h2 : ∀ x y : ℝ, x ≤ y → upper y ≤ upper x := fun x y hxy =>
    measureReal_mono (Set.Ioi_subset_Ioi hxy)
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h3 | h3
  · rw [abs_of_nonneg (sub_nonneg.2 (h2 x y h3)), abs_of_nonpos (by linarith)]
    linarith [h x y h3]
  · rw [abs_of_nonpos (sub_nonpos.2 (h2 y x h3)), abs_of_nonneg (by linarith)]
    linarith [h y x h3]

lemma tendsto_upper : Tendsto upper atTop (𝓝 0) := by
  have h := (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1
  rw [sub_self] at h
  exact h.congr fun z => (upper_eq z).symm

/-- The tail beyond `a` is at least the density one unit later. -/
lemma le_upper {a : ℝ} (ha : 0 ≤ a) : gaussianPDFReal 0 1 (a + 1) ≤ upper a := by
  have h1 : (gaussianReal 0 1).real (Set.Ioc a (a + 1)) ≤ upper a :=
    measureReal_mono Set.Ioc_subset_Ioi_self
  refine le_trans ?_ h1
  rw [measureReal_def, gaussianReal_apply 0 one_ne_zero]
  have h2 : ENNReal.ofReal (gaussianPDFReal 0 1 (a + 1)) ≤
      ∫⁻ t in Set.Ioc a (a + 1), gaussianPDF 0 1 t := by
    calc _ = ∫⁻ _ in Set.Ioc a (a + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (a + 1)) := by
          rw [setLIntegral_const, Real.volume_Ioc]; simp
      _ ≤ _ := by
          refine setLIntegral_mono (measurable_gaussianPDF 0 1) fun t ht => ?_
          rw [gaussianPDF]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal, gaussianPDFReal]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          simp only [sub_zero, NNReal.coe_one, mul_one]
          have : t ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (ha.trans ht.1.le) ht.2 2
          linarith
  rw [← gaussianReal_apply 0 one_ne_zero] at h2 ⊢
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2

/-- Small probabilities have upper quantiles, at least as large as any level at which the
density one unit later is still that large. -/
theorem quantile {a p : ℝ} (ha : 0 ≤ a) (h0 : 0 < p) (hp : p ≤ gaussianPDFReal 0 1 (a + 1)) :
    ∃ z ≥ a, upper z = p := by
  obtain ⟨b, hb, hab⟩ := ((tendsto_upper.eventually (gt_mem_nhds h0)).and
    (eventually_ge_atTop a)).exists
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc' hab continuous_upper.continuousOn
    (show p ∈ Set.Icc (upper b) (upper a) from ⟨hb.le, hp.trans (le_upper ha)⟩)
  exact ⟨z, hz.1, e⟩

/-- Scaling of the tail. -/
lemma upper_scaled {v : ℝ} (hv : 0 < v) (z : ℝ) :
    (gaussianReal 0 v.toNNReal).real (Set.Ioi (z * √v)) = upper z := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have h2 : (.mk (√v ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = v.toNNReal := by
    ext
    simp [Real.sq_sqrt hv.le, Real.coe_toNNReal v hv.le]
  rw [mul_zero, h2] at h1
  rw [← h1, map_measureReal_apply (by fun_prop) measurableSet_Ioi, upper]
  congr 1
  ext x
  have h3 : 0 < √v := Real.sqrt_pos.2 hv
  simp only [Set.mem_preimage, Set.mem_Ioi]
  rw [mul_comm z, mul_lt_mul_iff_right₀ h3]

end Access.Peak

#print axioms Access.Peak.quantile
#print axioms Access.Peak.upper_scaled
