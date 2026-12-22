import Region
import Sums
import Mathlib.MeasureTheory.Integral.Pi

/-! Second moments, sums and rescaling of centered Gaussian vectors. -/

open MeasureTheory ProbabilityTheory Matrix Complex

namespace Access

variable {r : ℕ}

/-- A finite measure with a Gaussian characteristic integral is that Gaussian law. -/
lemma gauss_ext {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) {μ : Measure (Fin r → ℝ)}
    [IsFiniteMeasure μ]
    (h : ∀ t : Fin r → ℝ, ∫ x, cexp ((x ⬝ᵥ t : ℝ) * I) ∂μ =
      cexp (-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) / 2)) : μ = gauss A :=
  Exposure.ext_vec fun t => by rw [h, char_gauss hA]

lemma gauss_memLp (A : Matrix (Fin r) (Fin r) ℝ) :
    MemLp (fun x : Fin r → ℝ => x) 2 (gauss A) := by
  rw [gauss, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 A))

lemma gauss_sq {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ x) ^ 2 ∂(gauss A) = a ⬝ᵥ A *ᵥ a := by
  have h := covarianceBilin_multivariateGaussian (μ := 0) hA (WithLp.toLp 2 a) (WithLp.toLp 2 a)
  have e : ∀ x : EuclideanSpace ℝ (Fin r), inner ℝ (WithLp.toLp 2 a) x = a ⬝ᵥ x.ofLp := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hz : ∫ x : EuclideanSpace ℝ (Fin r), a ⬝ᵥ x.ofLp ∂(multivariateGaussian 0 A) = 0 := by
    have h1 := integral_inner (𝕜 := ℝ) (f := fun x : EuclideanSpace ℝ (Fin r) => x)
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 A)) (WithLp.toLp 2 a)
    simp_rw [e] at h1
    rw [h1, integral_id_multivariateGaussian]
    simp
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covariance_self (by fun_prop),
    variance_eq_integral (by fun_prop)] at h
  simp_rw [e, hz, sub_zero] at h
  rw [gauss, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by
    unfold dotProduct; fun_prop))]
  exact h

lemma char_prod_add {μ ν : Measure (Fin r → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ)
    (t : Fin r → ℝ) :
    ∫ x, cexp ((x ⬝ᵥ t : ℝ) * I) ∂((μ.prod ν).map fun p => a • p.1 + b • p.2) =
      (∫ x, cexp ((x ⬝ᵥ (a • t) : ℝ) * I) ∂μ) * ∫ x, cexp ((x ⬝ᵥ (b • t) : ℝ) * I) ∂ν := by
  rw [integral_map (by fun_prop) (Exposure.continuous_vec_char t).aestronglyMeasurable,
    ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [← Complex.exp_add]
  congr 1
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

/-- Rescaling a Gaussian vector and adding independent white noise. -/
lemma gauss_noise {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (a b : ℝ) :
    ((gauss A).prod (gauss 1)).map (fun p : (Fin r → ℝ) × (Fin r → ℝ) => a • p.1 + b • p.2) =
      gauss (a ^ 2 • A + b ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := PosSemidef.one
  have := Measure.isProbabilityMeasure_map (μ := (gauss A).prod (gauss 1))
    (f := fun p : (Fin r → ℝ) × (Fin r → ℝ) => a • p.1 + b • p.2) (by fun_prop)
  refine gauss_ext ((hA.smul (sq_nonneg a)).add (h1.smul (sq_nonneg b))) fun t => ?_
  rw [char_prod_add, char_gauss hA, char_gauss h1, ← Complex.exp_add]
  congr 1
  simp only [add_mulVec, smul_mulVec, one_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  push_cast
  ring

/-- The sum of independent Gaussian vectors. -/
lemma gauss_sum {J : ℕ} {A : Fin J → Matrix (Fin r) (Fin r) ℝ} (hA : ∀ j, (A j).PosSemidef) :
    (Measure.pi fun j => gauss (A j)).map (fun g => ∑ j, g j) = gauss (∑ j, A j) := by
  have := Measure.isProbabilityMeasure_map (μ := Measure.pi fun j => gauss (A j))
    (f := fun g : Fin J → Fin r → ℝ => ∑ j, g j) (by fun_prop)
  refine gauss_ext (posSemidef_sum _ fun j _ => hA j) fun t => ?_
  rw [integral_map (by fun_prop) (Exposure.continuous_vec_char t).aestronglyMeasurable]
  have h := integral_fintype_prod_eq_prod (μ := fun j => gauss (A j))
    (f := fun (_ : Fin J) (x : Fin r → ℝ) => cexp ((x ⬝ᵥ t : ℝ) * I))
  simp_rw [char_gauss (hA _), ← Complex.exp_sum] at h
  have e : ∀ g : Fin J → Fin r → ℝ, (((∑ j, g j) ⬝ᵥ t : ℝ) : ℂ) * I =
      ∑ j, ((g j ⬝ᵥ t : ℝ) : ℂ) * I := fun g => by
    rw [sum_dotProduct, ofReal_sum, Finset.sum_mul]
  simp_rw [e, h]
  congr 1
  rw [sum_mulVec, dotProduct_sum, ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-- Telescoping of a schedule. -/
lemma Schedule.sum {J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (h : Schedule J S) :
    ∑ j : Fin J, (S (j + 1) - S j) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => S (j + 1) - S j), Finset.sum_range_sub, h.one, h.zero,
    sub_zero]

/-- The increments add up to a standard Gaussian vector. -/
lemma sum_inputs {J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (h : Schedule J S) :
    (inputs J S).map (fun p => ∑ j, p.2 j) = gauss (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have h1 : (fun p : Input r J => ∑ j, p.2 j) =
      (fun g : Fin J → Fin r → ℝ => ∑ j, g j) ∘ Prod.snd := rfl
  rw [h1, ← Measure.map_map (by fun_prop) measurable_snd, inputs, Measure.map_snd_prod,
    measure_univ, one_smul, gauss_sum fun j => h.mono j j.2, h.sum]

/-- Mean square length of a Gaussian vector. -/
lemma gauss_len {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    ∫ x, x ⬝ᵥ x ∂(gauss A) = A.trace := by
  have h : ∀ x : Fin r → ℝ, x ⬝ᵥ x = ∑ i, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ x) ^ 2 := by
    intro x; simp_rw [single_one_dotProduct]; simp [dotProduct, sq]
  have hi : ∀ i : Fin r, Integrable (fun x => ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ x) ^ 2)
      (gauss A) := by
    intro i
    simp only [single_one_dotProduct]
    exact ((memLp_pi_iff.1 (gauss_memLp A)) i).integrable_sq
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [gauss_sq hA]
  simp [Matrix.trace]

end Access

#print axioms Access.gauss_noise
#print axioms Access.sum_inputs
#print axioms Access.gauss_len
