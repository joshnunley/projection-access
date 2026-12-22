import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Revealing one linear measurement of a Gaussian matrix leaves a fresh Gaussian matrix. -/

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A vector of independent standard normal entries. -/
noncomputable def gv (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- A matrix of independent standard normal entries, as a function of row and column. -/
noncomputable def gm (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι → κ → ℝ) :=
  Measure.pi fun _ : ι => gv κ

instance : IsProbabilityMeasure (gv ι) := by unfold gv; infer_instance
instance : IsProbabilityMeasure (gm ι κ) := by unfold gm; infer_instance

lemma char_gv (a : ι → ℝ) :
    ∫ x, cexp ((x ⬝ᵥ a : ℝ) * I) ∂(gv ι) = cexp (-((a ⬝ᵥ a : ℝ) : ℂ) / 2) := by
  have h : ∀ x : ι → ℝ, cexp ((x ⬝ᵥ a : ℝ) * I) = ∏ i, cexp ((a i : ℂ) * x i * I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, ofReal_sum, ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h, gv]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun i (y : ℝ) => cexp ((a i : ℂ) * y * I))]
  have h1 : ∀ i, ∫ y, cexp ((a i : ℂ) * y * I) ∂(gaussianReal 0 1) = cexp (-(a i : ℂ) ^ 2 / 2) := by
    intro i
    have := charFun_gaussianReal (μ := 0) (v := 1) (a i)
    rw [charFun_apply_real] at this
    simpa [neg_div] using this
  simp_rw [h1, ← Complex.exp_sum]
  congr 1
  simp only [dotProduct, ofReal_sum, ofReal_mul, neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma char_gm (a : ι → κ → ℝ) :
    ∫ X, cexp ((∑ i, X i ⬝ᵥ a i : ℝ) * I) ∂(gm ι κ) =
      cexp (-((∑ i, a i ⬝ᵥ a i : ℝ) : ℂ) / 2) := by
  have h : ∀ X : ι → κ → ℝ, cexp ((∑ i, X i ⬝ᵥ a i : ℝ) * I) =
      ∏ i, cexp ((X i ⬝ᵥ a i : ℝ) * I) := by
    intro X
    rw [← Complex.exp_sum, ofReal_sum, Finset.sum_mul]
  simp_rw [h, gm]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun i (y : κ → ℝ) => cexp ((y ⬝ᵥ a i : ℝ) * I))]
  simp_rw [char_gv, ← Complex.exp_sum]
  congr 1
  rw [ofReal_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_div]

lemma continuous_char (a : ι → κ → ℝ) :
    Continuous fun X : ι → κ → ℝ => cexp ((∑ i, X i ⬝ᵥ a i : ℝ) * I) := by
  unfold dotProduct; fun_prop

/-- Finite measures on matrices agree when all linear characteristic integrals agree. -/
lemma ext_char {μ ν : Measure (ι → κ → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : ι → κ → ℝ, ∫ X, cexp ((∑ i, X i ⬝ᵥ a i : ℝ) * I) ∂μ =
      ∫ X, cexp ((∑ i, X i ⬝ᵥ a i : ℝ) * I) ∂ν) : μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_apply, charFunDual_apply]
  have hL : ∀ X : ι → κ → ℝ,
      L X = ∑ i, X i ⬝ᵥ (fun j => L (Pi.single i (Pi.single j 1))) := by
    intro X
    have hX : X = ∑ i, ∑ j, X i j • (Pi.single i (Pi.single j 1) : ι → κ → ℝ) := by
      ext i j
      simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, apply_ite, ite_apply]
    refine (congrArg L hX).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have key := h fun i j => L (Pi.single i (Pi.single j 1))
  have hc : ∀ X : ι → κ → ℝ, cexp ((L X : ℂ) * I) =
      cexp ((∑ i, X i ⬝ᵥ (fun j => L (Pi.single i (Pi.single j 1))) : ℝ) * I) :=
    fun X => congrArg (fun t : ℝ => cexp ((t : ℂ) * I)) (hL X)
  rw [integral_congr_ae (Filter.Eventually.of_forall hc), key,
    integral_congr_ae (Filter.Eventually.of_forall hc)]

/-- Resampling the component of every row along a unit vector preserves the Gaussian law. -/
lemma resample_right (v : κ → ℝ) (hv : v ⬝ᵥ v = 1) :
    ((gv ι).prod (gm ι κ)).map
      (fun p => fun i => p.2 i - (p.2 i ⬝ᵥ v) • v + p.1 i • v) = gm ι κ := by
  have hm : Measurable (fun p : (ι → ℝ) × (ι → κ → ℝ) =>
      fun i => p.2 i - (p.2 i ⬝ᵥ v) • v + p.1 i • v) := by
    unfold dotProduct; fun_prop
  have := Measure.isProbabilityMeasure_map (μ := (gv ι).prod (gm ι κ)) hm.aemeasurable
  apply ext_char
  intro a
  rw [integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h : ∀ p : (ι → ℝ) × (ι → κ → ℝ),
      cexp ((∑ i, (p.2 i - (p.2 i ⬝ᵥ v) • v + p.1 i • v) ⬝ᵥ a i : ℝ) * I) =
      cexp ((p.1 ⬝ᵥ (fun i => v ⬝ᵥ a i) : ℝ) * I) *
        cexp ((∑ i, p.2 i ⬝ᵥ (a i - (v ⬝ᵥ a i) • v) : ℝ) * I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add]
    congr 3
    rw [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : ι → ℝ => cexp ((x ⬝ᵥ (fun i => v ⬝ᵥ a i) : ℝ) * I))
    (fun X : ι → κ → ℝ => cexp ((∑ i, X i ⬝ᵥ (a i - (v ⬝ᵥ a i) • v) : ℝ) * I)),
    char_gv, char_gm, ← Complex.exp_add]
  congr 1
  rw [← add_div, ← neg_add, ← ofReal_add]
  congr 3
  rw [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv,
    dotProduct_comm (a i) v]
  ring

/-- Resampling the combination of rows given by a unit vector preserves the Gaussian law. -/
lemma resample_left (b : ι → ℝ) (hb : b ⬝ᵥ b = 1) :
    ((gv κ).prod (gm ι κ)).map
      (fun p => fun i => p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1) = gm ι κ := by
  have hm : Measurable (fun p : (κ → ℝ) × (ι → κ → ℝ) =>
      fun i => p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1) := by
    fun_prop
  have := Measure.isProbabilityMeasure_map (μ := (gv κ).prod (gm ι κ)) hm.aemeasurable
  apply ext_char
  intro a
  rw [integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  set c : κ → ℝ := ∑ l, b l • a l with hc
  have h1 : ∀ y : κ → ℝ, ∑ i, b i * (y ⬝ᵥ a i) = y ⬝ᵥ c := by
    intro y
    simp [hc, dotProduct_sum, dotProduct_smul]
  have h2 : ∀ X : ι → κ → ℝ, (∑ l, b l • X l) ⬝ᵥ c = ∑ i, X i ⬝ᵥ (b i • c) := by
    intro X
    simp [sum_dotProduct, smul_dotProduct, dotProduct_smul]
  have h : ∀ p : (κ → ℝ) × (ι → κ → ℝ),
      cexp ((∑ i, (p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1) ⬝ᵥ a i : ℝ) * I) =
      cexp ((p.1 ⬝ᵥ c : ℝ) * I) *
        cexp ((∑ i, p.2 i ⬝ᵥ (a i - b i • c) : ℝ) * I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add]
    congr 3
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, ← h2]
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : κ → ℝ => cexp ((x ⬝ᵥ c : ℝ) * I))
    (fun X : ι → κ → ℝ => cexp ((∑ i, X i ⬝ᵥ (a i - b i • c) : ℝ) * I)),
    char_gv, char_gm, ← Complex.exp_add]
  congr 1
  rw [← add_div, ← neg_add, ← ofReal_add]
  congr 3
  have h3 : ∑ i, b i * (b i * (c ⬝ᵥ c)) = c ⬝ᵥ c := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    change (b ⬝ᵥ b) * _ = _
    rw [hb, one_mul]
  have h4 : ∑ i, b i * (a i ⬝ᵥ c) = c ⬝ᵥ c := by
    simp_rw [fun i => dotProduct_comm (a i) c]; exact h1 c
  have h5 : ∀ i, (a i - b i • c) ⬝ᵥ (a i - b i • c) =
      a i ⬝ᵥ a i - 2 * (b i * (a i ⬝ᵥ c)) + b i * (b i * (c ⬝ᵥ c)) := by
    intro i
    simp only [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm c (a i)]
    ring
  simp_rw [h5]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h3, h4]
  ring

/-- Revealing `X v` for a unit vector leaves an independent Gaussian remainder. -/
theorem reveal_right (v : κ → ℝ) (hv : v ⬝ᵥ v = 1) :
    (gm ι κ).map (fun X => ((fun i => X i ⬝ᵥ v), X)) =
      ((gv ι).prod (gm ι κ)).map
        (fun p => (p.1, fun i => p.2 i - (p.2 i ⬝ᵥ v) • v + p.1 i • v)) := by
  conv_lhs => rw [← resample_right v hv]
  rw [Measure.map_map (by unfold dotProduct; fun_prop) (by unfold dotProduct; fun_prop)]
  congr 1
  funext p
  simp only [Function.comp, Prod.mk.injEq, and_true]
  funext i
  simp [add_dotProduct, sub_dotProduct, smul_dotProduct, hv]

/-- Revealing `bᵀ X` for a unit vector leaves an independent Gaussian remainder. -/
theorem reveal_left (b : ι → ℝ) (hb : b ⬝ᵥ b = 1) :
    (gm ι κ).map (fun X => ((∑ l, b l • X l), X)) =
      ((gv κ).prod (gm ι κ)).map
        (fun p => (p.1, fun i => p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1)) := by
  conv_lhs => rw [← resample_left b hb]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp, Prod.mk.injEq, and_true]
  have h : ∀ y : κ → ℝ, ∑ i, b i • b i • y = y := by
    intro y
    simp_rw [smul_smul]
    rw [← Finset.sum_smul]
    change (b ⬝ᵥ b) • y = y
    rw [hb, one_smul]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h]
  abel

end Access.Exposure

#print axioms Access.Exposure.reveal_right
#print axioms Access.Exposure.reveal_left
