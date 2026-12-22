import Hull
import Blowup
import Net
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! **Facts on Gaussian matrices**: the laws of products and of sums, second moments, an operator
bound of the right order, and the concentration of Lipschitz functions. -/

open MeasureTheory ProbabilityTheory Real Matrix Complex Access.Exposure
open scoped ENNReal NNReal Topology

namespace Access.Hull

variable {m d s t : Type} [Fintype m] [Fintype d] [Fintype s] [Fintype t]

instance gmat_probability (m t : Type) [Fintype m] [Fintype t] :
    IsProbabilityMeasure (gmat m t) := inferInstanceAs (IsProbabilityMeasure (gm m t))

lemma measurable_of_continuous_matrix {f : Matrix m t ℝ → ℝ} (hf : Continuous f) :
    Measurable f := by
  have c : Continuous fun Z : m → t → ℝ => f Z := hf
  exact c.measurable

/-! ### Laws -/

omit [Fintype t] in
lemma pair_flip (X : Matrix m d ℝ) (Q : Matrix d s ℝ) [Fintype t] (a : m → s → ℝ) :
    (∑ i, (X * Q) i ⬝ᵥ a i : ℝ) = ∑ i, X i ⬝ᵥ (Q *ᵥ a i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (X i ᵥ* Q) ⬝ᵥ a i = _
  rw [dotProduct_mulVec]

omit [Fintype m] [Fintype s] in
lemma measurable_rmul (Q : Matrix d s ℝ) : Measurable fun X : Matrix m d ℝ => X * Q :=
  measurable_mmul measurable_id measurable_const

lemma char_rmul (Q : Matrix d s ℝ) (a : m → s → ℝ) :
    ∫ X, cexp ((∑ i, (X * Q) i ⬝ᵥ a i : ℝ) * I) ∂(gmat m d) =
      cexp (-((∑ i, a i ⬝ᵥ ((Qᵀ * Q) *ᵥ a i) : ℝ) : ℂ) / 2) := by
  have e : ∀ X : Matrix m d ℝ, (∑ i, (X * Q) i ⬝ᵥ a i : ℝ) = ∑ i, X i ⬝ᵥ (Q *ᵥ a i) := fun X =>
    Finset.sum_congr rfl fun i _ => by
      change (X i ᵥ* Q) ⬝ᵥ a i = _
      rw [dotProduct_mulVec]
  have e2 : ∀ i, (Q *ᵥ a i) ⬝ᵥ (Q *ᵥ a i) = a i ⬝ᵥ ((Qᵀ * Q) *ᵥ a i) := fun i => by
    rw [← mulVec_mulVec (a i) Qᵀ Q, dotProduct_mulVec (a i) Qᵀ, vecMul_transpose]
  simp only [e, ← e2]
  exact char_gm (ι := m) (κ := d) fun i => Q *ᵥ a i

/-- A Gaussian matrix times `Q` has a law that depends only on the Gram matrix of `Q`. -/
lemma map_rmul (Q : Matrix d s ℝ) (R : Matrix t s ℝ) (h : Qᵀ * Q = Rᵀ * R) :
    (gmat m d).map (fun X => X * Q) = (gmat m t).map (fun G => G * R) := by
  let μ : Measure (m → s → ℝ) := (gmat m d).map fun X => X * Q
  let ν : Measure (m → s → ℝ) := (gmat m t).map fun G => G * R
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (measurable_rmul Q).aemeasurable
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_rmul R).aemeasurable
  change μ = ν
  refine ext_char fun a => ?_
  have h1 : ∫ Y, cexp ((∑ i, Y i ⬝ᵥ a i : ℝ) * I) ∂μ =
      ∫ X, cexp ((∑ i, (X * Q) i ⬝ᵥ a i : ℝ) * I) ∂(gmat m d) :=
    integral_map (φ := fun X : Matrix m d ℝ => (X * Q : m → s → ℝ))
      (measurable_rmul Q).aemeasurable (continuous_char a).aestronglyMeasurable
  have h2 : ∫ Y, cexp ((∑ i, Y i ⬝ᵥ a i : ℝ) * I) ∂ν =
      ∫ G, cexp ((∑ i, (G * R) i ⬝ᵥ a i : ℝ) * I) ∂(gmat m t) :=
    integral_map (φ := fun G : Matrix m t ℝ => (G * R : m → s → ℝ))
      (measurable_rmul R).aemeasurable (continuous_char a).aestronglyMeasurable
  rw [h1, h2, char_rmul, char_rmul, h]

lemma char_smul (c : ℝ) (a : m → t → ℝ) :
    ∫ X, cexp ((∑ i, (c • X) i ⬝ᵥ a i : ℝ) * I) ∂(gmat m t) =
      cexp (-((c ^ 2 * ∑ i, a i ⬝ᵥ a i : ℝ) : ℂ) / 2) := by
  have e : ∀ X : Matrix m t ℝ, (∑ i, (c • X) i ⬝ᵥ a i : ℝ) = ∑ i, X i ⬝ᵥ (c • a i) := fun X =>
    Finset.sum_congr rfl fun i _ => by
      change (c • X i) ⬝ᵥ a i = _
      rw [smul_dotProduct, dotProduct_smul]
  simp only [e]
  have h := char_gm (ι := m) (κ := t) fun i => c • a i
  have e2 : (∑ i, (c • a i) ⬝ᵥ (c • a i)) = c ^ 2 * ∑ i, a i ⬝ᵥ a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
  rw [e2] at h
  exact h

/-- Adding independent Gaussian matrices adds their variances. -/
lemma map_combine (a b c : ℝ) (h : c ^ 2 = a ^ 2 + b ^ 2) :
    ((gmat m t).prod (gmat m t)).map (fun p => a • p.1 + b • p.2) =
      (gmat m t).map (fun Z => c • Z) := by
  have m1 : Measurable fun p : Matrix m t ℝ × Matrix m t ℝ => a • p.1 + b • p.2 :=
    measurable_matrix fun i j => ((measurable_entry measurable_fst i j).const_mul a).add
      ((measurable_entry measurable_snd i j).const_mul b)
  have m2 : Measurable fun Z : Matrix m t ℝ => (c • Z : m → t → ℝ) :=
    measurable_matrix (f := fun Z : Matrix m t ℝ => c • Z) fun i j =>
      (measurable_entry measurable_id i j).const_mul c
  let μ : Measure (m → t → ℝ) := ((gmat m t).prod (gmat m t)).map fun p => a • p.1 + b • p.2
  let ν : Measure (m → t → ℝ) := (gm m t).map fun Z => c • Z
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map m1.aemeasurable
  have : IsProbabilityMeasure (gm m t) := gmat_probability m t
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (measurable_const_smul c).aemeasurable
  change μ = ν
  refine ext_char fun v => ?_
  have h1 : ∫ Y, cexp ((∑ i, Y i ⬝ᵥ v i : ℝ) * I) ∂μ =
      ∫ p, cexp ((∑ i, (a • p.1 + b • p.2) i ⬝ᵥ v i : ℝ) * I) ∂((gmat m t).prod (gmat m t)) :=
    integral_map (φ := fun p : Matrix m t ℝ × Matrix m t ℝ => (a • p.1 + b • p.2 : m → t → ℝ))
      m1.aemeasurable (continuous_char v).aestronglyMeasurable
  have h2 : ∫ Y, cexp ((∑ i, Y i ⬝ᵥ v i : ℝ) * I) ∂ν =
      ∫ Z, cexp ((∑ i, (c • Z) i ⬝ᵥ v i : ℝ) * I) ∂(gmat m t) :=
    integral_map (φ := fun Z : Matrix m t ℝ => (c • Z : m → t → ℝ))
      m2.aemeasurable (continuous_char v).aestronglyMeasurable
  have split : ∀ p : Matrix m t ℝ × Matrix m t ℝ,
      cexp ((∑ i, (a • p.1 + b • p.2) i ⬝ᵥ v i : ℝ) * I) =
        cexp ((∑ i, (a • p.1) i ⬝ᵥ v i : ℝ) * I) *
          cexp ((∑ i, (b • p.2) i ⬝ᵥ v i : ℝ) * I) := fun p => by
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add, ← Finset.sum_add_distrib]
    refine congrArg (fun x : ℝ => cexp (x * I)) (Finset.sum_congr rfl fun i _ => ?_)
    change (a • p.1 i + b • p.2 i) ⬝ᵥ v i = _
    rw [add_dotProduct]
    rfl
  rw [h1, h2]
  simp only [split]
  rw [integral_prod_mul (f := fun X : Matrix m t ℝ => cexp ((∑ i, (a • X) i ⬝ᵥ v i : ℝ) * I))
    (g := fun Y : Matrix m t ℝ => cexp ((∑ i, (b • Y) i ⬝ᵥ v i : ℝ) * I)),
    char_smul, char_smul, char_smul, ← Complex.exp_add, h]
  congr 1
  push_cast
  ring

/-- The same for an integrand. -/
lemma integral_combine (a b c : ℝ) (h : c ^ 2 = a ^ 2 + b ^ 2) {f : Matrix m t ℝ → ℝ}
    (hf : Continuous f)
    (hi : Integrable (fun p : Matrix m t ℝ × Matrix m t ℝ => f (a • p.1 + b • p.2))
      ((gmat m t).prod (gmat m t))) :
    ∫ X, ∫ Y, f (a • X + b • Y) ∂(gmat m t) ∂(gmat m t) = ∫ Z, f (c • Z) ∂(gmat m t) := by
  have m1 : Measurable fun p : Matrix m t ℝ × Matrix m t ℝ => a • p.1 + b • p.2 :=
    measurable_matrix fun i j => ((measurable_entry measurable_fst i j).const_mul a).add
      ((measurable_entry measurable_snd i j).const_mul b)
  have m2 : Measurable fun Z : Matrix m t ℝ => c • Z :=
    measurable_matrix fun i j => (measurable_entry measurable_id i j).const_mul c
  have fm : Measurable f := measurable_of_continuous_matrix hf
  rw [← integral_prod _ hi, ← integral_map (μ := (gmat m t).prod (gmat m t))
    (φ := fun p : Matrix m t ℝ × Matrix m t ℝ => a • p.1 + b • p.2) m1.aemeasurable
    fm.aestronglyMeasurable, map_combine a b c h,
    integral_map m2.aemeasurable fm.aestronglyMeasurable]

/-! ### Moments -/

/-- The linear functional on Euclidean space that pairs with `P`. -/
noncomputable def functional (P : Matrix m t ℝ) : StrongDual ℝ (EuclideanSpace ℝ (m × t)) :=
  innerSL ℝ (WithLp.toLp 2 fun p : m × t => P p.1 p.2)

lemma functional_apply (P : Matrix m t ℝ) (x : EuclideanSpace ℝ (m × t)) :
    functional P x = dot P (Access.Blow.toMat x) := by
  unfold functional dot Access.Blow.toMat
  rw [innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma norm_functional (P : Matrix m t ℝ) : ‖functional P‖ ^ 2 = sqn P := by
  unfold functional sqn
  rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

omit [Fintype m] [Fintype t] in
lemma continuous_dot [Fintype m] [Fintype t] (P : Matrix m t ℝ) :
    Continuous fun Z : Matrix m t ℝ => dot P Z := by
  unfold dot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_id.matrix_elem i j)

lemma measurable_dot (P : Matrix m t ℝ) : Measurable fun Z : Matrix m t ℝ => dot P Z := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_entry measurable_id i j).const_mul _

lemma measurable_size : Measurable fun Z : Matrix m t ℝ => size Z := by
  unfold size
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_entry measurable_id i j).abs

lemma memLp_entry (p : ℝ≥0) (i : m) (j : t) :
    MemLp (fun Z : Matrix m t ℝ => Z i j) p (gmat m t) := by
  have h1 : MeasurePreserving (fun Z : m → t → ℝ => Z i) (gm m t) (gv t) :=
    measurePreserving_eval (fun _ : m => gv t) i
  have h2 : MeasurePreserving (fun z : t → ℝ => z j) (gv t) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : t => gaussianReal 0 1) j
  exact (memLp_id_gaussianReal p).comp_measurePreserving (h2.comp h1)

lemma memLp_size (p : ℝ≥0) : MemLp (fun Z : Matrix m t ℝ => size Z) p (gmat m t) := by
  unfold size
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (memLp_entry p i j).norm

lemma memLp_dot (p : ℝ≥0) (P : Matrix m t ℝ) :
    MemLp (fun Z : Matrix m t ℝ => dot P Z) p (gmat m t) := by
  unfold dot
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (memLp_entry p i j).const_mul _

lemma integrable_dot (P : Matrix m t ℝ) : Integrable (fun Z => dot P Z) (gmat m t) :=
  (memLp_dot 1 P).integrable (by simp)

lemma integrable_dot_mul (P P' : Matrix m t ℝ) :
    Integrable (fun Z => dot P Z * dot P' Z) (gmat m t) := by
  have a := memLp_dot 2 P
  have b := memLp_dot 2 P'
  rw [ENNReal.coe_ofNat] at a b
  exact a.integrable_mul b

lemma integral_dot (P : Matrix m t ℝ) : ∫ Z, dot P Z ∂(gmat m t) = 0 := by
  rw [← Access.Blow.toMat_law, integral_map Access.Blow.measurable_toMat.aemeasurable
    (measurable_dot P).aestronglyMeasurable]
  simp only [← functional_apply]
  exact integral_strongDual_stdGaussian _

lemma integral_dot_sq (P : Matrix m t ℝ) : ∫ Z, dot P Z ^ 2 ∂(gmat m t) = sqn P := by
  rw [← Access.Blow.toMat_law, integral_map (f := fun Z => dot P Z ^ 2)
    Access.Blow.measurable_toMat.aemeasurable ((measurable_dot P).pow_const 2).aestronglyMeasurable]
  simp only [← functional_apply]
  have h := variance_dual_stdGaussian (functional P)
  rw [variance_of_integral_eq_zero (functional P).continuous.aemeasurable
    (integral_strongDual_stdGaussian _), norm_functional] at h
  exact h

lemma integral_dot_mul (P P' : Matrix m t ℝ) :
    ∫ Z, dot P Z * dot P' Z ∂(gmat m t) = dot P P' := by
  have e : ∀ Z : Matrix m t ℝ, dot P Z * dot P' Z =
      (dot (P + P') Z ^ 2 - dot P Z ^ 2 - dot P' Z ^ 2) / 2 := fun Z => by
    have : dot (P + P') Z = dot P Z + dot P' Z := by
      rw [dot_comm, dot_add_right, dot_comm Z P, dot_comm Z P']
    rw [this]
    ring
  have i : ∀ Q : Matrix m t ℝ, Integrable (fun Z => dot Q Z ^ 2) (gmat m t) := fun Q => by
    simpa only [sq] using integrable_dot_mul Q Q
  have i1 : Integrable (fun Z => dot (P + P') Z ^ 2 - dot P Z ^ 2) (gmat m t) := (i _).sub (i _)
  simp only [e]
  rw [integral_div, integral_sub i1 (i _), integral_sub (i _) (i _), integral_dot_sq,
    integral_dot_sq, integral_dot_sq, sqn_add]
  ring

/-! ### An operator bound -/

lemma gauss_square {v : ℝ≥0} (hv : v ≤ 1) :
    Integrable (fun y => rexp (y ^ 2 / 4)) (gaussianReal 0 v) ∧
      ∫ y, rexp (y ^ 2 / 4) ∂(gaussianReal 0 v) ≤ √2 := by
  have one : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]
    exact sqrt_le_sqrt (by norm_num)
  rcases eq_or_ne v 0 with h0 | h0
  · subst h0
    rw [gaussianReal_zero_var]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    simp
  have v0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 h0
  have v1 : (v : ℝ) ≤ 1 := by exact_mod_cast hv
  set b : ℝ := (2 - v) / (4 * v) with hb
  have b0 : 0 < b := div_pos (by linarith) (by positivity)
  have e : ∀ y : ℝ, gaussianPDFReal 0 v y * rexp (y ^ 2 / 4) =
      (√(2 * π * v))⁻¹ * rexp (-b * y ^ 2) := fun y => by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hb, sub_zero]
    field_simp
    ring
  have i : Integrable (fun y => gaussianPDFReal 0 v y * rexp (y ^ 2 / 4)) := by
    simp only [e]
    exact (integrable_exp_neg_mul_sq b0).const_mul _
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 h0, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 v) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine i.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
  · rw [integral_gaussianReal_eq_integral_smul h0]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian]
    refine le_sqrt_of_sq_le ?_
    have p : 0 < 2 * π * (v : ℝ) := by positivity
    rw [mul_pow, inv_pow, sq_sqrt p.le, sq_sqrt (div_nonneg pi_pos.le b0.le)]
    have : (2 * π * (v : ℝ))⁻¹ * (π / b) = 2 / (2 - v) := by
      rw [hb]
      have : (2 : ℝ) - v ≠ 0 := by linarith
      field_simp
      ring
    rw [this, div_le_iff₀ (by linarith)]
    linarith

lemma row_square (u : EuclideanSpace ℝ d) (hu : ‖u‖ ≤ 1) :
    Integrable (fun g : d → ℝ => rexp ((g ⬝ᵥ u.ofLp) ^ 2 / 4)) (gv d) ∧
      ∫ g, rexp ((g ⬝ᵥ u.ofLp) ^ 2 / 4) ∂(gv d) ≤ √2 := by
  classical
  set v : ℝ≥0 := ⟨‖u‖ ^ 2, sq_nonneg _⟩ with hv
  have v1 : v ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    change ‖u‖ ^ 2 ≤ 1
    exact pow_le_one₀ (norm_nonneg _) hu
  have law : (gv d).map (fun g => g ⬝ᵥ u.ofLp) = gaussianReal 0 v := by
    have h0 : (stdGaussian (EuclideanSpace ℝ d)).map (innerSL ℝ u) = gaussianReal 0 v := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, innerSL_apply_norm]
      congr 1
      exact NNReal.eq (by rw [Real.coe_toNNReal _ (sq_nonneg _)]; rfl)
    have h1 : (stdGaussian (EuclideanSpace ℝ d)).map (fun x => x.ofLp) = gv d := by
      have := (PiLp.volume_preserving_ofLp d)
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_id
    rw [← h1, Measure.map_map (by unfold dotProduct; fun_prop) (by fun_prop), ← h0]
    congr 1
  have mf : Measurable fun g : d → ℝ => g ⬝ᵥ u.ofLp := by unfold dotProduct; fun_prop
  have h := gauss_square v1
  rw [← law] at h
  refine ⟨(integrable_map_measure (by fun_prop) mf.aemeasurable).1 h.1, ?_⟩
  have e := integral_map (μ := gv d) (φ := fun g => g ⬝ᵥ u.ofLp) mf.aemeasurable
    (f := fun y => rexp (y ^ 2 / 4)) (by fun_prop)
  rw [← e]
  exact h.2

lemma column_square (u : EuclideanSpace ℝ d) (hu : ‖u‖ ≤ 1) :
    Integrable (fun X : Matrix m d ℝ => rexp ((∑ i, (X *ᵥ u.ofLp) i ^ 2) / 4)) (gmat m d) ∧
      ∫ X, rexp ((∑ i, (X *ᵥ u.ofLp) i ^ 2) / 4) ∂(gmat m d) ≤ √2 ^ Fintype.card m := by
  have e : ∀ X : m → d → ℝ, rexp ((∑ i, (∑ j, X i j * u.ofLp j) ^ 2) / 4) =
      ∏ i, rexp ((X i ⬝ᵥ u.ofLp) ^ 2 / 4) := fun X => by
    rw [← Real.exp_sum, Finset.sum_div]
    rfl
  have h := row_square u hu
  have i : Integrable (fun X : m → d → ℝ => ∏ i, rexp ((X i ⬝ᵥ u.ofLp) ^ 2 / 4)) (gm m d) :=
    Integrable.fintype_prod (f := fun _ (g : d → ℝ) => rexp ((g ⬝ᵥ u.ofLp) ^ 2 / 4))
      fun _ => h.1
  refine ⟨i.congr (Filter.Eventually.of_forall fun X => (e X).symm), ?_⟩
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall e)) ?_
  change ∫ X, ∏ i, rexp ((X i ⬝ᵥ u.ofLp) ^ 2 / 4) ∂(gm m d) ≤ _
  unfold gm
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (f := fun _ (g : d → ℝ) => rexp ((g ⬝ᵥ u.ofLp) ^ 2 / 4)), Finset.prod_const,
    Finset.card_univ]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) h.2 _

/-- The operator norm of a Gaussian matrix has a second moment of the order of its side lengths. -/
lemma operator_bound (m d : Type) [Fintype m] [Fintype d] :
    ∃ F : Matrix m d ℝ → ℝ, (∀ X, 0 ≤ F X) ∧ Integrable F (gmat m d) ∧
      ∫ X, F X ∂(gmat m d) ≤ 64 * (Fintype.card m + Fintype.card d) ∧
      ∀ (t : Type) [Fintype t] (X : Matrix m d ℝ) (Δ : Matrix d t ℝ),
        sqn (X * Δ) ≤ F X * sqn Δ := by
  classical
  obtain ⟨C, hC, card, cover⟩ := exists_net (EuclideanSpace ℝ d) (R := 1) (θ := 1 / 2)
    zero_le_one (by norm_num)
  have ne : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := cover 0 (by simp)
    exact ⟨c, hc⟩
  set h : EuclideanSpace ℝ d → Matrix m d ℝ → ℝ :=
    fun c X => ∑ i, (X *ᵥ c.ofLp) i ^ 2 with hh
  have h0 : ∀ c X, 0 ≤ h c X := fun c X => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M : Matrix m d ℝ → ℝ := fun X => C.sup' ne fun c => h c X with hM
  have M0 : ∀ X, 0 ≤ M X := fun X => by
    obtain ⟨c, hc⟩ := ne
    exact (h0 c X).trans (Finset.le_sup' (fun c => h c X) hc)
  have mh : ∀ c, Measurable (h c) := fun c => by
    refine Finset.measurable_sum _ fun i _ => Measurable.pow_const ?_ 2
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ => (measurable_entry measurable_id i j).mul_const _
  have mM : Measurable M := by
    have : M = C.sup' ne h := by
      funext X
      rw [Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' ne fun c _ => mh c
  have ih : ∀ c ∈ C, Integrable (fun X => rexp (h c X / 4)) (gmat m d) := fun c hc =>
    (column_square c (hC c hc)).1
  set K : ℝ := ∑ c ∈ C, ∫ X, rexp (h c X / 4) ∂(gmat m d) with hK
  have K0 : 0 < K := Finset.sum_pos (fun c hc => integral_exp_pos (ih c hc)) ne
  have point : ∀ X, M X / 4 ≤ Real.log K + (∑ c ∈ C, rexp (h c X / 4)) / K - 1 := fun X => by
    obtain ⟨c, hc, e⟩ := Finset.exists_mem_eq_sup' ne fun c => h c X
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (M X / 4)) K0)
    rw [Real.log_div (Real.exp_pos _).ne' K0.ne', Real.log_exp] at h1
    have h2 : rexp (M X / 4) ≤ ∑ c ∈ C, rexp (h c X / 4) := by
      have : M X = h c X := e
      rw [this]
      exact Finset.single_le_sum (f := fun c => rexp (h c X / 4))
        (fun _ _ => (Real.exp_pos _).le) hc
    have h3 := div_le_div_of_nonneg_right h2 K0.le
    linarith
  have isum : Integrable (fun X => ∑ c ∈ C, rexp (h c X / 4)) (gmat m d) :=
    integrable_finsetSum _ ih
  have ir : Integrable (fun X => Real.log K + (∑ c ∈ C, rexp (h c X / 4)) / K - 1) (gmat m d) :=
    ((integrable_const _).add (isum.div_const _)).sub (integrable_const _)
  have iM : Integrable M (gmat m d) := by
    refine (ir.const_mul 4).mono' mM.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (M0 X)]
    have := point X
    linarith
  have bound : ∫ X, M X ∂(gmat m d) ≤ 4 * Real.log K := by
    have h1 := integral_mono (iM.div_const 4) ir point
    have i1 : Integrable (fun X => Real.log K + (∑ c ∈ C, rexp (h c X / 4)) / K) (gmat m d) :=
      (integrable_const _).add (isum.div_const _)
    rw [integral_div, integral_sub i1 (integrable_const _), integral_add (integrable_const _)
      (isum.div_const _), integral_div, integral_finsetSum _ ih, ← hK, integral_const,
      integral_const, probReal_univ, one_smul, one_smul, div_self K0.ne'] at h1
    linarith
  have logK : Real.log K ≤ 4 * Fintype.card d + Fintype.card m := by
    have s2 : √2 ≤ (2 : ℝ) := by
      rw [sqrt_le_left (by norm_num)]
      norm_num
    have h1 : K ≤ (C.card : ℝ) * 2 ^ Fintype.card m := by
      rw [hK, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun c hc => ?_
      exact (column_square c (hC c hc)).2.trans (pow_le_pow_left₀ (sqrt_nonneg _) s2 _)
    have h2 : (C.card : ℝ) ≤ 5 ^ Fintype.card d := by
      refine card.trans (le_of_eq ?_)
      rw [finrank_euclideanSpace]
      norm_num
    have h3 : K ≤ 5 ^ Fintype.card d * 2 ^ Fintype.card m :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h4 := Real.log_le_log K0 h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
    have l5 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have l2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have a := mul_le_mul_of_nonneg_left l5 (Nat.cast_nonneg (α := ℝ) (Fintype.card d))
    have b := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α := ℝ) (Fintype.card m))
    linarith
  refine ⟨fun X => 4 * M X, fun X => mul_nonneg (by norm_num) (M0 X), iM.const_mul 4, ?_, ?_⟩
  · rw [integral_const_mul]
    have a := Nat.cast_nonneg (α := ℝ) (Fintype.card m)
    have b := Nat.cast_nonneg (α := ℝ) (Fintype.card d)
    linarith
  intro t _ X Δ
  set T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (toEuclideanLin X) with hT
  have Tv : ∀ v, T v = WithLp.toLp 2 (X *ᵥ v.ofLp) := fun v => rfl
  have normT : ∀ v, ‖T v‖ ^ 2 = h v X := fun v => by
    rw [Tv, EuclideanSpace.real_norm_sq_eq]
  have op : ‖T‖ ≤ √(M X) / (1 - 1 / 2) := by
    refine opNorm_net T (s := C) (by norm_num) (by norm_num) (sqrt_nonneg _) cover fun c hc => ?_
    refine le_sqrt_of_sq_le ?_
    rw [normT]
    exact Finset.le_sup' (fun c => h c X) hc
  have op2 : ‖T‖ ^ 2 ≤ 4 * M X := by
    have := pow_le_pow_left₀ (norm_nonneg _) op 2
    rw [div_pow, sq_sqrt (M0 X)] at this
    refine this.trans (le_of_eq ?_)
    ring
  rw [sqn_cols, sqn_cols, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  set v : EuclideanSpace ℝ d := WithLp.toLp 2 fun i => Δ i j with hv
  have h1 := T.le_opNorm v
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  have e1 : ‖T v‖ ^ 2 = (fun i => (X * Δ) i j) ⬝ᵥ fun i => (X * Δ) i j := by
    rw [normT]
    unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
  have e2 : ‖v‖ ^ 2 = (fun i => Δ i j) ⬝ᵥ fun i => Δ i j := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq _
  rw [e1, e2] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right op2
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-! ### Concentration -/

/-- A Lipschitz function of a Gaussian matrix: its variance, and its mean seen from a set of
probability not too small. -/
lemma concentrates {f : Matrix m d ℝ → ℝ} {L : ℝ} (L0 : 0 < L)
    (hf : ∀ X Y, |f X - f Y| ≤ L * √(sqn (X - Y))) :
    MemLp f 2 (gmat m d) ∧ ∫ X, (f X - ∫ Y, f Y ∂(gmat m d)) ^ 2 ∂(gmat m d) ≤ 4 * L ^ 2 ∧
      ∀ (S : Set (Matrix m d ℝ)) (a b : ℝ), MeasurableSet S → 0 < b → (∀ X ∈ S, f X ≤ a) →
        rexp (-b) ≤ (gmat m d).real S → ∫ Y, f Y ∂(gmat m d) ≤ a + 3 * L * √b := by
  set γ := stdGaussian (EuclideanSpace ℝ (m × d)) with hγ
  set F : EuclideanSpace ℝ (m × d) → ℝ := fun x => f (Access.Blow.toMat x) with hF
  have dist_mat : ∀ x y : EuclideanSpace ℝ (m × d),
      √(sqn (Access.Blow.toMat x - Access.Blow.toMat y)) = dist x y := fun x y => by
    rw [dist_eq_norm, ← sqrt_sq (norm_nonneg (x - y)), EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type]
    rfl
  have lip : ∀ c : ℝ, LipschitzWith (Real.toNNReal (|c| * L)) fun x => c * F x := fun c => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) L0.le), Real.dist_eq, ← mul_sub, abs_mul,
      mul_assoc, ← dist_mat]
    exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
  have cF : Continuous F := by
    have := (lip 1).continuous
    simpa only [one_mul] using this
  have mom : ∀ c : ℝ, ∫⁻ p, ENNReal.ofReal (rexp (c * F p.2 - c * F p.1)) ∂(γ.prod γ) ≤
      ENNReal.ofReal (rexp (π ^ 2 * (|c| * L) ^ 2 / 8)) := fun c => by
    have h := Access.Blow.difference_moment (lip c)
    rwa [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) L0.le)] at h
  have iexp : ∀ c : ℝ, Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
      rexp (c * F p.2 - c * F p.1)) (γ.prod γ) := fun c => by
    refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact (mom c).trans_lt ENNReal.ofReal_lt_top
  have bexp : ∀ c : ℝ, ∫ p, rexp (c * F p.2 - c * F p.1) ∂(γ.prod γ) ≤
      rexp (π ^ 2 * (|c| * L) ^ 2 / 8) := fun c => by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal (iexp c)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact mom c
  -- the square of the difference
  have sq_le : ∀ u : ℝ, u ^ 2 ≤ rexp u + rexp (-u) := fun u => by
    have a0 := abs_nonneg u
    have h1 : |u| / 2 ≤ Real.sinh (|u| / 2) := self_le_sinh_iff.2 (by positivity)
    rw [Real.sinh_eq] at h1
    have h2 := pow_le_pow_left₀ a0
      (show |u| ≤ rexp (|u| / 2) - rexp (-(|u| / 2)) by linarith) 2
    have h3 : (rexp (|u| / 2) - rexp (-(|u| / 2))) ^ 2 = rexp |u| + rexp (-|u|) - 2 := by
      have e1 : rexp (|u| / 2) ^ 2 = rexp |u| := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have e2 : rexp (-(|u| / 2)) ^ 2 = rexp (-|u|) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have e3 : rexp (|u| / 2) * rexp (-(|u| / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [sub_sq, e1, e2, mul_assoc, e3]
      ring
    have h4 : rexp |u| + rexp (-|u|) = rexp u + rexp (-u) := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_neg, add_comm]
    rw [h3, h4, sq_abs] at h2
    linarith
  have pt : ∀ p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d),
      (F p.2 - F p.1) ^ 2 ≤ L ^ 2 * (rexp (L⁻¹ * F p.2 - L⁻¹ * F p.1) +
        rexp (-L⁻¹ * F p.2 - -L⁻¹ * F p.1)) := fun p => by
    have h := sq_le (L⁻¹ * (F p.2 - F p.1))
    have e1 : L⁻¹ * (F p.2 - F p.1) = L⁻¹ * F p.2 - L⁻¹ * F p.1 := mul_sub _ _ _
    have e2 : -(L⁻¹ * (F p.2 - F p.1)) = -L⁻¹ * F p.2 - -L⁻¹ * F p.1 := by ring
    rw [e2, mul_pow, inv_pow, e1] at h
    have := mul_le_mul_of_nonneg_left h (sq_nonneg L)
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 L0.ne'), one_mul] at this
  have irhs : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
      L ^ 2 * (rexp (L⁻¹ * F p.2 - L⁻¹ * F p.1) + rexp (-L⁻¹ * F p.2 - -L⁻¹ * F p.1)))
      (γ.prod γ) := ((iexp _).add (iexp _)).const_mul _
  have isq : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
      (F p.2 - F p.1) ^ 2) (γ.prod γ) := by
    refine irhs.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pt p
  have bsq : ∫ p, (F p.2 - F p.1) ^ 2 ∂(γ.prod γ) ≤ 8 * L ^ 2 := by
    refine (integral_mono isq irhs pt).trans ?_
    rw [integral_const_mul, integral_add (iexp _) (iexp _)]
    have e : ∀ c : ℝ, |c| = L⁻¹ → ∫ p, rexp (c * F p.2 - c * F p.1) ∂(γ.prod γ) ≤ 4 := by
      intro c hc
      refine (bexp c).trans ?_
      rw [hc, inv_mul_cancel₀ L0.ne', one_pow, mul_one]
      have p2 : π ^ 2 / 8 ≤ 13 / 10 := by
        have := pi_lt_d2
        have := pi_pos
        nlinarith
      refine (Real.exp_le_exp.2 p2).trans ?_
      have h1 : rexp (13 / 10) = rexp 1 * rexp (3 / 10) := by
        rw [← Real.exp_add]
        norm_num
      have h2 : rexp (3 / 10) ≤ 10 / 7 := by
        have h3 := Real.add_one_le_exp (-(3 / 10) : ℝ)
        rw [Real.exp_neg] at h3
        have h4 : (7 / 10 : ℝ) ≤ (rexp (3 / 10))⁻¹ := by linarith
        have h5 := inv_anti₀ (by norm_num) h4
        rw [inv_inv] at h5
        exact h5.trans (by norm_num)
      rw [h1]
      have := Real.exp_one_lt_d9
      have := Real.exp_pos (3 / 10)
      nlinarith
    have a := e L⁻¹ (abs_of_pos (inv_pos.2 L0))
    have b := e (-L⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 L0)])
    have := mul_le_mul_of_nonneg_left (add_le_add a b) (sq_nonneg L)
    linarith
  -- integrability
  have iF2 : MemLp F 2 γ := by
    have h1 : ∀ᵐ x ∂γ, Integrable (fun y => (F y - F x) ^ 2) γ := isq.prod_right_ae
    obtain ⟨x, hx⟩ := h1.exists
    have h2 : MemLp (fun y => F y - F x) 2 γ :=
      (memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable).2 hx
    have h3 := h2.add (memLp_const (F x))
    refine h3.ae_eq (Filter.Eventually.of_forall fun y => ?_)
    simp
  have iF : Integrable F γ := iF2.integrable one_le_two
  set μF : ℝ := ∫ x, F x ∂γ with hμ
  have var : ∫ x, (F x - μF) ^ 2 ∂γ ≤ 4 * L ^ 2 := by
    have i0 : Integrable (fun x => (F x - μF) ^ 2) γ :=
      (iF2.sub (memLp_const μF)).integrable_sq
    have i1 : Integrable (fun x => F x - μF) γ := iF.sub (integrable_const _)
    have z : ∫ x, (F x - μF) ∂γ = 0 := by
      rw [integral_sub iF (integrable_const _), integral_const, probReal_univ, one_smul, ← hμ,
        sub_self]
    have e : ∫ p, (F p.2 - F p.1) ^ 2 ∂(γ.prod γ) = 2 * ∫ x, (F x - μF) ^ 2 ∂γ := by
      have e1 : ∀ p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d), (F p.2 - F p.1) ^ 2 =
          ((F p.2 - μF) ^ 2 + (F p.1 - μF) ^ 2) - 2 * ((F p.1 - μF) * (F p.2 - μF)) :=
        fun p => by ring
      have j1 : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
          (F p.2 - μF) ^ 2) (γ.prod γ) := i0.comp_snd γ
      have j2 : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
          (F p.1 - μF) ^ 2) (γ.prod γ) := i0.comp_fst γ
      have j3 : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
          (F p.1 - μF) * (F p.2 - μF)) (γ.prod γ) := i1.mul_prod i1
      have j4 : Integrable (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
          (F p.2 - μF) ^ 2 + (F p.1 - μF) ^ 2) (γ.prod γ) := j1.add j2
      simp only [e1]
      rw [integral_sub j4 (j3.const_mul _), integral_add j1 j2, integral_const_mul,
        integral_prod_mul (f := fun x => F x - μF) (g := fun x => F x - μF), z,
        integral_fun_snd (fun x => (F x - μF) ^ 2), integral_fun_fst (fun x => (F x - μF) ^ 2),
        probReal_univ, one_smul]
      ring
    rw [e] at bsq
    linarith
  have tr : ∀ g : ℝ → ℝ, Measurable g → Measurable f →
      ∫ X, g (f X) ∂(gmat m d) = ∫ x, g (F x) ∂γ := fun g hg mf => by
    rw [← Access.Blow.toMat_law]
    exact integral_map Access.Blow.measurable_toMat.aemeasurable
      (hg.comp mf).aestronglyMeasurable
  have mf : Measurable f := by
    have e : f = F ∘ fun X : Matrix m d ℝ => WithLp.toLp 2 fun p : m × d => X p.1 p.2 := by
      funext X
      rfl
    rw [e]
    exact cF.measurable.comp ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun p => measurable_entry measurable_id p.1 p.2))
  have mean : ∫ Y, f Y ∂(gmat m d) = μF := tr id measurable_id mf
  refine ⟨?_, ?_, ?_⟩
  · rw [← Access.Blow.toMat_law]
    exact (memLp_map_measure_iff mf.aestronglyMeasurable
      Access.Blow.measurable_toMat.aemeasurable).2 iF2
  · rw [mean]
    exact le_of_eq_of_le (tr (fun y => (y - μF) ^ 2) (by fun_prop) mf) var
  intro S a b mS b0 hS hb
  rw [mean]
  set l : ℝ := √b / L with hl
  have l0 : 0 < l := div_pos (sqrt_pos.2 b0) L0
  have j : ∀ x, ENNReal.ofReal (rexp (l * μF - l * F x)) ≤
      ∫⁻ y, ENNReal.ofReal (rexp (l * F y - l * F x)) ∂γ := fun x => by
    have i1 : Integrable (fun y => l * F y - l * F x) γ :=
      (iF.const_mul l).sub (integrable_const _)
    have h := Access.Blow.jensen_exp i1
    rwa [integral_sub (iF.const_mul l) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at h
  have e1 : ∫⁻ x, ENNReal.ofReal (rexp (l * μF - l * F x)) ∂γ ≤
      ENNReal.ofReal (rexp (π ^ 2 * (l * L) ^ 2 / 8)) := by
    refine (lintegral_mono j).trans ?_
    rw [← lintegral_prod (fun p : EuclideanSpace ℝ (m × d) × EuclideanSpace ℝ (m × d) =>
      ENNReal.ofReal (rexp (l * F p.2 - l * F p.1))) (by fun_prop)]
    have h := mom l
    rwa [abs_of_pos l0] at h
  set T : Set (EuclideanSpace ℝ (m × d)) := Access.Blow.toMat ⁻¹' S with hT
  have mT : MeasurableSet T := Access.Blow.measurable_toMat mS
  have size_T : γ.real T = (gmat m d).real S := by
    rw [measureReal_def, measureReal_def, ← Access.Blow.toMat_law,
      Measure.map_apply Access.Blow.measurable_toMat mS]
  have e2 : ENNReal.ofReal (rexp (l * μF - l * a)) * γ T ≤
      ∫⁻ x, ENNReal.ofReal (rexp (l * μF - l * F x)) ∂γ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' mT fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (hS _ hx) l0.le
    linarith
  have e3 : rexp (l * μF - l * a) * rexp (-b) ≤ rexp (π ^ 2 * (l * L) ^ 2 / 8) := by
    have h := e2.trans e1
    rw [← ofReal_measureReal (measure_ne_top γ T), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, size_T] at h
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans h
  rw [← Real.exp_add, Real.exp_le_exp] at e3
  have lL : l * L = √b := by rw [hl, div_mul_cancel₀ _ L0.ne']
  have bb : √b * √b = b := mul_self_sqrt b0.le
  rw [lL, sq_sqrt b0.le] at e3
  have p2 : π ^ 2 / 8 ≤ 2 := by
    have := pi_lt_d2
    have := pi_pos
    nlinarith
  have h1 : l * (μF - a) ≤ 3 * b := by
    have := mul_le_mul_of_nonneg_right p2 b0.le
    have e : π ^ 2 * b / 8 = π ^ 2 / 8 * b := by ring
    rw [mul_sub]
    linarith
  have h2 : μF - a ≤ 3 * L * √b := by
    have e : l * (3 * L * √b) = 3 * b := by
      rw [show l * (3 * L * √b) = 3 * ((l * L) * √b) by ring, lL, bb]
    rw [← e] at h1
    exact le_of_mul_le_mul_left h1 l0
  linarith

end Access.Hull

#print axioms Access.Hull.map_rmul
#print axioms Access.Hull.integral_combine
#print axioms Access.Hull.integral_dot_mul
#print axioms Access.Hull.operator_bound
#print axioms Access.Hull.concentrates
