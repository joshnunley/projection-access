import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The prediction problem of the paper: schedules, delayed displacements, the output laws,
quadratic Wasserstein distance, and the two regions of laws. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

/-- Quadratic Wasserstein distance on vectors, the least root mean square Euclidean error
over couplings. -/
noncomputable def W2 {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) : ℝ≥0∞ :=
  (⨅ γ ∈ {γ : Measure ((ι → ℝ) × (ι → ℝ)) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
    ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ) ^ (1 / 2 : ℝ)

/-- Distance to a set of laws. -/
noncomputable def distW2 {ι : Type*} [Fintype ι] (μ : Measure (ι → ℝ))
    (L : Set (Measure (ι → ℝ))) : ℝ≥0∞ := ⨅ ν ∈ L, W2 μ ν

/-- Closure of a set of laws in quadratic Wasserstein distance. -/
def closureW2 {ι : Type*} [Fintype ι] (L : Set (Measure (ι → ℝ))) : Set (Measure (ι → ℝ)) :=
  {ν | IsProbabilityMeasure ν ∧ ∀ ε > 0, ∃ ν' ∈ L, W2 ν ν' < ε}

/-- The centered Gaussian law with covariance `A`. -/
noncomputable def gauss {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Measure (Fin r → ℝ) :=
  (multivariateGaussian 0 A).map WithLp.ofLp

instance {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : IsProbabilityMeasure (gauss A) := by
  unfold gauss
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- An increasing schedule of covariances from zero to the identity. -/
structure Schedule {r : ℕ} (J : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  zero : S 0 = 0
  one : S J = 1
  mono : ∀ j < J, (S (j + 1) - S j).PosSemidef

/-- Inputs of the prediction problem: a uniform seed and independent Gaussian increments. -/
abbrev Input (r J : ℕ) := unitInterval × (Fin J → Fin r → ℝ)

/-- Their joint law. -/
noncomputable def inputs {r : ℕ} (J : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) :
    Measure (Input r J) :=
  (volume : Measure unitInterval).prod
    (Measure.pi fun j : Fin J => gauss (S (j + 1) - S j))

instance {r J : ℕ} (S : ℕ → Matrix (Fin r) (Fin r) ℝ) : IsProbabilityMeasure (inputs J S) := by
  unfold inputs; infer_instance

/-- The information in the seed and the first `j` increments. -/
@[instance_reducible] def before (r J j : ℕ) : MeasurableSpace (Input r J) :=
  MeasurableSpace.comap (fun p => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i)) inferInstance

lemma before_le (r J j : ℕ) : before r J j ≤ (inferInstance : MeasurableSpace (Input r J)) := by
  refine Measurable.comap_le ?_
  exact measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
    (measurable_pi_apply _).comp measurable_snd)

/-- A square integrable displacement with second moment at most `B`, whose error when predicted
before each increment is at most the covariance remaining after that increment. -/
structure Delayed {r : ℕ} (J : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (D : Input r J → Fin r → ℝ) : Prop where
  meas : Measurable D
  sq : MemLp D 2 (inputs J S)
  total : ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ D p) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ B *ᵥ a
  delay : ∀ j < J, ∀ a : Fin r → ℝ,
    ∫ p, (a ⬝ᵥ (D p - ((inputs J S)[D | before r J j]) p)) ^ 2 ∂(inputs J S) ≤
      a ⬝ᵥ (1 - S (j + 1)) *ᵥ a

/-- The law of the Gaussian sum shifted by `u` times the displacement. -/
noncomputable def outputLaw {r : ℕ} (J : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (u : ℝ)
    (D : Input r J → Fin r → ℝ) : Measure (Fin r → ℝ) :=
  (inputs J S).map fun p => ∑ j, p.2 j + u • D p

/-- Output laws of all delayed displacements, before taking the closure. -/
def outputs (r : ℕ) (u : ℝ) : Set (Measure (Fin r → ℝ)) :=
  {ν | ∃ J S D, Schedule J S ∧ Delayed J S 1 D ∧ ν = outputLaw J S u D}

/-- The same with `m + 1` steps and the stronger total bound for `m` rounds. -/
def roundOutputs (r m : ℕ) (u : ℝ) : Set (Measure (Fin r → ℝ)) :=
  {ν | ∃ S D, Schedule (m + 1) S ∧ Delayed (m + 1) S (1 - S 1) D ∧ ν = outputLaw (m + 1) S u D}

/-- The region of Theorem 1. -/
def region (r : ℕ) (u : ℝ) : Set (Measure (Fin r → ℝ)) := closureW2 (outputs r u)

/-- The region of Theorem 2. -/
def roundRegion (r m : ℕ) (u : ℝ) : Set (Measure (Fin r → ℝ)) := closureW2 (roundOutputs r m u)

section W2
variable {ι : Type*} [Fintype ι]

lemma W2_le {μ ν : Measure (ι → ℝ)} (γ : Measure ((ι → ℝ) × (ι → ℝ))) (h1 : γ.map Prod.fst = μ)
    (h2 : γ.map Prod.snd = ν) {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ ≤ ENNReal.ofReal (e ^ 2)) :
    W2 μ ν ≤ ENNReal.ofReal e := by
  have h3 : ENNReal.ofReal e = (ENNReal.ofReal (e ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg e) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq he]
  rw [h3, W2]
  exact ENNReal.rpow_le_rpow ((iInf₂_le γ (show _ ∧ _ from ⟨h1, h2⟩)).trans h) (by norm_num)

/-- The distance between two laws is at most the mean square distance of any pair of
random vectors with these laws. -/
lemma W2_map_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ι → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {e : ℝ} (he : 0 ≤ e)
    (h : ∫⁻ x, ENNReal.ofReal ((X x - Y x) ⬝ᵥ (X x - Y x)) ∂P ≤ ENNReal.ofReal (e ^ 2)) :
    W2 (P.map X) (P.map Y) ≤ ENNReal.ofReal e := by
  refine W2_le (P.map fun x => (X x, Y x)) ?_ ?_ he ?_
  · rw [Measure.map_map measurable_fst (hX.prodMk hY)]; rfl
  · rw [Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
  · rw [lintegral_map (by unfold dotProduct; fun_prop) (hX.prodMk hY)]
    exact h

lemma distW2_le {μ ν : Measure (ι → ℝ)} {L : Set (Measure (ι → ℝ))} (h : ν ∈ L) :
    distW2 μ L ≤ W2 μ ν := iInf₂_le ν h

/-- The distance of a law to itself is zero. -/
lemma W2_self (μ : Measure (ι → ℝ)) : W2 μ μ = 0 := by
  have h := W2_map_le (P := μ) (X := id) (Y := id) measurable_id measurable_id le_rfl (by simp)
  simpa using h

lemma subset_closureW2 {L : Set (Measure (ι → ℝ))} (hL : ∀ ν ∈ L, IsProbabilityMeasure ν) :
    L ⊆ closureW2 L := fun ν hν => ⟨hL ν hν, fun ε hε => ⟨ν, hν, by rw [W2_self]; exact hε⟩⟩

end W2

/-- The conditional expectation is the best square integrable predictor. -/
lemma condExp_best {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hgm : StronglyMeasurable[m] g) :
    ∫ x, (f x - (P[f | m]) x) ^ 2 ∂P ≤ ∫ x, (f x - g x) ^ 2 ∂P := by
  set e := P[f | m] with he
  have hem : MemLp e 2 P := hf.condExp (by norm_num)
  have hfi : Integrable f P := hf.integrable (by norm_num)
  have hes : StronglyMeasurable[m] e := stronglyMeasurable_condExp
  have hd : MemLp (e - g) 2 P := hem.sub hg
  have hds : StronglyMeasurable[m] (e - g) := hes.sub hgm
  have hdf : Integrable ((e - g) * f) P := hd.integrable_mul hf
  have hde : Integrable ((e - g) * e) P := hd.integrable_mul hem
  have h1 : ∫ x, ((e - g) * f) x ∂P = ∫ x, ((e - g) * e) x ∂P := by
    rw [← integral_condExp hm (f := (e - g) * f)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hds hdf hfi)
  have h2 : Integrable (fun x => (f x - e x) ^ 2) P := (hf.sub hem).integrable_sq
  have h3 : Integrable (fun x => (e x - g x) ^ 2) P := hd.integrable_sq
  have h4 : ∀ x, (f x - g x) ^ 2 = (f x - e x) ^ 2 + (e x - g x) ^ 2 +
      2 * (((e - g) * f) x - ((e - g) * e) x) := by
    intro x; simp only [Pi.mul_apply, Pi.sub_apply]; ring
  simp_rw [h4]
  have h5 : Integrable (fun x => 2 * (((e - g) * f) x - ((e - g) * e) x)) P :=
    (hdf.sub hde).const_mul 2
  have h6 : Integrable (fun x => (f x - e x) ^ 2 + (e x - g x) ^ 2) P := h2.add h3
  rw [integral_add h6 h5, integral_add h2 h3,
    integral_const_mul, integral_sub hdf hde, h1, sub_self, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)

/-- Any available predictor bounds the residual of the conditional expectation. -/
lemma delay_of_predictor {r : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m0) {D G : Ω → Fin r → ℝ} (hD : MemLp D 2 P)
    (hG : MemLp G 2 P) (hGm : StronglyMeasurable[m] G) (a : Fin r → ℝ) {R : ℝ}
    (h : ∫ x, (a ⬝ᵥ (D x - G x)) ^ 2 ∂P ≤ R) :
    ∫ x, (a ⬝ᵥ (D x - (P[D | m]) x)) ^ 2 ∂P ≤ R := by
  let L : (Fin r → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => a ⬝ᵥ x
      map_add' := fun x y => dotProduct_add a x y
      map_smul' := fun c x => dotProduct_smul c a x }
  have hL : ∀ x, L x = a ⬝ᵥ x := fun x => rfl
  have h1 := L.comp_condExp_comm (m := m) (hD.integrable (by norm_num))
  have hf : MemLp (L ∘ D) 2 P := L.comp_memLp' hD
  have hg : MemLp (L ∘ G) 2 P := L.comp_memLp' hG
  have h2 := condExp_best hm hf hg (L.continuous.comp_stronglyMeasurable hGm)
  refine le_trans (le_of_eq ?_) (h2.trans (le_trans (le_of_eq ?_) h))
  · refine integral_congr_ae ?_
    filter_upwards [h1] with x hx
    rw [← hx, dotProduct_sub]; rfl
  · simp only [Function.comp_apply, hL, dotProduct_sub]

/-- Characteristic integral of the centered Gaussian law. -/
lemma char_gauss {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (t : Fin r → ℝ) :
    ∫ x, Complex.exp ((x ⬝ᵥ t : ℝ) * Complex.I) ∂(gauss A) =
      Complex.exp (-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) / 2) := by
  have h := charFun_multivariateGaussian (μ := 0) hA (WithLp.toLp 2 t)
  rw [charFun_apply] at h
  rw [gauss, integral_map (by fun_prop) (by
    unfold dotProduct; exact Continuous.aestronglyMeasurable (by fun_prop))]
  have e : ∀ x : EuclideanSpace ℝ (Fin r), inner ℝ x (WithLp.toLp 2 t) = x.ofLp ⬝ᵥ t := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  simp_rw [e] at h
  rw [h]
  congr 1
  simp [neg_div]

end Access

#print axioms Access.delay_of_predictor
#print axioms Access.char_gauss
