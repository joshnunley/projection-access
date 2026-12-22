import Triangle
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The score of the paper for sparse extremes: `√p` times the average magnitude on the largest
fraction `p` in absolute value, written as a supremum over weights with values in `[0, 1]` and
mean `p`. Ties and fractional observations are split by the weights. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

/-- Weights in `[0, 1]` with mean `p`. -/
def weights (p : ℝ) (μ : Measure (Fin 1 → ℝ)) : Set ((Fin 1 → ℝ) → ℝ) :=
  {w | Measurable w ∧ (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ ∫ x, w x ∂μ = p}

/-- The largest mean magnitude for weights with mean `p`, divided by `√p`. -/
noncomputable def score (p : ℝ) (μ : Measure (Fin 1 → ℝ)) : ℝ :=
  sSup ((fun w => ∫ x, |x 0| * w x ∂μ) '' weights p μ) / √p

section general
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The Cauchy–Schwarz inequality for square integrable functions. -/
lemma integral_abs_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ x, |f x| * |g x| ∂P ≤ √(∫ x, f x ^ 2 ∂P) * √(∫ x, g x ^ 2 ∂P) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (f := fun x => |f x|) (g := fun x => |g x|)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (Filter.Eventually.of_forall fun x => abs_nonneg _) (by rw [h2]; exact hf.abs)
    (by rw [h2]; exact hg.abs)
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

lemma integrable_abs_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun x => |f x| * |g x|) P := hf.abs.integrable_mul hg.abs

/-- A bounded factor keeps integrability. -/
lemma integrable_mul_weight {f W : Ω → ℝ} (hf : Integrable f P) (hW : AEStronglyMeasurable W P)
    (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) : Integrable (fun x => f x * W x) P := by
  refine hf.mul_bdd (c := 1) hW (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
  exact (h x).2

lemma integrable_weight [IsFiniteMeasure P] {W : Ω → ℝ} (hW : AEStronglyMeasurable W P)
    (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) : Integrable W P := by
  simpa using integrable_mul_weight (integrable_const (1 : ℝ)) hW h

end general

lemma measurable_mag : Measurable fun x : Fin 1 → ℝ => |x 0| := by fun_prop

section score
variable {p : ℝ} {μ : Measure (Fin 1 → ℝ)}

lemma score_bdd (hμ : Integrable (fun x : Fin 1 → ℝ => |x 0|) μ) :
    BddAbove ((fun w => ∫ x, |x 0| * w x ∂μ) '' weights p μ) := by
  refine ⟨∫ x, |x 0| ∂μ, ?_⟩
  rintro _ ⟨w, ⟨h1, h2, -⟩, rfl⟩
  refine integral_mono (integrable_mul_weight hμ h1.aestronglyMeasurable h2) hμ fun x => ?_
  exact mul_le_of_le_one_right (abs_nonneg _) (h2 x).2

/-- Every weight gives a lower bound. -/
lemma le_score (hμ : Integrable (fun x : Fin 1 → ℝ => |x 0|) μ) {w : (Fin 1 → ℝ) → ℝ}
    (hw : w ∈ weights p μ) : (∫ x, |x 0| * w x ∂μ) / √p ≤ score p μ :=
  div_le_div_of_nonneg_right (le_csSup (score_bdd hμ) ⟨w, hw, rfl⟩) (Real.sqrt_nonneg p)

lemma const_weight [IsProbabilityMeasure μ] (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (fun _ => p) ∈ weights p μ := ⟨measurable_const, fun _ => ⟨h0, h1⟩, by simp⟩

/-- A bound for every weight bounds the score. -/
lemma score_le [IsProbabilityMeasure μ] (h0 : 0 < p) (h1 : p ≤ 1) {b : ℝ}
    (h : ∀ w ∈ weights p μ, ∫ x, |x 0| * w x ∂μ ≤ √p * b) : score p μ ≤ b := by
  rw [score, div_le_iff₀ (Real.sqrt_pos.2 h0), mul_comm]
  refine csSup_le ⟨_, _, const_weight h0.le h1, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

lemma score_nonneg : 0 ≤ score p μ := by
  refine div_nonneg (Real.sSup_nonneg ?_) (Real.sqrt_nonneg p)
  rintro _ ⟨w, ⟨-, h2, -⟩, rfl⟩
  exact integral_nonneg fun x => mul_nonneg (abs_nonneg _) (h2 x).1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A weight that depends on more than the value gives no more. -/
lemma joint_weight {Y : Ω → Fin 1 → ℝ} (hY : Measurable Y) (hi : Integrable (fun x => Y x 0) P)
    {W : Ω → ℝ} (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (hp : ∫ x, W x ∂P = p)
    (h0 : 0 < p) : ∫ x, |Y x 0| * W x ∂P ≤ √p * score p (P.map Y) := by
  have hm : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  have hWi : Integrable W P := integrable_weight hW.aestronglyMeasurable h
  obtain ⟨g, hg, e⟩ := (stronglyMeasurable_condExp (μ := P) (f := W)
    (m := MeasurableSpace.comap Y inferInstance)).measurable.exists_eq_measurable_comp
  have h1 : ∀ᵐ x ∂P, 0 ≤ g (Y x) ∧ g (Y x) ≤ 1 := by
    have h2 := condExp_mono (m := MeasurableSpace.comap Y inferInstance)
      (integrable_const (0 : ℝ)) hWi (Filter.Eventually.of_forall fun x => (h x).1)
    have h3 := condExp_mono (m := MeasurableSpace.comap Y inferInstance)
      hWi (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun x => (h x).2)
    rw [condExp_const hm] at h2 h3
    filter_upwards [h2, h3] with x h4 h5
    rw [e] at h4 h5
    exact ⟨h4, h5⟩
  set w : (Fin 1 → ℝ) → ℝ := fun y => max 0 (min 1 (g y)) with hw
  have h2 : (fun x => w (Y x)) =ᵐ[P] P[W | MeasurableSpace.comap Y inferInstance] := by
    filter_upwards [h1] with x h3
    rw [e, hw]
    simp only [Function.comp]
    rw [min_eq_right h3.2, max_eq_right h3.1]
  have hwm : Measurable w := by fun_prop
  have hY0 : Measurable[MeasurableSpace.comap Y inferInstance] fun x => |Y x 0| := by
    have h3 : Measurable fun y : Fin 1 → ℝ => |y 0| := by fun_prop
    exact h3.comp (comap_measurable Y)
  have h3 : w ∈ weights p (P.map Y) := by
    refine ⟨hwm, fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [integral_map hY.aemeasurable hwm.aestronglyMeasurable, integral_congr_ae h2,
      integral_condExp hm, hp]
  have h4 : ∫ x, |Y x 0| * W x ∂P = ∫ y, |y 0| * w y ∂(P.map Y) := by
    rw [integral_map hY.aemeasurable (by fun_prop), ← integral_condExp hm]
    have h5 := condExp_mul_of_stronglyMeasurable_left (μ := P) hY0.stronglyMeasurable
      (g := W) (integrable_mul_weight hi.abs hW.aestronglyMeasurable h) hWi
    refine integral_congr_ae ?_
    filter_upwards [h5, h2] with x h6 h7
    rw [h7]
    exact h6
  have h5 := le_score (p := p) (μ := P.map Y) ?_ h3
  · rw [h4, mul_comm]
    exact (div_le_iff₀ (Real.sqrt_pos.2 h0)).1 h5
  · rw [integrable_map_measure measurable_mag.aestronglyMeasurable hY.aemeasurable]
    exact hi.abs

end score

/-- Mean square error in the first coordinate under a coupling. -/
lemma sq_of_cost {γ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))} {e : ℝ} (he : 0 ≤ e)
    (h : cost γ ≤ ENNReal.ofReal e) :
    MemLp (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.1 0 - q.2 0) 2 γ ∧
      ∫ q, (q.1 0 - q.2 0) ^ 2 ∂γ ≤ e ^ 2 := by
  have h1 : ∫⁻ q, ENNReal.ofReal ((q.1 0 - q.2 0) ^ 2) ∂γ ≤ ENNReal.ofReal (e ^ 2) := by
    have h2 := ENNReal.rpow_le_rpow h (z := 2) (by norm_num)
    rw [cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg he (by norm_num), Real.rpow_two] at h2
    refine le_trans (le_of_eq ?_) h2
    refine lintegral_congr fun q => ?_
    rw [elen_sq]
    simp [dotProduct, sq]
  have h2 : AEStronglyMeasurable (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (q.1 0 - q.2 0) ^ 2) γ := by
    fun_prop
  have h3 : Integrable (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => (q.1 0 - q.2 0) ^ 2) γ := by
    refine ⟨h2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun q => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).2 h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall fun q => sq_nonneg _)]
    at h1
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg e)).1 h1

/-- The score changes by at most the quadratic Wasserstein distance. -/
theorem score_lipschitz {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) {μ ν : Measure (Fin 1 → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : Integrable (fun x : Fin 1 → ℝ => x 0) ν) {e : ℝ} (he : 0 ≤ e)
    (h : W2 μ ν ≤ ENNReal.ofReal e) : score p μ ≤ score p ν + e := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  obtain ⟨γ, g1, g2, g3⟩ := exists_cost (h.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show e < e + κ by linarith)))
  have hγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      g1, measure_univ]
  obtain ⟨m1, m2⟩ := sq_of_cost (by linarith) g3.le
  refine score_le h0 h1 fun w hw => ?_
  obtain ⟨w1, w2, w3⟩ := hw
  have i2 : Integrable (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.2 0) γ := by
    rw [← g2] at hν
    exact hν.comp_measurable measurable_snd
  have W1 : Measurable fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => w q.1 := w1.comp measurable_fst
  have W2 : ∫ q, w q.1 ∂γ = p := by
    rw [← w3, ← g1, integral_map (by fun_prop) w1.aestronglyMeasurable]
  have W3 : MemLp (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) => w q.1) 2 γ :=
    MemLp.of_bound W1.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (w2 _).1]; exact (w2 _).2)
  have a1 := joint_weight (P := γ) measurable_snd i2 W1 (fun q => w2 q.1) W2 h0
  rw [g2] at a1
  have a2 := integral_abs_mul_le m1 W3
  have a3 : √(∫ q, (q.1 0 - q.2 0) ^ 2 ∂γ) ≤ e + κ := Real.sqrt_le_iff.2 ⟨by linarith, m2⟩
  have a4 : √(∫ q, w q.1 ^ 2 ∂γ) ≤ √p := by
    refine Real.sqrt_le_sqrt ?_
    rw [← W2]
    refine integral_mono W3.integrable_sq (integrable_weight W1.aestronglyMeasurable
      fun q => w2 q.1) fun q => ?_
    have := w2 q.1
    simp only
    nlinarith
  have a5 : ∫ x, |x 0| * w x ∂μ ≤ ∫ q, |q.2 0| * w q.1 + |q.1 0 - q.2 0| * |w q.1| ∂γ := by
    rw [← g1, integral_map (by fun_prop) (by fun_prop)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q =>
      mul_nonneg (abs_nonneg _) (w2 _).1) ((integrable_mul_weight i2.abs W1.aestronglyMeasurable
      fun q => w2 q.1).add (integrable_abs_mul m1 W3)) (Filter.Eventually.of_forall fun q => ?_)
    have b1 := abs_add_le (q.2 0) (q.1 0 - q.2 0)
    rw [add_sub_cancel] at b1
    simp only
    rw [abs_of_nonneg (w2 q.1).1, ← add_mul]
    exact mul_le_mul_of_nonneg_right b1 (w2 _).1
  rw [integral_add (integrable_mul_weight i2.abs W1.aestronglyMeasurable fun q => w2 q.1)
    (integrable_abs_mul m1 W3)] at a5
  have a6 := mul_le_mul a3 a4 (Real.sqrt_nonneg _) (by linarith)
  calc ∫ x, |x 0| * w x ∂μ ≤ √p * score p ν + (e + κ) * √p := by linarith
    _ = √p * (score p ν + e + κ) := by ring

end Access

#print axioms Access.score_lipschitz
