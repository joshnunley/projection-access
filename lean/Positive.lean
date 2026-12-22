import Gibbs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A small random tilt makes the overlaps of two weighted states nearly nonnegative. This is the
positivity used in Section 6, proved here for finitely many states and finitely many feature maps,
from Gaussian integration by parts and the concentration of the normalizer. -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure
open scoped ENNReal Topology

namespace Access.Gibbs

/-- A Gaussian vector in Euclidean space has independent standard coordinates. -/
lemma std_coordinates (ι : Type*) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => x.ofLp) = gv ι := by
  have mT : Measurable fun x : EuclideanSpace ℝ ι => x.ofLp := WithLp.measurable_ofLp 2 _
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ),
    Measure.map_map mT (by fun_prop)]
  have h2 : ((fun x : EuclideanSpace ℝ ι => x.ofLp) ∘
      fun x : ι → ℝ => ∑ i, x i • (EuclideanSpace.basisFun ι ℝ) i) = id := by
    classical
    funext x j
    simp [Pi.single_apply]
  rw [h2, Measure.map_id]
  rfl

/-- A function with constant `L` for the Euclidean distance stays within `4 L` of its mean on
average. -/
lemma mean_deviation {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (h : ∀ z z', |F z - F z'| ≤ L * √(∑ i, (z i - z' i) ^ 2)) :
    Integrable F (gv ι) ∧ ∫ z, |F z - ∫ z', F z' ∂(gv ι)| ∂(gv ι) ≤ 4 * L := by
  have cont : Continuous F := by
    refine Metric.continuous_iff.2 fun z e he => ?_
    have c : Continuous fun z' : ι → ℝ => L * √(∑ i, (z' i - z i) ^ 2) := by fun_prop
    obtain ⟨d, d0, hd⟩ := Metric.continuous_iff.1 c z e he
    refine ⟨d, d0, fun z' hz => ?_⟩
    have h1 := hd z' hz
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, sqrt_zero, mul_zero, dist_zero_right, Real.norm_eq_abs] at h1
    rw [Real.dist_eq]
    exact (h z' z).trans_lt ((le_abs_self _).trans_lt h1)
  set f : EuclideanSpace ℝ ι → ℝ := fun y => F y.ofLp / L with hf
  have lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hf]
    simp only
    rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL, EuclideanSpace.dist_eq, mul_comm]
    simpa only [Real.dist_eq, sq_abs] using h x.ofLp y.ofLp
  have key := Access.Blow.difference_moment (E := EuclideanSpace ℝ ι) lip
  have mT : Measurable fun x : EuclideanSpace ℝ ι => x.ofLp := WithLp.measurable_ofLp 2 _
  set G : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal (exp (F p.2 / L - F p.1 / L)) with hG
  have mG : Measurable G := by
    have m := cont.measurable
    exact (((m.comp measurable_snd).div_const L).sub
      ((m.comp measurable_fst).div_const L)).exp.ennreal_ofReal
  have up : ∫⁻ p, G p ∂((gv ι).prod (gv ι)) ≤ ENNReal.ofReal (exp (π ^ 2 / 8)) := by
    rw [← std_coordinates ι, Measure.map_prod_map _ _ mT mT, lintegral_map mG (mT.prodMap mT)]
    refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (key.trans_eq ?_)
    · rfl
    · simp
  have down : ∫⁻ p, G p.swap ∂((gv ι).prod (gv ι)) ≤ ENNReal.ofReal (exp (π ^ 2 / 8)) :=
    (lintegral_prod_swap (μ := gv ι) (ν := gv ι) G).trans_le up
  have small : exp (π ^ 2 / 8) ≤ 4 := by
    have h1 : π ^ 2 / 8 ≤ log 4 := by
      have h2 := Real.pi_lt_d2
      have h3 := Real.pi_pos
      have h4 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      have h5 := Real.log_two_gt_d9
      nlinarith
    exact (exp_le_exp.2 h1).trans_eq (exp_log (by norm_num))
  have pair : ∫⁻ p, ENNReal.ofReal |F p.1 - F p.2| ∂((gv ι).prod (gv ι)) ≤
      ENNReal.ofReal (4 * L) := by
    have pt : ∀ p : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal |F p.1 - F p.2| ≤
        ENNReal.ofReal (L / 2) * G p + ENNReal.ofReal (L / 2) * G p.swap := fun p => by
      simp only [hG, Prod.fst_swap, Prod.snd_swap]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set t := F p.2 / L - F p.1 / L with ht
      have e1 : |F p.1 - F p.2| = L * |t| := by
        rw [ht, ← sub_div, abs_div, abs_of_pos hL, abs_sub_comm, mul_div_cancel₀ _ hL.ne']
      have e2 : F p.1 / L - F p.2 / L = -t := by rw [ht]; ring
      have h1 : |t| ≤ (exp t + exp (-t)) / 2 := by
        have h2 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
        have h3 : exp |t| ≤ exp t + exp (-t) := by
          rcases abs_choice t with h | h <;> rw [h]
          · linarith [exp_pos (-t)]
          · linarith [exp_pos t]
        nlinarith [sq_nonneg (|t| - 1)]
      rw [e1, e2]
      have h7 := mul_le_mul_of_nonneg_left h1 hL.le
      linarith
    refine (lintegral_mono pt).trans ?_
    have mG' : Measurable fun p : (ι → ℝ) × (ι → ℝ) => G p.swap := mG.comp measurable_swap
    rw [lintegral_add_left (mG.const_mul _), lintegral_const_mul _ mG, lintegral_const_mul _ mG']
    refine (add_le_add (mul_le_mul_right up _) (mul_le_mul_right down _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ L)
    linarith
  have coordinate : ∀ i : ι, Integrable (fun z : ι → ℝ => |z i|) (gv ι) := fun i => by
    classical
    have i1 := integrable_exp_linear (ι := ι) (Pi.single i 1)
    have i2 := integrable_exp_linear (ι := ι) (-Pi.single i 1)
    refine (i1.add i2).mono' (measurable_pi_apply i).abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, dotProduct_neg, dotProduct_single, mul_one]
    rcases abs_choice (z i) with h | h <;> rw [h]
    · linarith [add_one_le_exp (z i), exp_pos (-z i)]
    · linarith [add_one_le_exp (-z i), exp_pos (z i)]
  have iF : Integrable F (gv ι) := by
    refine ((integrable_const |F 0|).add
      ((integrable_finsetSum Finset.univ fun i _ => coordinate i).const_mul L)).mono'
      cont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h1 := h z 0
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 : √(∑ i, z i ^ 2) ≤ ∑ i, |z i| := by
      refine (sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 ?_
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |z i|)
        fun _ _ => abs_nonneg _
      simpa only [sq_abs] using this
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hL.le)
    have h4 := abs_sub_abs_le_abs_sub (F z) (F 0)
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  refine ⟨iF, ?_⟩
  have i2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => |F p.1 - F p.2|) ((gv ι).prod (gv ι)) :=
    ((iF.comp_fst _).sub (iF.comp_snd _)).abs
  have pair' : ∫ p, |F p.1 - F p.2| ∂((gv ι).prod (gv ι)) ≤ 4 * L := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      i2.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) pair
  refine le_trans ?_ pair'
  rw [integral_prod _ i2]
  refine integral_mono ((iF.sub (integrable_const _)).abs) i2.integral_prod_left fun z => ?_
  have e : F z - ∫ z', F z' ∂(gv ι) = ∫ z', (F z - F z') ∂(gv ι) := by
    rw [integral_sub (integrable_const _) iF, integral_const, probReal_univ, one_smul]
  simp only
  rw [e]
  exact abs_integral_le_integral_abs

/-- Changing one coordinate of independent draws to a fresh one does not change their law. -/
lemma update_pi {K : Type*} [Fintype K] [DecidableEq K] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : K) : ((Measure.pi fun _ : K => μ).prod μ).map (fun p => Function.update p.1 k p.2) =
      Measure.pi fun _ : K => μ := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  have mu : Measurable fun p : (K → ℝ) × ℝ => Function.update p.1 k p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = k
    · subst hj; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hj]; fun_prop
  have e : (fun p : (K → ℝ) × ℝ => Function.update p.1 k p.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi (Function.update A k Set.univ)) ×ˢ A k := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h k⟩
      by_cases hj : j = k
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = k
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [Measure.map_apply mu (MeasurableSet.univ_pi hA), e, Measure.prod_prod, Measure.pi_pi]
  have h1 : (∏ j, μ (Function.update A k Set.univ j)) = ∏ j ∈ Finset.univ.erase k, μ (A j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Function.update_self, measure_univ,
      mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]

section tilt

variable {S : Type} [Fintype S] [Nonempty S] {w : S → ℝ} {K : Type} [Fintype K]
  {M : K → Type} [∀ k, Fintype (M k)] (Φ : (k : K) → S → M k → ℝ)

/-- The Gaussian field of one feature map. -/
def lin (g : ((k : K) × M k) → ℝ) (k : K) (σ : S) : ℝ := ∑ i, g ⟨k, i⟩ * Φ k σ i

/-- The logarithm of the random factor on the weights. -/
def tilt (s : ℝ) (x : K → ℝ) (g : ((k : K) × M k) → ℝ) (σ : S) : ℝ := s * ∑ k, x k * lin Φ g k σ

/-- The overlap of two states under one feature map. -/
def ovl (k : K) (σ τ : S) : ℝ := ∑ i, Φ k σ i * Φ k τ i

variable (w) in
/-- The average over the field of an average over replicas. -/
noncomputable def avg (s : ℝ) (x : K → ℝ) {n : ℕ} (f : (Fin n → S) → ℝ) : ℝ :=
  ∫ g, rep w (tilt Φ s x g) f ∂(gv ((k : K) × M k))

variable (w) in
/-- The average overlap of a state with a fresh one. -/
noncomputable def next (s : ℝ) (x : K → ℝ) (g : ((k : K) × M k) → ℝ) (k : K) (τ : S) : ℝ :=
  ev w (tilt Φ s x g) (ovl Φ k τ)

variable (w) in
/-- The mean of one field. -/
noncomputable def centre (s : ℝ) (x : K → ℝ) (k : K) : ℝ :=
  ∫ g, ev w (tilt Φ s x g) (lin Φ g k) ∂(gv ((k : K) × M k))

variable (w) in
/-- The mean distance of one field from its mean. -/
noncomputable def scatter (s : ℝ) (x : K → ℝ) (k : K) : ℝ :=
  ∫ g, ev w (tilt Φ s x g) (fun σ => |lin Φ g k σ - centre w Φ s x k|) ∂(gv ((k : K) × M k))

variable (w) in
/-- The error in the identity for one feature map, one replica and one observable. -/
noncomputable def gap (s : ℝ) (x : K → ℝ) (k : K) {n : ℕ} (a : Fin n) (f : (Fin n → S) → ℝ) : ℝ :=
  (n : ℝ) * (∫ g, rep w (tilt Φ s x g) (fun σ => f σ * next w Φ s x g k (σ a))
      ∂(gv ((k : K) × M k))) -
    avg w Φ s x f * (∫ g, ev w (tilt Φ s x g) (next w Φ s x g k) ∂(gv ((k : K) × M k))) -
    ∑ l ∈ Finset.univ.erase a, avg w Φ s x (fun σ => f σ * ovl Φ k (σ a) (σ l))

variable {Φ}

omit [Fintype S] [Nonempty S] [Fintype K] in
lemma abs_ovl (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (k : K) (σ τ : S) : |ovl Φ k σ τ| ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Φ k σ) (Φ k τ)
  rw [hΦ, hΦ, one_mul] at h
  exact (sq_le_one_iff_abs_le_one _).1 h

omit [Fintype S] [Nonempty S] [Fintype K] in
lemma ovl_self (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (k : K) (σ : S) : ovl Φ k σ σ = 1 := by
  unfold ovl
  rw [← hΦ k σ]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

omit [Fintype S] [Nonempty S] [Fintype K] in
lemma lin_cont (k : K) (σ : S) : Continuous fun p : (((k : K) × M k) → ℝ) => lin Φ p k σ := by
  unfold lin; fun_prop

omit [Fintype S] [Nonempty S] in
lemma tilt_cont (s : ℝ) (σ : S) :
    Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => tilt Φ s p.1 p.2 σ := by
  unfold tilt lin; fun_prop

lemma pr_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) (σ : S) :
    Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => pr w (tilt Φ s p.1 p.2) σ := by
  unfold pr total
  refine Continuous.div (continuous_const.mul (tilt_cont s σ).rexp)
    (continuous_finsetSum _ fun τ _ => continuous_const.mul (tilt_cont s τ).rexp) fun p => ?_
  exact (total_pos (w := w) (tilt Φ s p.1 p.2) hw).ne'

lemma ev_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) {f : (K → ℝ) × (((k : K) × M k) → ℝ) → S → ℝ}
    (hf : ∀ σ, Continuous fun p => f p σ) :
    Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => ev w (tilt Φ s p.1 p.2) (f p) :=
  continuous_finsetSum _ fun σ _ => (pr_cont hw s σ).mul (hf σ)

lemma rep_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) {n : ℕ}
    {f : (K → ℝ) × (((k : K) × M k) → ℝ) → (Fin n → S) → ℝ}
    (hf : ∀ σ, Continuous fun p => f p σ) :
    Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => rep w (tilt Φ s p.1 p.2) (f p) :=
  continuous_finsetSum _ fun σ _ =>
    (continuous_finsetProd _ fun l _ => pr_cont hw s (σ l)).mul (hf σ)

lemma next_cont (hw : ∀ σ, 0 < w σ) (s : ℝ) (k : K) (τ : S) :
    Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => next w Φ s p.1 p.2 k τ :=
  ev_cont hw s fun _ => continuous_const

lemma pr_slice (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (σ : S) :
    Continuous fun g : ((k : K) × M k) → ℝ => pr w (tilt Φ s x g) σ := by
  have c : ∀ τ, Continuous fun g : ((k : K) × M k) → ℝ => tilt Φ s x g τ := fun τ => by
    unfold tilt lin; fun_prop
  unfold pr total
  exact Continuous.div (continuous_const.mul (c σ).rexp)
    (continuous_finsetSum _ fun τ _ => continuous_const.mul (c τ).rexp)
    fun g => (total_pos (w := w) (tilt Φ s x g) hw).ne'

lemma ev_slice (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) {f : (((k : K) × M k) → ℝ) → S → ℝ}
    (hf : ∀ σ, Continuous fun g => f g σ) :
    Continuous fun g : ((k : K) × M k) → ℝ => ev w (tilt Φ s x g) (f g) :=
  continuous_finsetSum _ fun σ _ => (pr_slice hw s x σ).mul (hf σ)

lemma rep_slice (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) {n : ℕ}
    {f : (((k : K) × M k) → ℝ) → (Fin n → S) → ℝ} (hf : ∀ σ, Continuous fun g => f g σ) :
    Continuous fun g : ((k : K) × M k) → ℝ => rep w (tilt Φ s x g) (f g) :=
  continuous_finsetSum _ fun σ _ =>
    (continuous_finsetProd _ fun l _ => pr_slice hw s x (σ l)).mul (hf σ)

lemma next_slice (hw : ∀ σ, 0 < w σ) (s : ℝ) (x : K → ℝ) (k : K) (τ : S) :
    Continuous fun g : ((k : K) × M k) → ℝ => next w Φ s x g k τ :=
  ev_slice hw s x fun _ => continuous_const

lemma abs_next (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (x : K → ℝ)
    (g : ((k : K) × M k) → ℝ) (k : K) (τ : S) : |next w Φ s x g k τ| ≤ 1 :=
  abs_ev_le _ hw fun σ => abs_ovl hΦ k τ σ

/-- A bounded continuous function is integrable against the field. -/
lemma field_integrable {F : (((k : K) × M k) → ℝ) → ℝ} (hF : Continuous F) {B : ℝ}
    (b : ∀ g, |F g| ≤ B) : Integrable F (gv ((k : K) × M k)) :=
  Integrable.of_bound hF.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact b g)

/-- An average of a bounded continuous function over the field depends continuously on the
strengths. -/
lemma field_cont {F : (K → ℝ) → (((k : K) × M k) → ℝ) → ℝ}
    (hF : Continuous fun p : (K → ℝ) × (((k : K) × M k) → ℝ) => F p.1 p.2) {B : ℝ}
    (b : ∀ x g, |F x g| ≤ B) : Continuous fun x => ∫ g, F x g ∂(gv ((k : K) × M k)) :=
  continuous_of_dominated
    (fun _ => (hF.comp (Continuous.prodMk_right _)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs]; exact b x g)
    (integrable_const B)
    (Filter.Eventually.of_forall fun _ => hF.comp (Continuous.prodMk_left _))

omit [Fintype S] [Nonempty S] in
lemma lin_integrable (k : K) (σ : S) :
    Integrable (fun g => lin Φ g k σ) (gv ((k : K) × M k)) := by
  classical
  set v : ((k : K) × M k) → ℝ := fun p => if p.1 = k then Φ p.1 σ p.2 else 0 with hv
  have e : ∀ g : ((k : K) × M k) → ℝ, g ⬝ᵥ v = lin Φ g k σ := fun g => by
    unfold dotProduct lin
    rw [Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp [hv]
    · intro j _ hj; simp [hv, hj]
    · exact fun h => absurd (Finset.mem_univ k) h
  refine ((integrable_exp_linear v).add (integrable_exp_linear (-v))).mono'
    ((lin_cont k σ).aestronglyMeasurable) (Filter.Eventually.of_forall fun g => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, dotProduct_neg, e]
  rcases abs_choice (lin Φ g k σ) with h | h <;> rw [h]
  · linarith [add_one_le_exp (lin Φ g k σ), exp_pos (-lin Φ g k σ)]
  · linarith [add_one_le_exp (-lin Φ g k σ), exp_pos (lin Φ g k σ)]

/-- **Gaussian integration by parts for replicas.** -/
lemma parts (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (x : K → ℝ) (k : K)
    {n : ℕ} (a : Fin n) {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) :
    ∫ g, rep w (tilt Φ s x g) (fun σ => f σ * lin Φ g k (σ a)) ∂(gv ((k : K) × M k)) =
      s * x k * ∫ g, rep w (tilt Φ s x g)
        (fun σ => f σ * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a)))
        ∂(gv ((k : K) × M k)) := by
  classical
  have gc : ∀ σ : Fin n → S, Continuous fun g : ((k : K) × M k) → ℝ =>
      ∏ l, pr w (tilt Φ s x g) (σ l) := fun σ =>
    continuous_finsetProd _ fun l _ => pr_slice hw s x (σ l)
  have nc : ∀ τ : S, Continuous fun g : ((k : K) × M k) → ℝ => next w Φ s x g k τ := fun τ =>
    next_slice hw s x k τ
  have prob : ∀ (g : ((k : K) × M k) → ℝ) (σ : Fin n → S),
      0 ≤ ∏ l, pr w (tilt Φ s x g) (σ l) ∧ ∏ l, pr w (tilt Φ s x g) (σ l) ≤ 1 := fun g σ => by
    refine ⟨Finset.prod_nonneg fun l _ => pr_nonneg _ hw _, ?_⟩
    rw [← rep_mass (w := w) (tilt Φ s x g) hw n]
    exact Finset.single_le_sum (f := fun σ => ∏ l, pr w (tilt Φ s x g) (σ l))
      (fun τ _ => Finset.prod_nonneg fun l _ => pr_nonneg _ hw _) (Finset.mem_univ σ)
  have one : ∀ σ : Fin n → S,
      ∫ g, lin Φ g k (σ a) * ∏ l, pr w (tilt Φ s x g) (σ l) ∂(gv ((k : K) × M k)) =
      ∫ g, (∏ l, pr w (tilt Φ s x g) (σ l)) *
        (s * x k * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a)))
        ∂(gv ((k : K) × M k)) := by
    intro σ
    set v : ((k : K) × M k) → ℝ := fun p => if p.1 = k then Φ p.1 (σ a) p.2 else 0 with hv
    have e : ∀ g : ((k : K) × M k) → ℝ, g ⬝ᵥ v = lin Φ g k (σ a) := fun g => by
      unfold dotProduct lin
      rw [Fintype.sum_sigma, Finset.sum_eq_single k]
      · simp [hv]
      · intro j _ hj; simp [hv, hj]
      · exact fun h => absurd (Finset.mem_univ k) h
    have dv : ∀ j τ, lin Φ v j τ = if j = k then ovl Φ k (σ a) τ else 0 := fun j τ => by
      unfold lin ovl
      by_cases h : j = k
      · subst h; simp [hv]
      · simp [hv, h]
    have tv : ∀ τ, tilt Φ s x v τ = s * x k * ovl Φ k (σ a) τ := fun τ => by
      unfold tilt
      simp only [dv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have shift : ∀ (g : ((k : K) × M k) → ℝ) (t : ℝ),
        tilt Φ s x (g + t • v) = fun τ => tilt Φ s x g τ + t * tilt Φ s x v τ := fun g t => by
      funext τ
      have l : ∀ j, lin Φ (g + t • v) j τ = lin Φ g j τ + t * lin Φ v j τ := fun j => by
        unfold lin
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      unfold tilt
      simp only [l, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    set F : (((k : K) × M k) → ℝ) → ℝ := fun g => ∏ l, pr w (tilt Φ s x g) (σ l) with hF
    set F' : (((k : K) × M k) → ℝ) → ℝ := fun g => F g *
      ∑ l, (tilt Φ s x v (σ l) - ev w (tilt Φ s x g) (tilt Φ s x v)) with hF'
    have cF' : Continuous F' := (gc σ).mul (continuous_finsetSum _ fun l _ =>
      continuous_const.sub (ev_slice hw s x fun _ => continuous_const))
    have tb : ∀ τ, |tilt Φ s x v τ| ≤ |s * x k| := fun τ => by
      rw [tv, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_ovl hΦ _ _ _)
    have bF' : ∀ g, |F' g| ≤ ∑ _l : Fin n, (|s * x k| + |s * x k|) := fun g => by
      rw [hF']
      simp only
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      · rw [hF, abs_of_nonneg (prob g σ).1]; exact (prob g σ).2
      · exact (abs_sub _ _).trans (add_le_add (tb _) (abs_ev_le _ hw tb))
    have d : ∀ (g : ((k : K) × M k) → ℝ) (t : ℝ),
        HasDerivAt (fun t : ℝ => F (g + t • v)) (F' (g + t • v)) t := fun g t => by
      have h := prod_deriv (tilt Φ s x g) (tilt Φ s x v) hw t σ
      have e1 : (fun t : ℝ => F (g + t • v)) = fun t =>
          ∏ l, pr w (fun τ => tilt Φ s x g τ + t * tilt Φ s x v τ) (σ l) := by
        funext r
        rw [hF]
        simp only [shift]
      rw [e1, hF', hF]
      simp only [shift]
      exact h
    have key := stein v (F := F) (F' := F') (gc σ).measurable cF'.measurable (B := 1)
      (fun g => by rw [hF, abs_of_nonneg (prob g σ).1]; exact (prob g σ).2) bF' d
    simp only [e] at key
    refine key.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
    simp only [hF', hF]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e2 : ev w (tilt Φ s x g) (tilt Φ s x v) = s * x k * next w Φ s x g k (σ a) := by
      unfold next
      rw [← ev_const_mul]
      exact congrArg _ (funext tv)
    rw [e2, tv]
    ring
  have il : ∀ σ : Fin n → S, Integrable (fun g : ((k : K) × M k) → ℝ =>
      (∏ l, pr w (tilt Φ s x g) (σ l)) * (f σ * lin Φ g k (σ a))) (gv ((k : K) × M k)) :=
    fun σ => by
    refine (lin_integrable (Φ := Φ) k (σ a)).abs.mono'
      ((gc σ).mul (continuous_const.mul (lin_cont k (σ a)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (prob g σ).1]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (prob g σ).2).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hf σ))
  have ir : ∀ σ : Fin n → S, Integrable (fun g : ((k : K) × M k) → ℝ =>
      (∏ l, pr w (tilt Φ s x g) (σ l)) *
        (f σ * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a)))) (gv ((k : K) × M k)) :=
    fun σ => by
    refine field_integrable ((gc σ).mul (continuous_const.mul (continuous_finsetSum _ fun l _ =>
      continuous_const.sub (nc _)))) (B := ∑ _l : Fin n, (1 + 1)) fun g => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (prob g σ).1]
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (prob g σ).2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hf σ)).trans
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
    exact (abs_sub _ _).trans (add_le_add (abs_ovl hΦ _ _ _) (abs_next hw hΦ _ _ _ _ _))
  unfold rep
  rw [integral_finsetSum _ fun σ _ => il σ, integral_finsetSum _ fun σ _ => ir σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∫ g, (∏ l, pr w (tilt Φ s x g) (σ l)) * (f σ * lin Φ g k (σ a))
      ∂(gv ((k : K) × M k)) =
      f σ * ∫ g, lin Φ g k (σ a) * ∏ l, pr w (tilt Φ s x g) (σ l) ∂(gv ((k : K) × M k)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only; ring)
  rw [h1, one, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only; ring)

/-- The mean of a field is its strength times one minus the mean overlap of two states. -/
lemma centre_eq (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (x : K → ℝ)
    (k : K) : centre w Φ s x k = s * x k *
      (1 - ∫ g, ev w (tilt Φ s x g) (next w Φ s x g k) ∂(gv ((k : K) × M k))) := by
  have h := parts hw hΦ s x k (n := 1) 0 (f := fun _ => 1) (fun _ => by simp)
  have ic : Integrable (fun g : ((k : K) × M k) → ℝ => ev w (tilt Φ s x g) (next w Φ s x g k))
      (gv ((k : K) × M k)) :=
    field_integrable (ev_slice hw s x fun σ => next_slice hw s x k σ) (B := 1) fun g => abs_ev_le _ hw fun τ => abs_next hw hΦ _ _ _ _ _
  have l : ∀ g : ((k : K) × M k) → ℝ, rep w (tilt Φ s x g)
      (fun σ : Fin 1 → S => 1 * lin Φ g k (σ 0)) = ev w (tilt Φ s x g) (lin Φ g k) := fun g => by
    simp only [one_mul]
    exact rep_coord _ hw 0 (lin Φ g k)
  have r : ∀ g : ((k : K) × M k) → ℝ, rep w (tilt Φ s x g) (fun σ : Fin 1 → S =>
      1 * ∑ l, (ovl Φ k (σ 0) (σ l) - next w Φ s x g k (σ 0))) =
      1 - ev w (tilt Φ s x g) (next w Φ s x g k) := fun g => by
    have e : (fun σ : Fin 1 → S => 1 * ∑ l, (ovl Φ k (σ 0) (σ l) - next w Φ s x g k (σ 0))) =
        fun σ => (fun τ => 1 - next w Φ s x g k τ) (σ 0) := by
      funext σ
      simp [ovl_self hΦ]
    rw [e, rep_coord _ hw 0 (fun τ => 1 - next w Φ s x g k τ), ev_sub, ev_const _ hw]
  simp only [l, r] at h
  rw [integral_sub (integrable_const _) ic, integral_const, probReal_univ, one_smul] at h
  exact h

/-- **The identity, up to the scatter of the field.** -/
lemma gap_le (hw : ∀ σ, 0 < w σ) (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) (s : ℝ) (x : K → ℝ) (k : K)
    {n : ℕ} (a : Fin n) {f : (Fin n → S) → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (hs : 0 ≤ s * x k) :
    s * x k * |gap w Φ s x k a f| ≤ scatter w Φ s x k := by
  classical
  have h := parts hw hΦ s x k a hf
  have rc : ∀ {F : (((k : K) × M k) → ℝ) → (Fin n → S) → ℝ} {B : ℝ}, (∀ σ, Continuous fun g => F g σ) →
      (∀ g σ, |F g σ| ≤ B) → Integrable (fun g => rep w (tilt Φ s x g) (F g))
        (gv ((k : K) × M k)) := fun {F B} c b =>
    field_integrable (rep_slice hw s x c) (B := B) fun g => abs_rep_le _ hw (b g)
  have nc : ∀ τ : S, Continuous fun g : ((k : K) × M k) → ℝ => next w Φ s x g k τ := fun τ =>
    next_slice hw s x k τ
  have i0 : Integrable (fun g : ((k : K) × M k) → ℝ => rep w (tilt Φ s x g) f) (gv ((k : K) × M k)) :=
    rc (F := fun _ => f) (B := 1) (fun _ => continuous_const) fun _ σ => hf σ
  have i1 : Integrable (fun g : ((k : K) × M k) → ℝ => rep w (tilt Φ s x g)
      (fun σ => f σ * next w Φ s x g k (σ a))) (gv ((k : K) × M k)) :=
    rc (B := 1) (fun σ => continuous_const.mul (nc _)) fun g σ => by
      rw [abs_mul]
      exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_next hw hΦ _ _ _ _ _)
  have i2 : ∀ l : Fin n, Integrable (fun g : ((k : K) × M k) → ℝ => rep w (tilt Φ s x g)
      (fun σ => f σ * ovl Φ k (σ a) (σ l))) (gv ((k : K) × M k)) := fun l =>
    rc (F := fun _ σ => f σ * ovl Φ k (σ a) (σ l)) (B := 1) (fun _ => continuous_const)
      fun _ σ => by
      rw [abs_mul]
      exact mul_le_one₀ (hf σ) (abs_nonneg _) (abs_ovl hΦ _ _ _)
  have split : ∫ g, rep w (tilt Φ s x g)
        (fun σ => f σ * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a)))
        ∂(gv ((k : K) × M k)) =
      avg w Φ s x f + (∑ l ∈ Finset.univ.erase a, avg w Φ s x (fun σ => f σ * ovl Φ k (σ a) (σ l)))
        - n * ∫ g, rep w (tilt Φ s x g) (fun σ => f σ * next w Φ s x g k (σ a))
          ∂(gv ((k : K) × M k)) := by
    have pt : ∀ g : ((k : K) × M k) → ℝ, rep w (tilt Φ s x g)
        (fun σ => f σ * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a))) =
        rep w (tilt Φ s x g) f +
          (∑ l ∈ Finset.univ.erase a, rep w (tilt Φ s x g) (fun σ => f σ * ovl Φ k (σ a) (σ l)))
          - n * rep w (tilt Φ s x g) (fun σ => f σ * next w Φ s x g k (σ a)) := fun g => by
      have e : (fun σ : Fin n → S => f σ * ∑ l, (ovl Φ k (σ a) (σ l) - next w Φ s x g k (σ a))) =
          fun σ => (f σ + ∑ l ∈ Finset.univ.erase a, f σ * ovl Φ k (σ a) (σ l)) -
            n * (f σ * next w Φ s x g k (σ a)) := by
        funext σ
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.add_sum_erase _ (fun l => ovl Φ k (σ a) (σ l)) (Finset.mem_univ a),
          ovl_self hΦ, ← Finset.mul_sum]
        ring
      rw [e, rep_sub, rep_add, rep_sum, rep_const_mul]
    simp only [pt, avg]
    have i3 := integrable_finsetSum (Finset.univ.erase a) fun l _ => i2 l
    rw [integral_sub (i0.fun_add i3) (i1.const_mul _), integral_add i0 i3,
      integral_finsetSum _ fun l _ => i2 l, integral_const_mul]
  have il : Integrable (fun g : ((k : K) × M k) → ℝ => rep w (tilt Φ s x g)
      (fun σ => f σ * lin Φ g k (σ a))) (gv ((k : K) × M k)) := by
    refine (integrable_finsetSum Finset.univ fun τ _ => (lin_integrable (Φ := Φ) k τ).abs).mono'
      (rep_slice hw s x (f := fun g σ => f σ * lin Φ g k (σ a)) fun σ =>
        continuous_const.mul (lin_cont k (σ a))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs]
    refine abs_rep_le _ hw fun σ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf σ)).trans
      (Finset.single_le_sum (f := fun τ => |lin Φ g k τ|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (σ a)))
  have difference : ∫ g, rep w (tilt Φ s x g) (fun σ => f σ * (lin Φ g k (σ a) - centre w Φ s x k))
      ∂(gv ((k : K) × M k)) = -(s * x k * gap w Φ s x k a f) := by
    have pt : ∀ g : ((k : K) × M k) → ℝ, rep w (tilt Φ s x g)
        (fun σ => f σ * (lin Φ g k (σ a) - centre w Φ s x k)) =
        rep w (tilt Φ s x g) (fun σ => f σ * lin Φ g k (σ a)) -
          centre w Φ s x k * rep w (tilt Φ s x g) f := fun g => by
      rw [← rep_const_mul, ← rep_sub]
      exact congrArg _ (funext fun σ => by ring)
    simp only [pt]
    rw [integral_sub il (i0.const_mul _), integral_const_mul, h, split, centre_eq hw hΦ]
    unfold gap avg
    ring
  have id : Integrable (fun g : ((k : K) × M k) → ℝ => ev w (tilt Φ s x g)
      (fun σ => |lin Φ g k σ - centre w Φ s x k|)) (gv ((k : K) × M k)) := by
    refine (integrable_finsetSum Finset.univ fun τ _ =>
      ((lin_integrable (Φ := Φ) k τ).sub (integrable_const (centre w Φ s x k))).abs).mono'
      (ev_slice hw s x fun σ => ((lin_cont k σ).sub continuous_const).abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ev_nonneg _ hw fun _ => abs_nonneg _)]
    exact ev_le_sum _ hw fun _ => abs_nonneg _
  have bound : |∫ g, rep w (tilt Φ s x g) (fun σ => f σ * (lin Φ g k (σ a) - centre w Φ s x k))
      ∂(gv ((k : K) × M k))| ≤ scatter w Φ s x k := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le id (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, ← rep_coord (tilt Φ s x g) hw a
      (fun σ => |lin Φ g k σ - centre w Φ s x k|)]
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [neg_le, ← neg_one_mul, ← rep_const_mul]
      refine rep_mono _ hw fun σ => ?_
      have h1 := neg_abs_le (f σ * (lin Φ g k (σ a) - centre w Φ s x k))
      rw [abs_mul] at h1
      have h2 := mul_le_of_le_one_left (abs_nonneg (lin Φ g k (σ a) - centre w Φ s x k)) (hf σ)
      linarith
    · refine rep_mono _ hw fun σ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf σ)
  rw [difference, abs_neg, abs_mul, abs_of_nonneg hs] at bound
  exact bound

end tilt

end Access.Gibbs
#print axioms Access.Gibbs.mean_deviation
#print axioms Access.Gibbs.update_pi
#print axioms Access.Gibbs.parts
#print axioms Access.Gibbs.centre_eq
#print axioms Access.Gibbs.gap_le
