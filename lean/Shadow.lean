import Axes
import Foliage

/-! Coordinates at each node of a path. In these coordinates two matrix functions of the inputs
have small conditional tails, uniformly in the dimension. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Grove

variable {E : Type*} [MeasurableSpace E] {m d r : ℕ}

/-- A column. -/
def col (A : Fin d → Fin r → ℝ) (k : Fin r) : Fin d → ℝ := fun x => A x k

/-- Coordinates at each node, with tails controlled by `τ`. -/
structure Frames (ν : Measure E) (q a : (Fin m → E) → Fin d → Fin r → ℝ) (τ : ℕ → ℝ)
    (O : ℕ → (Fin m → E) → Fin d → Fin d → ℝ) : Prop where
  meas : ∀ j, Measurable (O j)
  left : ∀ j g, (Matrix.of (O j g))ᵀ * Matrix.of (O j g) = 1
  right : ∀ j g, Matrix.of (O j g) * (Matrix.of (O j g))ᵀ = 1
  past : ∀ j h s, O j (mix j h s) = O j h
  tail_fst : ∀ j h L (x : Fin d → ℝ), (∀ i, i.1 < L → x i = 0) →
    ∫⁻ s, ENNReal.ofReal (∑ k, ((Matrix.of (O j h) *ᵥ x) ⬝ᵥ col (q (mix j h s)) k) ^ 2)
      ∂(Measure.pi fun _ : Fin m => ν) ≤ ENNReal.ofReal (τ L * (x ⬝ᵥ x))
  tail_snd : ∀ j h L (x : Fin d → ℝ), (∀ i, i.1 < L → x i = 0) →
    ∫⁻ s, ENNReal.ofReal (∑ k, ((Matrix.of (O j h) *ᵥ x) ⬝ᵥ col (a (mix j h s)) k) ^ 2)
      ∂(Measure.pi fun _ : Fin m => ν) ≤ ENNReal.ofReal (τ L * (x ⬝ᵥ x))

/-- Sum of the two second moments at one input. -/
def twin (q a : Fin d → Fin r → ℝ) (x y : Fin d) : ℝ :=
  ∑ k, (q x k * q y k + a x k * a y k)

lemma twin_form (q a : Fin d → Fin r → ℝ) (w : Fin d → ℝ) :
    ∑ x, ∑ y, w x * w y * twin q a x y = ∑ k, ((w ⬝ᵥ col q k) ^ 2 + (w ⬝ᵥ col a k) ^ 2) := by
  have h1 : ∀ (A : Fin d → Fin r → ℝ) k,
      (w ⬝ᵥ col A k) ^ 2 = ∑ x, ∑ y, w x * w y * (A x k * A y k) := fun A k => by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [col]; ring
  simp_rw [h1, twin, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma twin_le {q a : Fin d → Fin r → ℝ} {B : ℝ}
    (hB : ∑ x, ∑ k, (q x k ^ 2 + a x k ^ 2) ≤ B) (x y : Fin d) : |twin q a x y| ≤ B := by
  have h1 : ∀ x, ∑ k, (q x k ^ 2 + a x k ^ 2) ≤ B := fun x =>
    (Finset.single_le_sum (f := fun x => ∑ k, (q x k ^ 2 + a x k ^ 2))
      (fun x _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ x)).trans hB
  have h2 : |twin q a x y| ≤
      ∑ k, ((q x k ^ 2 + a x k ^ 2) / 2 + (q y k ^ 2 + a y k ^ 2) / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q x k - q y k), sq_nonneg (a x k - a y k),
      sq_nonneg (q x k + q y k), sq_nonneg (a x k + a y k)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h2
  linarith [h1 x, h1 y]

/-- Conditional second moment at a node. -/
noncomputable def second (ν : Measure E) (q a : (Fin m → E) → Fin d → Fin r → ℝ) (j : ℕ)
    (h : Fin m → E) (x y : Fin d) : ℝ :=
  ∫ s, twin (q (mix j h s)) (a (mix j h s)) x y ∂(Measure.pi fun _ : Fin m => ν)

section moments
variable {ν : Measure E} [IsProbabilityMeasure ν] {q a : (Fin m → E) → Fin d → Fin r → ℝ}

lemma measurable_twin (hq : Measurable q) (ha : Measurable a) (x y : Fin d) :
    Measurable fun g => twin (q g) (a g) x y := by
  have h1 : ∀ x k, Measurable fun g => q g x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hq)
  have h2 : ∀ x k, Measurable fun g => a g x k := fun x k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply x).comp ha)
  exact Finset.measurable_sum _ fun k _ => ((h1 x k).mul (h1 y k)).add ((h2 x k).mul (h2 y k))

lemma measurable_rest (j : ℕ) (h : Fin m → E) : Measurable fun s => mix j h s :=
  (measurable_mix j).comp measurable_prodMk_left

lemma twin_integrable (hq : Measurable q) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ B) (j : ℕ) (h : Fin m → E) (x y : Fin d) :
    Integrable (fun s => twin (q (mix j h s)) (a (mix j h s)) x y)
      (Measure.pi fun _ : Fin m => ν) :=
  Integrable.of_bound ((measurable_twin hq ha x y).comp (measurable_rest j h)).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun _ => twin_le (hB _) x y)

lemma measurable_second (hq : Measurable q) (ha : Measurable a) (j : ℕ) :
    Measurable (second ν q a j) := by
  refine measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y => ?_
  have h1 : Measurable fun p : (Fin m → E) × (Fin m → E) =>
      twin (q (mix j p.1 p.2)) (a (mix j p.1 p.2)) x y :=
    (measurable_twin hq ha x y).comp (measurable_mix j)
  exact (h1.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : Fin m => ν)).measurable

lemma second_form (hq : Measurable q) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ B) (j : ℕ) (h : Fin m → E)
    (w : Fin d → ℝ) :
    w ⬝ᵥ (Matrix.of (second ν q a j h)) *ᵥ w = ∫ s, ∑ k, ((w ⬝ᵥ col (q (mix j h s)) k) ^ 2 +
      (w ⬝ᵥ col (a (mix j h s)) k) ^ 2) ∂(Measure.pi fun _ : Fin m => ν) := by
  have i1 := twin_integrable (ν := ν) hq ha hB j h
  simp_rw [← twin_form]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (i1 x y).const_mul _,
    dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (i1 x y).const_mul _, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, Matrix.of_apply]
  simp only [second]
  ring

lemma second_psd (hq : Measurable q) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ B) (j : ℕ) (h : Fin m → E) :
    (Matrix.of (second ν q a j h)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext x y
    simp only [conjTranspose_apply, star_trivial, Matrix.of_apply, second, twin]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [star_trivial, second_form hq ha hB]
    exact integral_nonneg fun s => Finset.sum_nonneg fun k _ => by positivity

lemma second_trace (hq : Measurable q) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ B) (j : ℕ) (h : Fin m → E) :
    (Matrix.of (second ν q a j h)).trace ≤ B := by
  have i1 := twin_integrable (ν := ν) hq ha hB j h
  have e1 : (Matrix.of (second ν q a j h)).trace =
      ∫ s, ∑ x, twin (q (mix j h s)) (a (mix j h s)) x x ∂(Measure.pi fun _ : Fin m => ν) := by
    rw [integral_finsetSum _ fun x _ => i1 x x]
    rfl
  rw [e1]
  refine (integral_mono (integrable_finsetSum _ fun x _ => i1 x x) (integrable_const B)
    fun s => ?_).trans (by simp)
  refine le_trans (le_of_eq ?_) (hB (mix j h s))
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring

omit [IsProbabilityMeasure ν] in
lemma second_past (j : ℕ) (h t : Fin m → E) : second ν q a j (mix j h t) = second ν q a j h := by
  funext x y
  simp only [second, mix_mix]

/-- **Coordinates at the nodes** exist, with a tail bound that does not depend on the dimension. -/
theorem exists_frames (hq : Measurable q) (ha : Measurable a) {B : ℝ}
    (hB : ∀ g, ∑ x, ∑ k, (q g x k ^ 2 + a g x k ^ 2) ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, Frames ν q a (fun L => B / (L + 1) + ε) O := by
  obtain ⟨f, mf, hf, ht⟩ := Axes.exists_choice d hε
  have key : ∀ j h (L : ℕ) (x : Fin d → ℝ), (∀ i, i.1 < L → x i = 0) →
      ∫ s, ∑ k, (((Matrix.of (f (second ν q a j h)) *ᵥ x) ⬝ᵥ col (q (mix j h s)) k) ^ 2 +
        ((Matrix.of (f (second ν q a j h)) *ᵥ x) ⬝ᵥ col (a (mix j h s)) k) ^ 2)
        ∂(Measure.pi fun _ : Fin m => ν) ≤ (B / (L + 1) + ε) * (x ⬝ᵥ x) := by
    intro j h L x hx
    rw [← second_form hq ha hB]
    have h1 := ht _ (second_psd (ν := ν) hq ha hB j h) L x hx
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
    have := div_le_div_of_nonneg_right (second_trace (ν := ν) hq ha hB j h)
      (by positivity : (0 : ℝ) ≤ L + 1)
    linarith
  have mc : ∀ {p : (Fin m → E) → Fin d → Fin r → ℝ}, Measurable p → ∀ j h (w : Fin d → ℝ) k,
      Measurable fun s => w ⬝ᵥ col (p (mix j h s)) k := fun {p} hp j h w k =>
    Finset.measurable_sum _ fun x _ => ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp
      (hp.comp (measurable_rest j h)))).const_mul (w x)
  have ib : ∀ j h (w : Fin d → ℝ), Integrable (fun s => ∑ k, ((w ⬝ᵥ col (q (mix j h s)) k) ^ 2 +
      (w ⬝ᵥ col (a (mix j h s)) k) ^ 2)) (Measure.pi fun _ : Fin m => ν) := fun j h w => by
    simp_rw [← twin_form]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (twin_integrable hq ha hB j h x y).const_mul _
  refine ⟨fun j h => f (second ν q a j h), fun j => mf.comp (measurable_second hq ha j),
    fun j h => (hf _).1, fun j h => (hf _).2, fun j h s => by rw [second_past],
    fun j h L x hx => ?_, fun j h L x hx => ?_⟩
  all_goals
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (key j h L x hx))
    rw [ofReal_integral_eq_lintegral_ofReal (ib j h _)
      (Filter.Eventually.of_forall fun s => Finset.sum_nonneg fun k _ => by positivity)]
    refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun k _ => ?_)
    first
      | exact le_add_of_nonneg_right (sq_nonneg _)
      | exact le_add_of_nonneg_left (sq_nonneg _)

end moments

end Access.Grove

#print axioms Access.Grove.exists_frames
