import Mathlib.Probability.Distributions.Gaussian.Real

/-! The part of a Gaussian variable above a high level, and the mean square root of a grid. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Access.Peak

lemma integrable_density {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)] at hf
  simpa [toReal_gaussianPDF, smul_eq_mul] using hf

/-- Moving the density past a level `a` costs the factor `exp (-a² / 2)`. -/
lemma density_shift {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hy : 0 ≤ y) (hx : x ^ 2 = (y + a) ^ 2) :
    gaussianPDFReal 0 1 x ≤ Real.exp (-a ^ 2 / 2) * gaussianPDFReal 0 1 y := by
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  simp only [sub_zero, NNReal.coe_one, mul_one, hx]
  nlinarith [mul_nonneg hy ha]

lemma sq_integrable : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma half_integrable (s : ℝ) (hs : s ^ 2 = 1) :
    Integrable (fun x : ℝ => (max (s * x) 0) ^ 2) (gaussianReal 0 1) := by
  refine sq_integrable.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h : (s * x) ^ 2 = x ^ 2 := by rw [mul_pow, hs, one_mul]
  rcases le_total (s * x) 0 with h1 | h1
  · rw [max_eq_right h1, zero_pow two_ne_zero]; exact sq_nonneg x
  · rw [max_eq_left h1, h]

/-- One side of the excess. -/
lemma side {a : ℝ} (ha : 0 ≤ a) {s : ℝ} (hs : s ^ 2 = 1) :
    ∫ x, (max (s * x - a) 0) ^ 2 ∂(gaussianReal 0 1) ≤
      Real.exp (-a ^ 2 / 2) * ∫ x, (max (s * x) 0) ^ 2 ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  simp only [smul_eq_mul]
  have h1 := integral_sub_right_eq_self (μ := volume)
    (fun y => gaussianPDFReal 0 1 (y + s * a) * (max (s * y) 0) ^ 2) (s * a)
  have h2 : ∀ x : ℝ, s * (x - s * a) = s * x - a := fun x => by linear_combination -a * hs
  simp only [sub_add_cancel, h2] at h1
  rw [h1]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
    ((integrable_density (half_integrable s hs)).const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rcases le_total (s * y) 0 with h3 | h3
  · rw [max_eq_right h3]; simp
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 : gaussianPDFReal 0 1 y = gaussianPDFReal 0 1 (s * y) := by
      simp only [gaussianPDFReal, sub_zero, mul_pow, hs, one_mul]
    rw [h4]
    refine density_shift ha h3 ?_
    have h5 : (y + s * a) ^ 2 = s ^ 2 * (y + s * a) ^ 2 := by rw [hs, one_mul]
    rw [h5, ← mul_pow]
    congr 1
    linear_combination a * hs

/-- The mean square of a standard normal variable above the level `a`. -/
theorem peak_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ x, (max (|x| - a) 0) ^ 2 ∂(gaussianReal 0 1) ≤ Real.exp (-a ^ 2 / 2) := by
  have i1 : ∀ s : ℝ, s ^ 2 = 1 →
      Integrable (fun x : ℝ => (max (s * x - a) 0) ^ 2) (gaussianReal 0 1) := fun s hs => by
    refine (half_integrable s hs).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  have e : ∀ b : ℝ, 0 ≤ b → ∀ x : ℝ, (max (|x| - b) 0) ^ 2 =
      (max (1 * x - b) 0) ^ 2 + (max (-1 * x - b) 0) ^ 2 := by
    intro b hb x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, one_mul, max_eq_right (a := -1 * x - b) (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (a := 1 * x - b) (by linarith), neg_one_mul]; ring
  simp_rw [e a ha]
  rw [integral_add (i1 1 (by norm_num)) (i1 (-1) (by norm_num))]
  have h1 := side ha (s := 1) (by norm_num)
  have h2 := side ha (s := -1) (by norm_num)
  have h3 : ∫ x, (max (1 * x) 0) ^ 2 ∂(gaussianReal 0 1) +
      ∫ x, (max (-1 * x) 0) ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [← integral_add (half_integrable 1 (by norm_num)) (half_integrable (-1) (by norm_num))]
    have h4 : ∀ x : ℝ, (max (1 * x) 0) ^ 2 + (max (-1 * x) 0) ^ 2 = x ^ 2 := by
      intro x
      have := e 0 le_rfl x
      simp only [sub_zero] at this
      rw [← this, max_eq_left (abs_nonneg x), sq_abs]
    simp_rw [h4]
    have h5 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h5
    simpa using h5
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by rw [← mul_add, h3, mul_one]

/-- The same for a centered variable with variance `v ≤ t ≤ 1` above the level `a √t`. -/
theorem peak_scaled {a v t : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hvt : v ≤ t) (ht : t ≤ 1) :
    ∫ x, (max (|x| - a * √t) 0) ^ 2 ∂(gaussianReal 0 v.toNNReal) ≤ Real.exp (-a ^ 2 / 2) := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have h2 : (.mk (√v ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = v.toNNReal := by
    ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]
  rw [mul_zero, h2] at h1
  rw [← h1, integral_map (by fun_prop) (by fun_prop)]
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) ?_
    (Filter.Eventually.of_forall fun x => ?_)) (peak_sq ha)
  · refine sq_integrable.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs x]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg x)) 2
  · refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (le_max_right _ _)) 2
    have h3 : √v ≤ √t := Real.sqrt_le_sqrt hvt
    have h4 : √t ≤ 1 := Real.sqrt_le_one.2 ht
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
    have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg x)
    calc √v * |x| - a * √t ≤ √t * (|x| - a) := by linarith
      _ ≤ √t * max (|x| - a) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg t)
      _ ≤ max (|x| - a) 0 := mul_le_of_le_one_left (le_max_right _ _) h4

/-- Upper bound for sums of square roots. -/
lemma sum_sqrt_le (k : ℕ) :
    ∑ i ∈ Finset.range k, √((i : ℝ) + 1) ≤ 2 / 3 * (k * √k) + √k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    set x := √(k : ℝ) with hx
    set y := √((k : ℝ) + 1) with hy
    have h1 : x ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
    have h2 : y ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
    have h3 : 0 ≤ x := Real.sqrt_nonneg _
    have h4 : x ≤ y := Real.sqrt_le_sqrt (by linarith)
    have h5 : 0 < y := Real.sqrt_pos.2 (by positivity)
    have h6 : y ^ 2 - x ^ 2 = 1 := by rw [h1, h2]; ring
    have h7 : x * (x + y) * 3 ≤ 2 * (y ^ 2 + x * y + x ^ 2) := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * y + x by positivity) (sub_nonneg.2 h4)]
    have h8 : 3 * x ≤ 2 * (y ^ 3 - x ^ 3) := by
      have h9 : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + x * y + x ^ 2) := by ring
      have h10 : (y - x) * (x + y) = 1 := by linear_combination h6
      have h11 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 h4)
      have h12 : (y - x) * (x * (x + y) * 3) = 3 * x := by linear_combination 3 * x * h10
      rw [h9]; linarith
    have h13 : (k : ℝ) * x = x ^ 3 := by rw [← h1]; ring
    have h14 : ((k : ℝ) + 1) * y = y ^ 3 := by rw [← h2]; ring
    rw [h13] at ih
    rw [h14]
    linarith

/-- Lower bound for sums of square roots. -/
lemma le_sum_sqrt (k : ℕ) :
    2 / 3 * (k * √k) ≤ ∑ i ∈ Finset.range k, √((i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    set x := √(k : ℝ) with hx
    set y := √((k : ℝ) + 1) with hy
    have h1 : x ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
    have h2 : y ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
    have h3 : 0 ≤ x := Real.sqrt_nonneg _
    have h4 : x ≤ y := Real.sqrt_le_sqrt (by linarith)
    have h5 : 0 < y := Real.sqrt_pos.2 (by positivity)
    have h6 : y ^ 2 - x ^ 2 = 1 := by rw [h1, h2]; ring
    have h7 : 2 * (y ^ 2 + x * y + x ^ 2) ≤ y * (x + y) * 3 := by
      nlinarith [mul_nonneg (show 0 ≤ y + 2 * x by positivity) (sub_nonneg.2 h4)]
    have h8 : 2 * (y ^ 3 - x ^ 3) ≤ 3 * y := by
      have h9 : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + x * y + x ^ 2) := by ring
      have h10 : (y - x) * (x + y) = 1 := by linear_combination h6
      have h11 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 h4)
      have h12 : (y - x) * (y * (x + y) * 3) = 3 * y := by linear_combination 3 * y * h10
      rw [h9]; linarith
    have h13 : (k : ℝ) * x = x ^ 3 := by rw [← h1]; ring
    have h14 : ((k : ℝ) + 1) * y = y ^ 3 := by rw [← h2]; ring
    rw [h13] at ih
    rw [h14]
    linarith

lemma grid_scale (k : ℕ) (i : ℝ) : √(i / k) = √i / √k :=
  Real.sqrt_div' i (Nat.cast_nonneg k)

/-- The mean square root over a grid, from above. -/
theorem grid_le {k : ℕ} (hk : 0 < k) :
    (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, √(((i : ℝ) + 1) / k) ≤ 2 / 3 + 1 / k := by
  simp_rw [grid_scale k, ← Finset.sum_div]
  have h0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : 0 < √(k : ℝ) := Real.sqrt_pos.2 h0
  have h2 := div_le_div_of_nonneg_right (sum_sqrt_le k) h1.le
  calc _ ≤ (k : ℝ)⁻¹ * ((2 / 3 * (k * √k) + √k) / √k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- The mean square root over a grid without its last point, from below. -/
theorem le_grid {k : ℕ} (hk : 0 < k) :
    2 / 3 - 1 / k ≤ (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, √((i : ℝ) / k) := by
  simp_rw [grid_scale k, ← Finset.sum_div]
  have h0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : 0 < √(k : ℝ) := Real.sqrt_pos.2 h0
  have h2 : ∑ i ∈ Finset.range k, √((i : ℝ) + 1) = ∑ i ∈ Finset.range k, √(i : ℝ) + √k := by
    have h3 := Finset.sum_range_succ (fun i : ℕ => √(i : ℝ)) k
    rw [Finset.sum_range_succ'] at h3
    simpa using h3
  have h3 : (2 / 3 * (k * √k) - √k) / √k ≤ (∑ i ∈ Finset.range k, √(i : ℝ)) / √k :=
    div_le_div_of_nonneg_right (by linarith [le_sum_sqrt k]) h1.le
  calc _ = (k : ℝ)⁻¹ * ((2 / 3 * (k * √k) - √k) / √k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end Access.Peak

#print axioms Access.Peak.peak_scaled
#print axioms Access.Peak.grid_le
#print axioms Access.Peak.le_grid
