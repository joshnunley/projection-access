import Tensor
import Mathlib.Probability.Independence.Integration
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Rounding.lean.
/-! Rounding to a grid. A real number is rounded at random to one of the two integers next to it, with the right mean.
The rounded vectors are few in the sense of a weighted count, and this gives a bound on the operator norm of a random
matrix whose exponential moments are known for every fixed pair of vectors. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- Round `t` to one of its two integer neighbors, with mean `t`. -/
def rnd (t : ℝ) : Measure ℤ := ENNReal.ofReal (1 - Int.fract t) • Measure.dirac ⌊t⌋ + ENNReal.ofReal (Int.fract t) • Measure.dirac (⌊t⌋ + 1)

theorem rnd_int (t : ℝ) (f : ℤ → ℝ) : Integrable f (rnd t) ∧ ∫ x, f x ∂(rnd t) = (1 - Int.fract t) * f ⌊t⌋ + Int.fract t * f (⌊t⌋ + 1) := by
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  have i1 : Integrable f (ENNReal.ofReal (1 - Int.fract t) • Measure.dirac ⌊t⌋) := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable f (ENNReal.ofReal (Int.fract t) • Measure.dirac (⌊t⌋ + 1)) := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i1.add_measure i2, ?_⟩
  rw [rnd, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

instance (t : ℝ) : IsProbabilityMeasure (rnd t) := by
  refine ⟨?_⟩
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  simp only [rnd, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp

theorem rnd_mean (t : ℝ) : ∫ x, (x:ℝ) ∂(rnd t) = t := by
  rw [(rnd_int t _).2]; push_cast
  linarith [Int.floor_add_fract t]

theorem rnd_centered (t : ℝ) : ∫ x, ((x:ℝ) - t) ∂(rnd t) = 0 := by
  rw [integral_sub (rnd_int t _).1 (integrable_const _), rnd_mean]; simp

theorem rnd_square (t : ℝ) : ∫ x, ((x:ℝ) - t) ^ 2 ∂(rnd t) ≤ 1 / 4 := by
  rw [(rnd_int t _).2]; push_cast
  have h : (⌊t⌋ : ℝ) = t - Int.fract t := by linarith [Int.floor_add_fract t]
  rw [h]; nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

theorem rnd_abs (t : ℝ) : ∫ x, |(x:ℝ)| ∂(rnd t) = |t| := by
  have e := Int.floor_add_fract t
  rw [(rnd_int t _).2]; push_cast
  rcases le_or_gt 0 t with h | h
  · have h1 : (0:ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
    rw [abs_of_nonneg h, abs_of_nonneg h1, abs_of_nonneg (by linarith)]; linarith
  · have h1 : ((⌊t⌋ + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr (Int.floor_lt.mpr (by exact_mod_cast h))
    push_cast at h1
    rw [abs_of_neg h, abs_of_nonpos (by linarith : (⌊t⌋:ℝ) ≤ 0), abs_of_nonpos h1]; linarith

/-- Independent rounding of the coordinates. -/
def rounds (t : Fin n → ℝ) : Measure (Fin n → ℤ) := Measure.pi fun i => rnd (t i)

instance (t : Fin n → ℝ) : IsProbabilityMeasure (rounds t) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem rounds_one (t : Fin n → ℝ) (i : Fin n) (f : ℤ → ℝ) : Integrable (fun x : Fin n → ℤ => f (x i)) (rounds t) ∧ ∫ x, f (x i) ∂(rounds t) = ∫ x, f x ∂(rnd (t i)) := by
  have h : MeasurePreserving (fun x : Fin n → ℤ => x i) (rounds t) (rnd (t i)) := measurePreserving_eval _ i
  refine ⟨h.integrable_comp_of_integrable (rnd_int _ f).1, ?_⟩
  rw [← h.map_eq, integral_map h.aemeasurable (measurable_of_countable f).aestronglyMeasurable]

theorem rounds_pair (t : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (f g : ℤ → ℝ) :
    Integrable (fun x : Fin n → ℤ => f (x i) * g (x j)) (rounds t) ∧ ∫ x, f (x i) * g (x j) ∂(rounds t) = (∫ x, f x ∂(rnd (t i))) * ∫ x, g x ∂(rnd (t j)) := by
  have h : iIndepFun (fun i (x : Fin n → ℤ) => x i) (rounds t) := iIndepFun_pi (X := fun _ x => x) fun i => aemeasurable_id
  have h2 : IndepFun (fun x : Fin n → ℤ => f (x i)) (fun x => g (x j)) (rounds t) := (h.indepFun hij).comp (measurable_of_countable f) (measurable_of_countable g)
  refine ⟨h2.integrable_mul (rounds_one t i f).1 (rounds_one t j g).1, ?_⟩
  rw [← (rounds_one t i f).2, ← (rounds_one t j g).2]
  exact h2.integral_fun_mul_eq_mul_integral (rounds_one t i f).1.aestronglyMeasurable (rounds_one t j g).1.aestronglyMeasurable

/-- The mean of a quadratic form in the rounding errors only sees the diagonal. -/
theorem rounds_quad (t : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (hs : ∀ i, 0 ≤ s i i) :
    Integrable (fun x : Fin n → ℤ => ∑ i, ∑ j, ((x i : ℝ) - t i) * ((x j : ℝ) - t j) * s i j) (rounds t) ∧
      ∫ x, ∑ i, ∑ j, ((x i : ℝ) - t i) * ((x j : ℝ) - t j) * s i j ∂(rounds t) ≤ (∑ i, s i i) / 4 := by
  have h (i j) : Integrable (fun x : Fin n → ℤ => ((x i : ℝ) - t i) * ((x j : ℝ) - t j)) (rounds t) ∧
      ∫ x, ((x i : ℝ) - t i) * ((x j : ℝ) - t j) ∂(rounds t) ≤ if i = j then 1 / 4 else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · have h1 := rounds_one t i fun x => ((x:ℝ) - t i) * ((x:ℝ) - t i)
      refine ⟨h1.1, ?_⟩
      rw [h1.2, if_pos rfl]
      simpa only [pow_two] using rnd_square (t i)
    · have h1 := rounds_pair t hij (fun x => (x:ℝ) - t i) fun x => (x:ℝ) - t j
      refine ⟨h1.1, ?_⟩
      rw [h1.2, if_neg hij, rnd_centered, zero_mul]
  have h0 (i j) (hij : i ≠ j) : ∫ x, ((x i : ℝ) - t i) * ((x j : ℝ) - t j) ∂(rounds t) = 0 := by
    rw [(rounds_pair t hij (fun x => (x:ℝ) - t i) fun x => (x:ℝ) - t j).2, rnd_centered, zero_mul]
  have h1 (i j) := (h i j).1.mul_const (s i j)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j, Finset.sum_eq_single i]
  · rw [integral_mul_const]
    have := (h i i).2
    rw [if_pos rfl] at this
    nlinarith [hs i]
  · intro j _ hj
    rw [integral_mul_const, h0 i j hj.symm, zero_mul]
  · simp

/-- A vector of integers as a real vector, with grid size `c`. -/
def grid (c : ℝ) (x : Fin n → ℤ) : Vc n := toLp 2 fun i => c * x i

theorem grid_diff {c : ℝ} (hc : c ≠ 0) (u : Vc n) (x : Fin n → ℤ) : grid c x - u = c • ∑ i, ((x i : ℝ) - u i / c) • unit i := by
  ext j
  simp [grid, Pi.single_apply]; field_simp

/-- The rounding errors in the first vector are seen by a form through a partial trace. -/
theorem quad_left {S : Mx n d →L[ℝ] Mx n d} (hS : ∀ b, 0 ≤ form S b) {c β : ℝ} (hc : c ≠ 0) (u : Vc n) (v : Vc d)
    (h : ∑ i, form S (ten (unit i) v) ≤ β) :
    Integrable (fun x => form S (ten (grid c x - u) v)) (rounds fun i => u i / c) ∧ ∫ x, form S (ten (grid c x - u) v) ∂(rounds fun i => u i / c) ≤ c ^ 2 * β / 4 := by
  have e (x : Fin n → ℤ) : form S (ten (grid c x - u) v) = c ^ 2 * ∑ i, ∑ j, ((x i : ℝ) - u i / c) * ((x j : ℝ) - u j / c) * ⟪ten (unit i) v, S (ten (unit j) v)⟫ := by
    have e1 : ten (grid c x - u) v = c • ∑ i, ((x i : ℝ) - u i / c) • ten (unit i) v := by
      rw [grid_diff hc, ten_smul_left]; congr 1
      ext y; simp [Pi.single_apply]
    rw [e1, form, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner]
    simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have q := rounds_quad (fun i => u i / c) (fun i j => ⟪ten (unit i) v, S (ten (unit j) v)⟫) fun i => hS _
  simp_rw [e]
  refine ⟨q.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have : ∑ i, ⟪ten (unit i) v, S (ten (unit i) v)⟫ ≤ β := h
  nlinarith [q.2, sq_nonneg c]

theorem quad_right {S : Mx n d →L[ℝ] Mx n d} (hS : ∀ b, 0 ≤ form S b) {c β : ℝ} (hc : c ≠ 0) (u : Vc n) (v : Vc d)
    (h : ∑ j, form S (ten u (unit j)) ≤ β) :
    Integrable (fun y => form S (ten u (grid c y - v))) (rounds fun i => v i / c) ∧ ∫ y, form S (ten u (grid c y - v)) ∂(rounds fun i => v i / c) ≤ c ^ 2 * β / 4 := by
  have e (x : Fin d → ℤ) : form S (ten u (grid c x - v)) = c ^ 2 * ∑ i, ∑ j, ((x i : ℝ) - v i / c) * ((x j : ℝ) - v j / c) * ⟪ten u (unit i), S (ten u (unit j))⟫ := by
    have e1 : ten u (grid c x - v) = c • ∑ i, ((x i : ℝ) - v i / c) • ten u (unit i) := by
      rw [grid_diff hc, ten_smul_right]; congr 1
      ext y; simp [Pi.single_apply, mul_comm]
    rw [e1, form, map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner]
    simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have q := rounds_quad (fun i => v i / c) (fun i j => ⟪ten u (unit i), S (ten u (unit j))⟫) fun i => hS _
  simp_rw [e]
  refine ⟨q.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have : ∑ i, ⟪ten u (unit i), S (ten u (unit i))⟫ ≤ β := h
  nlinarith [q.2, sq_nonneg c]

/-- The mean of a linear function of the rounded vector. -/
theorem grid_mean {c : ℝ} (hc : c ≠ 0) (u : Vc n) (l : Vc n →ₗ[ℝ] ℝ) :
    Integrable (fun x => l (grid c x)) (rounds fun i => u i / c) ∧ ∫ x, l (grid c x) ∂(rounds fun i => u i / c) = l u := by
  have e (x : Fin n → ℤ) : l (grid c x) = ∑ i, (x i : ℝ) * (c * l (unit i)) := by
    have : grid c x = ∑ i, (c * x i) • unit i := (sum_unit _).symm
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
  have h (i) := rounds_one (fun i => u i / c) i fun x => (x:ℝ)
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1.mul_const _, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1.mul_const _]
  conv_rhs => rw [← sum_unit u, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, (h i).2, rnd_mean, map_smul, smul_eq_mul]; field_simp

/-- The logarithm of the inverse weight of a grid vector. -/
def pen (c₁ L : ℝ) (x : Fin n → ℤ) : ℝ := ∑ i, (c₁ + L * |(x i : ℝ)|)

theorem pen_mean (c₁ : ℝ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (u : Vc n) (hu : ‖u‖ ≤ 1) :
    Integrable (pen c₁ L) (rounds fun i => u i / c) ∧ ∫ x, pen c₁ L x ∂(rounds fun i => u i / c) ≤ n * c₁ + L * √n / c := by
  have h (i) := rounds_one (fun i => u i / c) i fun x => c₁ + L * |(x:ℝ)|
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  unfold pen
  rw [integral_finsetSum _ fun i _ => (h i).1]
  have e (i) : ∫ x : Fin n → ℤ, (c₁ + L * |(x i:ℝ)|) ∂(rounds fun i => u i / c) = c₁ + L / c * |u i| := by
    rw [(h i).2, integral_add (integrable_const _) ((rnd_int _ _).1.const_mul _), integral_const_mul, rnd_abs, abs_div, abs_of_pos hc]
    simp; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, |u i| ≤ √n := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) fun i => |u i|
    have h3 : ∑ i, |u i| ^ 2 ≤ 1 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg u) hu
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa using this
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    exact Real.le_sqrt_of_sq_le (h2.trans (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
  have h2 : L / c * ∑ i, |u i| ≤ L * √n / c := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) hc.le
  simpa using h2
end Simulate
#print axioms Simulate.pen_mean
