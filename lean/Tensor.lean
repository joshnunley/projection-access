import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Tensor.lean.
/-! Matrices as vectors with the Frobenius inner product, products of two vectors, and forms on them. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Simulate

/-- Matrices as a Euclidean space. -/
abbrev Mx (n d : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

/-- Vectors. -/
abbrev Vc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n d : ℕ}

/-- The matrix `u vᵀ`. -/
def ten (u : Vc n) (v : Vc d) : Mx n d := toLp 2 fun x => u x.1 * v x.2

@[simp] theorem ten_apply (u : Vc n) (v : Vc d) (x : Fin n × Fin d) : ten u v x = u x.1 * v x.2 := rfl

theorem ten_add_left (u u' : Vc n) (v : Vc d) : ten (u + u') v = ten u v + ten u' v := by ext x; simp [add_mul]
theorem ten_add_right (u : Vc n) (v v' : Vc d) : ten u (v + v') = ten u v + ten u v' := by ext x; simp [mul_add]
theorem ten_sub_left (u u' : Vc n) (v : Vc d) : ten (u - u') v = ten u v - ten u' v := by ext x; simp [sub_mul]
theorem ten_sub_right (u : Vc n) (v v' : Vc d) : ten u (v - v') = ten u v - ten u v' := by ext x; simp [mul_sub]
theorem ten_smul_left (c : ℝ) (u : Vc n) (v : Vc d) : ten (c • u) v = c • ten u v := by ext x; simp [mul_assoc]
theorem ten_smul_right (c : ℝ) (u : Vc n) (v : Vc d) : ten u (c • v) = c • ten u v := by ext x; simp [mul_left_comm]
@[simp] theorem ten_zero_left (v : Vc d) : ten (0 : Vc n) v = 0 := by ext x; simp
@[simp] theorem ten_zero_right (u : Vc n) : ten u (0 : Vc d) = 0 := by ext x; simp

theorem inner_ten (u u' : Vc n) (v v' : Vc d) : ⟪ten u v, ten u' v'⟫ = ⟪u, u'⟫ * ⟪v, v'⟫ := by
  simp only [PiLp.inner_apply, ten_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_ten (u : Vc n) (v : Vc d) : ‖ten u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ten, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- A coordinate vector. -/
abbrev unit (i : Fin n) : Vc n := EuclideanSpace.single i 1

theorem sum_unit (u : Vc n) : ∑ i, u i • unit i = u := by
  ext j; simp [Pi.single_apply]

theorem ten_left_sum (u : Vc n) (v : Vc d) : ten u v = ∑ i, u i • ten (unit i) v := by
  ext x; simp

theorem ten_right_sum (u : Vc n) (v : Vc d) : ten u v = ∑ j, v j • ten u (unit j) := by
  ext x; simp [mul_comm]

section forms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form of an operator. -/
def form (S : E →L[ℝ] E) (b : E) : ℝ := ⟪b, S b⟫

theorem form_add_le {S : E →L[ℝ] E} (h : ∀ b, 0 ≤ form S b) (x y : E) : form S (x + y) ≤ 2 * form S x + 2 * form S y := by
  have h1 : form S (x + y) + form S (x - y) = 2 * form S x + 2 * form S y := by
    simp only [form, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  linarith [h (x - y)]

theorem form_cont : Continuous fun p : (E →L[ℝ] E) × E => form p.1 p.2 := by unfold form; fun_prop
end forms
end Simulate
#print axioms Simulate.form_cont
