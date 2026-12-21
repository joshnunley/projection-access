import Powers
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Star.Real

/-! Complex quadratic tests characterize symmetric positive cross Grams.
The upper bound uses equality of the two individual Grams. -/
namespace Access.Rotation
noncomputable section
open Matrix
variable {s m : Type} [Fintype s] [Fintype m]

def test (B : M s s) (x y : s → ℝ) : ℂ :=
  ⟨x ⬝ᵥ (B *ᵥ x) + y ⬝ᵥ (B *ᵥ y), x ⬝ᵥ (B *ᵥ y) - y ⬝ᵥ (B *ᵥ x)⟩

theorem detect {B : M s s}
    (h : ∀ x y, ∀ n : ℕ, 0 ≤ (test B x y ^ n).re) : B.PosSemidef := by
  classical
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    have e := (powers (h (Pi.single j 1) (Pi.single i 1))).2
    simpa [test,mulVec_single_one,single_dotProduct,sub_eq_zero] using e
  · intro x
    simpa [test] using (powers (h x 0)).1

theorem interval {K B : M s s} {Q R : M m s}
    (hq : Qᵀ * Q = K) (hr : Rᵀ * R = K) (hb : Qᵀ * R = B)
    (h : ∀ x y, ∀ n : ℕ, 0 ≤ (test B x y ^ n).re) :
    B.PosSemidef ∧ (K-B).PosSemidef := by
  have b := detect h
  have he : Bᵀ = B := by simpa using b.isHermitian.eq
  have h' : Rᵀ * Q = B := by rw [← transpose_transpose Q, ← transpose_mul, hb, he]
  have p := (posSemidef_conjTranspose_mul_self (Q-R)).smul
    (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub,hq,hb,h',hr] at p
  refine ⟨b, ?_⟩
  convert p using 1
  ext
  simp
  ring

theorem test_continuous (x y : s → ℝ) (n : ℕ) :
    Continuous (fun B : M s s => (test B x y ^ n).re) := by
  unfold test
  simp only [Matrix.mulVec, dotProduct, Complex.mk_eq_add_mul_I]
  fun_prop

end
end Access.Rotation
#print axioms Access.Rotation.detect
#print axioms Access.Rotation.interval
#print axioms Access.Rotation.test_continuous
