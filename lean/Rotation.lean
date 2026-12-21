import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise sign after symmetrizing the two draws. Inputs are the
optimizing rotations and the orthogonal projection identity at regular
points, and a symmetric cross overlap replaced into [0,K]. -/
noncomputable section
namespace Access.Rotation
open Matrix
variable {m s : Type} [Fintype m] [Fintype s]

abbrev M (i j : Type) := Matrix i j ℝ

def v (A U : M m s) (D : M s s) := A - U*D
def w (A U : M m s) (D : M s s) := -(Uᵀ * v A U D)

theorem equal_gram [DecidableEq s] {A U : M m s} (D : M s s)
    (iso : Uᵀ * U = 1) (ran : U * (Uᵀ * A) = A) :
    (w A U D)ᵀ * w A U D = (v A U D)ᵀ * v A U D := by
  have h : U * (Uᵀ * v A U D) = v A U D := by
    unfold v
    rw [Matrix.mul_sub, Matrix.mul_sub, ran, ← Matrix.mul_assoc Uᵀ U D, iso, one_mul]
  rw [w, transpose_neg, neg_mul_neg, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, h]

def pairing (P : M s s) (A B : M m s) := trace (P * (Aᵀ * B))

theorem cross {P : M s s} (h : P.PosSemidef) (A B : M m s) :
    pairing P A B = pairing P B A := by
  have he : Pᵀ = P := by simpa using h.isHermitian.eq
  unfold pairing
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, he, trace_mul_comm]

theorem nonnegative {P : M s s} (h : P.PosSemidef) (A : M m s) :
    0 ≤ pairing P A A := by
  have hn := (h.mul_mul_conjTranspose_same A).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, trace_mul_comm] at hn
  simpa [pairing, Matrix.mul_assoc] using hn

theorem charge {P : M s s} (h : P.PosSemidef) (A B : M m s) :
    2*pairing P A B ≤ pairing P A A + pairing P B B := by
  have hn := nonnegative h (A-B)
  have e := cross h A B
  simp only [pairing, transpose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub] at *
  linarith

theorem sign {K B : M s s} (hb : B.PosSemidef) (hu : (K-B).PosSemidef)
    {V₁ V₂ : M m s} {W₁ W₂ : M s s}
    (h₁ : W₁ᵀ * W₁ = V₁ᵀ * V₁) (h₂ : W₂ᵀ * W₂ = V₂ᵀ * V₂) :
    0 ≤ (pairing K W₁ W₁ + pairing K W₂ W₂)/2 -
        pairing (K-B) V₁ V₂ - pairing B W₁ W₂ := by
  have h := charge hu V₁ V₂
  have f := charge hb W₁ W₂
  simp only [pairing, Matrix.sub_mul, trace_sub, h₁, h₂] at *
  linarith

theorem interpolation [DecidableEq s] {K B : M s s} (hb : B.PosSemidef)
    (hu : (K-B).PosSemidef) {A C U T : M m s} (D E : M s s)
    (iso₁ : Uᵀ*U = 1) (ran₁ : U*(Uᵀ*A) = A)
    (iso₂ : Tᵀ*T = 1) (ran₂ : T*(Tᵀ*C) = C) :
    0 ≤ (pairing K (w A U D) (w A U D) + pairing K (w C T E) (w C T E))/2 -
      pairing (K-B) (v A U D) (v C T E) - pairing B (w A U D) (w C T E) :=
  sign hb hu (equal_gram D iso₁ ran₁) (equal_gram E iso₂ ran₂)

end Access.Rotation
#print axioms Access.Rotation.equal_gram
#print axioms Access.Rotation.cross
#print axioms Access.Rotation.nonnegative
#print axioms Access.Rotation.charge
#print axioms Access.Rotation.sign
#print axioms Access.Rotation.interpolation
