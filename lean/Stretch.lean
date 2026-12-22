import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean length of a coordinate vector, and matrices whose operator norm is bounded. The
simulation of scalar questions by matrix products is stated with these. They restate definitions of
the empty-bands companion under the namespace `Simulate`. -/

open Matrix

noncomputable section

namespace Simulate

section length
variable {κ : Type*} [Fintype κ]

/-- Euclidean length. -/
def nm (x : κ → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

lemma nm_nonneg (x : κ → ℝ) : 0 ≤ nm x := norm_nonneg _

lemma nm_sq (x : κ → ℝ) : nm x ^ 2 = x ⬝ᵥ x := by
  rw [nm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs, sq_abs, sq]

end length

/-- The matrix and its transpose stretch vectors at most by the factor `K`. -/
structure Big {n d : ℕ} (K : ℝ) (M : Matrix (Fin n) (Fin d) ℝ) : Prop where
  fwd : ∀ x, nm (M *ᵥ x) ≤ K * nm x
  bwd : ∀ y, nm (Mᵀ *ᵥ y) ≤ K * nm y

end Simulate

#print axioms Simulate.nm_sq
