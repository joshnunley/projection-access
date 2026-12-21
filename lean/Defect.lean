import Construct
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Complete the column Gram using the nonnegative difference of the
target and displacement Grams. This does not require invertibility. -/

namespace Access.Design
noncomputable section
open ContinuousLinearMap InnerProductSpace Finset
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

def stack (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ) : X →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => l i x)
  map_add' := by intro x y; ext; simp
  map_smul' := by intro a x; ext; simp

omit [FiniteDimensional ℝ X] in
theorem stack_sq (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ) (x : X) :
    ‖stack l n x‖^2 = ∑ i ∈ range n, (l i x)^2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
  simp [stack,Real.norm_eq_abs]

theorem defect (D : X →ₗ[ℝ] H) (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ)
    (h : ∀ x, ‖D x‖^2 ≤ ∑ i ∈ range n, (l i x)^2) :
    ∃ (m : ℕ) (B : X →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
      ∀ x, ‖D x‖^2 + ‖B x‖^2 = ∑ i ∈ range n, (l i x)^2 := by
  let L := LinearMap.toContinuousLinearMap (stack l n)
  let V := LinearMap.toContinuousLinearMap D
  let T := (adjoint L).comp L - (adjoint V).comp V
  have he (x : X) : inner ℝ (T x) x = (∑ i ∈ range n, (l i x)^2) - ‖D x‖^2 := by
    unfold T
    rw [sub_apply, inner_sub_left, comp_apply, comp_apply, adjoint_inner_left,
      adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact congrArg (fun z => z - ‖D x‖^2) (stack_sq l n x)
  have ht : T.IsPositive := by
    refine (isPositive_iff _).mpr ⟨?_, fun x => by rw [he]; exact sub_nonneg.mpr (h x)⟩
    exact (isPositive_adjoint_comp_self L).isSymmetric.sub
      (isPositive_adjoint_comp_self V).isSymmetric
  obtain ⟨m,u,hu⟩ := isPositive_iff_eq_sum_rankOne.mp ht
  let B : X →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => inner ℝ (u i) x)
      map_add' := by intro x y; ext; simp [inner_add_right]
      map_smul' := by intro a x; ext; simp [inner_smul_right] }
  refine ⟨m,B,fun x => ?_⟩
  have hb : ‖B x‖^2 = inner ℝ (T x) x := by
    rw [PiLp.norm_sq_eq_of_L2, hu, _root_.sum_apply, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    change ‖inner ℝ (u i) x‖^2 = _
    rw [rankOne_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      Real.norm_eq_abs, sq_abs, sq]
  rw [hb, he]
  ring

end
end Access.Design
#print axioms Access.Design.stack_sq
#print axioms Access.Design.defect
