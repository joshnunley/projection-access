import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selecting a unit direction for one row of one covariance square root.
All auxiliary spaces can be enlarged by a spare infinite-dimensional
Hilbert summand at time zero. Only finitely many chosen vectors are used. -/
namespace Access.Design
noncomputable section
open Submodule InnerProductSpace
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem represent (B : X →ₗ[ℝ] H) (l : X →ₗ[ℝ] ℝ)
    (h : ∀ x, (l x)^2 ≤ ‖B x‖^2) :
    ∃ v ∈ LinearMap.range B, ‖v‖ ≤ 1 ∧ ∀ x, inner ℝ v (B x) = l x := by
  have surj : Function.Surjective B.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨g,hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr surj)
  have eq (y : LinearMap.range B) : B (g y) = y := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg y)
  let f := LinearMap.toContinuousLinearMap (l.comp g)
  have hf : ‖f‖ ≤ 1 := by
    refine f.opNorm_le_bound (by norm_num) ?_
    intro y
    rw [one_mul]
    change ‖l (g y)‖ ≤ _
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.norm_eq_abs, sq_abs]
    have hh := h (g y)
    rw [eq y] at hh
    exact hh
  let v := (toDual ℝ (LinearMap.range B)).symm f
  refine ⟨v, v.property, ?_, ?_⟩
  · change ‖v‖ ≤ _
    simpa [v] using hf
  · intro x
    change inner ℝ v (B.rangeRestrict x) = _
    unfold v
    rw [toDual_symm_apply]
    change l (g (B.rangeRestrict x)) = l x
    have hz := h (g (B.rangeRestrict x) - x)
    rw [map_sub, map_sub, eq (B.rangeRestrict x)] at hz
    change (l (g (B.rangeRestrict x)) - l x)^2 ≤ ‖B x - B x‖^2 at hz
    rw [sub_self, norm_zero] at hz
    nlinarith

theorem spare (U W : Submodule ℝ H) (hu : ¬FiniteDimensional ℝ U)
    [FiniteDimensional ℝ W] :
    ∃ e ∈ U, e ∈ Wᗮ ∧ ‖e‖ = 1 := by
  let p := W.orthogonalProjectionOnto.toLinearMap.domRestrict U
  have h : ∃ x : U, p x = 0 ∧ x ≠ 0 := by
    by_contra! h
    have hi : Function.Injective p := by
      intro x y hxy
      exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,hxy,sub_self]))
    exact hu (FiniteDimensional.of_injective p hi)
  obtain ⟨x,hx,hne⟩ := h
  have h0 : (x : H) ≠ 0 := fun e => hne (Subtype.ext e)
  have h1 : (x : H) ∈ Wᗮ := orthogonalProjectionOnto_eq_zero_iff.mp hx
  exact ⟨‖(x : H)‖⁻¹ • (x : H), U.smul_mem _ x.property, Wᗮ.smul_mem _ h1,
    by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr h0)]⟩

end
end Access.Design
#print axioms Access.Design.represent
#print axioms Access.Design.spare
