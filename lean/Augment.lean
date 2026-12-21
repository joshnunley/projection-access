import Defect

/-! Projection errors do not change under completion in an initially
available Euclidean space. -/

namespace Access.Design
noncomputable section
open Submodule Finset
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def enlarge (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (U : Submodule ℝ H) : Submodule ℝ (WithLp 2 (H × W)) :=
  U.comap (WithLp.fstL 2 ℝ H W).toLinearMap

variable {U : Submodule ℝ H}

theorem ample (h : ¬FiniteDimensional ℝ U) : ¬FiniteDimensional ℝ (enlarge W U) := by
  intro he
  let f := ((WithLp.fstL 2 ℝ H W).toLinearMap).restrict
    (p := enlarge W U) (q := U) (fun _ hu => hu)
  exact h (FiniteDimensional.of_surjective f
    (fun y => ⟨⟨WithLp.toLp 2 (y.val,0), y.property⟩, rfl⟩))

variable [U.HasOrthogonalProjection]

theorem ortho (v : WithLp 2 (H × W)) :
    v - WithLp.toLp 2 (U.starProjection v.fst, v.snd) ∈ (enlarge W U)ᗮ := by
  refine (mem_orthogonal _ _).mpr fun x hx => ?_
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.fst (v.fst - U.starProjection v.fst) + inner ℝ x.snd (v.snd - v.snd) = 0
  rw [(mem_orthogonal U _).mp (sub_starProjection_mem_orthogonal _) x.fst hx, sub_self,
    inner_zero_right, zero_add]

instance enlargedProjection : (enlarge W U).HasOrthogonalProjection :=
  ⟨fun v => ⟨WithLp.toLp 2 (U.starProjection v.fst, v.snd),
    (U.orthogonalProjectionOnto v.fst).property, ortho v⟩⟩

theorem unchanged (v : WithLp 2 (H × W)) :
    ‖v - (enlarge W U).starProjection v‖^2 = ‖v.fst - U.starProjection v.fst‖^2 := by
  rw [eq_starProjection_of_mem_orthogonal (K := enlarge W U)
    (v := WithLp.toLp 2 (U.starProjection v.fst, v.snd))
    (U.orthogonalProjectionOnto v.fst).property (ortho v), WithLp.prod_norm_sq_eq_of_L2]
  change ‖v.fst - U.starProjection v.fst‖^2 + ‖v.snd - v.snd‖^2 = _
  simp

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def augment (D : X →ₗ[ℝ] H) (B : X →ₗ[ℝ] W) : X →ₗ[ℝ] WithLp 2 (H × W) where
  toFun x := WithLp.toLp 2 (D x, B x)
  map_add' := by intro x y; rw [map_add, map_add]; rfl
  map_smul' := by intro a x; rw [map_smul, map_smul]; rfl

end
end Access.Design
#print axioms Access.Design.ample
#print axioms Access.Design.ortho
#print axioms Access.Design.unchanged
