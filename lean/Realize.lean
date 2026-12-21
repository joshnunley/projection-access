import Augment

/-! Delayed orthogonal representation from the two original inequalities.
Apply to all the rows, or omit the first block in the fixed-round case. -/
namespace Access.Design
noncomputable section
open Submodule Finset
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

abbrev Extra (m : ℕ) := EuclideanSpace ℝ (Fin m)

def Built (A : ℕ → Submodule ℝ H) (D : X →ₗ[ℝ] H)
    (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (B : X →ₗ[ℝ] Extra m) (v : ℕ → WithLp 2 (H × Extra m)),
    Selection (fun i => enlarge (Extra m) (A i)) (augment D B) l n v ∧
    (∀ x, ‖D x‖^2 + ‖B x‖^2 = ∑ i ∈ range n, (l i x)^2) ∧
    (∀ x, augment D B x = ∑ i ∈ range n, l i x • v i) ∧
    (∀ x, D x = ∑ i ∈ range n, l i x • (v i).fst)

theorem realize {A : ℕ → Submodule ℝ H} [∀ i, (A i).HasOrthogonalProjection]
    {D : X →ₗ[ℝ] H} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ}
    (mon : Monotone A) (space : ¬FiniteDimensional ℝ (A 0))
    (total : ∀ x, ‖D x‖^2 ≤ ∑ k ∈ range n, (l k x)^2)
    (delay : ∀ i < n, ∀ x, ‖D x - (A i).starProjection (D x)‖^2 ≤
      (∑ k ∈ range n, (l k x)^2) - ∑ k ∈ range (i+1), (l k x)^2) :
    Built A D l n := by
  obtain ⟨m,B,hb⟩ := defect D l n total
  let U := fun i => enlarge (Extra m) (A i)
  have lifted : Monotone U := fun _ _ h => Submodule.comap_mono (mon h)
  have complete (x : X) : ‖augment D B x‖^2 = ∑ i ∈ range n, (l i x)^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact hb x
  obtain ⟨v,sel,hv⟩ := decomposition lifted (ample space) complete (by
    intro i hi x
    unfold U
    rw [unchanged]
    exact delay i hi x)
  refine ⟨m,B,v,sel,hb,hv,fun x => ?_⟩
  have e := congrArg (WithLp.fstL 2 ℝ H (Extra m)) (hv x)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

end
end Access.Design
#print axioms Access.Design.realize
