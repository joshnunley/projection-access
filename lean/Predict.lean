import Realize
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-! Specialization to the conditional prediction errors in the paper.
The schedule is flattened to scalar rows. For every row of a block the
available sigma-field is the one strictly before the block. -/
namespace Access.Design
noncomputable section
open MeasureTheory Finset
variable {Ω X : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

theorem conditional {F : ℕ → MeasurableSpace Ω} (bounded : ∀ i, F i ≤ m)
    (increasing : Monotone F) (space : ¬FiniteDimensional ℝ (lpMeas ℝ ℝ (F 0) 2 μ))
    {D : X →ₗ[ℝ] Lp ℝ 2 μ} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ}
    (total : ∀ x, ‖D x‖^2 ≤ ∑ k ∈ range n, (l k x)^2)
    (delay : ∀ i < n, ∀ x, ‖D x - (condExpL2 ℝ ℝ (bounded i) (D x) : Lp ℝ 2 μ)‖^2 ≤
      (∑ k ∈ range n, (l k x)^2) - ∑ k ∈ range (i+1), (l k x)^2) :
    Built (fun i => lpMeas ℝ ℝ (F i) 2 μ) D l n := by
  let A := fun i => lpMeas ℝ ℝ (F i) 2 μ
  have : ∀ i, (A i).HasOrthogonalProjection := fun i => by
    have : Fact (F i ≤ m) := ⟨bounded i⟩
    unfold A
    infer_instance
  have mon : Monotone A := by
    intro i j h x hx
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (AEStronglyMeasurable.mono (increasing h) (mem_lpMeas_iff_aestronglyMeasurable.mp hx))
  exact realize mon space total delay

end
end Access.Design
#print axioms Access.Design.conditional
