import Predict

/-! Countably many disjoint positive-mass seed events suffice, for example
the intervals (2^(-j-1),2^(-j)] of a uniform initial seed. -/
namespace Access.Design
noncomputable section
open MeasureTheory Finset
variable {Ω X : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

theorem seed {F : ℕ → MeasurableSpace Ω} (hu : (F 0) ≤ m) {s : ℕ → Set Ω}
    (meas : ∀ j, MeasurableSet[(F 0)] (s j)) (pos : ∀ j, 0 < μ (s j))
    (disj : Pairwise (fun i j => Disjoint (s i) (s j))) :
    ¬FiniteDimensional ℝ (lpMeas ℝ ℝ (F 0) 2 μ) := by
  let f (i : ℕ) : Lp ℝ 2 μ := indicatorConstLp 2 (hu _ (meas i))
    (measure_ne_top μ _) (1 : ℝ)
  have h (i j : ℕ) : inner ℝ (f i) (f j) = μ.real (s i ∩ s j) := by
    unfold f
    rw [L2.inner_indicatorConstLp_indicatorConstLp]
    simp
  have hi : LinearIndependent ℝ f := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hz
      have he := h i i
      rw [hz, inner_zero_right, Set.inter_self] at he
      exact (ENNReal.toReal_pos (pos i).ne' (measure_ne_top μ _)).ne he
    · intro i j hij
      rw [h, Set.disjoint_iff_inter_eq_empty.mp (disj hij), measureReal_empty]
  let v (i : ℕ) : lpMeas ℝ ℝ (F 0) 2 μ := ⟨f i,
    mem_lpMeas_indicatorConstLp hu (meas i) (measure_ne_top μ _)⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (lpMeas ℝ ℝ (F 0) 2 μ).subtype hi
  intro hfin
  have : Finite ℕ := hv.finite
  exact not_finite ℕ

theorem predictable {F : ℕ → MeasurableSpace Ω} (bounded : ∀ i, F i ≤ m)
    (increasing : Monotone F) {s : ℕ → Set Ω}
    (meas : ∀ j, MeasurableSet[F 0] (s j)) (pos : ∀ j, 0 < μ (s j))
    (disj : Pairwise (fun i j => Disjoint (s i) (s j)))
    {D : X →ₗ[ℝ] Lp ℝ 2 μ} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ}
    (total : ∀ x, ‖D x‖^2 ≤ ∑ k ∈ range n, (l k x)^2)
    (delay : ∀ i < n, ∀ x, ‖D x - (condExpL2 ℝ ℝ (bounded i) (D x) : Lp ℝ 2 μ)‖^2 ≤
      (∑ k ∈ range n, (l k x)^2) - ∑ k ∈ range (i+1), (l k x)^2) :
    Built (fun i => lpMeas ℝ ℝ (F i) 2 μ) D l n := by
  exact conditional bounded increasing (seed (F := F) (bounded 0) meas pos disj) total delay

end
end Access.Design
#print axioms Access.Design.seed
#print axioms Access.Design.predictable
