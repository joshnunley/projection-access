import PathSum

/-! One node, one unit test direction. H denotes the normalized negative
transpose and U the isometric embedding supplied by the common rotation.
No displacement or prediction-error hypothesis is used. -/
noncomputable section
namespace Access.Tree
open Real Finset
variable {κ C L F X Y : Type} [Fintype κ] [DecidableEq κ]
  [Fintype C] [Nonempty C] [Fintype L] [Nonempty L]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The input leaf vectors are the frames applied to the same unit direction.
The number r is that direction's quadratic form at the node. The tests on the
sets are literal path size, prefix inclusion and disjoint child supports. -/
theorem from_rotation
    (H : X →L[ℝ] Y) (U : Y →ₗᵢ[ℝ] Blocks κ F) (q : C × L → X)
    {r t : ℝ} (hr : r ≤ 1) (unit : ∀ i, ‖q i‖ = 1)
    (gram : ∀ i j, r ≤ inner ℝ (q i) (q j))
    (p : Finset κ) (s : C × L → Finset κ) (b : C → Finset κ)
    (length : ∀ i, t^2 * (s i).card = 1)
    (pre : ∀ i, p ⊆ s i) (child : ∀ i, s i \ p ⊆ b i.1)
    (disj : Set.PairwiseDisjoint Set.univ b) :
    let v := fun i => U (H (q i))
    (∀ i, ‖path t (s i) (v i)‖^2 ≤ ‖H‖^2) ∧
    energy (fun i => path t (s i) (v i) - path t p (avg v)) ≤
      ‖H‖^2 * (√(1-r) + 1 / √(Fintype.card C : ℝ))^2 := by
  let v := fun i => U (H (q i))
  have cap (i) : ‖v i‖^2 ≤ ‖H‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show v i = U (H (q i)) from rfl, U.norm_map]
    simpa [unit] using H.le_opNorm (q i)
  constructor
  · intro i
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (path_contraction (length i).le (v i)) 2).trans (cap i)
  · have diff (i j) : ‖v i - v j‖^2 ≤ 2*(‖H‖^2 * (1-r)) := by
      dsimp [v]
      rw [← U.map_sub, U.norm_map, ← map_sub]
      calc
        _ ≤ (‖H‖ * ‖q i - q j‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm _) _
        _ ≤ _ := by
          rw [mul_pow, norm_sub_sq_real, unit, unit]
          nlinarith [mul_le_mul_of_nonneg_left (gram i j) (sq_nonneg ‖H‖)]
    exact node v (fun i => path t (s i)) (path t p)
      (fun c x => ∑ j ∈ b c, ‖x j‖^2)
      (sq_nonneg _) (sub_nonneg.mpr hr) cap diff
      (fun i => path_contraction (length i).le)
      (budget b disj) (fun i => supported (length i).le (pre i) (child i))

end Access.Tree
#print axioms Access.Tree.from_rotation
