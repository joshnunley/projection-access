import Direction

/-! Chronological orthogonalization in the prediction space.
Rows l i are the rows of consecutive covariance square roots, in order.
All rows of one block have the same available subspace. -/
namespace Access.Design
noncomputable section
open Submodule Finset
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Selection (A : ℕ → Submodule ℝ H) (D : X →ₗ[ℝ] H)
    (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ) (v : ℕ → H) : Prop where
  available : ∀ i < n, v i ∈ A i
  unit : ∀ i < n, ‖v i‖ = 1
  orth : ∀ i < n, ∀ j < n, i ≠ j → inner ℝ (v i) (v j) = 0
  cross : ∀ i < n, ∀ x, inner ℝ (v i) (D x) = l i x

variable {A : ℕ → Submodule ℝ H} {D : X →ₗ[ℝ] H}
  {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ} {v : ℕ → H}

def spent (l : ℕ → X →ₗ[ℝ] ℝ) (v : ℕ → H) (n : ℕ) : X →ₗ[ℝ] H :=
  ∑ i ∈ range n, (l i).smulRight (v i)

theorem spent_apply (x : X) :
    spent l v n x = ∑ i ∈ range n, l i x • v i := by
  simp only [spent, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem Selection.entry (s : Selection A D l n v) {i : ℕ} (hi : i < n) (x : X) :
    inner ℝ (v i) (spent l v n x) = l i x := by
  rw [spent_apply, inner_sum, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, s.unit i hi, one_pow, mul_one]
  · intro j hj hji
    rw [inner_smul_right, s.orth i hi j (mem_range.mp hj) hji.symm, mul_zero]

theorem inner_spent (z : H) (x : X)
    (h : ∀ i < n, inner ℝ (v i) z = l i x) :
    inner ℝ (spent l v n x) z = ∑ i ∈ range n, (l i x)^2 := by
  rw [spent_apply, sum_inner]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_smul_left, starRingEnd_apply, star_trivial, h i (mem_range.mp hi), sq]

theorem Selection.loss (s : Selection A D l n v) (x : X) (z : H)
    (h : ∀ i < n, inner ℝ (v i) z = l i x) :
    ‖z - spent l v n x‖^2 = ‖z‖^2 - ∑ i ∈ range n, (l i x)^2 := by
  have he := inner_spent (spent l v n x) x (fun _ hi => s.entry hi x)
  rw [real_inner_self_eq_norm_sq] at he
  rw [norm_sub_sq_real, real_inner_comm _ z, inner_spent z x h, he]
  ring

theorem project {U : Submodule ℝ H} [U.HasOrthogonalProjection]
    {y : H} (hy : y ∈ U) (x : H) : inner ℝ y (U.starProjection x) = inner ℝ y x := by
  have h := (U.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal x) y hy
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

variable [∀ i, (A i).HasOrthogonalProjection]

def remainder (A : ℕ → Submodule ℝ H) [∀ i, (A i).HasOrthogonalProjection]
    (D : X →ₗ[ℝ] H) (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ) (v : ℕ → H) : X →ₗ[ℝ] H :=
  (A n).starProjection.toLinearMap.comp D - spent l v n

theorem Selection.old (s : Selection A D l n v) (mon : Monotone A)
    {i : ℕ} (hi : i < n) (x : X) :
    inner ℝ (v i) (remainder A D l n v x) = 0 := by
  change inner ℝ (v i) ((A n).starProjection (D x) - spent l v n x) = 0
  rw [inner_sub_right, project (mon hi.le (s.available i hi)), s.cross i hi, s.entry hi, sub_self]

theorem Selection.rem_mem (s : Selection A D l n v) (mon : Monotone A) (x : X) :
    remainder A D l n v x ∈ A n := by
  apply (A n).sub_mem
  · exact ((A n).orthogonalProjectionOnto (D x)).property
  · rw [spent_apply]
    exact (A n).sum_mem fun i hi => (A n).smul_mem _ (mon (mem_range.mp hi).le
      (s.available i (mem_range.mp hi)))

theorem Selection.cover (s : Selection A D l n v) (mon : Monotone A)
    (h : ∀ x, (∑ i ∈ range (n+1), (l i x)^2) ≤ ‖(A n).starProjection (D x)‖^2)
    (x : X) : (l n x)^2 ≤ ‖remainder A D l n v x‖^2 := by
  change _ ≤ ‖(A n).starProjection (D x) - spent l v n x‖^2
  rw [s.loss x _ (by
    intro i hi
    rw [project (mon hi.le (s.available i hi)), s.cross i hi])]
  have hh := h x
  rw [sum_range_succ] at hh
  linarith

end
end Access.Design
#print axioms Access.Design.Selection.entry
#print axioms Access.Design.inner_spent
#print axioms Access.Design.Selection.loss
#print axioms Access.Design.Selection.old
#print axioms Access.Design.Selection.rem_mem
#print axioms Access.Design.Selection.cover
