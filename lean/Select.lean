import Residual

namespace Access.Design
noncomputable section
open Submodule Finset Real
variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : ℕ → Submodule ℝ H} [∀ i, (A i).HasOrthogonalProjection]
    {D : X →ₗ[ℝ] H} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ} {v : ℕ → H}

omit [FiniteDimensional ℝ X] in
theorem recover
    {a : H} (ha : a ∈ A n) (ha' : ∀ i < n, inner ℝ (v i) a = 0)
    (x : X) : inner ℝ a (remainder A D l n v x) = inner ℝ a (D x) := by
  change inner ℝ a ((A n).starProjection (D x) - spent l v n x) = _
  rw [inner_sub_right, project ha, sub_eq_self, spent_apply, inner_sum]
  apply sum_eq_zero
  intro i hi
  rw [inner_smul_right, real_inner_comm, ha' i (mem_range.mp hi), mul_zero]

theorem fill {a e : H} (ha : ‖a‖ ≤ 1) (he : ‖e‖ = 1) (h : inner ℝ a e = 0) :
    ‖a + √(1-‖a‖^2) • e‖ = 1 := by
  have hu : 0 ≤ 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have hs : ‖a + √(1-‖a‖^2) • e‖^2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, h, norm_smul, he,
      Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_one, sq_sqrt hu]
    ring
  nlinarith [norm_nonneg (a + √(1-‖a‖^2) • e)]

theorem Selection.next (s : Selection A D l n v) (mon : Monotone A)
    (space : ¬FiniteDimensional ℝ (A 0))
    (h : ∀ x, (∑ i ∈ range (n+1), (l i x)^2) ≤ ‖(A n).starProjection (D x)‖^2) :
    ∃ w ∈ A n, ‖w‖ = 1 ∧ (∀ i < n, inner ℝ (v i) w = 0) ∧
                      ∀ x, inner ℝ w (D x) = l n x := by
  let B := remainder A D l n v
  obtain ⟨a, ha, an, cross⟩ := represent B (l n) (s.cover mon h)
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp ha
  have av : a ∈ A n := hy ▸ s.rem_mem mon y
  have ao (i) (hi : i < n) : inner ℝ (v i) a = 0 := by
    rw [← hy]
    exact s.old mon hi y
  let W := Submodule.span ℝ (v '' (↑(range n) : Set ℕ))
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((range n).finite_toSet.image v)
  obtain ⟨e, he, he', en⟩ := spare (A 0) (LinearMap.range B ⊔ W) space
  have ae := (mem_orthogonal _ _).mp he' a (mem_sup_left ha)
  have eo (i) (hi : i < n) : inner ℝ (v i) e = 0 := by
    apply (mem_orthogonal _ _).mp he'
    exact mem_sup_right (subset_span ⟨i, mem_range.mpr hi, rfl⟩)
  let t := √(1 - ‖a‖^2)
  have av' := (A n).add_mem av ((A n).smul_mem t (mon (Nat.zero_le n) he))
  have ho (i) (hi : i < n) : inner ℝ (v i) (a + t • e) = 0 := by
    rw [inner_add_right, inner_smul_right, ao i hi, eo i hi, mul_zero, add_zero]
  refine ⟨a + t • e, av', fill an en ae, ho, ?_⟩
  intro x
  have eb : inner ℝ e (B x) = 0 :=
    (mem_orthogonal' _ _).mp he' (B x) (mem_sup_left ⟨x, rfl⟩)
  rw [← recover (D := D) (l := l) av' ho]
  change inner ℝ (a + t • e) (B x) = _
  rw [inner_add_left, inner_smul_left, eb, mul_zero, add_zero, cross]

end
end Access.Design
#print axioms Access.Design.recover
#print axioms Access.Design.fill
#print axioms Access.Design.Selection.next
