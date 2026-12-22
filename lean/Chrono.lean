import Frame
import Seed
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Orthonormalization in order of time, and the delayed representation with a bounded number
of auxiliary directions. -/

open Matrix Filter Topology
open scoped InnerProductSpace

namespace Access

/-- Vectors orthonormalized in their order, keeping zero for the redundant ones. -/
theorem chrono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : ℕ → H) :
    ∃ b : ℕ → H, (∀ k, b k = 0 ∨ ‖b k‖ = 1) ∧ (∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0) ∧
      (∀ k, b k ∈ Submodule.span ℝ (a '' Set.Iic k)) ∧ (∀ k i, i < k → ⟪b k, a i⟫_ℝ = 0) ∧
      (∀ k, a k = 0 → b k = 0) ∧ ∀ i, a i = ∑ k ∈ Finset.range (i + 1), ⟪b k, a i⟫_ℝ • b k := by
  let g := InnerProductSpace.gramSchmidt ℝ a
  have h0 : ∀ k i, i < k → ⟪g k, a i⟫_ℝ = 0 :=
    fun k i h => InnerProductSpace.gramSchmidt_inv_triangular ℝ a h
  have h1 : ∀ k i, ⟪‖g k‖⁻¹ • g k, a i⟫_ℝ • ‖g k‖⁻¹ • g k = (⟪g k, a i⟫_ℝ / ‖g k‖ ^ 2) • g k := by
    intro k i
    rw [real_inner_smul_left, smul_smul]
    congr 1
    ring
  refine ⟨fun k => ‖g k‖⁻¹ • g k, fun k => ?_, fun k l h => ?_, fun k => ?_, fun k i h => ?_,
    fun k h => ?_, fun i => ?_⟩
  · by_cases h : g k = 0
    · left; simp [h]
    · right
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  · rw [real_inner_smul_left, real_inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ a h, mul_zero, mul_zero]
  · exact Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span ℝ a le_rfl)
  · rw [real_inner_smul_left, h0 k i h, mul_zero]
  · have h2 : g k = 0 := by
      change InnerProductSpace.gramSchmidt ℝ a k = 0
      rw [InnerProductSpace.gramSchmidt_def, h]
      simp
    change ‖g k‖⁻¹ • g k = 0
    rw [h2, smul_zero]
  · simp only [h1]
    have h2 := InnerProductSpace.gramSchmidt_def'' ℝ a i
    rw [Finset.sum_range_succ, ← Nat.Iio_eq_range, add_comm]
    have h3 : (⟪g i, a i⟫_ℝ / ‖g i‖ ^ 2) • g i = g i := by
      by_cases h : g i = 0
      · simp [h]
      have h4 : ⟪g i, a i⟫_ℝ = ‖g i‖ ^ 2 := by
        conv_lhs => rw [h2]
        rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, Finset.sum_eq_zero, add_zero]
        intro k hk
        rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ a
          (Finset.mem_Iio.1 hk).ne', mul_zero]
      rw [h4, div_self (pow_ne_zero _ (norm_ne_zero_iff.2 h)), one_smul]
    rw [h3]
    exact h2

namespace Design
open ContinuousLinearMap Submodule Finset

variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {r : ℕ}

/-- The missing second moment is filled with as many directions as the output has. -/
theorem defect_le (hr : Module.finrank ℝ X = r) (D : X →ₗ[ℝ] H) (l : ℕ → X →ₗ[ℝ] ℝ) (n : ℕ)
    (h : ∀ x, ‖D x‖ ^ 2 ≤ ∑ i ∈ range n, (l i x) ^ 2) :
    ∃ B : X →ₗ[ℝ] Extra r, ∀ x, ‖D x‖ ^ 2 + ‖B x‖ ^ 2 = ∑ i ∈ range n, (l i x) ^ 2 := by
  let L := LinearMap.toContinuousLinearMap (stack l n)
  let V := LinearMap.toContinuousLinearMap D
  let T := (adjoint L).comp L - (adjoint V).comp V
  have he (x : X) : inner ℝ (T x) x = (∑ i ∈ range n, (l i x) ^ 2) - ‖D x‖ ^ 2 := by
    unfold T
    rw [_root_.sub_apply, inner_sub_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, adjoint_inner_left,
      adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact congrArg (fun z => z - ‖D x‖ ^ 2) (stack_sq l n x)
  have ht : (T : X →ₗ[ℝ] X).IsSymmetric :=
    (isPositive_adjoint_comp_self L).isSymmetric.sub (isPositive_adjoint_comp_self V).isSymmetric
  let b := ht.eigenvectorBasis hr
  have hb : ∀ i, T (b i) = ht.eigenvalues hr i • b i := fun i => ht.apply_eigenvectorBasis hr i
  have hp : ∀ i, 0 ≤ ht.eigenvalues hr i := by
    intro i
    have h1 := he (b i)
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one] at h1
    have h2 := h (b i)
    nlinarith
  refine ⟨{ toFun := fun x => WithLp.toLp 2 fun i => √(ht.eigenvalues hr i) * inner ℝ (b i) x
            map_add' := by intro x y; ext; simp [inner_add_right, mul_add]
            map_smul' := by intro a x; ext; simp [inner_smul_right, mul_left_comm] },
    fun x => ?_⟩
  have h1 : inner ℝ (T x) x = ∑ i, ht.eigenvalues hr i * inner ℝ (b i) x ^ 2 := by
    rw [← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    have h2 : inner ℝ (T x) (b i) = inner ℝ x (T (b i)) := ht x (b i)
    rw [h2, hb, inner_smul_right, real_inner_comm]
    ring
  have h3 : ‖WithLp.toLp 2 fun i => √(ht.eigenvalues hr i) * inner ℝ (b i) x‖ ^ 2 =
      inner ℝ (T x) x := by
    rw [PiLp.norm_sq_eq_of_L2, h1]
    refine sum_congr rfl fun i _ => ?_
    change ‖√(ht.eigenvalues hr i) * inner ℝ (b i) x‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hp i)]
  change ‖D x‖ ^ 2 + ‖WithLp.toLp 2 fun i => √(ht.eigenvalues hr i) * inner ℝ (b i) x‖ ^ 2 = _
  rw [h3, he]
  ring

/-- The delayed representation, with as many auxiliary directions as the output has. -/
theorem realize_le (hr : Module.finrank ℝ X = r) {A : ℕ → Submodule ℝ H}
    [∀ i, (A i).HasOrthogonalProjection] {D : X →ₗ[ℝ] H} {l : ℕ → X →ₗ[ℝ] ℝ} {n : ℕ}
    (mon : Monotone A) (space : ¬FiniteDimensional ℝ (A 0))
    (total : ∀ x, ‖D x‖ ^ 2 ≤ ∑ k ∈ range n, (l k x) ^ 2)
    (delay : ∀ i < n, ∀ x, ‖D x - (A i).starProjection (D x)‖ ^ 2 ≤
      (∑ k ∈ range n, (l k x) ^ 2) - ∑ k ∈ range (i + 1), (l k x) ^ 2) :
    ∃ (a : ℕ → H) (f : ℕ → Extra r), (∀ i < n, a i ∈ A i) ∧
      (∀ i < n, ∀ j < n, inner ℝ (a i) (a j) + inner ℝ (f i) (f j) = if i = j then 1 else 0) ∧
      ∀ x, D x = ∑ i ∈ range n, l i x • a i := by
  obtain ⟨B, hb⟩ := defect_le hr D l n total
  let U := fun i => enlarge (Extra r) (A i)
  have lifted : Monotone U := fun _ _ h => Submodule.comap_mono (mon h)
  have complete (x : X) : ‖augment D B x‖ ^ 2 = ∑ i ∈ range n, (l i x) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact hb x
  obtain ⟨v, sel, hv⟩ := decomposition lifted (ample space) complete (by
    intro i hi x
    unfold U
    rw [unchanged]
    exact delay i hi x)
  refine ⟨fun i => (v i).fst, fun i => (v i).snd, fun i hi => sel.available i hi,
    fun i hi j hj => ?_, fun x => ?_⟩
  · have e := WithLp.prod_inner_apply (𝕜 := ℝ) (v i) (v j)
    refine Eq.trans e.symm ?_
    split_ifs with h
    · rw [← h, real_inner_self_eq_norm_sq, sel.unit i hi, one_pow]
    · exact sel.orth i hi j hj h
  · have e := congrArg (WithLp.fstL 2 ℝ H (Extra r)) (hv x)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e

end Design
end Access

#print axioms Access.chrono
#print axioms Access.Design.realize_le
