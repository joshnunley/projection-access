import Net
import Machine

/-! Nets of coefficient sequences, and linear combinations of vectors controlled on a net. -/

set_option linter.unusedSectionVars false

open Matrix

namespace Access.Exposure

variable {ι : Type*} [Fintype ι]

lemma norm_toLp_sq (x : ι → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by simp [sq]

/-- Extend a finite coefficient vector by zero. -/
noncomputable def pad {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (l : ℕ) : ℝ :=
  if h : l < N then x ⟨l, h⟩ else 0

/-- Restrict a coefficient sequence. -/
noncomputable def cut (N : ℕ) (a : ℕ → ℝ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i => a i

lemma pad_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (l : Fin N) : pad x l = x l := by
  simp [pad]

lemma norm_cut (N : ℕ) (a : ℕ → ℝ) : ‖cut N a‖ ^ 2 = ∑ k ∈ Finset.range N, a k ^ 2 := by
  rw [cut, norm_toLp_sq, dotProduct, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]

lemma norm_cut_sub_pad {N : ℕ} (a : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ k ∈ Finset.range N, (a k - pad x k) ^ 2 = ‖cut N a - x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [cut, pad_apply]

lemma sum_pad {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ∑ k ∈ Finset.range N, pad x k ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [pad_apply]

/-- A net for coefficient sequences of a given length. -/
lemma exists_mesh (N : ℕ) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) :
    ∃ F : Finset (ℕ → ℝ), (∀ c ∈ F, ∑ k ∈ Finset.range N, c k ^ 2 ≤ R ^ 2) ∧
      (F.card : ℝ) ≤ (1 + 2 * R / θ) ^ N ∧
      ∀ a : ℕ → ℝ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ R ^ 2 →
        ∃ c ∈ F, ∑ k ∈ Finset.range N, (a k - c k) ^ 2 ≤ θ ^ 2 := by
  classical
  obtain ⟨s, h1, h2, h3⟩ := exists_net (EuclideanSpace ℝ (Fin N)) hR hθ
  refine ⟨s.image pad, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    rw [sum_pad]
    exact pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2
  · have h4 : ((s.image pad).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_image_le
    refine h4.trans ?_
    simpa using h2
  · intro a ha
    rw [← norm_cut] at ha
    obtain ⟨x, hx, hxa⟩ := h3 (cut N a) (le_of_sq_le_sq ha hR)
    exact ⟨pad x, Finset.mem_image_of_mem _ hx, by
      rw [norm_cut_sub_pad]; exact pow_le_pow_left₀ (norm_nonneg _) hxa 2⟩

/-- Linear combinations of vectors are controlled by those with coefficients in a net. -/
lemma comb_mesh (w : ℕ → ι → ℝ) (N : ℕ) {F : Finset (ℕ → ℝ)} {θ M : ℝ} (hθ : 0 ≤ θ) (h1 : θ < 1)
    (hM : 0 ≤ M)
    (hF : ∀ a : ℕ → ℝ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ 1 →
      ∃ c ∈ F, ∑ k ∈ Finset.range N, (a k - c k) ^ 2 ≤ θ ^ 2)
    (h : ∀ c ∈ F, (∑ k ∈ Finset.range N, c k • w k) ⬝ᵥ (∑ k ∈ Finset.range N, c k • w k) ≤ M ^ 2)
    (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, a k • w k) ⬝ᵥ (∑ k ∈ Finset.range N, a k • w k) ≤
      (M / (1 - θ)) ^ 2 * ∑ k ∈ Finset.range N, a k ^ 2 := by
  classical
  let T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x => WithLp.toLp 2 (∑ k : Fin N, x k • w k)
      map_add' := fun x y => by
        ext i
        simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp [Finset.sum_apply, Finset.mul_sum, mul_assoc] }
  let L := T.toContinuousLinearMap
  have hL : ∀ a : ℕ → ℝ, ‖L (cut N a)‖ ^ 2 =
      (∑ k ∈ Finset.range N, a k • w k) ⬝ᵥ (∑ k ∈ Finset.range N, a k • w k) := by
    intro a
    rw [Finset.sum_range]
    exact norm_toLp_sq _
  have hop : ‖L‖ ≤ M / (1 - θ) := by
    refine opNorm_net (s := F.image (cut N)) L hθ h1 hM ?_ ?_
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := hF (pad x) (by rw [sum_pad]; exact pow_le_one₀ (norm_nonneg _) hx)
      refine ⟨cut N c, Finset.mem_image_of_mem _ hc, ?_⟩
      refine le_of_sq_le_sq (le_trans (le_of_eq ?_) hxc) hθ
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp [cut, pad_apply]
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      exact le_of_sq_le_sq (by rw [hL]; exact h c hc) hM
  rw [← hL, ← norm_cut, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans (by gcongr)) 2

end Access.Exposure

#print axioms Access.Exposure.exists_mesh
#print axioms Access.Exposure.comb_mesh
