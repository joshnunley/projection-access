import Node
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Access.Tree
open Real Finset
variable {κ F : Type} [Fintype κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Blocks (κ F : Type) [NormedAddCommGroup F] := PiLp 2 (fun _ : κ => F)

def path (t : ℝ) (s : Finset κ) : Blocks κ F →ₗ[ℝ] F where
  toFun x := t • ∑ j ∈ s, x j
  map_add' := by
    intro x y
    simp only [PiLp.add_apply, sum_add_distrib, smul_add]
  map_smul' := by
    intro r x
    simp only [PiLp.smul_apply, ← smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

omit [Fintype κ] in
theorem path_sq {t : ℝ} {s : Finset κ} (h : t^2 * s.card ≤ (1:ℝ)) (x : Blocks κ F) :
    ‖t • ∑ j ∈ s, x j‖^2 ≤ ∑ j ∈ s, ‖x j‖^2 := by
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => ‖x j‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ ≤ t^2*((s.card : ℝ)*∑ j ∈ s, ‖x j‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) h1
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h

theorem path_contraction {t : ℝ} {s : Finset κ} (h : t^2 * s.card ≤ (1:ℝ))
    (x : Blocks κ F) : ‖path t s x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  exact (path_sq h x).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _))

variable [DecidableEq κ]

omit [Fintype κ] in
theorem supported {t : ℝ} {s p b : Finset κ} (h : t^2 * s.card ≤ (1:ℝ))
    (hp : p ⊆ s) (hb : s \ p ⊆ b) (x : Blocks κ F) :
    ‖path t s x - path t p x‖^2 ≤ ∑ j ∈ b, ‖x j‖^2 := by
  have h' : t^2 * (s \ p).card ≤ (1:ℝ) := by
    apply le_trans _ h
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sdiff_subset) (sq_nonneg _)
  change ‖t • (∑ j ∈ s, x j) - t • (∑ j ∈ p, x j)‖^2 ≤ _
  rw [← smul_sub, ← eq_sub_of_add_eq (sum_sdiff (f := fun j => x j) hp)]
  exact (path_sq h' x).trans (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _))

omit [InnerProductSpace ℝ F] in
theorem budget {C : Type} [Fintype C] (b : C → Finset κ)
    (hd : Set.PairwiseDisjoint Set.univ b) (x : Blocks κ F) :
    (∑ c, ∑ j ∈ b c, ‖x j‖^2) ≤ ‖x‖^2 := by
  have hd' : (↑(univ : Finset C) : Set C).PairwiseDisjoint b := by simpa using hd
  rw [← sum_biUnion hd', PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end Access.Tree
#print axioms Access.Tree.path_sq
#print axioms Access.Tree.path_contraction
#print axioms Access.Tree.supported
#print axioms Access.Tree.budget
