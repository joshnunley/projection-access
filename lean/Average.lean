import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform averages of a finite family of vectors and the variance identity
used on each subtree. The ambient row count has already been normalized. -/

noncomputable section
namespace Access.Tree
open Finset
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (v : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, v i

def energy (v : ι → E) : ℝ := (∑ i, ‖v i‖^2) / (Fintype.card ι : ℝ)

variable [Nonempty ι]

theorem size (ι : Type) [Fintype ι] [Nonempty ι] : 0 < (Fintype.card ι : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := ι))

omit [InnerProductSpace ℝ E] in
theorem energy_le {v : ι → E} {t : ℝ} (h : ∀ i, ‖v i‖^2 ≤ t) :
    energy v ≤ t := by
  rw [energy, div_le_iff₀ (size ι)]
  calc
    _ ≤ ∑ _i : ι, t := sum_le_sum (fun i _ => h i)
    _ = _ := by simp [mul_comm]

theorem pythagoras (v : ι → E) :
    energy (fun i => v i - avg v) + ‖avg v‖^2 = energy v := by
  have h := size ι
  have he : (∑ i, inner ℝ (v i) (avg v)) = (Fintype.card ι : ℝ)* ‖avg v‖^2 := by
    rw [← sum_inner, ← real_inner_self_eq_norm_sq]
    conv => rhs; arg 2; arg 2; unfold avg
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    field_simp
  unfold energy
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, he,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem avg_le (v : ι → E) : ‖avg v‖^2 ≤ energy v := by
  rw [← pythagoras v]
  exact le_add_of_nonneg_left (by unfold energy; positivity)

theorem variance (v : ι → E) :
    energy (fun i => v i - avg v) =
      (∑ i, ∑ j, ‖v i - v j‖^2) / (2*(Fintype.card ι : ℝ)^2) := by
  have h := size ι
  have he : (∑ i, ∑ j, inner ℝ (v i) (v j)) =
      (Fintype.card ι : ℝ)^2 * ‖avg v‖^2 := by
    simp only [← inner_sum, ← sum_inner]
    rw [avg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq]
    field_simp
  rw [eq_sub_of_add_eq (pythagoras v)]
  simp only [energy, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul, he]
  field_simp
  ring

theorem variance_le {v : ι → E} {a : ℝ}
    (h : ∀ i j, ‖v i - v j‖^2 ≤ 2*a) :
    energy (fun i => v i - avg v) ≤ a := by
  have hc := size ι
  rw [variance, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, 2*a := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

end Access.Tree
#print axioms Access.Tree.energy_le
#print axioms Access.Tree.pythagoras
#print axioms Access.Tree.avg_le
#print axioms Access.Tree.variance
#print axioms Access.Tree.variance_le
