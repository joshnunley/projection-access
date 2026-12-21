import Overlap

/-! Overlap rarity cancels the possible saving in the joint exponent,
uniformly in the absolute overlap t. d is the number of Gaussian
coordinates. The condition d*s^2/4 ≤ k*(L-1) will have strict slack. -/
namespace Access.Sparse
noncomputable section
open Finset Real

theorem offset {s d k L t : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (slack : d*s^2/4 ≤ k*(L-1)) :
    -k*(L-1)*kernel t + -d*pair s (t^2) ≤ -2*d*single s := by
  have hk : 0 ≤ kernel t := by unfold kernel; positivity
  have e : d*(2*single s - pair s (t^2)) ≤ k*(L-1)*kernel t := calc
    _ ≤ d*(s^2*t^2/(2*(1+t^2))) :=
      mul_le_mul_of_nonneg_left (saving hs hs' (sq_nonneg t)) hd
    _ = d*s^2/4 * kernel t := by unfold kernel; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slack hk
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compensate {U S : Finset ι} {q L t d s : ℝ} (sub : S ⊆ U)
    (hq : (#S : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hL : 0 ≤ L) (hlog : q*exp L ≤ 1) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (slack : d*s^2/4 ≤ #S*(L-1)) :
    hits U S t * exp (-d*pair s (t^2)) ≤ 2*count U S * exp (-2*d*single s) := by
  refine (mul_le_mul_of_nonneg_right (overlap sub hq h0 h1 hL hlog ht) (exp_pos _).le).trans ?_
  rw [mul_assoc (2 * count U S), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (offset hd hs hs' slack))
    (by unfold count; positivity)

def absolute (S T : Finset ι) (σ : ι → Bool) := |signed (S ∩ T) σ| / #S

theorem discrete (S T : Finset ι) (σ : ι → Bool) :
    ∃ j ∈ range (#S+1), absolute S T σ = (j:ℝ)/#S := by
  let f (i : ι) : ℤ := if i ∈ S ∩ T then (if σ i then 1 else -1) else 0
  have h : |∑ i, f i| ≤ (#S:ℤ) := calc
    _ ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if i ∈ S then (1:ℤ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> cases e : σ i <;> simp [f,h,h',e]
    _ = _ := by simp
  refine ⟨(∑ i, f i).natAbs, mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · rw [← Int.natCast_natAbs] at h; exact_mod_cast h
  · rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    unfold absolute signed f
    simp

end
end Access.Sparse
#print axioms Access.Sparse.offset
#print axioms Access.Sparse.compensate
#print axioms Access.Sparse.discrete
