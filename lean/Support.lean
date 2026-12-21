import Pair
import Mathlib.Data.Nat.Choose.Cast

/-! Joint inclusions under uniform sampling without replacement. -/
namespace Access.Sparse
open Finset
theorem ratio {k n a : ℕ} {q : ℝ} (ha : a ≤ k) (hk : k ≤ n)
    (hq : (k : ℝ) = q*n) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (k.choose a : ℝ) ≤ q^a * n.choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e (m : ℕ) (hm : a ≤ m) :
        (m.choose (a+1) : ℝ) * ((a : ℝ)+1) = m.choose a * ((m : ℝ)-a) := by
      rw [← Nat.cast_sub hm]
      exact_mod_cast Nat.choose_succ_right_eq m a
    have hka : a ≤ k := by omega
    apply le_of_mul_le_mul_right _ (show 0 < (a : ℝ)+1 by positivity)
    rw [e k hka, pow_succ, mul_assoc, mul_assoc, e n (hka.trans hk)]
    have le : (k : ℝ)-a ≤ q*((n : ℝ)-a) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α := ℝ) a)]
    calc
      _ ≤ (q^a * n.choose a) * (q*((n : ℝ)-a)) := by
        apply mul_le_mul (ih hka) le _ (by positivity)
        exact sub_nonneg.mpr (by exact_mod_cast hka)
      _ = _ := by ring

theorem inclusion_ratio {k n a : ℕ} {q : ℝ} (ha : a ≤ k) (hk : k ≤ n)
    (hq : (k : ℝ) = q*n) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ((n-a).choose (k-a) : ℝ) ≤ q^a * n.choose k := by
  have hn : 0 < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (ha.trans hk)
  apply le_of_mul_le_mul_left _ hn
  rw [← Nat.cast_mul, ← Nat.choose_mul ha, Nat.cast_mul]
  calc
    _ ≤ (n.choose k : ℝ) * (q^a * n.choose a) :=
      mul_le_mul_of_nonneg_left (ratio ha hk hq h0 h1) (by positivity)
    _ = _ := by ring

variable {ι : Type} [DecidableEq ι]

def family (U : Finset ι) (k : ℕ) := U.powersetCard k

theorem inclusion {U Z : Finset ι} {k : ℕ} {q : ℝ} (sub : Z ⊆ U)
    (ha : #Z ≤ k) (hk : k ≤ #U) (hq : (k : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ T ∈ family U k, if Z ⊆ T then (1 : ℝ) else 0) ≤
      q^(#Z) * #(family U k) := by
  have h : #((family U k).filter (Z ⊆ ·)) ≤ #(family (U \ Z) (k - #Z)) := by
    apply card_le_card_of_injOn (fun T => T \ Z)
    · intro T hT
      obtain ⟨ht,hz⟩ := mem_filter.mp hT
      obtain ⟨hu,he⟩ := mem_powersetCard.mp ht
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left Z hu,
        by rw [card_sdiff_of_subset hz, he]⟩
    · intro T hT S hS e
      have ht := (mem_filter.mp hT).2
      have hs := (mem_filter.mp hS).2
      exact (sdiff_union_of_subset ht).symm.trans
        ((congrArg (· ∪ Z) e).trans (sdiff_union_of_subset hs))
  have eq : (∑ T ∈ family U k, if Z ⊆ T then (1 : ℝ) else 0) =
      (#((family U k).filter (Z ⊆ ·)) : ℝ) := by
    rw [card_filter]
    simp
  rw [eq]
  refine (Nat.cast_le.mpr h).trans ?_
  unfold family
  rw [card_powersetCard, card_sdiff_of_subset sub, card_powersetCard]
  exact inclusion_ratio ha hk hq h0 h1

end Access.Sparse
#print axioms Access.Sparse.ratio
#print axioms Access.Sparse.inclusion_ratio
#print axioms Access.Sparse.inclusion
