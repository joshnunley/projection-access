import Support

/-! Expand in subsets of the fixed first support. The bound retains
the signs through the generating function instead of counting unsigned
intersections as a substitute for the overlap. -/
namespace Access.Sparse
noncomputable section
open Finset
variable {ι : Type} [DecidableEq ι]

theorem expansion (S T : Finset ι) (c : ℝ) :
    (1+c)^(#(S ∩ T)) = ∑ Z ∈ S.powerset, c^(#Z) * (if Z ⊆ T then 1 else 0) := by
  let f (i : ι) := c * (if i ∈ T then 1 else 0)
  calc
    _ = ∏ i ∈ S, (1 + f i) := by
      have e (i : ι) : 1 + f i = if i ∈ T then 1+c else 1 := by
        unfold f
        split <;> simp
      simp only [e]
      rw [prod_ite_mem S T (fun _ => 1+c), prod_const]
    _ = _ := by
      rw [prod_one_add]
      refine sum_congr rfl fun Z _ => ?_
      unfold f
      rw [prod_mul_distrib, prod_const, prod_boole]
      have h : (∀ i ∈ Z, i ∈ T) ↔ Z ⊆ T := by
        constructor
        · exact fun ht _ hi => ht _ hi
        · exact fun ht _ hi => ht hi
      simp only [h]

theorem generating {U S : Finset ι} {q c : ℝ} (sub : S ⊆ U)
    (hq : (#S : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc : 0 ≤ c) :
    (∑ T ∈ family U (#S), (1+c)^(#(S ∩ T))) ≤
      #(family U (#S)) * (1+q*c)^(#S) := by
  simp only [expansion]
  rw [sum_comm]
  calc
    _ ≤ ∑ Z ∈ S.powerset, #(family U (#S)) * (q*c)^(#Z) := by
      refine sum_le_sum fun Z hz => ?_
      have hs := mem_powerset.mp hz
      rw [← mul_sum]
      have h := inclusion (hs.trans sub) (card_le_card hs) (card_le_card sub) hq h0 h1
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg hc (#Z))).trans_eq ?_
      rw [mul_pow]
      ring
    _ = _ := by
      rw [← mul_sum, ← prod_const (s := S) (b := 1+q*c), prod_one_add]
      simp only [prod_const]

end
end Access.Sparse
#print axioms Access.Sparse.expansion
#print axioms Access.Sparse.generating
