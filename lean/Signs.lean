import Expand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The unnormalized moment generating function, summed over the second
support and independent relative signs. The first signed support is
fixed. Extra bits outside the intersection have no effect. -/
namespace Access.Sparse
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signed (I : Finset ι) (σ : ι → Bool) : ℝ :=
  ∑ i, if i ∈ I then (if σ i then 1 else -1) else 0

def count (U S : Finset ι) : ℝ :=
  #(family U (#S)) * (2:ℝ)^(Fintype.card ι)

theorem coins (I : Finset ι) (v : ℝ) :
    (∑ σ, exp (v*signed I σ)) = 2^(Fintype.card ι) * (cosh v)^(#I) := by
  let f (i : ι) (b : Bool) := exp (v * if i ∈ I then (if b then 1 else -1) else 0)
  have e (i : ι) : (∑ b, f i b) = 2*(if i ∈ I then cosh v else 1) := by
    rw [Fintype.sum_bool]
    unfold f
    by_cases hi : i ∈ I
    · simp [hi, cosh_eq]
      ring
    · simp [hi]
      norm_num
  calc
    _ = ∑ σ : ι → Bool, ∏ i, f i (σ i) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [signed, mul_sum, exp_sum]
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [e]
      rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem _ I (fun _ => cosh v),
        univ_inter, prod_const]

theorem mgf {U S : Finset ι} {q : ℝ} (sub : S ⊆ U)
    (hq : (#S : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1) (v : ℝ) :
    (∑ T ∈ family U (#S), ∑ σ, exp (v*signed (S ∩ T) σ)) ≤
      count U S * exp (#S*(q*(cosh v-1))) := by
  simp only [coins]
  rw [← mul_sum, exp_nat_mul, count, mul_comm _ ((2:ℝ)^_), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := generating sub hq h0 h1 (sub_nonneg.mpr (one_le_cosh v))
  rw [add_sub_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply pow_le_pow_left₀
  · exact add_nonneg zero_le_one (mul_nonneg h0 (sub_nonneg.mpr (one_le_cosh v)))
  · rw [add_comm]
    exact add_one_le_exp _

end
end Access.Sparse
#print axioms Access.Sparse.coins
#print axioms Access.Sparse.mgf
