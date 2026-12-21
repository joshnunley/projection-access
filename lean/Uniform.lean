import Signs

/-! A single tilt covers every overlap, including arbitrarily small
ones. It is matched to the correlation kernel of the joint cost. -/
namespace Access.Sparse
noncomputable section
open Real

def scale (t : ℝ) := 2*t/(1+t^2)
def kernel (t : ℝ) := 2*t^2/(1+t^2)

theorem scale_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ scale t ∧ scale t ≤ 1 ∧ (scale t)^2/2 ≤ kernel t ∧ scale t*t = kernel t := by
  unfold scale kernel
  have h : 0 < 1+t^2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h]
    nlinarith [sq_nonneg (t-1)]
  · field_simp
    nlinarith [sq_nonneg (t^2)]
  · field_simp

theorem positive_series (x : ℝ) :
    HasSum (fun n : ℕ => x^(2*(n+1)) / (Nat.factorial (2*(n+1)) : ℝ)) (cosh x - 1) := by
  apply (hasSum_nat_add_iff (f := fun n => x^(2*n) / (Nat.factorial (2*n) : ℝ)) 1).mpr
  simpa using hasSum_cosh x

theorem shrink {a L : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) (hl : 0 ≤ L) :
    cosh (a*L) - 1 ≤ a^2 * (cosh L - 1) := by
  refine hasSum_le (fun n => ?_) (positive_series _) ((positive_series L).mul_left (a^2))
  rw [mul_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h h' (by omega)) (by positivity)) (by positivity)

theorem uniform {q L t : ℝ} (h0 : 0 ≤ q) (hL : 0 ≤ L) (hq : q*exp L ≤ 1)
    (ht : 0 ≤ t) :
    q * (cosh (scale t * L)-1) - scale t * L * t ≤ -(L-1) * kernel t := by
  obtain ⟨ha,hb,hc,hd⟩ := scale_bounds ht
  have e : q*(cosh L - 1) ≤ 1/2 := by
    rw [cosh_eq]
    have hm : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hm h0]
  have he : q * (cosh (scale t*L)-1) ≤ kernel t := by
    refine (mul_le_mul_of_nonneg_left (shrink ha hb hL) h0).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (scale t))]
  rw [mul_right_comm (scale t) L t, hd]
  linarith

end
end Access.Sparse
#print axioms Access.Sparse.scale_bounds
#print axioms Access.Sparse.positive_series
#print axioms Access.Sparse.shrink
#print axioms Access.Sparse.uniform
