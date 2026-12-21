import Uniform

/-! Exponential bound for the number of signed overlaps. The unnormalized
count is convenient since no positivity of the denominator is needed. -/
namespace Access.Sparse
noncomputable section
open Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hits (U S : Finset ι) (t : ℝ) : ℝ :=
  ∑ T ∈ family U (#S), ∑ σ : ι → Bool,
    if (#S:ℝ)*t ≤ |signed (S ∩ T) σ| then (1:ℝ) else 0

theorem two_sided {a v : ℝ} (x : ℝ) (h : 0 ≤ v) :
    (if a ≤ |x| then (1:ℝ) else 0) * exp (v*a) ≤ exp (v*x) + exp (-v*x) := by
  split
  next hx =>
    rw [one_mul]
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx h)).trans ?_
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  next => rw [zero_mul]; positivity

theorem overlap {U S : Finset ι} {q L t : ℝ} (sub : S ⊆ U)
    (hq : (#S : ℝ) = q*#U) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hL : 0 ≤ L) (hlog : q*exp L ≤ 1) (ht : 0 ≤ t) :
    hits U S t ≤ 2 * count U S * exp (-(#S:ℝ)*(L-1)*kernel t) := by
  let v := scale t * L
  have hv : 0 ≤ v := mul_nonneg (scale_bounds ht).1 hL
  let f (r : ℝ) := ∑ T ∈ family U (#S), ∑ σ, exp (r*signed (S ∩ T) σ)
  have m : hits U S t * exp (v*(#S*t)) ≤ f v + f (-v) := by
    unfold hits f
    simp only [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => two_sided _ hv
  have b := mgf sub hq h0 h1 (-v)
  rw [cosh_neg] at b
  apply le_of_mul_le_mul_right _ (exp_pos (v*(#S*t)))
  refine (m.trans (add_le_add (mgf sub hq h0 h1 v) b)).trans ?_
  rw [← two_mul, ← mul_assoc, mul_assoc (2 * count U S), ← exp_add]
  have c : 0 ≤ 2 * count U S := by unfold count; positivity
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) c
  have e := mul_le_mul_of_nonneg_left (uniform h0 hL hlog ht)
    (Nat.cast_nonneg (α := ℝ) (#S))
  unfold v
  linarith

end
end Access.Sparse
#print axioms Access.Sparse.two_sided
#print axioms Access.Sparse.overlap
