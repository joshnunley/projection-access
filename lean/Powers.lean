import Rotation
import Mathlib.Analysis.Complex.Basic

/-! Real tests alone need not detect the skew part of a cross Gram.
Use all powers of complex tests. An algebraic proof avoids a choice of
argument for zero. -/
namespace Access.Rotation
noncomputable section

theorem growth {a b : ℝ} {r h : ℕ → ℝ} (hb : 0 < b)
    (initial : r 0 = 1) (zero : h 0 = 0) (good : ∀ n, 0 ≤ r n)
    (left : ∀ n, r (n+1) = a*r n-h n) (right : ∀ n, h (n+1) = a*h n+b*r n)
    (n : ℕ) : 0 < r n ∧ 0 ≤ h n ∧ n*b*r n ≤ a*h n := by
  have ha := good (0+1)
  rw [left,initial,zero,mul_one,sub_zero] at ha
  induction n with
  | zero => simp [initial,zero]
  | succ n ih =>
    obtain ⟨pos,nn,ih⟩ := ih
    have p : 0 < h (n+1) := by rw [right]; positivity
    have q : 0 < r (n+1) := pos_of_mul_pos_right (a := a)
      (by linarith [good (n+1+1),left (n+1)]) ha
    refine ⟨q,p.le,?_⟩
    rw [Nat.cast_add, Nat.cast_one, left, right]
    nlinarith [mul_le_mul_of_nonneg_left ih ha,
      mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) n) zero_le_one)
        hb.le) nn]

theorem powers {z : ℂ} (good : ∀ n : ℕ, 0 ≤ (z^n).re) : 0 ≤ z.re ∧ z.im = 0 := by
  have ha : 0 ≤ z.re := by simpa using good 1
  refine ⟨ha,?_⟩
  by_contra ne
  have hb := sq_pos_of_ne_zero ne
  let r (n : ℕ) := (z^n).re
  let h (n : ℕ) := z.im * (z^n).im
  have l (n : ℕ) : r (n+1) = z.re*r n-h n := by simp [r,h,pow_succ',Complex.mul_re]
  have j (n : ℕ) : h (n+1) = z.re*h n+z.im^2*r n := by
    simp only [r,h,pow_succ',Complex.mul_im]
    ring
  obtain ⟨n,hn⟩ := exists_nat_gt (z.re^2/z.im^2)
  rw [div_lt_iff₀ hb] at hn
  obtain ⟨pos,_,u⟩ := growth hb (by simp) (by simp [h]) good l j n
  have le : h n ≤ z.re*r n := sub_nonneg.mp ((l n) ▸ (show 0 ≤ r (n+1) from good _))
  nlinarith [mul_lt_mul_of_pos_right hn pos, mul_le_mul_of_nonneg_left le ha]

end
end Access.Rotation
#print axioms Access.Rotation.growth
#print axioms Access.Rotation.powers
