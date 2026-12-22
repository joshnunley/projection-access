import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Chain.lean.
/-! A chain of growing projections on a space `E`, and one of shrinking projections on a space `B` inside `E`. The first
projection describes what is known about a Gaussian vector, and the second describes the part of another Gaussian vector
that has not been revealed. The two vectors use the same coins, and the variance of their difference has an exact formula
in which only the revealed directions occur. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Simulate
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Growing projections `K i`, and shrinking projections `P i` whose complement is contained in `K i`. -/
structure Chain (j : B →ₗᵢ[ℝ] E) (M : ℕ) (K : ℕ → E →L[ℝ] E) (P : ℕ → B →L[ℝ] B) : Prop where
  Ksym : ∀ i x y, ⟪K i x, y⟫ = ⟪x, K i y⟫
  Kidem : ∀ i x, K i (K i x) = K i x
  Kup : ∀ i x, K (i + 1) (K i x) = K i x
  Kzero : ∀ x, K 0 x = 0
  Kend : ∀ x, K M x = x
  Psym : ∀ i x y, ⟪P i x, y⟫ = ⟪x, P i y⟫
  Pidem : ∀ i x, P i (P i x) = P i x
  Pdown : ∀ i x, P i (P (i + 1) x) = P (i + 1) x
  Pzero : ∀ x, P 0 x = x
  Pend : ∀ x, P M x = 0
  known : ∀ i b, K i (j (b - P i b)) = j (b - P i b)

namespace Chain
variable {j : B →ₗᵢ[ℝ] E} {M : ℕ} {K : ℕ → E →L[ℝ] E} {P : ℕ → B →L[ℝ] B} (C : Chain j M K P)
include C

theorem Kle {i l : ℕ} (h : i ≤ l) (x : E) : K l (K i x) = K i x := by
  induction l, h using Nat.le_induction with
  | base => exact C.Kidem i x
  | succ l _ ih => rw [← ih, C.Kup]

theorem Kle' {i l : ℕ} (h : i ≤ l) (x : E) : K i (K l x) = K i x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [C.Ksym, C.Ksym, C.Kle h, C.Ksym]

theorem Ple {i l : ℕ} (h : i ≤ l) (x : B) : P i (P l x) = P l x := by
  induction l, h using Nat.le_induction generalizing x with
  | base => exact C.Pidem i x
  | succ l _ ih => rw [← C.Pdown l x, ih]

theorem Ple' {i l : ℕ} (h : i ≤ l) (x : B) : P l (P i x) = P l x := by
  refine ext_inner_right ℝ fun y => ?_
  rw [C.Psym, C.Psym, C.Ple h, C.Psym]

theorem Knorm (i : ℕ) (x : E) : ‖K i x‖ ^ 2 = ⟪K i x, x⟫ := by rw [← real_inner_self_eq_norm_sq, C.Ksym, C.Kidem, C.Ksym]

theorem Pnorm (i : ℕ) (x : B) : ‖P i x‖ ^ 2 = ⟪P i x, x⟫ := by rw [← real_inner_self_eq_norm_sq, C.Psym, C.Pidem, C.Psym]

theorem Nnorm (i : ℕ) (x : E) : ‖K (i + 1) x - K i x‖ ^ 2 = ‖K (i + 1) x‖ ^ 2 - ‖K i x‖ ^ 2 := by
  have h : ⟪K (i + 1) x, K i x⟫ = ‖K i x‖ ^ 2 := by rw [C.Ksym, C.Kup, C.Knorm, real_inner_comm]
  rw [norm_sub_sq_real, h]; ring

theorem Dnorm (i : ℕ) (x : B) : ‖P i x - P (i + 1) x‖ ^ 2 = ‖P i x‖ ^ 2 - ‖P (i + 1) x‖ ^ 2 := by
  have h : ⟪P i x, P (i + 1) x⟫ = ‖P (i + 1) x‖ ^ 2 := by rw [C.Psym, C.Pdown, C.Pnorm, real_inner_comm]
  rw [norm_sub_sq_real, h]; ring

theorem Nsum (x : E) : ∑ i ∈ Finset.range M, ‖K (i + 1) x - K i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [C.Nnorm]
  rw [Finset.sum_range_sub fun i => ‖K i x‖ ^ 2, C.Kend, C.Kzero]; simp

theorem Dsum (x : B) : ∑ i ∈ Finset.range M, ‖P i x - P (i + 1) x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [C.Dnorm]
  rw [Finset.sum_range_sub' fun i => ‖P i x‖ ^ 2, C.Pend, C.Pzero]; simp

theorem Nsym (i : ℕ) (x y : E) : ⟪K (i + 1) x - K i x, y⟫ = ⟪x, K (i + 1) y - K i y⟫ := by rw [inner_sub_left, inner_sub_right, C.Ksym, C.Ksym]
theorem Dsym (i : ℕ) (x y : B) : ⟪P i x - P (i + 1) x, y⟫ = ⟪x, P i y - P (i + 1) y⟫ := by rw [inner_sub_left, inner_sub_right, C.Psym, C.Psym]

/-- Both parts of the coins in one step. -/
theorem cross (i : ℕ) (b : B) : ⟪K (i + 1) (j b) - K i (j b), j (P i b - P (i + 1) b)⟫ = ‖P i b - P (i + 1) b‖ ^ 2 - ⟪K i (j (P i b)), K i (j (P i b - P (i + 1) b))⟫ := by
  have h1 : K (i + 1) (j (P i b - P (i + 1) b)) = j (P i b - P (i + 1) b) := by
    have a1 := C.known (i + 1) (P i b)
    rwa [C.Ple' (Nat.le_succ i)] at a1
  have h2 : K i (j b) = j (b - P i b) + K i (j (P i b)) := by
    rw [← C.known i b, ← map_add, ← map_add, sub_add_cancel]
  have h3 : ⟪b - P i b, P i b - P (i + 1) b⟫ = 0 := by
    have a1 : P i b - P (i + 1) b = P i (b - P (i + 1) b) := by rw [map_sub, C.Pdown]
    rw [a1, ← C.Psym, map_sub, C.Pidem, sub_self, inner_zero_left]
  have h4 : ⟪b, P i b - P (i + 1) b⟫ = ‖P i b - P (i + 1) b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, C.Dsym, map_sub, map_sub, C.Pidem, C.Pdown, C.Ple' (Nat.le_succ i), C.Pidem, sub_self, sub_zero]
  rw [inner_sub_left, C.Ksym, h1, j.inner_map_map, h4, h2, inner_add_left, j.inner_map_map, h3, zero_add, ← C.Ksym i (K i _), C.Kidem]

/-- **The error formula.** -/
theorem error (b : B) : ∑ i ∈ Finset.range M, ‖(K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b)‖ ^ 2 =
    2 * ∑ i ∈ Finset.range M, ⟪K i (j (P i b)), K i (j (P i b - P (i + 1) b))⟫ := by
  have e (i : ℕ) : ‖(K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b)‖ ^ 2 =
      ‖K (i + 1) (j b) - K i (j b)‖ ^ 2 - ‖P i b - P (i + 1) b‖ ^ 2 + 2 * ⟪K i (j (P i b)), K i (j (P i b - P (i + 1) b))⟫ := by
    rw [norm_sub_sq_real, C.cross, j.norm_map]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, C.Nsum, C.Dsum, j.norm_map, sub_self, zero_add, Finset.mul_sum]

theorem error_le (b : B) : ∑ i ∈ Finset.range M, ‖(K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b)‖ ^ 2 ≤ 4 * ‖b‖ ^ 2 := by
  have e (i : ℕ) : ‖(K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b)‖ ^ 2 ≤ 2 * ‖K (i + 1) (j b) - K i (j b)‖ ^ 2 + 2 * ‖P i b - P (i + 1) b‖ ^ 2 := by
    have h := norm_sub_le (K (i + 1) (j b) - K i (j b)) (j (P i b - P (i + 1) b))
    rw [j.norm_map] at h
    have h0 := norm_nonneg ((K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b))
    nlinarith [sq_nonneg (‖K (i + 1) (j b) - K i (j b)‖ - ‖P i b - P (i + 1) b‖)]
  refine (Finset.sum_le_sum fun i _ => e i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, C.Nsum, C.Dsum, j.norm_map]; ring

/-- The error for a slightly different embedding of `B`. -/
theorem error_shift (J : B →L[ℝ] E) (b : B) : ∑ i ∈ Finset.range M, ‖(K (i + 1) (J b) - K i (J b)) - j (P i b - P (i + 1) b)‖ ^ 2 ≤
    2 * (∑ i ∈ Finset.range M, ‖(K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b)‖ ^ 2) + 2 * ‖J b - j b‖ ^ 2 := by
  rw [← C.Nsum (J b - j b), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = (K (i + 1) (j b) - K i (j b)) - j (P i b - P (i + 1) b) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = K (i + 1) (J b - j b) - K i (J b - j b) := ⟨_, rfl⟩
  have e : (K (i + 1) (J b) - K i (J b)) - j (P i b - P (i + 1) b) = x + y := by
    rw [hx, hy, map_sub (K (i + 1)) (J b), map_sub (K i) (J b)]; abel
  rw [e, ← hx, ← hy]
  have h := norm_add_le x y
  nlinarith [norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]

/-- What is known at a time is the sum of the earlier steps. -/
theorem known_part (z : ℕ → E) {m : ℕ} (hm : m ≤ M) : K m (∑ i ∈ Finset.range M, (K (i + 1) (z i) - K i (z i))) = ∑ i ∈ Finset.range m, (K (i + 1) (z i) - K i (z i)) := by
  rw [map_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  have h1 : ∑ i ∈ Finset.Ico m M, K m (K (i + 1) (z i) - K i (z i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_Ico.1 hi).1
    rw [map_sub, C.Kle' (by omega), C.Kle' this, sub_self]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [map_sub, C.Kle (by omega), C.Kle this.le]

/-- A revealed block of the sum of the revealed parts. -/
theorem block (g : ℕ → B) {m : ℕ} (hm : m < M) : P m (∑ i ∈ Finset.range M, (P i (g i) - P (i + 1) (g i))) - P (m + 1) (∑ i ∈ Finset.range M, (P i (g i) - P (i + 1) (g i))) =
    P m (g m) - P (m + 1) (g m) := by
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single m]
  · rw [map_sub, map_sub, C.Pidem, C.Pdown, C.Pidem, C.Ple' (Nat.le_succ m)]; abel
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [map_sub, map_sub, C.Ple' h.le, C.Ple' (by omega), C.Ple' (by omega), C.Ple' (by omega)]; abel
    · rw [map_sub, map_sub, C.Ple h.le, C.Ple (by omega), C.Ple (by omega), C.Ple (by omega)]; abel
  · intro h; exact absurd (Finset.mem_range.2 hm) h
end Chain
end Simulate
#print axioms Simulate.Chain.block
