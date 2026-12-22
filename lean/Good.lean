import Size
import Mesh
import Mathlib.Algebra.Order.Chebyshev

/-! A single event of exponentially large probability on which the transcript has all the
properties used in the limit, uniformly in the coefficients of the returned frame. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Exposure

section adapted
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

@[fun_prop] lemma measurable_lft (q : ℕ → Query ι κ) (k : ℕ) : Measurable fun ξ => lft q ξ k := by
  unfold lft; fun_prop

@[fun_prop] lemma measurable_rgt (q : ℕ → Query ι κ) (k : ℕ) : Measurable fun ξ => rgt q ξ k := by
  unfold rgt Query.dir; fun_prop

lemma lft_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l < k, ξ l = ζ l) : lft q ξ k = lft q ζ k := by
  rw [lft, lft, sim_congr q h]

lemma rgt_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l ≤ k, ξ l = ζ l) : rgt q ξ k = rgt q ζ k := by
  rw [rgt, rgt, sim_congr q fun l hl => h l hl.le, h k le_rfl]

lemma frame_lft (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : Frame0 (lft q ξ) :=
  ⟨lft_unit q ξ, fun _ _ h => lft_orthogonal q ξ h⟩

lemma frame_rgt (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : Frame0 (rgt q ξ) :=
  ⟨rgt_unit q ξ, fun _ _ h => rgt_orthogonal q ξ h⟩

lemma len_nonneg (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) : 0 ≤ len q ξ k :=
  Real.sqrt_nonneg _

/-- The squared length of a shift. -/
lemma len_sq (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) (h : lft q ξ k ≠ 0) :
    len q ξ k ^ 2 = (ξ k).1 ⬝ᵥ (ξ k).1 -
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
  have h1 : (q k).left (sim q ξ k) ⬝ᵥ (q k).left (sim q ξ k) = 1 :=
    (lft_unit q ξ k).resolve_left h
  have h2 : (q k).fresh (sim q ξ k) (ξ k).1 =
      (ξ k).1 - ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l := by
    rw [Query.fresh, h1, one_smul, sub_mulVec, one_mulVec, sim_C, sum_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]
  rw [len, Query.len, Real.sq_sqrt (dot_self_nonneg _), h2]
  have h3 := (frame_rgt q ξ).sq_sum (Finset.range k) fun l => rgt q ξ l ⬝ᵥ (ξ k).1
  have h4 : ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 * (rgt q ξ l ⬝ᵥ rgt q ξ l) =
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases rgt_unit q ξ l with h | h
    · simp [h]
    · rw [h, mul_one]
  rw [h4] at h3
  have h5 : (ξ k).1 ⬝ᵥ ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l =
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (ξ k).1, sq]
  have h6 := (dotProduct_comm (∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l)
    (ξ k).1).trans h5
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h3, h5, h6]
  ring

/-- The left directions of the first `s` requests are fixed before time `p`. -/
def Known (q : ℕ → Query ι κ) (p s : ℕ) : Prop :=
  ∀ ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ), (∀ l < p, ξ l = ζ l) → ∀ k < s, lft q ξ k = lft q ζ k

lemma known_self (q : ℕ → Query ι κ) (p : ℕ) : Known q p (p + 1) := fun _ _ h _ hk =>
  lft_congr q fun l hl => h l (hl.trans_le (Nat.lt_succ_iff.1 hk))

/-- The part of a linear statistic fixed before a group of requests. -/
noncomputable def early (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (p s : ℕ) (θ : ℝ)
    (a c : ℕ → ℝ) (i : ι) : ℝ :=
  θ + (∑ k ∈ Finset.range p, a k • (ξ k).2) i +
    √(Fintype.card ι) * (∑ k ∈ Finset.range s, c k • lft q ξ k) i

/-- The difference between an empirical characteristic integral and its conditional value. -/
noncomputable def gap (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (p m s : ℕ) (θ : ℝ)
    (a c : ℕ → ℝ) : ℝ :=
  ∑ i, (Real.cos (early q ξ p s θ a c i + (∑ k ∈ Finset.Ico p m, a k • (ξ k).2) i) -
    Real.exp (-(∑ k ∈ Finset.Ico p m, a k ^ 2) / 2) * Real.cos (early q ξ p s θ a c i))

/-- Properties of the transcript holding with overwhelming probability. -/
structure Good (q : ℕ → Query ι κ) (N : ℕ) (τ : ℝ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : Prop where
  len : ∀ k < N, lft q ξ k ≠ 0 →
    |len q ξ k - √(Fintype.card κ)| ≤ τ * √(Fintype.card κ)
  col : ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ
    (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤
      (1 + τ) * Fintype.card ι * ∑ k ∈ Finset.range N, a k ^ 2
  stair : ∀ a : ℕ → ℝ, stair (lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ
    stair (lft q ξ) (fun k => (ξ k).2) N a ≤ τ * Fintype.card ι * ∑ k ∈ Finset.range N, a k ^ 2
  test : ∀ p m s, p ≤ m → m ≤ N → s ≤ N → Known q p s → ∀ θ, θ = 0 ∨ θ = -(Real.pi / 2) →
    ∀ a c : ℕ → ℝ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ τ⁻¹ → ∑ k ∈ Finset.range N, c k ^ 2 ≤ τ⁻¹ →
      |gap q ξ p m s θ a c| ≤ τ * Fintype.card ι

end adapted

/-- A geometric factor in the number of requests is absorbed by exponential decay. -/
lemma exp_budget {A B c : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hc : 0 < c) :
    ∃ κ > 0, ∃ D : ℕ, ∀ d N : ℕ, D ≤ d → (N : ℝ) ≤ κ * d →
      A * B ^ N * Real.exp (-(c * d)) ≤ Real.exp (-(κ * d)) := by
  have hL : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨c / (2 * (Real.log B + 1)), by positivity, ⌈2 * Real.log A / c⌉₊, fun d N hd hN => ?_⟩
  set κ := c / (2 * (Real.log B + 1)) with hκ
  have h1 : 2 * Real.log A / c ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have h2 : Real.log A ≤ c / 2 * d := by
    rw [div_le_iff₀ hc] at h1; linarith
  have h3 : κ * (Real.log B + 1) = c / 2 := by rw [hκ]; field_simp
  have h4 : (N : ℝ) * Real.log B ≤ κ * d * Real.log B := mul_le_mul_of_nonneg_right hN hL
  have hBpos : 0 < B := by linarith
  rw [← Real.exp_log (show 0 < A * B ^ N by positivity), ← Real.exp_add, Real.exp_le_exp,
    Real.log_mul hA.ne' (by positivity), Real.log_pow]
  have h5 : κ * d * Real.log B + κ * d = c / 2 * d := by rw [← h3]; ring
  linarith

lemma cos_lip (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have := Real.lipschitzWith_cos.dist_le_mul x y
  simpa [Real.dist_eq] using this

lemma exp_half_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s / 2) - Real.exp (-t / 2)| ≤ |s - t| / 2 := by
  have H : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → |Real.exp (-s / 2) - Real.exp (-t / 2)| ≤ |s - t| / 2 := by
    intro s t hs hst
    have h1 : Real.exp (-t / 2) = Real.exp (-s / 2) * Real.exp (-(t - s) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (-(t - s) / 2)
    have h3 : Real.exp (-s / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (-(t - s) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-s / 2)
    rw [h1, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
    nlinarith
  rcases le_total s t with h | h
  · exact H hs h
  · rw [abs_sub_comm, abs_sub_comm s]; exact H ht h

lemma sum_abs_le {ι : Type*} [Fintype ι] (x : ι → ℝ) {e : ℝ} (he : 0 ≤ e)
    (h : x ⬝ᵥ x ≤ Fintype.card ι * e ^ 2) : ∑ i, |x i| ≤ Fintype.card ι * e := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |x i|)
  have h2 : ∑ i, |x i| ^ 2 = x ⬝ᵥ x := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
  rw [h2, Finset.card_univ] at h1
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  calc (Fintype.card ι : ℝ) * (x ⬝ᵥ x) ≤ Fintype.card ι * (Fintype.card ι * e ^ 2) := by gcongr
    _ = _ := by ring

end Access.Exposure

#print axioms Access.Exposure.len_sq
#print axioms Access.Exposure.exp_budget
