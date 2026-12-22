import Witness
import Moment
import Second
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Some signed choice succeeds with probability that is not exponentially small. The overlaps of two
choices cost no more than they save, so the second moment of the number of successes is comparable
to the square of its mean. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Access

open Exposure

/-- At least a quarter of all sign vectors are nearly balanced on a given set. -/
lemma balanced_count {n : ℕ} {S : Finset (Fin n)} (hS : 0 < #S) :
    (2 : ℝ) ^ n / 4 ≤ #{σ : Fin n → Bool | Sparse.signed S σ ^ 2 ≤ 2 * #S} := by
  have hc : (0 : ℝ) < #S := Nat.cast_pos.2 hS
  set t := √(2 * (#S : ℝ)) with ht
  have t0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have t2 : t ^ 2 = 2 * #S := Real.sq_sqrt (by positivity)
  set v := t / #S with hv
  have v0 : 0 < v := by positivity
  have h1 : ∀ σ : Fin n → Bool, (if Sparse.signed S σ ^ 2 ≤ 2 * #S then (0 : ℝ) else 1) ≤
      Real.exp (-2) * (Real.exp (v * Sparse.signed S σ) + Real.exp (-v * Sparse.signed S σ)) := by
    intro σ
    split_ifs with h
    · positivity
    · have h2 : t < |Sparse.signed S σ| := by
        refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
        rw [sq_abs, t2]; exact not_le.1 h
      have h3 : 2 ≤ v * |Sparse.signed S σ| := by
        have h4 : v * t = 2 := by
          rw [hv, div_mul_eq_mul_div, ← sq, t2]; field_simp
        rw [← h4]
        exact mul_le_mul_of_nonneg_left h2.le v0.le
      have h4 : 1 ≤ Real.exp (-2) * Real.exp (v * |Sparse.signed S σ|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rcases abs_cases (Sparse.signed S σ) with ⟨h5, -⟩ | ⟨h5, -⟩
      · rw [h5]; linarith [Real.exp_pos (-v * Sparse.signed S σ)]
      · rw [h5, mul_neg, ← neg_mul]; linarith [Real.exp_pos (v * Sparse.signed S σ)]
  have h2 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Fin n → Bool))) => h1 σ
  rw [← mul_sum, sum_add_distrib, Sparse.coins, Sparse.coins, Real.cosh_neg, Fintype.card_fin] at h2
  have h3 : Real.cosh v ^ #S ≤ Real.exp 1 := by
    calc Real.cosh v ^ #S ≤ Real.exp (v ^ 2 / 2) ^ #S :=
          pow_le_pow_left₀ (Real.cosh_pos v).le (Real.cosh_le_exp_half_sq v) _
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [hv, div_pow, t2]
        field_simp
  have h4 : Real.exp (-2) * Real.exp 1 ≤ 3 / 8 := by
    rw [← Real.exp_add, show (-2 : ℝ) + 1 = -1 by norm_num, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have h5 : ∑ σ : Fin n → Bool, (if Sparse.signed S σ ^ 2 ≤ 2 * #S then (0 : ℝ) else 1) =
      2 ^ n - #{σ : Fin n → Bool | Sparse.signed S σ ^ 2 ≤ 2 * #S} := by
    have h6 : ∀ σ : Fin n → Bool, (if Sparse.signed S σ ^ 2 ≤ 2 * #S then (0 : ℝ) else 1) =
        1 - if Sparse.signed S σ ^ 2 ≤ 2 * #S then (1 : ℝ) else 0 := fun σ => by
      split_ifs <;> norm_num
    simp_rw [h6]
    rw [sum_sub_distrib, sum_boole, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  rw [h5] at h2
  have h6 : (0 : ℝ) < 2 ^ n := by positivity
  have h7 : Real.exp (-2) * (2 ^ n * Real.cosh v ^ #S + 2 ^ n * Real.cosh v ^ #S) ≤
      2 ^ n * (2 * (3 / 8)) := by
    calc _ = 2 ^ n * (2 * (Real.exp (-2) * Real.cosh v ^ #S)) := by ring
      _ ≤ 2 ^ n * (2 * (Real.exp (-2) * Real.exp 1)) := by gcongr
      _ ≤ _ := by gcongr
  linarith

/-- The overlap of two signed choices. -/
lemma wt_dot {n : ℕ} {S T : Finset (Fin n)} (h : #S = #T) (σ τ : Fin n → Bool) :
    (wt S σ ⬝ᵥ wt T τ) ^ 2 = Sparse.absolute S T (fun i => σ i == τ i) ^ 2 := by
  have h1 : wt S σ ⬝ᵥ wt T τ = Sparse.signed (S ∩ T) (fun i => σ i == τ i) / #S := by
    rw [dotProduct, Sparse.signed, sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold wt mark
    rw [← h]
    have h2 : (√(#S : ℝ))⁻¹ * (√(#S : ℝ))⁻¹ = (#S : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    by_cases h3 : i ∈ S <;> by_cases h4 : i ∈ T
    · rw [if_pos h3, if_pos h4, if_pos (mem_inter.2 ⟨h3, h4⟩), div_eq_mul_inv, ← h2]
      cases σ i <;> cases τ i <;> simp [val]
    · rw [if_neg h4, if_neg fun h5 => h4 (mem_inter.1 h5).2]; simp [val]
    · rw [if_neg h3, if_neg fun h5 => h3 (mem_inter.1 h5).1]; simp [val]
    · rw [if_neg h3, if_neg fun h5 => h3 (mem_inter.1 h5).1]; simp [val]
  rw [h1, Sparse.absolute, div_pow, div_pow, sq_abs]

lemma unit_dot_le {n : ℕ} {v w : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    |v ⬝ᵥ w| ≤ 1 := by
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  have h := sum_mul_sq_le_sq_mul_sq univ v w
  have h1 : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = x ⬝ᵥ x := fun x => sum_congr rfl fun i _ => sq _
  rw [h1, h1, hv, hw] at h
  exact h.trans_eq (by norm_num)

section lottery
variable {n d r K : ℕ} {s : ℝ}

/-- A signed choice succeeds when its combination of rows is long and its fit is good. -/
def Success (d r : ℕ) (s : ℝ) (ν : Measure (Fin (r + 1) → ℝ)) (e : ℝ≥0∞)
    (S : Finset (Fin n)) (σ : Fin n → Bool) :
    Set ((Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ)) :=
  {x | (1 + s) * d ≤ comb (wt S σ) x.1 ⬝ᵥ comb (wt S σ) x.1 ∧
    W2 (rowLaw (fitRows (wt S σ) x.1 x.2)) ν < e}

lemma measurableSet_success (hn : 0 < n) (ν : Measure (Fin (r + 1) → ℝ)) (e : ℝ≥0∞)
    (S : Finset (Fin n)) (σ : Fin n → Bool) : MeasurableSet (Success d r s ν e S σ) := by
  have mr : MeasurableSet {G : Fin n → Fin (r + 1) → ℝ | W2 (rowLaw G) ν < e} := by
    have h1 := (measurableSet_rows hn ν e).compl
    refine (congrArg MeasurableSet ?_).mp h1
    ext G; simp
  have h1 : Measurable fun x : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ) =>
      comb (wt S σ) x.1 ⬝ᵥ comb (wt S σ) x.1 := by unfold dotProduct; fun_prop
  exact (measurableSet_le measurable_const h1).inter (measurable_fitRows _ mr)

/-- The nearly balanced signed choices of `K` rows. -/
noncomputable def choices (n K : ℕ) : Finset (Finset (Fin n) × (Fin n → Bool)) :=
  (powersetCard K univ ×ˢ univ).filter fun c => Sparse.signed c.1 c.2 ^ 2 ≤ 2 * #c.1

/-- **Some choice succeeds.** If each nearly balanced choice succeeds with probability at least
`P₁`, then the probability that some choice succeeds is at least `P₁²` divided by the pair cost at
zero overlap and a polynomial factor. -/
theorem some_success (hn : 0 < n) (hK : 0 < K) (hKn : K ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hlog : (K / n : ℝ) * Real.exp L ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (slack : d * s ^ 2 / 4 ≤ K * (L - 1)) {ν : Measure (Fin (r + 1) → ℝ)} {e : ℝ≥0∞} {P₁ : ℝ}
    (hP : 0 ≤ P₁) (h : ∀ S σ, #S = K → Sparse.signed S σ ^ 2 ≤ 2 * #S →
      P₁ ≤ ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))).real (Success d r s ν e S σ)) :
    P₁ ^ 2 ≤ 8 * (K + 1) * Real.exp (-2 * d * Sparse.single s) *
      ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))).real
        (⋃ c ∈ choices n K, Success d r s ν e c.1 c.2) := by
  set P := (gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r)) with hPdef
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set N : ℝ := (#(choices n K) : ℝ) with hN
  set C : ℝ := n.choose K * 2 ^ n with hC
  set B : ℝ := 2 * ((K : ℝ) + 1) * Real.exp (-2 * d * Sparse.single s) with hB
  have memc : ∀ c ∈ choices n K, #c.1 = K ∧ Sparse.signed c.1 c.2 ^ 2 ≤ 2 * #c.1 := fun c hc => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hc
    exact ⟨(mem_powersetCard.1 (mem_product.1 h1).1).2, h2⟩
  have hC0 : 0 < C := by
    have := Nat.choose_pos hKn
    positivity
  -- the number of nearly balanced choices
  have hN1 : C / 4 ≤ N := by
    have h1 : N = ∑ S ∈ powersetCard K (univ : Finset (Fin n)),
        (#{σ : Fin n → Bool | Sparse.signed S σ ^ 2 ≤ 2 * #S} : ℝ) := by
      rw [hN, choices, card_filter, sum_product, Nat.cast_sum]
      exact sum_congr rfl fun S _ => by rw [card_filter]
    rw [h1]
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ ((2 : ℝ) ^ n / 4) fun S hS =>
      balanced_count ((mem_powersetCard.1 hS).2 ▸ hK))
    rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, hC]
    ring
  -- pairs
  have pairs : ∀ c ∈ choices n K, ∑ c' ∈ choices n K,
      P.real (Success d r s ν e c.1 c.2 ∩ Success d r s ν e c'.1 c'.2) ≤ C * B := by
    intro c hc
    obtain ⟨S, σ⟩ := c
    obtain ⟨c1, -⟩ := memc _ hc
    simp only at c1
    have hSpos : 0 < #S := c1 ▸ hK
    have h1 : ∀ c' ∈ choices n K,
        P.real (Success d r s ν e S σ ∩ Success d r s ν e c'.1 c'.2) ≤
          Real.exp (-(d : ℝ) * Sparse.pair s
            (Sparse.absolute S c'.1 (fun i => σ i == c'.2 i) ^ 2)) := by
      intro c' hc'
      obtain ⟨T, τ⟩ := c'
      obtain ⟨c2, -⟩ := memc _ hc'
      simp only at c2 ⊢
      have u1 := wt_unit σ hSpos
      have u2 := wt_unit τ (show 0 < #T from c2 ▸ hK)
      have h2 := joint_tail (κ := Fin d) u1 u2 hs hs' (unit_dot_le u1 u2)
      rw [wt_dot (c1.trans c2.symm), Fintype.card_fin] at h2
      refine le_trans ?_ h2
      have h3 : (gm (Fin n) (Fin d)).real {X | (1 + s) * d ≤ comb (wt S σ) X ⬝ᵥ comb (wt S σ) X ∧
          (1 + s) * d ≤ comb (wt T τ) X ⬝ᵥ comb (wt T τ) X} =
          P.real (Prod.fst ⁻¹' {X | (1 + s) * d ≤ comb (wt S σ) X ⬝ᵥ comb (wt S σ) X ∧
          (1 + s) * d ≤ comb (wt T τ) X ⬝ᵥ comb (wt T τ) X}) := by
        have m1 : ∀ w : Fin n → ℝ, MeasurableSet
            {X : Fin n → Fin d → ℝ | (1 + s) * d ≤ comb w X ⬝ᵥ comb w X} := fun w =>
          measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
        have h5 : P.map Prod.fst = gm (Fin n) (Fin d) := by
          rw [hPdef, Measure.map_fst_prod, measure_univ, one_smul]
        have h6 := Measure.map_apply (μ := P) measurable_fst
          ((m1 (wt S σ)).inter (m1 (wt T τ)))
        rw [h5] at h6
        exact congrArg ENNReal.toReal h6
      rw [h3]
      exact measureReal_mono (fun x hx => ⟨hx.1.1, hx.2.1⟩) (measure_ne_top _ _)
    refine (sum_le_sum h1).trans ?_
    have h2 : ∑ c' ∈ choices n K, Real.exp (-(d : ℝ) * Sparse.pair s
        (Sparse.absolute S c'.1 (fun i => σ i == c'.2 i) ^ 2)) ≤
        ∑ T ∈ powersetCard K (univ : Finset (Fin n)), ∑ τ : Fin n → Bool,
          Real.exp (-(d : ℝ) * Sparse.pair s
            (Sparse.absolute S T (fun i => σ i == τ i) ^ 2)) := by
      rw [← sum_product (powersetCard K (univ : Finset (Fin n))) univ
        (fun c' : Finset (Fin n) × (Fin n → Bool) => Real.exp (-(d : ℝ) * Sparse.pair s
          (Sparse.absolute S c'.1 (fun i => σ i == c'.2 i) ^ 2)))]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    refine h2.trans ?_
    -- only the relative signs matter
    let φ : (Fin n → Bool) → (Fin n → Bool) := fun τ i => σ i == τ i
    have hφ : Function.Involutive φ := fun τ => by
      funext i; simp only [φ]; cases σ i <;> cases τ i <;> rfl
    have h3 : ∀ T : Finset (Fin n), ∑ τ : Fin n → Bool, Real.exp (-(d : ℝ) * Sparse.pair s
        (Sparse.absolute S T (fun i => σ i == τ i) ^ 2)) =
        ∑ τ : Fin n → Bool, Real.exp (-(d : ℝ) * Sparse.pair s (Sparse.absolute S T τ ^ 2)) :=
      fun T => Equiv.sum_comp hφ.toPerm fun τ : Fin n → Bool =>
        Real.exp (-(d : ℝ) * Sparse.pair s (Sparse.absolute S T τ ^ 2))
    simp_rw [h3]
    have h4 := Sparse.second (U := (univ : Finset (Fin n))) (S := S) (q := K / n) (L := L) (d := d)
      (s := s) (subset_univ _) hSpos (by rw [c1, card_univ, Fintype.card_fin]; field_simp)
      (by positivity) ((div_le_one hn').2 (Nat.cast_le.2 hKn)) hL hlog (Nat.cast_nonneg _) hs hs'
      (by rw [c1]; exact slack) (fun T τ => Real.exp (-(d : ℝ) * Sparse.pair s
        (Sparse.absolute S T τ ^ 2))) (fun _ _ _ => le_rfl)
    rw [Sparse.count, Sparse.family, c1, card_powersetCard, card_univ, Fintype.card_fin] at h4
    exact h4
  have h1 := second_moment (P := P) (choices n K) (fun c => Success d r s ν e c.1 c.2)
    fun c _ => measurableSet_success hn ν e c.1 c.2
  set V := P.real (⋃ c ∈ choices n K, Success d r s ν e c.1 c.2) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have h2 : N * P₁ ≤ ∑ c ∈ choices n K, P.real (Success d r s ν e c.1 c.2) := by
    have := card_nsmul_le_sum (choices n K) (fun c => P.real (Success d r s ν e c.1 c.2)) P₁
      fun c hc => h c.1 c.2 (memc c hc).1 (memc c hc).2
    rwa [nsmul_eq_mul] at this
  have h3 : ∑ c ∈ choices n K, ∑ c' ∈ choices n K,
      P.real (Success d r s ν e c.1 c.2 ∩ Success d r s ν e c'.1 c'.2) ≤ N * (C * B) := by
    have := sum_le_card_nsmul _ _ _ pairs
    rwa [nsmul_eq_mul] at this
  have hN0 : 0 < N := by linarith [hN1, hC0]
  have h4 : (N * P₁) ^ 2 ≤ V * (N * (C * B)) :=
    (pow_le_pow_left₀ (by positivity) h2 2).trans (h1.trans (mul_le_mul_of_nonneg_left h3 hV0))
  have h5 : N * P₁ ^ 2 ≤ V * (C * B) := by
    refine le_of_mul_le_mul_left ?_ hN0
    calc N * (N * P₁ ^ 2) = (N * P₁) ^ 2 := by ring
      _ ≤ V * (N * (C * B)) := h4
      _ = _ := by ring
  have h6 : C / 4 * P₁ ^ 2 ≤ V * (C * B) :=
    (mul_le_mul_of_nonneg_right hN1 (sq_nonneg _)).trans h5
  have h7 : P₁ ^ 2 ≤ 4 * (V * B) := by
    refine le_of_mul_le_mul_left ?_ hC0
    calc C * P₁ ^ 2 = 4 * (C / 4 * P₁ ^ 2) := by ring
      _ ≤ 4 * (V * (C * B)) := by linarith
      _ = _ := by ring
  refine h7.trans (le_of_eq ?_)
  rw [hB]; ring

end lottery

end Access

#print axioms Access.some_success
