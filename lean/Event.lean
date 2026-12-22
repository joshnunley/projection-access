import Good

/-! The probability that the transcript fails one of its uniform properties. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Exposure

lemma nat_le_two_pow (N : ℕ) : ((N : ℝ) + 1) ≤ 2 ^ N := by
  exact_mod_cast Nat.lt_two_pow_self

lemma sqrt_two_pow_le {k N : ℕ} (h : k ≤ N) : √2 ^ k ≤ (2 : ℝ) ^ N := by
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : √2 ≤ (2 : ℝ) := Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)
  exact (pow_le_pow_right₀ h1 h).trans (pow_le_pow_left₀ (by linarith) h2 N)

section fixed
variable {n d : ℕ} (q : ℕ → Query (Fin n) (Fin d)) (N : ℕ)

/-- Lengths of the shifts. -/
lemma bad_len {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    noise (Fin n) (Fin d) {ξ | ¬ ∀ k < N, lft q ξ k ≠ 0 → |len q ξ k - √d| ≤ τ * √d} ≤
      ENNReal.ofReal (3 * 4 ^ N *
        Real.exp (-(min (min (rate ((1 + τ) ^ 2)) (rate (1 - τ))) (τ * (1 - τ) / 4) * d))) := by
  set c := min (min (rate ((1 + τ) ^ 2)) (rate (1 - τ))) (τ * (1 - τ) / 4)
  have hs : 1 < (1 + τ) ^ 2 := by nlinarith
  let U : ℕ → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := fun k =>
    {ξ | (1 + τ) ^ 2 * Fintype.card (Fin d) ≤ (ξ k).1 ⬝ᵥ (ξ k).1} ∪
      ({ξ | (ξ k).1 ⬝ᵥ (ξ k).1 ≤ (1 - τ) * Fintype.card (Fin d)} ∪
        {ξ | τ * (1 - τ) * d ≤ ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2})
  have hsub : {ξ | ¬ ∀ k < N, lft q ξ k ≠ 0 → |len q ξ k - √d| ≤ τ * √d} ⊆
      ⋃ k ∈ Finset.range N, U k := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq] at hξ
    push Not at hξ
    obtain ⟨k, hk, hl, hbad⟩ := hξ
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) ?_
    have h2 := len_sq q ξ k hl
    have h3 : 0 ≤ ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hd0 := Real.sqrt_nonneg (d : ℝ)
    have hln := len_nonneg q ξ k
    simp only [U, Set.mem_union, Set.mem_ofPred_eq, Fintype.card_fin]
    by_contra hcon
    push Not at hcon
    obtain ⟨g1, g2, g3⟩ := hcon
    refine absurd hbad (not_lt.2 (abs_le.2 ⟨?_, ?_⟩))
    · have : (1 - τ) * √d ≤ len q ξ k := by
        refine le_of_sq_le_sq ?_ hln
        rw [mul_pow, hd, h2]; nlinarith
      linarith
    · have : len q ξ k ≤ (1 + τ) * √d := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, hd, h2]; linarith
      linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hU : ∀ k ∈ Finset.range N, noise (Fin n) (Fin d) (U k) ≤
      ENNReal.ofReal (3 * 2 ^ N * Real.exp (-(c * d))) := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have b1 := row_tail_upper (ι := Fin n) (κ := Fin d) k hs
    have b2 := row_tail_lower (ι := Fin n) (κ := Fin d) k (show 0 < 1 - τ by linarith)
      (by linarith)
    have b3 := inside_tail (ι := Fin n) (κ := Fin d) (fun l ξ => rgt q ξ l)
      (fun l => measurable_rgt q l) k
      (fun l hl ξ ζ h => rgt_congr q fun m hm => h m (hm.trans_lt hl))
      (fun ξ => frame_rgt q ξ) (τ * (1 - τ) * d)
    rw [Fintype.card_fin] at b1 b2
    have p2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have hE := Real.exp_pos (-(c * d))
    have e1 : Real.exp (-(d * rate ((1 + τ) ^ 2))) ≤ 2 ^ N * Real.exp (-(c * d)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left hE.le p2)
      have : c ≤ rate ((1 + τ) ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
      nlinarith
    have e2 : Real.exp (-(d * rate (1 - τ))) ≤ 2 ^ N * Real.exp (-(c * d)) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (le_mul_of_one_le_left hE.le p2)
      have : c ≤ rate (1 - τ) := (min_le_left _ _).trans (min_le_right _ _)
      nlinarith
    have e3 : √2 ^ k * Real.exp (-(τ * (1 - τ) * d / 4)) ≤ 2 ^ N * Real.exp (-(c * d)) := by
      refine mul_le_mul (sqrt_two_pow_le hk.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity)
      have : c ≤ τ * (1 - τ) / 4 := min_le_right _ _
      nlinarith
    calc noise (Fin n) (Fin d) (U k) ≤ _ + (_ + _) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (2 ^ N * Real.exp (-(c * d))) +
          (ENNReal.ofReal (2 ^ N * Real.exp (-(c * d))) +
            ENNReal.ofReal (2 ^ N * Real.exp (-(c * d)))) := by
          refine add_le_add ?_ (add_le_add ?_ ?_)
          · exact (by simpa using b1 : _ ≤ _).trans (ENNReal.ofReal_le_ofReal e1)
          · exact (by simpa using b2 : _ ≤ _).trans (ENNReal.ofReal_le_ofReal e2)
          · exact b3.trans (ENNReal.ofReal_le_ofReal e3)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hU).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  have h5 : (N : ℝ) ≤ 2 ^ N := by linarith [nat_le_two_pow N]
  have h6 : (0 : ℝ) ≤ 3 * 2 ^ N * Real.exp (-(c * d)) := by positivity
  calc (N : ℝ) * (3 * 2 ^ N * Real.exp (-(c * d))) ≤ 2 ^ N * (3 * 2 ^ N * Real.exp (-(c * d))) :=
        mul_le_mul_of_nonneg_right h5 h6
    _ = _ := by rw [h4]; ring

/-- Combinations of Gaussian columns. -/
lemma bad_col {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    noise (Fin n) (Fin d) {ξ | ¬ ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ
      (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤ (1 + τ) * n * ∑ k ∈ Finset.range N, a k ^ 2} ≤
      ENNReal.ofReal ((1 + 16 / τ) ^ N * Real.exp (-(n * rate (1 + τ / 2)))) := by
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_mesh N zero_le_one (show 0 < τ / 8 by positivity)
  have hsub : {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ a : ℕ → ℝ,
      (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤
        (1 + τ) * n * ∑ k ∈ Finset.range N, a k ^ 2} ⊆
      ⋃ a ∈ F, {ξ | (1 + τ / 2) * Fintype.card (Fin n) ≤
        (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ ∑ k ∈ Finset.range N, a k • (ξ k).2} := by
    intro ξ hξ
    by_contra hcon
    apply hξ
    intro a
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le, Fintype.card_fin] at hcon
    have hM : √((1 + τ / 2) * n) ^ 2 = (1 + τ / 2) * n := Real.sq_sqrt (by positivity)
    have h2 := comb_mesh (fun k => (ξ k).2) N (F := F) (θ := τ / 8) (M := √((1 + τ / 2) * n))
      (by positivity) (by linarith) (Real.sqrt_nonneg _) (by simpa using hF3)
      (fun c hc => by rw [hM]; exact (hcon c hc).le) a
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [div_pow, hM, div_le_iff₀ (by nlinarith)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : 1 + τ / 2 ≤ (1 + τ) * (1 - τ / 8) ^ 2 := by nlinarith [mul_pos h0 h0]
    nlinarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a ha => column_tail (Finset.range N) a (by simpa using hF1 a ha)
      (show 1 < 1 + τ / 2 by linarith)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Fintype.card_fin]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hF2.trans (le_of_eq ?_))
    (Real.exp_pos _).le)
  congr 2; field_simp; norm_num

/-- Combinations of the projections removed from the Gaussian columns. -/
lemma bad_stair {τ : ℝ} (h0 : 0 < τ) :
    noise (Fin n) (Fin d) {ξ | ¬ ∀ a : ℕ → ℝ, stair (lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ
      stair (lft q ξ) (fun k => (ξ k).2) N a ≤ τ * n * ∑ k ∈ Finset.range N, a k ^ 2} ≤
      ENNReal.ofReal (10 ^ N * Real.exp (-(τ / 16 * n))) := by
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_mesh N zero_le_one (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsub : {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) | ¬ ∀ a : ℕ → ℝ,
      stair (lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ stair (lft q ξ) (fun k => (ξ k).2) N a ≤
        τ * n * ∑ k ∈ Finset.range N, a k ^ 2} ⊆
      ⋃ a ∈ F, {ξ | τ * n / 4 ≤ stair (fun k => lft q ξ k) (fun k => (ξ k).2) N a ⬝ᵥ
        stair (fun k => lft q ξ k) (fun k => (ξ k).2) N a} := by
    intro ξ hξ
    by_contra hcon
    apply hξ
    intro a
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hcon
    have hM : √(τ * n / 4) ^ 2 = τ * n / 4 := Real.sq_sqrt (by positivity)
    have h2 := comb_mesh (fun k => ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) • lft q ξ l)
      N (F := F) (θ := 1 / 2) (M := √(τ * n / 4))
      (by norm_num) (by norm_num) (Real.sqrt_nonneg _) (by simpa using hF3)
      (fun c hc => by rw [hM]; exact (hcon c hc).le) a
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [div_pow, hM]
    apply le_of_eq; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a ha => stair_tail (fun k ξ => lft q ξ k) (fun k => measurable_lft q k)
      (fun k ξ ζ h => lft_congr q h) (fun ξ => frame_lft q ξ) N a (by simpa using hF1 a ha)
      (τ * n / 4)).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : (F.card : ℝ) ≤ 5 ^ N := hF2.trans (by norm_num)
  calc (F.card : ℝ) * (√2 ^ N * Real.exp (-(τ * n / 4 / 4))) ≤
        5 ^ N * (2 ^ N * Real.exp (-(τ * n / 4 / 4))) := by
        gcongr
        exact Real.sqrt_le_left (by norm_num) |>.2 (by norm_num)
    _ = 10 ^ N * Real.exp (-(τ / 16 * n)) := by
        rw [← mul_assoc, ← mul_pow]; norm_num; ring_nf

end fixed

end Access.Exposure

#print axioms Access.Exposure.bad_len
#print axioms Access.Exposure.bad_col
#print axioms Access.Exposure.bad_stair
