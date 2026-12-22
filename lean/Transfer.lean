import Passes

/-! A good transcript gives a row law with all finite properties, so its output lies near
the region whatever coefficients are chosen at the end. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

open Exposure

variable {n d r J N : ℕ}

section pass
variable {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)}
  {b : ℕ → Fin r → ℝ} {p s : ℕ → ℕ}

lemma cells_incr (hn : 0 < n) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p)
    (hp0 : p 0 = 0) (hpJ : p J = N) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂(cells J q ξ b p s) ≤ (1 + τ) * (a ⬝ᵥ a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : Measurable fun x : Rows r J => (a ⬝ᵥ incr x) ^ 2 := by unfold dotProduct; fun_prop
  rw [cells, integral_rows _ m1, inv_mul_le_iff₀ hn']
  have e1 : ∀ i, a ⬝ᵥ incr (gains J ξ b p i, shifts J q ξ b s i) =
      ∑ k ∈ Finset.range N, (a ⬝ᵥ b k) * (ξ k).2 i := by
    intro i
    rw [← dot_smul_sum, ← hpJ, ← blocks_all hp hp0]
    rfl
  simp only [e1]
  refine (Good.lin hG (Finset.Subset.refl _) fun k => a ⬝ᵥ b k).trans (le_of_eq ?_)
  rw [gram_full hb]; ring

/-- Second moments of the shifts over a set of requests. -/
lemma shift_sq (hn : 0 < n) (K : Finset ℕ) (a : Fin r → ℝ) :
    ∑ i, (a ⬝ᵥ ∑ k ∈ K, (√n * lft q ξ k i) • b k) ^ 2 ≤ n * ∑ k ∈ K, (a ⬝ᵥ b k) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ∀ i, (a ⬝ᵥ ∑ k ∈ K, (√n * lft q ξ k i) • b k) ^ 2 =
      n * (∑ k ∈ K, (a ⬝ᵥ b k) * lft q ξ k i) ^ 2 := by
    intro i
    rw [dot_smul_sum]
    have e : ∑ k ∈ K, (a ⬝ᵥ b k) * (√n * lft q ξ k i) =
        √n * ∑ k ∈ K, (a ⬝ᵥ b k) * lft q ξ k i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, mul_pow, Real.sq_sqrt hn'.le]
  simp only [e1]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (lft_lin q ξ K fun k => a ⬝ᵥ b k) hn'.le

lemma tail_sq (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) {M : ℕ} (hM : M ≤ N)
    (a : Fin r → ℝ) : ∑ k ∈ Finset.Ico M N, (a ⬝ᵥ b k) ^ 2 =
      a ⬝ᵥ (1 - ∑ k ∈ Finset.range M, vecMulVec (b k) (b k)) *ᵥ a := by
  rw [Finset.sum_Ico_eq_sub _ hM, gram_full hb, sub_mulVec, one_mulVec, dotProduct_sub, quad_gram]

lemma cells_disp (hn : 0 < n) (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1)
    (hp : Monotone p) (hs : Monotone s) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N)
    (hJ : 0 < J) {c : ℝ} (hc : c = 0 ∨ c = 1 ∧ ∀ k < p 1, lft q ξ k = 0) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂(cells J q ξ b p s) ≤
      a ⬝ᵥ (1 - c • ∑ k ∈ Finset.range (p 1), vecMulVec (b k) (b k)) *ᵥ a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : Measurable fun x : Rows r J => (a ⬝ᵥ disp x) ^ 2 := by unfold dotProduct; fun_prop
  rw [cells, integral_rows _ m1, inv_mul_le_iff₀ hn']
  have e1 : ∀ i, disp (gains J ξ b p i, shifts J q ξ b s i) =
      ∑ k ∈ Finset.range N, (√n * lft q ξ k i) • b k := by
    intro i
    rw [← hsJ, ← blocks_all hs hs0]
    rfl
  simp only [e1]
  rcases hc with rfl | ⟨rfl, hl⟩
  · refine (shift_sq hn _ a).trans (le_of_eq ?_)
    rw [gram_full hb, zero_smul, sub_zero, one_mulVec]
  · have hN : p 1 ≤ N := by rw [← hpJ]; exact hp hJ
    have e2 : ∀ i, ∑ k ∈ Finset.range N, (√n * lft q ξ k i) • b k =
        ∑ k ∈ Finset.Ico (p 1) N, (√n * lft q ξ k i) • b k := by
      intro i
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hN]
      rw [Finset.sum_eq_zero (s := Finset.Ico 0 (p 1)), zero_add]
      intro k hk
      rw [hl k (Finset.mem_Ico.1 hk).2]
      simp
    simp only [e2]
    rw [one_smul, ← tail_sq hb hN]
    exact shift_sq hn _ a

lemma cells_late (hn : 0 < n) (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1)
    (hp : Monotone p) (hs : Monotone s) (hpJ : p J = N) (hsJ : s J = N) {e : ℝ} {i : ℕ}
    (hi : i < J) (hmass : ∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), b k ⬝ᵥ b k ≤ e)
    (a : Fin r → ℝ) :
    ∫ x : Rows r J, (a ⬝ᵥ ∑ j : Fin J, if i < j.1 then x.2 j else 0) ^ 2
        ∂(cells J q ξ b p s) ≤
      a ⬝ᵥ (1 - ∑ k ∈ Finset.range (p (i + 1)), vecMulVec (b k) (b k)) *ᵥ a + e * (a ⬝ᵥ a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 : Measurable fun x : Rows r J =>
      (a ⬝ᵥ ∑ j : Fin J, if i < j.1 then x.2 j else 0) ^ 2 := by
    have h : Measurable fun x : Rows r J => ∑ j : Fin J, if i < j.1 then x.2 j else 0 := by
      refine Finset.measurable_sum _ fun j _ => ?_
      split_ifs <;> fun_prop
    have h2 : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
    exact h2.comp h
  have hN : p (i + 1) ≤ N := by rw [← hpJ]; exact hp hi
  have hN' : s (i + 1) ≤ N := by rw [← hsJ]; exact hs hi
  rw [cells, integral_rows _ m1, inv_mul_le_iff₀ hn']
  have e1 : ∀ l : Fin n, ∑ j : Fin J, (if i < j.1 then shifts J q ξ b s l j else 0) =
      ∑ k ∈ Finset.Ico (s (i + 1)) N, (√n * lft q ξ k l) • b k := by
    intro l
    rw [← hsJ, ← blocks_gt hs _ hi]
    rfl
  simp only [e1]
  refine (shift_sq hn _ a).trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
  rw [← tail_sq hb hN]
  have h1 : ∑ k ∈ Finset.Ico (s (i + 1)) N, (a ⬝ᵥ b k) ^ 2 ≤
      ∑ k ∈ Finset.Ico (p (i + 1)) N ∪ Finset.Ico (s (i + 1)) (p (i + 1)), (a ⬝ᵥ b k) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    simp only [Finset.mem_union, Finset.mem_Ico] at hk ⊢
    omega
  have h2 : Disjoint (Finset.Ico (p (i + 1)) N) (Finset.Ico (s (i + 1)) (p (i + 1))) := by
    rw [Finset.disjoint_left]
    intro k h3 h4
    simp only [Finset.mem_Ico] at h3 h4
    omega
  rw [Finset.sum_union h2] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  calc ∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), (a ⬝ᵥ b k) ^ 2 ≤
        ∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), (a ⬝ᵥ a) * (b k ⬝ᵥ b k) :=
        Finset.sum_le_sum fun k _ => dot_sq_le a (b k)
    _ = (∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), b k ⬝ᵥ b k) * (a ⬝ᵥ a) := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (dot_nonneg' a)

/-- The constant in the error of the output. -/
noncomputable def slackConst (r : ℕ) (u : ℝ) : ℝ := 2 * r * ((|u| + 2) ^ 2 + 1) + 3 * r + 1

lemma cells_near_out (hn : 0 < n) (h0 : 0 < τ) (h1 : τ ≤ 1) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N) {u : ℝ}
    (hu : |√(d / n) - u| ≤ τ) (hz : ∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k)
    {Y : Matrix (Fin n) (Fin r) ℝ}
    (hY : ∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k) :
    W2 (rowLaw Y) ((cells J q ξ b p s).map (out u)) ≤
      ENNReal.ofReal (slackConst r u * √τ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := unif_prob hn
  have hs1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hc0 : 0 < slackConst r u := by unfold slackConst; positivity
  -- error of the shift lengths
  have hlen : ∀ k < N, lft q ξ k ≠ 0 → |len q ξ k - u * √n| ≤ τ * (|u| + 2) * √n := by
    intro k hk hl
    have k1 := hG.len k hk hl
    rw [Fintype.card_fin] at k1
    have k2 : √(d : ℝ) = √(d / n) * √n := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
    have k3 : √(d / n : ℝ) ≤ |u| + 1 := by
      have := (abs_le.1 hu).2
      linarith [le_abs_self u]
    have k4 : |√(d : ℝ) - u * √n| ≤ τ * √n := by
      rw [k2, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)
    have k5 : τ * √(d : ℝ) ≤ τ * ((|u| + 1) * √n) := by
      rw [k2]; gcongr
    calc |len q ξ k - u * √n| = |(len q ξ k - √d) + (√d - u * √n)| := by congr 1; ring
      _ ≤ τ * ((|u| + 1) * √n) + τ * √n := (abs_add_le _ _).trans (add_le_add (k1.trans k5) k4)
      _ = _ := by ring
  -- the error of one row
  have herr : ∀ i, Y i - out u (gains J ξ b p i, shifts J q ξ b s i) =
      ∑ k ∈ Finset.range N, ((len q ξ k - u * √n) * lft q ξ k i -
        ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) * lft q ξ l i) • b k := by
    intro i
    have e1 : out u (gains J ξ b p i, shifts J q ξ b s i) =
        ∑ k ∈ Finset.range N, ((ξ k).2 i + u * (√n * lft q ξ k i)) • b k := by
      have e2 : incr (gains J ξ b p i, shifts J q ξ b s i) =
          ∑ k ∈ Finset.range N, (ξ k).2 i • b k := by
        rw [← hpJ, ← blocks_all hp hp0]; rfl
      have e3 : disp (gains J ξ b p i, shifts J q ξ b s i) =
          ∑ k ∈ Finset.range N, (√n * lft q ξ k i) • b k := by
        rw [← hsJ, ← blocks_all hs hs0]; rfl
      rw [out, e2, e3, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← add_smul]
    rw [hY, e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e4 : img q ξ k i • b k = (len q ξ k * lft q ξ k i + ((ξ k).2 i -
        ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) * lft q ξ l i)) • b k := by
      conv_rhs => rw [← hz k (Finset.mem_range.1 hk), smul_smul]
      rw [img_eq]
      congr 1
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      ring
    rw [e4, ← sub_smul]
    congr 1; ring
  have hsum : ∑ i, (Y i - out u (gains J ξ b p i, shifts J q ξ b s i)) ⬝ᵥ
      (Y i - out u (gains J ξ b p i, shifts J q ξ b s i)) ≤
        n * (2 * r * ((|u| + 2) ^ 2 + 1) * τ) := by
    have e1 : ∀ i, (Y i - out u (gains J ξ b p i, shifts J q ξ b s i)) ⬝ᵥ
        (Y i - out u (gains J ξ b p i, shifts J q ξ b s i)) =
        ∑ l, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i -
          stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 := by
      intro i
      rw [herr, len_smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      rw [stair]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ l : Fin r, ∑ i, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) *
        lft q ξ k i - stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 ≤
        n * (2 * ((|u| + 2) ^ 2 + 1) * τ) := by
      intro l
      have f1 : ∑ i, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i) ^ 2 ≤
          τ * (|u| + 2) ^ 2 * n := by
        have f2 : ∀ i, ∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i =
            ∑ k ∈ Finset.range N,
              (if lft q ξ k = 0 then 0 else b k l * (len q ξ k - u * √n)) * lft q ξ k i := by
          intro i
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · simp [h]
          · rfl
        simp only [f2]
        refine (lft_lin q ξ _ _).trans ?_
        calc ∑ k ∈ Finset.range N,
              (if lft q ξ k = 0 then 0 else b k l * (len q ξ k - u * √n)) ^ 2 ≤
              ∑ k ∈ Finset.range N, b k l ^ 2 * (τ * (|u| + 2) * √n) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              split_ifs with h
              · rw [zero_pow two_ne_zero]; positivity
              · rw [mul_pow]
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                exact sq_le_sq' (abs_le.1 (hlen k (Finset.mem_range.1 hk) h)).1
                  (abs_le.1 (hlen k (Finset.mem_range.1 hk) h)).2
          _ = τ * τ * (|u| + 2) ^ 2 * n := by
              rw [← Finset.sum_mul, gram_entry hb, mul_pow, mul_pow, hs1]; ring
          _ ≤ τ * 1 * (|u| + 2) ^ 2 * n := by gcongr
          _ = _ := by ring
      have f3 : ∑ i, (stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 ≤ τ * n := by
        have f4 := hG.stair fun k => b k l
        rw [gram_entry hb, mul_one, Fintype.card_fin] at f4
        simpa [dotProduct, sq] using f4
      calc _ ≤ ∑ i, (2 * (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) *
              lft q ξ k i) ^ 2 +
              2 * (stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            nlinarith [sq_nonneg (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) *
              lft q ξ k i + stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i)]
        _ ≤ 2 * (τ * (|u| + 2) ^ 2 * n) + 2 * (τ * n) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun l _ => e2 l).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [cells, Measure.map_map (by fun_prop) (measurable_of_countable _), rowLaw]
  refine W2_map_le (measurable_of_countable _) (measurable_of_countable _) (by positivity) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite
    (Filter.Eventually.of_forall fun i => dot_nonneg' _), integral_unif]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hn']
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hn'.le)
  rw [mul_pow, Real.sq_sqrt h0.le]
  refine mul_le_mul_of_nonneg_right ?_ h0.le
  have h2 : 2 * r * ((|u| + 2) ^ 2 + 1) ≤ slackConst r u := by
    unfold slackConst; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have h3 : 1 ≤ slackConst r u := by
    unfold slackConst
    have : (0 : ℝ) ≤ 2 * r * ((|u| + 2) ^ 2 + 1) + 3 * r := by positivity
    linarith
  nlinarith

end pass

/-- A good transcript satisfies the finite conditions on row laws. -/
theorem good_cell {m : ℕ} {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ}
    {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {b : ℕ → Fin r → ℝ} {p s : ℕ → ℕ} {c e u : ℝ}
    (hn : 0 < n) (h0 : 0 < τ) (h1 : τ ≤ 1) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p (m + 1) = N) (hsJ : s (m + 1) = N)
    (hK : ∀ j < m + 1, Known q (p j) (s (j + 1)))
    (hmass : ∀ i < m, ∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), b k ⬝ᵥ b k ≤ e)
    (hc : c = 0 ∨ c = 1 ∧ ∀ k < p 1, lft q ξ k = 0)
    (hu : |√(d / n) - u| ≤ τ) (hz : ∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k)
    {Y : Matrix (Fin n) (Fin r) ℝ}
    (hY : ∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k) :
    Cell r m c e u (slackConst r u) τ (cells (m + 1) q ξ b p s) (rowLaw Y)
      fun j => ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k) := by
  have hP := unif_prob hn
  refine ⟨?_, gram_schedule hp hp0 hpJ hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  · rw [cells, memLp_map_measure_iff (by fun_prop) (measurable_of_countable _).aemeasurable]
    exact MemLp.of_discrete
  · refine (cells_bound hn h1 hG hb hp hs hp0 hs0 hpJ hsJ).trans ?_
    unfold slackConst
    have : (0 : ℝ) ≤ 2 * r * ((|u| + 2) ^ 2 + 1) := by positivity
    linarith
  · exact fun j a t v θ hθ ha ht =>
      cells_test hn hG hb hp hs hp0 hs0 hpJ hsJ hK j a t v hθ ha ht
  · exact cells_incr hn hG hb hp hp0 hpJ
  · exact cells_disp hn hb hp hs hs0 hpJ hsJ (Nat.succ_pos m) hc
  · exact fun i hi => cells_late hn hb hp hs hpJ hsJ (by omega) (hmass i hi)
  · exact cells_near_out hn h0 h1 hG hb hp hs hp0 hs0 hpJ hsJ hu hz hY

end Access

#print axioms Access.good_cell
