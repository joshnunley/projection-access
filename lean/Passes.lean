import Block

/-! A good transcript passes all finite tests on its row law. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

open Exposure

variable {n d r J N : ℕ}

/-- Gaussian increments of one row, one for each block of requests. -/
noncomputable def gains (J : ℕ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (b : ℕ → Fin r → ℝ)
    (p : ℕ → ℕ) (i : Fin n) : Fin J → Fin r → ℝ :=
  fun j => ∑ k ∈ Finset.Ico (p j) (p (j + 1)), (ξ k).2 i • b k

/-- Shifts of one row, one for each block of requests. -/
noncomputable def shifts (J : ℕ) (q : ℕ → Query (Fin n) (Fin d))
    (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (b : ℕ → Fin r → ℝ) (s : ℕ → ℕ) (i : Fin n) :
    Fin J → Fin r → ℝ :=
  fun j => ∑ k ∈ Finset.Ico (s j) (s (j + 1)), (√n * lft q ξ k i) • b k

/-- The law of the increments and shifts of a uniformly chosen row. -/
noncomputable def cells (J : ℕ) (q : ℕ → Query (Fin n) (Fin d))
    (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (b : ℕ → Fin r → ℝ) (p s : ℕ → ℕ) :
    Measure (Rows r J) :=
  (unif n).map fun i => (gains J ξ b p i, shifts J q ξ b s i)

lemma integral_rows {V : Type*} [MeasurableSpace V] (f : Fin n → V) {F : V → ℝ}
    (hF : Measurable F) : ∫ x, F x ∂((unif n).map f) = (n : ℝ)⁻¹ * ∑ i, F (f i) := by
  rw [integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable, integral_unif]

lemma sum_sq_lin {ι : Type*} [Fintype ι] (K : Finset ℕ) (a : ℕ → ℝ) (f : ℕ → ι → ℝ) :
    ∑ i, (∑ k ∈ K, a k * f k i) ^ 2 = (∑ k ∈ K, a k • f k) ⬝ᵥ (∑ k ∈ K, a k • f k) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]

/-- Combinations of the Gaussian columns over any set of requests. -/
lemma Good.lin {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)}
    (h : Good q N τ ξ) {K : Finset ℕ} (hK : K ⊆ Finset.range N) (a : ℕ → ℝ) :
    ∑ i, (∑ k ∈ K, a k * (ξ k).2 i) ^ 2 ≤ (1 + τ) * n * ∑ k ∈ K, a k ^ 2 := by
  classical
  have h1 := h.col fun k => if k ∈ K then a k else 0
  rw [← sum_sq_lin, Fintype.card_fin] at h1
  have e1 : ∀ F : ℕ → ℝ, ∑ k ∈ Finset.range N, (if k ∈ K then F k else 0) = ∑ k ∈ K, F k := by
    intro F
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hK h, h⟩⟩
  simp only [ite_mul, zero_mul, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, e1] at h1
  exact h1

lemma lft_lin (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
    (K : Finset ℕ) (a : ℕ → ℝ) :
    ∑ i, (∑ k ∈ K, a k * lft q ξ k i) ^ 2 ≤ ∑ k ∈ K, a k ^ 2 := by
  rw [sum_sq_lin]
  exact (frame_lft q ξ).sq_sum_le K a

lemma dot_smul_sum (K : Finset ℕ) (f : ℕ → ℝ) (b : ℕ → Fin r → ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ ∑ k ∈ K, f k • b k = ∑ k ∈ K, (a ⬝ᵥ b k) * f k := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]

lemma len_smul_sum (K : Finset ℕ) (f : ℕ → ℝ) (b : ℕ → Fin r → ℝ) :
    (∑ k ∈ K, f k • b k) ⬝ᵥ (∑ k ∈ K, f k • b k) = ∑ l, (∑ k ∈ K, b k l * f k) ^ 2 := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, mul_comm (b _ _)]

lemma rows_norm_sq (x : Rows r J) : ‖x‖ ^ 2 ≤ ∑ j, x.1 j ⬝ᵥ x.1 j + ∑ j, x.2 j ⬝ᵥ x.2 j := by
  have h0 : ∀ y : Fin J → Fin r → ℝ, 0 ≤ ∑ j, y j ⬝ᵥ y j := fun y =>
    Finset.sum_nonneg fun j _ => dot_nonneg' _
  have h1 : ∀ y : Fin J → Fin r → ℝ, ‖y‖ ^ 2 ≤ ∑ j, y j ⬝ᵥ y j := by
    intro y
    rw [← Real.sqrt_le_sqrt_iff (h0 y), Real.sqrt_sq (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have h2 : y j l ^ 2 ≤ y j ⬝ᵥ y j := by
      rw [sq]
      exact Finset.single_le_sum (f := fun l => y j l * y j l)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ l)
    exact h2.trans (Finset.single_le_sum (f := fun j => y j ⬝ᵥ y j)
      (fun j _ => dot_nonneg' _) (Finset.mem_univ j))
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [Prod.norm_def, max_eq_right h]
    linarith [h1 x.2, h0 x.1]
  · rw [Prod.norm_def, max_eq_left h]
    linarith [h1 x.1, h0 x.2]

section pass
variable {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)}
  {b : ℕ → Fin r → ℝ} {p s : ℕ → ℕ}

lemma ico_sub (hm : Monotone p) (hJ : p J = N) {j : ℕ} (hj : j < J) :
    Finset.Ico (p j) (p (j + 1)) ⊆ Finset.range N := by
  intro k hk
  rw [Finset.mem_Ico] at hk
  have := hm (Nat.succ_le_of_lt hj)
  simp only [Nat.succ_eq_add_one] at this
  exact Finset.mem_range.2 (by omega)

/-- The mean square size of the increments and shifts. -/
lemma cells_bound (hn : 0 < n) (h1 : τ ≤ 1) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N) :
    ∫ x, ‖x‖ ^ 2 ∂(cells J q ξ b p s) ≤ 3 * r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htot : ∀ {c : ℕ → ℕ}, Monotone c → c 0 = 0 → c J = N →
      ∑ j : Fin J, ∑ l : Fin r, ∑ k ∈ Finset.Ico (c j) (c (j + 1)), b k l ^ 2 = r := by
    intro c hc c0 cJ
    rw [Finset.sum_comm]
    simp only [blocks_all hc c0, cJ, gram_entry hb]
    simp
  have g1 : ∑ i, ∑ j, gains J ξ b p i j ⬝ᵥ gains J ξ b p i j ≤ 2 * n * r := by
    calc ∑ i, ∑ j, gains J ξ b p i j ⬝ᵥ gains J ξ b p i j =
          ∑ j : Fin J, ∑ l : Fin r, ∑ i,
            (∑ k ∈ Finset.Ico (p j) (p (j + 1)), b k l * (ξ k).2 i) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => len_smul_sum _ _ _
      _ ≤ ∑ j : Fin J, ∑ l : Fin r, 2 * n * ∑ k ∈ Finset.Ico (p j) (p (j + 1)), b k l ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
          refine (Good.lin hG (ico_sub hp hpJ j.2) fun k => b k l).trans ?_
          have : 0 ≤ ∑ k ∈ Finset.Ico (p j) (p (j + 1)), b k l ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          gcongr
          linarith
      _ = _ := by
          simp only [← Finset.mul_sum]
          rw [htot hp hp0 hpJ]
  have g2 : ∑ i, ∑ j, shifts J q ξ b s i j ⬝ᵥ shifts J q ξ b s i j ≤ n * r := by
    calc ∑ i, ∑ j, shifts J q ξ b s i j ⬝ᵥ shifts J q ξ b s i j =
          ∑ j : Fin J, ∑ l : Fin r, ∑ i,
            n * (∑ k ∈ Finset.Ico (s j) (s (j + 1)), b k l * lft q ξ k i) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (len_smul_sum _ _ _).trans ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          have e : ∑ k ∈ Finset.Ico (s j) (s (j + 1)), b k l * (√n * lft q ξ k i) =
              √n * ∑ k ∈ Finset.Ico (s j) (s (j + 1)), b k l * lft q ξ k i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [e, mul_pow, Real.sq_sqrt hn'.le]
      _ ≤ ∑ j : Fin J, ∑ l : Fin r, n * ∑ k ∈ Finset.Ico (s j) (s (j + 1)), b k l ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (lft_lin q ξ _ fun k => b k l) hn'.le
      _ = _ := by
          simp only [← Finset.mul_sum]
          rw [htot hs hs0 hsJ]
  rw [cells, integral_rows _ (by fun_prop)]
  have g3 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    rows_norm_sq ((gains J ξ b p i, shifts J q ξ b s i) : Rows r J))
  rw [Finset.sum_add_distrib] at g3
  rw [inv_mul_le_iff₀ hn']
  refine g3.trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  ring

/-- The empirical tests of the row law. -/
lemma cells_test (hn : 0 < n) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N)
    (hK : ∀ j < J, Known q (p j) (s (j + 1))) (j : Fin J) (a t : Fin J → Fin r → ℝ)
    (v : Fin r → ℝ) {θ : ℝ} (hθ : θ = 0 ∨ θ = -(Real.pi / 2))
    (ha : ∑ i, a i ⬝ᵥ a i + v ⬝ᵥ v ≤ τ⁻¹) (ht : ∑ i, t i ⬝ᵥ t i ≤ τ⁻¹) :
    |∫ x, Real.cos (θ + (probe j a t x + x.1 j ⬝ᵥ v)) ∂(cells J q ξ b p s) -
      Real.exp (-(v ⬝ᵥ (∑ k ∈ Finset.range (p (j + 1)), vecMulVec (b k) (b k) -
        ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k)) *ᵥ v) / 2) *
        ∫ x, Real.cos (θ + probe j a t x) ∂(cells J q ξ b p s)| ≤ τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- coefficients
  let a' : Fin J → Fin r → ℝ := fun i => if i.1 < j.1 then a i else if i = j then v else 0
  have ha' : ∑ i, a' i ⬝ᵥ a' i ≤ τ⁻¹ := by
    refine le_trans ?_ ha
    have e1 : ∀ i, a' i ⬝ᵥ a' i ≤ a i ⬝ᵥ a i + if i = j then v ⬝ᵥ v else 0 := by
      intro i
      by_cases h1 : i.1 < j.1
      · have h2 : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        have h3 : a' i = a i := if_pos h1
        rw [h3, if_neg h2, add_zero]
      · by_cases h2 : i = j
        · simp only [a', h2, lt_irrefl, if_false, if_true]
          linarith [dot_nonneg' (a j)]
        · simp only [a', h1, h2, if_false, dotProduct_zero, add_zero]
          exact dot_nonneg' _
    refine (Finset.sum_le_sum fun i _ => e1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp
  let A := coef p a' b
  let C := coef s t b
  have hA := (coef_sq hp hp0 hpJ hb a').trans ha'
  have hC := (coef_sq hs hs0 hsJ hb t).trans ht
  have hjN : p (j + 1) ≤ N := by rw [← hpJ]; exact hp j.2
  have hsN : s (j + 1) ≤ N := by rw [← hsJ]; exact hs j.2
  have hgap := hG.test (p j) (p (j + 1)) (s (j + 1)) (hp (Nat.le_succ _)) hjN hsN
    (hK j j.2) θ hθ A C hA hC
  have e0 : ∀ i, probe j a t (gains J ξ b p i, shifts J q ξ b s i) =
      ∑ k ∈ Finset.range (p j), A k * (ξ k).2 i +
        ∑ k ∈ Finset.range (s (j + 1)), C k * (√n * lft q ξ k i) := by
    intro i
    have e1 := dot_blocks hp hp0 a' b (fun k => (ξ k).2 i) j.2.le
    have e2 := dot_blocks hs hs0 t b (fun k => √n * lft q ξ k i) (j := j + 1) j.2
    rw [probe, ← e1, ← e2]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i' _ => ?_) rfl
    by_cases h1 : i'.1 < j.1
    · simp only [a', h1, if_true]; rfl
    · simp [cut, h1]
  have e3 : ∀ i, early q ξ (p j) (s (j + 1)) θ A C i =
      θ + probe j a t (gains J ξ b p i, shifts J q ξ b s i) := by
    intro i
    rw [early, e0, Fintype.card_fin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have hA2 : ∀ k ∈ Finset.Ico (p j) (p (j + 1)), A k = v ⬝ᵥ b k := by
    intro k hk
    have h2 : a' j = v := by simp [a']
    rw [← h2]
    exact coef_eq hp a' b hk
  have e4 : ∀ i, (∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k • (ξ k).2) i =
      gains J ξ b p i j ⬝ᵥ v := by
    intro i
    rw [dotProduct_comm, gains, dot_smul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [hA2 k hk]
  have e5 : v ⬝ᵥ (∑ k ∈ Finset.range (p (j + 1)), vecMulVec (b k) (b k) -
        ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k)) *ᵥ v =
      ∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k ^ 2 := by
    rw [← Finset.sum_Ico_eq_sub _ (hp (Nat.le_succ _)), quad_gram]
    exact Finset.sum_congr rfl fun k hk => by rw [hA2 k hk]
  have m1 : Measurable (probe j a t : Rows r J → ℝ) := (continuous_probe _ _ _).measurable
  have m2 : Measurable fun x : Rows r J => Real.cos (θ + (probe j a t x + x.1 j ⬝ᵥ v)) := by
    unfold dotProduct; fun_prop
  have m3 : Measurable fun x : Rows r J => Real.cos (θ + probe j a t x) := by fun_prop
  rw [cells, integral_rows _ m2, integral_rows _ m3, e5]
  have e6 : (n : ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) +
      gains J ξ b p i j ⬝ᵥ v)) -
      Real.exp (-(∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k ^ 2) / 2) *
        ((n : ℝ)⁻¹ * ∑ i, Real.cos (θ + probe j a t (gains J ξ b p i, shifts J q ξ b s i))) =
      (n : ℝ)⁻¹ * gap q ξ (p j) (p (j + 1)) (s (j + 1)) θ A C := by
    rw [gap, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    simp only [e3, e4, add_assoc]
    ring
  rw [e6, abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn', mul_comm]
  simpa using hgap

end pass

end Access

#print axioms Access.cells_test
