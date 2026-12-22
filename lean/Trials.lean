import Event

/-! The empirical characteristic function of the transcript, uniformly in the coefficients
and in the choice of a group of requests. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Exposure

lemma comb_restrict {ι : Type*} (w : ℕ → ι → ℝ) (K : Finset ℕ) {N : ℕ}
    (hK : K ⊆ Finset.range N) (a : ℕ → ℝ) :
    ∑ k ∈ K, a k • w k = ∑ k ∈ Finset.range N, (if k ∈ K then a k else 0) • w k := by
  rw [← Finset.sum_subset hK fun k _ hk => by simp [hk]]
  exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]

lemma sq_restrict (K : Finset ℕ) {N : ℕ} (a : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, (if k ∈ K then a k else 0) ^ 2 ≤ ∑ k ∈ Finset.range N, a k ^ 2 := by
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (a k)

lemma sum_abs_sq_sub {N : ℕ} {a b : ℕ → ℝ} {R e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) (K : Finset ℕ)
    (hK : K ⊆ Finset.range N)
    (ha : ∑ k ∈ Finset.range N, a k ^ 2 ≤ R ^ 2) (hb : ∑ k ∈ Finset.range N, b k ^ 2 ≤ R ^ 2)
    (h : ∑ k ∈ Finset.range N, (a k - b k) ^ 2 ≤ e ^ 2) :
    |∑ k ∈ K, a k ^ 2 - ∑ k ∈ K, b k ^ 2| ≤ 2 * R * e := by
  have h1 : ∑ k ∈ K, a k ^ 2 - ∑ k ∈ K, b k ^ 2 = ∑ k ∈ K, (a k - b k) * (a k + b k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq K (fun k => a k - b k) fun k => a k + b k
  have h3 : ∑ k ∈ K, (a k - b k) ^ 2 ≤ e ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _).trans h
  have h4 : ∑ k ∈ K, (a k + b k) ^ 2 ≤ (2 * R) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _).trans ?_
    calc ∑ k ∈ Finset.range N, (a k + b k) ^ 2 ≤ ∑ k ∈ Finset.range N, (2 * a k ^ 2 + 2 * b k ^ 2) :=
          Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (a k - b k)]
      _ = 2 * ∑ k ∈ Finset.range N, a k ^ 2 + 2 * ∑ k ∈ Finset.range N, b k ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by nlinarith
  rw [h1]
  refine abs_le_of_sq_le_sq (h2.trans ?_) (by positivity)
  calc _ ≤ e ^ 2 * (2 * R) ^ 2 := mul_le_mul h3 h4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)
    _ = _ := by ring

variable {n d : ℕ} (q : ℕ → Query (Fin n) (Fin d)) (N : ℕ)

/-- Changing the coefficients a little changes the test a little. -/
lemma gap_lip {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)}
    (hcol : ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ
      (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤ 2 * n * ∑ k ∈ Finset.range N, a k ^ 2)
    {p m s : ℕ} (hp : p ≤ m) (hm : m ≤ N) (hs : s ≤ N) (θ : ℝ) {a a' c c' : ℕ → ℝ} {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e)
    (ha : ∑ k ∈ Finset.range N, a k ^ 2 ≤ R ^ 2) (ha' : ∑ k ∈ Finset.range N, a' k ^ 2 ≤ R ^ 2)
    (h : ∑ k ∈ Finset.range N, (a k - a' k) ^ 2 ≤ e ^ 2)
    (hc : ∑ k ∈ Finset.range N, (c k - c' k) ^ 2 ≤ e ^ 2) :
    |gap q ξ p m s θ a c - gap q ξ p m s θ a' c'| ≤ (8 + R) * e * n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- sums of Gaussian columns over a subset
  have hG : ∀ K ⊆ Finset.range N, ∑ i, |(∑ k ∈ K, a k • (ξ k).2) i -
      (∑ k ∈ K, a' k • (ξ k).2) i| ≤ n * (2 * e) := by
    intro K hK
    have h1 := sum_abs_le (∑ k ∈ K, (a k - a' k) • (ξ k).2) (e := 2 * e) (by positivity) (by
      rw [comb_restrict (fun k => (ξ k).2) K hK, Fintype.card_fin]
      refine (hcol _).trans ?_
      have h2 := (sq_restrict (N := N) K fun k => a k - a' k).trans h
      nlinarith [sq_nonneg e])
    rw [Fintype.card_fin] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  have hS : ∑ i, |√n * (∑ k ∈ Finset.range s, c k • lft q ξ k) i -
      √n * (∑ k ∈ Finset.range s, c' k • lft q ξ k) i| ≤ n * e := by
    have h1 := sum_abs_le (√n • ∑ k ∈ Finset.range s, (c k - c' k) • lft q ξ k) (e := e) he (by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.mul_self_sqrt hn, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (((frame_lft q ξ).sq_sum_le _ _).trans ?_) hn
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
        fun _ _ _ => sq_nonneg _).trans hc)
    rw [Fintype.card_fin] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    ring
  have hE : ∑ i, |early q ξ p s θ a c i - early q ξ p s θ a' c' i| ≤ n * (3 * e) := by
    calc _ ≤ ∑ i, (|(∑ k ∈ Finset.range p, a k • (ξ k).2) i -
          (∑ k ∈ Finset.range p, a' k • (ξ k).2) i| +
          |√n * (∑ k ∈ Finset.range s, c k • lft q ξ k) i -
            √n * (∑ k ∈ Finset.range s, c' k • lft q ξ k) i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          simp only [early, Fintype.card_fin]
          congr 1; ring
      _ ≤ n * (2 * e) + n * e := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hG _ (Finset.range_mono (hp.trans hm))) hS
      _ = _ := by ring
  have hIco : Finset.Ico p m ⊆ Finset.range N := fun k hk =>
    Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hm)
  have hB := hG _ hIco
  set x := early q ξ p s θ a c
  set x' := early q ξ p s θ a' c'
  set y := ∑ k ∈ Finset.Ico p m, a k • (ξ k).2
  set y' := ∑ k ∈ Finset.Ico p m, a' k • (ξ k).2
  set v := ∑ k ∈ Finset.Ico p m, a k ^ 2 with hv
  set v' := ∑ k ∈ Finset.Ico p m, a' k ^ 2 with hv'
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv0' : 0 ≤ v' := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvv : |v - v'| ≤ 2 * R * e := sum_abs_sq_sub hR he _ hIco ha ha' h
  have hexp : |Real.exp (-v / 2) - Real.exp (-v' / 2)| ≤ R * e :=
    (exp_half_lip hv0 hv0').trans (by linarith)
  have hle1 : Real.exp (-v / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hterm : ∀ i, |(Real.cos (x i + y i) - Real.exp (-v / 2) * Real.cos (x i)) -
      (Real.cos (x' i + y' i) - Real.exp (-v' / 2) * Real.cos (x' i))| ≤
      2 * |x i - x' i| + |y i - y' i| + R * e := by
    intro i
    have c1 := cos_lip (x i + y i) (x' i + y' i)
    have c2 := cos_lip (x i) (x' i)
    have c3 : |x i + y i - (x' i + y' i)| ≤ |x i - x' i| + |y i - y' i| := by
      rw [add_sub_add_comm]; exact abs_add_le _ _
    have c4 : |Real.exp (-v / 2) * (Real.cos (x i) - Real.cos (x' i))| ≤ |x i - x' i| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans c2
    have c5 : |(Real.exp (-v / 2) - Real.exp (-v' / 2)) * Real.cos (x' i)| ≤ R * e := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hexp
    have e1 : (Real.cos (x i + y i) - Real.exp (-v / 2) * Real.cos (x i)) -
        (Real.cos (x' i + y' i) - Real.exp (-v' / 2) * Real.cos (x' i)) =
        (Real.cos (x i + y i) - Real.cos (x' i + y' i)) -
          (Real.exp (-v / 2) * (Real.cos (x i) - Real.cos (x' i)) +
            (Real.exp (-v / 2) - Real.exp (-v' / 2)) * Real.cos (x' i)) := by ring
    rw [e1]
    have := abs_sub (Real.cos (x i + y i) - Real.cos (x' i + y' i))
      (Real.exp (-v / 2) * (Real.cos (x i) - Real.cos (x' i)) +
            (Real.exp (-v / 2) - Real.exp (-v' / 2)) * Real.cos (x' i))
    have := abs_add_le (Real.exp (-v / 2) * (Real.cos (x i) - Real.cos (x' i)))
      ((Real.exp (-v / 2) - Real.exp (-v' / 2)) * Real.cos (x' i))
    linarith
  rw [gap, gap, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- One fixed test. -/
lemma gap_tail {p m s : ℕ} (hK : Known q p s) (θ : ℝ) (a c : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    noise (Fin n) (Fin d) {ξ | t * n ≤ |gap q ξ p m s θ a c|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n * t ^ 2 / 2))) := by
  have h := past_test (ι := Fin n) (κ := Fin d) p m a (fun ξ => early q ξ p s θ a c) (by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : ∀ k, Measurable fun ξ => lft q ξ k i := fun k =>
      (measurable_pi_apply i).comp (measurable_lft q k)
    simp only [early, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop) (fun ξ ζ h => by
    funext i
    simp only [early]
    have e1 : ∑ k ∈ Finset.range p, a k • (ξ k).2 = ∑ k ∈ Finset.range p, a k • (ζ k).2 :=
      Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
    have e2 : ∑ k ∈ Finset.range s, c k • lft q ξ k = ∑ k ∈ Finset.range s, c k • lft q ζ k :=
      Finset.sum_congr rfl fun k hk => by rw [hK ξ ζ h k (Finset.mem_range.1 hk)]
    rw [e1, e2]) ht
  rw [Fintype.card_fin] at h
  exact h

/-- Failure of some test on the event where the Gaussian columns are controlled. -/
def TestFail (τ : ℝ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ
    (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤ 2 * n * ∑ k ∈ Finset.range N, a k ^ 2) ∧
  ¬ ∀ p m s, p ≤ m → m ≤ N → s ≤ N → Known q p s → ∀ θ, θ = 0 ∨ θ = -(Real.pi / 2) →
    ∀ a c : ℕ → ℝ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ τ⁻¹ → ∑ k ∈ Finset.range N, c k ^ 2 ≤ τ⁻¹ →
      |gap q ξ p m s θ a c| ≤ τ * n

/-- A failure is visible on a net of coefficients. -/
lemma fail_mesh {τ R e : ℝ} (hR0 : 0 ≤ R) (hR2 : R ^ 2 = τ⁻¹) (he0 : 0 ≤ e)
    (h3 : (8 + R) * e = τ / 2) {F : Finset (ℕ → ℝ)}
    (hF1 : ∀ c ∈ F, ∑ k ∈ Finset.range N, c k ^ 2 ≤ R ^ 2)
    (hF3 : ∀ a : ℕ → ℝ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ R ^ 2 →
      ∃ c ∈ F, ∑ k ∈ Finset.range N, (a k - c k) ^ 2 ≤ e ^ 2)
    {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} (h : TestFail q N τ ξ) :
    ∃ p m s, p < N + 1 ∧ m < N + 1 ∧ s < N + 1 ∧ Known q p s ∧
      ∃ θ, (θ = 0 ∨ θ = -(Real.pi / 2)) ∧ ∃ a ∈ F, ∃ c ∈ F, τ / 2 * n ≤ |gap q ξ p m s θ a c| := by
  obtain ⟨hcol, hbad⟩ := h
  by_contra hcon
  apply hbad
  intro p m s hp hm hs hK θ hθ a c ha hc
  rw [← hR2] at ha hc
  obtain ⟨a', ha', haa⟩ := hF3 a ha
  obtain ⟨c', hc', hcc⟩ := hF3 c hc
  have h1 : |gap q ξ p m s θ a' c'| < τ / 2 * n := by
    by_contra h1
    exact hcon ⟨p, m, s, by omega, by omega, by omega, hK, θ, hθ, a', ha', c', hc', not_lt.1 h1⟩
  have h2 := gap_lip q N hcol hp hm hs θ (c := c) (c' := c') hR0 he0 ha (hF1 a' ha') haa hcc
  rw [h3] at h2
  have h4 := abs_sub_abs_le_abs_sub (gap q ξ p m s θ a c) (gap q ξ p m s θ a' c')
  linarith

/-- Union bound over all choices of a group and all coefficients in a net. -/
lemma mesh_union {t : ℝ} (ht : 0 ≤ t) (F : Finset (ℕ → ℝ)) :
    noise (Fin n) (Fin d) {ξ | ∃ p m s, p < N + 1 ∧ m < N + 1 ∧ s < N + 1 ∧ Known q p s ∧
      ∃ θ, (θ = 0 ∨ θ = -(Real.pi / 2)) ∧ ∃ a ∈ F, ∃ c ∈ F, t * n ≤ |gap q ξ p m s θ a c|} ≤
      (((N + 1) * ((N + 1) * ((N + 1) * (2 * (F.card * F.card)))) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(n * t ^ 2 / 2))) := by
  classical
  set B := ENNReal.ofReal (2 * Real.exp (-(n * t ^ 2 / 2)))
  let G : ℕ → ℕ → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) :=
    fun p m s θ a c => {ξ | Known q p s ∧ t * n ≤ |gap q ξ p m s θ a c|}
  have hG : ∀ p m s θ a c, noise (Fin n) (Fin d) (G p m s θ a c) ≤ B := by
    intro p m s θ a c
    by_cases hK : Known q p s
    · exact (measure_mono fun ξ hξ => hξ.2).trans (gap_tail q hK θ a c ht)
    · have : G p m s θ a c = ∅ := Set.eq_empty_of_forall_notMem fun ξ hξ => hK hξ.1
      rw [this, measure_empty]; exact bot_le
  have hsub : {ξ | ∃ p m s, p < N + 1 ∧ m < N + 1 ∧ s < N + 1 ∧ Known q p s ∧
      ∃ θ, (θ = 0 ∨ θ = -(Real.pi / 2)) ∧ ∃ a ∈ F, ∃ c ∈ F, t * n ≤ |gap q ξ p m s θ a c|} ⊆
      ⋃ p ∈ Finset.range (N + 1), ⋃ m ∈ Finset.range (N + 1), ⋃ s ∈ Finset.range (N + 1),
        ((⋃ a ∈ F, ⋃ c ∈ F, G p m s 0 a c) ∪ ⋃ a ∈ F, ⋃ c ∈ F, G p m s (-(Real.pi / 2)) a c) := by
    rintro ξ ⟨p, m, s, hp, hm, hs, hK, θ, hθ, a, ha, c, hc, h⟩
    refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hp)) (Set.mem_biUnion
      (Finset.mem_coe.2 (Finset.mem_range.2 hm)) (Set.mem_biUnion
      (Finset.mem_coe.2 (Finset.mem_range.2 hs)) ?_))
    rcases hθ with rfl | rfl
    · exact Or.inl (Set.mem_biUnion (Finset.mem_coe.2 ha)
        (Set.mem_biUnion (Finset.mem_coe.2 hc) ⟨hK, h⟩))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 ha)
        (Set.mem_biUnion (Finset.mem_coe.2 hc) ⟨hK, h⟩))
  have U : ∀ {β : Type} (K : Finset β) (A : β → Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ))) (b : ℝ≥0∞),
      (∀ x ∈ K, noise (Fin n) (Fin d) (A x) ≤ b) →
        noise (Fin n) (Fin d) (⋃ x ∈ K, A x) ≤ K.card * b := fun K A b h =>
    (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans (by simp))
  have h1 : ∀ p m s θ, noise (Fin n) (Fin d) (⋃ a ∈ F, ⋃ c ∈ F, G p m s θ a c) ≤
      F.card * (F.card * B) := fun p m s θ =>
    U F _ _ fun a _ => U F _ _ fun c _ => hG p m s θ a c
  refine (measure_mono hsub).trans ((U _ _ _ fun p _ => U _ _ _ fun m _ => U _ _ _ fun s _ =>
    (measure_union_le _ _).trans (add_le_add (h1 p m s _) (h1 p m s _))).trans (le_of_eq ?_))
  rw [Finset.card_range]
  push_cast
  ring

/-- All tests at once, on the event where the Gaussian columns are controlled. -/
lemma bad_test {τ R e : ℝ} (hR0 : 0 ≤ R) (hR2 : R ^ 2 = τ⁻¹) (he0 : 0 < e)
    (h3 : (8 + R) * e = τ / 2) (h0 : 0 < τ) :
    noise (Fin n) (Fin d) {ξ | TestFail q N τ ξ} ≤
      ENNReal.ofReal (4 * (8 * (1 + 2 * R / e) ^ 2) ^ N * Real.exp (-(τ ^ 2 / 8 * n))) := by
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_mesh N hR0 he0
  refine (measure_mono fun ξ hξ => fail_mesh q N hR0 hR2 he0.le h3 hF1 hF3 hξ).trans
    ((mesh_union q N (show 0 ≤ τ / 2 by positivity) F).trans ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set r := 1 + 2 * R / e with hr
  have hr0 : 0 ≤ r := by positivity
  have h4 := nat_le_two_pow N
  have h8 : (8 : ℝ) ^ N = 2 ^ N * (2 ^ N * 2 ^ N) := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have hE : -(n * (τ / 2) ^ 2 / 2) = -(τ ^ 2 / 8 * n) := by ring
  rw [hE]
  set E := Real.exp (-(τ ^ 2 / 8 * n))
  have hE0 : 0 < E := Real.exp_pos _
  push_cast
  calc ((N : ℝ) + 1) * ((N + 1) * ((N + 1) * (2 * (F.card * F.card)))) * (2 * E) ≤
        2 ^ N * (2 ^ N * (2 ^ N * (2 * (r ^ N * r ^ N)))) * (2 * E) := by gcongr
    _ = _ := by rw [mul_pow, h8, ← pow_mul, pow_mul', sq]; ring

/-- The transcript of any adaptive sequence of requests, short compared with the number of
columns, is good except with exponentially small probability. -/
theorem good_event {τ C : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hC : 1 ≤ C) :
    ∃ κ > 0, ∃ D : ℕ, ∀ n d N : ℕ, D ≤ d → (d : ℝ) ≤ C * n → (N : ℝ) ≤ κ * d →
      ∀ q : ℕ → Query (Fin n) (Fin d),
        noise (Fin n) (Fin d) {ξ | ¬ Good q N τ ξ} ≤ ENNReal.ofReal (Real.exp (-(κ * d))) := by
  have hC0 : 0 < C := by linarith
  set R := √(τ⁻¹) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set e := τ / (2 * (8 + R)) with he
  have he0 : 0 < e := by positivity
  set c1 := min (min (rate ((1 + τ) ^ 2)) (rate (1 - τ))) (τ * (1 - τ) / 4) with hc1
  have p1 : 0 < c1 := by
    refine lt_min (lt_min (rate_pos (by positivity) (by nlinarith)) (rate_pos (by linarith)
      (by linarith))) ?_
    have : 0 < 1 - τ := by linarith
    positivity
  have p2 : 0 < rate (1 + τ / 2) / C := div_pos (rate_pos (by positivity) (by linarith)) hC0
  have p3 : 0 < τ / 16 / C := by positivity
  have p4 : 0 < τ ^ 2 / 8 / C := by positivity
  obtain ⟨κ1, k1, D1, b1⟩ := exp_budget (A := 4 * 3) (B := 4) (by norm_num) (by norm_num) p1
  obtain ⟨κ2, k2, D2, b2⟩ := exp_budget (A := 4) (B := 1 + 16 / τ) (by norm_num)
    (by have : 0 < 16 / τ := by positivity
        linarith) p2
  obtain ⟨κ3, k3, D3, b3⟩ := exp_budget (A := 4) (B := 10) (by norm_num) (by norm_num) p3
  obtain ⟨κ4, k4, D4, b4⟩ := exp_budget (A := 4 * 4) (B := 8 * (1 + 2 * R / e) ^ 2) (by norm_num)
    (by have : 1 ≤ (1 + 2 * R / e) ^ 2 := one_le_pow₀ (by
          have : 0 ≤ 2 * R / e := by positivity
          linarith)
        linarith) p4
  set κ := min (min κ1 κ2) (min κ3 κ4) with hκ
  have l1 : κ ≤ κ1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : κ ≤ κ2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : κ ≤ κ3 := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : κ ≤ κ4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, lt_min (lt_min k1 k2) (lt_min k3 k4), max (max D1 D2) (max D3 D4),
    fun n d N hD hdn hN q => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdC : (d : ℝ) / C ≤ n := by rw [div_le_iff₀ hC0]; linarith
  have hE : ∀ κ' ≥ κ, Real.exp (-(κ' * d)) ≤ Real.exp (-(κ * d)) := fun κ' h =>
    Real.exp_le_exp.2 (by nlinarith)
  have hN' : ∀ κ' ≥ κ, (N : ℝ) ≤ κ' * d := fun κ' h => hN.trans (by gcongr)
  simp only [max_le_iff] at hD
  have B1 := (b1 d N hD.1.1 (hN' _ l1)).trans (hE _ l1)
  have B2 := (b2 d N hD.1.2 (hN' _ l2)).trans (hE _ l2)
  have B3 := (b3 d N hD.2.1 (hN' _ l3)).trans (hE _ l3)
  have B4 := (b4 d N hD.2.2 (hN' _ l4)).trans (hE _ l4)
  have hexp : ∀ c : ℝ, 0 ≤ c → Real.exp (-(c * n)) ≤ Real.exp (-(c / C * d)) := fun c hc =>
    Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_left hdC hc
      have e : c / C * d = c * (d / C) := by ring
      rw [e]; linarith)
  have E1 := bad_len (n := n) q N h0 h1
  have E2 := bad_col (n := n) (d := d) N h0 h1
  have E3 := bad_stair q N h0
  have E4 := bad_test (n := n) q N hR0 (Real.sq_sqrt (by positivity)) he0
    (show (8 + R) * e = τ / 2 by rw [he]; field_simp) h0
  set M := Real.exp (-(κ * d)) with hM
  have hsub : {ξ | ¬ Good q N τ ξ} ⊆
      ({ξ | ¬ ∀ k < N, lft q ξ k ≠ 0 → |len q ξ k - √d| ≤ τ * √d} ∪
       {ξ | ¬ ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ
        (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤ (1 + τ) * n * ∑ k ∈ Finset.range N, a k ^ 2}) ∪
      ({ξ | ¬ ∀ a : ℕ → ℝ, stair (lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ
        stair (lft q ξ) (fun k => (ξ k).2) N a ≤ τ * n * ∑ k ∈ Finset.range N, a k ^ 2} ∪
       {ξ | TestFail q N τ ξ}) := by
    intro ξ hξ
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, TestFail, not_and_or] at hcon
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hcon
    apply hξ
    refine ⟨by simpa using g1, by simpa using g2, by simpa using g3, ?_⟩
    rcases g4 with g4 | g4
    · refine absurd (fun a => (g2 a).trans ?_) g4
      have : 0 ≤ ∑ k ∈ Finset.range N, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      gcongr
      linarith
    · simpa using g4
  have hMpos : 0 < M := Real.exp_pos _
  have q1 : 3 * 4 ^ N * Real.exp (-(c1 * d)) ≤ M / 4 := by linarith
  have q2 : (1 + 16 / τ) ^ N * Real.exp (-(n * rate (1 + τ / 2))) ≤ M / 4 := by
    have h2 := hexp (rate (1 + τ / 2)) (rate_pos (by positivity) (by linarith)).le
    rw [mul_comm (n : ℝ)]
    have h3 : 0 ≤ (1 + 16 / τ) ^ N := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have q3 : 10 ^ N * Real.exp (-(τ / 16 * n)) ≤ M / 4 := by
    have h2 := hexp (τ / 16) (by positivity)
    have h3 : (0 : ℝ) ≤ 10 ^ N := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have q4 : 4 * (8 * (1 + 2 * R / e) ^ 2) ^ N * Real.exp (-(τ ^ 2 / 8 * n)) ≤ M / 4 := by
    have h2 := hexp (τ ^ 2 / 8) (by positivity)
    have h3 : 0 ≤ (8 * (1 + 2 * R / e) ^ 2) ^ N := by positivity
    have := mul_le_mul_of_nonneg_left h2 h3
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add E1 E2))
    ((measure_union_le _ _).trans (add_le_add E3 E4))).trans ?_))
  calc _ ≤ (ENNReal.ofReal (M / 4) + ENNReal.ofReal (M / 4)) +
        (ENNReal.ofReal (M / 4) + ENNReal.ofReal (M / 4)) :=
        add_le_add (add_le_add (ENNReal.ofReal_le_ofReal q1) (ENNReal.ofReal_le_ofReal q2))
          (add_le_add (ENNReal.ofReal_le_ofReal q3) (ENNReal.ofReal_le_ofReal q4))
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end Access.Exposure

#print axioms Access.Exposure.good_event
