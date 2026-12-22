import Transfer

/-! Consecutive requests can be cut into a bounded number of single requests and groups of
small total weight, whatever the number of requests. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access

open Exposure

/-- Number of requests whose accumulated weight stays below a level. -/
noncomputable def level (g : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range N).filter fun k => ∑ l ∈ Finset.range (k + 1), g l ≤ x).card

section level
variable {g : ℕ → ℝ} {N : ℕ}

lemma partial_mono (hg : ∀ k, 0 ≤ g k) : Monotone fun k => ∑ l ∈ Finset.range k, g l :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => hg _

lemma level_le (g : ℕ → ℝ) (N : ℕ) (x : ℝ) : level g N x ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma level_mono (g : ℕ → ℝ) (N : ℕ) {x y : ℝ} (h : x ≤ y) : level g N x ≤ level g N y :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h1 => le_trans h1 h)

/-- The requests below a level form an initial segment. -/
lemma lt_level (hg : ∀ k, 0 ≤ g k) {x : ℝ} {k : ℕ} (hk : k < N) :
    k < level g N x ↔ ∑ l ∈ Finset.range (k + 1), g l ≤ x := by
  constructor
  · intro h
    by_contra hc
    have h1 : (Finset.range N).filter (fun k => ∑ l ∈ Finset.range (k + 1), g l ≤ x) ⊆
        Finset.range k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      by_contra h2
      exact hc ((partial_mono hg (by omega : k + 1 ≤ i + 1)).trans hi.2)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    exact absurd h (not_lt.2 h2)
  · intro h
    have h1 : Finset.range (k + 1) ⊆
        (Finset.range N).filter (fun k => ∑ l ∈ Finset.range (k + 1), g l ≤ x) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (partial_mono hg (by omega : i + 1 ≤ k + 1)).trans h⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    exact h2

lemma sum_level (hg : ∀ k, 0 ≤ g k) {x : ℝ} (hx : 0 ≤ x) :
    ∑ l ∈ Finset.range (level g N x), g l ≤ x := by
  rcases Nat.eq_zero_or_pos (level g N x) with h | h
  · rw [h]; simpa using hx
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 := level_le g N x
    rw [Nat.succ_eq_add_one] at hk
    have h2 := (lt_level (N := N) hg (x := x) (k := k) (by omega)).1 (by omega)
    rwa [← hk] at h2

lemma level_full (hg : ∀ k, 0 ≤ g k) {x : ℝ} (h : ∑ l ∈ Finset.range N, g l ≤ x) :
    level g N x = N := by
  refine le_antisymm (level_le _ _ _) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := (lt_level (N := N) hg (x := x) (k := N - 1) (by omega)).2 (by
      rwa [Nat.sub_add_cancel hN])
    omega

end level

/-- Starts of the levels of width `e`. -/
noncomputable def start (g : ℕ → ℝ) (N : ℕ) (e : ℝ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else level g N (i * e)

/-- End of the first request in each level. -/
noncomputable def first (g : ℕ → ℝ) (N : ℕ) (e : ℝ) (i : ℕ) : ℕ :=
  min (start g N e i + 1) (start g N e (i + 1))

/-- Cuts for the Gaussian increments. Every level uses a step for its first request, a step for
the increments of the rest and a step for the shifts of the rest. -/
noncomputable def gainCut (g : ℕ → ℝ) (N : ℕ) (e : ℝ) (j : ℕ) : ℕ :=
  if j % 3 = 0 then start g N e (j / 3) else
    if j % 3 = 1 then first g N e (j / 3) else start g N e (j / 3 + 1)

/-- Cuts for the shifts. -/
noncomputable def shiftCut (g : ℕ → ℝ) (N : ℕ) (e : ℝ) (j : ℕ) : ℕ :=
  if j % 3 = 0 then start g N e (j / 3) else first g N e (j / 3)

section cuts
variable {g : ℕ → ℝ} {N : ℕ} {e : ℝ}

lemma start_mono (he : 0 ≤ e) (i : ℕ) : start g N e i ≤ start g N e (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [start]
  · rw [start, start, if_neg hi.ne', if_neg (Nat.succ_ne_zero i)]
    refine level_mono g N (mul_le_mul_of_nonneg_right ?_ he)
    exact_mod_cast Nat.le_succ i

lemma start_le_first (he : 0 ≤ e) (i : ℕ) : start g N e i ≤ first g N e i :=
  le_min (Nat.le_succ _) (start_mono he i)

lemma cut_cases (j : ℕ) : ∃ i, j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 :=
  ⟨j / 3, by omega⟩

lemma gain0 (i : ℕ) : gainCut g N e (3 * i) = start g N e i := by simp [gainCut]
lemma gain1 (i : ℕ) : gainCut g N e (3 * i + 1) = first g N e i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [gainCut, h1, h2]
lemma gain2 (i : ℕ) : gainCut g N e (3 * i + 2) = start g N e (i + 1) := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [gainCut, h1, h2]
lemma gain3 (i : ℕ) : gainCut g N e (3 * i + 2 + 1) = start g N e (i + 1) := by
  rw [show 3 * i + 2 + 1 = 3 * (i + 1) by ring, gain0]
lemma shift0 (i : ℕ) : shiftCut g N e (3 * i) = start g N e i := by simp [shiftCut]
lemma shift1 (i : ℕ) : shiftCut g N e (3 * i + 1) = first g N e i := by
  have h1 : (3 * i + 1) % 3 = 1 := by omega
  have h2 : (3 * i + 1) / 3 = i := by omega
  simp [shiftCut, h1, h2]
lemma shift2 (i : ℕ) : shiftCut g N e (3 * i + 2) = first g N e i := by
  have h1 : (3 * i + 2) % 3 = 2 := by omega
  have h2 : (3 * i + 2) / 3 = i := by omega
  simp [shiftCut, h1, h2]
lemma shift3 (i : ℕ) : shiftCut g N e (3 * i + 2 + 1) = start g N e (i + 1) := by
  rw [show 3 * i + 2 + 1 = 3 * (i + 1) by ring, shift0]

lemma gain_mono (he : 0 ≤ e) : Monotone (gainCut g N e) := by
  refine monotone_nat_of_le_succ fun j => ?_
  obtain ⟨i, rfl | rfl | rfl⟩ := cut_cases j
  · rw [gain0, gain1]; exact start_le_first he i
  · rw [gain1, gain2]; exact min_le_right _ _
  · rw [gain2, gain3]

lemma shift_mono (he : 0 ≤ e) : Monotone (shiftCut g N e) := by
  refine monotone_nat_of_le_succ fun j => ?_
  obtain ⟨i, rfl | rfl | rfl⟩ := cut_cases j
  · rw [shift0, shift1]; exact start_le_first he i
  · rw [shift1, shift2]
  · rw [shift2, shift3]; exact min_le_right _ _

lemma gain_zero : gainCut g N e 0 = 0 := by simp [gainCut, start]
lemma shift_zero : shiftCut g N e 0 = 0 := by simp [shiftCut, start]

/-- Every shift is known before its step. -/
lemma shift_known (j : ℕ) : shiftCut g N e (j + 1) ≤ gainCut g N e j + 1 := by
  obtain ⟨i, rfl | rfl | rfl⟩ := cut_cases j
  · rw [gain0, shift1]; exact min_le_left _ _
  · rw [gain1, shift2]; exact Nat.le_succ _
  · rw [gain2, shift3]; exact Nat.le_succ _

/-- Shifts postponed past their increments have small weight. -/
lemma late_weight (hg : ∀ k, 0 ≤ g k) (he : 0 ≤ e) (j : ℕ) :
    ∑ k ∈ Finset.Ico (shiftCut g N e j) (gainCut g N e j), g k ≤ e := by
  obtain ⟨i, rfl | rfl | rfl⟩ := cut_cases j
  · rw [gain0, shift0]; simpa using he
  · rw [gain1, shift1]; simpa using he
  · rw [gain2, shift2]
    have h1 : ∑ l ∈ Finset.range (start g N e (i + 1)), g l ≤ ((i + 1 : ℕ) : ℝ) * e := by
      rw [start, if_neg (Nat.succ_ne_zero i)]
      exact sum_level hg (by positivity)
    have h0 : first g N e i ≤ start g N e (i + 1) := min_le_right _ _
    rw [Finset.sum_Ico_eq_sub _ h0]
    have h2 : (i : ℝ) * e ≤ ∑ l ∈ Finset.range (first g N e i), g l ∨
        first g N e i = start g N e (i + 1) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · left; simpa using Finset.sum_nonneg fun l _ => hg l
      rcases le_total (start g N e i + 1) (start g N e (i + 1)) with h | h
      · left
        rw [first, min_eq_left h]
        have h3 : start g N e i = level g N (i * e) := if_neg hi.ne'
        have h4 : start g N e (i + 1) ≤ N := by
          rw [start, if_neg (Nat.succ_ne_zero i)]; exact level_le _ _ _
        have h5 := (lt_level (N := N) hg (x := (i : ℝ) * e) (k := start g N e i) (by omega)).not
        rw [← h3] at h5
        exact (not_le.1 (h5.1 (lt_irrefl _))).le
      · right; rw [first, min_eq_right h]
    rcases h2 with h2 | h2
    · push_cast at h1
      linarith
    · rw [h2, sub_self]; exact he

lemma gain_last (hg : ∀ k, 0 ≤ g k) {i : ℕ} (hi : i ≠ 0)
    (h : ∑ l ∈ Finset.range N, g l ≤ i * e) : gainCut g N e (3 * i) = N := by
  rw [gain0, start, if_neg hi]; exact level_full hg h

lemma shift_last (hg : ∀ k, 0 ≤ g k) {i : ℕ} (hi : i ≠ 0)
    (h : ∑ l ∈ Finset.range N, g l ≤ i * e) : shiftCut g N e (3 * i) = N := by
  rw [shift0, start, if_neg hi]; exact level_full hg h

end cuts

lemma known_of_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (q : ℕ → Query ι κ) {p s : ℕ} (h : s ≤ p + 1) : Known q p s :=
  fun ξ ζ h1 k hk => known_self q p ξ ζ h1 k (hk.trans_le h)

/-- The output of a good transcript of any number of requests is near the region. -/
theorem products_near (r : ℕ) (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ τ > 0, τ ≤ 1 / 2 ∧
    ∀ (n d N : ℕ) (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
      (b : ℕ → Fin r → ℝ) (Y : Matrix (Fin n) (Fin r) ℝ), 0 < n → Good q N τ ξ →
      |√(d / n) - u| ≤ τ → ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1 →
      (∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k) →
      (∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k) →
      ∃ ν ∈ outputs r u, W2 (rowLaw Y) ν ≤ ENNReal.ofReal ε := by
  obtain ⟨e, he, h1⟩ := cells_near r u hε
  obtain ⟨L, hL⟩ := exists_nat_ge ((r : ℝ) / e)
  obtain ⟨τ₀, h2, h3⟩ := h1 (3 * L + 2) 0 (slackConst r u) le_rfl fun _ => rfl
  refine ⟨min τ₀ (1 / 2), by positivity, min_le_right _ _,
    fun n d N q ξ b Y hn hG hu hb hz hY => ?_⟩
  set τ := min τ₀ (1 / 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let g : ℕ → ℝ := fun k => b k ⬝ᵥ b k
  have hg : ∀ k, 0 ≤ g k := fun k => dot_nonneg' _
  have hgs : ∑ k ∈ Finset.range N, g k ≤ ((L + 1 : ℕ) : ℝ) * e := by
    have h4 : ∑ k ∈ Finset.range N, g k = r := by
      simp only [g, dotProduct]
      rw [Finset.sum_comm]
      have h5 : ∀ l : Fin r, ∑ k ∈ Finset.range N, b k l * b k l = 1 := fun l => by
        simpa [sq] using gram_entry hb l
      simp [h5]
    rw [h4]
    rw [div_le_iff₀ he] at hL
    push_cast
    linarith
  have hcell := good_cell (m := 3 * L + 2) (c := 0) (e := e) (p := gainCut g N e)
    (s := shiftCut g N e) hn hτ0 hτ1 hG hb (gain_mono he.le) (shift_mono he.le) gain_zero
    shift_zero (gain_last hg (Nat.succ_ne_zero L) hgs) (shift_last hg (Nat.succ_ne_zero L) hgs)
    (fun j _ => known_of_le q (shift_known j)) (fun i _ => late_weight hg he.le (i + 1))
    (Or.inl rfl) hu hz hY
  obtain ⟨S, D, k1, k2, k3⟩ := h3 τ hτ0 (min_le_left _ _) _ _ _ hcell
  refine ⟨_, ⟨_, S, D, k1, ?_, rfl⟩, k3⟩
  simpa using k2

/-- The output of a good transcript in `m` rounds is near the region for `m` rounds. -/
theorem rounds_near (r m : ℕ) (hm : 1 ≤ m) (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ τ > 0, τ ≤ 1 / 2 ∧
    ∀ (n d W : ℕ) (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
      (b : ℕ → Fin r → ℝ) (Y : Matrix (Fin n) (Fin r) ℝ), 0 < n →
      Good q ((m + 1) * W) τ ξ → |√(d / n) - u| ≤ τ →
      (∀ j < m + 1, Known q (j * W) ((j + 1) * W)) → (∀ k < W, lft q ξ k = 0) →
      ∑ k ∈ Finset.range ((m + 1) * W), vecMulVec (b k) (b k) = 1 →
      (∀ k < (m + 1) * W, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k) →
      (∀ i, Y i = ∑ k ∈ Finset.range ((m + 1) * W), img q ξ k i • b k) →
      ∃ ν ∈ roundOutputs r m u, W2 (rowLaw Y) ν ≤ ENNReal.ofReal ε := by
  obtain ⟨e, he, h1⟩ := cells_near r u hε
  obtain ⟨τ₀, h2, h3⟩ := h1 m 1 (slackConst r u) zero_le_one fun h => by omega
  refine ⟨min τ₀ (1 / 2), by positivity, min_le_right _ _,
    fun n d W q ξ b Y hn hG hu hK hl hb hz hY => ?_⟩
  set τ := min τ₀ (1 / 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hmono : Monotone fun j => j * W := fun _ _ h => Nat.mul_le_mul_right W h
  have hcell := good_cell (m := m) (c := 1) (e := e) (p := fun j => j * W)
    (s := fun j => j * W) hn hτ0 hτ1 hG hb hmono hmono (by simp) (by simp) rfl rfl hK
    (fun i _ => by simpa using he.le) (Or.inr ⟨rfl, by simpa using hl⟩) hu hz hY
  obtain ⟨S, D, k1, k2, k3⟩ := h3 τ hτ0 (min_le_left _ _) _ _ _ hcell
  refine ⟨_, ⟨S, D, k1, ?_, rfl⟩, k3⟩
  simpa using k2

end Access

#print axioms Access.products_near
#print axioms Access.rounds_near
