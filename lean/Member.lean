import Timely

/-! A delayed displacement in the form used by the algorithm. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

namespace Access

open Exposure

/-- Products of the coefficients in the block of auxiliary directions. -/
lemma sum_aux {r w : ℕ} (h : r ≤ w) (f g : Design.Extra r) :
    ∑ k ∈ Finset.range w, (if h : k < r then f ⟨k, h⟩ else 0) * (if h : k < r then g ⟨k, h⟩ else 0) =
      ⟪f, g⟫_ℝ := by
  rw [PiLp.inner_apply, ← sum_dite_range h fun e => ⟪f e, g e⟫_ℝ]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [mul_comm]
  · simp

lemma sum_skip {E : Type*} [AddCommMonoid E] {w n : ℕ} {g : ℕ → E} (h : ∀ k < w, g k = 0) :
    ∑ k ∈ Finset.range (w + n), g k = ∑ k ∈ Finset.range n, g (w + k) := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.1 hk), zero_add]

/-- Every delayed displacement with the total bound of `m` rounds is given by a frame. -/
theorem frame_exists {r m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {D : Input r (m + 1) → Fin r → ℝ} (hS : Schedule (m + 1) S)
    (hD : Delayed (m + 1) S (1 - S 1) D) :
    ∃ (w : ℕ) (_ : r ≤ w) (F : Frame r m w S), D =ᵐ[inputs (m + 1) S]
      fun p => ∑ k ∈ Finset.range ((m + 1) * w), F.ψ k p • F.coeff k := by
  classical
  obtain ⟨R, hR0, hR⟩ := schedule_rows hS
  obtain ⟨w, hw⟩ : ∃ w, w = r + r + 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := by omega
  obtain ⟨hgram, hpart⟩ := block_rows hS (by omega : r ≤ w) hw0 hR0 hR
  obtain ⟨L, hLd⟩ : ∃ L : ℕ → Fin r → ℝ, L = fun i => R (i / w) (i % w) := ⟨_, rfl⟩
  have hgram' : ∀ j ≤ m, ∑ i ∈ Finset.Ico (j * w) ((j + 1) * w), vecMulVec (L i) (L i) =
      S (j + 1) - S j := by rw [hLd]; exact hgram
  obtain ⟨a₀, f, ha1, ha2, ha3⟩ := delayed_rows hS hD hw0 (L := L) (by rw [hLd]; exact hpart)
  obtain ⟨n, hn⟩ : ∃ n, n = m * w := ⟨_, rfl⟩
  have hN : (m + 1) * w = w + n := by rw [hn]; ring
  rw [← hn] at ha1 ha2 ha3
  obtain ⟨a, ha⟩ : ∃ a : ℕ → Lp ℝ 2 (inputs (m + 1) S), 
      a = fun i => if i < n ∧ L (w + i) ≠ 0 then a₀ i else 0 := ⟨_, rfl⟩
  have haa : ∀ i < n, L (w + i) ≠ 0 → a i = a₀ i := fun i hi h => by rw [ha]; exact if_pos ⟨hi, h⟩
  obtain ⟨b, hb1, hb2, hb3, hb4, hb0, hb5⟩ := chrono a
  have hb6 : ∀ i < n, a i = ∑ k ∈ Finset.range n, ⟪b k, a i⟫_ℝ • b k := by
    intro i hi
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hi)) fun k _ hk => ?_]
    · exact hb5 i
    · rw [hb4 k i (by rw [Finset.mem_range] at hk; omega), zero_smul]
  have hbA : ∀ k, b k ∈ lpMeas ℝ ℝ (before r (m + 1) ((w + k) / w)) 2 (inputs (m + 1) S) := by
    intro k
    refine (Submodule.span_le.2 (Set.image_subset_iff.2 fun i hi => ?_)) (hb3 k)
    change a i ∈ lpMeas ℝ ℝ (before r (m + 1) ((w + k) / w)) 2 (inputs (m + 1) S)
    by_cases h : i < n ∧ L (w + i) ≠ 0
    · rw [haa i h.1 h.2]
      exact mem_lpMeas_iff_aestronglyMeasurable.2 (AEStronglyMeasurable.mono
        (before_mono r (m + 1) (Nat.div_le_div_right (Nat.add_le_add_left hi w)))
        (mem_lpMeas_iff_aestronglyMeasurable.1 (ha1 i h.1)))
    · have : a i = 0 := by rw [ha]; exact if_neg h
      rw [this]; exact Submodule.zero_mem _
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Lp ℝ 2 (inputs (m + 1) S), B = fun k => if w ≤ k then b (k - w) else 0 :=
    ⟨_, rfl⟩
  have hB1 : ∀ k, w ≤ k → B k = b (k - w) := fun k hk => by rw [hB]; exact if_pos hk
  have hB2 : ∀ k, k < w → B k = 0 := fun k hk => by rw [hB]; exact if_neg (not_le.2 hk)
  have hψ : ∀ k, ∃ ψ : Input r (m + 1) → ℝ, Measurable[before r (m + 1) (k / w)] ψ ∧
      ψ =ᵐ[inputs (m + 1) S] B k ∧ (B k = 0 → ψ = 0) := by
    intro k
    by_cases h : B k = 0
    · exact ⟨0, @measurable_const _ _ _ (before r (m + 1) (k / w)) 0, by rw [h]; exact (Lp.coeFn_zero _ _ _).symm, fun _ => rfl⟩
    · have hk : w ≤ k := not_lt.1 fun h' => h (hB2 k h')
      have h1 := hbA (k - w)
      rw [Nat.add_sub_cancel' hk, ← hB1 k hk] at h1
      have h2 := mem_lpMeas_iff_aestronglyMeasurable.1 h1
      exact ⟨h2.mk, h2.stronglyMeasurable_mk.measurable, h2.ae_eq_mk.symm, fun h' => absurd h' h⟩
  choose ψ hψ1 hψ2 hψ3 using hψ
  have hψ4 : ∀ k, ψ k = 0 → B k = 0 := by
    intro k h
    refine Lp.ext ?_
    filter_upwards [hψ2 k, Lp.coeFn_zero ℝ 2 (inputs (m + 1) S)] with p h1 h2
    rw [← h1, h, h2]
  have hin : ∀ k l, ∫ p, ψ k p * ψ l p ∂(inputs (m + 1) S) = ⟪B k, B l⟫_ℝ := by
    intro k l
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ2 k, hψ2 l] with p h1 h2
    rw [← h1, ← h2]
    simp [mul_comm]
  have hBo : ∀ k l, k ≠ l → ⟪B k, B l⟫_ℝ = 0 := by
    intro k l h
    rcases lt_or_ge k w with hk | hk
    · rw [hB2 k hk, inner_zero_left]
    rcases lt_or_ge l w with hl | hl
    · rw [hB2 l hl, inner_zero_right]
    rw [hB1 k hk, hB1 l hl]
    exact hb2 _ _ (by omega)
  have hBu : ∀ k, B k = 0 ∨ ‖B k‖ = 1 := by
    intro k
    rcases lt_or_ge k w with hk | hk
    · exact Or.inl (hB2 k hk)
    · rw [hB1 k hk]; exact hb1 _
  obtain ⟨O, hO⟩ : ∃ O : ℕ → ℕ → ℝ, O = fun k i => if i < w then (if k = r + i then 1 else 0) else
      if k < w then (if h : k < r then f (i - w) ⟨k, h⟩ else 0) else ⟪b (k - w), a (i - w)⟫_ℝ :=
    ⟨_, rfl⟩
  have hO1 : ∀ k i, i < w → O k i = if k = r + i then 1 else 0 := fun k i h => by
    rw [hO]; exact if_pos h
  have hO2 : ∀ k i, w ≤ i → k < w → O k i = if h : k < r then f (i - w) ⟨k, h⟩ else 0 :=
    fun k i h h' => by rw [hO]; exact (if_neg (not_lt.2 h)).trans (if_pos h')
  have hO3 : ∀ k i, w ≤ i → w ≤ k → O k i = ⟪b (k - w), a (i - w)⟫_ℝ :=
    fun k i h h' => by rw [hO]; exact (if_neg (not_lt.2 h)).trans (if_neg (not_lt.2 h'))
  have hL0 : ∀ i < w, L i ≠ 0 → i < r := by
    intro i hi h
    by_contra h'
    refine h ?_
    rw [hLd]
    change R (i / w) (i % w) = 0
    rw [Nat.mod_eq_of_lt hi]
    exact hR0 _ _ (not_lt.1 h')
  have ortho : ∀ i < (m + 1) * w, ∀ i' < (m + 1) * w, L i ≠ 0 → L i' ≠ 0 →
      ∑ k ∈ Finset.range ((m + 1) * w), O k i * O k i' = if i = i' then 1 else 0 := by
    intro i hi i' hi' h h'
    rw [hN] at hi hi' ⊢
    rw [Finset.sum_range_add]
    rcases lt_or_ge i w with h1 | h1
    · have h2 := hL0 i h1 h
      have h3 : ∑ k ∈ Finset.range n, O (w + k) i * O (w + k) i' = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hO1 _ _ h1, if_neg (by omega), zero_mul]
      rw [h3, add_zero, Finset.sum_eq_single (r + i)]
      · rw [hO1 _ _ h1, if_pos rfl, one_mul]
        rcases lt_or_ge i' w with h4 | h4
        · rw [hO1 _ _ h4]
          by_cases h5 : i = i'
          · rw [if_pos h5, if_pos (by omega)]
          · rw [if_neg h5, if_neg (by omega)]
        · rw [hO2 _ _ h4 (by omega), dif_neg (by omega), if_neg (by omega)]
      · intro k _ hk
        rw [hO1 _ _ h1, if_neg hk, zero_mul]
      · exact fun h5 => absurd (Finset.mem_range.2 (by omega)) h5
    · rcases lt_or_ge i' w with h4 | h4
      · have h2 := hL0 i' h4 h'
        rw [if_neg (by omega)]
        rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun k _ => ?_, add_zero]
        · rw [hO1 (w + k) i' h4, if_neg (by omega), mul_zero]
        · rw [hO1 k i' h4, hO2 k i h1 (Finset.mem_range.1 hk)]
          by_cases h5 : k = r + i'
          · rw [dif_neg (by omega), zero_mul]
          · rw [if_neg h5, mul_zero]
      · have h5 : ∑ k ∈ Finset.range w, O k i * O k i' = ⟪f (i - w), f (i' - w)⟫_ℝ := by
          rw [← sum_aux (by omega : r ≤ w)]
          exact Finset.sum_congr rfl fun k hk => by
            rw [hO2 _ _ h1 (Finset.mem_range.1 hk), hO2 _ _ h4 (Finset.mem_range.1 hk)]
        have h6 : ∑ k ∈ Finset.range n, O (w + k) i * O (w + k) i' =
            ⟪a₀ (i - w), a₀ (i' - w)⟫_ℝ := by
          rw [← haa _ (by omega) (by rwa [Nat.add_sub_cancel' h1]),
            ← haa _ (by omega) (by rwa [Nat.add_sub_cancel' h4])]
          conv_rhs => rw [hb6 (i - w) (by omega)]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hO3 _ _ h1 (by omega), hO3 _ _ h4 (by omega), Nat.add_sub_cancel_left,
            real_inner_smul_left]
        rw [h5, h6, add_comm, ha2 _ (by omega) _ (by omega)]
        by_cases h7 : i = i'
        · rw [if_pos h7, if_pos (by omega)]
        · rw [if_neg h7, if_neg (by omega)]
  have used : ∀ k i, O k i ≠ 0 → L i ≠ 0 → k < w ∨ (B k ≠ 0 ∧ w ≤ i ∧ k ≤ i) := by
    intro k i h1 h2
    rcases lt_or_ge k w with hk | hk
    · exact Or.inl hk
    right
    rcases lt_or_ge i w with hi | hi
    · have h3 := hL0 i hi h2
      rw [hO1 _ _ hi, if_neg (by omega)] at h1
      exact absurd rfl h1
    rw [hO3 _ _ hi hk] at h1
    refine ⟨fun h => h1 ?_, hi, ?_⟩
    · rw [← hB1 k hk, h, inner_zero_left]
    · by_contra h
      exact h1 (hb4 _ _ (by omega))
  refine ⟨w, by omega, ⟨L, O, ψ, hw0, hgram', ortho, hψ1, fun k => (memLp_congr_ae (hψ2 k)).2 (Lp.memLp _),
    fun k hk => hψ3 k (hB2 k hk), fun k hk => hψ3 k ?_, fun k i h1 h2 => ?_, fun k i h1 h2 => ?_,
    fun k l h => by rw [hin, hBo k l h], fun k => ?_⟩, ?_⟩
  · rcases lt_or_ge k w with h | h
    · exact hB2 k h
    · rw [hB1 k h]
      refine hb0 _ ?_
      rw [ha]
      refine if_neg fun h' => h'.2 ?_
      rw [Nat.add_sub_cancel' h, hLd]
      exact hR0 _ _ hk
  · rcases used k i h1 h2 with h | h
    · rw [Nat.div_eq_of_lt h]; exact Nat.zero_le _
    · exact Nat.div_le_div_right h.2.2
  · exact (used k i h1 h2).imp_right fun h h' => h.1 (hψ4 k h')
  · rcases hBu k with h | h
    · exact Or.inl (hψ3 k h)
    · right
      simp only [sq]
      rw [hin, real_inner_self_eq_norm_sq, h, one_pow]
  · have hc : ∀ c : Fin r, (fun p => D p c) =ᵐ[inputs (m + 1) S] fun p =>
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range ((m + 1) * w), O (w + k) i * L i c) *
          ψ (w + k) p := by
      intro c
      have h1 := ha3 (WithLp.toLp 2 (Pi.single c 1))
      have h2 : ∑ i ∈ Finset.range n,
          (form (L (w + i)) (WithLp.toLp 2 (Pi.single c 1))) • a₀ i =
          ∑ k ∈ Finset.range n,
            (∑ i ∈ Finset.range ((m + 1) * w), O (w + k) i * L i c) • B (w + k) := by
        have h3 : ∀ i ∈ Finset.range n,
            (form (L (w + i)) (WithLp.toLp 2 (Pi.single c 1))) • a₀ i =
            ∑ k ∈ Finset.range n, (⟪b k, a i⟫_ℝ * L (w + i) c) • B (w + k) := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          have h4 : form (L (w + i)) (WithLp.toLp 2 (Pi.single c 1)) = L (w + i) c :=
            (show _ = Pi.single c 1 ⬝ᵥ L (w + i) from rfl).trans (single_one_dotProduct _ _)
          rw [h4]
          by_cases h5 : L (w + i) = 0
          · rw [h5, Pi.zero_apply, zero_smul]
            exact (Finset.sum_eq_zero fun k _ => by rw [mul_zero, zero_smul]).symm
          rw [← haa i hi' h5]
          conv_lhs => rw [hb6 i hi']
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hB1 _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, smul_smul, mul_comm]
        rw [Finset.sum_congr rfl h3, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        rw [hN, sum_skip]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [hO3 _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            Nat.add_sub_cancel_left]
        · intro i hi'
          by_cases h4 : L i = 0
          · rw [h4, Pi.zero_apply, mul_zero]
          · have h5 := hL0 i hi' h4
            rw [hO1 _ _ hi', if_neg (by omega), zero_mul]
      rw [h2] at h1
      have h6 := sum_ae (Finset.range n)
        (fun k => ∑ i ∈ Finset.range ((m + 1) * w), O (w + k) i * L i c) (fun k => B (w + k))
        (fun k => ψ (w + k)) fun k _ => (hψ2 (w + k)).symm
      rw [← h1] at h6
      have h7 : (lift hD.sq (WithLp.toLp 2 (Pi.single c 1)) : Lp ℝ 2 (inputs (m + 1) S))
          =ᵐ[inputs (m + 1) S] fun p => Pi.single c 1 ⬝ᵥ D p :=
        (memLp_dotProduct hD.sq (Pi.single c 1)).coeFn_toLp
      filter_upwards [h6, h7] with p h8 h9
      rw [← h8, h9, single_one_dotProduct]
    filter_upwards [ae_all_iff.2 hc] with p hp
    funext c
    rw [hp c, Finset.sum_apply]
    change _ = ∑ k ∈ Finset.range ((m + 1) * w),
      (ψ k p • ∑ i ∈ Finset.range ((m + 1) * w), O k i • L i) c
    conv_rhs => rw [hN]
    rw [sum_skip]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_comm, hN]
      rfl
    · intro k hk
      rw [hψ3 k (hB2 k hk), Pi.zero_apply, zero_smul, Pi.zero_apply]

end Access

#print axioms Access.frame_exists
