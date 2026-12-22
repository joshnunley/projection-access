import Fits
import Lottery
import Window
import Longest

/-! Proposition 8 of the paper in every rank: the explicit mixture can be fitted to every fixed
accuracy with probability tending to one by unrestricted frames. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- A bound for the probability that no frame fits, at fixed dimensions. -/
theorem miss_bound {n d d' r K : ℕ} {s L ε η U c : ℝ} {ν : Measure (Fin (r + 1) → ℝ)}
    (hd : d = d' + r) (hn : 0 < n) (hd0 : 0 < d') (hK : 0 < K) (hKn : K ≤ n) (hL : 0 ≤ L)
    (hlog : (K / n : ℝ) * Real.exp L ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2)
    (slack : d' * s ^ 2 / 4 ≤ K * (L - 1)) (hε : 0 < ε) (hη : 0 ≤ η)
    (hwin : 1 / 2 * Real.exp (-(d' * (c / 2))) ≤
      (gv (Fin d')).real {z | (1 + s) * d' ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ U})
    (hpush : ∀ (S : Finset (Fin n)) (σ : Fin n → Bool) (l : ℝ), S.card = K →
      Sparse.signed S σ ^ 2 ≤ 2 * S.card → 0 ≤ l → (1 + s) * d' ≤ l ^ 2 → l ^ 2 ≤ U →
      gm (Fin n) (Fin (r + 1))
        {G | ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt S σ) l G)) ν} ≤ 1 / 2) :
    (gmat (Fin n) (Fin d)).real {X | ¬FitsWithin X ν (ε + η)} ≤
      128 * (K + 1) * Real.exp (d' * (c - 2 * Sparse.single s) - 2 * η ^ 2 * n / Real.pi ^ 2) := by
  subst hd
  have hd' : (0 : ℝ) < d' := Nat.cast_pos.2 hd0
  have hl0 : 0 < (1 + s) * d' := by positivity
  set P := (gm (Fin n) (Fin d')).prod (gm (Fin n) (Fin r)) with hP
  set P₁ := 1 / 4 * Real.exp (-(d' * (c / 2))) with hP1
  -- one choice
  have one : ∀ S σ, S.card = K → Sparse.signed S σ ^ 2 ≤ 2 * S.card →
      P₁ ≤ P.real (Success d' r s ν (ENNReal.ofReal ε) S σ) := by
    intro S σ hS hσ
    have h1 := lucky (κ := Fin d') (r := r) (w := wt S σ) (L := (1 + s) * d') (U := U) (ν := ν)
      (e := ENNReal.ofReal ε) (δ := 1 / 2) hn (wt_unit σ (hS ▸ hK)) hl0 fun l l0 l1 l2 => by
        have h2 := hpush S σ l hS hσ l0 l1 l2
        have m1 : MeasurableSet {G : Fin n → Fin (r + 1) → ℝ |
            ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt S σ) l G)) ν} :=
          measurable_push _ _ (measurableSet_rows hn ν _)
        have h3 : {G : Fin n → Fin (r + 1) → ℝ |
            W2 (rowLaw (push (wt S σ) l G)) ν < ENNReal.ofReal ε} =
            {G | ENNReal.ofReal ε ≤ W2 (rowLaw (push (wt S σ) l G)) ν}ᶜ := by
          ext G; simp
        rw [h3, prob_compl_eq_one_sub m1]
        refine le_trans (le_of_eq ?_) (tsub_le_tsub_left h2 1)
        rw [one_div, ENNReal.one_sub_inv_two]
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul] at h2
    have h3 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
    rw [h3] at h2
    refine le_trans ?_ h2
    have h4 := mul_le_mul_of_nonneg_right hwin (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    refine le_trans (le_of_eq ?_) h4
    rw [hP1]; ring
  have h1 := some_success hn hK hKn hL hlog hs hs' slack (ν := ν) (e := ENNReal.ofReal ε)
    (P₁ := P₁) (by positivity) one
  set A := ⋃ c ∈ choices n K, Success d' r s ν (ENNReal.ofReal ε) c.1 c.2 with hA
  have mA : MeasurableSet A := Finset.measurableSet_biUnion _ fun c _ =>
    measurableSet_success hn ν _ c.1 c.2
  have h2 := fits_prob (ν := ν) hn mA hε hη fun x hx => by
    obtain ⟨c, -, h3⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨wt c.1 c.2, hl0.trans_le h3.1, h3.2⟩
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
  change P.real A * (gmat (Fin n) (Fin (d' + r))).real {X | ¬FitsWithin X ν (ε + η)} ≤ _ at h3
  set V := P.real A with hV
  set F := (gmat (Fin n) (Fin (d' + r))).real {X | ¬FitsWithin X ν (ε + η)} with hF
  have F0 : 0 ≤ F := measureReal_nonneg
  have e1 : P₁ ^ 2 = 1 / 16 * Real.exp (-(d' * c)) := by
    rw [hP1, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  rw [e1] at h1
  have h4 := mul_le_mul_of_nonneg_right h1 F0
  have h5 : Real.exp (-(d' * c)) * F ≤ 128 * (K + 1) * (Real.exp (-2 * d' * Sparse.single s) *
      Real.exp (-(2 * η ^ 2 * n / Real.pi ^ 2))) := by
    have h6 : 8 * ((K : ℝ) + 1) * Real.exp (-2 * d' * Sparse.single s) * (V * F) ≤
        8 * (K + 1) * Real.exp (-2 * d' * Sparse.single s) *
          Real.exp (-(2 * η ^ 2 * n / Real.pi ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  calc F = Real.exp (d' * c) * (Real.exp (-(d' * c)) * F) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (d' * c) * (128 * (K + 1) * (Real.exp (-2 * d' * Sparse.single s) *
      Real.exp (-(2 * η ^ 2 * n / Real.pi ^ 2)))) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = 128 * (K + 1) * (Real.exp (d' * c) * (Real.exp (-2 * d' * Sparse.single s) *
      Real.exp (-(2 * η ^ 2 * n / Real.pi ^ 2)))) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

/-- A window whose rate and width are nearly those of its lower end. -/
lemma window_choice {s a γ κ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hκ : 0 < κ) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ((1 + s) / (1 - τ) - 1) * (1 + τ) - Real.log ((1 + s) / (1 - τ)) <
        2 * Sparse.single s + γ ∧
      √((1 + τ) / (1 - τ) * a ^ 2) < |a| + κ := by
  have c1 : Tendsto (fun τ : ℝ => (1 + s) / (1 - τ)) (𝓝 0) (𝓝 ((1 + s) / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
  have c2 : Tendsto (fun τ : ℝ => 1 + τ) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  have c3 := ((c1.sub_const 1).mul c2).sub (c1.log (by positivity))
  have c4 : Tendsto (fun τ : ℝ => √((1 + τ) / (1 - τ) * a ^ 2)) (𝓝 0)
      (𝓝 √((1 + 0) / (1 - 0) * a ^ 2)) :=
    ((c2.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)).mul_const _).sqrt
  have b1 : ((1 + s) / (1 - 0) - 1) * (1 + 0) - Real.log ((1 + s) / (1 - 0)) <
      2 * Sparse.single s + γ := by
    rw [Sparse.single, sub_zero, div_one]; linarith
  have b2 : √((1 + 0) / (1 - 0) * a ^ 2) < |a| + κ := by
    rw [add_zero, sub_zero, div_one, one_mul, Real.sqrt_sq_eq_abs]; linarith
  have e1 := c3.eventually (gt_mem_nhds b1)
  have e2 := c4.eventually (gt_mem_nhds b2)
  have e3 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨τ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.filter_mono nhdsWithin_le_nhds).and
    (e2.filter_mono nhdsWithin_le_nhds)).and (e3.and self_mem_nhdsWithin)).exists.imp
      fun τ h => (⟨⟨h.1, h.2.1⟩, h.2.2⟩ : ((_ ∧ _) ∧ _) ∧ _)
  exact ⟨τ, h4, h3, h1, h2⟩

/-- **Proposition 8 in every rank.** When the rate of the displacement is below the entropy of the
signed choices, the explicit mixture can be fitted by unrestricted frames. -/
theorem threeNormal_free {r : ℕ} {u p s a : ℝ} (hu : 0 < u) (h0 : 0 < p) (h1 : p < 1) (hs : 0 < s)
    (hs' : s ≤ 1 / 2) (ha : 0 ≤ a) (has : a ^ 2 = u ^ 2 * (1 + s))
    (slack : u ^ 2 * s ^ 2 / 4 < p * (Real.log (1 / p) - 1)) {n d : ℕ → ℕ} (hg : Growing n d u) :
    threeNormal r p a ∈ free (r + 1) n d := by
  refine ⟨threeNormal_prob h0.le h1.le, fun ε₀ hε₀ => ?_⟩
  obtain ⟨ε, hε, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε + ε = ε₀ := ⟨ε₀ / 2, by positivity, by ring⟩
  rw [← hεε]
  have hπ := Real.pi_pos
  set L := Real.log (1 / p) with hL
  have L0 : 0 ≤ L := Real.log_nonneg ((one_le_div h0).2 h1.le)
  set γ := ε ^ 2 / (Real.pi ^ 2 * (u ^ 2 + 1)) with hγ
  have γ0 : 0 < γ := by positivity
  obtain ⟨τ, τ0, τ1, w1, w2⟩ := window_choice (a := a) hs γ0 (show 0 < ε / 16 by positivity)
  rw [abs_of_nonneg ha] at w2
  set m := (1 + s) / (1 - τ) with hm
  set c := (m - 1) * (1 + τ) - Real.log m with hc
  have hm1 : 1 ≤ m := (one_le_div (by linarith)).2 (by linarith)
  have hm2 : (1 - τ) * m = 1 + s := by
    rw [hm, mul_div_cancel₀ _ (by linarith)]
  obtain ⟨D, hD⟩ := window hm1 τ0 τ1
  -- sizes
  have hN := hg.rows hu
  have hN' : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 hN
  have n0 : ∀ k, (0 : ℝ) < n k := fun k => Nat.cast_pos.2 (hg.pos k)
  let K : ℕ → ℕ := fun k => ⌊p * n k⌋₊
  let d' : ℕ → ℕ := fun k => d k - r
  have hd' : ∀ᶠ k in atTop, d k = d' k + r ∧ D ≤ d' k ∧ 0 < d' k := by
    filter_upwards [hg.large.eventually (eventually_ge_atTop (r + D + 1))] with k hk
    simp only [d']
    omega
  have tK : Tendsto (fun k => (K k / n k : ℝ)) atTop (𝓝 p) := by
    have h2 : Tendsto (fun k => p - (n k : ℝ)⁻¹) atTop (𝓝 p) := by
      simpa using hN.inv_tendsto_atTop.const_sub p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun k => ?_) fun k => ?_
    · have h3 := (Nat.lt_floor_add_one (p * n k)).le
      have h4 := (n0 k).ne'
      simp only
      rw [le_div_iff₀ (n0 k), sub_mul, inv_mul_cancel₀ h4]
      linarith
    · exact (div_le_iff₀ (n0 k)).2 (Nat.floor_le (by have := n0 k; positivity))
  have td : Tendsto (fun k => (d' k / n k : ℝ)) atTop (𝓝 (u ^ 2)) := by
    have h2 : Tendsto (fun k => (d k / n k : ℝ) - r * (n k : ℝ)⁻¹) atTop (𝓝 (u ^ 2)) := by
      simpa using hg.ratio_sq.sub (hN.inv_tendsto_atTop.const_mul (r : ℝ))
    refine h2.congr' (hd'.mono fun k hk => ?_)
    have h3 : (d k : ℝ) = d' k + r := by exact_mod_cast hk.1
    rw [h3]; ring
  have eK : ∀ᶠ k in atTop, 0 < K k := by
    filter_upwards [tK.eventually (lt_mem_nhds h0)] with k hk
    have h2 := (lt_div_iff₀ (n0 k)).1 hk
    rw [zero_mul] at h2
    exact Nat.cast_pos.1 h2
  have eslack : ∀ᶠ k in atTop, d' k * s ^ 2 / 4 ≤ K k * (L - 1) := by
    have h2 : Tendsto (fun k => (d' k / n k : ℝ) * (s ^ 2 / 4) - K k / n k * (L - 1)) atTop
        (𝓝 (u ^ 2 * (s ^ 2 / 4) - p * (L - 1))) :=
      (td.mul_const _).sub (tK.mul_const _)
    filter_upwards [h2.eventually (gt_mem_nhds (show u ^ 2 * (s ^ 2 / 4) - p * (L - 1) < 0 by
      linarith))] with k hk
    have h3 := mul_neg_of_neg_of_pos hk (n0 k)
    have h4 : ((d' k / n k : ℝ) * (s ^ 2 / 4) - K k / n k * (L - 1)) * n k =
        d' k * s ^ 2 / 4 - K k * (L - 1) := by
      have := (n0 k).ne'
      field_simp
    linarith
  -- lengths in the window
  have elow : ∀ᶠ k in atTop, a - ε / 8 ≤ √((1 + s) * (d' k / n k : ℝ)) := by
    have h2 := (td.const_mul (1 + s)).sqrt
    rw [show (1 + s) * u ^ 2 = a ^ 2 by rw [has]; ring, Real.sqrt_sq ha] at h2
    exact (h2.eventually (lt_mem_nhds (show a - ε / 8 < a by linarith))).mono fun k hk => hk.le
  have ehigh : ∀ᶠ k in atTop, √((1 + τ) * m * (d' k / n k : ℝ)) ≤ a + ε / 8 := by
    have h2 := (td.const_mul ((1 + τ) * m)).sqrt
    rw [show (1 + τ) * m * u ^ 2 = (1 + τ) / (1 - τ) * a ^ 2 by rw [has, hm]; ring] at h2
    exact (h2.eventually (gt_mem_nhds (show _ < a + ε / 8 by linarith))).mono fun k hk => hk.le
  have epush := push_uniform (r := r) (a := a) h0 h1 hε hg.pos hN' eK tK
  have eratio : ∀ᶠ k in atTop, (d' k / n k : ℝ) ≤ u ^ 2 + 1 :=
    (td.eventually (gt_mem_nhds (show u ^ 2 < u ^ 2 + 1 by linarith))).mono fun k hk => hk.le
  -- the bound tends to zero
  set b := ε ^ 2 / Real.pi ^ 2 with hb
  have b0 : 0 < b := by positivity
  have lim : Tendsto (fun k => 128 * ((n k : ℝ) + 1) * Real.exp (-(b * n k))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 128 * (x + 1) * Real.exp (-(b * x))) atTop (𝓝 0) := by
      have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop b0)
      have h4 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop b0)
      have h5 := ((h3.const_mul b⁻¹).add h4).const_mul 128
      simp only [mul_zero, add_zero] at h5
      refine h5.congr fun x => ?_
      simp only [Function.comp_apply, id_eq, pow_one]
      field_simp
    exact h2.comp hN
  have lim' : Tendsto (fun k => ENNReal.ofReal (128 * ((n k : ℝ) + 1) * Real.exp (-(b * n k))))
      atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim'
    (Eventually.of_forall fun k => zero_le) ?_
  filter_upwards [hd', eK, eslack, elow, ehigh, epush, eratio] with k k1 k2 k3 k4 k5 k6 k7
  have hKn : (K k : ℝ) ≤ p * n k := Nat.floor_le (by have := n0 k; positivity)
  have hKn' : (K k : ℝ) ≤ n k := hKn.trans (mul_le_of_le_one_left (n0 k).le h1.le)
  have sn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 (n0 k)
  have h2 := miss_bound (ν := threeNormal r p a) (s := s) (L := L) (ε := ε) (η := ε)
    (U := (1 + τ) * m * d' k) (c := c) k1.1 (hg.pos k) k1.2.2 k2 (Nat.cast_le.1 hKn') L0 (by
      rw [hL, Real.exp_log (by positivity), mul_one_div, div_le_one h0]
      exact (div_le_iff₀ (n0 k)).2 hKn) hs.le hs' k3 hε hε.le (by
      have h3 := hD (d' k) k1.2.1
      rw [hm2] at h3
      refine le_trans (le_of_eq ?_) h3
      rw [hc]) (fun S σ l l1 l2 l3 l4 l5 => by
      refine k6 S σ l l1 l2 ?_
      have e1 : √(l ^ 2 / n k) = l / √(n k : ℝ) := by
        rw [Real.sqrt_div (sq_nonneg l), Real.sqrt_sq l3]
      rw [← e1]
      refine abs_le.2 ⟨?_, ?_⟩
      · have h3 : √((1 + s) * (d' k / n k : ℝ)) ≤ √(l ^ 2 / n k) := by
          refine Real.sqrt_le_sqrt ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right l4 (n0 k).le
        linarith
      · have h3 : √(l ^ 2 / n k) ≤ √((1 + τ) * m * (d' k / n k : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right l5 (n0 k).le
        linarith)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  have h3 : (d' k : ℝ) * (c - 2 * Sparse.single s) - 2 * ε ^ 2 * n k / Real.pi ^ 2 ≤
      -(b * n k) := by
    have h4 : (d' k : ℝ) ≤ (u ^ 2 + 1) * n k := (div_le_iff₀ (n0 k)).1 k7
    have h5 : (d' k : ℝ) * (c - 2 * Sparse.single s) ≤ (u ^ 2 + 1) * n k * γ :=
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h4 γ0.le)
    have h6 : (u ^ 2 + 1) * n k * γ = b * n k := by rw [hγ, hb]; field_simp
    have h7 : 2 * ε ^ 2 * n k / Real.pi ^ 2 = 2 * (b * n k) := by rw [hb]; ring
    linarith
  have h4 := Real.exp_le_exp.2 h3
  exact mul_le_mul (by linarith) h4 (Real.exp_pos _).le (by have := n0 k; positivity)

end Access

#print axioms Access.threeNormal_free
