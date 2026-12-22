import Small

/-! Along any sequence of good transcripts whose row data are nearly orthonormal, the output
of the algorithm of a plan follows the target rows. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

/-- Orthogonalizing and normalizing a vector near a unit vector that is nearly orthogonal to
the earlier directions changes it by a negligible amount. -/
lemma normalize {T : Type*} {l : Filter T} {n : T → ℕ} (hn : ∀ᶠ t in l, 0 < n t) {k : ℕ}
    {b Φ : ℕ → ∀ t, Fin (n t) → ℝ} {y : ∀ t, Fin (n t) → ℝ}
    (h1 : ∀ i < k, Small l fun t => √(n t) • b i t - Φ i t) (hT : ∀ i < k, Tame l (Φ i))
    (h2 : ∀ i < k, Tendsto (fun t => ip (Φ i t) (Φ k t)) l (𝓝 0))
    (hy : Small l fun t => y t - Φ k t) (hΦ : Tendsto (fun t => ip (Φ k t) (Φ k t)) l (𝓝 1)) :
    Small l fun t => √(n t) • nrm ((1 - ∑ i ∈ Finset.range k, vecMulVec (b i t) (b i t)) *ᵥ y t) -
      Φ k t := by
  have hTk : Tame l (Φ k) := tame_of_tendsto hΦ
  set z : ∀ t, Fin (n t) → ℝ := fun t =>
    (1 - ∑ i ∈ Finset.range k, vecMulVec (b i t) (b i t)) *ᵥ y t with hz
  have hz1 : ∀ᶠ t in l, z t = y t - ∑ i ∈ Finset.range k,
      ip (√(n t) • b i t) (y t) • (√(n t) • b i t) := by
    filter_upwards [hn] with t ht
    have ht' : (0 : ℝ) < n t := by exact_mod_cast ht
    simp only [hz]
    rw [sub_mulVec, one_mulVec, sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul, ip, smul_dotProduct, smul_smul, smul_eq_mul]
    congr 1
    have := Real.mul_self_sqrt ht'.le
    field_simp
    rw [Real.sq_sqrt ht'.le]
  have hz2 : Small l fun t => z t - Φ k t := by
    have h3 : Small l fun t => ∑ i ∈ Finset.range k,
        ip (√(n t) • b i t) (y t) • (√(n t) • b i t) := by
      refine Small.sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      exact ((hT i hi').of_near (h1 i hi')).smul_small
        (ip_near (h1 i hi') (hT i hi') hy hTk (h2 i hi'))
    refine (hy.sub h3).congr ?_
    filter_upwards [hz1] with t ht
    rw [ht]; abel
  have hz3 : Tendsto (fun t => ip (z t) (z t)) l (𝓝 1) := ip_near hz2 hTk hz2 hTk hΦ
  have hc : Tendsto (fun t => (√(ip (z t) (z t)))⁻¹) l (𝓝 1) := by
    have := (hz3.sqrt).inv₀ (by simp)
    simpa using this
  have h4 : ∀ᶠ t in l, √(n t) • nrm (z t) = (√(ip (z t) (z t)))⁻¹ • z t := by
    filter_upwards [hn] with t ht
    have ht' : (0 : ℝ) < n t := by exact_mod_cast ht
    rw [nrm, smul_smul, ip, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv]
  have h5 : Small l fun t => (√(ip (z t) (z t)))⁻¹ • (z t - Φ k t) := hz2.smul hc
  have h6 : Small l fun t => ((√(ip (z t) (z t)))⁻¹ - 1) • Φ k t :=
    hTk.smul_small (by simpa using hc.sub_const 1)
  refine (h5.add h6).congr ?_
  filter_upwards [h4] with t ht
  rw [ht, smul_sub, sub_smul, one_smul]; abel

lemma img_unit {n d : ℕ} (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
    (k : ℕ) : (rgt q ξ k ⬝ᵥ rgt q ξ k) • img q ξ k = img q ξ k := by
  rcases rgt_unit q ξ k with h | h
  · rw [img_eq]; simp [h]
  · rw [h, one_smul]

/-- Seeds and Gaussian coordinates of all rows. -/
def data {K n d : ℕ} (ω : Fin n → unitInterval) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (a : Fin n) :
    Datum K := (ω a, fun k => (ξ k).2 a)

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- Whether a direction is used. -/
def Active (k : ℕ) : Prop := k < w ∨ p.φ k ≠ 0

section single
variable {n d : ℕ} (ω : Fin n → unitInterval) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

lemma lft_eq (k : ℕ) : lft (p.machine ω) ξ k = if k < w then 0 else
    nrm ((1 - ∑ i ∈ Finset.range k, vecMulVec (lft (p.machine ω) ξ i) (lft (p.machine ω) ξ i)) *ᵥ
      p.rows ω (fun l => img (p.machine ω) ξ l - √d • lft (p.machine ω) ξ l) k) := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  have hb : (q k).back = decide (w ≤ k) := rfl
  rw [lft, Query.left, hb]
  by_cases hk : k < w
  · rw [if_pos hk, if_neg (by simpa using hk)]
  · rw [if_neg hk, if_pos (by simpa using hk), ← sim_A]
    congr 2
    change p.rows ω (fun l => (sim q ξ k).2.2 *ᵥ (p.dirs ω (sim q ξ k).2.2 l).2 -
      √d • (p.dirs ω (sim q ξ k).2.2 l).1) k = _
    refine p.rows_congr ω fun l hl => ?_
    have hl' := hl.trans_le (block_le w k)
    rw [p.dirs_eq ω ξ l _ fun i hi => fits_sim q ξ (show i ≤ k by omega)]
    simp only
    rw [K_rgt q ξ hl', img_unit]

lemma idle_lft {k : ℕ} (hk : ¬p.Active k) : lft (p.machine ω) ξ k = 0 := by
  unfold Active at hk
  push Not at hk
  rw [lft_eq, if_neg (by omega)]
  have : p.rows ω (fun l => img (p.machine ω) ξ l - √d • lft (p.machine ω) ξ l) k = 0 := by
    funext a; simp [rows, hk.2]
  rw [this, mulVec_zero]
  simp [nrm]

lemma idle_rgt {k : ℕ} (hk : ¬p.Active k) : rgt (p.machine ω) ξ k = 0 := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  have h1 : lft q ξ k = 0 := p.idle_lft ω ξ hk
  unfold Active at hk
  push Not at hk
  have hb : (q k).back = true := by
    change decide (w ≤ k) = true
    simpa using hk.1
  rw [sum_gram, hb, if_pos rfl, h1]
  simp [ansL, nrm]

lemma idle_img {k : ℕ} (hk : ¬p.Active k) : img (p.machine ω) ξ k = 0 := by
  rw [← img_unit, p.idle_rgt ω ξ hk]; simp

lemma dot_axis {i j : ℕ} (hi : i < d) : axis d i ⬝ᵥ axis d j = if i = j then 1 else 0 := by
  rw [dotProduct, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
  · simp only [axis, if_true, one_mul]
  · intro b _ hb
    have : b.1 ≠ i := fun h => hb (Fin.ext h)
    simp [axis, this]
  · simp

/-- The first directions are coordinate directions. -/
lemma rgt_axis (hd : w ≤ d) {k : ℕ} (hk : k < w) : rgt (p.machine ω) ξ k = axis d k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
    have hb : (q k).back = false := by
      change decide (w ≤ k) = false
      simpa using hk
    have h1 : ∀ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l) *ᵥ axis d k = 0 := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      rw [ih l hl' (by omega), vecMulVec_mulVec, dot_axis (by omega), if_neg (by omega)]
      simp
    have h2 : (q k).x (sim q ξ k) = axis d k := rfl
    rw [sum_gram, hb, if_neg (by simp), h2, sub_mulVec, one_mulVec, sum_mulVec,
      Finset.sum_eq_zero h1, sub_zero, nrm, dot_axis (by omega)]
    simp

/-- A right direction found after a nonzero left direction is a unit vector. -/
lemma rgt_of_len {k : ℕ} (h : len (p.machine ω) ξ k ≠ 0) :
    rgt (p.machine ω) ξ k ⬝ᵥ rgt (p.machine ω) ξ k = 1 := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  refine (rgt_unit q ξ k).resolve_left fun h1 => h ?_
  have h2 := (q k).fresh_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k).1
  have h3 : (q k).dir (sim q ξ k) (ξ k).1 = 0 := h1
  rw [h3, smul_zero] at h2
  rw [len, Query.len, h2]
  simp

end single

/-- A sequence of good transcripts with nearly orthonormal row data. -/
structure Track {n d : ℕ → ℕ} (u : ℝ) (τ : ℕ → ℝ) (ω : ∀ t, Fin (n t) → unitInterval)
    (ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ)) : Prop where
  good : ∀ t, Good (p.machine (ω t)) ((m + 1) * w) (τ t) (ξ t)
  small : Tendsto τ atTop (𝓝 0)
  rows : ∀ᶠ t in atTop, 0 < n t
  cols : Tendsto d atTop atTop
  ratio : Tendsto (fun t => √(d t / n t : ℝ)) atTop (𝓝 u)
  orth : ∀ k < (m + 1) * w, ∀ l < (m + 1) * w, k ≠ l →
    Tendsto (fun t => ip (fun a => p.φ k (data (ω t) (ξ t) a))
      (fun a => p.φ l (data (ω t) (ξ t) a))) atTop (𝓝 0)
  unit : ∀ k < (m + 1) * w, p.φ k ≠ 0 →
    Tendsto (fun t => ip (fun a => p.φ k (data (ω t) (ξ t) a))
      (fun a => p.φ k (data (ω t) (ξ t) a))) atTop (𝓝 1)

namespace Track
variable {p} {n d : ℕ → ℕ} {u : ℝ} {τ : ℕ → ℝ} {ω : ∀ t, Fin (n t) → unitInterval}
  {ξ : ∀ t, ℕ → (Fin (d t) → ℝ) × (Fin (n t) → ℝ)} (h : p.Track u τ ω ξ)
include h

lemma tame {k : ℕ} (hk : k < (m + 1) * w) :
    Tame atTop fun t => fun a => p.φ k (data (ω t) (ξ t) a) := by
  by_cases h0 : p.φ k = 0
  · refine (small_zero (n := n)).tame.of_near ?_
    exact small_zero.congr (Eventually.of_forall fun t => by funext a; simp [h0])
  · exact tame_of_tendsto (h.unit k hk h0)

/-- Computed row functions are near the ideal ones once earlier noise is. -/
lemma rows_near {k : ℕ}
    (ih : ∀ l < k, p.Active l → Small atTop fun t =>
      (img (p.machine (ω t)) (ξ t) l - √(d t) • lft (p.machine (ω t)) (ξ t) l) - (ξ t l).2) :
    Small atTop fun t => p.rows (ω t) (fun l => img (p.machine (ω t)) (ξ t) l -
      √(d t) • lft (p.machine (ω t)) (ξ t) l) k - fun a => p.φ k (data (ω t) (ξ t) a) := by
  classical
  obtain ⟨M, hM⟩ := p.bdd k
  let E : ℕ → ∀ t, Fin (n t) → ℝ := fun l t => if l < k ∧ p.Active l then
    (img (p.machine (ω t)) (ξ t) l - √(d t) • lft (p.machine (ω t)) (ξ t) l) - (ξ t l).2 else 0
  have hE : ∀ l, Small atTop (E l) := by
    intro l
    by_cases hl : l < k ∧ p.Active l
    · refine (ih l hl.1 hl.2).congr (Eventually.of_forall fun t => ?_)
      simp only [E, if_pos hl]
    · refine small_zero.congr (Eventually.of_forall fun t => ?_)
      simp only [E, if_neg hl]
  have hS : Tendsto (fun t => ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t)) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range ((m + 1) * w)) fun l _ => hE l
    simpa using this
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, hC, hφ⟩ := uniform_sq (p.cont k) hM (half_pos hε)
  have h2 : ∀ᶠ t in atTop, C * ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t) < ε / 2 := by
    have := hS.const_mul C
    rw [mul_zero] at this
    exact this.eventually_lt_const (half_pos hε)
  filter_upwards [h2, h.rows] with t ht hn
  have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ip_nonneg _)]
  refine lt_of_le_of_lt ?_ (show ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w),
    ip (E l t) (E l t) < ε by linarith)
  have h3 : ∀ a, ((p.rows (ω t) (fun l => img (p.machine (ω t)) (ξ t) l -
      √(d t) • lft (p.machine (ω t)) (ξ t) l) k - fun a => p.φ k (data (ω t) (ξ t) a)) a) ^ 2 ≤
      ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), E l t a ^ 2 := by
    intro a
    set x : Fin ((m + 1) * w) → ℝ := fun l => (ξ t l).2 a with hx
    set y : Fin ((m + 1) * w) → ℝ := fun l => x l + (if l.1 < k / w * w then E l t a else 0) with hy
    have h4 : p.rows (ω t) (fun l => img (p.machine (ω t)) (ξ t) l -
        √(d t) • lft (p.machine (ω t)) (ξ t) l) k a = p.φ k (ω t a, y) := by
      refine p.past k _ _ _ fun l hl hA => ?_
      have hlk := hl.trans_le (block_le w k)
      have hc : l.1 < k ∧ p.Active l := ⟨hlk, hA⟩
      simp only [trim, hy, hx, E, if_pos hl, if_pos hc, Pi.sub_apply]
      ring
    rw [Pi.sub_apply, h4]
    refine (hφ (ω t a) y x).trans ?_
    gcongr
    rw [Finset.sum_range fun l => E l t a ^ 2]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [hy, add_sub_cancel_left]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg _
  rw [ip_sum]
  calc (n t : ℝ)⁻¹ * ∑ a, ((p.rows (ω t) (fun l => img (p.machine (ω t)) (ξ t) l -
        √(d t) • lft (p.machine (ω t)) (ξ t) l) k - fun a => p.φ k (data (ω t) (ξ t) a)) a) ^ 2 ≤
        (n t : ℝ)⁻¹ * ∑ a, (ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), E l t a ^ 2) := by
          gcongr with a; exact h3 a
    _ = ε / 2 + C * ∑ l ∈ Finset.range ((m + 1) * w), ip (E l t) (E l t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul, ← Finset.mul_sum,
        Finset.sum_comm]
      congr 1
      simp only [ip_sum]
      rw [← Finset.mul_sum]; ring

/-- The projection removed from a Gaussian column is negligible. -/
lemma shed_small {k : ℕ} (hk : k < (m + 1) * w) : Small atTop fun t =>
    ∑ i ∈ Finset.range (k + 1), (lft (p.machine (ω t)) (ξ t) i ⬝ᵥ (ξ t k).2) •
      lft (p.machine (ω t)) (ξ t) i := by
  refine small_of_le ?_ h.small
  filter_upwards [h.rows] with t hn
  have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
  have h1 := (h.good t).stair fun j => if j = k then 1 else 0
  have h2 : stair (lft (p.machine (ω t)) (ξ t)) (fun k => (ξ t k).2) ((m + 1) * w)
      (fun j => if j = k then 1 else 0) = ∑ i ∈ Finset.range (k + 1),
        (lft (p.machine (ω t)) (ξ t) i ⬝ᵥ (ξ t k).2) • lft (p.machine (ω t)) (ξ t) i := by
    rw [stair, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h => absurd (Finset.mem_range.2 hk) h
  have h3 : ∑ j ∈ Finset.range ((m + 1) * w), (if j = k then (1 : ℝ) else 0) ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · exact fun h => absurd (Finset.mem_range.2 hk) h
  rw [h2, h3, mul_one, Fintype.card_fin] at h1
  rw [ip, inv_mul_le_iff₀ hn', mul_comm]
  exact h1

omit h in
lemma small_scale {T : Type*} {l : Filter T} {n : T → ℕ} {a Φ : ∀ t, Fin (n t) → ℝ}
    (h1 : Small l fun t => a t - Φ t) (h2 : Tame l Φ) {c : T → ℝ} {u : ℝ}
    (hc : Tendsto c l (𝓝 u)) : Small l fun t => c t • a t - u • Φ t := by
  refine ((h1.smul hc).add (h2.smul_small (show Tendsto (fun t => c t - u) l (𝓝 0) by
    simpa using hc.sub_const u))).congr (Eventually.of_forall fun t => ?_)
  rw [smul_sub, sub_smul]; abel

/-- What the algorithm finds: each left direction follows its row function, each used right
direction is a unit vector, and its image is the noise shifted by the row function. -/
theorem follow (k : ℕ) (hk : k < (m + 1) * w) :
    (Small atTop fun t => √(n t) • lft (p.machine (ω t)) (ξ t) k -
      fun a => p.φ k (data (ω t) (ξ t) a)) ∧
    (p.Active k → (∀ᶠ t in atTop, rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ
        rgt (p.machine (ω t)) (ξ t) k = 1) ∧
      Small atTop fun t => img (p.machine (ω t)) (ξ t) k - ((ξ t k).2 +
        u • fun a => p.φ k (data (ω t) (ξ t) a))) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have himg : ∀ t, rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ rgt (p.machine (ω t)) (ξ t) k = 1 →
        img (p.machine (ω t)) (ξ t) k = len (p.machine (ω t)) (ξ t) k •
          lft (p.machine (ω t)) (ξ t) k + ((ξ t k).2 - ∑ i ∈ Finset.range (k + 1),
            (lft (p.machine (ω t)) (ξ t) i ⬝ᵥ (ξ t k).2) • lft (p.machine (ω t)) (ξ t) i) := by
      intro t ht
      rw [img_eq, ht, one_smul]
    by_cases hw : k < w
    · have h0 : p.φ k = 0 := p.first k hw
      have hl : ∀ t, lft (p.machine (ω t)) (ξ t) k = 0 := fun t => by rw [lft_eq, if_pos hw]
      have hr : ∀ᶠ t in atTop, rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ
          rgt (p.machine (ω t)) (ξ t) k = 1 := by
        filter_upwards [h.cols.eventually_ge_atTop w] with t ht
        rw [p.rgt_axis (ω t) (ξ t) ht hw, dot_axis (by omega), if_pos rfl]
      refine ⟨small_zero.congr (Eventually.of_forall fun t => ?_), fun _ => ⟨hr, ?_⟩⟩
      · rw [hl]; funext a; simp [h0]
      · refine (h.shed_small hk).neg.congr ?_
        filter_upwards [hr] with t ht
        rw [himg t ht, hl]
        funext a
        simp only [h0, smul_zero, zero_add, Pi.neg_apply, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply]
        ring
    by_cases h0 : p.φ k = 0
    · have hA : ¬p.Active k := fun h => h.elim hw fun h => h h0
      refine ⟨small_zero.congr (Eventually.of_forall fun t => ?_), fun h => absurd h hA⟩
      rw [p.idle_lft (ω t) (ξ t) hA]; funext a; simp [h0]
    -- noise found before
    have hnoise : ∀ l < k, p.Active l → Small atTop fun t =>
        (img (p.machine (ω t)) (ξ t) l - √(d t) • lft (p.machine (ω t)) (ξ t) l) -
          (ξ t l).2 := by
      intro l hl hA
      have hl' := hl.trans hk
      obtain ⟨h1, h2⟩ := ih l hl hl'
      have h3 := small_scale h1 (h.tame hl') h.ratio
      refine ((h2 hA).2.sub h3).congr ?_
      filter_upwards [h.rows] with t hn
      have hn' : (0 : ℝ) < n t := by exact_mod_cast hn
      have h4 : √(d t / n t : ℝ) * √(n t) = √(d t) := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
      rw [smul_smul, h4]; abel
    have hy := h.rows_near hnoise
    have h1 := normalize (k := k) (b := fun l t => lft (p.machine (ω t)) (ξ t) l)
      (Φ := fun l t a => p.φ l (data (ω t) (ξ t) a)) h.rows
      (fun i hi => (ih i hi (hi.trans hk)).1) (fun i hi => h.tame (hi.trans hk))
      (fun i hi => h.orth i (hi.trans hk) k hk hi.ne) hy (h.unit k hk h0)
    have h2 : Small atTop fun t => √(n t) • lft (p.machine (ω t)) (ξ t) k -
        fun a => p.φ k (data (ω t) (ξ t) a) := by
      refine h1.congr (Eventually.of_forall fun t => ?_)
      conv_rhs => rw [lft_eq, if_neg hw]
    -- the left direction does not vanish
    have h3 : ∀ᶠ t in atTop, lft (p.machine (ω t)) (ξ t) k ≠ 0 := by
      have h4 := ip_near h2 (h.tame hk) h2 (h.tame hk) (h.unit k hk h0)
      filter_upwards [h4.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht hz
      rw [hz] at ht
      norm_num [ip] at ht
    have h4 : ∀ᶠ t in atTop, |len (p.machine (ω t)) (ξ t) k - √(d t)| ≤ τ t * √(d t) := by
      filter_upwards [h3] with t ht
      simpa using (h.good t).len k hk ht
    have h5 : ∀ᶠ t in atTop, rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ
        rgt (p.machine (ω t)) (ξ t) k = 1 := by
      filter_upwards [h4, h.cols.eventually_gt_atTop 0,
        h.small.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with t ht hd hτ
      refine p.rgt_of_len (ω t) (ξ t) fun hz => ?_
      have hd' : 0 < √(d t : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
      rw [hz, zero_sub, abs_neg, abs_of_pos hd'] at ht
      nlinarith
    have h6 : Tendsto (fun t => len (p.machine (ω t)) (ξ t) k * (√(n t))⁻¹) atTop (𝓝 u) := by
      have e1 : Tendsto (fun t => τ t * √(d t / n t : ℝ)) atTop (𝓝 0) := by
        simpa using h.small.mul h.ratio
      have e2 : Tendsto (fun t => len (p.machine (ω t)) (ξ t) k * (√(n t))⁻¹ -
          √(d t / n t : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ e1
        filter_upwards [h4, h.rows] with t ht hn
        have hn' : (0 : ℝ) < √(n t) := Real.sqrt_pos.2 (by exact_mod_cast hn)
        rw [Real.norm_eq_abs, Real.sqrt_div (by positivity), div_eq_mul_inv, ← sub_mul, abs_mul,
          abs_of_pos (inv_pos.2 hn'), ← mul_assoc]
        gcongr
      simpa using e2.add h.ratio
    refine ⟨h2, fun _ => ⟨h5, ?_⟩⟩
    refine ((small_scale h2 (h.tame hk) h6).sub (h.shed_small hk)).congr ?_
    filter_upwards [h5, h.rows] with t ht hn
    have hn' : (0 : ℝ) < √(n t) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [himg t ht, smul_smul, inv_mul_cancel_right₀ hn'.ne']
    abel

/-- In the end the combination of right directions is orthonormal. -/
theorem framed : ∀ᶠ t in atTop, (p.combine (rgt (p.machine (ω t)) (ξ t)))ᵀ *
    p.combine (rgt (p.machine (ω t)) (ξ t)) = 1 := by
  have h1 : ∀ᶠ t in atTop, ∀ k ∈ Finset.range ((m + 1) * w), p.Active k →
      rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ rgt (p.machine (ω t)) (ξ t) k = 1 := by
    rw [Finset.eventually_all]
    intro k hk
    by_cases hA : p.Active k
    · filter_upwards [((h.follow k (Finset.mem_range.1 hk)).2 hA).1] with t ht _
      exact ht
    · exact Eventually.of_forall fun t h => absurd h hA
  filter_upwards [h1] with t ht
  rw [← p.frame]
  ext s s'
  rw [Matrix.mul_apply, Matrix.sum_apply]
  have e : ∀ a, (p.combine (rgt (p.machine (ω t)) (ξ t)))ᵀ s a *
      p.combine (rgt (p.machine (ω t)) (ξ t)) a s' =
      ∑ k ∈ Finset.range ((m + 1) * w), ∑ l ∈ Finset.range ((m + 1) * w),
        p.c k s * p.c l s' * (rgt (p.machine (ω t)) (ξ t) k a * rgt (p.machine (ω t)) (ξ t) l a) := by
    intro a
    rw [transpose_apply, combine, combine, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ l, ∑ a, p.c k s * p.c l s' * (rgt (p.machine (ω t)) (ξ t) k a *
      rgt (p.machine (ω t)) (ξ t) l a) = p.c k s * p.c l s' *
        (rgt (p.machine (ω t)) (ξ t) k ⬝ᵥ rgt (p.machine (ω t)) (ξ t) l) := by
    intro l; rw [← Finset.mul_sum]; rfl
  simp only [e2]
  rw [Finset.sum_eq_single k]
  · rw [vecMulVec_apply]
    by_cases hA : p.Active k
    · rw [ht k hk hA, mul_one]
    · unfold Active at hA
      push Not at hA
      rw [p.idle k hA.1 hA.2]; simp
  · intro l _ hl
    rw [rgt_orthogonal _ _ hl.symm, mul_zero]
  · exact fun h => absurd hk h

/-- The rows of the output are near the target rows in root mean square. -/
theorem output_near : Tendsto (fun t => (n t : ℝ)⁻¹ * ∑ a,
    ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine (ω t)) (ξ t) k a • p.c k) -
      p.row u (data (ω t) (ξ t) a)) ⬝ᵥ
    ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine (ω t)) (ξ t) k a • p.c k) -
      p.row u (data (ω t) (ξ t) a))) atTop (𝓝 0) := by
  classical
  -- one coordinate at a time
  have h1 : ∀ s : Fin r, Small atTop fun t => fun a =>
      ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine (ω t)) (ξ t) k a • p.c k) -
        p.row u (data (ω t) (ξ t) a)) s := by
    intro s
    have h2 : Small atTop fun t => ∑ k ∈ Finset.range ((m + 1) * w), p.c k s •
        (if p.Active k then img (p.machine (ω t)) (ξ t) k - ((ξ t k).2 +
          u • fun a => p.φ k (data (ω t) (ξ t) a)) else 0) := by
      refine Small.sum (a := fun k t => p.c k s • (if p.Active k then
        img (p.machine (ω t)) (ξ t) k - ((ξ t k).2 +
          u • fun a => p.φ k (data (ω t) (ξ t) a)) else 0)) fun k hk => ?_
      refine Small.smul ?_ tendsto_const_nhds
      by_cases hA : p.Active k
      · simp only [if_pos hA]
        exact ((h.follow k (Finset.mem_range.1 hk)).2 hA).2
      · simp only [if_neg hA]; exact small_zero
    refine h2.congr (Eventually.of_forall fun t => ?_)
    funext a
    rw [Finset.sum_apply, Pi.sub_apply, Finset.sum_apply, row, Finset.sum_apply,
      Finset.sum_range, Finset.sum_range, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (data (K := (m + 1) * w) (ω t) (ξ t) a).2 k = (ξ t k).2 a := rfl
    rw [hk]
    by_cases hA : p.Active k
    · rw [if_pos hA]
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      ring
    · rw [if_neg hA]
      unfold Active at hA
      push Not at hA
      rw [p.idle k hA.1 hA.2]; simp
  have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun s _ => h1 s
  rw [Finset.sum_const_zero] at h3
  refine h3.congr fun t => ?_
  simp only [ip, dotProduct]
  rw [← Finset.mul_sum, Finset.sum_comm]

end Track

end Plan

end Access

#print axioms Access.normalize
#print axioms Access.Plan.Track.rows_near
#print axioms Access.Plan.Track.follow
#print axioms Access.Plan.Track.output_near
