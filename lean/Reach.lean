import Rows

/-! The algorithm of a plan brings the fitted law near the law aimed at, with probability
tending to one. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

lemma distW2_singleton {r : ℕ} (μ ν : Measure (Fin r → ℝ)) : distW2 μ {ν} = W2 μ ν := by
  simp [distW2]

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- On good transcripts with typical row data the output is near its target rows, uniformly in
the dimensions and in the transcript. -/
theorem output_uniform (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n d : ℕ, 0 < n →
    δ⁻¹ ≤ d → |√(d / n : ℝ) - u| ≤ δ → ∀ (ω : Fin n → unitInterval)
      (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ (data ω ξ) →
      (p.combine (rgt (p.machine ω) ξ))ᵀ * p.combine (rgt (p.machine ω) ξ) = 1 ∧
      (n : ℝ)⁻¹ * ∑ a, ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) -
          p.row u (data ω ξ a)) ⬝ᵥ
        ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) -
          p.row u (data ω ξ a)) ≤ ε := by
  by_contra hcon
  push Not at hcon
  let τ : ℕ → ℝ := fun t => ((t : ℝ) + 2)⁻¹
  have h0 : ∀ t, 0 < τ t := fun t => by positivity
  have h1 : ∀ t, τ t < 1 := fun t => inv_lt_one_of_one_lt₀ (by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith)
  choose n d hn hd hu ω ξ hG hT hbad using fun t => hcon (τ t) (h0 t) (h1 t)
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsq : ∀ {f : ℕ → ℝ} {x : ℝ}, (∀ t, |f t - x| ≤ τ t) → Tendsto f atTop (𝓝 x) := by
    intro f x h
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _) h hτ)
  have H : p.Track u τ ω ξ := by
    refine ⟨hG, hτ, Eventually.of_forall hn, ?_, hsq hu, fun k hk l hl hkl => ?_,
      fun k hk h => ?_⟩
    · refine tendsto_atTop.2 fun D => ?_
      filter_upwards [eventually_ge_atTop D] with t ht
      have h2 := hd t
      simp only [τ, inv_inv] at h2
      have h3 : (D : ℝ) ≤ t := by exact_mod_cast ht
      exact_mod_cast (show (D : ℝ) ≤ d t by linarith)
    · refine hsq fun t => ?_
      rw [sub_zero]
      exact ((hT t).1 k hk l hl hkl).le
    · exact hsq fun t => ((hT t).2.1 k hk h).le
  obtain ⟨t, h2, h3⟩ := (H.framed.and (H.output_near.eventually_lt_const hε)).exists
  exact absurd h3 (not_lt.2 (hbad t h2).le)

/-- The finite sample size grows with the number of columns when their ratio is controlled. -/
lemma rows_grow {n d N : ℕ} (hn : 0 < n) {u : ℝ} (hu : |√(d / n : ℝ) - u| ≤ 1)
    (hd : max 1 ((|u| + 1) ^ 2) * (N : ℝ) ≤ d) : N ≤ n := by
  have h1 := ratio_bound hn le_rfl hu
  have h2 : 0 < max 1 ((|u| + 1) ^ 2) := lt_max_of_lt_left one_pos
  exact_mod_cast le_of_mul_le_mul_left (hd.trans h1) h2

lemma measurableSet_typical (u δ : ℝ) {n : ℕ} (hn : 0 < n) :
    MeasurableSet {x : Fin n → Datum ((m + 1) * w) | ¬p.Typical u δ x} := by
  have hφ : ∀ k, Measurable (p.φ k) := fun k => (p.cont k).continuous.measurable
  have h1 : ∀ k l, Measurable fun x : Fin n → Datum ((m + 1) * w) =>
      ip (fun a => p.φ k (x a)) (fun a => p.φ l (x a)) := by
    intro k l
    unfold ip dotProduct
    fun_prop
  have h2 : Measurable fun (x : Fin n → Datum ((m + 1) * w)) (a : Fin n) => p.row u (x a) :=
    measurable_pi_iff.2 fun a => (p.measurable_row u).comp (measurable_pi_apply a)
  have h3 := h2 (measurableSet_far hn {p.law u} (ENNReal.ofReal δ))
  let A : ℕ → ℕ → Set (Fin n → Datum ((m + 1) * w)) := fun k l =>
    {x | |ip (fun a => p.φ k (x a)) (fun a => p.φ l (x a))| < δ}
  let B : ℕ → Set (Fin n → Datum ((m + 1) * w)) := fun k =>
    {x | |ip (fun a => p.φ k (x a)) (fun a => p.φ k (x a)) - 1| < δ}
  have hA : ∀ k l, MeasurableSet (A k l) := fun k l =>
    measurableSet_lt (measurable_abs.comp (h1 k l)) measurable_const
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_lt (measurable_abs.comp ((h1 k k).sub_const 1)) measurable_const
  have e : {x : Fin n → Datum ((m + 1) * w) | ¬p.Typical u δ x} =
      ((⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ l, ⋂ (_ : l < (m + 1) * w), ⋂ (_ : k ≠ l), A k l) ∩
        ((⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ (_ : p.φ k ≠ 0), B k) ∩
          ((fun (x : Fin n → Datum ((m + 1) * w)) (a : Fin n) => p.row u (x a)) ⁻¹'
            {Y | ENNReal.ofReal δ ≤ distW2 (rowLaw Y) {p.law u}})ᶜ))ᶜ := by
    ext x
    rw [Set.mem_compl_iff]
    refine not_congr ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
    · simp only [Set.mem_iInter]; exact h.1
    · simp only [Set.mem_iInter]; exact h.2.1
    · change ¬ENNReal.ofReal δ ≤ distW2 (rowLaw fun a => p.row u (x a)) {p.law u}
      rw [distW2_singleton]
      exact not_le.2 h.2.2
    · have := h.1; simp only [Set.mem_iInter] at this; exact this
    · have := h.2.1; simp only [Set.mem_iInter] at this; exact this
    · have h4 : ¬ENNReal.ofReal δ ≤ distW2 (rowLaw fun a => p.row u (x a)) {p.law u} := h.2.2
      rw [distW2_singleton] at h4
      exact not_le.1 h4
  rw [e]
  exact ((MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun l => .iInter fun _ =>
    .iInter fun _ => hA k l).inter ((MeasurableSet.iInter fun k => .iInter fun _ =>
      .iInter fun _ => hB k).inter h3.compl)).compl

variable {p} in
lemma Typical.mono {u δ δ' : ℝ} (h : δ ≤ δ') {n : ℕ} {x : Fin n → Datum ((m + 1) * w)}
    (hx : p.Typical u δ x) : p.Typical u δ' x :=
  ⟨fun k hk l hl hkl => (hx.1 k hk l hl hkl).trans_le h, fun k hk h0 => (hx.2.1 k hk h0).trans_le h,
    hx.2.2.trans_le (ENNReal.ofReal_le_ofReal h)⟩

/-- For fixed seeds, failure needs a bad transcript or untypical row data. -/
lemma fail_le {n d : ℕ} (hn : 0 < n) (hr : r ≤ d) (ω : Fin n → unitInterval) {u ε δ δ' : ℝ}
    (hε : 0 < ε) (hδ : δ' ≤ ε / 4)
    (hout : ∀ ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ), Good (p.machine ω) ((m + 1) * w) δ ξ →
      p.Typical u δ' (data ω ξ) →
      (p.combine (rgt (p.machine ω) ξ))ᵀ * p.combine (rgt (p.machine ω) ξ) = 1 ∧
      (n : ℝ)⁻¹ * ∑ a, ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) -
          p.row u (data ω ξ a)) ⬝ᵥ
        ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) -
          p.row u (data ω ξ a)) ≤ (ε / 4) ^ 2) :
    gmat (Fin n) (Fin d)
        {X | ENNReal.ofReal ε ≤ W2 ((p.procedure n hr).fitted m (ω, X)) (p.law u)} ≤
      noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} +
        noise (Fin n) (Fin d) {ξ | ¬p.Typical u δ' (data ω ξ)} := by
  set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
  set N := (m + 1) * w with hN
  have hE : MeasurableSet
      {X | ENNReal.ofReal ε ≤ W2 ((p.procedure n hr).fitted m (ω, X)) (p.law u)} := by
    have h1 := (p.procedure n hr).measurableSet_fitted hn m {p.law u} (ENNReal.ofReal ε)
    simp only [distW2_singleton] at h1
    exact measurable_prodMk_left h1
  have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹'
    {X | ENNReal.ofReal ε ≤ W2 ((p.procedure n hr).fitted m (ω, X)) (p.law u)})) (run_joint q N)
  rw [Measure.map_apply (by fun_prop) (measurable_snd hE),
    Measure.map_apply (by fun_prop) (measurable_snd hE)] at h1
  refine (le_of_eq h1).trans ?_
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
        (({ξ | ¬Good q N δ ξ} ∪ {ξ | ¬p.Typical u δ' (data ω ξ)}) ×ˢ Set.univ) := by
        refine measure_mono fun x hx => ⟨?_, Set.mem_univ _⟩
        by_contra hcon
        simp only [Set.mem_union, not_or] at hcon
        have hG : Good q N δ x.1 := not_not.1 hcon.1
        have hT : p.Typical u δ' (data ω x.1) := not_not.1 hcon.2
        obtain ⟨hF, hclose⟩ := hout x.1 hG hT
        have h2 : ENNReal.ofReal ε ≤
            W2 ((p.procedure n hr).fitted m (ω, fill (sim q x.1 N) x.2)) (p.law u) := hx
        rw [Procedure.fitted] at h2
        rw [p.output_known ω x.1 hr x.2] at h2
        have h3 := rowLaw_prob hn fun a => p.row u (data ω x.1 a)
        have h4 := h2.trans (W2_triangle _ (rowLaw fun a => p.row u (data ω x.1 a)) _)
        have h5 := W2_rowLaw (fill (sim q x.1 N) x.2 * p.finish (rgt q x.1))
          (fun a => p.row u (data ω x.1 a)) hn
        have hrow : ∀ a, (fill (sim q x.1 N) x.2 * p.finish (rgt q x.1)) a =
            ∑ k ∈ Finset.range N, img q x.1 k a • p.c k := p.image_rows ω x.1 x.2 hF
        simp only [hrow] at h5
        have h6 := h4.trans (add_le_add (h5.trans (ENNReal.ofReal_le_ofReal
          (Real.sqrt_le_sqrt hclose))) (hT.2.2.le.trans (ENNReal.ofReal_le_ofReal hδ)))
        rw [Real.sqrt_sq (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
        linarith
    _ = noise (Fin n) (Fin d) ({ξ | ¬Good q N δ ξ} ∪ {ξ | ¬p.Typical u δ' (data ω ξ)}) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ _ := measure_union_le _ _

/-- **The algorithm of a plan succeeds.** In all large dimensions with the right ratio, the
fitted law is within `ε` of the law aimed at with probability at least `1 - η`. -/
theorem succeeds (u : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d : ℕ,
    0 < n → D₀ ≤ d → |√(d / n : ℝ) - u| ≤ κ → ∀ hr : r ≤ d,
      ((seeds n).prod (gmat (Fin n) (Fin d)))
        {x | ENNReal.ofReal ε ≤ W2 ((p.procedure n hr).fitted m x) (p.law u)} ≤
          ENNReal.ofReal η := by
  obtain ⟨δ, h0, h1, hout⟩ := p.output_uniform u (show 0 < (ε / 4) ^ 2 by positivity)
  set δ' := min δ (ε / 4) with hδ'
  have h0' : 0 < δ' := by positivity
  obtain ⟨κ₀, k0, D, hgood⟩ := good_event h0 h1 (le_max_left 1 ((|u| + 1) ^ 2))
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((p.typical_prob u h0').eventually_le_const hη2)
  have hexp : ∀ᶠ d : ℕ in atTop, Real.exp (-(κ₀ * d)) ≤ η / 2 := by
    have h2 : Tendsto (fun d : ℕ => Real.exp (-(κ₀ * d))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop k0)
    exact h2.eventually_le_const (by positivity)
  have hbig : ∀ x : ℝ, ∀ᶠ d : ℕ in atTop, x ≤ d := fun x =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (((((eventually_ge_atTop D).and hexp).and
    (hbig (((m + 1) * w : ℕ) / κ₀))).and (hbig δ⁻¹)).and (hbig (max 1 ((|u| + 1) ^ 2) * N)))
  refine ⟨δ, h0, D₀, fun n d hn hd hu hr => ?_⟩
  obtain ⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩ := hD₀ d hd
  have hE := (p.procedure n hr).measurableSet_fitted hn m {p.law u} (ENNReal.ofReal ε)
  simp only [distW2_singleton] at hE
  have hT := p.measurableSet_typical u δ' hn
  have hN' : N ≤ n := rows_grow hn (hu.trans h1.le) hd5
  rw [Measure.prod_apply hE]
  calc ∫⁻ ω, gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹'
        {x | ENNReal.ofReal ε ≤ W2 ((p.procedure n hr).fitted m x) (p.law u)}) ∂(seeds n) ≤
      ∫⁻ ω, (ENNReal.ofReal (η / 2) + noise (Fin n) (Fin d)
        {ξ | ¬p.Typical u δ' (data ω ξ)}) ∂(seeds n) := by
        refine lintegral_mono fun ω => ?_
        refine (p.fail_le hn hr ω hε (min_le_right _ _) fun ξ hG hT =>
          hout n d hn hd4 hu ω ξ hG (hT.mono (min_le_left _ _))).trans ?_
        gcongr
        refine (hgood n d _ hd1 (ratio_bound hn h1.le hu) ?_ _).trans
          (ENNReal.ofReal_le_ofReal hd2)
        rw [div_le_iff₀ k0] at hd3
        linarith
    _ = ENNReal.ofReal (η / 2) + ((seeds n).prod (noise (Fin n) (Fin d)))
        ((fun x => (data x.1 x.2 : Fin n → Datum ((m + 1) * w))) ⁻¹'
          {x | ¬p.Typical u δ' x}) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          Measure.prod_apply (measurable_data _ n d hT)]
        rfl
    _ = ENNReal.ofReal (η / 2) + (Measure.pi fun _ : Fin n => datum ((m + 1) * w))
        {x | ¬p.Typical u δ' x} := by
        rw [← data_law ((m + 1) * w) n d, Measure.map_apply (measurable_data _ n d) hT]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by gcongr; exact hN n hN'
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Plan

end Access

#print axioms Access.Plan.output_uniform
#print axioms Access.Plan.succeeds
