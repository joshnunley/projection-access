import Chance

/-! Theorem 3 of the paper: the largest sparse score with full access is `u + (1 + o(1)) √(p log(1/p))`,
the matching statements for samples, and the strict inclusion of the regions in every rank. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- The first coordinate of a vector. -/
def lead {r : ℕ} (x : Fin (r + 1) → ℝ) : Fin 1 → ℝ := fun _ => x 0

@[fun_prop] lemma measurable_lead {r : ℕ} : Measurable (lead : (Fin (r + 1) → ℝ) → _) := by
  unfold lead; fun_prop

lemma lead_id : (lead : (Fin (0 + 1) → ℝ) → Fin 1 → ℝ) = id := by
  funext x j
  rw [Subsingleton.elim j 0]; rfl

/-- First marginals are at least as close. -/
lemma W2_lead {r : ℕ} (μ ν : Measure (Fin (r + 1) → ℝ)) :
    W2 (μ.map lead) (ν.map lead) ≤ W2 μ ν := by
  refine le_of_forall_gt fun a ha => ?_
  obtain ⟨γ, h1, h2, h3⟩ := exists_cost ha
  have mm : Measurable fun q : (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) => (lead q.1, lead q.2) := by
    fun_prop
  refine (W2_le_cost (γ.map fun q => (lead q.1, lead q.2)) ?_ ?_).trans_lt (lt_of_le_of_lt ?_ h3)
  · rw [Measure.map_map measurable_fst mm, ← h1, Measure.map_map measurable_lead measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd mm, ← h2, Measure.map_map measurable_lead measurable_snd]
    rfl
  · unfold cost
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [lintegral_map (by fun_prop) mm]
    refine lintegral_mono fun q => ENNReal.rpow_le_rpow ?_ (by norm_num)
    unfold elen
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have h4 : (lead q.1 - lead q.2) ⬝ᵥ (lead q.1 - lead q.2) =
        (q.1 - q.2) 0 * (q.1 - q.2) 0 := by simp [dotProduct, lead]
    rw [h4]
    exact Finset.single_le_sum (f := fun i => (q.1 - q.2) i * (q.1 - q.2) i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0)

section score
variable {r : ℕ} {p a : ℝ}

instance : MeasurableSpace (Option Bool) := ⊤

instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩

/-- The law of the group of a row. -/
noncomputable def groupLaw (p : ℝ) : Measure (Option Bool) :=
  ∑ γ, ENNReal.ofReal (prior p γ) • Measure.dirac γ

lemma prior_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (γ : Option Bool) : 0 ≤ prior p γ := by
  rcases γ with _ | b
  · simp only [prior]; linarith
  · simp only [prior]; linarith

lemma groupLaw_prob (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (groupLaw p) := by
  refine ⟨?_⟩
  rw [groupLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => prior_nonneg h0 h1 γ, prior_sum, ENNReal.ofReal_one]

lemma integral_groupLaw (h0 : 0 ≤ p) (h1 : p ≤ 1) (F : Option Bool → ℝ) :
    ∫ γ, F γ ∂(groupLaw p) = ∑ γ, prior p γ * F γ := by
  rw [groupLaw, integral_finsetSum_measure fun γ _ =>
    (Integrable.of_finite (μ := Measure.dirac γ)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (prior_nonneg h0 h1 γ),
    smul_eq_mul]

/-- The mixture as the law of a group and an independent Gaussian vector. -/
lemma threeNormal_joint (h0 : 0 ≤ p) (h1 : p ≤ 1) : threeNormal r p a =
    ((groupLaw p).prod (gv (Fin (r + 1)))).map fun q => q.2 + hoist r (a / √p) q.1 := by
  have := groupLaw_prob h0 h1
  have mm : Measurable fun q : Option Bool × (Fin (r + 1) → ℝ) => q.2 + hoist r (a / √p) q.1 :=
    measurable_snd.add ((measurable_of_countable (hoist r (a / √p))).comp measurable_fst)
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply mm hA, Measure.prod_apply (mm hA), groupLaw, lintegral_finsetSum_measure,
    threeNormal, mix, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply,
    Measure.map_apply (by fun_prop) hA]
  rfl

/-- The first coordinate of the mixture has score at least `a`. -/
lemma threeNormal_score (h0 : 0 < p) (h1 : p ≤ 1) :
    a ≤ score p ((threeNormal r p a).map lead) := by
  have pg := groupLaw_prob h0.le h1
  set P := (groupLaw p).prod (gv (Fin (r + 1))) with hP
  set b := a / √p with hb
  have mh : Measurable fun q : Option Bool × (Fin (r + 1) → ℝ) => q.2 + hoist r b q.1 :=
    measurable_snd.add ((measurable_of_countable (hoist r b)).comp measurable_fst)
  let Y : Option Bool × (Fin (r + 1) → ℝ) → Fin 1 → ℝ := fun q => lead (q.2 + hoist r b q.1)
  have mY : Measurable Y := measurable_lead.comp mh
  have e1 : (threeNormal r p a).map lead = P.map Y := by
    rw [threeNormal_joint h0.le h1, Measure.map_map measurable_lead mh]; rfl
  let W : Option Bool × (Fin (r + 1) → ℝ) → ℝ := fun q => |val q.1|
  have mv : Measurable fun q : Option Bool × (Fin (r + 1) → ℝ) => val q.1 :=
    (measurable_of_countable val).comp measurable_fst
  have mW : Measurable W := by unfold W; fun_prop
  have hv : ∀ γ, |val γ| = 0 ∨ |val γ| = 1 := fun γ => by
    rcases γ with _ | b
    · simp [val]
    · cases b <;> simp [val]
  have hW : ∀ q, 0 ≤ W q ∧ W q ≤ 1 := fun q => by
    rcases hv q.1 with h | h <;> simp only [W, h] <;> norm_num
  have eY : ∀ q, Y q 0 = q.2 0 + b * val q.1 := fun q => by
    simp [Y, lead, hoist]
  have ig : Integrable (fun x : Fin (r + 1) → ℝ => x 0) (gv (Fin (r + 1))) :=
    ((memLp_pi_iff.1 gv_memLp) 0).integrable (by norm_num)
  have ig0 : ∫ x : Fin (r + 1) → ℝ, x 0 ∂(gv (Fin (r + 1))) = 0 := by
    have h2 := (measurePreserving_eval (fun _ : Fin (r + 1) => gaussianReal 0 1) 0)
    have h3 := integral_map (μ := gv (Fin (r + 1))) (φ := fun x => x 0)
      (measurable_pi_apply 0).aemeasurable (f := fun y : ℝ => y) (by fun_prop)
    rw [← h3]
    have h4 : (gv (Fin (r + 1))).map (fun x => x 0) = gaussianReal 0 1 := h2.map_eq
    rw [h4]
    simp
  have i1 : Integrable (fun q : Option Bool × (Fin (r + 1) → ℝ) => q.2 0) P := ig.comp_snd _
  have i2 : ∀ F : Option Bool → ℝ,
      Integrable (fun q : Option Bool × (Fin (r + 1) → ℝ) => F q.1) P := fun F =>
    (Integrable.of_finite (μ := groupLaw p) (f := F)).comp_fst _
  have iF : ∀ F : Option Bool → ℝ, ∫ q, F q.1 ∂P = ∑ γ, prior p γ * F γ := fun F => by
    have h2 := integral_prod_mul (μ := groupLaw p) (ν := gv (Fin (r + 1))) F (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h2
    rw [hP, h2, integral_groupLaw h0.le h1]
  have iY : Integrable (fun q => Y q 0) P := by
    simp_rw [eY]
    exact i1.add (i2 fun γ => b * val γ)
  have hp : ∫ q, W q ∂P = p := by
    rw [iF fun γ => |val γ|]
    simp [prior, val, Fintype.sum_option]
  have h2 := joint_weight mY iY mW hW hp h0
  rw [← e1] at h2
  have i3 : Integrable (fun q : Option Bool × (Fin (r + 1) → ℝ) => val q.1 * q.2 0) P :=
    (Integrable.of_finite (μ := groupLaw p) (f := val)).mul_prod ig
  have h3 : ∫ q, Y q 0 * val q.1 ∂P = b * p := by
    have h4 : ∀ q : Option Bool × (Fin (r + 1) → ℝ),
        Y q 0 * val q.1 = val q.1 * q.2 0 + b * (val q.1 * val q.1) := fun q => by rw [eY]; ring
    simp_rw [h4]
    rw [integral_add i3 (i2 fun γ => b * (val γ * val γ)), hP,
      integral_prod_mul (μ := groupLaw p) (ν := gv (Fin (r + 1))) val (fun x => x 0), ig0, mul_zero,
      zero_add, ← hP, iF fun γ => b * (val γ * val γ)]
    simp [prior, val, Fintype.sum_option]
    ring
  have h4 : ∫ q, Y q 0 * val q.1 ∂P ≤ ∫ q, |Y q 0| * W q ∂P := by
    refine integral_mono ?_ (integrable_mul_weight iY.abs mW.aestronglyMeasurable hW) fun q => ?_
    · have h5 : ∀ q : Option Bool × (Fin (r + 1) → ℝ),
          Y q 0 * val q.1 = val q.1 * q.2 0 + b * (val q.1 * val q.1) := fun q => by rw [eY]; ring
      simp_rw [h5]
      exact i3.add (i2 fun γ => b * (val γ * val γ))
    · simp only [W]
      rw [← abs_mul]
      exact le_abs_self _
  rw [h3] at h4
  have sp : 0 < √p := Real.sqrt_pos.2 h0
  have h5 : b * p = √p * a := by
    rw [hb]
    nth_rw 2 [← Real.mul_self_sqrt h0.le]
    field_simp
  rw [h5] at h4
  exact le_of_mul_le_mul_left (h4.trans h2) sp

end score

section limits
variable {u : ℝ} {n d : ℕ → ℕ}

/-- A displacement below the gain costs less than the entropy of the signed choices. -/
lemma rate_loses {β : ℝ} (hu : 0 < u) (hβ0 : 0 < β) (hβ : β < 1) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    0 < ((u + β * gain p) / u) ^ 2 - 1 ∧ ((u + β * gain p) / u) ^ 2 - 1 ≤ 1 / 2 ∧
      u ^ 2 * (((u + β * gain p) / u) ^ 2 - 1) ^ 2 / 4 < p * (Real.log (1 / p) - 1) := by
  have hβ2 : β ^ 2 < 1 := by nlinarith
  obtain ⟨η, hη0, hη1⟩ : ∃ η : ℝ, 0 < η ∧ β ^ 2 * (1 + η) < 1 - η := by
    refine ⟨(1 - β ^ 2) / (2 * (β ^ 2 + 1)), by apply div_pos <;> nlinarith, ?_⟩
    have h2 : (1 - β ^ 2) / (2 * (β ^ 2 + 1)) * (β ^ 2 + 1) = (1 - β ^ 2) / 2 := by field_simp
    nlinarith
  have t1 : Tendsto (fun p => β * gain p / u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_gain.const_mul β).div_const u
  have e1 := t1.eventually (gt_mem_nhds (show 0 < min (η / 2) (1 / 8) by positivity))
  have e2 := tendsto_log_inv.eventually (eventually_gt_atTop (1 / η))
  filter_upwards [e1, e2, small_range] with p h1 h2 hp
  have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  set y := β * gain p / u with hy
  set L := Real.log (1 / p) with hL
  have y0 : 0 < y := by positivity
  have hy1 : y < 1 / 8 := h1.trans_le (min_le_right _ _)
  have hy2 : y < η / 2 := h1.trans_le (min_le_left _ _)
  have e : (u + β * gain p) / u = 1 + y := by rw [hy]; field_simp
  rw [e]
  have h4 : u ^ 2 * y ^ 2 = β ^ 2 * (p * L) := by
    rw [hL, ← gain_sq hp.1 hp.2, hy]; field_simp
  have h5 : 1 < η * L := by
    have := (div_lt_iff₀ hη0).1 h2; linarith
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [mul_nonneg hη0.le (neg_nonneg.2 (not_lt.1 h))]
  have hpL : 0 < p * L := mul_pos hp.1 hL0
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have h6 : (1 + y / 2) ^ 2 ≤ 1 + η := by nlinarith
  calc u ^ 2 * ((1 + y) ^ 2 - 1) ^ 2 / 4 = u ^ 2 * y ^ 2 * (1 + y / 2) ^ 2 := by ring
    _ ≤ u ^ 2 * y ^ 2 * (1 + η) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = β ^ 2 * (1 + η) * (p * L) := by rw [h4]; ring
    _ < (1 - η) * (p * L) := mul_lt_mul_of_pos_right hη1 hpL
    _ < p * (L - 1) := by nlinarith [mul_lt_mul_of_pos_left h5 hp.1]

/-- **Proposition 8.** For `0 < β < 1` and small fixed `p` the mixture of three Gaussian laws with
displacement `u + β √(p log (1/p))` can be fitted by unrestricted frames, in every rank. -/
theorem explicit_fit {β : ℝ} (hu : 0 < u) (hβ0 : 0 < β) (hβ : β < 1) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ r : ℕ,
      threeNormal r p (u + β * gain p) ∈ free (r + 1) n d := by
  filter_upwards [rate_loses hu hβ0 hβ, small_range] with p ⟨h1, h2, h3⟩ hp n d hg r
  have g0 : 0 ≤ gain p := Real.sqrt_nonneg _
  refine threeNormal_free hu hp.1 hp.2 h1 h2 (by positivity) ?_ h3 hg
  field_simp
  ring

/-- Every law that unrestricted frames can fit has a small score. -/
theorem free_upper {δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ ν ∈ free 1 n d, score p ν ≤ u + (1 + δ) * gain p := by
  filter_upwards [extreme_upper hu (half_pos hδ), small_range] with p h1 hp n d hg ν hν
  have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  obtain ⟨pν, hν⟩ := hν
  have h2 := (h1 hg).add (hν (δ / 2 * gain p) (by positivity))
  rw [add_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin (n k)) (Fin (d k)) ℝ,
      X ∉ {X | ∃ Q : Matrix (Fin (d k)) (Fin 1) ℝ, Qᵀ * Q = 1 ∧
        u + (1 + δ / 2) * gain p < score p (rowLaw (X * Q))} ∪
      {X | ¬FitsWithin X ν (δ / 2 * gain p)} := by
    by_contra h
    push Not at h
    have h3 := (measure_mono (μ := gmat (Fin (n k)) (Fin (d k)))
      fun X (_ : X ∈ Set.univ) => h X).trans (measure_union_le _ _)
    rw [measure_univ] at h3
    exact absurd hk (not_lt.2 h3)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_not] at hX
  obtain ⟨h3, Q, hQ, h4⟩ := hX
  have pr := rowLaw_prob (hg.pos k) (X * Q)
  have h5 := score_lipschitz hp.1 hp.2.le (rowLaw_integrable (hg.pos k) (X * Q))
    (show 0 ≤ δ / 2 * gain p by positivity) ((W2_symm _ _).le.trans h4.le)
  linarith [h3 Q hQ]

/-- **Theorem 3, unrestricted region.** The largest score of a law that unrestricted frames can fit
is `u + (1 + o(1)) √(p log (1/p))`. -/
theorem free_score (hu : 0 < u) (hg : Growing n d u) :
    Tendsto (fun p => (sSup (score p '' free 1 n d) - u) / gain p) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set β := (max a 0 + 1) / 2 with hβ
    have b0 : 0 < β := by have := le_max_right a 0; rw [hβ]; linarith
    have b1 : β < 1 := by have := max_lt ha zero_lt_one; rw [hβ]; linarith
    have b2 : a < β := by
      have h1 := max_lt ha zero_lt_one
      have h2 := le_max_left a 0
      rw [hβ]; linarith
    filter_upwards [explicit_fit hu b0 b1, free_upper hu zero_lt_one, small_range] with p h1 h2 hp
    have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
      (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
    have h3 := threeNormal_score (r := 0) (a := u + β * gain p) hp.1 hp.2.le
    rw [lead_id, Measure.map_id] at h3
    have h4 : score p (threeNormal 0 p (u + β * gain p)) ≤ sSup (score p '' free 1 n d) :=
      le_csSup ⟨_, by rintro _ ⟨ν, hν, rfl⟩; exact h2 hg ν hν⟩ ⟨_, h1 hg 0, rfl⟩
    rw [lt_div_iff₀ g0]
    have h5 := mul_lt_mul_of_pos_right b2 g0
    linarith
  · have hδ : 0 < (a - 1) / 2 := by linarith
    filter_upwards [explicit_fit hu (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num),
      free_upper hu hδ, small_range] with p h1 h2 hp
    have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
      (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
    have h4 : sSup (score p '' free 1 n d) ≤ u + (1 + (a - 1) / 2) * gain p :=
      csSup_le ⟨_, _, h1 hg 0, rfl⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact h2 hg ν hν)
    rw [div_lt_iff₀ g0]
    have h5 : (1 + (a - 1) / 2) * gain p < a * gain p :=
      mul_lt_mul_of_pos_right (by linarith) g0
    linarith

/-- The largest score over all frames for one sample. -/
noncomputable def sampleMax {n d : ℕ} (p : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  sSup {t | ∃ Q : Matrix (Fin d) (Fin 1) ℝ, Qᵀ * Q = 1 ∧ t = score p (rowLaw (X * Q))}

/-- **Theorem 3, samples, unrestricted.** For small fixed `p` the largest score over all frames
differs from `u + √(p log (1/p))` by at most `δ √(p log (1/p))`, with probability tending to one. -/
theorem sample_score {δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) : ∀ᶠ p : ℝ in 𝓝[>] 0,
    ∀ {n d : ℕ → ℕ}, Growing n d u → Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | δ * gain p < |sampleMax p X - (u + gain p)|}) atTop (𝓝 0) := by
  set β := max (1 - δ / 2) (1 / 2) with hβ
  have b0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have b1 : β < 1 := max_lt (by linarith) (by norm_num)
  have b2 : 1 - δ / 2 ≤ β := le_max_left _ _
  filter_upwards [explicit_fit hu b0 b1, extreme_upper hu hδ, small_range] with p h1 h2 hp n d hg
  have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  have h3 := (h2 hg).add ((h1 hg 0).2 (δ / 2 * gain p) (by positivity))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_not] at h
  obtain ⟨h4, Q, hQ, h5⟩ := h
  have pr := rowLaw_prob (hg.pos k) (X * Q)
  have pw : IsProbabilityMeasure (threeNormal 0 p (u + β * gain p)) := (h1 hg 0).1
  have h6 := score_lipschitz (μ := threeNormal 0 p (u + β * gain p)) hp.1 hp.2.le
    (rowLaw_integrable (hg.pos k) (X * Q))
    (show 0 ≤ δ / 2 * gain p by positivity) ((W2_symm _ _).le.trans h5.le)
  have h7 := threeNormal_score (r := 0) (a := u + β * gain p) hp.1 hp.2.le
  rw [lead_id, Measure.map_id] at h7
  have up : ∀ t ∈ {t | ∃ Q : Matrix (Fin (d k)) (Fin 1) ℝ, Qᵀ * Q = 1 ∧
      t = score p (rowLaw (X * Q))}, t ≤ u + (1 + δ) * gain p := by
    rintro _ ⟨Q, hQ, rfl⟩; exact h4 Q hQ
  have h8 : score p (rowLaw (X * Q)) ≤ sampleMax p X := le_csSup ⟨_, up⟩ ⟨Q, hQ, rfl⟩
  have h9 : sampleMax p X ≤ u + (1 + δ) * gain p := csSup_le ⟨_, Q, hQ, rfl⟩ up
  have h10 := mul_le_mul_of_nonneg_right b2 g0.le
  have h11 : |sampleMax p X - (u + gain p)| ≤ δ * gain p := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  exact absurd (show δ * gain p < |sampleMax p X - (u + gain p)| from hX) (not_lt.2 h11)

end limits

section inclusion
variable {r : ℕ} {u : ℝ} {n d : ℕ → ℕ}

/-- Procedures that return only the first axis. -/
def Procedure.head {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ}
    (P : Procedure Ω n d w (r + 1)) : Procedure Ω n d w 1 where
  forward := P.forward
  backward := P.backward
  frame h := fun j _ => P.frame h j 0
  forward_meas := P.forward_meas
  backward_meas := P.backward_meas
  frame_meas := measurable_matrix fun i _ => measurable_entry P.frame_meas i 0
  orth h := by
    have h1 := congrFun (congrFun (P.orth h) 0) 0
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq] at *
    exact h1

lemma Procedure.head_replies {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ}
    (P : Procedure Ω n d w (r + 1)) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) :
    P.head.replies ω X j = P.replies ω X j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Procedure.replies, ih]; rfl

lemma Procedure.head_fitted {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ}
    (P : Procedure Ω n d w (r + 1)) (m : ℕ) (x : Ω × Matrix (Fin n) (Fin d) ℝ) :
    P.head.fitted m x = (P.fitted m x).map lead := by
  unfold Procedure.fitted rowLaw
  rw [Measure.map_map measurable_lead (measurable_of_countable _)]
  congr 1
  funext i j
  simp only [Function.comp_apply, lead, Matrix.mul_apply, Procedure.output, P.head_replies]
  rfl

/-- The region is attained along any growing dimensions. -/
lemma region_fits (hg : Growing n d u) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∃ N : ℕ, (∀ k, r ≤ d (k + N)) ∧ Growing (fun k => n (k + N)) (fun k => d (k + N)) u ∧
      ∀ ε > (0 : ℝ), ∃ (m : ℕ) (P : ∀ k, Procedure Unit (n (k + N)) (d (k + N)) r r),
        Tendsto (fun k => gmat (Fin (n (k + N))) (Fin (d (k + N)))
          {X | ENNReal.ofReal ε ≤ W2 ((P k).fitted m ((), X)) ν}) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.large.eventually (eventually_ge_atTop r))
  have h1 : ∀ k, r ≤ d (k + N) := fun k => hN _ (Nat.le_add_left _ _)
  have h2 : Growing (fun k => n (k + N)) (fun k => d (k + N)) u :=
    ⟨fun k => hg.pos _, (tendsto_add_atTop_iff_nat N).2 hg.large,
      (tendsto_add_atTop_iff_nat (f := fun k => √(d k / n k : ℝ)) N).2 hg.ratio⟩
  exact ⟨N, h1, h2, fun ε hε => products_attained h2 h1 hν hε⟩

/-- The restricted region lies in the unrestricted one. -/
theorem region_subset_free (hg : Growing n d u) : region r u ⊆ free r n d := by
  intro ν hν
  obtain ⟨N, -, -, h1⟩ := region_fits hg hν
  refine ⟨hν.1, fun ε hε => ?_⟩
  obtain ⟨m, P, h2⟩ := h1 ε hε
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => measure_mono fun X hX => ?_
  by_contra h3
  exact hX ⟨(P k).output m () X, (P k).orth _, not_le.1 h3⟩

/-- First marginals of restricted laws are restricted laws. -/
theorem region_lead (hg : Growing n d u) {ν : Measure (Fin (r + 1) → ℝ)}
    (hν : ν ∈ region (r + 1) u) : ν.map lead ∈ region 1 u := by
  have pν : IsProbabilityMeasure ν := hν.1
  have pν' : IsProbabilityMeasure (ν.map lead) :=
    Measure.isProbabilityMeasure_map measurable_lead.aemeasurable
  obtain ⟨N, -, h1, h2⟩ := region_fits hg hν
  refine ⟨pν', fun ε hε => ?_⟩
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e + ENNReal.ofReal e ≤ ε := by
    by_cases hi : ε = ∞
    · exact ⟨1, one_pos, by rw [hi]; exact le_top⟩
    · have h3 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hi
      refine ⟨ε.toReal / 2, by positivity, ?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_toReal hi]
  obtain ⟨m, P, h3⟩ := h2 e he0
  have h4 := products_confined (r := 1) h1 (m := fun _ => m) (w := fun _ => r + 1)
    ((tendsto_natCast_atTop_atTop.comp h1.large).const_div_atTop _) (fun _ => Measure.dirac ())
    (fun k => (P k).head) he0
  have h5 := h3.add h4
  rw [add_zero] at h5
  obtain ⟨k, hk⟩ := (h5.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have h6 : gmat (Fin (n (k + N))) (Fin (d (k + N))) {X |
      ENNReal.ofReal e ≤ distW2 ((P k).head.fitted m ((), X)) (region 1 u)} ≤
      ((Measure.dirac ()).prod (gmat (Fin (n (k + N))) (Fin (d (k + N)))))
        {x | ENNReal.ofReal e ≤ distW2 ((P k).head.fitted m x) (region 1 u)} := by
    rw [Measure.dirac_prod]
    exact Measure.le_map_apply (by fun_prop) _
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin (n (k + N))) (Fin (d (k + N))) ℝ,
      X ∉ {X | ENNReal.ofReal e ≤ W2 ((P k).fitted m ((), X)) ν} ∪
        {X | ENNReal.ofReal e ≤ distW2 ((P k).head.fitted m ((), X)) (region 1 u)} := by
    by_contra h
    push Not at h
    have h7 := (measure_mono (μ := gmat (Fin (n (k + N))) (Fin (d (k + N))))
      fun X (_ : X ∈ Set.univ) => h X).trans ((measure_union_le _ _).trans (add_le_add_right h6 _))
    rw [measure_univ] at h7
    exact absurd hk (not_lt.2 h7)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hX
  obtain ⟨h7, h8⟩ := hX
  have pf : IsProbabilityMeasure ((P k).head.fitted m ((), X)) := rowLaw_prob (h1.pos k) _
  rw [region, distW2_closure _ _ outputs_prob] at h8
  have h9 := distW2_triangle (ν.map lead) ((P k).head.fitted m ((), X)) (outputs 1 u)
  have h10 : W2 (ν.map lead) ((P k).head.fitted m ((), X)) ≤ W2 ((P k).fitted m ((), X)) ν := by
    rw [Procedure.head_fitted, W2_symm]
    exact W2_lead _ _
  have h11 : distW2 (ν.map lead) (outputs 1 u) < ε :=
    h9.trans_lt ((ENNReal.add_lt_add (h10.trans_lt h7) h8).trans_le heε)
  simpa only [distW2, iInf_lt_iff, exists_prop] using h11

/-- **Theorem 3, strict separation.** In every rank there are laws that unrestricted frames can fit
to every accuracy and that no restricted procedure can approach. -/
theorem region_strict (hu : 0 < u) (hg : Growing n d u) (hr : 1 ≤ r) :
    region r u ⊂ free r n d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine Set.ssubset_iff_exists.2 ⟨region_subset_free hg, ?_⟩
  have h2 : √2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h20 : 0 < √2 := Real.sqrt_pos.2 two_pos
  set β := (2 * √2 / 3 + 1) / 2 with hβ
  have b0 : 0 < β := by positivity
  have b1 : β < 1 := by rw [hβ]; linarith
  have hη : 0 < (1 - 2 * √2 / 3) / 4 := by linarith
  obtain ⟨p, ⟨h3, h4⟩, hp⟩ := (((explicit_fit hu b0 b1).and (region_upper hu hη)).and
    small_range).exists
  have g0 : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  refine ⟨threeNormal r p (u + β * gain p), h3 hg r, fun h5 => ?_⟩
  have h6 := h4 _ (region_lead hg h5)
  have h7 := threeNormal_score (r := r) (a := u + β * gain p) hp.1 hp.2.le
  have h8 : (2 * √2 / 3 + (1 - 2 * √2 / 3) / 4) * gain p < β * gain p :=
    mul_lt_mul_of_pos_right (by rw [hβ]; linarith) g0
  linarith

end inclusion

end Access

#print axioms Access.explicit_fit
#print axioms Access.free_score
#print axioms Access.sample_score
#print axioms Access.region_strict
