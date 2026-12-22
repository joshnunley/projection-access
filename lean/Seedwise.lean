import Summit

/-! Theorem 1 of the paper for noise-stable procedures with an independent seed. The rule with a
seed is reduced to the rule without one: by Markov's inequality most seeds give a rule which is
itself stable, and `Summit.stable_core` is uniform over such rules. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Access.Exposure Access.Grove

/-- **Theorem 1, confinement for noise-stable procedures.** The frame `Q k ω X` may depend on all
of the data and on a seed `ω` with an arbitrary law. The hypothesis `stable` is equation (NS) of
the paper: the mean square change of the frame, when the data are replaced by a copy with
correlation `ρ` and the seed is kept, tends to zero when first the size and then the correlation
goes to its limit. The rows of the output then approach the restricted region in probability. -/
theorem stable_confined {r : ℕ} {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)]
    (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ)
    (meas : ∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2)
    (orth : ∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1)
    (stable : Tendsto (fun ρ => limsup (fun k => ∫⁻ ω, defect (Q k ω) ρ ∂μ k) atTop)
      (𝓝[<] 1) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
      {x | ENNReal.ofReal ε ≤ distW2 (rowLaw (x.2 * Q k x.1 x.2)) (region r u)}) atTop (𝓝 0) := by
  refine tendsto_of_small fun δ hδ => ?_
  obtain ⟨η, η0, core⟩ := Summit.stable_core r hu hε (half_pos hδ)
  -- a correlation at which the mean square change is small in all large dimensions
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ k in atTop, ∫⁻ ω, defect (Q k ω) ρ ∂μ k ≤ ENNReal.ofReal (η * (δ / 2)) := by
    have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ),
        limsup (fun k => ∫⁻ ω, defect (Q k ω) ρ ∂μ k) atTop < ENNReal.ofReal (η * (δ / 2)) :=
      stable.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity))
    have h2 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨ρ, h3, h4⟩ := (h1.and h2).exists
    exact ⟨ρ, h4.1, h4.2, (eventually_lt_of_limsup_lt h3).mono fun k hk => hk.le⟩
  have qm : ∀ k ω, Measurable (Q k ω) := fun k ω => (meas k).comp measurable_prodMk_left
  -- the bound on the failure probability is uniform over the seeds with a small change
  have uniform : ∀ᶠ k in atTop, ∀ ω, defect (Q k ω) ρ ≤ ENNReal.ofReal η →
      gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k ω X)) (region r u)} <
          ENNReal.ofReal (δ / 2) := by
    classical
    have ne : ∀ k, Nonempty (Ω k) := fun k => nonempty_of_isProbabilityMeasure (μ k)
    obtain ⟨P, hP⟩ : ∃ P : ∀ k, Ω k → Prop, ∀ k ω, P k ω ↔
        defect (Q k ω) ρ ≤ ENNReal.ofReal η ∧ ENNReal.ofReal (δ / 2) ≤
          gmat (Fin (n k)) (Fin (d k))
            {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k ω X)) (region r u)} :=
      ⟨_, fun _ _ => Iff.rfl⟩
    -- a rule without a seed which takes a failing seed wherever there is one
    obtain ⟨R, hR⟩ : ∃ R : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ,
        ∀ k, ((∃ ω, P k ω) → ∃ ω, P k ω ∧ R k = Q k ω) ∧
          (Measurable (R k) ∧ (∀ X, (R k X)ᵀ * R k X = 1) ∧
            defect (R k) ρ ≤ ENNReal.ofReal η) := by
      refine Classical.axiomOfChoice (r := fun k (S : Matrix (Fin (n k)) (Fin (d k)) ℝ →
          Matrix (Fin (d k)) (Fin r) ℝ) => ((∃ ω, P k ω) → ∃ ω, P k ω ∧ S = Q k ω) ∧
        (Measurable S ∧ (∀ X, (S X)ᵀ * S X = 1) ∧ defect S ρ ≤ ENNReal.ofReal η)) fun k => ?_
      by_cases hk : ∃ ω, P k ω
      · obtain ⟨ω, hω⟩ := hk
        exact ⟨Q k ω, fun _ => ⟨ω, hω, rfl⟩, qm k ω, orth k ω, ((hP k ω).1 hω).1⟩
      · obtain ⟨ω⟩ := ne k
        refine ⟨fun _ => Q k ω 0, fun h => absurd h hk, measurable_const,
          fun _ => orth k ω 0, ?_⟩
        have zero : defect (fun _ : Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k ω 0) ρ = 0 := by
          simp [defect]
        rw [zero]
        exact zero_le
    filter_upwards [core ρ ρ0 ρ1 n d h R (Eventually.of_forall fun k => (hR k).2)] with k hk
    intro ω hω
    by_contra hc
    obtain ⟨ω', hω', e⟩ := (hR k).1 ⟨ω, (hP k ω).2 ⟨hω, not_lt.1 hc⟩⟩
    rw [e] at hk
    exact absurd ((hP k ω').1 hω').2 (not_le.2 hk)
  filter_upwards [hρ, uniform] with k hk hu'
  -- the seeds with a large change are rare
  have blur : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
      Matrix (Fin (n k)) (Fin (d k)) ℝ => ρ • p.1.2 + √(1 - ρ ^ 2) • p.2 := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun x => ?_
    have h1 : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
        Matrix (Fin (n k)) (Fin (d k)) ℝ => p.1.2 i x :=
      (measurable_pi_apply x).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp measurable_fst))
    have h2 : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
        Matrix (Fin (n k)) (Fin (d k)) ℝ => p.2 i x :=
      (measurable_pi_apply x).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (h1.const_mul ρ).add (h2.const_mul _)
  have dm : Measurable fun ω => defect (Q k ω) ρ := by
    have entry : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
        Matrix (Fin (n k)) (Fin (d k)) ℝ => ENNReal.ofReal (∑ x, ∑ c,
          (Q k p.1.1 p.1.2 x c -
            Q k p.1.1 (ρ • p.1.2 + √(1 - ρ ^ 2) • p.2) x c) ^ 2) := by
      have a : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
          Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k p.1.1 p.1.2 :=
        (meas k).comp measurable_fst
      have b : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) ×
          Matrix (Fin (n k)) (Fin (d k)) ℝ =>
            Q k p.1.1 (ρ • p.1.2 + √(1 - ρ ^ 2) • p.2) :=
        (meas k).comp (Measurable.prodMk (measurable_fst.comp measurable_fst) blur)
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun x _ =>
        Finset.measurable_sum _ fun c _ => Measurable.pow_const (Measurable.sub ?_ ?_) 2)
      · exact (measurable_pi_apply c).comp ((measurable_pi_apply x).comp a)
      · exact (measurable_pi_apply c).comp ((measurable_pi_apply x).comp b)
    exact (entry.lintegral_prod_right'
      (ν := gmat (Fin (n k)) (Fin (d k)))).lintegral_prod_right'
      (ν := gmat (Fin (n k)) (Fin (d k)))
  have rare : μ k {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} ≤ ENNReal.ofReal (δ / 2) := by
    refine (meas_ge_le_lintegral_div dm.aemeasurable (ENNReal.ofReal_pos.2 η0).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hk _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos η0, mul_div_cancel_left₀ _ η0.ne']
  -- integrate over the seed
  have far : MeasurableSet {x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ |
      ENNReal.ofReal ε ≤ distW2 (rowLaw (x.2 * Q k x.1 x.2)) (region r u)} := by
    have times : Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ =>
        (x.2 * Q k x.1 x.2 : Fin (n k) → Fin r → ℝ) := by
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun c => ?_
      change Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ =>
        ∑ j, x.2 i j * Q k x.1 x.2 j c
      refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
      · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
      · exact (measurable_pi_apply c).comp ((measurable_pi_apply j).comp (meas k))
    exact times (measurableSet_far (h.pos k) (region r u) (ENNReal.ofReal ε))
  have rareM : MeasurableSet {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} :=
    measurableSet_le measurable_const dm
  rw [Measure.prod_apply far]
  calc ∫⁻ ω, gmat (Fin (n k)) (Fin (d k)) (Prod.mk ω ⁻¹'
          {x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ |
            ENNReal.ofReal ε ≤ distW2 (rowLaw (x.2 * Q k x.1 x.2)) (region r u)}) ∂μ k
      ≤ ∫⁻ ω, ({ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ}.indicator 1 ω +
          ENNReal.ofReal (δ / 2)) ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ENNReal.ofReal η ≤ defect (Q k ω) ρ
        · have m : ω ∈ {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} := hω
          rw [Set.indicator_of_mem m]
          exact le_add_right prob_le_one
        · exact (hu' ω (not_le.1 hω).le).le.trans le_add_self
    _ = μ k {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} + ENNReal.ofReal (δ / 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_one rareM,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add rare le_rfl
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end Access

#print axioms Access.stable_confined
