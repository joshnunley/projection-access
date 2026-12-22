import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Sub

/-! Weakly convergent laws can be coupled so that they are close with probability close to one. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Access

section finite
variable {E : Type*} [MeasurableSpace E]

/-- Complete a partial coupling by an independent one of the remaining masses. -/
lemma complete_coupling {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (E × E)} [IsFiniteMeasure γ] (h1 : γ.map Prod.fst ≤ μ) (h2 : γ.map Prod.snd ≤ ν) :
    ∃ γ' : Measure (E × E), γ'.map Prod.fst = μ ∧ γ'.map Prod.snd = ν ∧
      ∀ s, γ' s ≤ γ s + (1 - γ Set.univ) := by
  set μ' := μ - γ.map Prod.fst with hμ
  set ν' := ν - γ.map Prod.snd with hν
  set R := 1 - γ Set.univ with hR
  have m1 : (γ.map Prod.fst) Set.univ = γ Set.univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  have m2 : (γ.map Prod.snd) Set.univ = γ Set.univ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
  have r1 : μ' Set.univ = R := by
    rw [hμ, Measure.sub_apply MeasurableSet.univ h1, m1, measure_univ]
  have r2 : ν' Set.univ = R := by
    rw [hν, Measure.sub_apply MeasurableSet.univ h2, m2, measure_univ]
  have hRt : R ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hf1 : IsFiniteMeasure μ' := ⟨by rw [r1]; exact hRt.lt_top⟩
  have hf2 : IsFiniteMeasure ν' := ⟨by rw [r2]; exact hRt.lt_top⟩
  have s1 : μ' + γ.map Prod.fst = μ := Measure.sub_add_cancel_of_le h1
  have s2 : ν' + γ.map Prod.snd = ν := Measure.sub_add_cancel_of_le h2
  have key : ∀ (ρ : Measure E), ρ Set.univ = R → R⁻¹ • R • ρ = ρ := by
    intro ρ hρ
    rcases eq_or_ne R 0 with h0 | h0
    · have : ρ = 0 := Measure.measure_univ_eq_zero.1 (hρ.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 hRt, one_smul]
  refine ⟨γ + R⁻¹ • μ'.prod ν', ?_, ?_, fun s => ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_fst_prod, r2,
      key μ' r1, add_comm, s1]
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_snd_prod, r1,
      key ν' r2, add_comm, s2]
  · rw [Measure.add_apply]
    gcongr
    refine (measure_mono (Set.subset_univ s)).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply MeasurableSet.univ]
    simp only [Set.preimage_univ, lintegral_const, r1, r2]
    rcases eq_or_ne R 0 with h0 | h0
    · simp [h0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hRt, one_mul]

/-- A partial coupling which only pairs points in the support of a common weight. -/
lemma weighted_coupling {K : ℕ} (φ : Fin K → E → ℝ≥0∞) (hφ : ∀ a, Measurable (φ a))
    (hsum : ∀ x, ∑ a, φ a x ≤ 1) (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ γ : Measure (E × E), γ.map Prod.fst ≤ μ ∧ γ.map Prod.snd ≤ ν ∧
      γ Set.univ = ∑ a, min (∫⁻ x, φ a x ∂μ) (∫⁻ x, φ a x ∂ν) ∧
      γ {p | ∀ a, φ a p.1 = 0 ∨ φ a p.2 = 0} = 0 := by
  let s : Fin K → ℝ≥0∞ := fun a => ∫⁻ x, φ a x ∂μ
  let t : Fin K → ℝ≥0∞ := fun a => ∫⁻ x, φ a x ∂ν
  have hle : ∀ a x, φ a x ≤ 1 := fun a x =>
    (Finset.single_le_sum (f := fun a => φ a x) (fun _ _ => bot_le) (Finset.mem_univ a)).trans
      (hsum x)
  have hs1 : ∀ a, s a ≤ 1 := fun a => (lintegral_mono (hle a)).trans (by simp)
  have ht1 : ∀ a, t a ≤ 1 := fun a => (lintegral_mono (hle a)).trans (by simp)
  have hst : ∀ a, s a ≠ ⊤ := fun a => ((hs1 a).trans_lt ENNReal.one_lt_top).ne
  have htt : ∀ a, t a ≠ ⊤ := fun a => ((ht1 a).trans_lt ENNReal.one_lt_top).ne
  let c : Fin K → ℝ≥0∞ := fun a => min (s a) (t a) * ((s a)⁻¹ * (t a)⁻¹)
  let γ : Measure (E × E) := ∑ a, c a • (μ.withDensity (φ a)).prod (ν.withDensity (φ a))
  have u1 : ∀ a, (μ.withDensity (φ a)) Set.univ = s a := fun a => by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have u2 : ∀ a, (ν.withDensity (φ a)) Set.univ = t a := fun a => by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have f1 : ∀ a, IsFiniteMeasure (μ.withDensity (φ a)) := fun a => ⟨by rw [u1]; exact (hst a).lt_top⟩
  have f2 : ∀ a, IsFiniteMeasure (ν.withDensity (φ a)) := fun a => ⟨by rw [u2]; exact (htt a).lt_top⟩
  have ct : ∀ a, c a * t a ≤ 1 := fun a => by
    rcases eq_or_ne (t a) 0 with h | h
    · simp [h]
    · have : c a * t a = min (s a) (t a) * (s a)⁻¹ := by
        simp only [c]
        rw [mul_assoc, mul_assoc, ENNReal.inv_mul_cancel h (htt a), mul_one]
      rw [this]
      exact (mul_le_mul_left (min_le_left _ _) _).trans (ENNReal.mul_inv_le_one _)
  have cs : ∀ a, c a * s a ≤ 1 := fun a => by
    rcases eq_or_ne (s a) 0 with h | h
    · simp [h]
    · have : c a * s a = min (s a) (t a) * (t a)⁻¹ := by
        simp only [c]
        rw [mul_comm (s a)⁻¹, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel h (hst a), mul_one]
      rw [this]
      exact (mul_le_mul_left (min_le_right _ _) _).trans (ENNReal.mul_inv_le_one _)
  have sumle : ∀ ρ : Measure E, ∑ a, ρ.withDensity (φ a) ≤ ρ := by
    intro ρ
    rw [← Measure.sum_fintype, ← withDensity_tsum hφ]
    refine (withDensity_mono (Eventually.of_forall fun x => ?_)).trans (le_of_eq withDensity_one)
    simpa [tsum_fintype] using hsum x
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · have : γ.map Prod.fst = ∑ a, (c a * t a) • μ.withDensity (φ a) := by
      simp only [γ]
      rw [Measure.map_finset_sum measurable_fst.aemeasurable]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Measure.map_smul, Measure.map_fst_prod, u2, smul_smul]
    rw [this]
    refine (Finset.sum_le_sum fun a _ => ?_).trans (sumle μ)
    exact (Measure.le_iff'.2 fun A => by
      rw [Measure.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left' (ct a))
  · have : γ.map Prod.snd = ∑ a, (c a * s a) • ν.withDensity (φ a) := by
      simp only [γ]
      rw [Measure.map_finset_sum measurable_snd.aemeasurable]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Measure.map_smul, Measure.map_snd_prod, u1, smul_smul]
    rw [this]
    refine (Finset.sum_le_sum fun a _ => ?_).trans (sumle ν)
    exact (Measure.le_iff'.2 fun A => by
      rw [Measure.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left' (cs a))
  · simp only [γ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Set.univ_prod_univ, Measure.prod_prod, u1, u2]
    change c a * (s a * t a) = min (s a) (t a)
    rcases eq_or_ne (s a) 0 with h | h
    · simp [h]
    rcases eq_or_ne (t a) 0 with h' | h'
    · simp [h']
    simp only [c]
    calc min (s a) (t a) * ((s a)⁻¹ * (t a)⁻¹) * (s a * t a)
        = min (s a) (t a) * (((s a)⁻¹ * s a) * ((t a)⁻¹ * t a)) := by ring
      _ = _ := by
        rw [ENNReal.inv_mul_cancel h (hst a), ENNReal.inv_mul_cancel h' (htt a), one_mul, mul_one]
  · simp only [γ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hz : ∀ ρ : Measure E, (ρ.withDensity (φ a)) {x | φ a x = 0} = 0 := by
      intro ρ
      have hm : MeasurableSet {x | φ a x = 0} := hφ a (measurableSet_singleton 0)
      rw [withDensity_apply _ hm]
      exact (setLIntegral_congr_fun hm fun x hx => hx).trans (by simp)
    have : ((μ.withDensity (φ a)).prod (ν.withDensity (φ a)))
        {p | ∀ a, φ a p.1 = 0 ∨ φ a p.2 = 0} = 0 := by
      refine measure_mono_null (t := ({x | φ a x = 0} ×ˢ Set.univ) ∪
        (Set.univ ×ˢ {x | φ a x = 0})) (fun p hp => ?_) ?_
      · rcases hp a with h | h
        · exact Or.inl ⟨h, trivial⟩
        · exact Or.inr ⟨trivial, h⟩
      · refine measure_union_null ?_ ?_
        · rw [Measure.prod_prod, hz, zero_mul]
        · rw [Measure.prod_prod, hz, mul_zero]
    rw [this, mul_zero]

end finite

/-- Weak convergence gives couplings that are close except with small probability. -/
theorem weak_coupling {E α : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {l : Filter α}
    {μ : α → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto μ l (𝓝 ν)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in l, ∃ γ : Measure (E × E), γ.map Prod.fst = μ k ∧ γ.map Prod.snd = ν ∧
      γ {p | ε ≤ dist p.1 p.2} ≤ ENNReal.ofReal ε := by
  classical
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := (ν : Measure E))) _ hε'
  have hKν := hKν (ν : Measure E) rfl
  obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ε / 4))
    fun x _ => Metric.ball_mem_nhds x (by positivity)
  let e := F.equivFin.symm
  -- continuous weights supported in small balls
  let ψ : Fin F.card → E → ℝ := fun a x => max 0 (ε / 2 - dist x (e a : E))
  have ψc : ∀ a, Continuous (ψ a) := fun a => by unfold ψ; fun_prop
  have ψ0 : ∀ a x, 0 ≤ ψ a x := fun a x => le_max_left _ _
  let T : E → ℝ := fun x => max (ε / 4) (∑ a, ψ a x)
  have Tc : Continuous T := by unfold T; fun_prop
  have T0 : ∀ x, 0 < T x := fun x => lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let f : Fin F.card → E → ℝ := fun a x => ψ a x / T x
  have fc : ∀ a, Continuous (f a) := fun a => (ψc a).div Tc fun x => (T0 x).ne'
  have f0 : ∀ a x, 0 ≤ f a x := fun a x => div_nonneg (ψ0 a x) (T0 x).le
  have fsum : ∀ x, ∑ a, f a x = (∑ a, ψ a x) / T x := fun x => by
    simp only [f]; rw [Finset.sum_div]
  have fle : ∀ x, ∑ a, f a x ≤ 1 := fun x => by
    rw [fsum, div_le_one (T0 x)]; exact le_max_right _ _
  have fK : ∀ x ∈ K, ∑ a, f a x = 1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hF hx)
    have h1 : ε / 4 ≤ ∑ a, ψ a x := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ψ a x) (fun a _ => ψ0 a x)
        (Finset.mem_univ (F.equivFin ⟨y, hy⟩)))
      simp only [ψ, e, Equiv.symm_apply_apply]
      have := Metric.mem_ball.1 hxy
      exact le_trans (by linarith) (le_max_right _ _)
    have h2 : T x = ∑ a, ψ a x := max_eq_right h1
    rw [fsum, h2, div_self (by linarith)]
  have f1 : ∀ a x, f a x ≤ 1 := fun a x =>
    (Finset.single_le_sum (f := fun a => f a x) (fun a _ => f0 a x) (Finset.mem_univ a)).trans (fle x)
  let g : Fin F.card → E →ᵇ ℝ≥0 := fun a => BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f a x).toNNReal, by have := fc a; fun_prop⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (f0 a x), Real.coe_toNNReal _ (f0 a y), abs_le]
      constructor <;> linarith [f0 a x, f0 a y, f1 a x, f1 a y]
  let φ : Fin F.card → E → ℝ≥0∞ := fun a x => (g a x : ℝ≥0∞)
  have φm : ∀ a, Measurable (φ a) := fun a => (g a).continuous.measurable.coe_nnreal_ennreal
  have φe : ∀ a x, φ a x = ENNReal.ofReal (f a x) := fun a x => rfl
  have φs : ∀ x, ∑ a, φ a x = ENNReal.ofReal (∑ a, f a x) := fun x => by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => f0 a x]
    exact Finset.sum_congr rfl fun a _ => φe a x
  have φle : ∀ x, ∑ a, φ a x ≤ 1 := fun x => by
    rw [φs]; exact ENNReal.ofReal_le_one.2 (fle x)
  -- the common mass tends to the mass of the weights
  have lim : Tendsto (fun k => ∑ a, min (∫⁻ x, φ a x ∂(μ k : Measure E)) (∫⁻ x, φ a x ∂(ν : Measure E)))
      l (𝓝 (∑ a, ∫⁻ x, φ a x ∂(ν : Measure E))) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    have h1 := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h (g a)
    have h2 := h1.min (tendsto_const_nhds (x := ∫⁻ x, φ a x ∂(ν : Measure E)))
    rwa [min_self] at h2
  have mass : 1 - ENNReal.ofReal (ε / 2) ≤ ∑ a, ∫⁻ x, φ a x ∂(ν : Measure E) := by
    rw [← lintegral_finsetSum _ fun a _ => φm a]
    have h1 : (ν : Measure E) K ≤ ∫⁻ x, ∑ a, φ a x ∂(ν : Measure E) := by
      rw [← lintegral_indicator_one hK.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, φs, fK x hx]; simp
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine le_trans ?_ h1
    rw [tsub_le_iff_right, ← measure_univ (μ := (ν : Measure E)),
      ← measure_add_measure_compl hK.measurableSet]
    gcongr
  have ev : ∀ᶠ k in l, 1 - ENNReal.ofReal ε <
      ∑ a, min (∫⁻ x, φ a x ∂(μ k : Measure E)) (∫⁻ x, φ a x ∂(ν : Measure E)) ∨
      1 ≤ ENNReal.ofReal ε := by
    by_cases h1 : 1 ≤ ENNReal.ofReal ε
    · exact Eventually.of_forall fun _ => Or.inr h1
    · push Not at h1
      have h2 : 1 - ENNReal.ofReal ε < 1 - ENNReal.ofReal (ε / 2) := by
        have h3 : ε < 1 := by
          rw [← ENNReal.ofReal_one] at h1
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).1 h1
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hε.le, ← ENNReal.ofReal_sub _ (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      exact (lim.eventually_const_lt (h2.trans_le mass)).mono fun _ => Or.inl
  refine ev.mono fun k hk => ?_
  obtain ⟨γ, g1, g2, g3, g4⟩ := weighted_coupling φ φm φle (μ k : Measure E) (ν : Measure E)
  have hγ : γ Set.univ ≤ 1 := by
    have h1 := g1 Set.univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1
    exact h1.trans (le_of_eq measure_univ)
  have hfin : IsFiniteMeasure γ := ⟨hγ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨γ', c1, c2, c3⟩ := complete_coupling g1 g2
  refine ⟨γ', c1, c2, ?_⟩
  have h5 : γ {p | ε ≤ dist p.1 p.2} = 0 := by
    refine measure_mono_null (t := {p | ∀ a, φ a p.1 = 0 ∨ φ a p.2 = 0}) ?_ g4
    intro p hp a
    by_contra hcon
    push Not at hcon
    have hh : ∀ x, φ a x ≠ 0 → dist x (e a : E) < ε / 2 := by
      intro x hx
      by_contra h6
      apply hx
      have : ψ a x = 0 := max_eq_left (by linarith)
      rw [φe]; simp [f, this]
    have h7 := dist_triangle_right p.1 p.2 (e a : E)
    have h8 : ε ≤ dist p.1 p.2 := hp
    linarith [hh _ hcon.1, hh _ hcon.2]
  refine (c3 _).trans ?_
  rw [h5, zero_add, g3]
  rcases hk with hk | hk
  · rw [tsub_le_iff_right]
    rw [add_comm]
    exact tsub_le_iff_right.1 hk.le
  · exact tsub_le_self.trans hk

end Access

#print axioms Access.weak_coupling
