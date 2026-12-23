import PathJoin
import Achieve
import PathExists

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathForward.lean.
-- It also imports Achieve, which it had through modules that are not copied here.

/-! Every law of the region passes all prices on one schedule. The schedule is a limit of
interpolated finite schedules. On a fine grid of dates the law is reproduced exactly on any motion
along it, with residual bounds up to a multiple of the mesh. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs Schedule Delayed outputLaw outputs region W2)

variable {r : ℕ} {u : ℝ}

/-- The dates `0, 1/(N+1), …, 1`, and then `1` forever. -/
def gridDate (N j : ℕ) : ℝ := min ((j : ℝ) / ((N : ℝ) + 1)) 1

lemma gridDate_last (N : ℕ) {j : ℕ} (hj : N + 1 ≤ j) : gridDate N j = 1 := by
  have h : ((N : ℝ) + 1) ≤ j := by exact_mod_cast hj
  exact min_eq_right ((one_le_div (by positivity)).2 h)

lemma gridDate_dates (N : ℕ) {J : ℕ} (hJ : N + 1 ≤ J) : Dates J (gridDate N) :=
  ⟨by simp [gridDate], fun i j hij => min_le_min (div_le_div_of_nonneg_right
    (by exact_mod_cast hij) (by positivity)) le_rfl, gridDate_last N hJ⟩

/-- Every time has a date shortly before it. -/
lemma gridDate_before (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i ≤ N + 1, gridDate N i ≤ t ∧ t - gridDate N i ≤ 1 / ((N : ℝ) + 1) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h0 : 0 ≤ t * ((N : ℝ) + 1) := mul_nonneg ht.1 hN.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (t * ((N : ℝ) + 1))
  have h3 : (⌊t * ((N : ℝ) + 1)⌋₊ : ℝ) / ((N : ℝ) + 1) ≤ t := (div_le_iff₀ hN).2 h1
  have h4 : gridDate N ⌊t * ((N : ℝ) + 1)⌋₊ = (⌊t * ((N : ℝ) + 1)⌋₊ : ℝ) / ((N : ℝ) + 1) :=
    min_eq_left (h3.trans ht.2)
  refine ⟨⌊t * ((N : ℝ) + 1)⌋₊, ?_, by rw [h4]; exact h3, ?_⟩
  · have h5 : (⌊t * ((N : ℝ) + 1)⌋₊ : ℝ) ≤ (N : ℝ) + 1 :=
      h1.trans (mul_le_of_le_one_left hN.le ht.2)
    exact_mod_cast h5
  · rw [h4, sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
    linarith

/-- A law of the region is a weak limit of output laws. -/
lemma region_approx {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∃ (μ : ℕ → ProbabilityMeasure (Fin r → ℝ)) (ν' : ProbabilityMeasure (Fin r → ℝ)),
      (ν' : Measure (Fin r → ℝ)) = ν ∧ Tendsto μ atTop (𝓝 ν') ∧
        ∀ k, (μ k : Measure (Fin r → ℝ)) ∈ outputs r u := by
  have hp := hν.1
  have h2 : ∀ k : ℕ, ∃ μ : ProbabilityMeasure (Fin r → ℝ),
      (μ : Measure (Fin r → ℝ)) ∈ outputs r u ∧
        W2 (μ : Measure (Fin r → ℝ)) ν ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k => by
    obtain ⟨μ, h3, h4⟩ := hν.2 (ENNReal.ofReal (1 / ((k : ℝ) + 1)))
      (ENNReal.ofReal_pos.2 (by positivity))
    exact ⟨⟨μ, Access.outputs_prob _ h3⟩, h3, (Access.W2_symm _ _).trans_le h4.le⟩
  choose μ h3 h4 using h2
  refine ⟨μ, ⟨ν, hp⟩, rfl, weak_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ => zero_le) h4), h3⟩
  simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Residual bounds up to `w`. -/
structure PathMotion.Meets {S : PathSchedule r} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : PathMotion S P) (D : Ω → Fin r → ℝ) (w : ℝ) : Prop where
  total : ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P ≤ a ⬝ᵥ a
  later : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Fin r → ℝ,
    a ⬝ᵥ M.miss D t *ᵥ a ≤ a ⬝ᵥ (1 - S.val t) *ᵥ a + w * (a ⬝ᵥ a)

/-- Rows with the bounds of the schedule give a displacement with residual bounds up to the
mesh. -/
lemma PathMotion.meets_of_rows {S : PathSchedule r} {c : ℝ}
    (hc : ∀ s t, s ≤ t → (S.val t - S.val s).trace ≤ c * (t - s)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : PathMotion S P) (N : ℕ)
    {ρ : Measure (Access.Rows r (N + 1 + 1))} [IsProbabilityMeasure ρ]
    (h2 : MemLp (fun x => x) 2 ρ) (hρ : FreshSteps (fun j => S.val (gridDate N j)) ρ)
    (hD : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.disp x) ^ 2 ∂ρ ≤ a ⬝ᵥ a)
    (hl : ∀ i ≤ N + 1, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ j : Fin (N + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
        a ⬝ᵥ (1 - S.val (gridDate N i)) *ᵥ a) :
    ∃ D ∈ M.reach u (ρ.map (Access.out u)), M.Meets D (c * (1 / ((N : ℝ) + 1))) := by
  have h0 : 0 ≤ c := by
    have h1 := hc 0 1 zero_le_one
    have h2 := (S.mono 0 1 zero_le_one).trace_nonneg
    linarith
  obtain ⟨D, hA, hlaw, ht, hm⟩ := M.realize (gridDate_dates N (Nat.le_succ _)) h2 hρ u
  refine ⟨D, ⟨hA, hlaw⟩, fun a => (ht a).trans_le (hD a), fun t htt a => ?_⟩
  obtain ⟨i, hi, h1, h3⟩ := gridDate_before N htt
  have h4 := form_nonneg (M.miss_anti hA.sq h1) a
  have h5 := (hm i hi a).trans (hl i hi a)
  have h6 := Access.Gauge.quad_le_trace (S.mono _ _ h1) a
  have h7 := mul_le_mul_of_nonneg_right ((hc _ _ h1).trans (mul_le_mul_of_nonneg_left h3 h0))
    (Access.Exposure.dot_self_nonneg a)
  rw [form_sub] at h4 h6
  rw [form_rest] at h5 ⊢
  linarith

/-- For `r = 0` all laws are the same. -/
lemma law_eq_of_isEmpty {ν μ : Measure (Fin 0 → ℝ)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] : ν = μ := by
  refine Measure.ext fun s _ => ?_
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty h, measure_univ, measure_univ]

universe v

/-- **Exact displacements on one schedule.** For every law of the region there is a schedule such
that every motion along it carries displacements with exactly this output law, with the total at
most the identity and with errors at each time at most what remains, up to a vanishing multiple of
the identity. -/
theorem region_schedule {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∃ S : PathSchedule r, ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (M : PathMotion S P), ∃ (D : ℕ → Ω → Fin r → ℝ) (w : ℕ → ℝ),
        Tendsto w atTop (𝓝 0) ∧ ∀ l, D l ∈ M.reach u ν ∧ M.Meets (D l) (w l) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hp := hν.1
    refine ⟨⟨⟨fun _ => 0, continuous_const, fun _ _ _ => by rw [sub_self]; exact PosSemidef.zero⟩,
      rfl, Subsingleton.elim _ _⟩, fun {Ω} _ {P} _ M => ⟨fun _ _ => 0, fun _ => 0,
      tendsto_const_nhds, fun l => ⟨⟨⟨measurable_const, MemLp.zero⟩, ?_⟩, fun a => ?_,
      fun t _ a => ?_⟩⟩⟩
    · have h1 : IsProbabilityMeasure (P.map fun ω => M.path 1 ω + u • (0 : Fin 0 → ℝ)) :=
        Measure.isProbabilityMeasure_map ((M.path_meas (by simp)).add_const _).aemeasurable
      exact law_eq_of_isEmpty
    · simp [dotProduct]
    · simp [dotProduct]
  obtain ⟨μ, ν', rfl, hμ, hout⟩ := region_approx hν
  choose J T D hT hD hlaw using hout
  have hJ : ∀ k, 0 < J k := fun k => by
    refine Nat.pos_of_ne_zero fun h => ?_
    have h1 := (hT k).one
    rw [h, (hT k).zero] at h1
    have h2 := congrFun (congrFun h1 ⟨0, hr⟩) ⟨0, hr⟩
    simp at h2
  choose Ω iΩ P iP M _ using fun k => pathMotion_exists (joinSchedule (hT k) (hJ k))
  choose D' hA hl' ht hm using fun k => join_displacement (hT k) (hJ k) (M k) (hD k) u
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨S, hc, hS⟩ := schedule_limit l (fun k => joinSchedule (hT k) (hJ k)) (c := r + 1)
    fun k s t hst => joinPath_rate (hT k) (hJ k) hst
  refine ⟨S, fun {Ω'} _ {P'} _ M' => ?_⟩
  have key : ∀ N : ℕ, ∃ D ∈ M'.reach u (ν' : Measure (Fin r → ℝ)),
      M'.Meets D (((r : ℝ) + 1) * (1 / ((N : ℝ) + 1))) := fun N => by
    obtain ⟨ρ, h2, hlawρ, hst, hdisp, hlat⟩ := rows_limit l hS M hA ht hm (hμ.mono_left hl)
      (fun k => (hlaw k).trans (hl' k).symm) (gridDate_dates N (Nat.le_succ (N + 1)))
      (gridDate_last N le_rfl)
    rw [← hlawρ]
    exact M'.meets_of_rows hc N h2 hst hdisp hlat
  choose E hE hE' using key
  refine ⟨E, fun N => ((r : ℝ) + 1) * (1 / ((N : ℝ) + 1)), ?_, fun N => ⟨hE N, hE' N⟩⟩
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r : ℝ) + 1)

/-- **One sequence suffices for all prices.** Costs are nonnegative, and the upper limit is taken in
`[0, ∞]`. -/
theorem region_costs {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∃ S : PathSchedule r, ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (M : PathMotion S P), ∃ D : ℕ → Ω → Fin r → ℝ,
        (∀ l, D l ∈ M.reach u ν) ∧ ∀ K : PathPrice r,
          limsup (fun l => ENNReal.ofReal (M.cost K (D l))) atTop ≤ ENNReal.ofReal (S.budget K) := by
  obtain ⟨S, h⟩ := region_schedule.{v} hν
  refine ⟨S, fun M => ?_⟩
  obtain ⟨D, w, hw, hD⟩ := h M
  refine ⟨D, fun l => (hD l).1, fun K => ?_⟩
  have h1 : Tendsto (fun l => S.budget K + w l * (K.val 1 - K.val 0).trace) atTop
      (𝓝 (S.budget K)) := by simpa using (hw.mul_const _).const_add (S.budget K)
  rw [← (ENNReal.tendsto_ofReal h1).limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun l =>
    ENNReal.ofReal_le_ofReal (M.cost_le (hD l).1.1.sq K (hD l).2.total (hD l).2.later))

/-- **Every law of the region passes all prices on one schedule.** -/
theorem region_prices {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∃ S : PathSchedule r, ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] (M : PathMotion S P) (K : PathPrice r),
        M.least K u ν ≤ ENNReal.ofReal (S.budget K) := by
  obtain ⟨S, h⟩ := region_schedule.{v} hν
  refine ⟨S, fun M K => ?_⟩
  obtain ⟨D, w, hw, hD⟩ := h M
  have h1 : Tendsto (fun l => S.budget K + w l * (K.val 1 - K.val 0).trace) atTop
      (𝓝 (S.budget K)) := by simpa using (hw.mul_const _).const_add (S.budget K)
  refine ge_of_tendsto' (ENNReal.tendsto_ofReal h1) fun l => ?_
  exact (iInf₂_le (D l) (hD l).1).trans
    (ENNReal.ofReal_le_ofReal (M.cost_le (hD l).1.1.sq K (hD l).2.total (hD l).2.later))

end Band

#print axioms Band.region_schedule
#print axioms Band.region_costs
#print axioms Band.region_prices
