import PathForward
import PathSplit
import PathRamp

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathConverse.lean.

/-! A law that passes all prices on one schedule is in the region. On a fine grid of dates, either
rows with almost the bounds of the schedule give the law, or separating weights make a price whose
least cost exceeds its budget. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Schedule outputs region W2)

variable {r : ℕ} {u : ℝ} {S : PathSchedule r} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The date of each bound: the total comes first. -/
def boundDate (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => d i

/-- The second moments of the total and of the errors at the dates. -/
def boundMiss (M : PathMotion S P) (D : Ω → Fin r → ℝ) (d : ℕ → ℝ) :
    ℕ → Matrix (Fin r) (Fin r) ℝ
  | 0 => secondMoment P D
  | i + 1 => M.miss D (d i)

omit [IsProbabilityMeasure P] in
lemma secondMoment_map {Ω' : Type*} [MeasurableSpace Ω'] {R : Ω → Ω'} (hR : Measurable R)
    {F : Ω' → Fin r → ℝ} (hF : Measurable F) :
    secondMoment (P.map R) F = secondMoment P fun ω => F (R ω) := by
  ext i j
  simp only [secondMoment, Matrix.of_apply]
  exact integral_map hR.aemeasurable (((measurable_pi_apply i).comp hF).mul
    ((measurable_pi_apply j).comp hF)).aestronglyMeasurable

/-- The rows of a displacement are among the laws of rows, with these second moments. -/
lemma rows_mem (M : PathMotion S P) {m : ℕ} {d : ℕ → ℝ} (hd : Dates (m + 1) d) (hm : d m = 1)
    {ν : Measure (Fin r → ℝ)} {D : Ω → Fin r → ℝ} (hD : D ∈ M.reach u ν) :
    P.map (M.rows D d (m + 1)) ∈ rowLaws (m + 1) (fun j => S.val (d j)) u ν ∧
      ∀ i ≤ m + 1, secondMoment (P.map (M.rows D d (m + 1))) (remains i) = boundMiss M D d i := by
  have hR := M.rows_meas (D := D) hd
  have ho : Measurable (Access.out u : Access.Rows r (m + 1) → Fin r → ℝ) := by
    unfold Access.out Access.incr Access.disp; fun_prop
  refine ⟨⟨Measure.isProbabilityMeasure_map hR.aemeasurable, ?_, M.rows_steps hd, ?_⟩,
    fun i hi => ?_⟩
  · exact (memLp_map_measure_iff (by fun_prop) hR.aemeasurable).2 (M.rows_memLp hd hD.1.sq)
  · rw [Measure.map_map ho hR, ← hD.2]
    congr 1
    funext ω
    simp only [Function.comp_apply, Access.out]
    rw [M.rows_incr hd, M.rows_disp hm hD.1]
  · rw [secondMoment_map hR (remains_cont i).measurable]
    cases i with
    | zero =>
      have e : (fun ω => remains 0 (M.rows D d (m + 1) ω)) = D :=
        funext fun ω => M.rows_disp hm hD.1 ω
      rw [e]; rfl
    | succ i =>
      have e : (fun ω => remains (i + 1) (M.rows D d (m + 1) ω)) = fun ω => D ω - M.guess D d i ω :=
        funext fun ω => M.rows_later hm hD.1 (by omega) ω
      rw [e]; rfl

/-- **Rows with almost the bounds of the schedule.** -/
theorem rows_of_prices (M : PathMotion S P) {ν : Measure (Fin r → ℝ)}
    (h : ∀ K : PathPrice r, M.least K u ν ≤ ENNReal.ofReal (S.budget K)) {m : ℕ} {d : ℕ → ℝ}
    (hd : Dates (m + 1) d) (hm : d m = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ ∈ rowLaws (m + 1) (fun j => S.val (d j)) u ν, ∀ i ≤ m + 1, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ remains i x) ^ 2 ∂ρ ≤ a ⬝ᵥ (1 - S.val (boundDate d i)) *ᵥ a + δ * (a ⬝ᵥ a) := by
  have hb : ∀ i ≤ m + 1, boundDate d i ∈ Icc (0 : ℝ) 1 := fun i hi => by
    cases i with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ i => exact hd.mem (by omega)
  let C : Fin (m + 2) → Matrix (Fin r) (Fin r) ℝ := fun i => 1 - S.val (boundDate d i)
  have hC : ∀ i, (C i).PosSemidef := fun i => by
    have h1 := S.mono _ _ (hb i.1 (by omega)).2
    rwa [S.one] at h1
  rcases rows_or_weights (n := m + 1) (T := fun j => S.val (d j)) (u := u) (ν := ν) C hδ with
    ⟨ρ, h1, h2⟩ | ⟨B, α, hB, h1, h2⟩
  · exact ⟨ρ, h1, fun i hi a => h2 ⟨i, by omega⟩ a⟩
  exfalso
  have h1 := h1 fun i => by
    have h3 := (hC i).isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h3
  have hα : 0 < α := (Finset.sum_nonneg fun i _ => tracePair_nonneg (hB i) (hC i)).trans_lt h1
  let τ : Fin (m + 2) → ℝ := fun i => boundDate d i
  have hτ : ∀ i, τ i ≤ 1 := fun i => (hb i.1 (by omega)).2
  -- the budgets approach the weighted bounds
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℝ, q * r + ∑ i, tracePair (B i) (1 - S.val (clip (τ i - q))) < α ∧
      0 < q := by
    have hcl : Continuous clip := by unfold clip; fun_prop
    have hc : Continuous fun q : ℝ => q * r +
        ∑ i, tracePair (B i) (1 - S.val (clip (τ i - q))) := by
      refine (continuous_id.mul continuous_const).add (continuous_finsetSum _ fun i _ => ?_)
      have h3 : Continuous fun q : ℝ => 1 - S.val (clip (τ i - q)) :=
        continuous_const.sub (S.cont.comp (hcl.comp (continuous_const.sub continuous_id)))
      unfold tracePair
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_const.mul (h3.matrix_elem x y)
    have h3 : (0 : ℝ) * r + ∑ i, tracePair (B i) (1 - S.val (clip (τ i - 0))) < α := by
      rw [zero_mul, zero_add]
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [sub_zero, clip_of_mem (hb i.1 (by omega))]
    have h4 := (hc.tendsto 0).eventually (gt_mem_nhds h3)
    exact ((h4.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h3 : ENNReal.ofReal α ≤ M.least (climbPrice B hB τ hq0 hq0) u ν := by
    refine le_iInf₂ fun D hD => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h4, h5⟩ := rows_mem M hd hm hD
    refine (h2 _ h4).trans ?_
    refine (climbPrice_cost hB hq0 hq0 M hD.1.sq hτ
      (X := fun i => secondMoment (P.map (M.rows D d (m + 1))) (remains i.1)) (fun i => ?_)
      fun i t ht hti => ?_)
    · rw [h5 i (by omega)]
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => simpa [boundMiss] using PosSemidef.zero
      | succ i =>
        refine psd_sub (secondMoment_symm _) (secondMoment_symm _) fun a => ?_
        rw [form_secondMoment hD.1.sq]
        exact M.miss_total hD.1.sq _ a
    · rw [h5 i (by omega)]
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => exact absurd hti (not_lt.2 ht)
      | succ i => exact M.miss_anti hD.1.sq hti.le
  have h4 := h3.trans (h _)
  have h5 := (climbPrice_budget hB hq0 hq0 S hτ).trans_lt hq
  exact absurd h4 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hα).2 h5))

/-- A schedule moves little between the dates of a fine grid. -/
lemma mesh_small (S : PathSchedule r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i, (S.val (gridDate N (i + 1)) - S.val (gridDate N i)).trace ≤ δ := by
  have hc : Continuous fun t => (S.val t).trace := S.cont.matrix_trace
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 hu δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hm : ∀ i, gridDate N i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  refine ⟨N, fun i => ?_⟩
  have h1 : gridDate N i ≤ gridDate N (i + 1) := (gridDate_dates N le_rfl).mono i.le_succ
  have h2 : gridDate N (i + 1) - gridDate N i ≤ 1 / ((N : ℝ) + 1) := by
    have h3 : (((i + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1) = i / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
      push_cast; ring
    have h4 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    rw [sub_le_iff_le_add, gridDate, gridDate, h3, ← min_add_add_left]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  have h3 := h _ (hm (i + 1)) _ (hm i) (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]; exact h2.trans_lt hN)
  rw [trace_sub]
  exact (le_abs_self _).trans h3.le

/-- **A law that passes all prices on one schedule is in the region.** One motion along the schedule
is enough. -/
theorem region_of_prices (M : PathMotion S P) {ν : Measure (Fin r → ℝ)}
    (h : ∀ K : PathPrice r, M.least K u ν ≤ ENNReal.ofReal (S.budget K)) : ν ∈ region r u := by
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → IsProbabilityMeasure ν ∧ ∃ μ ∈ outputs r u,
      W2 ν μ ≤ ENNReal.ofReal (δ + √(2 * δ * (r * (6 + 8 * u ^ 2)))) := fun δ hδ hδ1 => by
    obtain ⟨N, hN⟩ := mesh_small S hδ
    have hd := gridDate_dates N (Nat.le_succ (N + 1))
    have hl := gridDate_last N (le_refl (N + 1))
    obtain ⟨ρ, ⟨hp, h2, hst, ho⟩, hb⟩ := rows_of_prices M h hd hl hδ
    have hom : Measurable (Access.out u : Access.Rows r (N + 1 + 1) → Fin r → ℝ) := by
      unfold Access.out Access.incr Access.disp; fun_prop
    refine ⟨by rw [← ho]; exact Measure.isProbabilityMeasure_map hom.aemeasurable, ?_⟩
    rw [← ho]
    have hT : Schedule (N + 1 + 1) fun j => S.val (gridDate N j) := hd.schedule S
    refine near_of_rows hT (e := 2 * δ) (by linarith) (by linarith) h2 (hst.test hT)
      (fun a => ?_) (fun a => ?_) (fun i hi a => ?_) hδ
    · -- the increments add up to the path at time one
      obtain ⟨D, hD, hlaw, -⟩ := M.realize hd h2 hst 0
      have h0 : Measurable (Access.out 0 : Access.Rows r (N + 1 + 1) → Fin r → ℝ) := by
        unfold Access.out Access.incr Access.disp; fun_prop
      have hc : Continuous fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
      have hmD : Measurable fun ω => M.path 1 ω + (0 : ℝ) • D ω :=
        (M.path_meas (by simp)).add (hD.meas.const_smul (0 : ℝ))
      have e1 : ∫ x, (a ⬝ᵥ Access.incr x) ^ 2 ∂ρ =
          ∫ y, (a ⬝ᵥ y) ^ 2 ∂(ρ.map (Access.out 0)) := by
        rw [integral_map h0.aemeasurable hc.aestronglyMeasurable]
        simp [Access.out]
      have e2 : ∫ y, (a ⬝ᵥ y) ^ 2 ∂(P.map fun ω => M.path 1 ω + (0 : ℝ) • D ω) =
          ∫ ω, (a ⬝ᵥ (M.path 1 ω - M.path 0 ω)) ^ 2 ∂P := by
        rw [integral_map hmD.aemeasurable hc.aestronglyMeasurable]
        simp [M.zero]
      rw [e1, ← hlaw, e2, M.inc_sq le_rfl zero_le_one le_rfl, S.one, S.zero, sub_zero, one_mulVec]
    · have h3 := hb 0 (by omega) a
      rw [boundDate, S.zero, sub_zero, one_mulVec] at h3
      rw [mul_div_cancel_left₀ δ two_ne_zero]
      exact h3
    · have h3 := hb (i + 1) (by omega) a
      have h4 := Access.Gauge.quad_le_trace (S.mono _ _ (hd.mono i.le_succ)) a
      have h5 := mul_le_mul_of_nonneg_right (hN i) (Access.Exposure.dot_self_nonneg a)
      rw [form_sub] at h4
      rw [boundDate, form_rest] at h3
      rw [form_rest]
      refine h3.trans ?_
      linarith
  refine ⟨(key (1 / 4) (by norm_num) (by norm_num)).1, fun ε hε => ?_⟩
  have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ + √(2 * δ * (r * (6 + 8 * u ^ 2)))))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ => ENNReal.ofReal (δ + √(2 * δ * (r * (6 + 8 * u ^ 2)))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  obtain ⟨δ, ⟨h2, h3⟩, h4⟩ := ((h1.eventually (gt_mem_nhds hε)).and
    (nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0) |>.exists
  obtain ⟨-, μ, h5, h6⟩ := key δ h4 h3
  exact ⟨μ, h5, h6.trans_lt h2⟩

end Band

#print axioms Band.rows_of_prices
#print axioms Band.region_of_prices
