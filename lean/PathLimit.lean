import PathRealize
import RowLimits

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathLimit.lean.
-- It imports RowLimits in place of RegionCompact.

/-! A limit of schedules and of displacements with exact residual bounds. Schedules whose traces
grow at a bounded rate have a limiting schedule, and on every finite set of dates the rows have a
weak limit with independent steps, the limiting output law and the residual bounds of the limiting
schedule. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Schedule probe)

variable {r : ℕ}

lemma entry_trace {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.PosSemidef) (i j : Fin r) :
    |B i j| ≤ 3 * B.trace := by
  have h := fun a : Fin r → ℝ => Access.Gauge.quad_le_trace hB a
  have h0 := hB.trace_nonneg
  have q : ∀ a : Fin r → ℝ, 0 ≤ a ⬝ᵥ B *ᵥ a := form_nonneg hB
  have e : ∀ i : Fin r, (Pi.single i 1 : Fin r → ℝ) ⬝ᵥ Pi.single i 1 = 1 := fun i => by simp
  have e2 : (Pi.single i 1 + Pi.single j 1 : Fin r → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) ≤ 4 := by
    refine (len_two _ _).trans ?_
    rw [e, e]; norm_num
  have h1 := (h (Pi.single i 1 + Pi.single j 1)).trans (mul_le_mul_of_nonneg_left e2 h0)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  rw [e] at h2 h3
  have := q (Pi.single i 1 + Pi.single j 1)
  have := q (Pi.single i 1)
  have := q (Pi.single j 1)
  rw [entry_of_forms hB i j]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An increasing path whose trace grows at a bounded rate is continuous. -/
lemma cont_of_trace {A : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ s t, s ≤ t → (A t - A s).PosSemidef) {c : ℝ}
    (hc : ∀ s t, s ≤ t → (A t - A s).trace ≤ c * (t - s)) : Continuous A := by
  have h0 : 0 ≤ c := by
    have h1 := hc 0 1 zero_le_one
    have h2 := (hA 0 1 zero_le_one).trace_nonneg
    linarith
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine LipschitzWith.continuous (K := ⟨3 * c, by positivity⟩)
    (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  change |A s i j - A t i j| ≤ 3 * c * |s - t|
  rcases le_total s t with h | h
  · have h1 := (entry_trace (hA s t h) i j).trans (mul_le_mul_of_nonneg_left (hc s t h) zero_le_three)
    rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h)]
    exact h1.trans (le_of_eq (by ring))
  · have h1 := (entry_trace (hA t s h) i j).trans (mul_le_mul_of_nonneg_left (hc t s h) zero_le_three)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact h1.trans (le_of_eq (by ring))

/-- A time moved into the unit interval. -/
def clip (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clip_mem (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clip_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clip t = t := by
  rw [clip, min_eq_right ht.2, max_eq_right ht.1]

lemma clip_mono : Monotone clip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_rate {s t : ℝ} (h : s ≤ t) : clip t - clip s ≤ t - s := by
  unfold clip
  rcases le_total 0 (min 1 s) with h1 | h1 <;> rcases le_total 0 (min 1 t) with h2 | h2 <;>
  rcases le_total 1 s with h3 | h3 <;> rcases le_total 1 t with h4 | h4 <;>
  simp_all only [max_eq_right, max_eq_left, min_eq_left, min_eq_right] <;> linarith

lemma PathSchedule.psd (S : PathSchedule r) {t : ℝ} (ht : 0 ≤ t) : (S.val t).PosSemidef := by
  have h := S.mono 0 t ht
  rwa [S.zero, sub_zero] at h

lemma PathSchedule.rest (S : PathSchedule r) {t : ℝ} (ht : t ≤ 1) : (1 - S.val t).PosSemidef := by
  have h := S.mono t 1 ht
  rwa [S.one] at h

/-- **Schedules with bounded rates have a limiting schedule.** -/
lemma schedule_limit {α : Type*} (l : Ultrafilter α) (G : α → PathSchedule r) {c : ℝ}
    (hc : ∀ k s t, s ≤ t → ((G k).val t - (G k).val s).trace ≤ c * (t - s)) :
    ∃ S : PathSchedule r, (∀ s t, s ≤ t → (S.val t - S.val s).trace ≤ c * (t - s)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => (G k).val t) l (𝓝 (S.val t)) := by
  choose T hT using fun t : ℝ => matrix_limit l (A := fun k => (G k).val (clip t))
    (fun k => (G k).psd (clip_mem t).1) fun k => (G k).rest (clip_mem t).2
  have hd : ∀ s t, Tendsto (fun k => (G k).val (clip t) - (G k).val (clip s)) l
      (𝓝 (T t - T s)) := fun s t => (hT t).sub (hT s)
  have hm : ∀ s t, s ≤ t → (T t - T s).PosSemidef := fun s t hst =>
    psd_limit (hd s t) fun k => (G k).mono _ _ (clip_mono hst)
  have hr : ∀ s t, s ≤ t → (T t - T s).trace ≤ c * (t - s) := fun s t hst => by
    rcases isEmpty_or_nonempty α with h | ⟨⟨k⟩⟩
    · exact absurd (l.neBot) (by rw [filter_eq_bot_of_isEmpty (l : Filter α)]; exact fun h => h.ne rfl)
    have h0 : 0 ≤ c := by
      have h1 := hc k 0 1 zero_le_one
      have h2 := ((G k).mono 0 1 zero_le_one).trace_nonneg
      linarith
    refine le_of_tendsto ((continuous_id.matrix_trace.tendsto _).comp (hd s t))
      (Eventually.of_forall fun k => (hc k _ _ (clip_mono hst)).trans ?_)
    exact mul_le_mul_of_nonneg_left (clip_rate hst) h0
  refine ⟨⟨⟨T, cont_of_trace hm hr, hm⟩, ?_, ?_⟩, hr, fun t ht => ?_⟩
  · refine tendsto_nhds_unique (hT 0) (tendsto_const_nhds.congr fun k => ?_)
    rw [clip_of_mem (by simp), (G k).zero]
  · refine tendsto_nhds_unique (hT 1) (tendsto_const_nhds.congr fun k => ?_)
    rw [clip_of_mem (by simp), (G k).one]
  · have h := hT t
    simp only [clip_of_mem ht] at h
    exact h

/-- **The rows have a limit on the limiting schedule.** -/
theorem rows_limit {α : Type*} (l : Ultrafilter α) {G : α → PathSchedule r} {S : PathSchedule r}
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => (G k).val t) l (𝓝 (S.val t)))
    {Ω : α → Type} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (M : ∀ k, PathMotion (G k) (P k)) {D : ∀ k, Ω k → Fin r → ℝ}
    (hD : ∀ k, (M k).Admits (D k))
    (h1 : ∀ k, ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D k ω) ^ 2 ∂(P k) ≤ a ⬝ᵥ a)
    (h2 : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Fin r → ℝ,
      a ⬝ᵥ (M k).miss (D k) t *ᵥ a ≤ a ⬝ᵥ (1 - (G k).val t) *ᵥ a) {u : ℝ}
    {μ : α → ProbabilityMeasure (Fin r → ℝ)} {ν : ProbabilityMeasure (Fin r → ℝ)}
    (hμ : Tendsto μ l (𝓝 ν)) (hout : ∀ k, (μ k : Measure (Fin r → ℝ)) =
      (P k).map fun ω => (M k).path 1 ω + u • D k ω) {m : ℕ} {d : ℕ → ℝ} (hd : Dates (m + 1) d)
    (hl : d m = 1) :
    ∃ ρ : ProbabilityMeasure (Access.Rows r (m + 1)),
      MemLp (fun x => x) 2 (ρ : Measure (Access.Rows r (m + 1))) ∧
      (ρ : Measure (Access.Rows r (m + 1))).map (Access.out u) = ν ∧
      FreshSteps (fun j => S.val (d j)) (ρ : Measure (Access.Rows r (m + 1))) ∧
      (∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ Access.disp x) ^ 2 ∂(ρ : Measure (Access.Rows r (m + 1))) ≤
        a ⬝ᵥ a) ∧
      ∀ i ≤ m, ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2
        ∂(ρ : Measure (Access.Rows r (m + 1))) ≤ a ⬝ᵥ (1 - S.val (d i)) *ᵥ a := by
  have hR := fun k => (M k).rows_meas (D := D k) hd
  obtain ⟨ρ, k2, hlaw, hcos, hsq⟩ := rows_converge (u := u) l hR
    (fun k => (M k).rows_memLp hd (hD k).sq) (fun k => (M k).rows_moment hd (hD k).sq (h1 k)) hμ
    fun k => by
      rw [hout k]
      congr 1
      funext ω
      rw [Access.out, (M k).rows_incr hd, (M k).rows_disp hl (hD k)]
  refine ⟨ρ, k2, hlaw, fun j => ?_, fun a => ?_, fun i hi a => ?_⟩
  · refine Access.indep_of_tests ((hd.schedule S).mono j j.2) j fun s t v θ _ => ?_
    have c1 : Continuous fun x : Access.Rows r (m + 1) =>
        θ + (probe j s t x + x.1 j ⬝ᵥ v) := by unfold dotProduct; fun_prop
    have c2 : Continuous fun x : Access.Rows r (m + 1) => θ + probe j s t x := by fun_prop
    have h3 : Tendsto (fun k => Real.exp (-(v ⬝ᵥ ((G k).val (d (j + 1)) - (G k).val (d j)) *ᵥ v) / 2))
        l (𝓝 (Real.exp (-(v ⬝ᵥ (S.val (d (j + 1)) - S.val (d j)) *ᵥ v) / 2))) :=
      (Real.continuous_exp.tendsto _).comp
        ((form_tendsto ((hS _ (hd.mem j.2)).sub (hS _ (hd.mem j.2.le))) v).neg.div_const 2)
    refine tendsto_nhds_unique (hcos _ c1) ((h3.mul (hcos _ c2)).congr fun k => ?_)
    have hp := Measure.isProbabilityMeasure_map (μ := P k) (hR k).aemeasurable
    have h4 := ((M k).rows_steps (D := D k) hd).test (hd.schedule (G k)) j s t v θ
    have h5 : ∀ f : Access.Rows r (m + 1) → ℝ, Continuous f →
        ∫ x, Real.cos (f x) ∂((P k).map ((M k).rows (D k) d (m + 1))) =
          ∫ ω, Real.cos (f ((M k).rows (D k) d (m + 1) ω)) ∂(P k) := fun f hf =>
      integral_map (hR k).aemeasurable (Real.continuous_cos.comp hf).aestronglyMeasurable
    rw [h5 _ c1, h5 _ c2] at h4
    exact h4.symm
  · have hc : Continuous (Access.disp : Access.Rows r (m + 1) → Fin r → ℝ) := by
      unfold Access.disp; fun_prop
    have e : ∀ k, (fun ω => Access.disp ((M k).rows (D k) d (m + 1) ω)) = D k := fun k =>
      funext fun ω => (M k).rows_disp hl (hD k) ω
    refine hsq Access.disp hc (fun k => by rw [e k]; exact (hD k).sq) a _
      (Eventually.of_forall fun k => ?_)
    refine le_trans (le_of_eq ?_) (h1 k a)
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [(M k).rows_disp hl (hD k) ω])
  · have hcl : Continuous fun x : Access.Rows r (m + 1) =>
        ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    have e : ∀ k ω, (∑ j : Fin (m + 1), if i < j.1 then ((M k).rows (D k) d (m + 1) ω).2 j else 0) =
        D k ω - (M k).guess (D k) d i ω := fun k ω => (M k).rows_later hl (hD k) hi ω
    refine le_of_forall_pos_le_add fun η hη => hsq
      (fun x => ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) hcl (fun k => ?_) a _ ?_
    · simp only [e k]
      exact (hD k).sq.sub ((M k).guess_memLp (hD k).sq i)
    · have h3 : Tendsto (fun k => a ⬝ᵥ (1 - (G k).val (d i)) *ᵥ a) l
          (𝓝 (a ⬝ᵥ (1 - S.val (d i)) *ᵥ a)) :=
        form_tendsto (tendsto_const_nhds.sub (hS _ (hd.mem (hi.trans m.le_succ)))) a
      filter_upwards [h3.eventually (ge_mem_nhds (lt_add_of_pos_right _ hη))] with k hk
      refine le_trans (le_of_eq ?_) ((h2 k _ (hd.mem (hi.trans m.le_succ)) a).trans hk)
      rw [(M k).miss_form (hD k).sq]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [e k ω]; rfl)

end Band

#print axioms Band.rows_limit
