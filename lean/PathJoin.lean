import PathLimit

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathJoin.lean.

/-! A finite schedule becomes a continuous one by linear interpolation. The time of step `j` is a
multiple of the trace of the covariance so far plus the share of steps made, so the trace grows at a
bounded rate. A delayed displacement of the finite schedule keeps its output law on a motion along
the interpolation, and at every time its prediction error is at most what remains. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed outputLaw)

variable {r J : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ}

/-- The time of step `j`. -/
def stepTime (J : ℕ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) : ℝ :=
  ((T (min j J)).trace + ((min j J : ℕ) : ℝ) / J) / (r + 1)

lemma trace_step (hT : Schedule J T) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    (T i).trace ≤ (T j).trace := by
  have h := (sched_diff hT hij hj).trace_nonneg
  rw [trace_sub] at h
  linarith

/-- The step times are dates. -/
lemma stepTime_dates (hT : Schedule J T) (hJ : 0 < J) : Dates J (stepTime J T) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨?_, fun i j hij => ?_, ?_⟩
  · simp [stepTime, hT.zero]
  · refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hr.le
    · exact trace_step hT (min_le_min hij le_rfl) (min_le_right _ _)
    · refine div_le_div_of_nonneg_right ?_ hJ'.le
      exact_mod_cast min_le_min hij le_rfl
  · rw [stepTime, min_self, hT.one, trace_one, Fintype.card_fin, div_self hJ'.ne', div_self hr.ne']

/-- Each step takes time, at least its trace over `r + 1`. -/
lemma stepTime_gap (hJ : 0 < J) {j : ℕ} (hj : j < J) :
    stepTime J T (j + 1) - stepTime J T j = ((T (j + 1) - T j).trace + 1 / J) / (r + 1) := by
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [stepTime, stepTime, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj), trace_sub]
  push_cast
  field_simp
  ring

/-- The part of step `j` made by time `t`. -/
def stepPart (J : ℕ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (min t (stepTime J T (j + 1)) - min t (stepTime J T j)) /
    (stepTime J T (j + 1) - stepTime J T j)

lemma min_gap {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t) :
    min s b - min s a ≤ min t b - min t a := by
  rcases le_total s a with h1 | h1 <;> rcases le_total s b with h2 | h2 <;>
  rcases le_total t a with h3 | h3 <;> rcases le_total t b with h4 | h4 <;>
  simp_all only [min_eq_left, min_eq_right] <;> linarith

section
variable (hT : Schedule J T) (hJ : 0 < J)
include hT hJ

lemma stepTime_pos {j : ℕ} (hj : j < J) : 0 < stepTime J T (j + 1) - stepTime J T j := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [stepTime_gap hJ hj]
  have h := (hT.mono j hj).trace_nonneg
  positivity

lemma stepPart_mono (j : ℕ) : Monotone (stepPart J T j) := fun _ _ h =>
  div_le_div_of_nonneg_right (min_gap ((stepTime_dates hT hJ).mono j.le_succ) h)
    (sub_nonneg.2 ((stepTime_dates hT hJ).mono j.le_succ))

lemma stepPart_at {i j : ℕ} (hj : j < J) :
    stepPart J T j (stepTime J T i) = if j < i then 1 else 0 := by
  have hm := (stepTime_dates hT hJ).mono
  rw [stepPart]
  split_ifs with h
  · rw [min_eq_right (hm (Nat.succ_le_of_lt h)), min_eq_right (hm h.le),
      div_self (stepTime_pos hT hJ hj).ne']
  · rw [min_eq_left (hm (by omega)), min_eq_left (hm (by omega)), sub_self, zero_div]

end

/-- The interpolated path. -/
def joinPath (J : ℕ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ j ∈ Finset.range J, stepPart J T j t • (T (j + 1) - T j)

section
variable (hT : Schedule J T) (hJ : 0 < J)
include hT hJ

/-- The interpolation has the values of the finite schedule at the step times. -/
lemma joinPath_at {i : ℕ} (hi : i ≤ J) : joinPath J T (stepTime J T i) = T i := by
  have h1 : joinPath J T (stepTime J T i) =
      ∑ j ∈ Finset.range J, if j < i then T (j + 1) - T j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [stepPart_at hT hJ (Finset.mem_range.1 hj)]
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.range J).filter (fun j => j < i) = Finset.range i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [h2, Finset.sum_range_sub, hT.zero, sub_zero]

omit hT hJ in
lemma joinPath_sub (s t : ℝ) : joinPath J T t - joinPath J T s =
    ∑ j ∈ Finset.range J, (stepPart J T j t - stepPart J T j s) • (T (j + 1) - T j) := by
  simp only [joinPath, ← Finset.sum_sub_distrib, sub_smul]

lemma joinPath_mono {s t : ℝ} (hst : s ≤ t) : (joinPath J T t - joinPath J T s).PosSemidef := by
  rw [joinPath_sub]
  exact posSemidef_sum _ fun j hj => (hT.mono j (Finset.mem_range.1 hj)).smul
    (sub_nonneg.2 (stepPart_mono hT hJ j hst))

lemma joinPath_rate {s t : ℝ} (hst : s ≤ t) :
    (joinPath J T t - joinPath J T s).trace ≤ (r + 1) * (t - s) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hd := stepTime_dates hT hJ
  rw [joinPath_sub, trace_sum]
  have h1 : ∀ j ∈ Finset.range J, ((stepPart J T j t - stepPart J T j s) • (T (j + 1) - T j)).trace ≤
      (r + 1) * ((min t (stepTime J T (j + 1)) - min s (stepTime J T (j + 1))) -
        (min t (stepTime J T j) - min s (stepTime J T j))) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hp := stepTime_pos hT hJ hj
    have h2 : (T (j + 1) - T j).trace ≤ (r + 1) * (stepTime J T (j + 1) - stepTime J T j) := by
      rw [stepTime_gap hJ hj, mul_div_cancel₀ _ hr.ne']
      have : (0 : ℝ) ≤ 1 / J := by positivity
      linarith
    rw [trace_smul, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h2
      (sub_nonneg.2 (stepPart_mono hT hJ j hst))).trans (le_of_eq ?_)
    rw [stepPart, stepPart]
    field_simp
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub fun j =>
    min t (stepTime J T j) - min s (stepTime J T j)]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h3 := min_gap (hd.zero.trans_le zero_le_one) hst
  rw [hd.zero, hd.last]
  have h4 : min t (1 : ℝ) - min s 1 ≤ t - s := by
    rcases le_total s 1 with h | h <;> rcases le_total t 1 with h' | h' <;>
    simp_all only [min_eq_left, min_eq_right] <;> linarith
  have h5 : min s (0 : ℝ) ≤ min t 0 := min_le_min hst le_rfl
  linarith

end

/-- The continuous schedule through a finite one. -/
def joinSchedule (hT : Schedule J T) (hJ : 0 < J) : PathSchedule r where
  val := joinPath J T
  cont := cont_of_trace (fun _ _ h => joinPath_mono hT hJ h) fun _ _ h => joinPath_rate hT hJ h
  mono _ _ h := joinPath_mono hT hJ h
  zero := by rw [← (stepTime_dates hT hJ).zero, joinPath_at hT hJ (Nat.zero_le J), hT.zero]
  one := by rw [← (stepTime_dates hT hJ).last, joinPath_at hT hJ le_rfl, hT.one]

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A delayed displacement on the interpolation** has the same output law, and its error at every
time is at most what remains of the schedule. -/
theorem join_displacement (hT : Schedule J T) (hJ : 0 < J)
    (M : PathMotion (joinSchedule hT hJ) P) {D : Input r J → Fin r → ℝ} (hD : Delayed J T 1 D)
    (u : ℝ) : ∃ D' : Ω → Fin r → ℝ, M.Admits D' ∧
      P.map (fun ω => M.path 1 ω + u • D' ω) = outputLaw J T u D ∧
      (∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D' ω) ^ 2 ∂P ≤ a ⬝ᵥ a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Fin r → ℝ,
        a ⬝ᵥ M.miss D' t *ᵥ a ≤ a ⬝ᵥ (1 - (joinSchedule hT hJ).val t) *ᵥ a := by
  have hd := stepTime_dates hT hJ
  have hs := M.sample_meas hd
  have hv : ∀ j ≤ J, (joinSchedule hT hJ).val (stepTime J T j) = T j := fun j hj =>
    joinPath_at hT hJ hj
  have hlaw : P.map (M.sample J (stepTime J T)) = inputs J T := by
    rw [M.sample_law hd, inputs, inputs]
    congr 2
    funext j
    rw [hv _ j.2, hv _ j.2.le]
  have hsq : ∀ F : Input r J → Fin r → ℝ, MemLp F 2 (inputs J T) →
      MemLp (fun ω => F (M.sample J (stepTime J T) ω)) 2 P := fun F hF => by
    rw [← hlaw] at hF
    exact hF.comp_of_map hs.aemeasurable
  have hint : ∀ F : Input r J → Fin r → ℝ, Measurable F → ∀ a : Fin r → ℝ,
      ∫ ω, (a ⬝ᵥ F (M.sample J (stepTime J T) ω)) ^ 2 ∂P =
        ∫ p, (a ⬝ᵥ F p) ^ 2 ∂(inputs J T) := fun F hF a => by
    rw [← hlaw, integral_map hs.aemeasurable]
    exact Measurable.aestronglyMeasurable (by unfold dotProduct; fun_prop)
  have hDk : Measurable[M.past 1] fun ω => D (M.sample J (stepTime J T) ω) := by
    have h1 := M.sample_before hd (le_refl J)
    rw [hd.last, before_full] at h1
    exact hD.meas.comp h1
  have hD2 := hsq D hD.sq
  refine ⟨fun ω => D (M.sample J (stepTime J T) ω), ⟨hDk, hD2⟩, ?_, fun a => ?_,
    fun t ht a => ?_⟩
  · have hm : Measurable fun p : Input r J => ∑ j, p.2 j + u • D p := by
      have := hD.meas; fun_prop
    rw [outputLaw, ← hlaw, Measure.map_map hm hs]
    congr 1
    funext ω
    rw [← M.sample_sum hd ω]
    rfl
  · rw [hint D hD.meas a]
    simpa using hD.total a
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [M.miss_one ⟨hDk, hD2⟩, (joinSchedule hT hJ).one, sub_self]
    -- the step that contains the time
    obtain ⟨j, hj, h1, h2⟩ : ∃ j < J, stepTime J T j ≤ t ∧ t < stepTime J T (j + 1) := by
      classical
      have hex : ∃ j, t < stepTime J T j := ⟨J, by rw [hd.last]; exact ht1⟩
      have h0 : Nat.find hex ≠ 0 := fun h => by
        have h3 := Nat.find_spec hex
        rw [h, hd.zero] at h3
        exact absurd ht.1 (not_le.2 h3)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h4 : Nat.find hex ≤ J := Nat.find_min' hex (by rw [hd.last]; exact ht1)
      refine ⟨j, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
      have h3 := Nat.find_spec hex
      rwa [hj] at h3
    have hg : Measurable[M.past t] fun ω => guess T D j (M.sample J (stepTime J T) ω) :=
      ((guess_before (S := T) (D := D) j).comp (M.sample_before hd hj.le)).mono (M.mono h1) le_rfl
    have hgm : Measurable (guess T D j) := (guess_before j).mono (Access.before_le r J j) le_rfl
    refine (M.miss_le hD2 (hsq _ (guess_memLp hD.sq j)) hg a).trans ?_
    have h3 := hint (fun p => D p - guess T D j p) (hD.meas.sub hgm) a
    refine h3.trans_le ((hD.delay j hj a).trans ?_)
    rw [← hv _ (Nat.succ_le_of_lt hj), form_rest, form_rest]
    have h4 := form_nonneg ((joinSchedule hT hJ).mono _ _ h2.le) a
    rw [form_sub] at h4
    linarith

end Band

#print axioms Band.join_displacement
