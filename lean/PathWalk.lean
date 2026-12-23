import PathMotion
import CoarseRows

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathWalk.lean.

/-! A motion seen at finitely many dates: the seed and the increments have the law of the inputs of
the finite schedule, and what is known on the grid is known to the motion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix MeasurableSpace
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed)

local notation "I" => unitInterval

variable {r : ℕ} {S : PathSchedule r}

/-- Dates from zero to one. -/
structure Dates (J : ℕ) (d : ℕ → ℝ) : Prop where
  zero : d 0 = 0
  mono : Monotone d
  last : d J = 1

lemma Dates.mem {J : ℕ} {d : ℕ → ℝ} (h : Dates J d) {j : ℕ} (hj : j ≤ J) :
    d j ∈ Icc (0 : ℝ) 1 := ⟨h.zero ▸ h.mono (Nat.zero_le j), h.last ▸ h.mono hj⟩

lemma Dates.schedule {J : ℕ} {d : ℕ → ℝ} (h : Dates J d) (S : PathSchedule r) :
    Schedule J fun j => S.val (d j) :=
  ⟨by rw [h.zero, S.zero], by rw [h.last, S.one], fun j _ => S.mono _ _ (h.mono j.le_succ)⟩

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} (M : PathMotion S P) {J : ℕ}
  {d : ℕ → ℝ}

/-- The seed and the increments between the dates. -/
def PathMotion.sample (J : ℕ) (d : ℕ → ℝ) (ω : Ω) : Input r J :=
  (M.seed ω, fun j => M.path (d (j + 1)) ω - M.path (d j) ω)

/-- What is known on the grid before a step is known to the motion. -/
lemma PathMotion.sample_before (hd : Dates J d) {j : ℕ} (hj : j ≤ J) :
    @Measurable _ _ (M.past (d j)) (before r J j) (M.sample J d) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable[M.past (d j)] M.seed :=
    M.seed_known.mono (M.mono (hd.mem hj).1) le_rfl
  suffices h2 : Measurable[M.past (d j)] fun ω => fun i : {i : Fin J // i.1 < j} =>
      (M.sample J d ω).2 i.1 from h1.prodMk h2
  refine @measurable_pi_lambda _ _ _ (M.past (d j)) _ _ fun i => ?_
  have hi : i.1.1 + 1 ≤ j := i.2
  exact ((M.known _ (hd.mem (hi.trans hj))).mono (M.mono (hd.mono hi)) le_rfl).sub
    ((M.known _ (hd.mem (by omega))).mono (M.mono (hd.mono (by omega))) le_rfl)

lemma PathMotion.seed_meas : Measurable M.seed := M.seed_known.mono (M.le 0) le_rfl

lemma PathMotion.sample_meas (hd : Dates J d) : Measurable (M.sample J d) :=
  M.seed_meas.prodMk (measurable_pi_iff.2 fun i =>
    (M.path_meas (hd.mem i.2)).sub (M.path_meas (hd.mem i.2.le)))

/-- The events of the seed and the first `m` increments. -/
def PathMotion.event (J : ℕ) (d : ℕ → ℝ) (s : Set I) (b : Fin J → Set (Fin r → ℝ)) (m : ℕ) :
    Set Ω := {ω | M.seed ω ∈ s ∧ ∀ j : Fin J, j.1 < m → (M.sample J d ω).2 j ∈ b j}

lemma PathMotion.event_known (hd : Dates J d) {s : Set I} (hs : MeasurableSet s)
    {b : Fin J → Set (Fin r → ℝ)} (hb : ∀ j, MeasurableSet (b j)) {m : ℕ} (hm : m ≤ J) :
    MeasurableSet[M.past (d m)] (M.event J d s b m) := by
  have h3 : M.event J d s b m =
      (M.sample J d) ⁻¹' {p | p.1 ∈ s ∧ ∀ j : Fin J, j.1 < m → p.2 j ∈ b j} := rfl
  rw [h3]
  refine M.sample_before hd hm ⟨{q | q.1 ∈ s ∧ ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈ b j.1},
    ?_, ?_⟩
  · refine (measurable_fst hs).inter ?_
    have : {q : I × ({i : Fin J // i.1 < m} → Fin r → ℝ) |
        ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈ b j.1} =
        ⋂ j : {i : Fin J // i.1 < m}, {q | q.2 j ∈ b j.1} := by ext q; simp
    change MeasurableSet {q : I × ({i : Fin J // i.1 < m} → Fin r → ℝ) |
      ∀ j : {i : Fin J // i.1 < m}, q.2 j ∈ b j.1}
    rw [this]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j).comp measurable_snd) (hb j.1)
  · ext p; simp

lemma PathMotion.event_succ {s : Set I} {b : Fin J → Set (Fin r → ℝ)} {m : ℕ} (hm : m < J) :
    M.event J d s b (m + 1) = M.event J d s b m ∩
      (fun ω => M.path (d (m + 1)) ω - M.path (d m) ω) ⁻¹' b ⟨m, hm⟩ := by
  ext ω
  simp only [PathMotion.event, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨⟨h2, fun j hj => h3 j (by omega)⟩, h3 ⟨m, hm⟩ (Nat.lt_succ_self m)⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨h2, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact h3 j h
    · have : j = ⟨m, hm⟩ := Fin.ext h
      rw [this]; exact h4

lemma PathMotion.event_prob [IsProbabilityMeasure P] (hd : Dates J d) {s : Set I}
    (hs : MeasurableSet s) {b : Fin J → Set (Fin r → ℝ)} (hb : ∀ j, MeasurableSet (b j)) {m : ℕ}
    (hm : m ≤ J) : P (M.event J d s b m) = volume s * ∏ j ∈ Finset.range m, if h : j < J then
      Access.gauss (S.val (d (j + 1)) - S.val (d j)) (b ⟨j, h⟩) else 1 := by
  induction m with
  | zero =>
    have : M.event J d s b 0 = M.seed ⁻¹' s := by ext ω; simp [PathMotion.event]
    rw [this, ← Measure.map_apply M.seed_meas hs, M.seed_law]; simp
  | succ m ih =>
    have hmJ : m < J := hm
    have h0 := hd.mem hmJ.le
    have h1 := hd.mem hm
    have hi := (Indep_iff _ _ P).1 (M.fresh _ _ h0.1 (hd.mono m.le_succ) h1.2) _ _
      (M.event_known hd hs hb hmJ.le) ⟨b ⟨m, hmJ⟩, hb _, rfl⟩
    have hdm : Measurable fun ω => M.path (d (m + 1)) ω - M.path (d m) ω :=
      (M.path_meas h1).sub (M.path_meas h0)
    have h5 := Measure.map_apply (μ := P) hdm (hb ⟨m, hmJ⟩)
    rw [M.step _ _ h0.1 (hd.mono m.le_succ) h1.2] at h5
    rw [M.event_succ hmJ, hi, ih hmJ.le, Finset.prod_range_succ, dif_pos hmJ, mul_assoc, h5]

/-- **The seed and the increments have the law of the inputs of the finite schedule.** -/
theorem PathMotion.sample_law [IsProbabilityMeasure P] (hd : Dates J d) :
    P.map (M.sample J d) = inputs J fun j => S.val (d j) := by
  have hm := M.sample_meas hd
  rw [inputs]
  refine (Measure.prod_eq_generateFrom generateFrom_measurableSet generateFrom_pi
    isPiSystem_measurableSet isPiSystem_pi (volume : Measure I).toFiniteSpanningSetsIn
    ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, by simp⟩,
      fun _ => measure_lt_top _ _, iUnion_const _⟩ ?_).symm
  rintro s hs _ ⟨b, hb, rfl⟩
  have hs : MeasurableSet s := hs
  have hb : ∀ j, MeasurableSet (b j) := fun j => hb j (mem_univ j)
  have e : (M.sample J d) ⁻¹' (s ×ˢ univ.pi b) = M.event J d s b J := by
    ext ω
    simp [PathMotion.event, PathMotion.sample, Set.mem_pi]
  rw [Measure.map_apply hm (hs.prod (MeasurableSet.univ_pi hb)), e, M.event_prob hd hs hb le_rfl,
    Measure.pi_pi]
  congr 1
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl fun j _ => by simp

lemma PathMotion.sample_sum (hd : Dates J d) (ω : Ω) :
    ∑ j, (M.sample J d ω).2 j = M.path 1 ω := by
  have h := Finset.sum_range_sub (fun j => M.path (d j) ω) J
  rw [hd.last, hd.zero, M.zero, sub_zero, Finset.sum_range] at h
  exact h

end Band

#print axioms Band.PathMotion.sample_law
