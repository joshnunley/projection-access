import PathWalk

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathRows.lean.

/-! The joint law of the grid increments of a motion and of the changes of the best predictions of
a displacement. Each increment is independent of the rows before it. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Schedule probe)

variable {r : ℕ} {S : PathSchedule r}

/-- Each increment has its Gaussian law and is independent of the rows before it. -/
def FreshSteps {J : ℕ} (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (ρ : Measure (Access.Rows r J)) : Prop :=
  ∀ j : Fin J, ρ.map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
    (ρ.map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod
      (Access.gauss (T (j + 1) - T j))

/-- The trigonometric form of the independence. -/
lemma FreshSteps.test {J : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} {ρ : Measure (Access.Rows r J)}
    [IsProbabilityMeasure ρ] (h : FreshSteps T ρ) (hT : Schedule J T) (j : Fin J)
    (s t : Fin J → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ) :
    ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂ρ =
      Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s t x) ∂ρ := by
  let φ : Access.Rows r J → ℝ := fun y => ∑ i, s i ⬝ᵥ y.1 i + ∑ i, t i ⬝ᵥ y.2 i
  have hφ : Continuous φ := by unfold φ dotProduct; fun_prop
  have hm : Measurable fun x : Access.Rows r J => (Access.cut j x.1, Access.cut (j + 1) x.2) := by
    fun_prop
  have hm2 : Measurable fun x : Access.Rows r J =>
      ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j) := by fun_prop
  have hp := Measure.isProbabilityMeasure_map (μ := ρ) hm.aemeasurable
  let F : Access.Rows r J × (Fin r → ℝ) → ℝ := fun p => Real.cos ((θ + φ p.1) + p.2 ⬝ᵥ v)
  have hF : Continuous F := by unfold F dotProduct; fun_prop
  have h1 : ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂ρ =
      ∫ p, F p ∂(ρ.map fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) := by
    rw [integral_map hm2.aemeasurable hF.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [F, ← add_assoc]
    rfl
  have h2 : ∫ x, Real.cos (θ + probe j s t x) ∂ρ =
      ∫ y, Real.cos (θ + φ y) ∂(ρ.map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)) := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    rfl
  rw [h1, h2, h j, integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable 1
    (Eventually.of_forall fun p => Real.abs_cos_le_one _)), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => cos_shift (hT.mono j j.2) (θ + φ y) v)

/-- The independence is kept by mixtures. -/
lemma FreshSteps.mix {J : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} {ρ σ : Measure (Access.Rows r J)}
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (h : FreshSteps T ρ) (h' : FreshSteps T σ) (a b : ℝ≥0∞) :
    FreshSteps T (a • ρ + b • σ) := fun j => by
  have hm : Measurable fun x : Access.Rows r J => (Access.cut j x.1, Access.cut (j + 1) x.2) := by
    fun_prop
  have hm2 : Measurable fun x : Access.Rows r J =>
      ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j) := by fun_prop
  rw [Measure.map_add _ _ hm2, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, h j, h' j, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left]

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} (M : PathMotion S P) {m : ℕ}
  {d : ℕ → ℝ} {D : Ω → Fin r → ℝ}

/-- The best prediction at a date. -/
def PathMotion.guess (D : Ω → Fin r → ℝ) (d : ℕ → ℝ) (j : ℕ) : Ω → Fin r → ℝ :=
  P[D | M.past (d j)]

/-- The changes of the best predictions. -/
def PathMotion.mark (D : Ω → Fin r → ℝ) (d : ℕ → ℝ) : ℕ → Ω → Fin r → ℝ
  | 0 => M.guess D d 0
  | i + 1 => M.guess D d (i + 1) - M.guess D d i

/-- The increments and the changes of the predictions. -/
def PathMotion.rows (D : Ω → Fin r → ℝ) (d : ℕ → ℝ) (n : ℕ) (ω : Ω) : Access.Rows r n :=
  (fun i => M.path (d (i + 1)) ω - M.path (d i) ω, fun i => M.mark D d i ω)

lemma PathMotion.guess_known (j : ℕ) : Measurable[M.past (d j)] (M.guess D d j) :=
  stronglyMeasurable_condExp.measurable

lemma PathMotion.guess_memLp (hD : MemLp D 2 P) (j : ℕ) : MemLp (M.guess D d j) 2 P :=
  hD.condExp (by norm_num)

lemma PathMotion.mark_known (hd : Monotone d) (j : ℕ) :
    Measurable[M.past (d j)] (M.mark D d j) := by
  cases j with
  | zero => exact M.guess_known 0
  | succ j =>
    exact (M.guess_known (j + 1)).sub
      ((M.guess_known j).mono (M.mono (hd j.le_succ)) le_rfl)

lemma PathMotion.mark_memLp (hD : MemLp D 2 P) (j : ℕ) : MemLp (M.mark D d j) 2 P := by
  cases j with
  | zero => exact M.guess_memLp hD 0
  | succ j => exact (M.guess_memLp hD (j + 1)).sub (M.guess_memLp hD j)

lemma PathMotion.mark_later (i n : ℕ) (hi : i ≤ n) (ω : Ω) :
    ∑ j ∈ Finset.range (n + 1), (if i < j then M.mark D d j ω else 0) =
      M.guess D d n ω - M.guess D d i ω := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.1 hj; omega)
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega)]
    simp [PathMotion.mark]

lemma PathMotion.mark_sum (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range (n + 1), M.mark D d j ω = M.guess D d n ω := by
  induction n with
  | zero => simp [PathMotion.mark]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [PathMotion.mark]

lemma PathMotion.rows_meas (hd : Dates (m + 1) d) : Measurable (M.rows D d (m + 1)) :=
  (measurable_pi_iff.2 fun i => (M.path_meas (hd.mem i.2)).sub (M.path_meas (hd.mem i.2.le))).prodMk
    (measurable_pi_iff.2 fun i => (M.mark_known hd.mono i).mono (M.le _) le_rfl)

/-- **The rows of a motion have independent steps.** -/
theorem PathMotion.rows_steps [IsProbabilityMeasure P] (hd : Dates (m + 1) d) :
    FreshSteps (fun j => S.val (d j)) (P.map (M.rows D d (m + 1))) := fun j => by
  have hR := M.rows_meas (D := D) hd
  have hm : Measurable fun x : Access.Rows r (m + 1) =>
      (Access.cut j x.1, Access.cut (j + 1) x.2) := by fun_prop
  have hm2 : Measurable fun x : Access.Rows r (m + 1) =>
      ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j) := by fun_prop
  have h0 := hd.mem j.2.le
  have h1 := hd.mem j.2
  have hinc : Measurable fun ω => M.path (d (j + 1)) ω - M.path (d j) ω :=
    (M.path_meas h1).sub (M.path_meas h0)
  have hpast : Measurable[M.past (d j)] fun ω => (Access.cut j (M.rows D d (m + 1) ω).1,
      Access.cut (j + 1) (M.rows D d (m + 1) ω).2) := by
    refine Measurable.prodMk ?_ ?_
    · refine @measurable_pi_lambda _ _ _ (M.past (d j)) _ _ fun i => ?_
      by_cases hi : i.1 < j.1
      · simp only [Access.cut, if_pos hi]
        exact ((M.known _ (hd.mem i.2)).mono (M.mono (hd.mono hi)) le_rfl).sub
          ((M.known _ (hd.mem i.2.le)).mono (M.mono (hd.mono hi.le)) le_rfl)
      · simp only [Access.cut, if_neg hi]; exact measurable_const
    · refine @measurable_pi_lambda _ _ _ (M.past (d j)) _ _ fun i => ?_
      by_cases hi : i.1 < j.1 + 1
      · simp only [Access.cut, if_pos hi]
        exact (M.mark_known hd.mono i).mono (M.mono (hd.mono (Nat.lt_succ_iff.1 hi))) le_rfl
      · simp only [Access.cut, if_neg hi]; exact measurable_const
  have hind : IndepFun (fun ω => (Access.cut j (M.rows D d (m + 1) ω).1,
      Access.cut (j + 1) (M.rows D d (m + 1) ω).2))
      (fun ω => M.path (d (j + 1)) ω - M.path (d j) ω) P :=
    indep_of_indep_of_le_left (M.fresh _ _ h0.1 (hd.mono j.1.le_succ) h1.2) hpast.comap_le
  rw [indepFun_iff_map_prod_eq_prod_map_map (hpast.mono (M.le _) le_rfl).aemeasurable
    hinc.aemeasurable,
    M.step _ _ h0.1 (hd.mono j.1.le_succ) h1.2] at hind
  rw [Measure.map_map hm2 hR, Measure.map_map hm hR]
  exact hind

lemma PathMotion.rows_incr (hd : Dates (m + 1) d) (ω : Ω) :
    Access.incr (M.rows D d (m + 1) ω) = M.path 1 ω := M.sample_sum hd ω

lemma PathMotion.inc_memLp {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    MemLp (fun ω => M.path t ω - M.path s ω) 2 P := by
  have hm : Measurable fun ω => M.path t ω - M.path s ω :=
    (M.path_meas ⟨hs.trans hst, ht⟩).sub (M.path_meas ⟨hs, hst.trans ht⟩)
  refine (memLp_map_measure_iff (g := fun x => x) (by fun_prop) hm.aemeasurable).1 ?_
  rw [M.step s t hs hst ht]
  exact Access.gauss_memLp _

lemma PathMotion.inc_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (a : Fin r → ℝ) :
    ∫ ω, (a ⬝ᵥ (M.path t ω - M.path s ω)) ^ 2 ∂P = a ⬝ᵥ (S.val t - S.val s) *ᵥ a := by
  have hm : Measurable fun ω => M.path t ω - M.path s ω :=
    (M.path_meas ⟨hs.trans hst, ht⟩).sub (M.path_meas ⟨hs, hst.trans ht⟩)
  have hc : Continuous fun x : Fin r → ℝ => (a ⬝ᵥ x) ^ 2 := by unfold dotProduct; fun_prop
  rw [← integral_map (φ := fun ω => M.path t ω - M.path s ω) (f := fun x => (a ⬝ᵥ x) ^ 2)
    hm.aemeasurable hc.aestronglyMeasurable, M.step s t hs hst ht]
  exact Access.gauss_sq (S.mono s t hst) a

lemma PathMotion.rows_memLp (hd : Dates (m + 1) d) (hD : MemLp D 2 P) :
    MemLp (M.rows D d (m + 1)) 2 P :=
  memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun i => M.inc_memLp (hd.mem i.2.le).1
    (hd.mono i.1.le_succ) (hd.mem i.2).2, memLp_pi_iff.2 fun i => M.mark_memLp hD i⟩

section
variable [IsProbabilityMeasure P]

lemma PathMotion.guess_last (hd : d m = 1) (hD : M.Admits D) : M.guess D d m = D := by
  rw [PathMotion.guess, hd]
  exact condExp_of_stronglyMeasurable (M.le 1) hD.known.stronglyMeasurable
    (hD.sq.integrable (by norm_num))

lemma PathMotion.rows_disp (hd : d m = 1) (hD : M.Admits D) (ω : Ω) :
    Access.disp (M.rows D d (m + 1) ω) = D ω := by
  have h := M.mark_sum (D := D) (d := d) m ω
  rw [M.guess_last hd hD, Finset.sum_range] at h
  exact h

lemma PathMotion.rows_later (hd : d m = 1) (hD : M.Admits D) {i : ℕ} (hi : i ≤ m) (ω : Ω) :
    (∑ j : Fin (m + 1), if i < j.1 then (M.rows D d (m + 1) ω).2 j else 0) =
      D ω - M.guess D d i ω := by
  have h := M.mark_later (D := D) (d := d) i m hi ω
  rw [M.guess_last hd hD, Finset.sum_range] at h
  exact h

end

end Band

#print axioms Band.PathMotion.rows_steps
