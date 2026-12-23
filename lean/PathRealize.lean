import PathRows

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathRealize.lean.

/-! Bounds on the rows of a motion, and the converse construction: rows with independent steps are
reproduced exactly on any motion along the schedule, from the seed and the grid increments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band
open Access (Input inputs before Schedule)

variable {r : ℕ} {S : PathSchedule r} {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}
  (M : PathMotion S P) {m : ℕ} {d : ℕ → ℝ} {D : Ω → Fin r → ℝ}

lemma diff_sq {F G : Ω → Fin r → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) {a : Fin r → ℝ}
    {C : ℝ} (h1 : ∫ p, (a ⬝ᵥ F p) ^ 2 ∂P ≤ C) (h2 : ∫ p, (a ⬝ᵥ G p) ^ 2 ∂P ≤ C) :
    ∫ p, (a ⬝ᵥ (F p - G p)) ^ 2 ∂P ≤ 4 * C := by
  have i1 := (Access.memLp_dotProduct hF a).integrable_sq
  have i2 := (Access.memLp_dotProduct hG a).integrable_sq
  have h3 : ∫ p, (a ⬝ᵥ (F p - G p)) ^ 2 ∂P ≤
      ∫ p, (2 * (a ⬝ᵥ F p) ^ 2 + 2 * (a ⬝ᵥ G p) ^ 2) ∂P := by
    refine integral_mono (Access.memLp_dotProduct (hF.sub hG) a).integrable_sq
      ((i1.const_mul 2).add (i2.const_mul 2)) fun p => ?_
    simp only [dotProduct_sub]
    nlinarith [sq_nonneg (a ⬝ᵥ F p + a ⬝ᵥ G p)]
  rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
    integral_const_mul] at h3
  linarith

section
variable [IsProbabilityMeasure P]

lemma PathMotion.miss_total (hD : MemLp D 2 P) (t : ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ M.miss D t *ᵥ a ≤ ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P := by
  have h := M.miss_le hD (t := t) (G := fun _ => 0) MemLp.zero measurable_const a
  simpa using h

/-- Second moments of the changes of the predictions. -/
lemma PathMotion.mark_sq (hD : MemLp D 2 P)
    (h : ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P ≤ a ⬝ᵥ a) (i : ℕ) (a : Fin r → ℝ) :
    ∫ ω, (a ⬝ᵥ M.mark D d i ω) ^ 2 ∂P ≤ 4 * (a ⬝ᵥ a) := by
  have hm : ∀ j, ∫ ω, (a ⬝ᵥ (D ω - M.guess D d j ω)) ^ 2 ∂P ≤ a ⬝ᵥ a := fun j =>
    (M.miss_form hD (d j) a).symm.trans_le ((M.miss_total hD _ a).trans (h a))
  cases i with
  | zero =>
    have h1 := diff_sq hD (hD.sub (M.guess_memLp (d := d) hD 0)) (h a) (hm 0)
    simpa [PathMotion.mark] using h1
  | succ i =>
    have h1 := diff_sq (hD.sub (M.guess_memLp (d := d) hD i))
      (hD.sub (M.guess_memLp (d := d) hD (i + 1))) (hm i) (hm (i + 1))
    simpa [PathMotion.mark] using h1

/-- The second moment of the rows has a bound that depends only on `r` and the number of dates. -/
lemma PathMotion.rows_moment (hd : Dates (m + 1) d) (hD : MemLp D 2 P)
    (h : ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P ≤ a ⬝ᵥ a) :
    ∫ ω, ‖M.rows D d (m + 1) ω‖ ^ 2 ∂P ≤ ((m : ℝ) + 1) * (r * 5) := by
  have l1 : ∀ i : Fin (m + 1), MemLp (fun ω => M.path (d (i + 1)) ω - M.path (d i) ω) 2 P :=
    fun i => M.inc_memLp (hd.mem i.2.le).1 (hd.mono i.1.le_succ) (hd.mem i.2).2
  have i1 := fun i => Access.integrable_len (l1 i)
  have i2 : ∀ i : Fin (m + 1), Integrable (fun ω => M.mark D d i ω ⬝ᵥ M.mark D d i ω) P :=
    fun i => Access.integrable_len (M.mark_memLp hD i)
  have b1 : ∀ i : Fin (m + 1), ∫ ω, (M.path (d (i + 1)) ω - M.path (d i) ω) ⬝ᵥ
      (M.path (d (i + 1)) ω - M.path (d i) ω) ∂P ≤ r * 1 := fun i =>
    len_from_forms (l1 i) fun a => by
      rw [M.inc_sq (hd.mem i.2.le).1 (hd.mono i.1.le_succ) (hd.mem i.2).2, form_sub, one_mul]
      have h1 := form_nonneg (S.mono _ _ (hd.mem i.2).2) a
      have h2 := form_nonneg (S.mono _ _ (hd.mem i.2.le).1) a
      rw [S.one, form_rest] at h1
      rw [S.zero, sub_zero] at h2
      linarith
  have b2 : ∀ i : Fin (m + 1), ∫ ω, M.mark D d i ω ⬝ᵥ M.mark D d i ω ∂P ≤ r * 4 :=
    fun i => len_from_forms (M.mark_memLp hD i) fun a => M.mark_sq hD h i a
  have h1 : ∫ ω, ‖M.rows D d (m + 1) ω‖ ^ 2 ∂P ≤
      ∫ ω, (∑ i : Fin (m + 1), (M.path (d (i + 1)) ω - M.path (d i) ω) ⬝ᵥ
        (M.path (d (i + 1)) ω - M.path (d i) ω) +
        ∑ i : Fin (m + 1), M.mark D d i ω ⬝ᵥ M.mark D d i ω) ∂P :=
    integral_mono ((M.rows_memLp hd hD).integrable_norm_pow two_ne_zero)
      ((integrable_finsetSum _ fun i _ => i1 i).add (integrable_finsetSum _ fun i _ => i2 i))
      fun ω => norm_rows_sq _
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i] at h1
  refine h1.trans ((add_le_add (Finset.sum_le_sum fun i _ => b1 i)
    (Finset.sum_le_sum fun i _ => b2 i)).trans (le_of_eq ?_))
  simp; ring

/-- **Rows with independent steps are reproduced on the motion.** The displacement has the given
output law and second moments, and its prediction errors at the dates are at most those of the
rows. -/
theorem PathMotion.realize (hd : Dates (m + 1) d) {ρ : Measure (Access.Rows r (m + 1))}
    [IsProbabilityMeasure ρ] (h2 : MemLp (fun x => x) 2 ρ)
    (hρ : FreshSteps (fun j => S.val (d j)) ρ) (u : ℝ) :
    ∃ D, M.Admits D ∧ P.map (fun ω => M.path 1 ω + u • D ω) = ρ.map (Access.out u) ∧
      (∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P = ∫ x, (a ⬝ᵥ Access.disp x) ^ 2 ∂ρ) ∧
      ∀ i ≤ m, ∀ a : Fin r → ℝ, a ⬝ᵥ M.miss D (d i) *ᵥ a ≤
        ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ := by
  obtain ⟨H, hH, hcut, hlaw⟩ := Access.marks hρ
  have hs := M.sample_meas hd
  let R : Ω → Access.Rows r (m + 1) := fun ω =>
    ((M.sample (m + 1) d ω).2, fun j => H j (M.sample (m + 1) d ω))
  have hF : Measurable fun p : Input r (m + 1) => (p.2, fun j => H j p) :=
    measurable_snd.prodMk (measurable_pi_iff.2 fun j => hH j)
  have hR : Measurable R := hF.comp hs
  have hRlaw : P.map R = ρ := by
    rw [← hlaw]
    have h1 := M.sample_law hd
    rw [inputs] at h1
    rw [← h1, Measure.map_map hF hs]
    rfl
  have hR2 : MemLp R 2 P := by
    rw [← hRlaw] at h2
    exact (memLp_map_measure_iff (by fun_prop) hR.aemeasurable).1 h2
  have hint : ∀ f : Access.Rows r (m + 1) → ℝ, Continuous f →
      ∫ ω, f (R ω) ∂P = ∫ x, f x ∂ρ := fun f hf => by
    rw [← hRlaw, integral_map hR.aemeasurable hf.aestronglyMeasurable]
  have hj : ∀ j : Fin (m + 1), Measurable[M.past (d j)] fun ω => H j (M.sample (m + 1) d ω) :=
    fun j => by
      have h1 := (hH j).comp ((Access.measurable_before r (m + 1) j).comp
        (M.sample_before hd j.2.le))
      have e : (fun ω => H j (M.sample (m + 1) d ω)) = H j ∘
          (fun p : Input r (m + 1) => (p.1, Access.cut j p.2)) ∘ M.sample (m + 1) d :=
        funext fun ω => hcut j _
      rw [e]; exact h1
  have hdl : Continuous (Access.disp : Access.Rows r (m + 1) → Fin r → ℝ) := by
    unfold Access.disp; fun_prop
  have hD2 : MemLp (fun ω => Access.disp (R ω)) 2 P := by
    unfold Access.disp
    exact memLp_finsetSum _ fun j _ => (memLp_pi_iff.1 (memLp_prod_iff.1 hR2).2) j
  have h1m : (1 : ℝ) = d (m + 1) := hd.last.symm
  refine ⟨fun ω => Access.disp (R ω), ⟨?_, hD2⟩, ?_, fun a => ?_, fun i hi a => ?_⟩
  · unfold Access.disp
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact (hj j).mono (M.mono (hd.mem j.2.le).2) le_rfl
  · have hco : Continuous (Access.out u : Access.Rows r (m + 1) → Fin r → ℝ) := by
      unfold Access.out Access.incr Access.disp; fun_prop
    rw [← hRlaw, Measure.map_map hco.measurable hR]
    congr 1
    funext ω
    rw [← M.sample_sum hd ω]
    rfl
  · exact hint (fun x => (a ⬝ᵥ Access.disp x) ^ 2) (by unfold dotProduct; fun_prop)
  · have hcl : Continuous fun x : Access.Rows r (m + 1) =>
        ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    rw [← hint (fun x => (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2)
      (by unfold dotProduct; fun_prop)]
    let G : Ω → Fin r → ℝ := fun ω => ∑ j : Fin (m + 1), if j.1 ≤ i then (R ω).2 j else 0
    have hG2 : MemLp G 2 P := memLp_finsetSum _ fun j _ => by
      split_ifs
      · exact (memLp_pi_iff.1 (memLp_prod_iff.1 hR2).2) j
      · exact MemLp.zero
    have hGm : Measurable[M.past (d i)] G := by
      refine Finset.measurable_fun_sum _ fun j _ => ?_
      split_ifs with h
      · exact (hj j).mono (M.mono (hd.mono h)) le_rfl
      · exact measurable_const
    refine (M.miss_le hD2 hG2 hGm a).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have e : Access.disp (R ω) - G ω = ∑ j : Fin (m + 1), if i < j.1 then (R ω).2 j else 0 := by
      rw [Access.disp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j.1 ≤ i
      · rw [if_pos h, if_neg (by omega), sub_self]
      · rw [if_neg h, if_pos (by omega), sub_zero]
    simp only [e]

end

end Band

#print axioms Band.PathMotion.realize
