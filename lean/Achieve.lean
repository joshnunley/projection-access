import Slim

/-! Every law of the region can be fitted with probability tending to one: the lower bounds of
Theorems 1 and 2. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

lemma W2_symm {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ)) : W2 μ ν = W2 ν μ := by
  have key : ∀ μ ν : Measure (ι → ℝ), W2 μ ν ≤ W2 ν μ := by
    intro μ ν
    unfold W2
    refine ENNReal.rpow_le_rpow (le_iInf₂ fun γ hγ => ?_) (by norm_num)
    have h1 : (γ.map Prod.swap).map Prod.fst = μ := by
      rw [Measure.map_map measurable_fst measurable_swap]; exact hγ.2
    have h2 : (γ.map Prod.swap).map Prod.snd = ν := by
      rw [Measure.map_map measurable_snd measurable_swap]; exact hγ.1
    refine (iInf₂_le (γ.map Prod.swap) (show _ ∧ _ from ⟨h1, h2⟩)).trans (le_of_eq ?_)
    · rw [lintegral_map (by unfold dotProduct; fun_prop) measurable_swap]
      refine lintegral_congr fun x => ?_
      congr 1
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub x.1 x.2, neg_dotProduct_neg]
  exact le_antisymm (key μ ν) (key ν μ)

namespace Procedure
variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ} (P : Procedure Ω n d w r)

/-- The deterministic procedure for a fixed value of the seed. -/
def fix (ω : Ω) : Procedure Unit n d w r where
  forward j x := P.forward j (ω, x.2)
  backward j x := P.backward j (ω, x.2)
  frame x := P.frame (ω, x.2)
  forward_meas j := (P.forward_meas j).comp (measurable_const.prodMk measurable_snd)
  backward_meas j := (P.backward_meas j).comp (measurable_const.prodMk measurable_snd)
  frame_meas := P.frame_meas.comp (measurable_const.prodMk measurable_snd)
  orth _ := P.orth _

lemma fix_replies (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) :
    (P.fix ω).replies () X j = P.replies ω X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (P.fix ω).behind j () X ((P.fix ω).ahead j () X ((P.fix ω).replies () X j)) = _
    rw [ih]
    rfl

lemma fix_fitted (ω : Ω) (m : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) :
    (P.fix ω).fitted m ((), X) = P.fitted m (ω, X) := by
  unfold fitted output
  rw [fix_replies]
  rfl

/-- Some value of the seed is at least as good as the average. -/
lemma exists_fix (hn : 0 < n) (m : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin r → ℝ)) (ε : ℝ≥0∞) {η : ℝ≥0∞}
    (h : (μ.prod (gmat (Fin n) (Fin d))) {x | ε ≤ W2 (P.fitted m x) ν} ≤ η) :
    ∃ ω, gmat (Fin n) (Fin d) {X | ε ≤ W2 ((P.fix ω).fitted m ((), X)) ν} ≤ η := by
  have hs : MeasurableSet {x | ε ≤ W2 (P.fitted m x) ν} := by
    have := P.measurableSet_fitted hn m {ν} ε
    simpa only [distW2_singleton] using this
  rw [Measure.prod_apply hs] at h
  obtain ⟨ω, hω⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := gmat (Fin n) (Fin d)) hs).aemeasurable
  refine ⟨ω, le_trans (le_of_eq ?_) (hω.trans h)⟩
  simp only [fix_fitted]
  rfl

end Procedure

/-- **Lower bound of Theorem 2.** Every law of the region for `m` rounds is fitted to any fixed
accuracy, with probability tending to one, by a deterministic procedure with `m` rounds whose
requests have `r` columns. -/
theorem rounds_lower (r m : ℕ) (u : ℝ) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ roundRegion r m u)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d : ℕ, 0 < n → D₀ ≤ d → |√(d / n : ℝ) - u| ≤ κ →
      ∃ P : Procedure Unit n d r r, gmat (Fin n) (Fin d)
        {X | ENNReal.ofReal ε ≤ W2 (P.fitted m ((), X)) ν} ≤ ENNReal.ofReal η := by
  obtain ⟨hνP, hν⟩ := hν
  obtain ⟨ν', h1, h2⟩ := hν (ENNReal.ofReal (ε / 4)) (by simpa using by positivity)
  have hν' := roundOutputs_prob ν' h1
  obtain ⟨w, p, hw, ⟨q⟩, h3⟩ := plan_exists h1 (by positivity : 0 < ε / 4)
  obtain ⟨κ, hκ, D₀, h4⟩ := p.succeeds u (by positivity : 0 < ε / 2) hη
  refine ⟨κ, hκ, max D₀ r, fun n d hn hd hu => ?_⟩
  have hr : r ≤ d := (le_max_right _ _).trans hd
  have hlaw : IsProbabilityMeasure (p.law u) :=
    Measure.isProbabilityMeasure_map (p.measurable_row u).aemeasurable
  have h5 := h4 n d hn ((le_max_left _ _).trans hd) hu hr
  have h6 : ((seeds n).prod (gmat (Fin n) (Fin d)))
      {x | ENNReal.ofReal ε ≤ W2 ((q.procedure n hr).fitted m x) ν} ≤ ENNReal.ofReal η := by
    refine (measure_mono fun x hx => ?_).trans h5
    have e1 : (q.procedure n hr).fitted m x = (p.procedure n hr).fitted m x := by
      unfold Procedure.fitted
      rw [q.output_eq]
    rw [Set.mem_ofPred_eq, e1] at hx
    rw [Set.mem_ofPred_eq]
    by_contra h7
    have h8 : W2 ((p.procedure n hr).fitted m x) ν < ENNReal.ofReal ε := by
      calc W2 ((p.procedure n hr).fitted m x) ν ≤
          W2 ((p.procedure n hr).fitted m x) (p.law u) + (W2 (p.law u) ν' + W2 ν' ν) :=
            (W2_triangle _ (p.law u) _).trans (add_le_add le_rfl (W2_triangle _ ν' _))
        _ < ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
            rw [W2_symm ν' ν]
            exact ENNReal.add_lt_add (not_le.1 h7)
              (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3) h3 h2)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact absurd hx (not_le.2 h8)
  obtain ⟨ω, hω⟩ := (q.procedure n hr).exists_fix hn m (seeds n) ν _ h6
  exact ⟨(q.procedure n hr).fix ω, hω⟩

end Access

#print axioms Access.rounds_lower
