import Achieve

/-! A schedule with an empty first step: the region of Theorem 1 is the union of the regions
for a fixed number of rounds, up to closure. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

lemma gauss_null (r : ℕ) : gauss (0 : Matrix (Fin r) (Fin r) ℝ) = Measure.dirac 0 := by
  refine (gauss_ext PosSemidef.zero fun a => ?_).symm
  simp

section drop
variable {r J : ℕ}

/-- Forget the first increment. -/
def drop (x : Input r (J + 1)) : Input r J := (x.1, fun j => x.2 j.succ)

lemma measurable_drop : Measurable (drop : Input r (J + 1) → Input r J) := by
  unfold drop; fun_prop

/-- The schedule with an empty first step. -/
def lag (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  if j = 0 then 0 else S (j - 1)

lemma lag_zero (S : ℕ → Matrix (Fin r) (Fin r) ℝ) : lag S 0 = 0 := rfl

lemma lag_succ (S : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : ℕ) : lag S (j + 1) = S j := rfl

variable {S : ℕ → Matrix (Fin r) (Fin r) ℝ}

lemma lag_schedule (hS : Schedule J S) : Schedule (J + 1) (lag S) := by
  refine ⟨rfl, hS.one, fun j hj => ?_⟩
  rcases j with _ | j
  · rw [lag_succ, lag_zero, hS.zero, sub_zero]; exact PosSemidef.zero
  · rw [lag_succ, lag_succ]; exact hS.mono j (by omega)

lemma drop_split (x : Fin (J + 1) → Fin r → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J + 1) => Fin r → ℝ) 0 x =
      (x 0, fun j => x j.succ) := rfl

/-- The remaining increments have the law of the original problem, and the first is zero. -/
lemma drop_law : (inputs (J + 1) (lag S)).map drop = inputs J S := by
  have h1 := measurePreserving_piFinSuccAbove
    (fun j : Fin (J + 1) => gauss (lag S (j + 1) - lag S j)) 0
  have h2 : (Measure.pi fun j : Fin (J + 1) => gauss (lag S (j + 1) - lag S j)).map
      (fun x (j : Fin J) => x j.succ) = Measure.pi fun j : Fin J => gauss (S (j + 1) - S j) := by
    have e : (fun (x : Fin (J + 1) → Fin r → ℝ) (j : Fin J) => x j.succ) =
        Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J + 1) => Fin r → ℝ) 0 := rfl
    rw [e, ← Measure.map_map measurable_snd h1.measurable, h1.map_eq, Measure.map_snd_prod,
      measure_univ, one_smul]
    rfl
  have h3 : (drop : Input r (J + 1) → Input r J) = Prod.map id fun x j => x j.succ := rfl
  rw [h3, inputs, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, h2]
  rfl

lemma first_zero (hS : Schedule J S) : ∀ᵐ x ∂(inputs (J + 1) (lag S)), x.2 0 = 0 := by
  have h1 : (inputs (J + 1) (lag S)).map (fun x => x.2 0) = gauss 0 := by
    have e : (fun x : Input r (J + 1) => x.2 0) = (fun y => y 0) ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply 0) measurable_snd, inputs, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval _ (0 : Fin (J + 1))).map_eq]
    change gauss (lag S (0 + 1) - lag S 0) = _
    rw [lag_succ, lag_zero, hS.zero, sub_zero]
  have h2 : ∀ᵐ y ∂((inputs (J + 1) (lag S)).map fun x => x.2 0), y = 0 := by
    rw [h1, gauss_null]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  exact ae_of_ae_map (by fun_prop) h2

lemma before_drop (j : ℕ) : (before r J j).comap drop ≤ before r (J + 1) (j + 1) := by
  unfold before
  rw [MeasurableSpace.comap_comp]
  let f : unitInterval × ({k : Fin (J + 1) // k.1 < j + 1} → Fin r → ℝ) →
      unitInterval × ({k : Fin J // k.1 < j} → Fin r → ℝ) :=
    fun p => (p.1, fun k => p.2 ⟨k.1.succ, by have := k.2; simp only [Fin.val_succ]; omega⟩)
  have hf : Measurable f := by unfold f; fun_prop
  have e : ((fun p : Input r J => (p.1, fun k : {k : Fin J // k.1 < j} => p.2 k)) ∘
      (drop : Input r (J + 1) → Input r J)) =
      f ∘ fun p : Input r (J + 1) => (p.1, fun k : {k : Fin (J + 1) // k.1 < j + 1} => p.2 k) := rfl
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

variable {D : Input r J → Fin r → ℝ}

lemma lag_delayed (hS : Schedule J S) (hD : Delayed J S 1 D) :
    Delayed (J + 1) (lag S) (1 - lag S 1) (fun x => D (drop x)) := by
  have hmp : MeasurePreserving drop (inputs (J + 1) (lag S)) (inputs J S) :=
    ⟨measurable_drop, drop_law⟩
  have hD2 : MemLp (fun x => D (drop x)) 2 (inputs (J + 1) (lag S)) :=
    hD.sq.comp_measurePreserving hmp
  have hint : ∀ {g : Input r J → ℝ}, Measurable g →
      ∫ x, g (drop x) ∂(inputs (J + 1) (lag S)) = ∫ x, g x ∂(inputs J S) := by
    intro g hg
    rw [← drop_law (S := S), integral_map measurable_drop.aemeasurable hg.aestronglyMeasurable]
  have htot : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ D (drop x)) ^ 2 ∂(inputs (J + 1) (lag S)) ≤
      a ⬝ᵥ (1 - lag S 1) *ᵥ a := by
    intro a
    have hm : Measurable fun p => (a ⬝ᵥ D p) ^ 2 := by
      have := hD.meas
      unfold dotProduct
      fun_prop
    rw [hint hm, lag_succ, hS.zero, sub_zero]
    exact hD.total a
  refine ⟨hD.meas.comp measurable_drop, hD2, htot, fun j hj a => ?_⟩
  rcases j with _ | j
  · refine delay_of_predictor (G := 0) (before_le _ _ _) hD2 MemLp.zero stronglyMeasurable_zero a ?_
    simpa using htot a
  · have hGm : StronglyMeasurable[before r (J + 1) (j + 1)]
        fun x => ((inputs J S)[D | before r J j]) (drop x) := by
      have h1 : StronglyMeasurable[(before r J j).comap drop]
          fun x => ((inputs J S)[D | before r J j]) (drop x) :=
        stronglyMeasurable_condExp.comp_measurable
          (@comap_measurable _ _ (before r J j) (drop : Input r (J + 1) → Input r J))
      exact h1.mono (before_drop j)
    refine delay_of_predictor (before_le _ _ _) hD2
      ((hD.sq.condExp (by norm_num)).comp_measurePreserving hmp) hGm a ?_
    rw [lag_succ]
    refine le_trans (le_of_eq ?_) (hD.delay j (by omega) a)
    have hm : Measurable fun p => (a ⬝ᵥ (D p - ((inputs J S)[D | before r J j]) p)) ^ 2 := by
      have h1 := hD.meas
      have h2 : Measurable ((inputs J S)[D | before r J j]) :=
        (stronglyMeasurable_condExp.mono (before_le _ _ _)).measurable
      unfold dotProduct
      fun_prop
    exact hint hm

lemma lag_law (hS : Schedule J S) (hD : Measurable D) (u : ℝ) :
    outputLaw (J + 1) (lag S) u (fun x => D (drop x)) = outputLaw J S u D := by
  have hout : Measurable fun q : Input r J => ∑ j, q.2 j + u • D q := by fun_prop
  rw [outputLaw, outputLaw, ← drop_law (S := S), Measure.map_map hout measurable_drop]
  refine Measure.map_congr ?_
  filter_upwards [first_zero hS] with x hx
  rw [Fin.sum_univ_succ, hx, zero_add]
  rfl

end drop

/-- An output law of the prediction problem is one for some number of rounds. -/
theorem outputs_rounds {r : ℕ} {u : ℝ} {ν : Measure (Fin r → ℝ)} (hν : ν ∈ outputs r u) :
    ∃ m, ν ∈ roundOutputs r m u := by
  obtain ⟨J, S, D, hS, hD, rfl⟩ := hν
  exact ⟨J, lag S, _, lag_schedule hS, lag_delayed hS hD, (lag_law hS hD.meas u).symm⟩

/-- **Lower bound of Theorem 1.** Every law of the region is fitted to any fixed accuracy, with
probability tending to one, by a deterministic procedure with a constant number of rounds
whose requests have `r` columns. -/
theorem products_lower (r : ℕ) (u : ℝ) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ m : ℕ, ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d : ℕ, 0 < n → D₀ ≤ d → |√(d / n : ℝ) - u| ≤ κ →
      ∃ P : Procedure Unit n d r r, gmat (Fin n) (Fin d)
        {X | ENNReal.ofReal ε ≤ W2 (P.fitted m ((), X)) ν} ≤ ENNReal.ofReal η := by
  obtain ⟨hνP, hν⟩ := hν
  obtain ⟨ν', h1, h2⟩ := hν (ENNReal.ofReal (ε / 2)) (by simpa using by positivity)
  have hν' := outputs_prob ν' h1
  obtain ⟨m, hm⟩ := outputs_rounds h1
  have h3 : ν' ∈ roundRegion r m u := subset_closureW2 roundOutputs_prob hm
  obtain ⟨κ, hκ, D₀, h4⟩ := rounds_lower r m u h3 (by positivity : 0 < ε / 2) hη
  refine ⟨m, κ, hκ, D₀, fun n d hn hd hu => ?_⟩
  obtain ⟨P, hP⟩ := h4 n d hn hd hu
  refine ⟨P, (measure_mono fun X hX => ?_).trans hP⟩
  rw [Set.mem_ofPred_eq] at hX ⊢
  by_contra h5
  refine absurd hX (not_le.2 ?_)
  calc W2 (P.fitted m ((), X)) ν ≤ W2 (P.fitted m ((), X)) ν' + W2 ν' ν := W2_triangle _ ν' _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [W2_symm ν' ν]; exact ENNReal.add_lt_add (not_le.1 h5) h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end Access

#print axioms Access.products_lower
