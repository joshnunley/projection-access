import Machine

/-! Law and algebraic form of a complete adaptive transcript. -/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Matrix

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Fresh Gaussian vectors, one on each side per request. -/
noncomputable def noise (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measure (ℕ → (κ → ℝ) × (ι → ℝ)) :=
  Measure.infinitePi fun _ => (gv κ).prod (gv ι)

instance : IsProbabilityMeasure (noise ι κ) := by unfold noise; infer_instance

/-- Known part of an actual matrix after a number of adaptive requests. -/
noncomputable def run (q : ℕ → Query ι κ) (X : Matrix ι κ ℝ) : ℕ → State ι κ
  | 0 => (0, 0, 0)
  | k + 1 => (q k).ask (run q X k) X

/-- Known part after the same requests, answered from fresh Gaussian vectors. -/
noncomputable def sim (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : ℕ → State ι κ
  | 0 => (0, 0, 0)
  | k + 1 => (q k).draw (sim q ξ k) (ξ k)

@[fun_prop] lemma measurable_run (q : ℕ → Query ι κ) (k : ℕ) :
    Measurable fun X => run q X k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => simp only [run]; fun_prop

@[fun_prop] lemma measurable_sim (q : ℕ → Query ι κ) (k : ℕ) :
    Measurable fun ξ => sim q ξ k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => simp only [sim]; fun_prop

lemma valid_zero : Valid ((0, 0, 0) : State ι κ) := ⟨by simp, by simp, by simp, by simp, by simp⟩

lemma valid_sim (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) :
    Valid (sim q ξ k) := by
  induction k with
  | zero => exact valid_zero
  | succ k ih => exact (q k).valid_draw ih _

/-- The simulated state uses only the noise of earlier requests. -/
lemma sim_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l < k, ξ l = ζ l) : sim q ξ k = sim q ζ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sim]
    rw [ih fun l hl => h l (hl.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)]

/-- Earlier transcripts are independent of the next Gaussian vectors. -/
lemma law_sim_noise (q : ℕ → Query ι κ) (k : ℕ) :
    (noise ι κ).map (fun ξ => (sim q ξ k, ξ k)) =
      ((noise ι κ).map fun ξ => sim q ξ k).prod ((gv κ).prod (gv ι)) := by
  have hind : iIndepFun (fun k (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) => ξ k) (noise ι κ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (gv κ).prod (gv ι))
      (X := fun _ x => x) (fun _ => measurable_id)
  have h := hind.indepFun_finset (Finset.range k) {k} (by simp) (fun _ => measurable_pi_apply _)
  let E : ((l : Finset.range k) → (κ → ℝ) × (ι → ℝ)) → ℕ → (κ → ℝ) × (ι → ℝ) :=
    fun z l => if h : l ∈ Finset.range k then z ⟨l, h⟩ else 0
  have hE : Measurable E := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases hl : l ∈ Finset.range k
    · have : (fun z : (l : Finset.range k) → (κ → ℝ) × (ι → ℝ) => E z l) = fun z => z ⟨l, hl⟩ := by
        funext z; simp only [E, dif_pos hl]
      rw [this]; exact measurable_pi_apply _
    · have : (fun z : (l : Finset.range k) → (κ → ℝ) × (ι → ℝ) => E z l) = fun _ => 0 := by
        funext z; simp only [E, dif_neg hl]
      rw [this]; exact measurable_const
  have hlast : Measurable fun z : (l : ({k} : Finset ℕ)) → (κ → ℝ) × (ι → ℝ) =>
      z ⟨k, by simp⟩ := measurable_pi_apply _
  have h2 := h.comp (φ := fun z => sim q (E z) k) ((measurable_sim q k).comp hE) hlast
  have h3 : IndepFun (fun ξ => sim q ξ k) (fun ξ => ξ k) (noise ι κ) := by
    have e : (fun ξ => sim q ξ k) =
        (fun z => sim q (E z) k) ∘ fun ξ (i : Finset.range k) => ξ i := by
      funext ξ
      refine sim_congr q fun l hl => ?_
      simp [E, hl]
    rw [e]
    exact h2
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
    (measurable_pi_apply k).aemeasurable] at h3
  rw [h3]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : ℕ => (gv κ).prod (gv ι)) k

lemma run_joint (q : ℕ → Query ι κ) (k : ℕ) :
    (gmat ι κ).map (fun X => (run q X k, X)) =
      ((noise ι κ).prod (gmat ι κ)).map (fun p => (sim q p.1 k, fill (sim q p.1 k) p.2)) := by
  induction k with
  | zero =>
    have h : (fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
        (sim q p.1 0, fill (sim q p.1 0) p.2)) =
        (fun X : Matrix ι κ ℝ => (run q X 0, X)) ∘ Prod.snd := by
      funext p; simp [sim, run, fill]
    rw [h, ← Measure.map_map (by fun_prop) measurable_snd]
    congr 1
    exact (measurePreserving_snd (μ := noise ι κ) (ν := gmat ι κ)).map_eq.symm
  | succ k ih =>
    let F : State ι κ × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ :=
      fun p => ((q k).ask p.1 p.2, p.2)
    have hF : Measurable F := by unfold F; fun_prop
    have h1 := congrArg (Measure.map F) ih
    rw [Measure.map_map hF (by fun_prop), Measure.map_map hF (by fun_prop)] at h1
    refine Eq.trans h1 ?_
    let Ψ : (State ι κ × ((κ → ℝ) × (ι → ℝ))) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ :=
      fun p => ((q k).draw p.1.1 p.1.2, fill ((q k).draw p.1.1 p.1.2) p.2)
    have hΨ : Measurable Ψ := by unfold Ψ; fun_prop
    let ν := (gv κ).prod (gv ι)
    -- apply the law of one request for every fixed earlier transcript
    have e1 : ((noise ι κ).prod (gmat ι κ)).map
        (F ∘ fun p => (sim q p.1 k, fill (sim q p.1 k) p.2)) =
        ((noise ι κ).prod (ν.prod (gmat ι κ))).map
          (fun p => Ψ ((sim q p.1 k, p.2.1), p.2.2)) :=
      map_prod_congr (hF.comp (by fun_prop)) (hΨ.comp (by fun_prop))
        fun ξ => (q k).law (valid_sim q ξ k)
    have e2 : ((noise ι κ).prod (ν.prod (gmat ι κ))) =
        (((noise ι κ).prod ν).prod (gmat ι κ)).map MeasurableEquiv.prodAssoc :=
      (measurePreserving_prodAssoc _ _ _).map_eq.symm
    have e3 : (((noise ι κ).map fun ξ => sim q ξ k).prod ν).prod (gmat ι κ) =
        (((noise ι κ).prod ν).prod (gmat ι κ)).map
          (Prod.map (Prod.map (fun ξ => sim q ξ k) id) id) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    have e4 : ((noise ι κ).map fun ξ => (sim q ξ k, ξ k)).prod (gmat ι κ) =
        ((noise ι κ).prod (gmat ι κ)).map (Prod.map (fun ξ => (sim q ξ k, ξ k)) id) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    have e5 : ((noise ι κ).prod (gmat ι κ)).map
        (fun p => (sim q p.1 (k + 1), fill (sim q p.1 (k + 1)) p.2)) =
        (((noise ι κ).map fun ξ => (sim q ξ k, ξ k)).prod (gmat ι κ)).map Ψ := by
      rw [e4, Measure.map_map hΨ (by fun_prop)]
      rfl
    have hg : Measurable fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × ((κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
        Ψ ((sim q p.1 k, p.2.1), p.2.2) := hΨ.comp (by fun_prop)
    rw [e1, e5, law_sim_noise, e3, e2, Measure.map_map hΨ (by fun_prop),
      Measure.map_map hg (MeasurableEquiv.measurable _)]
    rfl

/-- The known part of the actual matrix has exactly the simulated law. -/
theorem run_law (q : ℕ → Query ι κ) (k : ℕ) :
    (gmat ι κ).map (fun X => run q X k) = (noise ι κ).map fun ξ => sim q ξ k := by
  have h := congrArg (Measure.map Prod.fst) (run_joint q k)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst
    (by fun_prop)] at h
  refine Eq.trans h ?_
  have e : (Prod.fst ∘ fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
      (sim q p.1 k, fill (sim q p.1 k) p.2)) = (fun ξ => sim q ξ k) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (by fun_prop) measurable_fst]
  congr 1
  exact (measurePreserving_fst (μ := noise ι κ) (ν := gmat ι κ)).map_eq

end Access.Exposure

#print axioms Access.Exposure.run_law
