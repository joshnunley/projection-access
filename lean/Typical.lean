import Firm
import Theorems

/-! For suitable fixed seeds, the algorithm of a plan is firm and its row law is close to the target
law with probability tending to one. -/

-- Copied from the empty-bands companion, commit b8ae4b0, lean/PlanSeeds.lean.

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius

namespace Access.Near
open Access.Exposure Simulate

noncomputable section

section measurable
variable {κ α : Type*} [Fintype κ] [MeasurableSpace α]

lemma measurable_nm : Measurable (nm : (κ → ℝ) → ℝ) := by
  have : (nm : (κ → ℝ) → ℝ) = fun x => √(x ⬝ᵥ x) := by
    funext x; rw [← nm_sq, Real.sqrt_sq (nm_nonneg x)]
  rw [this]; unfold dotProduct; fun_prop

lemma measurable_past (k : ℕ) {b : α → ℕ → κ → ℝ} {x : α → κ → ℝ}
    (hb : ∀ l, Measurable fun a => b a l) (hx : Measurable x) :
    Measurable fun a => past k (b a) (x a) := by
  have h1 : ∀ l i, Measurable fun a => b a l i := fun l i => (measurable_pi_apply i).comp (hb l)
  have h2 : ∀ i, Measurable fun a => x a i := fun i => (measurable_pi_apply i).comp hx
  refine measurable_pi_iff.2 fun i => ?_
  simp only [past, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  exact (h2 i).sub (Finset.measurable_sum _ fun l _ =>
    (Finset.measurable_sum _ fun j _ => (h1 l j).mul (h2 j)).mul (h1 l i))

end measurable

variable {r m w : ℕ} (p : Plan r m w)

section one
variable {n d : ℕ} (ω : Fin n → unitInterval)

lemma measurable_rawL (k : ℕ) : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => rawL p ω M k := by
  have h1 : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1 := by
    refine measurable_pi_iff.2 fun l => ?_
    have e1 := measurable_mvec (measurable_id (α := Matrix (Fin n) (Fin d) ℝ))
      (measurable_snd.comp (p.measurable_dirs ω l))
    have e2 : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => √(d : ℝ) • (p.dirs ω M l).1 := by
      refine measurable_pi_iff.2 fun a => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ((measurable_pi_apply a).comp
        (measurable_fst.comp (p.measurable_dirs ω l))).const_mul _
    exact e1.sub e2
  exact (p.measurable_rows (n := n) k).comp ((measurable_const (a := ω)).prodMk h1)

lemma measurable_rawR (k : ℕ) : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => rawR p ω M k :=
  measurable_mvec (measurable_mtrans measurable_id) (measurable_fst.comp (p.measurable_dirs ω k))

lemma firm_meas (c : ℝ) : MeasurableSet {M : Matrix (Fin n) (Fin d) ℝ | Firm p c ω M} := by
  have hL : ∀ l, Measurable fun M : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω M l).1 := fun l =>
    measurable_fst.comp (p.measurable_dirs ω l)
  have hR : ∀ l, Measurable fun M : Matrix (Fin n) (Fin d) ℝ => (p.dirs ω M l).2 := fun l =>
    measurable_snd.comp (p.measurable_dirs ω l)
  have h1 : ∀ k, MeasurableSet {M : Matrix (Fin n) (Fin d) ℝ |
      c * √n ≤ nm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k))} := fun k =>
    measurableSet_le measurable_const
      (measurable_nm.comp (measurable_past k hL (measurable_rawL p ω k)))
  have h2 : ∀ k, MeasurableSet {M : Matrix (Fin n) (Fin d) ℝ |
      c * √n ≤ nm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k))} := fun k =>
    measurableSet_le measurable_const
      (measurable_nm.comp (measurable_past k hR (measurable_rawR p ω k)))
  have h3 := p.measurable_combine hR
  have h4 : Measurable fun M : Matrix (Fin n) (Fin d) ℝ => (p.combine fun k => (p.dirs ω M k).2)ᵀ *
      (p.combine fun k => (p.dirs ω M k).2) := measurable_mmul (measurable_mtrans h3) h3
  have h5 : MeasurableSet {M : Matrix (Fin n) (Fin d) ℝ | (p.combine fun k => (p.dirs ω M k).2)ᵀ *
      (p.combine fun k => (p.dirs ω M k).2) = 1} := by
    have e : {M : Matrix (Fin n) (Fin d) ℝ | (p.combine fun k => (p.dirs ω M k).2)ᵀ *
        (p.combine fun k => (p.dirs ω M k).2) = 1} = ⋂ i, ⋂ j, {M : Matrix (Fin n) (Fin d) ℝ |
          ((p.combine fun k => (p.dirs ω M k).2)ᵀ * (p.combine fun k => (p.dirs ω M k).2)) i j =
            (1 : Matrix _ _ ℝ) i j} := by
      ext a
      simp only [Set.mem_iInter]
      exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (measurable_entry h4 i j) measurable_const
  have e : {M : Matrix (Fin n) (Fin d) ℝ | Firm p c ω M} =
      ((⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ (_ : w ≤ k), ⋂ (_ : p.φ k ≠ 0), {M : Matrix (Fin n) (Fin d) ℝ |
        c * √n ≤ nm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k))}) ∩
      ⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ (_ : w ≤ k), ⋂ (_ : p.φ k ≠ 0), {M : Matrix (Fin n) (Fin d) ℝ |
        c * √n ≤ nm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k))}) ∩
      {M : Matrix (Fin n) (Fin d) ℝ | (p.combine fun k => (p.dirs ω M k).2)ᵀ *
        (p.combine fun k => (p.dirs ω M k).2) = 1} := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.left, h.right⟩, h.whole⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact ((MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun _ => .iInter fun _ => h1 k).inter
    (MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun _ => .iInter fun _ => h2 k)).inter h5

/-- An event for the matrix holds when it holds for the completions of most transcripts. -/
lemma known_event {S : Set (Matrix (Fin n) (Fin d) ℝ)} (hS : MeasurableSet S)
    {A : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ))}
    (h : ∀ ξ ∉ A, ∀ X, fill (sim (p.machine ω) ξ ((m + 1) * w)) X ∈ S) :
    gmat (Fin n) (Fin d) Sᶜ ≤ noise (Fin n) (Fin d) A := by
  have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' Sᶜ)) (run_joint (p.machine ω) ((m + 1) * w))
  rw [Measure.map_apply (by fun_prop) (measurable_snd hS.compl),
    Measure.map_apply (by fun_prop) (measurable_snd hS.compl)] at h1
  refine (le_of_eq h1).trans ?_
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) (A ×ˢ Set.univ) := by
        refine measure_mono fun x hx => ⟨?_, Set.mem_univ _⟩
        by_contra hcon
        exact hx (h x.1 hcon x.2)
    _ = _ := by rw [Measure.prod_prod, measure_univ, mul_one]

end one

variable {n d : ℕ → ℕ} {u : ℝ}

/-- The number of rows grows with the number of columns. -/
lemma rows_tendsto (h : Growing n d u) (hu : 0 < u) : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  have hdl : Tendsto (fun k => (d k : ℝ) / ((u + 1) ^ 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp h.large).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ hdl
  filter_upwards [h.ratio.eventually (ge_mem_nhds (lt_add_one u))] with k hk
  have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
  rw [Real.sq_sqrt (by positivity), div_le_iff₀ hn] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Some fixed seeds give typical row data with probability tending to one. -/
theorem typical_seeds (h : Growing n d u) (hu : 0 < u) : ∃ ω : ∀ k, Fin (n k) → unitInterval,
    ∀ δ > 0, Tendsto (fun k => noise (Fin (n k)) (Fin (d k))
      {ξ | ¬ p.Typical u δ (data (ω k) ξ)}) atTop (𝓝 0) := by
  let f : ∀ k, (Fin (n k) → unitInterval) → ℝ≥0∞ := fun k ω => ⨅ i : ℕ,
    max (ENNReal.ofReal (1 / ((i : ℝ) + 1))) (noise (Fin (n k)) (Fin (d k))
      {ξ | ¬ p.Typical u (1 / ((i : ℝ) + 1)) (data ω ξ)})
  have hnn := tendsto_natCast_atTop_iff.1 (rows_tendsto h hu)
  obtain ⟨ω, hω⟩ := choose_sequence (A := fun k => Fin (n k) → unitInterval) (f := f)
    (fun k _ => 0) fun η hη => by
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hη
      have hδ : 0 < 1 / ((i : ℝ) + 1) := by positivity
      filter_upwards [hnn.eventually ((p.typical_prob u hδ).eventually_le_const
        (ENNReal.ofReal_pos.2 hη))] with k hk
      have hT := p.measurableSet_typical u (1 / ((i : ℝ) + 1)) (h.pos k)
      have hm := measurable_data ((m + 1) * w) (n k) (d k)
      rw [← data_law ((m + 1) * w) (n k) (d k), Measure.map_apply hm hT,
        Measure.prod_apply (hm hT)] at hk
      obtain ⟨ω, hω⟩ := exists_le_lintegral (μ := seeds (n k))
        (measurable_measure_prodMk_left (ν := noise (Fin (n k)) (Fin (d k))) (hm hT)).aemeasurable
      exact ⟨ω, (iInf_le _ i).trans (max_le (ENNReal.ofReal_le_ofReal hi.le) (hω.trans hk))⟩
  refine ⟨ω, fun δ hδ => ENNReal.tendsto_nhds_zero.2 fun η hη => ?_⟩
  filter_upwards [hω.eventually_lt_const (lt_min (ENNReal.ofReal_pos.2 hδ) hη)] with k hk
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 hk
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hi
  have h3 : 1 / ((i : ℝ) + 1) < δ :=
    (ENNReal.ofReal_lt_ofReal_iff hδ).1 (h1.trans_le (min_le_left _ _))
  refine (measure_mono ?_).trans (h2.trans_le (min_le_right _ _)).le
  intro ξ (hξ : ¬ p.Typical u δ (data (ω k) ξ)) (hT : p.Typical u _ (data (ω k) ξ))
  exact hξ (hT.mono h3.le)

/-- Good transcripts have probability tending to one for all seeds. -/
theorem good_seeds (h : Growing n d u) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    (ω : ∀ k, Fin (n k) → unitInterval) : Tendsto (fun k => noise (Fin (n k)) (Fin (d k))
      {ξ | ¬ Good (p.machine (ω k)) ((m + 1) * w) δ ξ}) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, D, hD⟩ := good_event h0 h1 (le_max_left 1 ((|u| + 1) ^ 2))
  have hd : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.large
  have h2 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(κ * d k)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop hκ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually one_pos D,
    hd.eventually_ge_atTop (((m + 1) * w : ℕ) / κ)] with k hk h3
  refine hD (n k) (d k) _ hk.1 (ratio_bound (h.pos k) le_rfl hk.2) ?_ _
  rw [div_le_iff₀ hκ] at h3
  linarith

/-- **The algorithm of a plan for fixed seeds.** With probability tending to one it is firm and its
row law is close to the target law of the plan. -/
theorem plan_run (h : Growing n d u) (hu : 0 < u) (hr : ∀ k, r ≤ d k) :
    ∃ ω : ∀ k, Fin (n k) → unitInterval,
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ¬ Firm p (min (1 / 2) (u / 4)) (ω k) X}) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ENNReal.ofReal ε ≤
        W2 ((p.procedure (n k) (hr k)).fitted m (ω k, X)) (p.law u)}) atTop (𝓝 0) := by
  obtain ⟨ω, hω⟩ := typical_seeds p h hu
  refine ⟨ω, ?_, fun ε hε => ?_⟩
  · obtain ⟨δ, h0, h1, hf⟩ := firm_uniform p hu
    have h2 := (good_seeds p h h0 h1 ω).add (hω δ h0)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h.eventually h0 ⌈δ⁻¹⌉₊] with k hk
    refine (known_event p (ω k) (firm_meas p (ω k) _) (A := {ξ | ¬ Good (p.machine (ω k))
      ((m + 1) * w) δ ξ} ∪ {ξ | ¬ p.Typical u δ (data (ω k) ξ)}) fun ξ hξ X => ?_).trans
        (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hξ
    exact hf (n k) (d k) (h.pos k) (Nat.ceil_le.1 hk.1) hk.2 (ω k) ξ hξ.1 hξ.2 _
      fun i hi => fits_fill _ ξ hi X
  · obtain ⟨δ, h0, h1, hout⟩ := p.output_uniform u (show 0 < (ε / 4) ^ 2 by positivity)
    have h0' : 0 < min δ (ε / 4) := by positivity
    have h2 := (good_seeds p h h0 h1 ω).add (hω _ h0')
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [h.eventually h0 ⌈δ⁻¹⌉₊] with k hk
    exact p.fail_le (h.pos k) (hr k) (ω k) hε (min_le_right _ _) fun ξ hG hT =>
      hout (n k) (d k) (h.pos k) (Nat.ceil_le.1 hk.1) hk.2 (ω k) ξ hG (hT.mono (min_le_left _ _))

end

end Access.Near

#print axioms Access.Near.plan_run
