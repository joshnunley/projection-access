import Follow

/-! The row data of a simulated transcript are independent samples, so all averages used by a
plan converge in probability. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

/-- Rows and columns of a matrix of independent Gaussian entries may be exchanged. -/
lemma gm_swap (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (gm ι κ).map (fun X j i => X i j) = gm κ ι := by
  have hm : Measurable fun (X : ι → κ → ℝ) (j : κ) (i : ι) => X i j := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := gm ι κ) hm.aemeasurable
  refine ext_char fun a => ?_
  rw [integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h1 : ∀ X : ι → κ → ℝ, ∑ j, (fun i => X i j) ⬝ᵥ a j = ∑ i, X i ⬝ᵥ fun j => a j i := by
    intro X
    simp only [dotProduct]
    exact Finset.sum_comm
  simp only [h1]
  rw [char_gm]

/-- Gaussian columns of the first `K` requests. -/
lemma noise_columns (n d K : ℕ) : (noise (Fin n) (Fin d)).map (fun ξ (k : Fin K) => (ξ k).2) =
    gm (Fin K) (Fin n) := by
  have h1 : (fun (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : Fin K) => (ξ k).2) =
      (fun x (k : Fin K) => (x k).2) ∘ fun ξ (k : Fin K) => ξ k := rfl
  have h2 : Measurable fun (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : Fin K) => ξ k := by fun_prop
  have h3 : Measurable fun (x : Fin K → (Fin d → ℝ) × (Fin n → ℝ)) (k : Fin K) => (x k).2 := by
    fun_prop
  rw [h1, ← Measure.map_map h3 h2, noise, map_first, gm]
  have h4 : ((gv (Fin d)).prod (gv (Fin n))).map Prod.snd = gv (Fin n) :=
    (measurePreserving_snd (μ := gv (Fin d)) (ν := gv (Fin n))).map_eq
  have h5 := Measure.pi_map_pi (μ := fun _ : Fin K => (gv (Fin d)).prod (gv (Fin n)))
    (f := fun _ => Prod.snd) fun _ => measurable_snd.aemeasurable
  rw [h5]
  simp only [h4]

/-- Seeds of the rows. -/
noncomputable def seeds (n : ℕ) : Measure (Fin n → unitInterval) := Measure.pi fun _ => volume

instance (n : ℕ) : IsProbabilityMeasure (seeds n) := by unfold seeds; infer_instance

lemma measurable_data (K n d : ℕ) : Measurable
    fun x : (Fin n → unitInterval) × (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) =>
      (data x.1 x.2 : Fin n → Datum K) := by
  unfold data; fun_prop

/-- The row data are independent samples. -/
theorem data_law (K n d : ℕ) : ((seeds n).prod (noise (Fin n) (Fin d))).map
    (fun x => (data x.1 x.2 : Fin n → Datum K)) = Measure.pi fun _ => datum K := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow unitInterval (Fin K → ℝ) (Fin n)
    (fun _ => volume) (fun _ => gv (Fin K))).symm.map_eq
  have h2 : (Measure.pi fun _ : Fin n => gv (Fin K)) =
      (noise (Fin n) (Fin d)).map fun ξ a (k : Fin K) => (ξ k).2 a := by
    rw [show (Measure.pi fun _ : Fin n => gv (Fin K)) = gm (Fin n) (Fin K) from rfl,
      ← gm_swap (Fin K) (Fin n), ← noise_columns n d K, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h3 : (seeds n).prod ((noise (Fin n) (Fin d)).map fun ξ a (k : Fin K) => (ξ k).2 a) =
      ((seeds n).prod (noise (Fin n) (Fin d))).map
        (Prod.map id fun ξ a (k : Fin K) => (ξ k).2 a) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  have h4 : (Measure.pi fun _ : Fin n => datum K) = Measure.pi fun _ : Fin n =>
      (volume : Measure unitInterval).prod (gv (Fin K)) := rfl
  rw [h4, ← h1, h2]
  change _ = ((seeds n).prod _).map _
  rw [h3, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  rfl

lemma memLp_coord (K : ℕ) (k : Fin K) : MemLp (fun x : Datum K => x.2 k) 2 (datum K) := by
  have h1 : MeasurePreserving (fun x : Datum K => x.2 k) (datum K) (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin K => gaussianReal 0 1) k).comp
      (measurePreserving_snd (μ := (volume : Measure unitInterval)) (ν := gv (Fin K)))
  exact (memLp_id_gaussianReal 2).comp_measurePreserving h1

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

lemma memLp_φ (k : ℕ) : MemLp (p.φ k) 2 (datum ((m + 1) * w)) := by
  obtain ⟨M, hM⟩ := p.bdd k
  exact MemLp.of_bound (p.cont k).continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa using hM x)

lemma measurable_row (u : ℝ) : Measurable (p.row u) := by
  unfold row
  have h : ∀ k, Measurable (p.φ k) := fun k => (p.cont k).continuous.measurable
  fun_prop

lemma memLp_row (u : ℝ) : MemLp (p.row u) 2 (datum ((m + 1) * w)) := by
  have h : ∀ k : Fin ((m + 1) * w), MemLp (fun x : Datum ((m + 1) * w) =>
      (x.2 k + u * p.φ k x) • p.c k) 2 (datum ((m + 1) * w)) := by
    intro k
    refine memLp_pi_iff.2 fun s => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_comm _ (p.c k s)]
    exact ((memLp_coord _ k).add ((p.memLp_φ k).const_mul u)).const_mul _
  have e : p.row u = ∑ k : Fin ((m + 1) * w), fun x : Datum ((m + 1) * w) =>
      (x.2 k + u * p.φ k x) • p.c k := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [e]
  exact memLp_finsetSum' Finset.univ fun k _ => h k

/-- Row data for which the averages used by the plan are within `δ` of their limits. -/
def Typical (u δ : ℝ) {n : ℕ} (x : Fin n → Datum ((m + 1) * w)) : Prop :=
  (∀ k < (m + 1) * w, ∀ l < (m + 1) * w, k ≠ l →
    |ip (fun a => p.φ k (x a)) (fun a => p.φ l (x a))| < δ) ∧
  (∀ k < (m + 1) * w, p.φ k ≠ 0 →
    |ip (fun a => p.φ k (x a)) (fun a => p.φ k (x a)) - 1| < δ) ∧
  W2 (rowLaw fun a => p.row u (x a)) (p.law u) < ENNReal.ofReal δ

/-- Row data are typical with probability tending to one. -/
theorem typical_prob (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => datum ((m + 1) * w))
      {x | ¬p.Typical u δ x}) atTop (𝓝 0) := by
  classical
  set K := (m + 1) * w with hK
  let A : ℕ → ℕ → (n : ℕ) → Set (Fin n → Datum K) := fun k l n =>
    {x | δ ≤ |(n : ℝ)⁻¹ * ∑ a, p.φ k (x a) * p.φ l (x a) - ∫ y, p.φ k y * p.φ l y ∂(datum K)|}
  let C : (n : ℕ) → Set (Fin n → Datum K) := fun n =>
    {x | ENNReal.ofReal δ ≤ W2 ((unif n).map fun a => p.row u (x a)) ((datum K).map (p.row u))}
  have hA : ∀ k l, Tendsto (fun n => (Measure.pi fun _ : Fin n => datum K) (A k l n)) atTop
      (𝓝 0) := by
    intro k l
    refine average_prob (datum K) (f := fun y => p.φ k y * p.φ l y) ?_ ?_ hδ
    · exact (p.cont k).continuous.measurable.mul (p.cont l).continuous.measurable
    · exact (p.memLp_φ k).integrable_mul (p.memLp_φ l)
  have hC : Tendsto (fun n => (Measure.pi fun _ : Fin n => datum K) (C n)) atTop (𝓝 0) :=
    empirical_prob (datum K) (p.measurable_row u) (p.memLp_row u) hδ
  have hsum : Tendsto (fun n => (∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
      (Measure.pi fun _ : Fin n => datum K) (A k l n)) +
        (Measure.pi fun _ : Fin n => datum K) (C n)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.range K) fun k _ =>
      tendsto_finsetSum (Finset.range K) fun l _ => hA k l).add hC
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => bot_le) fun n => ?_
  have hsub : {x : Fin n → Datum K | ¬p.Typical u δ x} ⊆
      (⋃ k ∈ Finset.range K, ⋃ l ∈ Finset.range K, A k l n) ∪ C n := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : ∀ k < K, ∀ l < K, |ip (fun a => p.φ k (x a)) (fun a => p.φ l (x a)) -
        ∫ y, p.φ k y * p.φ l y ∂(datum K)| < δ := fun k hk l hl =>
      not_le.1 (h1 k (Finset.mem_range.2 hk) l (Finset.mem_range.2 hl))
    refine hx ⟨fun k hk l hl hkl => ?_, fun k hk h0 => ?_, not_le.1 h2⟩
    · have := h3 k hk l hl
      rwa [p.orth k l hkl, sub_zero] at this
    · have := h3 k hk k hk
      have h4 := (p.unit k).resolve_left h0
      simp only [sq] at h4
      rwa [h4] at this
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_biUnion_finset_le _ _).trans ?_
  gcongr
  exact measure_biUnion_finset_le _ _

end Plan

end Access

#print axioms Access.data_law
#print axioms Access.Plan.typical_prob
