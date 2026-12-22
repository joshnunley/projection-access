import Samples
import Triangle
import Block
import Reveal
import Confine

/-! Gaussian rows shifted according to a finite number of groups. When the fractions of rows in the
groups converge, the empirical law converges to the corresponding mixture. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

variable {R : ℕ} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- A mixture of standard Gaussian vectors with shifts `v`. -/
noncomputable def mix (π : Γ → ℝ) (v : Γ → Fin R → ℝ) : Measure (Fin R → ℝ) :=
  ∑ γ, ENNReal.ofReal (π γ) • (gv (Fin R)).map (fun x => x + v γ)

omit [DecidableEq Γ] in
lemma mix_prob {π : Γ → ℝ} (h0 : ∀ γ, 0 ≤ π γ) (h1 : ∑ γ, π γ = 1) (v : Γ → Fin R → ℝ) :
    IsProbabilityMeasure (mix π v) := by
  refine ⟨?_⟩
  rw [mix, Measure.finsetSum_apply]
  have h2 : ∀ γ, ((gv (Fin R)).map (fun x => x + v γ)) Set.univ = 1 := fun γ => by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [Measure.smul_apply, h2, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => h0 γ, h1, ENNReal.ofReal_one]

omit [DecidableEq Γ] in
/-- Mixtures with common weights and shifts are as close as their components. -/
lemma W2_mix {c : Γ → ℝ≥0∞} (hc : ∑ γ, c γ ≤ 1) (v : Γ → Fin R → ℝ)
    {μ ν : Γ → Measure (Fin R → ℝ)} {e : ℝ≥0∞} (h : ∀ γ, c γ ≠ 0 → W2 (μ γ) (ν γ) < e) :
    W2 (∑ γ, c γ • (μ γ).map (fun x => x + v γ)) (∑ γ, c γ • (ν γ).map (fun x => x + v γ)) ≤ e := by
  have h1 : ∀ γ, ∃ κ : Measure ((Fin R → ℝ) × (Fin R → ℝ)),
      c γ • κ.map Prod.fst = c γ • μ γ ∧ c γ • κ.map Prod.snd = c γ • ν γ ∧ cost κ ≤ e := by
    intro γ
    by_cases h2 : c γ = 0
    · refine ⟨0, by simp [h2], by simp [h2], ?_⟩
      rw [cost, lintegral_zero_measure, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
    · obtain ⟨κ, k1, k2, k3⟩ := exists_cost (h γ h2)
      exact ⟨κ, by rw [k1], by rw [k2], k3.le⟩
  choose κ k1 k2 k3 using h1
  let s : Γ → (Fin R → ℝ) × (Fin R → ℝ) → (Fin R → ℝ) × (Fin R → ℝ) :=
    fun γ p => (p.1 + v γ, p.2 + v γ)
  have ms : ∀ γ, Measurable (s γ) := fun γ => by unfold s; fun_prop
  have m0 : ∀ γ, Measurable fun x : Fin R → ℝ => x + v γ := fun γ => by fun_prop
  have mapsum : ∀ {f : (Fin R → ℝ) × (Fin R → ℝ) → Fin R → ℝ}, Measurable f →
      (∑ γ, c γ • (κ γ).map (s γ)).map f = ∑ γ, c γ • ((κ γ).map (s γ)).map f := by
    intro f hf
    rw [← Measure.mapₗ_apply_of_measurable hf, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Measure.mapₗ_apply_of_measurable hf, Measure.map_smul]
  refine (W2_le_cost (∑ γ, c γ • (κ γ).map (s γ)) ?_ ?_).trans ?_
  · rw [mapsum measurable_fst]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Measure.map_map measurable_fst (ms γ)]
    have e1 : Prod.fst ∘ s γ = (fun x : Fin R → ℝ => x + v γ) ∘ Prod.fst := rfl
    rw [e1, ← Measure.map_map (m0 γ) measurable_fst, ← Measure.map_smul, k1, Measure.map_smul]
  · rw [mapsum measurable_snd]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Measure.map_map measurable_snd (ms γ)]
    have e1 : Prod.snd ∘ s γ = (fun x : Fin R → ℝ => x + v γ) ∘ Prod.snd := rfl
    rw [e1, ← Measure.map_map (m0 γ) measurable_snd, ← Measure.map_smul, k2, Measure.map_smul]
  · have h2 : ∀ γ, ∫⁻ p, elen (p.1 - p.2) ^ (2 : ℝ) ∂(κ γ) ≤ e ^ (2 : ℝ) := by
      intro γ
      have := ENNReal.rpow_le_rpow (k3 γ) (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [cost, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at this
    have h3 : ∫⁻ p, elen (p.1 - p.2) ^ (2 : ℝ) ∂(∑ γ, c γ • (κ γ).map (s γ)) ≤ e ^ (2 : ℝ) := by
      rw [lintegral_finsetSum_measure]
      calc _ = ∑ γ, c γ * ∫⁻ p, elen (p.1 - p.2) ^ (2 : ℝ) ∂(κ γ) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [lintegral_smul_measure, smul_eq_mul, lintegral_map (by fun_prop) (ms γ)]
            congr 2
            funext p
            simp only [s, add_sub_add_right_eq_sub]
        _ ≤ ∑ γ, c γ * e ^ (2 : ℝ) :=
            Finset.sum_le_sum fun γ _ => mul_le_mul_right (h2 γ) _
        _ = (∑ γ, c γ) * e ^ (2 : ℝ) := by rw [Finset.sum_mul]
        _ ≤ 1 * e ^ (2 : ℝ) := mul_le_mul_left hc _
        _ = _ := one_mul _
    have h4 := ENNReal.rpow_le_rpow h3 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h4

/-- Integrals against the empirical law. -/
lemma lintegral_rowLaw {n r : ℕ} (Y : Fin n → Fin r → ℝ) {f : (Fin r → ℝ) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f x ∂(rowLaw Y) = (n : ℝ≥0∞)⁻¹ * ∑ i, f (Y i) := by
  refine (lintegral_map hf (measurable_of_countable _)).trans ?_
  rw [unif, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

section fibers
variable {n : ℕ} (g : Fin n → Γ)

/-- The rows in one group. -/
def fiber (γ : Γ) : Finset (Fin n) := Finset.univ.filter fun i => g i = γ

/-- The rows of one group in increasing order. -/
noncomputable def pick (γ : Γ) : Fin (fiber g γ).card ↪o Fin n := (fiber g γ).orderEmbOfFin rfl

/-- The empirical law splits over the groups. -/
lemma rowLaw_split (v : Γ → Fin R → ℝ) (G : Fin n → Fin R → ℝ) :
    rowLaw (fun i => G i + v (g i)) = ∑ γ, ((fiber g γ).card / n : ℝ≥0∞) •
      (rowLaw fun i => G (pick g γ i)).map (fun x => x + v γ) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  refine (lintegral_rowLaw (fun i => G i + v (g i)) hf).trans ?_
  rw [lintegral_finsetSum_measure,
    ← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun i _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (by fun_prop)]
  have mf : Measurable fun x => f (x + v γ) := by fun_prop
  have h4 := lintegral_rowLaw (fun i => G (pick g γ i)) mf
  refine Eq.trans ?_ (congrArg (fun z => ((fiber g γ).card / n : ℝ≥0∞) * z) h4).symm
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => g i = γ), f (G i + v (g i)) =
      ∑ i, f (G (pick g γ i) + v γ) := by
    have h2 : Finset.univ.map (pick g γ).toEmbedding = fiber g γ :=
      Finset.map_orderEmbOfFin_univ _ _
    change ∑ i ∈ fiber g γ, _ = _
    conv_lhs => rw [← h2, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : g (pick g γ i) = γ := by
      have : pick g γ i ∈ fiber g γ := Finset.orderEmbOfFin_mem _ _ i
      exact (Finset.mem_filter.1 this).2
    simp only [RelEmbedding.coe_toEmbedding, h3]
  rw [h1, ← mul_assoc]
  by_cases h0 : (fiber g γ).card = 0
  · have : IsEmpty (Fin (fiber g γ).card) := by rw [h0]; infer_instance
    simp
  · congr 1
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast h0)
      (ENNReal.natCast_ne_top _), mul_one]

/-- Rows chosen without repetition from a Gaussian matrix form a Gaussian matrix. -/
lemma pick_law {m : ℕ} (e : Fin m ↪ Fin n) :
    (gm (Fin n) (Fin R)).map (fun G i => G (e i)) = gm (Fin m) (Fin R) := by
  have mm : Measurable fun (G : Fin n → Fin R → ℝ) i => G (e i) := by fun_prop
  have : IsProbabilityMeasure ((gm (Fin n) (Fin R)).map fun G i => G (e i)) :=
    Measure.isProbabilityMeasure_map mm.aemeasurable
  refine ext_char fun a => ?_
  rw [integral_map mm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  let b : Fin n → Fin R → ℝ := fun i => ∑ j, if e j = i then a j else 0
  have hb : ∀ j, b (e j) = a j := fun j => by
    simp only [b, e.injective.eq_iff]
    rw [Finset.sum_ite_eq' Finset.univ j a, if_pos (Finset.mem_univ _)]
  have hb0 : ∀ i, i ∉ Finset.univ.map e → b i = 0 := fun i hi =>
    Finset.sum_eq_zero fun j _ => if_neg fun h =>
      hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, h⟩)
  have h1 : ∀ F : Fin n → ℝ, (∀ i, i ∉ Finset.univ.map e → F i = 0) → ∑ i, F i = ∑ j, F (e j) := by
    intro F hF
    rw [← Finset.sum_map Finset.univ e F]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hF i hi).symm
  have h2 := char_gm b
  rw [h1 (fun i => b i ⬝ᵥ b i) fun i hi => by simp only [hb0 i hi, dotProduct_zero]] at h2
  simp only [hb] at h2
  rw [← h2]
  refine integral_congr_ae (Eventually.of_forall fun G => ?_)
  simp only
  rw [h1 (fun i => G i ⬝ᵥ b i) fun i hi => by simp only [hb0 i hi, dotProduct_zero]]
  simp only [hb]

end fibers

lemma gv_memLp : MemLp (fun x : Fin R → ℝ => x) 2 (gv (Fin R)) :=
  memLp_pi_iff.2 fun j => by
    have h := (measurePreserving_eval (fun _ : Fin R => gaussianReal 0 1) j)
    exact (memLp_id_gaussianReal 2).comp_measurePreserving h

/-- The empirical law of independent Gaussian rows. -/
lemma gauss_rows {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun m : ℕ => gm (Fin m) (Fin R)
    {G | ENNReal.ofReal δ ≤ W2 (rowLaw G) (gv (Fin R))}) atTop (𝓝 0) := by
  have h := empirical_prob (gv (Fin R)) (f := fun x => x) measurable_id gv_memLp hδ
  rwa [show (gv (Fin R)).map (fun x => x) = gv (Fin R) from Measure.map_id] at h

lemma measurableSet_rows {n : ℕ} (hn : 0 < n) (ν : Measure (Fin R → ℝ)) (e : ℝ≥0∞) :
    MeasurableSet {G : Fin n → Fin R → ℝ | e ≤ W2 (rowLaw G) ν} := by
  have h := measurableSet_far hn {ν} e
  have e1 : ∀ μ : Measure (Fin R → ℝ), distW2 μ {ν} = W2 μ ν := fun μ => by simp [distW2]
  simp only [e1] at h
  exact h

section limit
variable {n : ℕ → ℕ} {g : ∀ k, Fin (n k) → Γ} {π : Γ → ℝ}

omit [DecidableEq Γ] in
/-- Mixtures depend continuously on their weights. -/
lemma mix_tendsto {f : ℕ → Γ → ℝ} (hf0 : ∀ k γ, 0 ≤ f k γ) (hf1 : ∀ k, ∑ γ, f k γ = 1)
    (h0 : ∀ γ, 0 ≤ π γ) (h1 : ∑ γ, π γ = 1) (hf : ∀ γ, Tendsto (fun k => f k γ) atTop (𝓝 (π γ)))
    (v : Γ → Fin R → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, W2 (mix (f k) v) (mix π v) ≤ ENNReal.ofReal δ := by
  have pπ := mix_prob h0 h1 v
  have pμ := fun k => mix_prob (hf0 k) (hf1 k) v
  let μ : ℕ → ProbabilityMeasure (Fin R → ℝ) := fun k => ⟨mix (f k) v, pμ k⟩
  have int : ∀ (c : Γ → ℝ), (∀ γ, 0 ≤ c γ) → ∀ F : (Fin R → ℝ) → ℝ,
      (∀ γ, Integrable F ((gv (Fin R)).map fun x => x + v γ)) →
      ∫ x, F x ∂(mix c v) = ∑ γ, c γ * ∫ x, F x ∂((gv (Fin R)).map fun x => x + v γ) := by
    intro c hc F hF
    rw [mix, integral_finsetSum_measure fun γ _ => (hF γ).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hc γ), smul_eq_mul]
  have lim : ∀ F : (Fin R → ℝ) → ℝ,
      (∀ γ, Integrable F ((gv (Fin R)).map fun x => x + v γ)) →
      Tendsto (fun k => ∫ x, F x ∂(mix (f k) v)) atTop (𝓝 (∫ x, F x ∂(mix π v))) := by
    intro F hF
    rw [int π h0 F hF]
    have h2 : Tendsto (fun k => ∑ γ, f k γ * ∫ x, F x ∂((gv (Fin R)).map fun x => x + v γ)) atTop
        (𝓝 (∑ γ, π γ * ∫ x, F x ∂((gv (Fin R)).map fun x => x + v γ))) :=
      tendsto_finsetSum _ fun γ _ => (hf γ).mul_const _
    exact h2.congr fun k => (int _ (hf0 k) F hF).symm
  have sq : ∀ γ, Integrable (fun x : Fin R → ℝ => x ⬝ᵥ x) ((gv (Fin R)).map fun x => x + v γ) := by
    intro γ
    have m : Measurable fun x : Fin R → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
    rw [integrable_map_measure m.aestronglyMeasurable (by fun_prop)]
    have h2 : MemLp (fun x : Fin R → ℝ => x + v γ) 2 (gv (Fin R)) := gv_memLp.add (memLp_const _)
    have h3 : Integrable (fun x : Fin R → ℝ => ∑ j, ((x + v γ) j) ^ 2) (gv (Fin R)) :=
      integrable_finsetSum _ fun j _ => ((memLp_pi_iff.1 h2) j).integrable_sq
    exact h3.congr (Eventually.of_forall fun x => Finset.sum_congr rfl fun j _ => sq _)
  have sqmix : ∀ c : Γ → ℝ, Integrable (fun x : Fin R → ℝ => x ⬝ᵥ x) (mix c v) := fun c =>
    integrable_finsetSum_measure.2 fun γ _ => (sq γ).smul_measure ENNReal.ofReal_ne_top
  have weak : Tendsto μ atTop (𝓝 (⟨mix π v, pπ⟩ : ProbabilityMeasure (Fin R → ℝ))) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_
    refine lim F fun γ => ?_
    have : IsProbabilityMeasure ((gv (Fin R)).map fun x => x + v γ) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    exact F.integrable _
  exact W2_tendsto weak (fun k => sqmix _) (sqmix π) (lim _ sq) hδ

/-- **Weak law for shifted groups.** -/
theorem groups_prob (hn : ∀ k, 0 < n k) (hn' : Tendsto n atTop atTop) (h0 : ∀ γ, 0 < π γ)
    (h1 : ∑ γ, π γ = 1)
    (hg : ∀ γ, Tendsto (fun k => ((fiber (g k) γ).card / n k : ℝ)) atTop (𝓝 (π γ)))
    (v : Γ → Fin R → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gm (Fin (n k)) (Fin R)
      {G | ENNReal.ofReal ε ≤ W2 (rowLaw fun i => G i + v (g k i)) (mix π v)}) atTop (𝓝 0) := by
  have hc : ∀ γ, Tendsto (fun k => (fiber (g k) γ).card) atTop atTop := by
    intro γ
    have h2 : Tendsto (fun k => ((fiber (g k) γ).card / n k : ℝ) * n k) atTop atTop :=
      (hg γ).pos_mul_atTop (h0 γ) (tendsto_natCast_atTop_atTop.comp hn')
    refine tendsto_natCast_atTop_iff.1 (h2.congr fun k => ?_)
    have : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn k).ne'
    field_simp
  let f : ℕ → Γ → ℝ := fun k γ => (fiber (g k) γ).card / n k
  have f0 : ∀ k γ, 0 ≤ f k γ := fun k γ => by positivity
  have f1 : ∀ k, ∑ γ, f k γ = 1 := fun k => by
    simp only [f]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have h2 : ∑ γ, (fiber (g k) γ).card = n k := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (n k))))
        (t := (Finset.univ : Finset Γ)) (f := g k) (fun i _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [h2, div_self (Nat.cast_ne_zero.2 (hn k).ne')]
  have h2 : ∀ᶠ k in atTop, W2 (mix (f k) v) (mix π v) ≤ ENNReal.ofReal (ε / 4) :=
    mix_tendsto f0 f1 (fun γ => (h0 γ).le) h1 hg v (by positivity)
  have h3 : Tendsto (fun k => ∑ γ, gm (Fin (fiber (g k) γ).card) (Fin R)
      {G | ENNReal.ofReal (ε / 4) ≤ W2 (rowLaw G) (gv (Fin R))}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset Γ) fun γ _ =>
      (gauss_rows (R := R) (show 0 < ε / 4 by positivity)).comp (hc γ)
    simpa using this
  have h4 : ∀ᶠ k in atTop, ∀ γ, 0 < (fiber (g k) γ).card :=
    eventually_all.2 fun γ => (hc γ).eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun k => zero_le) ?_
  filter_upwards [h2, h4] with k h2 h4
  have h5 : ∀ γ, gm (Fin (fiber (g k) γ).card) (Fin R)
      {G | ENNReal.ofReal (ε / 4) ≤ W2 (rowLaw G) (gv (Fin R))} = gm (Fin (n k)) (Fin R)
      {G | ENNReal.ofReal (ε / 4) ≤ W2 (rowLaw fun i => G (pick (g k) γ i)) (gv (Fin R))} := by
    intro γ
    rw [← pick_law (n := n k) (pick (g k) γ).toEmbedding, Measure.map_apply (by fun_prop)
      (measurableSet_rows (h4 γ) _ _)]
    rfl
  simp_rw [h5]
  refine (measure_mono fun G hG => ?_).trans (measure_iUnion_fintype_le _ _)
  by_contra h6
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h6 hG
  have h7 : W2 (rowLaw fun i => G i + v (g k i)) (mix (f k) v) ≤ ENNReal.ofReal (ε / 4) := by
    rw [rowLaw_split, mix]
    have e1 : ∀ γ, ENNReal.ofReal (f k γ) = ((fiber (g k) γ).card / n k : ℝ≥0∞) := fun γ => by
      simp only [f]
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (hn k)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    simp_rw [← e1]
    refine W2_mix ?_ v fun γ _ => h6 γ
    rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => f0 k γ, f1, ENNReal.ofReal_one]
  have := mix_prob (f0 k) (f1 k) v
  have h8 := (W2_triangle (rowLaw fun i => G i + v (g k i)) (mix (f k) v) (mix π v)).trans
    (add_le_add h7 h2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h8
  exact absurd (hG.trans h8) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)))

end limit

end Access

#print axioms Access.groups_prob
