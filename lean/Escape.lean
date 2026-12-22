import Cross

/-! Second moment that escapes in a weak limit can be placed on a rare event of the seed.
The output law of a nearby law is then matched by a displacement satisfying the same bounds. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval ENNReal

namespace Access

/-- Increments and marks of one row. -/
abbrev Rows (r J : ℕ) := (Fin J → Fin r → ℝ) × (Fin J → Fin r → ℝ)

variable {r J : ℕ}

/-- Sum of the increments. -/
def incr (x : Rows r J) : Fin r → ℝ := ∑ j, x.1 j
/-- Sum of the marks. -/
def disp (x : Rows r J) : Fin r → ℝ := ∑ j, x.2 j
/-- Output of a row. -/
noncomputable def out (u : ℝ) (x : Rows r J) : Fin r → ℝ := incr x + u • disp x

@[fun_prop] lemma measurable_incr : Measurable (incr : Rows r J → Fin r → ℝ) := by
  unfold incr; fun_prop
@[fun_prop] lemma measurable_disp : Measurable (disp : Rows r J → Fin r → ℝ) := by
  unfold disp; fun_prop
@[fun_prop] lemma measurable_out (u : ℝ) : Measurable (out u : Rows r J → Fin r → ℝ) := by
  unfold out; fun_prop

@[fun_prop] lemma measurable_len {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin r → ℝ}
    (hf : Measurable f) : Measurable fun x => f x ⬝ᵥ f x := by
  unfold dotProduct; fun_prop

lemma memLp_mark {κ : Measure (Rows r J)} (h : MemLp (fun x => x) 2 κ) (j : Fin J) :
    MemLp (fun x : Rows r J => x.2 j) 2 κ :=
  h.mono (by fun_prop) (Filter.Eventually.of_forall fun x =>
    (norm_le_pi_norm x.2 j).trans (norm_snd_le x))

lemma memLp_incr {κ : Measure (Rows r J)} (h : MemLp (fun x => x) 2 κ) : MemLp incr 2 κ := by
  have h1 : MemLp (fun x : Rows r J => ∑ j, x.1 j) 2 κ :=
    memLp_finsetSum _ fun j _ => h.mono (by fun_prop) (Filter.Eventually.of_forall fun x =>
      (norm_le_pi_norm x.1 j).trans (norm_fst_le x))
  exact h1

lemma memLp_disp {κ : Measure (Rows r J)} (h : MemLp (fun x => x) 2 κ) : MemLp disp 2 κ := by
  have h1 : MemLp (fun x : Rows r J => ∑ j, x.2 j) 2 κ :=
    memLp_finsetSum _ fun j _ => memLp_mark h j
  exact h1

lemma len_sum_le (f : Fin J → Fin r → ℝ) {d : ℝ} (hf : ∀ j i, |f j i| ≤ d) :
    (∑ j, f j) ⬝ᵥ (∑ j, f j) ≤ r * J ^ 2 * d ^ 2 := by
  have h1 : ∀ i ∈ Finset.univ, (∑ j, f j) i * (∑ j, f j) i ≤ (J * d) ^ 2 := by
    intro i _
    have h2 : |(∑ j, f j) i| ≤ J * d := by
      rw [Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hf j i).trans ?_)
      simp
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp; ring

lemma incr_dist (x y : Rows r J) :
    (incr x - incr y) ⬝ᵥ (incr x - incr y) ≤ r * J ^ 2 * dist x y ^ 2 := by
  have h : incr x - incr y = ∑ j, (x.1 j - y.1 j) := by simp [incr]
  rw [h]
  refine len_sum_le _ fun j i => ?_
  have h1 : dist (x.1 j i) (y.1 j i) ≤ dist x y :=
    (dist_le_pi_dist (x.1 j) (y.1 j) i).trans ((dist_le_pi_dist x.1 y.1 j).trans (le_max_left _ _))
  rwa [Real.dist_eq] at h1

lemma disp_dist (x y : Rows r J) :
    (disp x - disp y) ⬝ᵥ (disp x - disp y) ≤ r * J ^ 2 * dist x y ^ 2 := by
  have h : disp x - disp y = ∑ j, (x.2 j - y.2 j) := by simp [disp]
  rw [h]
  refine len_sum_le _ fun j i => ?_
  have h1 : dist (x.2 j i) (y.2 j i) ≤ dist x y :=
    (dist_le_pi_dist (x.2 j) (y.2 j) i).trans ((dist_le_pi_dist x.2 y.2 j).trans (le_max_right _ _))
  rwa [Real.dist_eq] at h1

lemma dot_sub_le (x y : Fin r → ℝ) :
    (x - y) ⬝ᵥ (x - y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  have h := dot_add_le x (-y)
  simpa [sub_eq_add_neg] using h

section place
variable {m : ℕ}

/-- The displacement: a value stored in the seed on a rare event, and otherwise the sum of
the marks of index at most `k`. -/
noncomputable def place (H : Fin (m + 1) → I × (Fin (m + 1) → Fin r → ℝ) → Fin r → ℝ)
    (seed : I → I × (Rows r (m + 1) × Rows r (m + 1)))
    (B : Set (Rows r (m + 1) × Rows r (m + 1))) (k : ℕ) (p : Input r (m + 1)) : Fin r → ℝ := by
  classical
  exact if (seed p.1).2 ∈ B then disp (seed p.1).2.1 - disp (seed p.1).2.2
    else ∑ i, if i.1 ≤ k then H i ((seed p.1).1, p.2) else 0

/-- It is known before step `k`. -/
lemma measurable_place {H : Fin (m + 1) → I × (Fin (m + 1) → Fin r → ℝ) → Fin r → ℝ}
    (hH : ∀ j, Measurable (H j)) (hc : ∀ j p, H j p = H j (p.1, cut j p.2))
    {seed : I → I × (Rows r (m + 1) × Rows r (m + 1))} (hs : Measurable seed)
    {B : Set (Rows r (m + 1) × Rows r (m + 1))} (hB : MeasurableSet B) (k : ℕ) :
    Measurable[before r (m + 1) k] (place H seed B k) := by
  classical
  have h1 : place H seed B k = place H seed B k ∘
      fun p : Input r (m + 1) => ((p.1, cut k p.2) : Input r (m + 1)) := by
    funext p
    simp only [place, Function.comp_apply]
    split_ifs with h
    · rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hc i, hc i ((seed p.1).1, cut k p.2)]
        congr 2
        funext l
        simp only [cut]
        split_ifs with h2 h3
        · rfl
        · omega
        · rfl
      · rfl
  rw [h1]
  refine Measurable.comp ?_ (measurable_before r (m + 1) k)
  unfold place
  refine Measurable.ite ((measurable_snd.comp (hs.comp measurable_fst)) hB) (by fun_prop) ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact (hH i).comp (by fun_prop)
  · exact measurable_const

end place

/-- Integral of a bound with parts supported on two sets. -/
lemma integral_parts {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f0 f1 f2 f3 : Ω → ℝ} (h0 : Integrable f0 Q) (h1 : Integrable f1 Q) (h2 : Integrable f2 Q)
    (h3 : Integrable f3 Q) {B1 B2 : Set Ω} (hB1 : MeasurableSet B1) (hB2 : MeasurableSet B2)
    (k : ℝ) :
    Integrable (fun w => 2 * f0 w + k + (4 * B1.indicator f1 w + 4 * B1.indicator f2 w) +
        (8 * B2.indicator f1 w + 8 * B2.indicator f3 w)) Q ∧
      ∫ w, (2 * f0 w + k + (4 * B1.indicator f1 w + 4 * B1.indicator f2 w) +
        (8 * B2.indicator f1 w + 8 * B2.indicator f3 w)) ∂Q =
      2 * ∫ w, f0 w ∂Q + k + (4 * ∫ w in B1, f1 w ∂Q + 4 * ∫ w in B1, f2 w ∂Q) +
        (8 * ∫ w in B2, f1 w ∂Q + 8 * ∫ w in B2, f3 w ∂Q) := by
  have a1 : Integrable (fun w => 2 * f0 w) Q := h0.const_mul 2
  have a2 : Integrable (fun _ : Ω => k) Q := integrable_const _
  have a3 : Integrable (fun w => 4 * B1.indicator f1 w) Q := (h1.indicator hB1).const_mul 4
  have a4 : Integrable (fun w => 4 * B1.indicator f2 w) Q := (h2.indicator hB1).const_mul 4
  have a5 : Integrable (fun w => 8 * B2.indicator f1 w) Q := (h1.indicator hB2).const_mul 8
  have a6 : Integrable (fun w => 8 * B2.indicator f3 w) Q := (h3.indicator hB2).const_mul 8
  refine ⟨((a1.add a2).add (a3.add a4)).add (a5.add a6), ?_⟩
  have g1 := integral_add ((a1.add a2).add (a3.add a4)) (a5.add a6)
  have g2 := integral_add (a1.add a2) (a3.add a4)
  have g3 := integral_add a1 a2
  have g4 := integral_add a3 a4
  have g5 := integral_add a5 a6
  have g7 : ∫ _ : Ω, k ∂Q = k := by simp
  simp only [Pi.add_apply] at g1 g2 g3 g4 g5
  rw [g1, g2, g3, g4, g5, g7, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_indicator hB1, integral_indicator hB1,
    integral_indicator hB2, integral_indicator hB2]

/-- One seed carries the seed of the marks and an independent stored value. -/
lemma seed_law {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {Γ : Measure Y} [IsProbabilityMeasure Γ] {γ : Measure Z} [IsProbabilityMeasure γ]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {U : I × Y → X} (hU : Measurable U)
    (hUl : ((volume : Measure I).prod Γ).map U = ρ) {seed : I → I × Z} (hseed : Measurable seed)
    (hseed' : (volume : Measure I).map seed = (volume : Measure I).prod γ) :
    ((volume : Measure I).prod Γ).map (fun p => (U ((seed p.1).1, p.2), (seed p.1).2)) =
      ρ.prod γ := by
  have q1 : MeasurePreserving (Prod.map seed id) ((volume : Measure I).prod Γ)
      (((volume : Measure I).prod γ).prod Γ) :=
    MeasurePreserving.prod ⟨hseed, hseed'⟩ (MeasurePreserving.id Γ)
  have q2 := measurePreserving_prodAssoc (volume : Measure I) γ Γ
  have q3 : MeasurePreserving (Prod.map id Prod.swap) ((volume : Measure I).prod (γ.prod Γ))
      ((volume : Measure I).prod (Γ.prod γ)) :=
    MeasurePreserving.prod (MeasurePreserving.id _) Measure.measurePreserving_swap
  have q4 := (measurePreserving_prodAssoc (volume : Measure I) Γ γ).symm
  have q5 : MeasurePreserving (Prod.map U id) (((volume : Measure I).prod Γ).prod γ)
      (ρ.prod γ) := MeasurePreserving.prod ⟨hU, hUl⟩ (MeasurePreserving.id γ)
  exact (q5.comp (q4.comp (q3.comp (q2.comp q1)))).map_eq

/-- Output of a row after its marks are replaced by a stored value on the set `B`. -/
noncomputable def replaced (u : ℝ) (B : Set (Rows r J × Rows r J))
    (w : Rows r J × (Rows r J × Rows r J)) : Fin r → ℝ := by
  classical
  exact incr w.1 + u • if w.2 ∈ B then disp w.2.1 - disp w.2.2 else disp w.1

/-- Replacing the marks on a rare event reproduces the outputs up to a small error. -/
lemma replaced_close (u : ℝ) {γ : Measure (Rows r J × Rows r J)} [IsProbabilityMeasure γ]
    {ρ : Measure (Rows r J)} (hγ2 : γ.map Prod.snd = ρ) (hρ2 : MemLp (fun x => x) 2 ρ)
    (hκ2 : MemLp (fun x => x) 2 (γ.map Prod.fst))
    {ε δ z0 z1 z2 : ℝ} (hε0 : 0 < ε) (l1 : ε ≤ 1) (hδ : 0 < δ)
    (hγB : γ {z | ε ≤ dist z.1 z.2} ≤ ENNReal.ofReal ε)
    (hζs : ∫ z, (incr z.1 - incr z.2) ⬝ᵥ (incr z.1 - incr z.2) ∂γ ≤ z0)
    (hs1 : ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q] (Y : Ω → Rows r J),
      Measurable Y → Q.map Y = ρ → ∀ B : Set Ω, MeasurableSet B → Q.real B ≤ ε →
        ∫ w in B, out u (Y w) ⬝ᵥ out u (Y w) ∂Q ≤ z1)
    (hs2 : ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q] (Y : Ω → Rows r J),
      Measurable Y → Q.map Y = ρ → ∀ B : Set Ω, MeasurableSet B → Q.real B ≤ ε →
        ∫ w in B, incr (Y w) ⬝ᵥ incr (Y w) ∂Q ≤ z2)
    (hsum : 2 * z0 + 4 * u ^ 2 * (r * (J : ℝ) ^ 2 * ε) + 20 * z1 + 4 * z2 ≤ δ ^ 2) :
    W2 ((γ.map Prod.fst).map (out u))
      ((ρ.prod γ).map (replaced u {z | ε ≤ dist z.1 z.2})) ≤ ENNReal.ofReal δ := by
  classical
  have hρP : IsProbabilityMeasure ρ := by
    rw [← hγ2]; exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  set C : ℝ := r * (J : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set B := {z : Rows r J × Rows r J | ε ≤ dist z.1 z.2} with hBd
  have hBm : MeasurableSet B := (isClosed_le continuous_const continuous_dist).measurableSet
  have hBr : γ.real B ≤ ε := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal hε0.le hγB
  have p1 : MeasurePreserving Prod.fst γ (γ.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have p2 : MeasurePreserving Prod.snd γ ρ := ⟨measurable_snd, hγ2⟩
  let ζ : Rows r J × Rows r J → Fin r → ℝ := fun z => incr z.1 - incr z.2
  let Δ : Rows r J × Rows r J → Fin r → ℝ := fun z => disp z.1 - disp z.2
  have hζm : Measurable ζ := by unfold ζ; fun_prop
  have hΔm : Measurable Δ := by unfold Δ; fun_prop
  have hZ2 := memLp_incr hρ2
  have hO2 : MemLp (out u) 2 ρ := hZ2.add ((memLp_disp hρ2).const_smul u)
  have hζ2 : MemLp ζ 2 γ :=
    ((memLp_incr hκ2).comp_measurePreserving p1).sub (hZ2.comp_measurePreserving p2)
  let Q := γ.prod γ
  let V : (Rows r J × Rows r J) × (Rows r J × Rows r J) → Fin r → ℝ :=
    fun w => if w.1 ∈ B then incr w.2.2 + u • Δ w.1 else
      if w.2 ∈ B then out u w.2.2 else out u w.1.2
  let Φ := replaced u B (r := r) (J := J)
  have hΦ : Measurable Φ := by
    have h1 : Measurable fun w : Rows r J × (Rows r J × Rows r J) =>
        if w.2 ∈ B then Δ w.2 else disp w.1 :=
      Measurable.ite (measurable_snd hBm) (hΔm.comp measurable_snd) (by fun_prop)
    unfold Φ replaced; fun_prop
  have hV : Measurable V := by
    refine Measurable.ite (measurable_fst hBm) ?_ (Measurable.ite (measurable_snd hBm)
      (by fun_prop) (by fun_prop))
    have h1 : Measurable fun w : (Rows r J × Rows r J) ×
      (Rows r J × Rows r J) => Δ w.1 := hΔm.comp measurable_fst
    fun_prop
  let ex : (Rows r J × Rows r J) × (Rows r J × Rows r J) →
      (Rows r J × Rows r J) × (Rows r J × Rows r J) :=
    fun w => if w.1 ∈ B ∨ w.2 ∈ B then w else w.swap
  have hexm : Measurable ex :=
    Measurable.ite ((measurable_fst hBm).union (measurable_snd hBm)) measurable_id measurable_swap
  have hex : Q.map ex = Q := exchange γ hBm
  have o1 : (γ.map Prod.fst).map (out u) = Q.map fun w => out u w.1.1 := by
    have h1 : MeasurePreserving (fun w : (Rows r J × Rows r J) ×
      (Rows r J × Rows r J) => w.1.1) Q (γ.map Prod.fst) :=
        p1.comp (measurePreserving_fst (μ := γ) (ν := γ))
    rw [← h1.map_eq, Measure.map_map (measurable_out u) h1.measurable]; rfl
  have o2 : (ρ.prod γ).map Φ = Q.map V := by
    let sh : (Rows r J × Rows r J) × (Rows r J × Rows r J) → Rows r J × (Rows r J × Rows r J) :=
      fun w => (w.2.2, w.1)
    have h2 : MeasurePreserving sh Q (ρ.prod γ) :=
      (MeasurePreserving.prod p2 (MeasurePreserving.id γ)).comp Measure.measurePreserving_swap
    have h3 : V ∘ ex = Φ ∘ sh := by
      funext w
      simp only [Function.comp_apply, V, ex, Φ, sh, replaced]
      by_cases hw1 : w.1 ∈ B
      · simp [hw1, Δ]
      · by_cases hw2 : w.2 ∈ B
        · simp [hw1, hw2, out]
        · simp [hw1, hw2, out]
    rw [← h2.map_eq, Measure.map_map hΦ h2.measurable, ← h3,
      ← Measure.map_map hV hexm, hex]
  rw [o1, o2]
  refine W2_map_le (by fun_prop) hV hδ.le ?_
  -- pointwise bound
  let B1 : Set ((Rows r J × Rows r J) × (Rows r J × Rows r J)) :=
    Prod.fst ⁻¹' B
  let B2 : Set ((Rows r J × Rows r J) × (Rows r J × Rows r J)) :=
    Prod.snd ⁻¹' B
  have hB1 : MeasurableSet B1 := measurable_fst hBm
  have hB2 : MeasurableSet B2 := measurable_snd hBm
  let F1 : Rows r J → ℝ := fun x => out u x ⬝ᵥ out u x
  let F2 : Rows r J → ℝ := fun x => incr x ⬝ᵥ incr x
  have F1n : ∀ x, 0 ≤ F1 x := fun x => Exposure.dot_self_nonneg _
  have F2n : ∀ x, 0 ≤ F2 x := fun x => Exposure.dot_self_nonneg _
  let bound : (Rows r J × Rows r J) × (Rows r J × Rows r J) → ℝ :=
    fun w => 2 * (ζ w.1 ⬝ᵥ ζ w.1) + 4 * u ^ 2 * (C * ε) +
      (4 * B1.indicator (fun w => F1 w.1.2) w + 4 * B1.indicator (fun w => F2 w.2.2) w) +
      (8 * B2.indicator (fun w => F1 w.1.2) w + 8 * B2.indicator (fun w => F1 w.2.2) w)
  have hbound : ∀ w, (out u w.1.1 - V w) ⬝ᵥ (out u w.1.1 - V w) ≤ bound w := by
    intro w
    have n1 := Exposure.dot_self_nonneg (ζ w.1)
    have n2 : 0 ≤ 4 * u ^ 2 * (C * ε) := by positivity
    have n3 : 0 ≤ B1.indicator (fun w => F1 w.1.2) w := Set.indicator_nonneg (fun w _ => F1n _) w
    have n4 : 0 ≤ B1.indicator (fun w => F2 w.2.2) w := Set.indicator_nonneg (fun w _ => F2n _) w
    have n5 : 0 ≤ B2.indicator (fun w => F1 w.1.2) w := Set.indicator_nonneg (fun w _ => F1n _) w
    have n6 : 0 ≤ B2.indicator (fun w => F1 w.2.2) w := Set.indicator_nonneg (fun w _ => F1n _) w
    have hoff : w.1 ∉ B → (u • Δ w.1) ⬝ᵥ (u • Δ w.1) ≤ u ^ 2 * (C * ε) := by
      intro hw
      have h1 : dist w.1.1 w.1.2 < ε := lt_of_not_ge hw
      have h2 := disp_dist w.1.1 w.1.2
      have h3 : dist w.1.1 w.1.2 ^ 2 ≤ ε := by
        have := dist_nonneg (x := w.1.1) (y := w.1.2)
        nlinarith
      have h4 : Δ w.1 ⬝ᵥ Δ w.1 ≤ C * ε := h2.trans (mul_le_mul_of_nonneg_left h3 hC0)
      have h5 : (u • Δ w.1) ⬝ᵥ (u • Δ w.1) = u ^ 2 * (Δ w.1 ⬝ᵥ Δ w.1) := by
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
    by_cases hw1 : w.1 ∈ B
    · have e1 : out u w.1.1 - V w = ζ w.1 + (out u w.1.2 - incr w.2.2) := by
        simp only [V, if_pos hw1, out, ζ, Δ]; module
      have m3 : B1.indicator (fun w => F1 w.1.2) w = F1 w.1.2 :=
        Set.indicator_of_mem (show w ∈ B1 from hw1) _
      have m4 : B1.indicator (fun w => F2 w.2.2) w = F2 w.2.2 :=
        Set.indicator_of_mem (show w ∈ B1 from hw1) _
      rw [e1]
      have g1 := dot_add_le (ζ w.1) (out u w.1.2 - incr w.2.2)
      have g2 := dot_sub_le (out u w.1.2) (incr w.2.2)
      simp only [bound, m3, m4]
      change _ ≤ 2 * (out u w.1.2 ⬝ᵥ out u w.1.2) + 2 * (incr w.2.2 ⬝ᵥ incr w.2.2) at g2
      change _ ≤ 2 * (ζ w.1 ⬝ᵥ ζ w.1) + 4 * u ^ 2 * (C * ε) +
        (4 * (out u w.1.2 ⬝ᵥ out u w.1.2) + 4 * (incr w.2.2 ⬝ᵥ incr w.2.2)) + _
      linarith
    · have o := hoff hw1
      by_cases hw2 : w.2 ∈ B
      · have e1 : out u w.1.1 - V w =
            ζ w.1 + (u • Δ w.1 + (out u w.1.2 - out u w.2.2)) := by
          simp only [V, if_neg hw1, if_pos hw2, out, ζ, Δ]; module
        have m5 : B2.indicator (fun w => F1 w.1.2) w = F1 w.1.2 :=
          Set.indicator_of_mem (show w ∈ B2 from hw2) _
        have m6 : B2.indicator (fun w => F1 w.2.2) w = F1 w.2.2 :=
          Set.indicator_of_mem (show w ∈ B2 from hw2) _
        rw [e1]
        have g1 := dot_add_le (ζ w.1) (u • Δ w.1 + (out u w.1.2 - out u w.2.2))
        have g2 := dot_add_le (u • Δ w.1) (out u w.1.2 - out u w.2.2)
        have g3 := dot_sub_le (out u w.1.2) (out u w.2.2)
        simp only [bound, m5, m6]
        change _ ≤ _ + _ + _ + (8 * (out u w.1.2 ⬝ᵥ out u w.1.2) +
          8 * (out u w.2.2 ⬝ᵥ out u w.2.2))
        linarith
      · have e1 : out u w.1.1 - V w = ζ w.1 + u • Δ w.1 := by
          simp only [V, if_neg hw1, if_neg hw2, out, ζ, Δ]; module
        rw [e1]
        have g1 := dot_add_le (ζ w.1) (u • Δ w.1)
        simp only [bound]
        have : 0 ≤ u ^ 2 * (C * ε) := by positivity
        linarith
  -- integrate it
  have y1 : MeasurePreserving (fun w : (Rows r J × Rows r J) ×
      (Rows r J × Rows r J) => w.1.2) Q ρ :=
    p2.comp (measurePreserving_fst (μ := γ) (ν := γ))
  have y2 : MeasurePreserving (fun w : (Rows r J × Rows r J) ×
      (Rows r J × Rows r J) => w.2.2) Q ρ :=
    p2.comp (measurePreserving_snd (μ := γ) (ν := γ))
  have b1 : Q.real B1 ≤ ε := by
    have : Q.real B1 = γ.real B := (measurePreserving_fst (μ := γ) (ν := γ)).measureReal_preimage
      hBm.nullMeasurableSet
    rw [this]; exact hBr
  have b2 : Q.real B2 ≤ ε := by
    have : Q.real B2 = γ.real B := (measurePreserving_snd (μ := γ) (ν := γ)).measureReal_preimage
      hBm.nullMeasurableSet
    rw [this]; exact hBr
  have s1 := hs1 _ Q _ y1.measurable y1.map_eq B1 hB1 b1
  have s2 := hs2 _ Q _ y2.measurable y2.map_eq B1 hB1 b1
  have s3 := hs1 _ Q _ y1.measurable y1.map_eq B2 hB2 b2
  have s4 := hs1 _ Q _ y2.measurable y2.map_eq B2 hB2 b2
  have f1 : Integrable F1 ρ := integrable_len hO2
  have f2 : Integrable F2 ρ := integrable_len hZ2
  have a1 : Integrable (fun w : (Rows r J × Rows r J) ×
      (Rows r J × Rows r J) => ζ w.1 ⬝ᵥ ζ w.1) Q :=
    (integrable_len hζ2).comp_fst γ
  obtain ⟨a7, e7⟩ := integral_parts a1 (y1.integrable_comp_of_integrable f1)
    (y2.integrable_comp_of_integrable f2) (y2.integrable_comp_of_integrable f1) hB1 hB2
    (4 * u ^ 2 * (C * ε))
  have a7 : Integrable bound Q := a7
  have hval : ∫ w, bound w ∂Q ≤ δ ^ 2 := by
    have e0 : ∫ w, bound w ∂Q = 2 * ∫ z, ζ z ⬝ᵥ ζ z ∂γ + 4 * u ^ 2 * (C * ε) +
        (4 * ∫ w in B1, F1 w.1.2 ∂Q + 4 * ∫ w in B1, F2 w.2.2 ∂Q) +
        (8 * ∫ w in B2, F1 w.1.2 ∂Q + 8 * ∫ w in B2, F1 w.2.2 ∂Q) := by
      have g6 : ∫ w : (Rows r J × Rows r J) × (Rows r J × Rows r J),
          ζ w.1 ⬝ᵥ ζ w.1 ∂Q = ∫ z, ζ z ⬝ᵥ ζ z ∂γ := by
        simpa using integral_fun_fst (μ := γ) (ν := γ) (f := fun z => ζ z ⬝ᵥ ζ z)
      rw [g6] at e7
      exact e7
    rw [e0]
    change ∫ w in B1, F1 w.1.2 ∂Q ≤ z1 at s1
    change ∫ w in B1, F2 w.2.2 ∂Q ≤ z2 at s2
    change ∫ w in B2, F1 w.1.2 ∂Q ≤ z1 at s3
    change ∫ w in B2, F1 w.2.2 ∂Q ≤ z1 at s4
    change ∫ z, ζ z ⬝ᵥ ζ z ∂γ ≤ z0 at hζs
    linarith
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hbound w)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal a7 (Filter.Eventually.of_forall fun w =>
    (Exposure.dot_self_nonneg _).trans (hbound w))]
  exact ENNReal.ofReal_le_ofReal hval

/-- The mass that escapes is stored in the seed. -/
theorem escape {m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S) {c e : ℝ}
    (u : ℝ) (hc0 : 0 ≤ c) (he : 0 < e) {ρ : Measure (Rows r (m + 1))} [IsProbabilityMeasure ρ]
    (hρ2 : MemLp (fun x => x) 2 ρ)
    (hind : ∀ j : Fin (m + 1), ρ.map (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      (ρ.map fun x => (cut j x.1, cut (j + 1) x.2)).prod (gauss (S (j + 1) - S j)))
    (hres : ∀ k < m, ∀ a : Fin r → ℝ,
      ∫ x, (a ⬝ᵥ ∑ i : Fin (m + 1), if k < i.1 then x.2 i else 0) ^ 2 ∂ρ ≤
        a ⬝ᵥ (1 - S (k + 1)) *ᵥ a + e * (a ⬝ᵥ a)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ : Measure (Rows r (m + 1))) [IsProbabilityMeasure κ],
      MemLp (fun x => x) 2 κ →
      (∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂κ ≤ (1 + ε) * (a ⬝ᵥ a)) →
      (∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂κ ≤
        a ⬝ᵥ (1 - c • S 1) *ᵥ a + e / 2 * (a ⬝ᵥ a)) →
      ∀ γ : Measure (Rows r (m + 1) × Rows r (m + 1)), γ.map Prod.fst = κ → γ.map Prod.snd = ρ →
        γ {z | ε ≤ dist z.1 z.2} ≤ ENNReal.ofReal ε →
        ∃ D, Loose m S c e D ∧
          W2 (κ.map (out u)) (outputLaw (m + 1) S u D) ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨H, hHm, hHc, hHl⟩ := marks hind
  have hin : inputs (m + 1) S = (volume : Measure I).prod
      (Measure.pi fun j : Fin (m + 1) => gauss (S (j + 1) - S j)) := rfl
  rw [← hin] at hHl
  -- the increments of the limit law add up to white noise
  have hZρ : ρ.map incr = gauss (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [← sum_inputs hS, ← hHl, Measure.map_map measurable_incr
      (measurable_snd.prodMk (measurable_pi_iff.2 fun j => hHm j))]
    rfl
  have hZsq : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂ρ = a ⬝ᵥ a := by
    intro a
    have h := gauss_sq (PosSemidef.one (n := Fin r) (R := ℝ)) a
    rw [← hZρ, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by
      unfold dotProduct; fun_prop)), one_mulVec] at h
    exact h
  have hZ2 := memLp_incr hρ2
  have hD2 := memLp_disp hρ2
  have hO2 : MemLp (out u) 2 ρ := hZ2.add (hD2.const_smul u)
  set Mρ := ∫ x, disp x ⬝ᵥ disp x ∂ρ with hMρ
  have hMρ0 : 0 ≤ Mρ := integral_nonneg fun x => Exposure.dot_self_nonneg _
  set C : ℝ := r * ((m + 1 : ℕ) : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set T := δ ^ 2 with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨ε1, hε1, hx1⟩ := cross (f := incr) (by fun_prop) hZ2 (M := 6 * r) (C := C)
    (by positivity) hC0 (δ := T / (16 * (r + 1))) (by positivity)
  obtain ⟨ε2, hε2, hx2⟩ := cross (f := disp) (by fun_prop) hD2 (M := 2 * (r * (1 + e)) + 2 * Mρ)
    (C := C) (by positivity) hC0 (δ := e / 4) (by positivity)
  obtain ⟨K1, hK1, hs1⟩ := small_mass (ρ := ρ) (F := fun x => out u x ⬝ᵥ out u x) (by fun_prop)
    (fun x => Exposure.dot_self_nonneg _) (integrable_len hO2) (δ := T / 96) (by positivity)
  obtain ⟨K2, hK2, hs2⟩ := small_mass (ρ := ρ) (F := fun x => incr x ⬝ᵥ incr x) (by fun_prop)
    (fun x => Exposure.dot_self_nonneg _) (integrable_len hZ2) (δ := T / 96) (by positivity)
  set W := 2 * r + 4 * u ^ 2 * C + 20 * K1 + 4 * K2 + 1 with hW
  have hW0 : 0 < W := by positivity
  refine ⟨min 1 (min (min ε1 ε2) (T / (2 * W))), by positivity, ?_⟩
  set ε := min 1 (min (min ε1 ε2) (T / (2 * W))) with hε
  have hε0 : 0 < ε := by positivity
  have l1 : ε ≤ 1 := min_le_left _ _
  have l2 : ε ≤ ε1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l3 : ε ≤ ε2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l4 : W * ε ≤ T / 2 := by
    have h : ε ≤ T / (2 * W) := (min_le_right _ _).trans (min_le_right _ _)
    calc W * ε ≤ W * (T / (2 * W)) := mul_le_mul_of_nonneg_left h hW0.le
      _ = T / 2 := by field_simp
  intro κ _ hκ2 hκZ hκD γ hγ1 hγ2 hγB
  have : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have h := measure_univ (μ := κ)
    rwa [← hγ1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  set B := {z : Rows r (m + 1) × Rows r (m + 1) | ε ≤ dist z.1 z.2} with hBd
  have hBm : MeasurableSet B := (isClosed_le continuous_const continuous_dist).measurableSet
  have hBr : γ.real B ≤ ε := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal hε0.le hγB
  have p1 : MeasurePreserving Prod.fst γ κ := ⟨measurable_fst, hγ1⟩
  have p2 : MeasurePreserving Prod.snd γ ρ := ⟨measurable_snd, hγ2⟩
  let ζ : Rows r (m + 1) × Rows r (m + 1) → Fin r → ℝ := fun z => incr z.1 - incr z.2
  let Δ : Rows r (m + 1) × Rows r (m + 1) → Fin r → ℝ := fun z => disp z.1 - disp z.2
  have hζm : Measurable ζ := by unfold ζ; fun_prop
  have hΔm : Measurable Δ := by unfold Δ; fun_prop
  have hZκ := memLp_incr hκ2
  have hDκ := memLp_disp hκ2
  have hζ2 : MemLp ζ 2 γ :=
    (hZκ.comp_measurePreserving p1).sub (hZ2.comp_measurePreserving p2)
  have hΔ2 : MemLp Δ 2 γ :=
    (hDκ.comp_measurePreserving p1).sub (hD2.comp_measurePreserving p2)
  have t1 : ∀ F : Rows r (m + 1) → ℝ, Measurable F → ∫ z, F z.1 ∂γ = ∫ x, F x ∂κ := by
    intro F hF; rw [← hγ1, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
  have t2 : ∀ F : Rows r (m + 1) → ℝ, Measurable F → ∫ z, F z.2 ∂γ = ∫ x, F x ∂ρ := by
    intro F hF; rw [← hγ2, integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
  have dotm : ∀ (a : Fin r → ℝ) {Ω : Type} [MeasurableSpace Ω] {f : Ω → Fin r → ℝ}, Measurable f →
      Measurable fun x => (a ⬝ᵥ f x) ^ 2 := by
    intro a Ω _ f hf; unfold dotProduct; fun_prop
  have doti : ∀ (a : Fin r → ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {f : Ω → Fin r → ℝ}, MemLp f 2 P → MemLp (fun x => a ⬝ᵥ f x) 2 P := by
    intro a Ω _ P f hf
    unfold dotProduct
    exact memLp_finsetSum _ fun i _ => ((memLp_pi_iff.1 hf) i).const_mul (a i)
  -- expansion of squares along the coupling
  have expand : ∀ (F : Rows r (m + 1) → Fin r → ℝ), Measurable F → MemLp F 2 κ → MemLp F 2 ρ →
      ∀ a : Fin r → ℝ, ∫ z, (a ⬝ᵥ (F z.1 - F z.2)) ^ 2 ∂γ + ∫ x, (a ⬝ᵥ F x) ^ 2 ∂ρ =
        ∫ x, (a ⬝ᵥ F x) ^ 2 ∂κ -
          2 * ∫ z, (a ⬝ᵥ (F z.1 - F z.2)) * (a ⬝ᵥ F z.2) ∂γ := by
    intro F hF h1 h2 a
    have g1 := doti a (h1.comp_measurePreserving p1)
    have g2 := doti a (h2.comp_measurePreserving p2)
    have g3 := doti a ((h1.comp_measurePreserving p1).sub (h2.comp_measurePreserving p2))
    have i1 : Integrable (fun z : Rows r (m + 1) × Rows r (m + 1) =>
        (a ⬝ᵥ (F z.1 - F z.2)) ^ 2) γ := g3.integrable_sq
    have i2 : Integrable (fun z : Rows r (m + 1) × Rows r (m + 1) => (a ⬝ᵥ F z.2) ^ 2) γ :=
      g2.integrable_sq
    have i3 : Integrable (fun z : Rows r (m + 1) × Rows r (m + 1) =>
        (a ⬝ᵥ (F z.1 - F z.2)) * (a ⬝ᵥ F z.2)) γ := g3.integrable_mul g2
    have h3 : ∀ z : Rows r (m + 1) × Rows r (m + 1), (a ⬝ᵥ F z.1) ^ 2 =
        (a ⬝ᵥ (F z.1 - F z.2)) ^ 2 + (a ⬝ᵥ F z.2) ^ 2 +
          2 * ((a ⬝ᵥ (F z.1 - F z.2)) * (a ⬝ᵥ F z.2)) := by
      intro z; rw [dotProduct_sub]; ring
    have h4 := t1 (fun x => (a ⬝ᵥ F x) ^ 2) (dotm a hF)
    have h5 := t2 (fun x => (a ⬝ᵥ F x) ^ 2) (dotm a hF)
    have i4 : Integrable (fun z : Rows r (m + 1) × Rows r (m + 1) =>
        (a ⬝ᵥ (F z.1 - F z.2)) ^ 2 + (a ⬝ᵥ F z.2) ^ 2) γ := i1.add i2
    simp_rw [h3] at h4
    rw [integral_add i4 (i3.const_mul 2), integral_add i1 i2, integral_const_mul, h5] at h4
    linarith
  have lenκ : ∀ {F : Rows r (m + 1) → Fin r → ℝ} {R : ℝ}, MemLp F 2 κ →
      (∀ i : Fin r, ∫ x, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ F x) ^ 2 ∂κ ≤ R) →
      ∫ x, F x ⬝ᵥ F x ∂κ ≤ r * R := by
    intro F R hF h
    rw [integral_len hF]
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    simp
  have lenγ : ∀ {F : Rows r (m + 1) → Fin r → ℝ}, Measurable F → MemLp F 2 κ → MemLp F 2 ρ →
      ∫ z, (F z.1 - F z.2) ⬝ᵥ (F z.1 - F z.2) ∂γ ≤
        2 * ∫ x, F x ⬝ᵥ F x ∂κ + 2 * ∫ x, F x ⬝ᵥ F x ∂ρ := by
    intro F hF h1 h2
    have i1 := integrable_len (h1.comp_measurePreserving p1)
    have i2 := integrable_len (h2.comp_measurePreserving p2)
    have i3 := integrable_len ((h1.comp_measurePreserving p1).sub (h2.comp_measurePreserving p2))
    refine (integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun z =>
      dot_sub_le (F z.1) (F z.2)).trans (le_of_eq ?_)
    have h3 := integral_add (i1.const_mul 2) (i2.const_mul 2)
    simp only [Pi.add_apply] at h3 ⊢
    rw [h3, integral_const_mul, integral_const_mul]
    exact congrArg₂ (fun x y : ℝ => 2 * x + 2 * y) (t1 (fun x => F x ⬝ᵥ F x) (by fun_prop))
      (t2 (fun x => F x ⬝ᵥ F x) (by fun_prop))
  have hS1 : (S 1).PosSemidef := by
    have := hS.mono 0 (Nat.succ_pos m)
    simpa [hS.zero] using this
  have hζM : ∫ z, ζ z ⬝ᵥ ζ z ∂γ ≤ 6 * r := by
    have h1 := lenγ measurable_incr hZκ hZ2
    have h2 : ∫ x, incr x ⬝ᵥ incr x ∂κ ≤ r * 2 := lenκ hZκ fun i =>
      (hκZ _).trans (by simp; linarith)
    have h3 : ∫ x, incr x ⬝ᵥ incr x ∂ρ = r := by
      rw [integral_len hZ2]; simp_rw [hZsq]; simp
    calc _ ≤ _ := h1
      _ ≤ 6 * r := by rw [h3]; linarith
  have hΔM : ∫ z, Δ z ⬝ᵥ Δ z ∂γ ≤ 2 * (r * (1 + e)) + 2 * Mρ := by
    have h1 := lenγ measurable_disp hDκ hD2
    have h2 : ∫ x, disp x ⬝ᵥ disp x ∂κ ≤ r * (1 + e) := by
      refine integral_len_le hDκ (hS1.smul hc0) fun a => (hκD a).trans ?_
      have := Exposure.dot_self_nonneg a
      nlinarith
    calc _ ≤ _ := h1
      _ ≤ _ := by rw [← hMρ]; linarith
  have cZ := hx1 ε hε0 l2 γ hγ2 hγB ζ hζ2 (fun z => incr_dist z.1 z.2) hζM
  have cD := hx2 ε hε0 l3 γ hγ2 hγB Δ hΔ2 (fun z => disp_dist z.1 z.2) hΔM
  -- the increments are close in mean square
  have hζs : ∫ z, ζ z ⬝ᵥ ζ z ∂γ ≤ r * (ε + T / (8 * (r + 1))) := by
    rw [integral_len hζ2]
    have h1 : ∀ i ∈ Finset.univ, ∫ z, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ ζ z) ^ 2 ∂γ ≤
        ε + T / (8 * (r + 1)) := by
      intro i _
      have h2 := expand incr measurable_incr hZκ hZ2 (Pi.single i 1)
      have h3 := hκZ (Pi.single i 1)
      have h4 := abs_le.1 (cZ (Pi.single i 1))
      rw [hZsq] at h2
      have h5 : (Pi.single i 1 : Fin r → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
      rw [h5] at h2 h3 h4
      have h6 : T / (8 * ((r : ℝ) + 1)) = 2 * (T / (16 * (r + 1))) := by
        have h7 : (r : ℝ) + 1 ≠ 0 := by positivity
        have h8 : (16 : ℝ) * (r + 1) = 2 * (8 * (r + 1)) := by ring
        rw [h8, ← div_div, mul_div_assoc']
        rw [div_div, mul_div_mul_left _ _ (two_ne_zero)]
      rw [h6]
      change ∫ z, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ (incr z.1 - incr z.2)) ^ 2 ∂γ ≤ _
      have h7 := h4.1
      change -(T / (16 * ((r : ℝ) + 1)) * 1) ≤
        ∫ z, ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ (incr z.1 - incr z.2)) *
          ((Pi.single i 1 : Fin r → ℝ) ⬝ᵥ incr z.2) ∂γ at h7
      linarith
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp; ring
  -- one seed for the marks and an independent copy of the coupling
  have sb1 : StandardBorelSpace (Fin (m + 1) → Fin r → ℝ) := inferInstance
  have sb2 : StandardBorelSpace (Rows r (m + 1)) := inferInstance
  have sb3 : StandardBorelSpace (I × (Rows r (m + 1) × Rows r (m + 1))) := inferInstance
  obtain ⟨seed, hseed, hseed'⟩ := Measure.exists_measurable_map_eq
    ((volume : Measure I).prod γ)
  let R : Input r (m + 1) → Rows r (m + 1) × (Rows r (m + 1) × Rows r (m + 1)) := fun p =>
    ((p.2, fun j => H j ((seed p.1).1, p.2)), (seed p.1).2)
  have hRm : Measurable R := by
    refine Measurable.prodMk (measurable_snd.prodMk (measurable_pi_iff.2 fun j =>
      (hHm j).comp (by fun_prop))) (by fun_prop)
  have hR : (inputs (m + 1) S).map R = ρ.prod γ :=
    seed_law (U := fun p => (p.2, fun j => H j p))
      (measurable_snd.prodMk (measurable_pi_iff.2 fun j => hHm j)) hHl hseed hseed'
  have hRi : ∀ F : Rows r (m + 1) × (Rows r (m + 1) × Rows r (m + 1)) → ℝ, Measurable F →
      ∫ p, F (R p) ∂(inputs (m + 1) S) = ∫ w, F w ∂(ρ.prod γ) := by
    intro F hF; rw [← hR, integral_map hRm.aemeasurable hF.aestronglyMeasurable]
  have hR1 : ∀ F : Rows r (m + 1) → ℝ, Measurable F →
      ∫ p, F (R p).1 ∂(inputs (m + 1) S) = ∫ x, F x ∂ρ := by
    intro F hF
    rw [hRi (fun w => F w.1) (by fun_prop)]
    simpa using integral_fun_fst (μ := ρ) (ν := γ) (f := F)
  have hR2 : ∀ F : Rows r (m + 1) × Rows r (m + 1) → ℝ, Measurable F →
      ∫ p, F (R p).2 ∂(inputs (m + 1) S) = ∫ z, F z ∂γ := by
    intro F hF
    rw [hRi (fun w => F w.2) (by fun_prop)]
    simpa using integral_fun_snd (μ := ρ) (ν := γ) (f := F)
  have r1 : MeasurePreserving (fun p => (R p).1) (inputs (m + 1) S) ρ :=
    (measurePreserving_fst (μ := ρ) (ν := γ)).comp ⟨hRm, hR⟩
  have r2 : MeasurePreserving (fun p => (R p).2) (inputs (m + 1) S) γ :=
    (measurePreserving_snd (μ := ρ) (ν := γ)).comp ⟨hRm, hR⟩
  set G : ℕ → Input r (m + 1) → Fin r → ℝ := fun k => place H seed B k with hG
  have hGm : ∀ k, Measurable[before r (m + 1) k] (G k) := fun k =>
    measurable_place hHm hHc hseed hBm k
  have hGe : ∀ k p, G k p = if (R p).2 ∈ B then Δ (R p).2 else
      ∑ i : Fin (m + 1), if i.1 ≤ k then (R p).1.2 i else 0 := fun k p => rfl
  have hGt : ∀ p, G m p = if (R p).2 ∈ B then Δ (R p).2 else disp (R p).1 := by
    intro p
    rw [hGe]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (by omega)]
  have hΔR : MemLp (fun p => Δ (R p).2) 2 (inputs (m + 1) S) := hΔ2.comp_measurePreserving r2
  have hG2 : ∀ k, MemLp (G k) 2 (inputs (m + 1) S) := by
    intro k
    have h1 : MemLp (fun p => ∑ i : Fin (m + 1), if i.1 ≤ k then (R p).1.2 i else 0) 2
        (inputs (m + 1) S) := by
      refine memLp_finsetSum _ fun i _ => ?_
      split_ifs
      · exact (memLp_mark hρ2 i).comp_measurePreserving r1
      · exact MemLp.zero
    refine (hΔR.norm.add h1.norm).mono
      ((hGm k).mono (before_le _ _ _) le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [hGe, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨G m, ⟨hGm m, hG2 m, fun a => ?_, fun k hk => ⟨G k, hGm k, hG2 k, fun a => ?_⟩⟩, ?_⟩
  · -- total second moment
    have h1 : ∫ p, (a ⬝ᵥ G m p) ^ 2 ∂(inputs (m + 1) S) ≤
        ∫ z, (a ⬝ᵥ Δ z) ^ 2 ∂γ + ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂ρ := by
      rw [← hR1 (fun x => (a ⬝ᵥ disp x) ^ 2) (dotm a measurable_disp),
        ← hR2 (fun z => (a ⬝ᵥ Δ z) ^ 2) (dotm a hΔm)]
      have j1 : Integrable (fun p => (a ⬝ᵥ Δ (R p).2) ^ 2) (inputs (m + 1) S) :=
        (doti a hΔR).integrable_sq
      have j2 : Integrable (fun p => (a ⬝ᵥ disp (R p).1) ^ 2) (inputs (m + 1) S) :=
        (doti a (hD2.comp_measurePreserving r1)).integrable_sq
      rw [← integral_add j1 j2]
      refine integral_mono (doti a (hG2 m)).integrable_sq (j1.add j2) fun p => ?_
      simp only [hGt]
      split_ifs
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    refine h1.trans ?_
    have h2 := expand disp measurable_disp hDκ hD2 a
    have h3 := hκD a
    have h4 := (abs_le.1 (cD a)).1
    change ∫ z, (a ⬝ᵥ (disp z.1 - disp z.2)) ^ 2 ∂γ + _ ≤ _
    change -(e / 4 * (a ⬝ᵥ a)) ≤ ∫ z, (a ⬝ᵥ (disp z.1 - disp z.2)) * (a ⬝ᵥ disp z.2) ∂γ at h4
    rw [h2]
    linarith
  · -- prediction before each increment
    refine le_trans ?_ (hres k hk a)
    have hm1 : Measurable fun x : Rows r (m + 1) =>
        ∑ i : Fin (m + 1), if k < i.1 then x.2 i else 0 := by
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs <;> fun_prop
    rw [← hR1 (fun x => (a ⬝ᵥ ∑ i : Fin (m + 1), if k < i.1 then x.2 i else 0) ^ 2) (dotm a hm1)]
    have h2 : MemLp (fun p => ∑ i : Fin (m + 1), if k < i.1 then (R p).1.2 i else 0) 2
        (inputs (m + 1) S) := by
      refine memLp_finsetSum _ fun i _ => ?_
      split_ifs
      · exact (memLp_mark hρ2 i).comp_measurePreserving r1
      · exact MemLp.zero
    refine integral_mono (doti a ((hG2 m).sub (hG2 k))).integrable_sq (doti a h2).integrable_sq
      fun p => ?_
    simp only [hGe]
    split_ifs with hz
    · simp only [sub_self, dotProduct_zero]
      rw [zero_pow two_ne_zero]
      exact sq_nonneg _
    · refine le_of_eq ?_
      congr 2
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.2
      rw [if_pos (by omega : i.1 ≤ m)]
      by_cases h3 : i.1 ≤ k
      · rw [if_pos h3, if_neg (by omega), sub_self]
      · rw [if_neg h3, if_pos (by omega), sub_zero]
  · -- the coupling of the outputs
    have h1 : outputLaw (m + 1) S u (G m) = (ρ.prod γ).map (replaced u B) := by
      have hr : Measurable (replaced u B) := by
        have h1 : Measurable fun w : Rows r (m + 1) × (Rows r (m + 1) × Rows r (m + 1)) =>
            if w.2 ∈ B then disp w.2.1 - disp w.2.2 else disp w.1 :=
          Measurable.ite (measurable_snd hBm) (by fun_prop) (by fun_prop)
        unfold replaced; fun_prop
      rw [← hR, Measure.map_map hr hRm, outputLaw]
      congr 1
      funext p
      simp only [Function.comp_apply, replaced, hGt]
      rfl
    rw [h1, ← hγ1]
    have hsm : ∀ {K : ℝ}, 0 ≤ K → ∀ b : ℝ, b ≤ ε → K * b + T / 96 ≤ K * ε + T / 96 := by
      intro K hK b hb
      linarith [mul_le_mul_of_nonneg_left hb hK]
    refine replaced_close u hγ2 hρ2 (by rw [hγ1]; exact hκ2) hε0 l1 hδ hγB hζs
      (z1 := K1 * ε + T / 96) (z2 := K2 * ε + T / 96)
      (fun Ω _ Q _ Y hY hQ E hE hEb => (hs1 Ω Q Y hY hQ E hE).trans (hsm hK1 _ hEb))
      (fun Ω _ Q _ Y hY hQ E hE hEb => (hs2 Ω Q Y hY hQ E hE).trans (hsm hK2 _ hEb)) ?_
    rw [← hC, ← hT]
    have v4 : (r : ℝ) * (T / (8 * (r + 1))) ≤ T / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have v5 : W * ε = 2 * r * ε + 4 * u ^ 2 * (C * ε) + 20 * (K1 * ε) + 4 * (K2 * ε) + ε := by
      rw [hW]; ring
    have v6 : (r : ℝ) * (ε + T / (8 * (r + 1))) = r * ε + r * (T / (8 * (r + 1))) := by ring
    rw [v6]
    linarith

end Access

#print axioms Access.escape
