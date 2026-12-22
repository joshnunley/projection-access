import Ceiling
import Quantile

/-! An explicit displacement for the lower bound on the restricted score. The seed picks one of
`k` groups. In group `i` the exceptional points are those with a large sum of the first `i`
increments. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Floor

/-- A lower bound on the score from a weight on the underlying space. -/
lemma le_score_joint {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (h0 : 0 < p) {Y : Ω → Fin 1 → ℝ} (hY : Measurable Y) (hi : MemLp Y 2 P) {W : Ω → ℝ}
    (hW : Measurable W) (h : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (hp : ∫ x, W x ∂P = p) {b : ℝ}
    (hb : √p * b ≤ ∫ x, Y x 0 * W x ∂P) : b ≤ score p (P.map Y) := by
  have hY0 : MemLp (fun x => Y x 0) 2 P := (memLp_pi_iff.1 hi) 0
  have h1 := joint_weight hY (hY0.integrable (by norm_num)) hW h hp h0
  have h2 : ∫ x, Y x 0 * W x ∂P ≤ ∫ x, |Y x 0| * W x ∂P := by
    have h3 := Timing.weight_memLp (P := P) hW h
    exact integral_mono (Timing.int_mul hY0 h3) (Timing.int_mul (Timing.mem_abs hY0) h3) fun x =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (h x).1
  exact le_of_mul_le_mul_left (hb.trans (h2.trans h1)) (Real.sqrt_pos.2 h0)

lemma seed_volume {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume : Measure unitInterval) {x | a ≤ x.1 ∧ x.1 < b} = ENNReal.ofReal (b - a) := by
  rw [unitInterval.volume_apply]
  have h : Subtype.val '' {x : unitInterval | a ≤ x.1 ∧ x.1 < b} = Set.Ico a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      exact ⟨⟨y, ha.trans hy.1, hy.2.le.trans hb⟩, hy, rfl⟩
  rw [h, Real.volume_Ico]

/-- The uniform schedule. -/
noncomputable def even (k j : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := ((j : ℝ) / k) • 1

lemma even_apply (k j : ℕ) : even k j 0 0 = (j : ℝ) / k := by simp [even]

lemma even_schedule {k : ℕ} (hk : 0 < k) : Schedule k (even k) where
  zero := by simp [even]
  one := by rw [even, div_self (Nat.cast_pos.2 hk).ne', one_smul]
  mono j _ := by
    rw [even, even, ← sub_smul]
    refine PosSemidef.one.smul ?_
    rw [← sub_div]
    push_cast
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    rw [add_sub_cancel_left]
    positivity

section groups
variable (k : ℕ) (p z : ℝ)

/-- The exceptional points of group `i`. -/
def group (i : ℕ) : Set (Input 1 k) :=
  {x | ((i : ℝ) / k ≤ x.1.1 ∧ x.1.1 < ((i : ℝ) + if i = 0 then p else 1) / k) ∧
    (i = 0 ∨ z * √((i : ℝ) / k) < past i x 0)}

/-- The indicators of the groups in a set. -/
noncomputable def marks (T : Finset ℕ) (x : Input 1 k) : ℝ :=
  ∑ i ∈ T, (group k p z i).indicator (fun _ => (1 : ℝ)) x

variable {k p z}

lemma group_before (i j : ℕ) (hij : i ≤ j) : MeasurableSet[before 1 k j] (group k p z i) := by
  have h1 : Measurable[before 1 k j] fun x : Input 1 k => x.1.1 := by
    have h2 : Measurable[before 1 k j]
        fun p : Input 1 k => (p.1, fun i : {i : Fin k // i.1 < j} => p.2 i) := comap_measurable _
    exact measurable_subtype_coe.comp h2.fst
  have h2 : Measurable[before 1 k j] fun x : Input 1 k => past i x 0 :=
    (measurable_pi_apply 0).comp ((measurable_past i).mono (before_mono 1 k hij) le_rfl)
  refine MeasurableSet.inter (MeasurableSet.inter (measurableSet_le measurable_const h1)
    (measurableSet_lt h1 measurable_const)) ?_
  refine MeasurableSet.union ?_ (measurableSet_lt measurable_const h2)
  exact MeasurableSet.const _

lemma group_meas (i : ℕ) : MeasurableSet (group k p z i) :=
  before_le 1 k i _ (group_before i i le_rfl)

lemma group_disjoint (hk : 0 < k) (hp : p ≤ 1) {i j : ℕ} (hij : i < j) {x : Input 1 k}
    (hi : x ∈ group k p z i) (hj : x ∈ group k p z j) : False := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := hi.1.2
  have h2 := hj.1.1
  have h3 : ((i : ℝ) + if i = 0 then p else 1) / k ≤ (j : ℝ) / k := by
    refine div_le_div_of_nonneg_right ?_ hk0.le
    have h4 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    split_ifs <;> linarith
  linarith

/-- Indicators of disjoint events. -/
lemma marks_cases (hk : 0 < k) (hp : p ≤ 1) (T : Finset ℕ) (x : Input 1 k) :
    marks k p z T x = 0 ∨ marks k p z T x = 1 := by
  by_cases h : ∃ i ∈ T, x ∈ group k p z i
  · obtain ⟨i, hi, hx⟩ := h
    right
    rw [marks, Finset.sum_eq_single_of_mem i hi fun j _ hj => ?_, Set.indicator_of_mem hx]
    refine Set.indicator_of_notMem (fun hx' => ?_) _
    rcases lt_or_gt_of_ne hj with h1 | h1
    · exact group_disjoint hk hp h1 hx' hx
    · exact group_disjoint hk hp h1 hx hx'
  · left
    push Not at h
    exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i hi) _

lemma marks_before {T : Finset ℕ} {j : ℕ} (h : ∀ i ∈ T, i ≤ j) :
    Measurable[before 1 k j] (marks k p z T) :=
  Finset.measurable_sum _ fun i hi => measurable_const.indicator (group_before i j (h i hi))

lemma marks_meas (T : Finset ℕ) : Measurable (marks k p z T) :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator (group_meas i)

lemma marks_memLp (hk : 0 < k) (hp : p ≤ 1) (T : Finset ℕ) (P : Measure (Input 1 k))
    [IsProbabilityMeasure P] : MemLp (marks k p z T) 2 P :=
  Timing.weight_memLp (marks_meas T) fun x => by
    rcases marks_cases (z := z) hk hp T x with h | h <;> rw [h] <;> norm_num

end groups

section means
variable {k : ℕ} {p z : ℝ}

/-- Every group has the same probability. -/
lemma group_prob (hk : 0 < k) (h0 : 0 < p) (hp : p ≤ 1) (hz : Peak.upper z = p) {i : ℕ}
    (hi : i < k) : (inputs k (even k)).real (group k p z i) = p / k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hS := even_schedule hk
  have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  by_cases h : i = 0
  · subst h
    have e : group k p z 0 = {s : unitInterval | 0 ≤ s.1 ∧ s.1 < p / k} ×ˢ Set.univ := by
      ext x; simp [group]
    rw [measureReal_def, e, inputs, Measure.prod_prod, measure_univ, mul_one,
      seed_volume le_rfl ((div_le_one hk0).2 (hp.trans (by linarith))), sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  · let s0 : unitInterval := 0
    let Q : Set (Fin k → Fin 1 → ℝ) := {g | z * √((i : ℝ) / k) < past i ((s0, g) : Input 1 k) 0}
    have e : group k p z i = {s : unitInterval | (i : ℝ) / k ≤ s.1 ∧ s.1 < ((i : ℝ) + 1) / k} ×ˢ Q := by
      ext x
      simp only [group, h, if_false, false_or, Set.mem_prod, Set.mem_ofPred_eq, Q]
      rfl
    have hv : (0 : ℝ) < (i : ℝ) / k := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h)) hk0
    have h1 : (inputs k (even k)).real (Set.univ ×ˢ Q) = p := by
      have h2 := Peak.upper_scaled hv z
      have h3 := gauss_coord (hS.nonneg hi.le) 0
      rw [even_apply] at h3
      rw [← h3, ← past_law hS hi.le, map_measureReal_apply (by fun_prop) measurableSet_Ioi,
        map_measureReal_apply (measurable_partialSum _) (measurableSet_Ioi.preimage (by fun_prop)),
        hz] at h2
      rw [← h2]
      congr 1
      ext x
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_Ioi, Q,
        Set.mem_ofPred_eq]
      rfl
    rw [measureReal_def, inputs, Measure.prod_prod, measure_univ, one_mul] at h1
    rw [measureReal_def, e, inputs, Measure.prod_prod, ENNReal.toReal_mul, h1,
      seed_volume (by positivity) ((div_le_one hk0).2 hik), ← sub_div, add_sub_cancel_left,
      ENNReal.toReal_ofReal (by positivity)]
    ring

lemma marks_mean (hk : 0 < k) (h0 : 0 < p) (hp : p ≤ 1) (hz : Peak.upper z = p) {T : Finset ℕ}
    (hT : ∀ i ∈ T, i < k) :
    ∫ x, marks k p z T x ∂(inputs k (even k)) = T.card * (p / k) := by
  simp only [marks]
  rw [integral_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator (group_meas i)]
  rw [Finset.sum_congr rfl fun i hi => ?_, Finset.sum_const, nsmul_eq_mul]
  rw [integral_indicator (group_meas i), setIntegral_const, smul_eq_mul, mul_one,
    group_prob hk h0 hp hz (hT i hi)]

/-- The mean of the total against the indicator of one group. -/
lemma group_gain (hk : 0 < k) (h0 : 0 < p) (hp : p ≤ 1) (hz : Peak.upper z = p) {i : ℕ}
    (hi : i < k) :
    p / k * (z * √((i : ℝ) / k)) ≤
      ∫ x in group k p z i, (∑ j, x.2 j) 0 ∂(inputs k (even k)) := by
  have hS := even_schedule hk
  have m1 : MemLp (fun x : Input 1 k => past i x 0) 2 (inputs k (even k)) := past_memLp hS hi.le
  have m2 : MemLp (fun x : Input 1 k => rest i x 0) 2 (inputs k (even k)) := by
    have h1 : MemLp (fun y : Fin 1 → ℝ => y 0) 2 ((inputs k (even k)).map (rest i)) := by
      rw [rest_law hS hi.le]
      exact (memLp_pi_iff.1 (gauss_memLp _)) 0
    exact h1.comp_measurePreserving ⟨measurable_partialSum _, rfl⟩
  have e : ∀ x : Input 1 k, (∑ j, x.2 j) 0 = past i x 0 + rest i x 0 := fun x => by
    rw [← past_add_rest i x]; rfl
  simp_rw [e]
  rw [integral_add (m1.integrable (by norm_num)).integrableOn
    (m2.integrable (by norm_num)).integrableOn]
  have h1 := rest_factor hS hi.le (f := fun y => y 0) (by fun_prop)
    (group_before (p := p) (z := z) i i le_rfl)
  have h2 : ∫ y, y 0 ∂(gauss (1 - even k i)) = 0 := by
    have h3 := gauss_coord (hS.le_one hi.le) 0
    have h4 : ∫ t, t ∂((gauss (1 - even k i)).map fun x => x 0) = ∫ y, y 0 ∂(gauss (1 - even k i)) :=
      integral_map (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id
    rw [← h4, h3, integral_id_gaussianReal]
  rw [h1, h2, mul_zero, add_zero, ← group_prob hk h0 hp hz hi, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
    (m1.integrable (by norm_num)).integrableOn (group_meas i) fun x hx => ?_
  rcases hx.2 with h3 | h3
  · subst h3
    simp [past, partialSum]
  · exact h3.le

/-- The displacement that marks the exceptional points of all groups. -/
noncomputable def shift (k : ℕ) (p z : ℝ) (x : Input 1 k) : Fin 1 → ℝ :=
  fun _ => (√p)⁻¹ * marks k p z (Finset.range k) x

lemma marks_sq (hk : 0 < k) (hp : p ≤ 1) (T : Finset ℕ) (x : Input 1 k) :
    marks k p z T x ^ 2 = marks k p z T x := by
  rcases marks_cases (z := z) hk hp T x with h | h <;> rw [h] <;> norm_num

lemma shift_delayed (hk : 0 < k) (h0 : 0 < p) (hp : p ≤ 1) (hz : Peak.upper z = p) :
    Delayed k (even k) 1 (shift k p z) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hv : (√p)⁻¹ ^ 2 * p = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have mem : ∀ T : Finset ℕ, MemLp (fun (x : Input 1 k) (_ : Fin 1) => (√p)⁻¹ * marks k p z T x) 2
      (inputs k (even k)) := fun T =>
    memLp_pi_iff.2 fun _ => (marks_memLp hk hp T _).const_mul _
  have sqr : ∀ T : Finset ℕ, (∀ i ∈ T, i < k) → ∀ c : ℝ,
      ∫ x, (c * ((√p)⁻¹ * marks k p z T x)) ^ 2 ∂(inputs k (even k)) = c ^ 2 * (T.card / k) := by
    intro T hT c
    have e : ∀ x : Input 1 k, (c * ((√p)⁻¹ * marks k p z T x)) ^ 2 =
        c ^ 2 * (√p)⁻¹ ^ 2 * marks k p z T x := fun x => by
      rw [mul_pow, mul_pow, marks_sq hk hp]; ring
    simp_rw [e]
    rw [integral_const_mul, marks_mean hk h0 hp hz hT]
    linear_combination (c ^ 2 * (T.card / k)) * hv
  have one : ∀ (a v : Fin 1 → ℝ), a ⬝ᵥ v = a 0 * v 0 := fun a v => by simp [dotProduct]
  refine ⟨measurable_pi_iff.2 fun _ => (marks_meas _).const_mul _, mem _, fun a => ?_,
    fun j hj a => ?_⟩
  · simp_rw [one, shift]
    rw [sqr _ (fun i hi => Finset.mem_range.1 hi), Finset.card_range, div_self hk0.ne']
    simp [sq]
  · have h1 : Measurable[before 1 k j] (marks k p z (Finset.range (j + 1))) :=
      marks_before fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h2 : Measurable[before 1 k j] fun (x : Input 1 k) (_ : Fin 1) =>
        (√p)⁻¹ * marks k p z (Finset.range (j + 1)) x :=
      @measurable_pi_lambda _ _ _ (before 1 k j) _ _ fun _ => h1.const_mul _
    refine delay_of_predictor (before_le 1 k j) (mem _) (mem (Finset.range (j + 1)))
      h2.stronglyMeasurable a ?_
    have e : ∀ x : Input 1 k, a ⬝ᵥ ((fun _ => (√p)⁻¹ * marks k p z (Finset.range k) x) -
        fun _ => (√p)⁻¹ * marks k p z (Finset.range (j + 1)) x) =
        a 0 * ((√p)⁻¹ * marks k p z (Finset.Ico (j + 1) k) x) := fun x => by
      rw [one, Pi.sub_apply, ← mul_sub]
      congr 2
      simp only [marks]
      rw [Finset.sum_Ico_eq_sub _ (show j + 1 ≤ k by omega)]
    simp_rw [e]
    rw [sqr _ (fun i hi => (Finset.mem_Ico.1 hi).2), Nat.card_Ico, Nat.cast_sub (by omega), one]
    refine le_of_eq ?_
    have e2 : ((1 - even k (j + 1)) *ᵥ a) 0 = (1 - ((j + 1 : ℕ) : ℝ) / k) * a 0 := by
      simp [mulVec, dotProduct, even]
    rw [e2]
    field_simp

/-- **Lower bound for the restricted score.** -/
theorem shift_score {u : ℝ} (hk : 0 < k) (h0 : 0 < p) (hp : p ≤ 1) (hz0 : 0 ≤ z)
    (hz : Peak.upper z = p) :
    u + √p * (z * (2 / 3 - 1 / k)) ≤ score p (outputLaw k (even k) u (shift k p z)) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hv0 : 0 < √p := Real.sqrt_pos.2 h0
  have hv2 : √p * √p = p := Real.mul_self_sqrt h0.le
  have hS := even_schedule hk
  have hD := shift_delayed hk h0 hp hz
  have mZ : MemLp (fun x : Input 1 k => ∑ j, x.2 j) 2 (inputs k (even k)) := by
    have h1 := gauss_memLp (1 : Matrix (Fin 1) (Fin 1) ℝ)
    rw [← sum_inputs hS] at h1
    have h2 : Measurable fun x : Input 1 k => ∑ j, x.2 j := by fun_prop
    exact h1.comp_measurePreserving ⟨h2, rfl⟩
  have mZ0 : MemLp (fun x : Input 1 k => (∑ j, x.2 j) 0) 2 (inputs k (even k)) :=
    (memLp_pi_iff.1 mZ) 0
  have mm := marks_memLp (z := z) hk hp (Finset.range k) (inputs k (even k))
  have mY : Measurable fun x : Input 1 k => ∑ j, x.2 j + u • shift k p z x := by
    have := hD.meas
    fun_prop
  refine le_score_joint h0 mY (mZ.add (hD.sq.const_smul u))
    (marks_meas (p := p) (z := z) (Finset.range k)) (fun x => ?_) ?_ ?_
  · rcases marks_cases (z := z) hk hp (Finset.range k) x with h | h <;> rw [h] <;> norm_num
  · rw [marks_mean hk h0 hp hz fun i hi => Finset.mem_range.1 hi, Finset.card_range]
    field_simp
  · have e : ∀ x : Input 1 k, (∑ j, x.2 j + u • shift k p z x) 0 * marks k p z (Finset.range k) x =
        (∑ j, x.2 j) 0 * marks k p z (Finset.range k) x +
          u * (√p)⁻¹ * marks k p z (Finset.range k) x := fun x => by
      have h1 := marks_sq (z := z) hk hp (Finset.range k) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
      linear_combination u * (√p)⁻¹ * h1
    simp_rw [e]
    rw [integral_add (Timing.int_mul mZ0 mm) ((mm.integrable (by norm_num)).const_mul _),
      integral_const_mul, marks_mean hk h0 hp hz fun i hi => Finset.mem_range.1 hi,
      Finset.card_range]
    have h1 : ∑ i ∈ Finset.range k, p / k * (z * √((i : ℝ) / k)) ≤
        ∫ x, (∑ j, x.2 j) 0 * marks k p z (Finset.range k) x ∂(inputs k (even k)) := by
      have e1 : ∀ x : Input 1 k, (∑ j, x.2 j) 0 * marks k p z (Finset.range k) x =
          ∑ i ∈ Finset.range k, (group k p z i).indicator (fun x => (∑ j, x.2 j) 0) x := fun x => by
        rw [marks, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : x ∈ group k p z i
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
      simp_rw [e1]
      rw [integral_finsetSum _ fun i _ => (mZ0.integrable (by norm_num)).indicator (group_meas i)]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [integral_indicator (group_meas i)]
      exact group_gain hk h0 hp hz (Finset.mem_range.1 hi)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (Peak.le_grid hk) (mul_nonneg h0.le hz0)
    have h3 : u * (√p)⁻¹ * (k * (p / k)) = √p * u := by
      have : k * (p / k) = √p * √p := by rw [hv2]; field_simp
      rw [this]; field_simp
    rw [h3]
    have h4 : p / k * (z * ∑ i ∈ Finset.range k, √((i : ℝ) / k)) =
        p * z * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, √((i : ℝ) / k)) := by ring
    rw [h4] at h1
    have h5 : √p * (u + √p * (z * (2 / 3 - 1 / k))) =
        √p * u + (√p * √p) * z * (2 / 3 - 1 / k) := by ring
    rw [h5, hv2]
    linarith

end means

end Access.Floor

#print axioms Access.Floor.shift_score
