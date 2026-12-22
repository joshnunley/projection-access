import Groups
import Procedure

/-! The upper bounds: whatever a procedure with few products returns, its fitted law is near
the region, except with exponentially small probability. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

section measurability
variable {n r : ℕ}

/-- Moving the rows moves the row law by at most the root mean square distance. -/
lemma W2_rowLaw (Y Y' : Fin n → Fin r → ℝ) (hn : 0 < n) :
    W2 (rowLaw Y) (rowLaw Y') ≤
      ENNReal.ofReal √((n : ℝ)⁻¹ * ∑ i, (Y i - Y' i) ⬝ᵥ (Y i - Y' i)) := by
  have hP := unif_prob hn
  refine W2_map_le (measurable_of_countable _) (measurable_of_countable _)
    (Real.sqrt_nonneg _) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite
    (Eventually.of_forall fun i => dot_nonneg' _), integral_unif, Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => dot_nonneg' _)

lemma measurableSet_far (hn : 0 < n) (L : Set (Measure (Fin r → ℝ))) (ε : ℝ≥0∞) :
    MeasurableSet {Y : Fin n → Fin r → ℝ | ε ≤ distW2 (rowLaw Y) L} := by
  refine IsClosed.measurableSet (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun Y₀ h₀ => ?_))
  have h1 : distW2 (rowLaw Y₀) L < ε := not_le.1 h₀
  obtain ⟨δ, hδ, h2⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h1
  have hc : Continuous fun Y : Fin n → Fin r → ℝ =>
      √((n : ℝ)⁻¹ * ∑ i, (Y i - Y₀ i) ⬝ᵥ (Y i - Y₀ i)) := by unfold dotProduct; fun_prop
  have h3 : ∀ᶠ Y in 𝓝 Y₀, √((n : ℝ)⁻¹ * ∑ i, (Y i - Y₀ i) ⬝ᵥ (Y i - Y₀ i)) < δ := by
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [h3] with Y hY
  have := rowLaw_prob hn Y₀
  refine not_le.2 (lt_of_le_of_lt ((distW2_triangle _ (rowLaw Y₀) L).trans ?_) h2)
  rw [add_comm]
  refine add_le_add le_rfl ((W2_rowLaw Y Y₀ hn).trans ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hY.le

end measurability

lemma outputs_prob {r : ℕ} {u : ℝ} : ∀ ν ∈ outputs r u, IsProbabilityMeasure ν := by
  rintro _ ⟨J, S, D, -, hD, rfl⟩
  have := hD.meas
  unfold outputLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma roundOutputs_prob {r m : ℕ} {u : ℝ} : ∀ ν ∈ roundOutputs r m u, IsProbabilityMeasure ν := by
  rintro _ ⟨S, D, -, hD, rfl⟩
  have := hD.meas
  unfold outputLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- A law near some member is near the closure. -/
lemma far_of_near {r : ℕ} {L : Set (Measure (Fin r → ℝ))} (hL : ∀ ν ∈ L, IsProbabilityMeasure ν)
    {μ : Measure (Fin r → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ ν ∈ L, W2 μ ν ≤ ENNReal.ofReal (ε / 2)) :
    ¬ENNReal.ofReal ε ≤ distW2 μ (closureW2 L) := by
  obtain ⟨ν, h1, h2⟩ := h
  refine not_le.2 (lt_of_le_of_lt ((distW2_le (subset_closureW2 hL h1)).trans h2) ?_)
  exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

namespace Procedure

variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ} (P : Procedure Ω n d w r)

/-- The fitted law after `m` rounds. -/
noncomputable def fitted (m : ℕ) (x : Ω × Matrix (Fin n) (Fin d) ℝ) : Measure (Fin r → ℝ) :=
  rowLaw (x.2 * P.output m x.1 x.2)

lemma measurableSet_fitted (hn : 0 < n) (m : ℕ) (L : Set (Measure (Fin r → ℝ))) (ε : ℝ≥0∞) :
    MeasurableSet {x | ε ≤ distW2 (P.fitted m x) L} := by
  have h1 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => x.2 * P.output m x.1 x.2 :=
    measurable_mmul measurable_snd (P.measurable_output m measurable_fst measurable_snd)
  exact h1 (measurableSet_far hn L ε)

/-- Coefficients of the returned frame in the right directions of the transcript. -/
noncomputable def coeff (m : ℕ) (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : ℕ) :
    Fin r → ℝ :=
  (P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2)ᵀ *ᵥ rgt (P.machine m ω) ξ k

lemma coeff_gram (m : ℕ) (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) :
    ∑ k ∈ Finset.range (P.total m), vecMulVec (P.coeff m ω ξ k) (P.coeff m ω ξ k) = 1 := by
  set Q := P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 with hQ
  have h1 : ∀ k, vecMulVec (P.coeff m ω ξ k) (P.coeff m ω ξ k) =
      Qᵀ * vecMulVec (rgt (P.machine m ω) ξ k) (rgt (P.machine m ω) ξ k) * Q := by
    intro k
    rw [mul_vecMulVec, vecMulVec_mul, coeff, ← hQ, ← vecMul_transpose Qᵀ, transpose_transpose]
  simp only [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sim_C, Matrix.mul_assoc]
  have h2 : (sim (P.machine m ω) ξ (P.total m)).2.1 * Q = Q := by
    ext a i
    exact congrFun (P.frame_known m ω ξ i) a
  rw [h2]
  exact P.orth _

lemma coeff_unit (m : ℕ) (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : ℕ) :
    (rgt (P.machine m ω) ξ k ⬝ᵥ rgt (P.machine m ω) ξ k) • P.coeff m ω ξ k = P.coeff m ω ξ k := by
  rw [coeff, ← mulVec_smul, (rgt_unit _ ξ k).smul_self]

lemma output_rows (m : ℕ) (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    ((sim (P.machine m ω) ξ (P.total m)).2.2 *
      P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2) i =
      ∑ k ∈ Finset.range (P.total m), img (P.machine m ω) ξ k i • P.coeff m ω ξ k := by
  set Q := P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2 with hQ
  rw [sim_K, Matrix.sum_mul]
  funext l
  rw [Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vecMulVec_mul, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, coeff, ← hQ, mulVec_transpose]

/-- For a fixed seed the fitted law is far from the region only when the transcript is not
good. -/
lemma far_le (hn : 0 < n) (m : ℕ) (ω : Ω) {L : Set (Measure (Fin r → ℝ))} {ε : ℝ≥0∞} {τ : ℝ}
    (h : ∀ ξ, Good (P.machine m ω) (P.total m) τ ξ →
      ¬ε ≤ distW2 (rowLaw ((sim (P.machine m ω) ξ (P.total m)).2.2 *
        P.output m ω (sim (P.machine m ω) ξ (P.total m)).2.2)) L) :
    gmat (Fin n) (Fin d) {X | ε ≤ distW2 (P.fitted m (ω, X)) L} ≤
      noise (Fin n) (Fin d) {ξ | ¬Good (P.machine m ω) (P.total m) τ ξ} := by
  set q := P.machine m ω with hq
  set N := P.total m with hN
  have hE : MeasurableSet {X | ε ≤ distW2 (P.fitted m (ω, X)) L} :=
    measurable_prodMk_left (P.measurableSet_fitted hn m L ε)
  have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' {X | ε ≤ distW2 (P.fitted m (ω, X)) L}))
    (run_joint q N)
  rw [Measure.map_apply (by fun_prop) (measurable_snd hE),
    Measure.map_apply (by fun_prop) (measurable_snd hE)] at h1
  refine (le_of_eq h1).trans ?_
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d)))
        ({ξ | ¬Good q N τ ξ} ×ˢ Set.univ) := by
        refine measure_mono fun p hp => ⟨fun hG => ?_, Set.mem_univ _⟩
        refine h p.1 hG ?_
        have h2 : ε ≤ distW2 (P.fitted m (ω, fill (sim q p.1 N) p.2)) L := hp
        rwa [fitted, P.output_fill m ω p.1 p.2] at h2
    _ = _ := by rw [Measure.prod_prod, measure_univ, mul_one]

/-- Independent seeds may be averaged. -/
lemma far_seed (hn : 0 < n) (m : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Set (Measure (Fin r → ℝ))} {ε a : ℝ≥0∞}
    (h : ∀ ω, gmat (Fin n) (Fin d) {X | ε ≤ distW2 (P.fitted m (ω, X)) L} ≤ a) :
    (μ.prod (gmat (Fin n) (Fin d))) {x | ε ≤ distW2 (P.fitted m x) L} ≤ a := by
  rw [Measure.prod_apply (P.measurableSet_fitted hn m L ε)]
  refine (lintegral_mono fun ω => h ω).trans ?_
  simp

end Procedure

lemma ratio_bound {n d : ℕ} (hn : 0 < n) {u κ : ℝ} (hκ : κ ≤ 1) (hu : |√(d / n) - u| ≤ κ) :
    (d : ℝ) ≤ max 1 ((|u| + 1) ^ 2) * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(d / n : ℝ) ≤ |u| + 1 := by
    have := (abs_le.1 hu).2
    linarith [le_abs_self u]
  have h2 : (d / n : ℝ) ≤ (|u| + 1) ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d / n)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [div_le_iff₀ hn'] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le)

/-- **Upper bound of Theorem 2.** For a fixed number of rounds and a width that is a small
fraction of the number of columns, the fitted law is within `ε` of the region for `m` rounds,
except with exponentially small probability, for every measurable procedure and every seed. -/
theorem rounds_upper (r m : ℕ) (hm : 1 ≤ m) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d w : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ κ → (w : ℝ) ≤ κ * d →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (P : Procedure Ω n d w r),
        (μ.prod (gmat (Fin n) (Fin d)))
          {x | ENNReal.ofReal ε ≤ distW2 (P.fitted m x) (roundRegion r m u)} ≤
            ENNReal.ofReal (Real.exp (-(κ * d))) := by
  obtain ⟨τ, h0, h1, hnear⟩ := rounds_near r m hm u (half_pos hε)
  obtain ⟨κ₀, k0, D, hgood⟩ := good_event h0 (by linarith) (le_max_left 1 ((|u| + 1) ^ 2))
  refine ⟨min τ (κ₀ / (4 * (m + 1))), by positivity,
    max D ⌈2 * ((m : ℝ) + 1) * r / κ₀⌉₊, fun n d w hn hd hu hw Ω _ μ _ P => ?_⟩
  set κ := min τ (κ₀ / (4 * (m + 1))) with hκ
  have e1 : κ ≤ τ := min_le_left _ _
  have e2 : κ * (4 * (m + 1)) ≤ κ₀ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have e0 : 0 < κ := by positivity
  have e3 : κ ≤ κ₀ := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hd1 : D ≤ d := (le_max_left _ _).trans hd
  have hd2 : 2 * ((m : ℝ) + 1) * r ≤ κ₀ * d := by
    have h2 : 2 * ((m : ℝ) + 1) * r / κ₀ ≤ d :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hd)
    rwa [div_le_iff₀ k0, mul_comm (d : ℝ)] at h2
  have hN : ((P.total m : ℕ) : ℝ) ≤ κ₀ * d := by
    have h2 : ((P.total m : ℕ) : ℝ) = (m + 1) * (2 * w + r) := by
      simp [Procedure.total, Procedure.width]
    have h3 : ((m : ℝ) + 1) * (4 * w) ≤ κ₀ * d := by
      calc ((m : ℝ) + 1) * (4 * w) ≤ (m + 1) * (4 * (κ * d)) := by gcongr
        _ = κ * (4 * (m + 1)) * d := by ring
        _ ≤ _ := by gcongr
    rw [h2]
    linarith
  refine P.far_seed hn m μ fun ω => ?_
  refine (P.far_le hn m ω (τ := τ) fun ξ hG => ?_).trans
    ((hgood n d (P.total m) hd1 (ratio_bound hn (by linarith) hu) hN _).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr)))))
  exact far_of_near roundOutputs_prob hε (hnear n d P.width _ ξ (P.coeff m ω ξ) _ hn hG
    (hu.trans e1) (fun j hj => P.known_block m ω hj) (fun k hk => P.lft_first m ω ξ hk)
    (P.coeff_gram m ω ξ) (fun k _ => P.coeff_unit m ω ξ k) (P.output_rows m ω ξ))

/-- **Upper bound of Theorem 1 for products.** For any number of rounds, if the total number
of requested columns is a small fraction of the number of columns, the fitted law is within
`ε` of the region, except with exponentially small probability. -/
theorem products_upper (r : ℕ) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d w m : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ κ →
      ((m : ℝ) + 1) * (w + 1) ≤ κ * d →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (P : Procedure Ω n d w r),
        (μ.prod (gmat (Fin n) (Fin d)))
          {x | ENNReal.ofReal ε ≤ distW2 (P.fitted m x) (region r u)} ≤
            ENNReal.ofReal (Real.exp (-(κ * d))) := by
  obtain ⟨τ, h0, h1, hnear⟩ := products_near r u (half_pos hε)
  obtain ⟨κ₀, k0, D, hgood⟩ := good_event h0 (by linarith) (le_max_left 1 ((|u| + 1) ^ 2))
  refine ⟨min τ (κ₀ / (r + 2)), by positivity, D, fun n d w m hn hd hu hw Ω _ μ _ P => ?_⟩
  set κ := min τ (κ₀ / (r + 2)) with hκ
  have e1 : κ ≤ τ := min_le_left _ _
  have e2 : κ * (r + 2) ≤ κ₀ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have e0 : 0 < κ := by positivity
  have e3 : κ ≤ κ₀ := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hN : ((P.total m : ℕ) : ℝ) ≤ κ₀ * d := by
    have h2 : ((P.total m : ℕ) : ℝ) = (m + 1) * (2 * w + r) := by
      simp [Procedure.total, Procedure.width]
    have h3 : (2 * w + r : ℝ) ≤ (r + 2) * (w + 1) := by
      have : (0 : ℝ) ≤ r * w := by positivity
      nlinarith
    rw [h2]
    calc ((m : ℝ) + 1) * (2 * w + r) ≤ (m + 1) * ((r + 2) * (w + 1)) := by gcongr
      _ = (r + 2) * ((m + 1) * (w + 1)) := by ring
      _ ≤ (r + 2) * (κ * d) := by gcongr
      _ = κ * (r + 2) * d := by ring
      _ ≤ _ := by gcongr
  refine P.far_seed hn m μ fun ω => ?_
  refine (P.far_le hn m ω (τ := τ) fun ξ hG => ?_).trans
    ((hgood n d (P.total m) hd (ratio_bound hn (by linarith) hu) hN _).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr)))))
  exact far_of_near outputs_prob hε (hnear n d (P.total m) _ ξ (P.coeff m ω ξ) _ hn hG
    (hu.trans e1) (P.coeff_gram m ω ξ) (fun k _ => P.coeff_unit m ω ξ k) (P.output_rows m ω ξ))

end Access

#print axioms Access.rounds_upper
#print axioms Access.products_upper
