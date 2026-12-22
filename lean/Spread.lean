import Typical
import Net
import Reveal
import Tail

/-! A Gaussian matrix stretches vectors by at most a constant times `√n`, with probability tending
to one. -/

-- The tail bounds are copied from the empty-bands companion, commit b8ae4b0, lean/TameEvent.lean.

open MeasureTheory ProbabilityTheory Filter Topology Matrix Module
open scoped ENNReal

namespace Access.Near
open Access.Exposure Simulate

noncomputable section

variable {n d : ℕ}

lemma dot_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp only [dotProduct, sq]

lemma dot_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dot_sq]; positivity

/-- The image of a unit vector is a standard normal vector. -/
lemma right_law (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1) :
    (gmat (Fin n) (Fin d)).map (fun X => X *ᵥ v) = gv (Fin n) := by
  have h := congrArg (Measure.map Prod.fst) (reveal_right (ι := Fin n) v hv)
  rw [Measure.map_map measurable_fst (by unfold dotProduct; fun_prop),
    Measure.map_map measurable_fst (by unfold dotProduct; fun_prop)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact Measure.fst_prod

/-- Normalize a nonzero vector. -/
lemma unit_dot {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) :
    ((√(v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((√(v ⬝ᵥ v))⁻¹ • v) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']

lemma scale_dot {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) {v : k → ℝ}
    (hv : 0 < v ⬝ᵥ v) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (v ⬝ᵥ v) *
      ((M *ᵥ ((√(v ⬝ᵥ v))⁻¹ • v)) ⬝ᵥ (M *ᵥ ((√(v ⬝ᵥ v))⁻¹ • v))) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc (√(v ⬝ᵥ v))⁻¹, ← mul_inv, Real.mul_self_sqrt hv.le, ← mul_assoc,
    mul_inv_cancel₀ hv.ne', one_mul]

lemma right_tail (hn : 0 < n) {v : Fin d → ℝ} (hv : v ⬝ᵥ v ≤ 1) {s : ℝ} (hs : 1 < s) :
    gmat (Fin n) (Fin d) {X | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} ≤
      ENNReal.ofReal (Real.exp (-(n * rate s))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (dot_nonneg v).eq_or_lt with h0 | h0
  · have h1 : v = 0 := dotProduct_self_eq_zero.1 h0.symm
    have h2 : {X : Matrix (Fin n) (Fin d) ℝ | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} = ∅ := by
      ext X
      simp only [h1, mulVec_zero, dotProduct_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      positivity
    rw [h2, measure_empty]; exact zero_le
  · set w := (√(v ⬝ᵥ v))⁻¹ • v with hw
    have h1 : {X : Matrix (Fin n) (Fin d) ℝ | s * n ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v)} ⊆
        (fun X => X *ᵥ w) ⁻¹' {z | s * Fintype.card (Fin n) ≤ z ⬝ᵥ z} := by
      intro X hX
      rw [Set.mem_ofPred_eq, scale_dot X h0] at hX
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin]
      exact hX.trans (mul_le_of_le_one_left (dot_nonneg _) hv)
    have hm : MeasurableSet {z : Fin n → ℝ | s * Fintype.card (Fin n) ≤ z ⬝ᵥ z} :=
      measurableSet_le measurable_const (by unfold dotProduct; fun_prop)
    refine (measure_mono h1).trans ?_
    rw [← Measure.map_apply (by fun_prop) hm, right_law w (unit_dot h0), ← ofReal_measureReal]
    have := chi_upper (ι := Fin n) hs
    rw [Fintype.card_fin] at this ⊢
    exact ENNReal.ofReal_le_ofReal this

/-- The matrix as an operator on Euclidean space. -/
def oper (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (X *ᵥ v.ofLp)
      map_add' := fun v w => by rw [WithLp.ofLp_add, mulVec_add]; rfl
      map_smul' := fun c v => by rw [WithLp.ofLp_smul, mulVec_smul]; rfl }

lemma oper_sq (X : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖oper X v‖ ^ 2 = (X *ᵥ v.ofLp) ⬝ᵥ (X *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, dot_sq]; rfl

lemma dot_norm (v : EuclideanSpace ℝ (Fin d)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, dot_sq]

/-- The probability of a large operator norm. -/
lemma oper_tail (hn : 0 < n) {s : ℝ} (hs : 1 < s) :
    gmat (Fin n) (Fin d) {X | 2 * √(s * n) < ‖oper X‖} ≤
      ENNReal.ofReal (5 ^ d * Real.exp (-(n * rate s))) := by
  obtain ⟨F, h1, h2, h3⟩ := exists_net (EuclideanSpace ℝ (Fin d)) zero_le_one
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h4 : {X : Matrix (Fin n) (Fin d) ℝ | 2 * √(s * n) < ‖oper X‖} ⊆
      ⋃ v ∈ F, {X | s * n ≤ (X *ᵥ v.ofLp) ⬝ᵥ (X *ᵥ v.ofLp)} := by
    intro X hX
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have h5 := opNorm_net (oper X) (s := F) (θ := 1 / 2) (M := √(s * n)) (by norm_num)
      (by norm_num) (Real.sqrt_nonneg _) h3 fun v hv => Real.le_sqrt_of_sq_le (by
        rw [oper_sq]; exact (hno v hv).le)
    rw [Set.mem_ofPred_eq] at hX
    rw [show √(s * n) / (1 - 1 / 2) = 2 * √(s * n) by ring] at h5
    linarith
  refine (measure_mono h4).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun v hv => right_tail hn (v := v.ofLp) (by
    rw [dot_norm]; exact pow_le_one₀ (norm_nonneg _) (h1 v hv)) hs).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h2.trans (le_of_eq ?_))
    (Real.exp_pos _).le)
  rw [finrank_euclideanSpace_fin]; norm_num

/-- **The operator norm of a Gaussian matrix.** -/
theorem big_event {n d : ℕ → ℕ} {u : ℝ} (h : Growing n d u) (hu : 0 < u) : ∃ L > 0,
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (u + 1) ^ 2 * Real.log 5 + 1 := ⟨_, rfl⟩
  have l5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have K1 : 1 ≤ K := by
    have := mul_nonneg (sq_nonneg (u + 1)) l5.le
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 4 * K + 4 := ⟨_, rfl⟩
  have s1 : 1 < s := by linarith
  have s0 : 0 < s := by linarith
  have srate : K ≤ rate s := by
    have h1 : Real.log s ≤ s / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 s0)
      rw [Real.log_sqrt s0.le] at h2
      nlinarith [sq_nonneg (√s - 2), Real.sq_sqrt s0.le]
    unfold rate
    linarith
  refine ⟨2 * √s, by positivity, ?_⟩
  have hlim : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(n k : ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (rows_tendsto h hu))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.ratio.eventually (ge_mem_nhds (lt_add_one u))] with k hk
  have hn : 0 < n k := h.pos k
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  have dn : (d k : ℝ) ≤ (u + 1) ^ 2 * n k := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
    rwa [Real.sq_sqrt (by positivity), div_le_iff₀ hn'] at h1
  have sub : {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | ¬ Big (2 * √s * √(n k)) X} ⊆
      {X | 2 * √(s * n k) < ‖oper X‖} := by
    intro X hX
    rw [Set.mem_ofPred_eq] at hX ⊢
    by_contra hno
    rw [not_lt, Real.sqrt_mul s0.le, ← mul_assoc] at hno
    have fwd : ∀ x, nm (X *ᵥ x) ≤ 2 * √s * √(n k) * nm x := fun x =>
      ((oper X).le_opNorm (WithLp.toLp 2 x)).trans
        (mul_le_mul_of_nonneg_right hno (norm_nonneg _))
    refine hX ⟨fwd, fun y => ?_⟩
    rcases (nm_nonneg (Xᵀ *ᵥ y)).eq_or_lt with h2 | h2
    · rw [← h2]; exact mul_nonneg (by positivity) (nm_nonneg y)
    refine le_of_mul_le_mul_right ?_ h2
    calc nm (Xᵀ *ᵥ y) * nm (Xᵀ *ᵥ y) = y ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ y)) := by
          rw [← sq, nm_sq, mulVec_transpose, dotProduct_mulVec]
      _ ≤ nm y * nm (X *ᵥ (Xᵀ *ᵥ y)) := (le_abs_self _).trans (dot_le _ _)
      _ ≤ nm y * (2 * √s * √(n k) * nm (Xᵀ *ᵥ y)) :=
          mul_le_mul_of_nonneg_left (fwd _) (nm_nonneg y)
      _ = _ := by ring
  refine (measure_mono sub).trans ((oper_tail hn s1).trans (ENNReal.ofReal_le_ofReal ?_))
  have e5 : (5 : ℝ) ^ d k = Real.exp (d k * Real.log 5) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e5, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right dn l5.le
  have h2 := mul_le_mul_of_nonneg_left srate hn'.le
  have h3 : (n k : ℝ) * K = (u + 1) ^ 2 * n k * Real.log 5 + n k := by rw [hK]; ring
  linarith

end

end Access.Near

#print axioms Access.Near.big_event
