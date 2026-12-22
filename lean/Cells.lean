import Limit
import Slack
import Triangle
import Mathlib.Algebra.Order.Chebyshev

/-! Finite row laws with small errors in all their tests lie near the region. The amount of
error allowed depends only on the rank, the number of steps, the ratio and the accuracy. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

variable {r : ℕ}

/-- The finite conditions on a row law `κ` of increments and marks, on an output law `ν`, and
on a schedule `S`, with error `τ`. -/
structure Cell (r m : ℕ) (c e u K τ : ℝ) (κ : Measure (Rows r (m + 1)))
    (ν : Measure (Fin r → ℝ)) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) : Prop where
  prob : IsProbabilityMeasure κ
  sched : Schedule (m + 1) S
  sq : MemLp (fun x => x) 2 κ
  bound : ∫ x, ‖x‖ ^ 2 ∂κ ≤ K
  test : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
    θ = 0 ∨ θ = -(Real.pi / 2) → ∑ i, s i ⬝ᵥ s i + v ⬝ᵥ v ≤ τ⁻¹ → ∑ i, t i ⬝ᵥ t i ≤ τ⁻¹ →
    |∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂κ -
      Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) *
        ∫ x, Real.cos (θ + probe j s t x) ∂κ| ≤ τ
  incr : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ incr x) ^ 2 ∂κ ≤ (1 + τ) * (a ⬝ᵥ a)
  disp : ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ disp x) ^ 2 ∂κ ≤ a ⬝ᵥ (1 - c • S 1) *ᵥ a
  late : ∀ i < m, ∀ a : Fin r → ℝ,
    ∫ x, (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂κ ≤
      a ⬝ᵥ (1 - S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
  near : W2 ν (κ.map (out u)) ≤ ENNReal.ofReal (K * √τ)

/-- Quadratic forms of entrywise close matrices are close. -/
lemma quad_close {A B : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ} (h : ∀ i j, |A i j - B i j| ≤ δ)
    (a : Fin r → ℝ) : |a ⬝ᵥ A *ᵥ a - a ⬝ᵥ B *ᵥ a| ≤ r * δ * (a ⬝ᵥ a) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [dotProduct]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h ⟨0, hr⟩ ⟨0, hr⟩)
  have h1 : a ⬝ᵥ A *ᵥ a - a ⬝ᵥ B *ᵥ a = ∑ i, ∑ j, a i * ((A i j - B i j) * a j) := by
    rw [← dotProduct_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply]
  have h2 : (∑ i, |a i|) ^ 2 ≤ r * (a ⬝ᵥ a) := by
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun i => |a i|)
    simpa [dotProduct, sq_abs, sq] using h3
  calc |a ⬝ᵥ A *ᵥ a - a ⬝ᵥ B *ᵥ a| ≤ ∑ i, ∑ j, |a i| * (δ * |a j|) := by
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        gcongr
        exact h i j
    _ = δ * (∑ i, |a i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ δ * (r * (a ⬝ᵥ a)) := mul_le_mul_of_nonneg_left h2 hδ
    _ = _ := by ring

/-- Entries of a matrix between zero and the identity. -/
lemma entry_le {A : Matrix (Fin r) (Fin r) ℝ} (h0 : A.PosSemidef) (h1 : (1 - A).PosSemidef)
    (i j : Fin r) : |A i j| ≤ 1 := by
  have q0 : ∀ a : Fin r → ℝ, 0 ≤ a ⬝ᵥ A *ᵥ a := fun a => by
    simpa using h0.dotProduct_mulVec_nonneg a
  have q1 : ∀ a : Fin r → ℝ, a ⬝ᵥ A *ᵥ a ≤ a ⬝ᵥ a := fun a => by
    have h := h1.dotProduct_mulVec_nonneg a
    rw [sub_mulVec, one_mulVec, dotProduct_sub] at h
    have h' : 0 ≤ a ⬝ᵥ a - a ⬝ᵥ A *ᵥ a := by simpa using h
    linarith
  have hs : A j i = A i j := by simpa using h0.isHermitian.apply i j
  have e1 : ∀ s : ℝ, (Pi.single i 1 + s • Pi.single j 1 : Fin r → ℝ) ⬝ᵥ
      A *ᵥ (Pi.single i 1 + s • Pi.single j 1) = A i i + 2 * s * A i j + s ^ 2 * A j j := by
    intro s
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, single_one_dotProduct, mulVec_single_one, smul_eq_mul, Matrix.col_apply]
    rw [hs]; ring
  have d0 : ∀ k, A k k ≤ 1 := fun k => by
    have h := q1 (Pi.single k 1)
    simpa using h
  have p1 := q0 (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have p2 := q0 (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [e1] at p1 p2
  rw [abs_le]
  constructor <;> linarith [d0 i, d0 j]

lemma Schedule.nonneg {J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (h : Schedule J S) {j : ℕ}
    (hj : j ≤ J) : (S j).PosSemidef := by
  induction j with
  | zero => rw [h.zero]; exact PosSemidef.zero
  | succ j ih =>
    have h1 := (ih (by omega)).add (h.mono j (by omega))
    simpa using h1

lemma Schedule.le_one {J : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (h : Schedule J S) {j : ℕ}
    (hj : j ≤ J) : (1 - S j).PosSemidef := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have : ∀ i ≤ k, (S (j + i) - S j).PosSemidef := by
    intro i
    induction i with
    | zero => intro _; simpa using PosSemidef.zero
    | succ i ih =>
      intro hi
      have h1 := (ih (by omega)).add (h.mono (j + i) (by omega))
      have e : S (j + i) - S j + (S (j + i + 1) - S (j + i)) = S (j + (i + 1)) - S j := by
        rw [← add_assoc]; abel
      rwa [e] at h1
  rw [← h.one]
  exact this k le_rfl

/-- Schedules have limits along ultrafilters. -/
lemma schedule_limit {α : Type*} (l : Ultrafilter α) {J : ℕ}
    {T : α → ℕ → Matrix (Fin r) (Fin r) ℝ} (hT : ∀ k, Schedule J (T k)) :
    ∃ S, Schedule J S ∧ ∀ j ≤ J, ∀ a b, Tendsto (fun k => T k j a b) l (𝓝 (S j a b)) := by
  have h1 : ∀ (j : ℕ) (a b : Fin r), ∃ x : ℝ, j ≤ J → Tendsto (fun k => T k j a b) l (𝓝 x) := by
    intro j a b
    by_cases hj : j ≤ J
    · obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (l.map fun k => T k j a b) (by
          rw [le_principal_iff]
          exact mem_map.2 (Eventually.of_forall fun k => abs_le.1
            (entry_le ((hT k).nonneg hj) ((hT k).le_one hj) a b)))
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose S hS using h1
  refine ⟨fun j => Matrix.of (S j), ⟨?_, ?_, fun j hj => ?_⟩, fun j hj a b => hS j a b hj⟩
  · ext a b
    refine tendsto_nhds_unique (hS 0 a b (Nat.zero_le _)) ?_
    simp only [(hT _).zero]
    exact tendsto_const_nhds
  · ext a b
    refine tendsto_nhds_unique (hS J a b le_rfl) ?_
    simp only [(hT _).one]
    exact tendsto_const_nhds
  · have t1 : ∀ a b, Tendsto (fun k => (T k (j + 1) - T k j) a b) l
        (𝓝 ((Matrix.of (S (j + 1)) - Matrix.of (S j)) a b)) := fun a b =>
      (hS (j + 1) a b (by omega)).sub (hS j a b (by omega))
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · ext a b
      refine tendsto_nhds_unique (t1 b a) ?_
      have h2 : ∀ k, (T k (j + 1) - T k j) b a = (T k (j + 1) - T k j) a b := fun k => by
        simpa using ((hT k).mono j hj).isHermitian.apply a b
      simp only [h2]
      exact t1 a b
    · have t2 : Tendsto (fun k => star a ⬝ᵥ (T k (j + 1) - T k j) *ᵥ a) l
          (𝓝 (star a ⬝ᵥ (Matrix.of (S (j + 1)) - Matrix.of (S j)) *ᵥ a)) := by
        simp only [dotProduct, mulVec]
        exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun k _ =>
          (t1 i k).mul_const _).const_mul _
      exact ge_of_tendsto' t2 fun k => ((hT k).mono j hj).dotProduct_mulVec_nonneg a

/-- Finite row laws with small errors have outputs near the region. -/
theorem cells_near (r : ℕ) (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ e > 0, ∀ (m : ℕ) (c K : ℝ), 0 ≤ c →
    (m = 0 → c = 0) → ∃ τ₀ > 0, ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ κ ν S, Cell r m c e u K τ κ ν S →
      ∃ S' D, Schedule (m + 1) S' ∧ Delayed (m + 1) S' (1 - c • S' 1) D ∧
        W2 ν (outputLaw (m + 1) S' u D) ≤ ENNReal.ofReal ε := by
  -- room for the correction of the bounds
  set P : ℝ := r * (6 + 8 * u ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨η, h0, h1, h2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ √(η * P) ≤ ε / 3 := by
    refine ⟨min (1 / 2) ((ε / 3) ^ 2 / (P + 1)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    rw [Real.sqrt_le_left (by positivity)]
    calc min (1 / 2) ((ε / 3) ^ 2 / (P + 1)) * P ≤ (ε / 3) ^ 2 / (P + 1) * (P + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = (ε / 3) ^ 2 := by field_simp
  refine ⟨η / 2, by positivity, fun m c K hc0 hmc => ?_⟩
  by_contra hcon
  push Not at hcon
  have hτ : ∀ t : ℕ, (0 : ℝ) < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose τ hτ0 hτ1 κ ν T hT hbad using fun t : ℕ => hcon (1 / ((t : ℝ) + 1)) (hτ t)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hτl : Tendsto τ l (𝓝 0) :=
    (squeeze_zero (fun t => (hτ0 t).le) hτ1 tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hl
  have hτi : Tendsto (fun t => (τ t)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hτl, Eventually.of_forall fun t => hτ0 t⟩)
  obtain ⟨S, hS, hTS⟩ := schedule_limit l fun t => (hT t).sched
  have hκP : ∀ t, IsProbabilityMeasure (κ t) := fun t => (hT t).prob
  -- uniform convergence of the quadratic forms
  have hquad : ∀ j ≤ m + 1, ∀ δ > 0, ∀ᶠ t in l, ∀ a : Fin r → ℝ,
      |a ⬝ᵥ T t j *ᵥ a - a ⬝ᵥ S j *ᵥ a| ≤ δ * (a ⬝ᵥ a) := by
    intro j hj δ hδ
    have h3 : ∀ᶠ t in l, ∀ i k, |T t j i k - S j i k| ≤ δ / (r + 1) := by
      refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
      have h4 := Metric.tendsto_nhds.1 (hTS j hj i k) (δ / (r + 1)) (by positivity)
      filter_upwards [h4] with t ht
      rw [Real.dist_eq] at ht
      exact ht.le
    filter_upwards [h3] with t ht a
    refine (quad_close ht a).trans ?_
    have h5 : (r : ℝ) * (δ / (r + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_right h5 (dot_nonneg' a)
  have hsub : ∀ (A : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ),
      a ⬝ᵥ (1 - A) *ᵥ a = a ⬝ᵥ a - a ⬝ᵥ A *ᵥ a := fun A a => by
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
  have hlim := limit_loose hS (c := c) (e := η) u hc0 h0 l κ (fun t => (hT t).sq)
    (fun t => (hT t).bound) ?_ ?_ ?_ ?_ (δ := ε / 3) (by positivity)
  · have hnear : ∀ᶠ t in l, K * √(τ t) ≤ ε / 3 := by
      have h3 : Tendsto (fun t => K * √(τ t)) l (𝓝 (K * √0)) :=
        ((Real.continuous_sqrt.tendsto 0).comp hτl).const_mul K
      rw [Real.sqrt_zero, mul_zero] at h3
      exact h3.eventually_le_const (by positivity)
    obtain ⟨t, ⟨D, hD, hW⟩, hn⟩ := (hlim.and hnear).exists
    obtain ⟨S', D', q1, q2, q3⟩ := tighten hS hc0 hmc h0 h1 h0.le le_rfl (u := u) hD
    refine absurd ?_ (not_le.2 (hbad t S' D' q1 q2))
    have o1 : IsProbabilityMeasure ((κ t).map (out u)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have hDm : Measurable D := hD.meas.mono (before_le _ _ _) le_rfl
    have o2 : IsProbabilityMeasure (outputLaw (m + 1) S u D) := by
      unfold outputLaw
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    refine (W2_triangle _ ((κ t).map (out u)) _).trans ?_
    refine (add_le_add (hT t).near ((W2_triangle _ (outputLaw (m + 1) S u D) _).trans
      (add_le_add hW q3))).trans ?_
    have e1 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 3) +
        (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [e1]
    exact add_le_add (ENNReal.ofReal_le_ofReal hn)
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2))
  · -- the tests
    intro j s t v θ hθ
    have b1 : Tendsto (fun k => τ k + |Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2) -
        Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)|) l (𝓝 0) := by
      have c1 : Tendsto (fun k => v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) l
          (𝓝 (v ⬝ᵥ (S (j + 1) - S j) *ᵥ v)) := by
        simp only [dotProduct, mulVec, Matrix.sub_apply]
        exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun k _ =>
          ((hTS (j + 1) (by omega) i k).sub (hTS j (by omega) i k)).mul_const _).const_mul _
      have c2 : Tendsto (fun k => |Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2) -
          Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)|) l (𝓝 0) := by
        have c3 := ((((Real.continuous_exp.tendsto _).comp (c1.neg.div_const 2)).sub_const
          (Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2))).abs)
        simpa using c3
      simpa using hτl.add c2
    refine squeeze_zero_norm' ?_ b1
    filter_upwards [hτi.eventually_ge_atTop (∑ i, s i ⬝ᵥ s i + v ⬝ᵥ v),
      hτi.eventually_ge_atTop (∑ i, t i ⬝ᵥ t i)] with k k1 k2
    have k3 := (hT k).test j s t v θ hθ k1 k2
    set I0 := ∫ x, Real.cos (θ + probe j s t x) ∂(κ k) with hI0
    have k4 : |I0| ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := κ k) (C := 1)
        (f := fun x => Real.cos (θ + probe j s t x))
        (Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
      simpa using h
    set E1 := Real.exp (-(v ⬝ᵥ (T k (j + 1) - T k j) *ᵥ v) / 2)
    set E2 := Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2)
    set I1 := ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂(κ k)
    have k5 : I1 - E2 * I0 = (I1 - E1 * I0) + (E1 - E2) * I0 := by ring
    rw [Real.norm_eq_abs, k5]
    refine (abs_add_le _ _).trans (add_le_add k3 ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) k4
  · -- the increments
    intro ε' hε'
    filter_upwards [hτl.eventually_le_const hε'] with t ht a
    exact ((hT t).incr a).trans (mul_le_mul_of_nonneg_right (by linarith) (dot_nonneg' a))
  · -- the total displacement
    have h3 := hquad 1 (by omega) (η / 2 / (c + 1)) (by positivity)
    filter_upwards [h3] with t ht a
    refine ((hT t).disp a).trans ?_
    rw [hsub, hsub, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    have h4 := (abs_le.1 (ht a)).1
    have h5 : c * (η / 2 / (c + 1)) ≤ η / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (dot_nonneg' a)
    have h7 := mul_le_mul_of_nonneg_left h4 hc0
    nlinarith
  · -- the late marks
    intro i hi
    filter_upwards [hquad (i + 1) (by omega) (η / 2) (by positivity)] with t ht a
    refine ((hT t).late i hi a).trans ?_
    rw [hsub, hsub]
    have h4 := (abs_le.1 (ht a)).1
    linarith

end Access

#print axioms Access.cells_near
