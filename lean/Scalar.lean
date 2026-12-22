import Questions
import Confine
import Theorems

/-! Theorem 1 of the paper for adaptive scalar linear measurements. Few scalar measurements are
replaced by few matrix products on a coupled matrix which is close in operator norm
(`Multi.survey_by_products`), and the bound for matrix products applies to that matrix. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Access.Exposure

/-- A matrix of bounded operator norm gives small rows against an orthonormal frame. -/
lemma rows_small {n d r : ℕ} {M : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin r) ℝ} {K : ℝ}
    (hM : Simulate.Big K M) (hQ : Qᵀ * Q = 1) :
    ∑ i, (M * Q) i ⬝ᵥ (M * Q) i ≤ r * K ^ 2 := by
  have e : ∑ i, (M * Q) i ⬝ᵥ (M * Q) i = ∑ k, Simulate.nm (M *ᵥ Qᵀ k) ^ 2 := by
    simp only [Simulate.nm_sq, dotProduct]
    rw [Finset.sum_comm]
    rfl
  have u : ∀ k, Simulate.nm (Qᵀ k) = 1 := by
    intro k
    have h1 : Simulate.nm (Qᵀ k) ^ 2 = 1 := by
      rw [Simulate.nm_sq]
      have := congrFun (congrFun hQ k) k
      simpa [Matrix.mul_apply, dotProduct] using this
    nlinarith [Simulate.nm_nonneg (Qᵀ k)]
  rw [e]
  calc ∑ k, Simulate.nm (M *ᵥ Qᵀ k) ^ 2 ≤ ∑ _k : Fin r, K ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := hM.fwd (Qᵀ k)
        rw [u k, mul_one] at h1
        exact pow_le_pow_left₀ (Simulate.nm_nonneg _) h1 2
    _ = r * K ^ 2 := by simp

/-- **Theorem 1, upper bound for adaptive scalar linear measurements.** If the number of scalar
measurements is a small fraction of the number of entries, the fitted law is within `ε` of the
region, except with exponentially small probability. -/
theorem scalar_upper (r : ℕ) {u : ℝ} (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ D₀ : ℕ, ∀ n d k : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ c →
      (k : ℝ) ≤ c * n * d →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (S : Multi.Survey Ω n d r),
        (μ.prod (gmat (Fin n) (Fin d)))
          {x | ENNReal.ofReal ε ≤ distW2 (rowLaw (x.2 * S.output k x.1 x.2)) (region r u)} ≤
            ENNReal.ofReal (Real.exp (-(c * d))) := by
  obtain ⟨κ, hκ, D₁, hprod⟩ := products_upper r u (half_pos hε)
  -- the fraction of products and the operator norm of the difference of the two matrices
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min (κ / 4) (ε / (2 * (√r + 1) * (u + 1))) := ⟨_, rfl⟩
  have e0 : 0 < e := by
    rw [he]
    exact lt_min (by positivity) (by positivity)
  have e4 : e ≤ κ / 4 := by rw [he]; exact min_le_left _ _
  have e5 : √r * e * (u + 1) ≤ ε / 2 := by
    have h1 : e * (2 * (√r + 1) * (u + 1)) ≤ ε := by
      rw [← le_div_iff₀ (by positivity), he]
      exact min_le_right _ _
    have h2 : 0 ≤ e * (u + 1) := by positivity
    have h3 : √r * e * (u + 1) ≤ (√r + 1) * (e * (u + 1)) := by nlinarith
    have h4 : e * (2 * (√r + 1) * (u + 1)) = 2 * ((√r + 1) * (e * (u + 1))) := by ring
    linarith
  have C0 : (0 : ℝ) < 4 / u ^ 2 + 1 := by positivity
  obtain ⟨κs, hκs, a, ha, N₀, hsim⟩ := Multi.survey_by_products (C₀ := 4 / u ^ 2 + 1) (ε := e) C0 e0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (min κ 1) (min (u / 2) (κs * u ^ 2 / 4)))
      (min (a / 2) (κ / 2)) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc]
    exact lt_min (lt_min (lt_min hκ one_pos) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (by positivity))
  have c1 : c ≤ κ := by
    rw [hc]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : c ≤ 1 := by
    rw [hc]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have c3 : c ≤ u / 2 := by
    rw [hc]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : c ≤ κs * u ^ 2 / 4 := by
    rw [hc]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have c5 : c ≤ a / 2 := by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have c6 : c ≤ κ / 2 := by rw [hc]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, c0, max D₁ (max N₀ (max ⌈4 / κ⌉₊ ⌈Real.log 2 / c⌉₊)),
    fun n d k hn hd hur hk Ω _ μ _ S => ?_⟩
  have hD₁ : D₁ ≤ d := (le_max_left _ _).trans hd
  have hN₀ : N₀ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd4 : 4 / κ ≤ d := Nat.ceil_le.1
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd)
  have hdl : Real.log 2 / c ≤ d := Nat.ceil_le.1
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd)
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd4
  have hr1 := (abs_le.1 hur).1
  have hr2 := (abs_le.1 hur).2
  have low : u / 2 ≤ √(d / n) := by linarith
  have high : √(d / n) ≤ u + 1 := by linarith
  have nd : u ^ 2 / 4 * n ≤ d := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2) low 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ np] at h1
    linarith [show (u / 2) ^ 2 * n = u ^ 2 / 4 * n by ring]
  have nd' : (n : ℝ) ≤ 4 / u ^ 2 * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [show (n : ℝ) * u ^ 2 = 4 * (u ^ 2 / 4 * n) by ring]
  have size : (n : ℝ) + d ≤ (4 / u ^ 2 + 1) * d := by
    linarith [show (4 / u ^ 2 + 1) * (d : ℝ) = 4 / u ^ 2 * d + d by ring]
  have few : (k : ℝ) ≤ κs * (d : ℝ) ^ 2 := by
    refine hk.trans ?_
    calc c * n * d ≤ κs * u ^ 2 / 4 * n * d := by gcongr
      _ = κs * (u ^ 2 / 4 * n) * d := by ring
      _ ≤ κs * d * d := by gcongr
      _ = κs * (d : ℝ) ^ 2 := by ring
  have hX : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => x.2 * S.output k x.1 x.2 :=
    measurable_mmul measurable_snd (S.output_meas k)
  have far : MeasurableSet {x : Ω × Matrix (Fin n) (Fin d) ℝ |
      ENNReal.ofReal ε ≤ distW2 (rowLaw (x.2 * S.output k x.1 x.2)) (region r u)} :=
    hX (measurableSet_far hn (region r u) (ENNReal.ofReal ε))
  rw [Measure.prod_apply far]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (-(c * d))))
    fun ω => ?_).trans (by simp)
  -- the procedure with its seed fixed
  obtain ⟨T, hT⟩ : ∃ T : Multi.Survey Unit n d r, ∀ X, T.output k () X = S.output k ω X := by
    refine ⟨⟨fun j y => S.ask j (ω, y.2), fun y => S.frame (ω, y.2),
      fun j => (S.ask_meas j).comp (measurable_const.prodMk measurable_snd),
      S.frame_meas.comp (measurable_const.prodMk measurable_snd), fun y => S.orth _⟩, fun X => ?_⟩
    have h1 : ∀ N, Multi.tell (fun j (y : Unit × (ℕ → ℝ)) => S.ask j (ω, y.2)) () X N =
        Multi.tell S.ask ω X N := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih => rw [Multi.tell, Multi.tell, ih]
    exact congrArg (fun a => S.frame (ω, a)) (h1 k)
  obtain ⟨Ω', mΩ', ν, hν, m, P, Γ, hm, g1, g2, g3, g4⟩ := hsim d n d r k hN₀ size few T
  have Aset : MeasurableSet {X : Matrix (Fin n) (Fin d) ℝ |
      ENNReal.ofReal ε ≤ distW2 (rowLaw (X * S.output k ω X)) (region r u)} :=
    (measurable_prodMk_left (x := ω)) far
  have Bset := P.measurableSet_fitted hn m (region r u) (ENNReal.ofReal (ε / 2))
  have products : (ν.prod (gmat (Fin n) (Fin d)))
      {y | ENNReal.ofReal (ε / 2) ≤ distW2 (P.fitted m y) (region r u)} ≤
        ENNReal.ofReal (Real.exp (-(κ * d))) := by
    refine hprod n d 1 m hn hD₁ (hur.trans c1) ?_ Ω' ν P
    have h1 : (m : ℝ) ≤ κ / 4 * d := hm.trans (by gcongr)
    have h2 : 4 ≤ κ * d := by
      rw [div_le_iff₀ hκ] at hd4
      linarith
    push_cast
    linarith [show κ / 4 * (d : ℝ) = κ * d / 4 by ring]
  change gmat (Fin n) (Fin d) {X | ENNReal.ofReal ε ≤
    distW2 (rowLaw (X * S.output k ω X)) (region r u)} ≤ _
  rw [← g1, Measure.map_apply measurable_fst Aset]
  rw [← g2, Measure.map_apply measurable_snd Bset] at products
  refine (measure_mono_ae (t := Prod.snd ⁻¹' {y : Ω' × Matrix (Fin n) (Fin d) ℝ |
      ENNReal.ofReal (ε / 2) ≤ distW2 (P.fitted m y) (region r u)} ∪
      {x : Matrix (Fin n) (Fin d) ℝ × (Ω' × Matrix (Fin n) (Fin d) ℝ) |
        ¬ Simulate.Big (e * √(d : ℝ)) (x.1 - x.2.2)}) ?_).trans ?_
  · filter_upwards [g3] with x hx hA
    by_contra hcon
    have hB : ¬ ENNReal.ofReal (ε / 2) ≤ distW2 (P.fitted m x.2) (region r u) :=
      fun h => hcon (Or.inl h)
    have hBig : Simulate.Big (e * √(d : ℝ)) (x.1 - x.2.2) := by
      by_contra h
      exact hcon (Or.inr h)
    have hQ : S.output k ω x.1 = P.output m x.2.1 x.2.2 := by rw [← hT]; exact hx
    have orth : (P.output m x.2.1 x.2.2)ᵀ * P.output m x.2.1 x.2.2 = 1 := P.orth _
    have hA' : ENNReal.ofReal ε ≤ distW2 (rowLaw (x.1 * P.output m x.2.1 x.2.2)) (region r u) := by
      rw [← hQ]; exact hA
    have near : W2 (rowLaw (x.1 * P.output m x.2.1 x.2.2))
        (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) ≤ ENNReal.ofReal (ε / 2) := by
      refine (W2_rowLaw _ _ hn).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := rows_small hBig orth
      have h2 : ∑ i, ((x.1 * P.output m x.2.1 x.2.2) i - (x.2.2 * P.output m x.2.1 x.2.2) i) ⬝ᵥ
          ((x.1 * P.output m x.2.1 x.2.2) i - (x.2.2 * P.output m x.2.1 x.2.2) i) ≤
            r * (e * √(d : ℝ)) ^ 2 := by
        rw [Matrix.sub_mul] at h1
        exact h1
      have h3 : (n : ℝ)⁻¹ * (r * (e * √(d : ℝ)) ^ 2) = (√r * e * √(d / n)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
        field_simp
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
      rw [h3, Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left high (by positivity)).trans e5
    have := rowLaw_prob hn (x.2.2 * P.output m x.2.1 x.2.2)
    have tri := distW2_triangle (rowLaw (x.1 * P.output m x.2.1 x.2.2))
      (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) (region r u)
    have small : distW2 (rowLaw (x.2.2 * P.output m x.2.1 x.2.2)) (region r u) <
        ENNReal.ofReal (ε / 2) := not_le.1 hB
    have : distW2 (rowLaw (x.1 * P.output m x.2.1 x.2.2)) (region r u) < ENNReal.ofReal ε := by
      refine tri.trans_lt ((ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top near) near small).trans_le (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact absurd hA' (not_le.2 this)
  · refine (measure_union_le _ _).trans ((add_le_add products g4).trans ?_)
    have h1 : Real.exp (-(κ * d)) ≤ Real.exp (-(c * d)) * Real.exp (-(c * d)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right c6 dp.le
      linarith [show κ / 2 * (d : ℝ) = κ * d / 2 by ring]
    have h2 : Real.exp (-(a * d)) ≤ Real.exp (-(c * d)) * Real.exp (-(c * d)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right c5 dp.le
      linarith [show a / 2 * (d : ℝ) = a * d / 2 by ring]
    have h3 : Real.exp (-(c * d)) ≤ 1 / 2 := by
      rw [div_le_iff₀ c0] at hdl
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num),
        show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (c * d) := Real.exp_le_exp.2 (by linarith)
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (-(c * d)))
    linarith

/-- **Theorem 1, confinement for `o(nd)` adaptive scalar linear measurements.** The distance of
the fitted law to the region tends to zero in probability, for every sequence of procedures. -/
theorem scalar_confined {r : ℕ} {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u) {k : ℕ → ℕ}
    (hk : Tendsto (fun j => (k j : ℝ) / (n j * d j)) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ j, MeasurableSpace (Ω j)] (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (S : ∀ j, Multi.Survey (Ω j) (n j) (d j) r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => ((μ j).prod (gmat (Fin (n j)) (Fin (d j))))
      {x | ENNReal.ofReal ε ≤
        distW2 (rowLaw (x.2 * (S j).output (k j) x.1 x.2)) (region r u)}) atTop (𝓝 0) := by
  obtain ⟨c, hc, D₀, h1⟩ := scalar_upper r hu hε
  refine tendsto_of_small fun η hη => ?_
  filter_upwards [h.eventually hc (max D₀ 1), hk.eventually (ge_mem_nhds hc),
    exp_small hc h.large hη] with j h2 h3 h4
  have hd : (0 : ℝ) < d j := by exact_mod_cast (le_max_right D₀ 1).trans h2.1
  have hn : (0 : ℝ) < n j := by exact_mod_cast h.pos j
  rw [div_le_iff₀ (mul_pos hn hd)] at h3
  exact (h1 (n j) (d j) (k j) (h.pos j) ((le_max_left _ _).trans h2.1) h2.2
    (by rw [mul_assoc]; exact h3) (Ω j) (μ j) (S j)).trans (ENNReal.ofReal_le_ofReal h4)

/-- A fixed number of rounds of products with a fixed number of columns uses `o(nd)` scalar
measurements. -/
lemma questions_small {u : ℝ} {n d : ℕ → ℕ} (h : Growing n d u) (m r : ℕ) :
    Tendsto (fun j => ((m * (n j * r + d j * r) : ℕ) : ℝ) / (n j * d j)) atTop (𝓝 0) := by
  have hu : 0 ≤ u := ge_of_tendsto h.ratio (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  have h0 : Tendsto (fun j => m * r * ((u + 1) ^ 2 + 1) / (d j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp h.large
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ h0
  filter_upwards [h.ratio.eventually (ge_mem_nhds (lt_add_one u)),
    h.large.eventually_ge_atTop 1] with j h1 h2
  have dp : (0 : ℝ) < d j := by exact_mod_cast h2
  have np : (0 : ℝ) < n j := by exact_mod_cast h.pos j
  have h3 : (d j : ℝ) ≤ (u + 1) ^ 2 * n j := by
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity), div_le_iff₀ np] at h4
  rw [div_le_div_iff₀ (mul_pos np dp) dp]
  push_cast
  have h5 : (n j : ℝ) + d j ≤ ((u + 1) ^ 2 + 1) * n j := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5
    (by positivity : (0 : ℝ) ≤ m * r * d j)
  nlinarith only [h6]

/-- **Theorem 1, attainment with scalar measurements.** Every law of the region is fitted to any
fixed accuracy, with probability tending to one, by deterministic procedures which use `o(nd)`
scalar linear measurements. -/
theorem scalar_attained {r : ℕ} {u : ℝ} {n d : ℕ → ℕ} (h : Growing n d u) (hr : ∀ j, r ≤ d j)
    {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ → ℕ) (S : ∀ j, Multi.Survey Unit (n j) (d j) r),
      Tendsto (fun j => (k j : ℝ) / (n j * d j)) atTop (𝓝 0) ∧
      Tendsto (fun j => gmat (Fin (n j)) (Fin (d j))
        {X | ENNReal.ofReal ε ≤ W2 (rowLaw (X * (S j).output (k j) () X)) ν}) atTop (𝓝 0) := by
  obtain ⟨m, P, h1⟩ := products_attained h hr hν hε
  choose S hS using fun j => Multi.survey_exists (P j) m
  refine ⟨fun j => m * (n j * r + d j * r), S, questions_small h m r, h1.congr fun j => ?_⟩
  congr 1
  ext X
  simp only [Set.mem_ofPred_eq, Procedure.fitted, hS j]

end Access

#print axioms Access.scalar_upper
#print axioms Access.scalar_confined
#print axioms Access.scalar_attained
