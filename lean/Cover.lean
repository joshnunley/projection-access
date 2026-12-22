import Opnorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Cover.lean.
/-! The operator norm bound in probability. All grid vectors are used at once, each with its own weight. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- The weights of the integers add up to at most one. -/
theorem weight_one {L : ℝ} (hL : Real.exp (-L) ≤ 1 / 2) : ∑' z : ℤ, ENNReal.ofReal (Real.exp (-(4 * Real.exp (-L) + L * |(z:ℝ)|))) ≤ 1 := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-L) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  rw [← hq] at hL ⊢
  have e (k : ℕ) : Real.exp (-(L * k)) = q ^ k := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have h1 : HasSum (fun k : ℕ => q ^ k) (1 - q)⁻¹ := hasSum_geometric_of_lt_one q0.le (by linarith)
  have h2 : HasSum (fun z : ℤ => Real.exp (-(L * |(z:ℝ)|))) ((1 - q)⁻¹ + q * (1 - q)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · convert h1 using 2 with k; rw [← e]; simp
    · have h3 := h1.mul_left q
      refine h3.congr_fun fun k => ?_
      rw [← pow_succ', ← e]
      have : |((-((k:ℤ) + 1) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
      rw [this]
  have h3 := h2.mul_left (Real.exp (-(4 * q)))
  have e2 (z : ℤ) : Real.exp (-(4 * q + L * |(z:ℝ)|)) = Real.exp (-(4 * q)) * Real.exp (-(L * |(z:ℝ)|)) := by rw [← Real.exp_add]; congr 1; ring
  simp_rw [e2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity) h3.summable, h3.tsum_eq, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (1 - q)⁻¹ + q * (1 - q)⁻¹ ≤ 1 + 4 * q := by
    rw [← one_add_mul, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; nlinarith
  have h5 : 1 + 4 * q ≤ Real.exp (4 * q) := by linarith [Real.add_one_le_exp (4 * q)]
  calc _ ≤ Real.exp (-(4 * q)) * Real.exp (4 * q) := mul_le_mul_of_nonneg_left (h4.trans h5) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem tsum_vec (g : ℤ → ℝ≥0∞) (n : ℕ) : ∑' x : Fin n → ℤ, ∏ i, g (x i) = (∑' z, g z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [Fin.prod_univ_succ]; simp [Fin.consEquiv]

theorem weights_one {L : ℝ} (hL : Real.exp (-L) ≤ 1 / 2) (n : ℕ) : ∑' x : Fin n → ℤ, ENNReal.ofReal (Real.exp (-pen (4 * Real.exp (-L)) L x)) ≤ 1 := by
  have e (x : Fin n → ℤ) : ENNReal.ofReal (Real.exp (-pen (4 * Real.exp (-L)) L x)) = ∏ i, ENNReal.ofReal (Real.exp (-(4 * Real.exp (-L) + L * |(x i:ℝ)|))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, pen, Finset.sum_neg_distrib]
  simp_rw [e]
  rw [tsum_vec (fun z => ENNReal.ofReal (Real.exp (-(4 * Real.exp (-L) + L * |(z:ℝ)|)))) n]
  exact pow_le_one' (weight_one hL) n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Δ : Ω → Mx n d} {S : Ω → Mx n d →L[ℝ] Mx n d}

/-- **All grid vectors at once.** -/
theorem grid_tail (hm : ∀ b, Measurable fun ω => Real.exp (⟪b, Δ ω⟫ - form (S ω) b / 2)) (hE : ∀ b, ∫⁻ ω, ENNReal.ofReal (Real.exp (⟪b, Δ ω⟫ - form (S ω) b / 2)) ∂μ ≤ 1)
    (a c l : ℝ) {L : ℝ} (hL : Real.exp (-L) ≤ 1 / 2) :
    μ {ω | ¬ ∀ (x : Fin n → ℤ) (y : Fin d → ℤ), l * ⟪ten (grid c x) (grid c y), Δ ω⟫ - l ^ 2 / 2 * form (S ω) (ten (grid c x) (grid c y)) ≤
      a + pen (4 * Real.exp (-L)) L x + pen (4 * Real.exp (-L)) L y} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  let c₁ := 4 * Real.exp (-L)
  let D (x : Fin n → ℤ) (y : Fin d → ℤ) : Set Ω := {ω | a + pen c₁ L x + pen c₁ L y < l * ⟪ten (grid c x) (grid c y), Δ ω⟫ - l ^ 2 / 2 * form (S ω) (ten (grid c x) (grid c y))}
  have h1 (x : Fin n → ℤ) (y : Fin d → ℤ) : μ (D x y) ≤ ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp (-pen c₁ L x)) * ENNReal.ofReal (Real.exp (-pen c₁ L y))) := by
    let b : Mx n d := l • ten (grid c x) (grid c y)
    let t := a + pen c₁ L x + pen c₁ L y
    have e (ω) : ⟪b, Δ ω⟫ - form (S ω) b / 2 = l * ⟪ten (grid c x) (grid c y), Δ ω⟫ - l ^ 2 / 2 * form (S ω) (ten (grid c x) (grid c y)) := by
      simp only [b, form, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have h2 : D x y ⊆ {ω | ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal (Real.exp (⟪b, Δ ω⟫ - form (S ω) b / 2))} := fun ω hω => by
      have hω : t < _ := hω
      rw [← e] at hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hω.le)
    refine (measure_mono h2).trans ((meas_ge_le_lintegral_div (hm b).ennreal_ofReal.aemeasurable (by simpa using Real.exp_pos t) ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right (hE b) _).trans (le_of_eq ?_)
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 2; simp only [t]; ring
  have h2 : {ω | ¬ ∀ (x : Fin n → ℤ) (y : Fin d → ℤ), l * ⟪ten (grid c x) (grid c y), Δ ω⟫ - l ^ 2 / 2 * form (S ω) (ten (grid c x) (grid c y)) ≤
      a + pen (4 * Real.exp (-L)) L x + pen (4 * Real.exp (-L)) L y} ⊆ ⋃ x, ⋃ y, D x y := fun ω hω => by
    simp only [mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨x, y, h⟩ := hω
    exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, h⟩⟩
  refine (measure_mono h2).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun x => (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun y => h1 x y)).trans ?_))
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_right' (mul_le_one' (weights_one hL n) (weights_one hL d))

/-- **The operator norm bound.** A random matrix with Gaussian exponential moments whose variance is bounded, and is small
after summing over the rows or over the columns, has a small operator norm except with exponentially small probability. -/
theorem norm_tail {C₀ C₁ ε : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hε : 0 < ε) : ∃ b > 0, ∃ a > 0, ∀ {N n d : ℕ}, 0 < N → (n:ℝ) ≤ C₀ * N → (d:ℝ) ≤ C₀ * N →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Δ : Ω → Mx n d} {S : Ω → Mx n d →L[ℝ] Mx n d}, (∀ b, Measurable fun ω => Real.exp (⟪b, Δ ω⟫ - form (S ω) b / 2)) →
      (∀ b, ∫⁻ ω, ENNReal.ofReal (Real.exp (⟪b, Δ ω⟫ - form (S ω) b / 2)) ∂μ ≤ 1) → (∀ ω b, 0 ≤ form (S ω) b) → (∀ ω b, form (S ω) b ≤ C₁ * ‖b‖ ^ 2) →
      (∀ ω (v : Vc d), ∑ i, form (S ω) (ten (unit i) v) ≤ b * N * ‖v‖ ^ 2) → (∀ ω (u : Vc n), ∑ j, form (S ω) (ten u (unit j)) ≤ b * N * ‖u‖ ^ 2) →
      μ {ω | ¬ ∀ (u : Vc n) (v : Vc d), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ⟪ten u v, Δ ω⟫ ≤ ε * √N} ≤ ENNReal.ofReal (Real.exp (-(a * N))) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ε / (2 * C₁ + 1) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ^ 2 / 2 * (2 * C₁ + 1) = t * ε / 2 := by rw [ht]; field_simp
  obtain ⟨s, hs⟩ : ∃ s, s = 2 + 24 * C₀ / (t * ε) + 12 * (C₀ + 1) * 2 / (t * ε) := ⟨_, rfl⟩
  have s2 : 2 ≤ s := by rw [hs]; have : 0 ≤ 24 * C₀ / (t * ε) + 12 * (C₀ + 1) * 2 / (t * ε) := by positivity
                        linarith
  have s0 : 0 < s := by linarith
  have s3 : 8 * C₀ / s ^ 2 ≤ t * ε / 6 := by
    have h1 : 24 * C₀ / (t * ε) ≤ s := by rw [hs]; have : 0 ≤ 12 * (C₀ + 1) * 2 / (t * ε) := by positivity
                                          linarith
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    nlinarith [mul_pos t0 hε]
  have s4 : 4 * (C₀ + 1) / s ≤ t * ε / 6 := by
    have h1 : 12 * (C₀ + 1) * 2 / (t * ε) ≤ s := by rw [hs]; have : 0 ≤ 24 * C₀ / (t * ε) := by positivity
                                                    linarith
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (s ^ 4 * (3 + s ^ 4 * C₀ / 2)) := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; positivity
  have b1 : s ^ 4 * b * (3 + s ^ 4 * C₀ / 2) = 1 := by rw [hb]; field_simp
  refine ⟨b, b0, t * ε / 6, by positivity, fun {N n d} hN hn hd Ω _ μ Δ S hm hE hS0 hS1 hrow hcol => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have r0 : 0 < √(N:ℝ) := Real.sqrt_pos.2 hN'
  have r1 : √(N:ℝ) ^ 2 = N := Real.sq_sqrt hN'.le
  let L := 2 * Real.log s
  have L0 : 0 ≤ L := mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
  have L1 : L ≤ 2 * s := by have := Real.log_le_sub_one_of_pos s0; simp only [L]; linarith
  have L2 : Real.exp (-L) = 1 / s ^ 2 := by
    rw [Real.exp_neg, one_div]; congr 1
    simp only [L]; rw [← Real.log_rpow s0, Real.exp_log (by positivity)]; norm_cast
  have L3 : Real.exp (-L) ≤ 1 / 2 := by rw [L2]; exact one_div_le_one_div_of_le two_pos (by nlinarith)
  let c := s ^ 2 / √(N:ℝ)
  have c0 : 0 < c := by positivity
  have c1 : c ^ 2 = s ^ 4 / N := by simp only [c]; rw [div_pow, r1]; ring
  have key (m : ℕ) (hm : (m:ℝ) ≤ C₀ * N) : m * (4 * Real.exp (-L)) + L * √m / c ≤ N * (t * ε / 6) / 2 + N * (t * ε / 6) / 2 := by
    have h1 : m * (4 * Real.exp (-L)) ≤ N * (8 * C₀ / s ^ 2) / 2 := by
      rw [L2]
      calc (m:ℝ) * (4 * (1 / s ^ 2)) ≤ C₀ * N * (4 * (1 / s ^ 2)) := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by ring
    have h2 : √(m:ℝ) ≤ (C₀ + 1) * √N := by
      refine (Real.sqrt_le_sqrt hm).trans ?_
      rw [Real.sqrt_mul hC₀.le]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) r0.le
    have h3 : L * √m / c ≤ N * (4 * (C₀ + 1) / s) / 2 := by
      calc L * √m / c ≤ 2 * s * ((C₀ + 1) * √N) / c := div_le_div_of_nonneg_right (mul_le_mul L1 h2 (Real.sqrt_nonneg _) (by positivity)) c0.le
        _ = 2 * (C₀ + 1) * √(N:ℝ) ^ 2 / s := by simp only [c]; field_simp
        _ = _ := by rw [r1]; ring
    have h4 := mul_le_mul_of_nonneg_left s3 hN'.le
    have h5 := mul_le_mul_of_nonneg_left s4 hN'.le
    linarith
  refine le_trans (measure_mono fun ω hω => ?_) (grid_tail hm hE (t * ε / 6 * N) c (t * √N) L3)
  refine fun hall => hω fun u v hu hv => ?_
  have h1 := grid_bound c0 hC₁.le (by positivity : 0 ≤ b * N) L0 (hS0 ω) (hS1 ω) (hrow ω) (hcol ω) hall hu hv
  have h2 : c ^ 2 * (b * N) = s ^ 4 * b := by rw [c1]; field_simp
  have h3 : c ^ 2 * n / 2 ≤ s ^ 4 * C₀ / 2 := by
    rw [c1, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    rw [div_le_iff₀ hN']; nlinarith [pow_pos s0 4]
  have h4 : 2 * C₁ + c ^ 2 * (b * N) + c ^ 2 * (b * N) * (2 + c ^ 2 * n / 2) ≤ 2 * C₁ + 1 := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ s ^ 4 * b)
    linarith
  have h5 : (t * √N) ^ 2 / 2 * (2 * C₁ + c ^ 2 * (b * N) + c ^ 2 * (b * N) * (2 + c ^ 2 * n / 2)) ≤ N * (t * ε / 2) := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, r1, ← t1]; ring
  have h6 := key n hn
  have h7 := key d hd
  have h8 : t * √N * ⟪ten u v, Δ ω⟫ ≤ t * √N * (ε * √N) := by
    have : t * √N * (ε * √N) = N * (t * ε) := by linear_combination (t * ε) * r1
    rw [this]; linarith
  exact le_of_mul_le_mul_left h8 (by positivity)
end Simulate
#print axioms Simulate.norm_tail
