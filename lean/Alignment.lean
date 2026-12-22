import Absorb

/-! **The common rotation lemma (Lemma 6).** If the data field fits a compact family of frames
and effects with probability that is not exponentially small, then one bounded rotation of the
frame field fits a member of the same family to the independent effect field. -/

open MeasureTheory ProbabilityTheory Real Matrix Set Access.Exposure Access.Gibbs Access.Rotation
open scoped ENNReal Topology

namespace Access.Hull

section facts

variable {m d s : Type} [Fintype m] [Fintype d] [Fintype s]

lemma sqrt_sqn_add_le (A B : Matrix m s ℝ) : √(sqn (A + B)) ≤ √(sqn A) + √(sqn B) := by
  rw [sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), sqn_add, add_sq,
    sq_sqrt (sqn_nonneg _), sq_sqrt (sqn_nonneg _)]
  have := (le_abs_self _).trans (abs_dot_le A B)
  linarith

lemma sqn_three (A B C : Matrix m s ℝ) :
    sqn (A + B + C) ≤ 3 * (sqn A + sqn B + sqn C) := by
  unfold sqn
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (B i j - C i j), sq_nonneg (A i j - C i j)]

lemma sqn_contraction [DecidableEq s] {U : Matrix m s ℝ} (hU : U ∈ contractions m s) :
    sqn U ≤ Fintype.card s := by
  have h := sqn_mul_le hU (1 : Matrix s s ℝ)
  rw [Matrix.mul_one] at h
  rwa [sqn_of_gram (Q := (1 : Matrix s s ℝ)) (K := (1 : Matrix s s ℝ)) (by rw [transpose_one, Matrix.one_mul]),
    trace_one] at h

/-- The best rotation at a state of the net gives a bound on the smallest misfit. -/
lemma inf_le_low [DecidableEq s] {S : Type} [Fintype S] [Nonempty S]
    (Ω : Set (Matrix d s ℝ × Matrix m s ℝ)) (G : Matrix m s ℝ) (R : Matrix s s ℝ)
    (H : Matrix d s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (mem : ∀ a, (Q a, Y a) ∈ Ω) {ζ : ℝ} (ζ1 : 1 ≤ ζ) (ζ2 : ζ ≤ 2) :
    sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) '' (Ω ×ˢ contractions m s)) ≤
      4 * lowE R Q Y ζ (G, H) + 8 * Fintype.card s := by
  obtain ⟨a, ha⟩ := exists_low fun a => energy (G * R - Y a) (Hᵀ * Q a + ζ • 1)
  have el : lowE R Q Y ζ (G, H) = energy (G * R - Y a) (Hᵀ * Q a + ζ • 1) := by
    unfold lowE
    exact ha
  set A : Matrix m s ℝ := G * R - Y a with hA
  set D : Matrix s s ℝ := Hᵀ * Q a + ζ • 1 with hD
  set U : Matrix m s ℝ := best A D with hU
  have Um : U ∈ contractions m s := best_mem A D
  have le : sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) '' (Ω ×ˢ contractions m s))
      ≤ sqn (G * R - Y a - U * Hᵀ * Q a) := by
    refine csInf_le ⟨0, fun y ⟨z, _, e⟩ => e ▸ sqn_nonneg _⟩ ?_
    exact ⟨((Q a, Y a), U), ⟨mem a, Um⟩, rfl⟩
  have split : G * R - Y a - U * Hᵀ * Q a = (A - U * D) + ζ • U := by
    rw [hD, hA, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have en : energy A D = sqn (A - U * D) / 2 := by
    unfold energy resid
    rfl
  have h1 := sqn_add_le (A - U * D) (ζ • U)
  rw [sqn_smul] at h1
  have h2 : ζ ^ 2 * sqn U ≤ 4 * Fintype.card s :=
    mul_le_mul (by nlinarith) (sqn_contraction Um) (sqn_nonneg _) (by norm_num)
  rw [split] at le
  rw [el, en]
  linarith

end facts

set_option maxHeartbeats 1000000 in
/-- **The common rotation lemma.** -/
theorem common_rotation {s : Type} [Fintype s] (K R : Matrix s s ℝ) (hR : Rᵀ * R = K)
    (C Cd : ℝ) {e : ℝ} (e0 : 0 < e) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N0 : ℕ, ∀ (m d : Type) [Fintype m] [Fintype d], N0 ≤ Fintype.card m →
      (Fintype.card d : ℝ) ≤ Cd * Fintype.card m →
      ∀ Ω : Set (Matrix d s ℝ × Matrix m s ℝ), IsCompact Ω → Ω.Nonempty →
        (∀ p ∈ Ω, p.1ᵀ * p.1 = K ∧ sqn p.2 ≤ C ^ 2 * Fintype.card m) →
        rexp (-(κ * Fintype.card m)) ≤
          (gmat m d).real {X | ∃ p ∈ Ω, sqn (X * p.1 - p.2) ≤ κ ^ 2 * Fintype.card m} →
        ∫ G, ∫ H, sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) ''
            (Ω ×ˢ contractions m s)) ∂(gmat d s) ∂(gmat m s) ≤ e * Fintype.card m := by
  classical
  obtain ⟨τ, hτ⟩ : ∃ z, z = trace K := ⟨_, rfl⟩
  have sqnR : sqn R = τ := by rw [hτ, sqn_of_gram hR]
  have τ0 : 0 ≤ τ := sqnR ▸ sqn_nonneg _
  obtain ⟨σ, hσ⟩ : ∃ z : ℝ, z = Fintype.card s := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := hσ ▸ Nat.cast_nonneg _
  obtain ⟨Cd1, hCd1⟩ : ∃ z : ℝ, z = max Cd 0 := ⟨_, rfl⟩
  have Cd0 : 0 ≤ Cd1 := hCd1 ▸ le_max_right _ _
  -- the radius of the net
  obtain ⟨ξ, ξ0, hξ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ 6 * ξ ^ 2 * (65 + 64 * Cd1) ≤ e / 8 := by
    have q : 0 < e / (48 * (65 + 64 * Cd1)) := div_pos e0 (by positivity)
    refine ⟨√(e / (48 * (65 + 64 * Cd1))), sqrt_pos.2 q, ?_⟩
    rw [sq_sqrt q.le]
    have : 6 * (e / (48 * (65 + 64 * Cd1))) * (65 + 64 * Cd1) = e / 8 := by
      have : (65 + 64 * Cd1) ≠ 0 := by positivity
      field_simp
      ring
    exact this.le
  obtain ⟨R0, hR0⟩ : ∃ z : ℝ, z = √(τ + C ^ 2) := ⟨_, rfl⟩
  have R00 : 0 ≤ R0 := hR0 ▸ sqrt_nonneg _
  have base : 1 ≤ 1 + 4 * R0 / ξ := by
    have : 0 ≤ 4 * R0 / ξ := div_nonneg (by linarith) ξ0.le
    linarith
  obtain ⟨c1, hc1⟩ : ∃ z : ℝ, z = (Cd1 + 1) * σ * log (1 + 4 * R0 / ξ) := ⟨_, rfl⟩
  have c10 : 0 ≤ c1 := by
    rw [hc1]
    exact mul_nonneg (mul_nonneg (by linarith) σ0) (log_nonneg base)
  -- the inverse temperature and the closeness of the overlaps
  obtain ⟨β, hβ⟩ : ∃ z : ℝ, z = max 1 (32 * c1 / e) := ⟨_, rfl⟩
  have β1 : 1 ≤ β := hβ ▸ le_max_left _ _
  have β0 : 0 < β := lt_of_lt_of_le one_pos β1
  have βc : 32 * c1 ≤ β * e := by
    rw [← div_le_iff₀ e0, hβ]
    exact le_max_right _ _
  obtain ⟨c2, hc2⟩ : ∃ z : ℝ, z = 4 * (256 * τ + 64 * (1 + Cd1) * τ + C ^ 2) := ⟨_, rfl⟩
  have c20 : 0 ≤ c2 := by
    rw [hc2]
    positivity
  obtain ⟨γ, hγ⟩ : ∃ z : ℝ, z = e / (32 * β * (c2 + 1)) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by
    rw [hγ]
    exact div_pos e0 (by positivity)
  obtain ⟨p, δ, δ0, hquad, hp⟩ := probes K γ0
  obtain ⟨ε, hε⟩ : ∃ z : ℝ, z = e / ((48 * β * τ * c2 + 1) * (p.card + 1)) := ⟨_, rfl⟩
  have den : 0 < (48 * β * τ * c2 + 1) * ((p.card : ℝ) + 1) := by positivity
  have ε0 : 0 < ε := by
    rw [hε]
    exact div_pos e0 den
  obtain ⟨D, s0, hpos⟩ := overlaps_nonnegative (↥p) δ ε δ0 ε0
  obtain ⟨st, hst⟩ : ∃ z : ℝ, z = max s0 1 := ⟨_, rfl⟩
  have st0 : 0 ≤ st := hst ▸ le_trans zero_le_one (le_max_right _ _)
  have sts : s0 ≤ st := hst ▸ le_max_left _ _
  obtain ⟨c3, hc3⟩ : ∃ z : ℝ, z = 2 * st * Fintype.card (↥p × Fin D) * (c1 + 3 / 2) := ⟨_, rfl⟩
  -- the tolerance and the smallest number of rows
  obtain ⟨L, hL⟩ : ∃ z : ℝ, z = √τ + 1 := ⟨_, rfl⟩
  have L0 : 0 < L := by
    rw [hL]
    positivity
  obtain ⟨κ, hκ⟩ : ∃ z : ℝ, z = min 1 (e / (48 * (1 + 3 * L) ^ 2)) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by
    rw [hκ]
    exact lt_min one_pos (div_pos e0 (by positivity))
  have κ1 : κ ≤ 1 := hκ ▸ min_le_left _ _
  have κe : κ * (48 * (1 + 3 * L) ^ 2) ≤ e := by
    rw [← le_div_iff₀ (by positivity), hκ]
    exact min_le_right _ _
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ k : ℕ, N0 ≤ k → 1 ≤ k ∧ σ ≤ (k : ℝ) ∧
      64 * c3 / e ≤ √(k : ℝ) ∧ 8 * (2 * σ * τ + 8 * σ + 24 * L ^ 2) ≤ e * k := by
    refine ⟨max 1 (max ⌈σ⌉₊ (max ⌈(64 * c3 / e) ^ 2⌉₊
      ⌈8 * (2 * σ * τ + 8 * σ + 24 * L ^ 2) / e⌉₊)), fun k hk => ?_⟩
    simp only [max_le_iff, Nat.ceil_le] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    refine ⟨h1, h2, le_sqrt_of_sq_le h3, ?_⟩
    rw [div_le_iff₀ e0] at h4
    linarith
  refine ⟨κ, κ0, N0, fun m d _ _ hm hd Ω cΩ neΩ hΩ hprob => ?_⟩
  obtain ⟨m1, mσ, mc3, mconst⟩ := hN0 _ hm
  obtain ⟨n, hn⟩ : ∃ z : ℝ, z = Fintype.card m := ⟨_, rfl⟩
  rw [← hn] at mσ mc3 mconst hΩ hprob hd ⊢
  have n1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast m1
  have n0 : 0 < n := by linarith
  have dn : (Fintype.card d : ℝ) ≤ Cd1 * n :=
    hd.trans (mul_le_mul_of_nonneg_right (hCd1 ▸ le_max_left _ _) n0.le)
  -- the net
  obtain ⟨N, NΩ, Nne, Ncard, Ncov⟩ := frames_net (K := K) (C := C) ξ0 (show 0 < Fintype.card m by
    omega) (fun q hq => by
      rw [← hn]
      exact hΩ q hq) neΩ
  rw [← hτ, ← hR0] at Ncard
  rw [← hn] at Ncov
  have : Nonempty N := Nne.to_subtype
  obtain ⟨Q, hQv⟩ : ∃ Q : N → Matrix d s ℝ, Q = fun a => a.1.1 := ⟨_, rfl⟩
  obtain ⟨Y, hYv⟩ : ∃ Y : N → Matrix m s ℝ, Y = fun a => a.1.2 := ⟨_, rfl⟩
  have mem : ∀ a : N, (Q a, Y a) ∈ Ω := fun a => by
    rw [hQv, hYv]
    exact NΩ a.2
  have gram : ∀ a : N, (Q a)ᵀ * Q a = K := fun a => (hΩ _ (mem a)).1
  have hY : ∀ a : N, sqn (Y a) ≤ C ^ 2 * n := fun a => (hΩ _ (mem a)).2
  -- far apart states
  obtain ⟨far, hfar⟩ : ∃ far : N → N → Prop, far = fun a b => ∀ B : Matrix s s ℝ,
      B.PosSemidef → (K - B).PosSemidef → γ ^ 2 < sqn ((Q a)ᵀ * Q b - B) := ⟨_, rfl⟩
  have near : ∀ a b, ¬far a b → ∃ B : Matrix s s ℝ, B.PosSemidef ∧ (K - B).PosSemidef ∧
      sqn ((Q a)ᵀ * Q b - B) ≤ γ ^ 2 := by
    intro a b h
    by_contra hc
    refine h ?_
    rw [hfar]
    exact fun B b1 b2 => not_le.1 fun le => hc ⟨B, b1, b2, le⟩
  -- the random tilt
  obtain ⟨φ, hφv⟩ : ∃ φ : (j : p) → N → ((Fin j.1.n → d) × Bool) → ℝ,
      φ = fun (j : p) (a : N) => feat K (Q a) j.1 := ⟨_, rfl⟩
  have unit : ∀ (j : p) (a : N), ∑ i, φ j a i ^ 2 = 1 := fun j a => by
    rw [hφv]
    exact feat_unit (Q a) (gram a) j.1 (hquad j.1 j.2)
  have Φunit : ∀ (k : p × Fin D) (a : N), ∑ f, tensor φ D k a f ^ 2 = 1 := fun k a =>
    tensor_unit unit D k a
  let M : p × Fin D → Type := fun k => Fin (k.2.1 + 1) → (Fin k.1.1.n → d) × Bool
  set ν : Measure ((p × Fin D → ℝ) × (((k : p × Fin D) × M k) → ℝ)) :=
    (flat (p × Fin D)).prod (gv ((k : p × Fin D) × M k)) with hν
  set T : (p × Fin D → ℝ) × (((k : p × Fin D) × M k) → ℝ) → N → ℝ :=
    fun z => tilt (tensor φ D) st z.1 z.2 with hT
  have cT : ∀ a, Continuous fun z => T z a := by
    intro a
    simp only [hT, tilt]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_fst).mul
        ((continuous_lin (tensor φ D) k a).comp continuous_snd))
  have ir := integral_reach (tensor φ D) Φunit (st := st) (lam := √n) st0 (sqrt_pos.2 n0)
  set t : (p × Fin D → ℝ) × (((k : p × Fin D) × M k) → ℝ) → ℝ :=
    fun z => reach (tensor φ D) st z.2 with ht'
  have it : Integrable t ν := ir.1.comp_snd (flat (p × Fin D))
  have ht : ∀ᵐ z ∂ν, ∀ a, |T z a| ≤ t z := by
    have q : Measure.QuasiMeasurePreserving Prod.fst ν (flat (p × Fin D)) :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [q.ae (flat_range (p × Fin D))] with z hz a
    exact abs_tilt_le (tensor φ D) st0 hz z.2 a
  have hbad : ∀ (A : N → Matrix m s ℝ) (Dm : N → Matrix s s ℝ),
      ∫ z, apart (gib β (T z) A Dm) far ∂ν ≤ p.card * ε := by
    intro A Dm
    obtain ⟨w, hw⟩ : ∃ w : N → ℝ, w = fun a => rexp (-β * energy (A a) (Dm a)) := ⟨_, rfl⟩
    have wpos : ∀ a, 0 < w a := fun a => by
      rw [hw]
      exact exp_pos _
    have eq : ∀ z a, gib β (T z) A Dm a = pr w (T z) a := fun z a => by
      unfold gib pr total height
      simp only [one_mul, exp_add, hw]
    have eqf : ∀ z, gib β (T z) A Dm = pr w (T z) := fun z => funext (eq z)
    have e1 : ∀ (z) (j : p), rep w (T z) (pairs φ j δ) =
        apart (pr w (T z)) (fun a b => ovl φ j a b ≤ -δ) := by
      intro z j
      unfold rep apart
      rw [← (finTwoArrowEquiv N).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [pairs, Fin.prod_univ_two]
    have pt : ∀ z, apart (gib β (T z) A Dm) far ≤ ∑ j : p, rep w (T z) (pairs φ j δ) := by
      intro z
      simp only [e1, eqf]
      unfold apart
      rw [Finset.sum_comm (s := (Finset.univ : Finset p))]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset p))]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pr_nonneg (T z) wpos a) (pr_nonneg (T z) wpos b))
      split_ifs with h
      all_goals
        first
        | exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        | skip
      obtain ⟨j, hj, le⟩ : ∃ j ∈ p, (test ((Q a)ᵀ * Q b) j.x j.y ^ j.n).re /
          quad K j.x j.y ^ j.n ≤ -δ := by
        refine hp d (Q a) (Q b) (gram a) (gram b) ?_
        rw [hfar] at h
        exact h
      have ov : ovl φ ⟨j, hj⟩ a b ≤ -δ := by
        unfold ovl
        rw [hφv]
        exact (feat_overlap (Q a) (Q b) j (hquad j hj)).le.trans le
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j : p => if ovl φ j a b ≤ -δ then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨j, hj⟩))
      rw [if_pos ov]
    have cpr : ∀ a, Continuous fun z => pr w (T z) a := fun a => by
      unfold pr total
      exact Continuous.div (continuous_const.mul (cT a).rexp)
        (continuous_finsetSum _ fun b _ => continuous_const.mul (cT b).rexp)
        fun z => (total_pos (T z) wpos).ne'
    have bounded : ∀ (P : N → N → Prop) [DecidableRel P],
        Integrable (fun z => apart (pr w (T z)) P) ν := by
      intro P _
      have c : Continuous fun z => apart (pr w (T z)) P := by
        unfold apart
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          ((cpr a).mul (cpr b)).mul continuous_const
      refine (integrable_const (1 : ℝ)).mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      have h := apart_bounds (pr_nonneg (T z) wpos) (pr_sum (T z) wpos) P
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    have iapart : Integrable (fun z => apart (gib β (T z) A Dm) far) ν := by
      simp only [eqf]
      exact bounded far
    have ij : ∀ j : p, Integrable (fun z => rep w (T z) (pairs φ j δ)) ν := fun j => by
      simp only [e1]
      exact bounded _
    refine (integral_mono iapart (integrable_finsetSum _ fun j _ => ij j) pt).trans ?_
    rw [integral_finsetSum _ fun j _ => ij j]
    have each : ∀ j : p, ∫ z, rep w (T z) (pairs φ j δ) ∂ν ≤ ε := fun j => by
      rw [integral_prod _ (ij j)]
      exact hpos st sts N w wpos (fun j => (Fin j.1.n → d) × Bool) φ unit j
    refine (Finset.sum_le_sum fun j _ => each j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have big := interpolate (m := m) β0.le γ0.le K R hR Q gram Y hY far near ν T cT t it ht hbad
  -- the data side
  have cq : ∀ X : Matrix m d ℝ,
      Continuous fun q : Matrix d s ℝ × Matrix m s ℝ => √(sqn (X * q.1 - q.2)) := fun X => by
    unfold sqn
    fun_prop
  have pick : ∀ X : Matrix m d ℝ, ∃ q ∈ Ω, ∀ q' ∈ Ω,
      √(sqn (X * q.1 - q.2)) ≤ √(sqn (X * q'.1 - q'.2)) := by
    intro X
    obtain ⟨q, hq, hmin⟩ := cΩ.exists_isMinOn neΩ (cq X).continuousOn
    exact ⟨q, hq, isMinOn_iff.1 hmin⟩
  choose r rΩ rmin using pick
  obtain ⟨f, hf⟩ : ∃ f : Matrix m d ℝ → ℝ,
      f = fun X => √(sqn (X * (r X).1 - (r X).2)) := ⟨_, rfl⟩
  have att : ∀ X, ∃ q ∈ Ω, f X = √(sqn (X * q.1 - q.2)) ∧
      ∀ q' ∈ Ω, √(sqn (X * q.1 - q.2)) ≤ √(sqn (X * q'.1 - q'.2)) := fun X =>
    ⟨r X, rΩ X, by rw [hf], rmin X⟩
  have f0 : ∀ X, 0 ≤ f X := fun X => by
    obtain ⟨q, _, h, _⟩ := att X
    rw [h]
    exact sqrt_nonneg _
  have lip : ∀ X X' : Matrix m d ℝ, |f X - f X'| ≤ L * √(sqn (X - X')) := by
    have one : ∀ X X' : Matrix m d ℝ, f X - f X' ≤ L * √(sqn (X - X')) := by
      intro X X'
      obtain ⟨q1, hq1, h1, _⟩ := att X'
      obtain ⟨q, _, h2, h3⟩ := att X
      have a := h3 q1 hq1
      have e : X * q1.1 - q1.2 = (X' * q1.1 - q1.2) + (X - X') * q1.1 := by
        rw [Matrix.sub_mul]
        abel
      have b := sqrt_sqn_add_le (X' * q1.1 - q1.2) ((X - X') * q1.1)
      rw [← e] at b
      have c : √(sqn ((X - X') * q1.1)) ≤ √τ * √(sqn (X - X')) := by
        rw [← sqrt_mul τ0, mul_comm τ]
        refine sqrt_le_sqrt ((sqn_mul_le_sqn _ _).trans_eq ?_)
        rw [hτ, sqn_of_gram (hΩ q1 hq1).1]
      have split : L * √(sqn (X - X')) = √τ * √(sqn (X - X')) + √(sqn (X - X')) := by
        rw [hL]
        ring
      have := sqrt_nonneg (sqn (X - X'))
      linarith
    intro X X'
    refine abs_sub_le_iff.2 ⟨one X X', ?_⟩
    have h := one X' X
    have e : sqn (X' - X) = sqn (X - X') := by rw [← neg_sub, sqn_neg]
    rwa [e] at h
  have cf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun X => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun X' => lip X' X) ?_
    have c : Continuous fun X' : Matrix m d ℝ => L * √(sqn (X' - X)) := by
      unfold sqn
      fun_prop
    have h := c.tendsto X
    rwa [sub_self, sqn_zero, sqrt_zero, mul_zero] at h
  have conc := concentrates (m := m) (d := d) L0 lip
  have sets : {X : Matrix m d ℝ | ∃ q ∈ Ω, sqn (X * q.1 - q.2) ≤ κ ^ 2 * n} =
      {X | f X ≤ κ * √n} := by
    ext X
    obtain ⟨q, hq, h1, h2⟩ := att X
    have r : √(κ ^ 2 * n) = κ * √n := by rw [sqrt_mul (sq_nonneg _), sqrt_sq κ0.le]
    constructor
    · rintro ⟨q', hq', h⟩
      change f X ≤ κ * √n
      rw [h1, ← r]
      exact (h2 q' hq').trans (sqrt_le_sqrt h)
    · intro h
      change f X ≤ κ * √n at h
      rw [h1, ← r] at h
      exact ⟨q, hq, (sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg _) n0.le)).1 h⟩
  obtain ⟨μ, hμ⟩ : ∃ z, z = ∫ X, f X ∂(gmat m d) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := hμ ▸ integral_nonneg f0
  have mean : μ ≤ κ * √n + 3 * L * √(κ * n) := by
    rw [hμ]
    refine conc.2.2 {X | f X ≤ κ * √n} (κ * √n) (κ * n)
      (isClosed_le cf continuous_const).measurableSet (mul_pos κ0 n0) (fun X h => h) ?_
    rw [← sets]
    exact hprob
  have i1 : Integrable f (gmat m d) := conc.1.integrable one_le_two
  have i2 : Integrable (fun X => f X ^ 2) (gmat m d) := conc.1.integrable_sq
  have second : ∫ X, f X ^ 2 ∂(gmat m d) ≤ (1 + 3 * L) ^ 2 * κ * n + 4 * L ^ 2 := by
    have ex : ∫ X, (f X - μ) ^ 2 ∂(gmat m d) = (∫ X, f X ^ 2 ∂(gmat m d)) - μ ^ 2 := by
      have e : (fun X => (f X - μ) ^ 2) = fun X => f X ^ 2 - 2 * μ * f X + μ ^ 2 := by
        funext X
        ring
      have j : Integrable (fun X => f X ^ 2 - 2 * μ * f X) (gmat m d) := i2.sub (i1.const_mul _)
      rw [e, integral_add j (integrable_const _), integral_sub i2 (i1.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul, ← hμ]
      ring
    have var := conc.2.1
    rw [← hμ, ex] at var
    have h1 : κ * √n ≤ √(κ * n) := by
      rw [sqrt_mul κ0.le]
      exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by nlinarith)) (sqrt_nonneg _)
    have h2 : μ ≤ (1 + 3 * L) * √(κ * n) := by
      have e : (1 + 3 * L) * √(κ * n) = √(κ * n) + 3 * L * √(κ * n) := by ring
      linarith
    have h3 := pow_le_pow_left₀ μ0 h2 2
    rw [mul_pow, sq_sqrt (mul_nonneg κ0.le n0.le), ← mul_assoc] at h3
    linarith
  obtain ⟨Fd, Fd0, iFd, eFd, bFd⟩ := operator_bound m d
  have XQ : ∀ (X : Matrix m d ℝ) (a : N), sqn (X * Q a) ≤ Fd X * τ := fun X a => by
    have h := bFd s X (Q a)
    rwa [sqn_of_gram (gram a), ← hτ] at h
  have low1 : ∀ X : Matrix m d ℝ, lowX Q Y X ≤ 3 * f X ^ 2 + 3 * ξ ^ 2 * (Fd X + n) := by
    intro X
    obtain ⟨q, hq, h1, _⟩ := att X
    obtain ⟨c, hc, d1, d2⟩ := Ncov q hq
    have eQ : Q ⟨c, hc⟩ = c.1 := by rw [hQv]
    have eY : Y ⟨c, hc⟩ = c.2 := by rw [hYv]
    have le : lowX Q Y X ≤ sqn (X * c.1 - c.2) := by
      unfold lowX
      rw [← eQ, ← eY]
      exact low_le (fun a => sqn (X * Q a - Y a)) ⟨c, hc⟩
    have split : X * c.1 - c.2 = (X * q.1 - q.2) + -(X * (q.1 - c.1)) + (q.2 - c.2) := by
      rw [Matrix.mul_sub]
      abel
    have h3 := sqn_three (X * q.1 - q.2) (-(X * (q.1 - c.1))) (q.2 - c.2)
    rw [← split, sqn_neg] at h3
    have h4 : sqn (X * (q.1 - c.1)) ≤ Fd X * ξ ^ 2 :=
      (bFd s X _).trans (mul_le_mul_of_nonneg_left d1 (Fd0 X))
    have h5 : sqn (X * q.1 - q.2) = f X ^ 2 := by rw [h1, sq_sqrt (sqn_nonneg _)]
    have e : 3 * ξ ^ 2 * (Fd X + n) = 3 * (Fd X * ξ ^ 2) + 3 * (ξ ^ 2 * n) := by ring
    linarith
  have lX : ∫ X, lowX Q Y X ∂(gmat m d) ≤
      3 * ((1 + 3 * L) ^ 2 * κ * n + 4 * L ^ 2) + 3 * ξ ^ 2 * ((65 + 64 * Cd1) * n) := by
    have il : Integrable (lowX Q Y) (gmat m d) := integrable_lowX Q Y hY iFd XQ
    have j1 : Integrable (fun X => 3 * f X ^ 2) (gmat m d) := i2.const_mul _
    have j2 : Integrable (fun X => 3 * ξ ^ 2 * (Fd X + n)) (gmat m d) :=
      (iFd.add (integrable_const _)).const_mul _
    have j : Integrable (fun X => 3 * f X ^ 2 + 3 * ξ ^ 2 * (Fd X + n)) (gmat m d) := j1.add j2
    refine (integral_mono il j low1).trans ?_
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul,
      integral_add iFd (integrable_const _), integral_const, probReal_univ, one_smul]
    refine add_le_add (mul_le_mul_of_nonneg_left second (by norm_num))
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← hn] at eFd
    have e : (65 + 64 * Cd1) * n = 64 * (n + Cd1 * n) + n := by ring
    linarith
  -- the field side
  obtain ⟨Fs, Fs0, iFs, _, bFs⟩ := operator_bound m s
  have GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ := fun G => sqnR ▸ bFs s G R
  obtain ⟨μζ, hμζ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Icc (1 : ℝ) 2) := ⟨_, rfl⟩
  have pζ : IsProbabilityMeasure μζ := by
    rw [hμζ]
    infer_instance
  rw [← hμζ] at big
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = ∫ ζ, ∫ q, lowE R Q Y ζ q ∂((gmat m s).prod (gmat d s)) ∂μζ := ⟨_, rfl⟩
  have joint : Integrable (fun q : (Matrix m s ℝ × Matrix d s ℝ) × ℝ => lowE R Q Y q.2 q.1)
      (((gmat m s).prod (gmat d s)).prod μζ) := by
    have dom0 : Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ => Fs q.1 * τ + C ^ 2 * n)
        ((gmat m s).prod (gmat d s)) :=
      ((iFs.comp_fst (gmat d s)).mul_const τ).add (integrable_const _)
    have dom : Integrable (fun q : (Matrix m s ℝ × Matrix d s ℝ) × ℝ =>
        Fs q.1.1 * τ + C ^ 2 * n) (((gmat m s).prod (gmat d s)).prod μζ) := dom0.comp_fst μζ
    have c : Continuous fun q : (Matrix m s ℝ × Matrix d s ℝ) × ℝ => lowE R Q Y q.2 q.1 :=
      Continuous.comp (g := fun x : ℝ × (Matrix m s ℝ × Matrix d s ℝ) => lowE R Q Y x.1 x.2)
        (f := fun q : (Matrix m s ℝ × Matrix d s ℝ) × ℝ => (q.2, q.1))
        (continuous_lowE R Q Y) (continuous_snd.prodMk continuous_fst)
    refine dom.mono' c.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    have h := lowE_bounds R Q Y hY GR q.2 q.1
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  obtain ⟨W, hW⟩ : ∃ W : Matrix m s ℝ × Matrix d s ℝ → ℝ,
      W = fun q => ∫ ζ, lowE R Q Y ζ q ∂μζ := ⟨_, rfl⟩
  have iW : Integrable W ((gmat m s).prod (gmat d s)) := by
    rw [hW]
    exact joint.integral_prod_left
  have EW : ∫ q, W q ∂((gmat m s).prod (gmat d s)) = E := by
    rw [hE, hW]
    exact integral_integral_swap (f := fun q ζ => lowE R Q Y ζ q) joint
  have upper : ∫ G, ∫ H, sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) ''
      (Ω ×ˢ contractions m s)) ∂(gmat d s) ∂(gmat m s) ≤ 4 * E + 8 * σ := by
    have pt : ∀ (G : Matrix m s ℝ) (H : Matrix d s ℝ),
        sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) '' (Ω ×ˢ contractions m s)) ≤
          4 * W (G, H) + 8 * σ := by
      intro G H
      have h : ∀ᵐ ζ ∂μζ,
          sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) '' (Ω ×ˢ contractions m s)) ≤
            4 * lowE R Q Y ζ (G, H) + 8 * σ := by
        rw [hμζ]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ζ hζ
        rw [hσ]
        exact inf_le_low Ω G R H Q Y mem hζ.1 hζ.2
      have il : Integrable (fun ζ => lowE R Q Y ζ (G, H)) μζ := by
        have c : Continuous fun ζ => lowE R Q Y ζ (G, H) :=
          Continuous.comp (g := fun x : ℝ × (Matrix m s ℝ × Matrix d s ℝ) => lowE R Q Y x.1 x.2)
            (f := fun ζ : ℝ => (ζ, (G, H))) (continuous_lowE R Q Y)
            (Continuous.prodMk_left (G, H))
        refine (integrable_const (Fs G * τ + C ^ 2 * n)).mono' c.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ζ => ?_)
        have b := lowE_bounds R Q Y hY GR ζ (G, H)
        rw [Real.norm_of_nonneg b.1]
        exact b.2
      have j : Integrable (fun ζ => 4 * lowE R Q Y ζ (G, H) + 8 * σ) μζ :=
        (il.const_mul 4).add (integrable_const _)
      have h' := integral_mono_ae (integrable_const _) j h
      rw [integral_const, probReal_univ, one_smul, integral_add (il.const_mul 4)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at h'
      rw [hW]
      exact h'
    have g0 : ∀ (G : Matrix m s ℝ) (H : Matrix d s ℝ), 0 ≤
        sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) '' (Ω ×ˢ contractions m s)) :=
      fun G H => Real.sInf_nonneg fun y ⟨z, _, e⟩ => e ▸ sqn_nonneg _
    have j : Integrable (fun q => 4 * W q + 8 * σ) ((gmat m s).prod (gmat d s)) :=
      (iW.const_mul 4).add (integrable_const _)
    have inner : ∀ᵐ G ∂(gmat m s), ∫ H, sInf ((fun z => sqn (G * R - z.1.2 - z.2 * Hᵀ * z.1.1)) ''
        (Ω ×ˢ contractions m s)) ∂(gmat d s) ≤ ∫ H, (4 * W (G, H) + 8 * σ) ∂(gmat d s) := by
      filter_upwards [iW.prod_right_ae] with G hG
      have k : Integrable (fun H => 4 * W (G, H) + 8 * σ) (gmat d s) :=
        (hG.const_mul 4).add (integrable_const _)
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun H => g0 G H) k
        (Filter.Eventually.of_forall fun H => pt G H)
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun G => integral_nonneg (g0 G))
      j.integral_prod_left inner).trans_eq ?_
    rw [← integral_prod _ j, integral_add (iW.const_mul 4) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, EW]
  -- the arithmetic
  have lN : log (Fintype.card N) ≤ c1 * n := by
    have cN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    have h0 : (Fintype.card N : ℝ) ≤ (1 + 4 * R0 / ξ) ^
        ((Fintype.card d + Fintype.card m) * Fintype.card s) := by
      rw [Fintype.card_coe]
      exact Ncard
    have h := log_le_log cN h0
    rw [log_pow] at h
    refine h.trans ?_
    have e : ((((Fintype.card d + Fintype.card m) * Fintype.card s : ℕ)) : ℝ) =
        (Fintype.card d + n) * σ := by
      push_cast
      rw [hn, hσ]
    rw [e, hc1]
    have h2 : (Fintype.card d + n) * σ ≤ (Cd1 + 1) * σ * n := by
      have e2 : (Cd1 + 1) * σ * n = (Cd1 * n + n) * σ := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (by linarith) σ0
    refine (mul_le_mul_of_nonneg_right h2 (log_nonneg base)).trans_eq ?_
    ring
  have tbound : ∫ z, t z ∂ν ≤ c3 * √n := by
    have e : ∫ z, t z ∂ν = ∫ g, reach (tensor φ D) st g ∂(gv ((k : p × Fin D) × M k)) := by
      rw [ht', hν]
      rw [integral_fun_snd (reach (tensor φ D) st), probReal_univ, one_smul]
    rw [e]
    refine ir.2.trans ?_
    have cN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    have rt : √n * √n = n := mul_self_sqrt n0.le
    have r0 : 0 < √n := sqrt_pos.2 n0
    have h1 : (log (2 * Fintype.card N) + √n ^ 2 / 2) / √n ≤ (c1 + 3 / 2) * √n := by
      rw [div_le_iff₀ r0, mul_assoc, rt, sq_sqrt n0.le, log_mul two_ne_zero cN.ne']
      have l2 : log 2 ≤ 1 := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have e : (c1 + 3 / 2) * n = c1 * n + 3 / 2 * n := by ring
      linarith
    have e2 : c3 * √n = 2 * st * (Fintype.card (p × Fin D) * ((c1 + 3 / 2) * √n)) := by
      rw [hc3]
      ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      (mul_nonneg zero_le_two st0)
  rw [← hτ, ← hσ, ← hn, ← hE] at big
  have H2 : 4 * (τ * (2 * (64 * (n + σ)) + 64 * (n + Fintype.card d)) + C ^ 2 * n) ≤ c2 * n := by
    have h1 : 2 * (64 * (n + σ)) + 64 * (n + Fintype.card d) ≤ 256 * n + 64 * (1 + Cd1) * n := by
      have e : 64 * (1 + Cd1) * n = 64 * (n + Cd1 * n) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 τ0
    have e : c2 * n = 4 * (τ * (256 * n + 64 * (1 + Cd1) * n) + C ^ 2 * n) := by
      rw [hc2]
      ring
    linarith
  have B0 : 0 ≤ (p.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) ε0.le
  have A1 : 4 * (c1 * n) ≤ β * e * n / 8 := by
    have := mul_le_mul_of_nonneg_right βc n0.le
    linarith
  have A2 : 8 * (c3 * √n) ≤ β * e * n / 8 := by
    have h1 : 64 * c3 ≤ √n * e := (div_le_iff₀ e0).1 mc3
    have h2 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg n)
    have e1 : √n * e * √n = e * n := by
      rw [mul_right_comm, mul_self_sqrt n0.le, mul_comm]
    have h3 : e * n ≤ β * e * n :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left e0.le β1) n0.le
    have e2 : 64 * c3 * √n = 64 * (c3 * √n) := by ring
    linarith
  have A3 : β * (6 * (1 + 3 * L) ^ 2 * κ * n) ≤ β * e * n / 8 := by
    have h : 6 * (1 + 3 * L) ^ 2 * κ ≤ e / 8 := by
      have e1 : κ * (48 * (1 + 3 * L) ^ 2) = 8 * (6 * (1 + 3 * L) ^ 2 * κ) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h n0.le) β0.le
    have e1 : β * (e / 8 * n) = β * e * n / 8 := by ring
    linarith
  have A4 : β * (6 * ξ ^ 2 * (65 + 64 * Cd1) * n) ≤ β * e * n / 8 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ n0.le) β0.le
    have e1 : β * (e / 8 * n) = β * e * n / 8 := by ring
    linarith
  have A5 : β * (24 * L ^ 2 + 2 * σ * τ + 8 * σ) ≤ β * e * n / 8 := by
    have h : 24 * L ^ 2 + 2 * σ * τ + 8 * σ ≤ e * n / 8 := by linarith
    have := mul_le_mul_of_nonneg_left h β0.le
    have e1 : β * (e * n / 8) = β * e * n / 8 := by ring
    linarith
  have A6 : β * (4 * β * γ * (c2 * n)) ≤ β * e * n / 8 := by
    have h : 4 * β * γ * c2 ≤ e / 8 := by
      have e1 : γ * (32 * β * (c2 + 1)) = e := by
        rw [hγ]
        exact div_mul_cancel₀ _ (by positivity)
      have e2 : γ * (32 * β * (c2 + 1)) = 8 * (4 * β * γ * c2) + 32 * (β * γ) := by ring
      have := mul_nonneg β0.le γ0.le
      linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h n0.le) β0.le
    have e1 : β * (e / 8 * n) = β * e * n / 8 := by ring
    have e2 : 4 * β * γ * c2 * n = 4 * β * γ * (c2 * n) := by ring
    rw [e2] at this
    linarith
  have A7 : β * (6 * β * τ * (p.card * ε) * (c2 * n)) ≤ β * e * n / 8 := by
    have h : 6 * β * τ * (p.card * ε) * c2 ≤ e / 8 := by
      have e1 : ε * ((48 * β * τ * c2 + 1) * (p.card + 1)) = e := by
        rw [hε]
        exact div_mul_cancel₀ _ den.ne'
      have e2 : ε * ((48 * β * τ * c2 + 1) * (p.card + 1)) =
          8 * (6 * β * τ * (p.card * ε) * c2) + ε * (48 * β * τ * c2 + p.card + 1) := by ring
      have : 0 ≤ ε * (48 * β * τ * c2 + p.card + 1) := mul_nonneg ε0.le (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h n0.le) β0.le
    have e1 : β * (e / 8 * n) = β * e * n / 8 := by ring
    have e2 : 6 * β * τ * (p.card * ε) * c2 * n = 6 * β * τ * (p.card * ε) * (c2 * n) := by ring
    rw [e2] at this
    linarith
  have fac : 0 ≤ β ^ 2 / 2 * (2 * γ + 3 * τ * (p.card * ε)) := by
    have := mul_nonneg (mul_nonneg zero_le_three τ0) B0
    exact mul_nonneg (by positivity) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left H2 fac
  have h3 := mul_le_mul_of_nonneg_left lX (show 0 ≤ β / 2 by linarith)
  have e4 : 4 * (β ^ 2 / 2 * (2 * γ + 3 * τ * (p.card * ε)) * (c2 * n)) =
      β * (4 * β * γ * (c2 * n)) + β * (6 * β * τ * (p.card * ε) * (c2 * n)) := by ring
  have e5 : 4 * (β / 2 * (3 * ((1 + 3 * L) ^ 2 * κ * n + 4 * L ^ 2) +
        3 * ξ ^ 2 * ((65 + 64 * Cd1) * n))) =
      β * (6 * (1 + 3 * L) ^ 2 * κ * n) + β * (6 * ξ ^ 2 * (65 + 64 * Cd1) * n) +
        β * (24 * L ^ 2) := by ring
  have e6 : β * (24 * L ^ 2 + 2 * σ * τ + 8 * σ) =
      β * (24 * L ^ 2) + 4 * (β * σ * τ / 2) + β * (8 * σ) := by ring
  have total : β * (4 * E + 8 * σ) ≤ β * (e * n) := by
    have e7 : β * (4 * E + 8 * σ) = 4 * (β * E) + β * (8 * σ) := by ring
    have e8 : β * (e * n) = β * e * n := by ring
    have pos : 0 ≤ β * e * n := mul_nonneg (mul_nonneg β0.le e0.le) n0.le
    linarith
  exact upper.trans (le_of_mul_le_mul_left total β0)

end Access.Hull

#print axioms Access.Hull.inf_le_low
#print axioms Access.Hull.common_rotation
