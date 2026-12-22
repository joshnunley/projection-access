import Spread
import Slim
import Achieve
import Scalar
import Fields
import Loss
import Stable

/-! Theorem 1 of the paper, attainment by a Lipschitz procedure, which is therefore noise-stable,
and the lower bound of Theorem 3 for noise-stable procedures. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Real
open scoped ENNReal Matrix.Norms.Frobenius

namespace Access

open Access.Exposure Access.Grove Access.Near Simulate

/-- The distance from one to a correlation and to its noise. -/
noncomputable def drift (ρ : ℝ) : ℝ := (1 - ρ) + √(1 - ρ ^ 2)

lemma drift_tendsto : Tendsto drift (𝓝[<] 1) (𝓝 0) := by
  have h : Continuous drift := by unfold drift; fun_prop
  have := h.tendsto 1
  rw [show drift 1 = 0 by simp [drift]] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma big_drift {n d : ℕ} {K ρ : ℝ} (hρ : ρ ≤ 1) {X Y : Matrix (Fin n) (Fin d) ℝ} (h : Big K X)
    (h' : Big K Y) : Big (drift ρ * K) (X - (ρ • X + √(1 - ρ ^ 2) • Y)) := by
  have e : X - (ρ • X + √(1 - ρ ^ 2) • Y) = (1 - ρ) • X - √(1 - ρ ^ 2) • Y := by module
  have h0 : 0 ≤ 1 - ρ := by linarith
  have h1 := Real.sqrt_nonneg (1 - ρ ^ 2)
  rw [e]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [Matrix.sub_mulVec, smul_mulVec, smul_mulVec]
    refine (nm_sub_le _ _).trans ?_
    rw [nm_smul, nm_smul, abs_of_nonneg h0, abs_of_nonneg h1, drift]
    have h2 := mul_le_mul_of_nonneg_left (h.fwd x) h0
    have h3 := mul_le_mul_of_nonneg_left (h'.fwd x) h1
    linarith
  · rw [transpose_sub, transpose_smul, transpose_smul, Matrix.sub_mulVec, smul_mulVec, smul_mulVec]
    refine (nm_sub_le _ _).trans ?_
    rw [nm_smul, nm_smul, abs_of_nonneg h0, abs_of_nonneg h1, drift]
    have h2 := mul_le_mul_of_nonneg_left (h.bwd y) h0
    have h3 := mul_le_mul_of_nonneg_left (h'.bwd y) h1
    linarith

/-- Two orthonormal frames are at bounded distance. -/
lemma frames_far {d r : ℕ} {Q Q' : Matrix (Fin d) (Fin r) ℝ} (h : Qᵀ * Q = 1) (h' : Q'ᵀ * Q' = 1) :
    ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 ≤ 4 * r := by
  have size : ∀ Q : Matrix (Fin d) (Fin r) ℝ, Qᵀ * Q = 1 → ∑ i, ∑ j, Q i j ^ 2 = r := by
    intro Q h
    rw [Finset.sum_comm]
    have : ∀ j : Fin r, ∑ i, Q i j ^ 2 = 1 := fun j => by
      have h1 := congrFun (congrFun h j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      simpa only [transpose_apply, sq] using h1
    simp [this]
  calc ∑ i, ∑ j, (Q i j - Q' i j) ^ 2 ≤ ∑ i, ∑ j, (2 * Q i j ^ 2 + 2 * Q' i j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          nlinarith [sq_nonneg (Q i j + Q' i j)]
    _ = 4 * r := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [size Q h, size Q' h']; ring

/-- A map into frames which is uniformly continuous on likely events has a small change under
small noise. -/
theorem defect_le {n d r : ℕ} {Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hQ : Measurable Q) (hO : ∀ X, (Q X)ᵀ * Q X = 1) {G B : Set (Matrix (Fin n) (Fin d) ℝ)}
    (hG : MeasurableSet G) (hB : MeasurableSet B) {K ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hbig : ∀ X ∉ B, Big K X)
    (hc : ∀ X ∈ G, ∀ Y ∈ G, Big (drift ρ * K) (X - Y) → X ∉ B →
      ∑ i, ∑ j, (Q X i j - Q Y i j) ^ 2 ≤ c) :
    defect Q ρ ≤ ENNReal.ofReal c + ENNReal.ofReal (4 * r) *
      (gmat (Fin n) (Fin d) Gᶜ + gmat (Fin n) (Fin d) B + gmat (Fin n) (Fin d) Gᶜ +
        gmat (Fin n) (Fin d) B) := by
  set μ := gmat (Fin n) (Fin d) with hμ
  obtain ⟨blur, hblur⟩ : ∃ f : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ →
      Matrix (Fin n) (Fin d) ℝ, f = fun p => ρ • p.1 + √(1 - ρ ^ 2) • p.2 := ⟨_, rfl⟩
  have mb : Measurable blur := by
    rw [hblur]
    exact measurable_matrix fun i j => ((measurable_entry measurable_fst i j).const_mul ρ).add
      ((measurable_entry measurable_snd i j).const_mul _)
  have law : (μ.prod μ).map blur = μ := by
    have h1 := Access.Hull.map_combine (m := Fin n) (t := Fin d) ρ (√(1 - ρ ^ 2)) 1 (by
      rw [Real.sq_sqrt (by nlinarith)]; ring)
    rw [hblur]
    refine h1.trans ?_
    have e : (fun Z : Matrix (Fin n) (Fin d) ℝ => (1 : ℝ) • Z) = id := by
      funext Z; exact one_smul _ _
    rw [e, Measure.map_id]
  obtain ⟨Bad, hBad⟩ : ∃ S : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ),
      S = Prod.fst ⁻¹' Gᶜ ∪ Prod.fst ⁻¹' B ∪ blur ⁻¹' Gᶜ ∪ Prod.snd ⁻¹' B := ⟨_, rfl⟩
  have mBad : MeasurableSet Bad := by
    rw [hBad]
    exact (((hG.compl.preimage measurable_fst).union (hB.preimage measurable_fst)).union
      (hG.compl.preimage mb)).union (hB.preimage measurable_snd)
  have point : ∀ z : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ,
      ENNReal.ofReal (∑ i, ∑ j, (Q z.1 i j - Q (ρ • z.1 + √(1 - ρ ^ 2) • z.2) i j) ^ 2) ≤
        ENNReal.ofReal c + Bad.indicator (fun _ => ENNReal.ofReal (4 * r)) z := by
    intro z
    by_cases hz : z ∈ Bad
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_of_le zero_le
        (ENNReal.ofReal_le_ofReal (frames_far (hO _) (hO _)))
    · refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal ?_) zero_le
      rw [hBad] at hz
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not, hblur] at hz
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
      exact hc _ h1 _ h3 (big_drift hρ1 (hbig _ h2) (hbig _ h4)) h2
  have mf : Measurable fun z : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ =>
      ENNReal.ofReal (∑ i, ∑ j, (Q z.1 i j - Q (ρ • z.1 + √(1 - ρ ^ 2) • z.2) i j) ^ 2) := by
    have a : Measurable fun z : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ => Q z.1 :=
      hQ.comp measurable_fst
    have b : Measurable fun z : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin d) ℝ =>
        Q (ρ • z.1 + √(1 - ρ ^ 2) • z.2) := by
      have := hQ.comp mb
      rwa [hblur] at this
    exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        ((measurable_entry a i j).sub (measurable_entry b i j)).pow_const 2)
  have bad : (μ.prod μ) Bad ≤ μ Gᶜ + μ B + μ Gᶜ + μ B := by
    rw [hBad]
    have p1 : ∀ S : Set (Matrix (Fin n) (Fin d) ℝ), MeasurableSet S →
        (μ.prod μ) (Prod.fst ⁻¹' S) = μ S := fun S hS =>
      (measurePreserving_fst (μ := μ) (ν := μ)).measure_preimage hS.nullMeasurableSet
    have p2 : (μ.prod μ) (Prod.snd ⁻¹' B) = μ B :=
      (measurePreserving_snd (μ := μ) (ν := μ)).measure_preimage hB.nullMeasurableSet
    have p3 : (μ.prod μ) (blur ⁻¹' Gᶜ) = μ Gᶜ := by
      rw [← Measure.map_apply mb hG.compl, law]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (p1 _ hG.compl).le (p1 _ hB).le))
        p3.le)) p2.le)
  unfold defect
  rw [← hμ, ← lintegral_prod _ mf.aemeasurable]
  refine (lintegral_mono point).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const mBad]
  exact add_le_add le_rfl (mul_le_mul' le_rfl bad)

/-- **Theorem 1, attainment by a Lipschitz and noise-stable procedure.** Every law of the region is
fitted to any fixed accuracy, with probability tending to one, by deterministic procedures with
a fixed number of rounds and `r` columns per request. On sets of probability tending to one they
are `O(d^{-1/2})`-Lipschitz, they are noise-stable, and they can be run with `o(nd)` scalar linear
measurements. -/
theorem stable_attained {r : ℕ} {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    (hr : ∀ k, r ≤ d k) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) r r)
      (G : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ)) (C : ℝ),
      (∀ k, MeasurableSet (G k)) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ) atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, ∀ X ∈ G k, ∀ Y ∈ G k,
        √(∑ i, ∑ j, ((P k).output m () X i j - (P k).output m () Y i j) ^ 2) ≤
          C / √(d k) * √(∑ i, ∑ j, (X i j - Y i j) ^ 2)) ∧
      Tendsto (fun ρ => limsup (fun k => defect (fun X => (P k).output m () X) ρ) atTop)
        (𝓝[<] 1) (𝓝 0) ∧
      (∃ (q : ℕ → ℕ) (S : ∀ k, Multi.Survey Unit (n k) (d k) r),
        Tendsto (fun k => (q k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
          ∀ k X, (S k).output (q k) () X = (P k).output m () X) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ W2 ((P k).fitted m ((), X)) ν}) atTop (𝓝 0) := by
  obtain ⟨hνP, hν'⟩ := hν
  obtain ⟨ν₁, h1, h2⟩ := hν' (ENNReal.ofReal (ε / 4)) (by simpa using by positivity)
  have hP₁ := outputs_prob ν₁ h1
  obtain ⟨m, hm⟩ := outputs_rounds h1
  obtain ⟨w, p, -, ⟨q⟩, hp⟩ := plan_exists hm (show 0 < ε / 4 by positivity)
  obtain ⟨ω, hfirm, hlaw⟩ := plan_run p h hu hr
  obtain ⟨P, hP⟩ : ∃ P : ∀ k, Procedure Unit (n k) (d k) r r,
      ∀ k, P k = (q.procedure (n k) (hr k)).fix (ω k) := ⟨_, fun _ => rfl⟩
  have e1 : ∀ k X, (P k).output m () X = p.finish fun j => (p.dirs (ω k) X j).2 := by
    intro k X
    rw [← p.output_eq (hr k) (ω k) X, ← q.output_eq, hP]
    change (q.procedure (n k) (hr k)).frame (ω k, ((q.procedure (n k) (hr k)).fix (ω k)).replies
      () X m) = _
    rw [Procedure.fix_replies]; rfl
  obtain ⟨L, hL, hbig⟩ := big_event h hu
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (1 / 2) (u / 4) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨C, C0, hlip⟩ := finish_lip p q (D := u + 1) (c := c) hL.le (by positivity) c0
  obtain ⟨G, hG⟩ : ∃ G : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ),
      ∀ k, G k = {X | Big (L * √(n k)) X} ∩ {X | Firm p c (ω k) X} := ⟨_, fun _ => rfl⟩
  have mbig : ∀ k, MeasurableSet {X : Matrix (Fin (n k)) (Fin (d k)) ℝ | Big (L * √(n k)) X} :=
    fun k => Simulate.big_meas _
  have mG : ∀ k, MeasurableSet (G k) := fun k => by
    rw [hG]; exact (mbig k).inter (firm_meas p (ω k) c)
  have rare : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ) atTop (𝓝 0) := by
    have hlim := hbig.add hfirm
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    rw [hG] at hX
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    exact hX ⟨hno.1, by rw [hc]; exact hno.2⟩
  have shape : ∀ᶠ k in atTop, 1 ≤ d k ∧ √(d k : ℝ) ≤ (u + 1) * √(n k) := by
    filter_upwards [h.eventually one_pos 1] with k hk
    have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
    have h2 := (abs_le.1 hk.2).2
    rw [Real.sqrt_div (Nat.cast_nonneg _), sub_le_iff_le_add,
      div_le_iff₀ (Real.sqrt_pos.2 hn)] at h2
    exact ⟨hk.1, h2.trans (le_of_eq (by ring))⟩
  have root : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), √(∑ i, ∑ j, M i j ^ 2) = ‖M‖ :=
    fun M => by rw [← frob_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨m, P, G, C * (u + 1), mG, rare, ?_, ?_, ?_, ?_⟩
  · filter_upwards [shape] with k hk X hX Y hY
    rw [hG] at hX hY
    have hn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.pos k)
    have hd : 0 < √(d k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk.1)
    have h3 := hlip (n k) (d k) (h.pos k) hk.2 (ω k) X Y ‖X - Y‖ (norm_nonneg _) hX.1 hY.1
      (big_frob _) hX.2 hY.2
    rw [← e1, ← e1] at h3
    have r1 := root ((P k).output m () X - (P k).output m () Y)
    have r2 := root (X - Y)
    simp only [Matrix.sub_apply] at r1 r2
    rw [r1, r2]
    refine h3.trans ?_
    have h4 : 1 / √(n k : ℝ) ≤ (u + 1) / √(d k : ℝ) := by
      rw [div_le_div_iff₀ hn hd, one_mul]; exact hk.2
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg C0 (norm_nonneg (X - Y)))
    calc C * (‖X - Y‖ / √(n k)) = C * ‖X - Y‖ * (1 / √(n k)) := by ring
      _ ≤ C * ‖X - Y‖ * ((u + 1) / √(d k)) := h5
      _ = _ := by ring
  · have bound : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), limsup (fun k =>
        defect (fun X => (P k).output m () X) ρ) atTop ≤
          ENNReal.ofReal ((C * L * drift ρ) ^ 2) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
      have dr : 0 ≤ drift ρ := add_nonneg (by linarith [hρ.2]) (Real.sqrt_nonneg _)
      have each : ∀ᶠ k in atTop, defect (fun X => (P k).output m () X) ρ ≤
          ENNReal.ofReal ((C * L * drift ρ) ^ 2) + ENNReal.ofReal (4 * r) *
            (gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ +
              gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X} +
              gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ +
              gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X}) := by
        filter_upwards [shape] with k hk
        have hn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.pos k)
        refine defect_le (Q := fun X => (P k).output m () X)
          ((P k).measurable_output m measurable_const measurable_id) (fun X => (P k).orth _)
          (mG k) (mbig k).compl hρ.1.le hρ.2.le (K := L * √(n k))
          (fun X hX => not_not.1 hX) fun X hX Y hY hXY hXB => ?_
        rw [hG] at hX hY
        have big : ∀ Z : Matrix (Fin (n k)) (Fin (d k)) ℝ, Z = X ∨ Z = Y →
            Big (L * √(n k)) Z := by
          rintro Z (rfl | rfl)
          exacts [hX.1, hY.1]
        have h3 := hlip (n k) (d k) (h.pos k) hk.2 (ω k) X Y (drift ρ * (L * √(n k)))
          (mul_nonneg dr (mul_nonneg hL.le hn.le)) (big X (Or.inl rfl)) (big Y (Or.inr rfl))
          hXY hX.2 hY.2
        rw [← e1, ← e1] at h3
        have h4 : C * (drift ρ * (L * √(n k)) / √(n k)) = C * L * drift ρ := by
          field_simp
        rw [h4] at h3
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [frob_sq] at h5
        simpa only [Matrix.sub_apply] using h5
      have lim : Tendsto (fun k => ENNReal.ofReal ((C * L * drift ρ) ^ 2) + ENNReal.ofReal (4 * r) *
          (gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ +
            gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X} +
            gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ +
            gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X})) atTop
          (𝓝 (ENNReal.ofReal ((C * L * drift ρ) ^ 2))) := by
        have h0 := (((rare.add hbig).add rare).add hbig)
        simp only [add_zero] at h0
        have h1 := (ENNReal.Tendsto.const_mul h0
          (Or.inr (ENNReal.ofReal_ne_top (r := 4 * r)))).const_add
            (ENNReal.ofReal ((C * L * drift ρ) ^ 2))
        simpa only [mul_zero, add_zero] using h1
      exact (limsup_le_limsup each).trans_eq lim.limsup_eq
    have small : Tendsto (fun ρ => ENNReal.ofReal ((C * L * drift ρ) ^ 2)) (𝓝[<] 1) (𝓝 0) := by
      have h0 := ENNReal.tendsto_ofReal ((drift_tendsto.const_mul (C * L)).pow 2)
      simpa using h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => bot_le) bound
  · choose S hS using fun k => Multi.survey_exists (P k) m
    exact ⟨_, S, questions_small h m r, fun k X => hS k () X⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlaw (ε / 2) (by positivity)) (fun _ => bot_le) fun k => measure_mono fun X hX => ?_
    rw [Set.mem_ofPred_eq] at hX ⊢
    by_contra hno
    rw [not_le] at hno
    have e2 : (P k).fitted m ((), X) =
        (p.procedure (n k) (hr k)).fitted m (ω k, X) := by
      change rowLaw (X * (P k).output m () X) =
        rowLaw (X * (p.procedure (n k) (hr k)).output m (ω k) X)
      rw [e1, p.output_eq (hr k) (ω k) X]
    rw [e2] at hX
    have : IsProbabilityMeasure (p.law u) :=
      Measure.isProbabilityMeasure_map (p.measurable_row u).aemeasurable
    have near : W2 (p.law u) ν < ENNReal.ofReal (ε / 2) := by
      refine (W2_triangle _ ν₁ _).trans_lt ?_
      rw [W2_symm ν₁ ν, show ε / 2 = ε / 4 + ε / 4 by ring,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp) hp h2
    have : W2 ((p.procedure (n k) (hr k)).fitted m (ω k, X)) ν < ENNReal.ofReal ε := by
      refine (W2_triangle _ (p.law u) _).trans_lt ?_
      have e3 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      rw [e3]
      exact ENNReal.add_lt_add hno near
    exact absurd hX (not_le.2 this)

/-- **Theorem 3, samples, lower bound for noise-stable procedures.** For small fixed `p`,
deterministic noise-stable procedures reach the score `u + (2√2/3 - η) √(p log (1/p))` with
probability tending to one. They can be run with `o(nd)` scalar linear measurements, so they are in
both classes of the paper. -/
theorem stable_score_lower {u : ℝ} (hu : 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ {n d : ℕ → ℕ}, Growing n d u → (∀ k, 1 ≤ d k) →
      ∃ (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) 1 1),
        Tendsto (fun ρ => limsup (fun k => defect (fun X => (P k).output m () X) ρ) atTop)
          (𝓝[<] 1) (𝓝 0) ∧
        (∃ (q : ℕ → ℕ) (S : ∀ k, Multi.Survey Unit (n k) (d k) 1),
          Tendsto (fun k => (q k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
            ∀ k X, (S k).output (q k) () X = (P k).output m () X) ∧
        Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
          {X | score p ((P k).fitted m ((), X)) < u + (2 * √2 / 3 - η) * gain p}) atTop (𝓝 0) := by
  filter_upwards [outputs_lower u (half_pos hη), small_range] with p h hp n d hg hd
  have hγ : 0 < gain p := Real.sqrt_pos.2 (mul_pos hp.1
    (Real.log_pos ((one_lt_div hp.1).2 hp.2)))
  obtain ⟨ν, hν, h1⟩ := h
  have := outputs_prob ν hν
  obtain ⟨m, P, -, -, -, -, -, stable, survey, h2⟩ := stable_attained hu hg hd
    (subset_closureW2 outputs_prob hν) (ε := η / 2 * gain p) (by positivity)
  refine ⟨m, P, stable, survey, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => zero_le) fun k => measure_mono fun X hX => ?_⟩
  simp only [Set.mem_ofPred_eq] at hX ⊢
  by_contra h3
  have : IsProbabilityMeasure ((P k).fitted m ((), X)) := rowLaw_prob (hg.pos k) _
  have i1 : Integrable (fun x : Fin 1 → ℝ => x 0) ((P k).fitted m ((), X)) :=
    rowLaw_integrable (hg.pos k) _
  have h4 := score_lipschitz (e := η / 2 * gain p) hp.1 hp.2.le i1 (by positivity)
    (((W2_symm _ _).le.trans (not_le.1 h3).le) : W2 ν ((P k).fitted m ((), X)) ≤ _)
  linarith

end Access

#print axioms Access.defect_le
#print axioms Access.stable_attained
#print axioms Access.stable_score_lower
