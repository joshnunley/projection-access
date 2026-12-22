import Protocol
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Simulation.lean.
/-! Few scalar questions about a Gaussian matrix can be replaced by few matrix products. This is the simulation theorem of
Zhang and Sun, Matrix-vector products suffice for quadratic adaptive queries, Theorem 10, without explicit rates. The proof
here is different: it bounds the operator norm with exponential moments on a finite grid. -/
open MeasureTheory ProbabilityTheory WithLp Set Filter Matrix
open scoped RealInnerProductSpace Topology ENNReal
open Access (Procedure Reply)
open Access.Exposure
noncomputable section
namespace Simulate
variable {n d : ℕ}

/-- The matrices with a bounded operator norm form a measurable set. -/
theorem big_meas (K : ℝ) : MeasurableSet {M : Matrix (Fin n) (Fin d) ℝ | Simulate.Big K M} := by
  have h1 : IsClosed {b : Mx n d | Simulate.Big K (mat b)} := by
    have e : {b : Mx n d | Simulate.Big K (mat b)} = (⋂ x, {b | Simulate.nm (mat b *ᵥ x) ≤ K * Simulate.nm x}) ∩ ⋂ y, {b | Simulate.nm ((mat b)ᵀ *ᵥ y) ≤ K * Simulate.nm y} := by
      ext b
      simp only [mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.fwd, h.bwd⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [e]
    have hc (i : Fin n) (l : Fin d) : Continuous fun b : Mx n d => mat b i l := (EuclideanSpace.proj (𝕜 := ℝ) (i, l)).continuous
    refine (isClosed_iInter fun x => isClosed_le ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).norm continuous_const).inter
      (isClosed_iInter fun y => isClosed_le ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).norm continuous_const)
    · change Continuous fun b : Mx n d => ∑ l, mat b i l * x l
      exact continuous_finsetSum _ fun l _ => (hc i l).mul continuous_const
    · change Continuous fun b : Mx n d => ∑ l, mat b l i * y l
      exact continuous_finsetSum _ fun l _ => (hc l i).mul continuous_const
  exact unmat_meas h1.measurableSet

/-- The exact answers of the machine are those of `Multi.tell`. -/
theorem reply_tell (R : Setup n d) (q : ℕ → Unit × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ) (hq : ∀ j y, R.Q j y = unmat (q j ((), y))) (ξ : ℕ → Cn n d) (N : ℕ) :
    Multi.tell q () (mat (R.X ξ)) N = R.reply (R.whole (zs ξ)) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Multi.tell, Setup.reply, ih, inner_tilt, hq, ← inner_unmat]; rfl

/-- The parameters: weights close to one and zero, a threshold and a number of rounds proportional to `N`. -/
theorem params {C₀ b ε : ℝ} (hC₀ : 0 < C₀) (hb : 0 < b) (hε : 0 < ε) : ∃ c s₀ η μ κ : ℝ, 0 < c ∧ 0 < s₀ ∧ c ^ 2 + s₀ ^ 2 = 1 ∧ 0 < η ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → (k:ℝ) ≤ κ * (N:ℝ) ^ 2 →
    0 < N ∧ (⌊μ * N⌋₊ : ℝ) ≤ ε * N ∧ (k:ℝ) < η * N / 2 / (c / s₀) ^ 2 * ⌊μ * N⌋₊ ∧
      2 * (2 * ((c / s₀) ^ 2 * (η * N / c ^ 2 + 1) + ⌊μ * N⌋₊ + η * N)) + 2 * ((2 - 2 * c) * (C₀ * N)) ≤ b * N := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 2) (b / (16 * C₀)) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_left _ _
  have d2 : δ * C₀ ≤ b / 16 := by
    have : δ ≤ b / (16 * C₀) := by rw [hδ]; exact min_le_right _ _
    calc δ * C₀ ≤ b / (16 * C₀) * C₀ := by gcongr
      _ = _ := by field_simp
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - δ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; linarith
  have c1 : 0 < 1 - c ^ 2 := by rw [hc]; nlinarith
  obtain ⟨s₀, hs⟩ : ∃ s₀, s₀ = √(1 - c ^ 2) := ⟨_, rfl⟩
  have s1 : 0 < s₀ := by rw [hs]; exact Real.sqrt_pos.2 c1
  have s2 : s₀ ^ 2 = 1 - c ^ 2 := by rw [hs]; exact Real.sq_sqrt c1.le
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (c / s₀) ^ 2 := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = b / (32 * (θ / c ^ 2 + 1)) := ⟨_, rfl⟩
  have e0 : 0 < η := by rw [hη]; positivity
  have e1 : η * (θ / c ^ 2 + 1) = b / 32 := by rw [hη]; field_simp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min ε (b / 32) := ⟨_, rfl⟩
  have m0 : 0 < μ := by rw [hμ]; positivity
  have m1 : μ ≤ ε := by rw [hμ]; exact min_le_left _ _
  have m2 : μ ≤ b / 32 := by rw [hμ]; exact min_le_right _ _
  refine ⟨c, s₀, η, μ, η * μ / (8 * θ), c0, s1, by rw [s2]; ring, e0, by positivity, max 1 (max ⌈2 / μ⌉₊ ⌈32 * θ / b⌉₊), fun N k hN hk => ?_⟩
  have N1 : 1 ≤ N := (le_max_left _ _).trans hN
  have N2 : 2 / μ ≤ N := Nat.ceil_le.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have N3 : 32 * θ / b ≤ N := Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have Np : (0:ℝ) < N := by exact_mod_cast N1
  have f1 : (⌊μ * N⌋₊ : ℝ) ≤ μ * N := Nat.floor_le (by positivity)
  have f2 : μ * N / 2 ≤ (⌊μ * N⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (μ * N)
    rw [div_le_iff₀ m0] at N2; linarith
  rw [div_le_iff₀ hb] at N3
  refine ⟨N1, f1.trans (by gcongr), hk.trans_lt ?_, ?_⟩
  · rw [← hθ]
    calc η * μ / (8 * θ) * (N:ℝ) ^ 2 < η * μ / (4 * θ) * (N:ℝ) ^ 2 := by
          have : η * μ / (4 * θ) * (N:ℝ) ^ 2 = 2 * (η * μ / (8 * θ) * (N:ℝ) ^ 2) := by field_simp; ring
          have h2 : 0 < η * μ / (8 * θ) * (N:ℝ) ^ 2 := by positivity
          linarith
      _ = η * N / 2 / θ * (μ * N / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  · rw [← hθ]
    have g1 : θ * (η * N / c ^ 2 + 1) + ⌊μ * N⌋₊ + η * N = η * (θ / c ^ 2 + 1) * N + θ + ⌊μ * N⌋₊ := by ring
    have g2 : (2 - 2 * c) * (C₀ * N) = 2 * (δ * C₀) * N := by rw [hc]; ring
    have g3 := mul_le_mul_of_nonneg_right d2 Np.le
    have g4 := mul_le_mul_of_nonneg_right m2 Np.le
    rw [g1, g2, e1]
    linarith

/-- **Few scalar questions can be replaced by few matrix products.** For all `C₀` and `ε` there is `κ` with this property. Let
`n + d ≤ C₀ N` and let `N` be large. Take any `k ≤ κ N²` adaptive scalar questions about a Gaussian matrix. A procedure with
independent coins and at most `ε N` rounds of products with single vectors on a second Gaussian matrix finds the exact
answers to all questions. The two matrices are coupled, and the operator norm of their difference is at most `ε √N`, except
with exponentially small probability. -/
theorem questions_by_products {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) : ∃ κ > 0, ∃ a > 0, ∃ N₀ : ℕ, ∀ N n d k : ℕ, N₀ ≤ N → (n : ℝ) + d ≤ C₀ * N → (k : ℝ) ≤ κ * (N : ℝ) ^ 2 →
    ∀ q : ℕ → Unit × (ℕ → ℝ) → Matrix (Fin n) (Fin d) ℝ, (∀ j, Measurable (q j)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (m : ℕ) (P : Procedure Ω n d 1 0) (D : Ω × Reply n d 1 → ℕ → ℝ)
        (Γ : Measure (Matrix (Fin n) (Fin d) ℝ × (Ω × Matrix (Fin n) (Fin d) ℝ))),
        Measurable D ∧ (m : ℝ) ≤ ε * N ∧ Γ.map Prod.fst = gmat (Fin n) (Fin d) ∧ Γ.map Prod.snd = ν.prod (gmat (Fin n) (Fin d)) ∧
        (∀ᵐ x ∂Γ, Multi.tell q () x.1 k = D (x.2.1, P.replies x.2.1 x.2.2 m)) ∧
        Γ {x | ¬ Simulate.Big (ε * √N) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(a * N))) := by
  obtain ⟨b, hb, a, ha, H⟩ := close hC₀ hε
  obtain ⟨c, s₀, η, μ, κ, hc, hs, hcs, hη, hκ, N₀, hN₀⟩ := params hC₀ hb hε
  refine ⟨κ, hκ, a, ha, N₀, fun N n d k hN hnd hk q hq => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := hN₀ N k hN hk
  have Np : (0:ℝ) < N := by exact_mod_cast p1
  obtain ⟨R, hR⟩ : ∃ R : Setup n d, R = ⟨fun j y => unmat (q j ((), y)), c, s₀, η * N, k, ⌊μ * N⌋₊,
      fun j => unmat_meas.comp ((hq j).comp (measurable_const.prodMk measurable_id)), hc, hs, hcs, by positivity, p3⟩ := ⟨_, rfl⟩
  have eQ (j y) : R.Q j y = unmat (q j ((), y)) := by rw [hR]
  have ek : R.k = k := by rw [hR]
  have em : R.m = ⌊μ * N⌋₊ := by rw [hR]
  have hn : (n:ℝ) ≤ C₀ * N := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd : (d:ℝ) ≤ C₀ * N := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcl := H R p1 hn hd (by rw [hR]; exact p4)
  have hX : Measurable fun ξ : ℕ → Cn n d => mat (R.X ξ) := mat_meas.comp R.X_meas
  have hG : Measurable fun ξ : ℕ → Cn n d => mat (R.G ξ) := mat_meas.comp R.G_meas
  have hY : Measurable fun ξ : ℕ → Cn n d => (R.seed ξ, mat (R.G ξ)) := R.seed_meas.prodMk hG
  have hF : Measurable fun ξ : ℕ → Cn n d => (mat (R.X ξ), (R.seed ξ, mat (R.G ξ))) := hX.prodMk hY
  refine ⟨R.Sd, inferInstance, stdGaussian R.Sd, inferInstance, R.m, R.proc, R.read, (coins (Cn n d)).map fun ξ => (mat (R.X ξ), (R.seed ξ, mat (R.G ξ))),
    R.read_meas, by rw [em]; exact p2, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hF, ← mat_law, ← R.X_law, Measure.map_map mat_meas R.X_meas]; rfl
  · have h1 := R.seed_law
    have h2 := Measure.map_map (μ := coins (Cn n d)) (measurable_id.prodMap mat_meas) (R.seed_meas.prodMk R.G_meas)
    rw [Measure.map_map measurable_snd hF]
    refine Eq.trans ?_ (h2.symm.trans ?_)
    · rfl
    · rw [h1, ← Measure.map_prod_map _ _ measurable_id mat_meas, mat_law, Measure.map_id]
  · refine (ae_map_iff hF.aemeasurable ?_).2 (Eventually.of_forall fun ξ => ?_)
    · have h1 : Measurable fun x : Matrix (Fin n) (Fin d) ℝ × (R.Sd × Matrix (Fin n) (Fin d) ℝ) => Multi.tell q () x.1 k := by
        have := (Multi.tell_meas hq k).comp (measurable_const.prodMk measurable_fst : Measurable fun x : Matrix (Fin n) (Fin d) ℝ × (R.Sd × Matrix (Fin n) (Fin d) ℝ) => ((), x.1))
        exact this
      have h2 : Measurable fun x : Matrix (Fin n) (Fin d) ℝ × (R.Sd × Matrix (Fin n) (Fin d) ℝ) => R.read (x.2.1, R.proc.replies x.2.1 x.2.2 R.m) :=
        R.read_meas.comp ((measurable_fst.comp measurable_snd).prodMk (R.proc.measurable_replies R.m (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)))
      exact measurableSet_eq_fun h1 h2
    · change Multi.tell q () (mat (R.X ξ)) k = R.read (R.seed ξ, R.proc.replies (R.seed ξ) (mat (R.G ξ)) R.m)
      rw [reply_tell R q eQ, R.read_eq, ek]
  · refine le_trans ?_ hcl
    have hB : MeasurableSet {x : Matrix (Fin n) (Fin d) ℝ × (R.Sd × Matrix (Fin n) (Fin d) ℝ) | Simulate.Big (ε * √N) (x.1 - x.2.2)} := by
      exact (measurable_msub measurable_fst (measurable_snd.comp measurable_snd)) (big_meas _)
    have h3 := Measure.map_apply (μ := coins (Cn n d)) hF hB.compl
    refine le_trans (le_of_eq h3) ?_
    refine measure_mono fun ξ hξ h => hξ ?_
    exact big_of (by positivity) h
end Simulate
#print axioms Simulate.questions_by_products
