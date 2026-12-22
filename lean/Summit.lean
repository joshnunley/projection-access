import Steady
import Alignment
import Theorems

/-! Theorem 1 of the paper for noise-stable rules: the rows of the output lie near the region. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access.Summit

open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift Access.Timber
  Access.Arbor Access.Gauge Access.Steady

variable {m b r n d : ℕ}

/-! ### Elementary bounds -/

lemma quad_entry {s : Type*} [Fintype s] {A B : Matrix s s ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, |A i j - B i j| ≤ δ) (x : s → ℝ) :
    |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x| ≤ Fintype.card s * δ * (x ⬝ᵥ x) := by
  have h1 : x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x = ∑ i, ∑ j, x i * ((A i j - B i j) * x j) := by
    rw [← dotProduct_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.sub_apply]
  have h2 : (∑ i, |x i|) ^ 2 ≤ Fintype.card s * (x ⬝ᵥ x) := by
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset s)) (f := fun i => |x i|)
    simpa [dotProduct, sq_abs, sq] using h3
  calc |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x| ≤ ∑ i, ∑ j, |x i| * (δ * |x j|) := by
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        gcongr
        exact h i j
    _ = δ * (∑ i, |x i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ δ * (Fintype.card s * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 hδ
    _ = Fintype.card s * δ * (x ⬝ᵥ x) := by ring

lemma abs_cstat_le (y : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℝ) (θ : ℝ) (hn : 0 < n) :
    |cstat y v θ| ≤ 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  exact (abs_avg_le _).trans (avg_le fun i => Real.abs_cos_le_one _)

/-- The second moments of a frame applied to a matrix of bounded operator norm. -/
lemma abs_mstat_le (X : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) {T : ℝ} (h : opn X ^ 2 ≤ T * n) (hn : 0 < n) (k l : Fin r) :
    |mstat (X * Q) k l| ≤ T := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have T0 : 0 ≤ T := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) n0
  have diag : ∀ k, (avg fun i => (X * Q) i k ^ 2) ≤ T := by
    intro k
    set q : Matrix (Fin d) Unit ℝ := Q.submatrix id fun _ => k with hq
    have q1 : sqn q = 1 := by
      have e := congrFun (congrFun hQ k) k
      rw [mul_apply, one_apply_eq] at e
      rw [← e, sqn]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_unique, hq]
      exact sq _
    have q2 : sqn (X * q) = ∑ i, (X * Q) i k ^ 2 := by
      rw [sqn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_unique]
      rfl
    have h1 := sqn_mul_opn X q
    rw [q1, q2, mul_one] at h1
    rw [avg, Fintype.card_fin, inv_mul_le_iff₀ n0, mul_comm]
    exact h1.trans h
  have h1 := avg_abs_mul_le (diag k) (diag l)
  rw [Real.mul_self_sqrt T0] at h1
  exact (abs_avg_le _).trans h1

lemma sqn_fromRows {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (A : Matrix a c ℝ)
    (B : Matrix b c ℝ) : sqn (fromRows A B) = sqn A + sqn B := by
  simp only [sqn, Fintype.sum_sum_type, fromRows_apply_inl, fromRows_apply_inr]

lemma measurable_times {Q : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ}
    (hQ : Measurable Q) : Measurable fun X : Matrix (Fin n) (Fin d) ℝ => X * Q X := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
  change Measurable fun X : Matrix (Fin n) (Fin d) ℝ => ∑ x, X i x * Q X x k
  refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ ?_
  · exact (measurable_pi_apply x).comp (measurable_pi_apply i)
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp hQ)

/-! ### Laws of large numbers for a finite family -/

lemma lln_family {I S : Type*} [Fintype I] [Fintype S] (f : I → (S → ℝ) → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (gv S)) {ε : ℝ} (hε : 0 < ε) (hn : 0 < n) :
    (Measure.pi fun _ : Fin n => gv S).real
      {ξ | ¬∀ i, |(n : ℝ)⁻¹ * ∑ t, f i (ξ t) - ∫ x, f i x ∂(gv S)| ≤ ε} ≤
      (∑ i, (∫ x, f i x ^ 2 ∂(gv S)) / ε ^ 2) / n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have sub : {ξ : Fin n → S → ℝ |
      ¬∀ i, |(n : ℝ)⁻¹ * ∑ t, f i (ξ t) - ∫ x, f i x ∂(gv S)| ≤ ε} ⊆
      ⋃ i, {ξ | ε ≤ |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ t, f i (ξ t) - ∫ x, f i x ∂(gv S)|} := by
    intro ξ hξ
    obtain ⟨i, hi⟩ := not_forall.1 hξ
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [Set.mem_ofPred_eq, Fintype.card_fin]
    exact (not_le.1 hi).le
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => (lln (ι := Fin n) (hf i) hε).trans_eq ?_
  rw [Fintype.card_fin, div_div, mul_comm]

/-- The mean of a function is at most its root mean square. -/
lemma integral_le_sqrt {S : Type*} [Fintype S] {g : (S → ℝ) → ℝ} (hg : MemLp g 2 (gv S))
    {c : ℝ} (h : ∫ x, g x ^ 2 ∂(gv S) ≤ c) : ∫ x, g x ∂(gv S) ≤ √c := by
  refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
  have h1 := variance_nonneg g (gv S)
  rw [variance_eq_sub hg] at h1
  simp only [Pi.pow_apply] at h1
  linarith

/-! ### The theorem -/

set_option maxHeartbeats 20000000 in
/-- **Theorem 1 for noise-stable rules.** A rule with orthonormal columns which changes little
under a small perturbation of its input has, with high probability, an output whose rows lie near
the region. How little the rule must change depends only on the rank, the ratio, the accuracy and
the failure probability. -/
theorem stable_core (r : ℕ) {u : ℝ} (hu : 0 < u) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ n d : ℕ → ℕ, Growing n d u →
      ∀ Q : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ,
      (∀ᶠ k in atTop, Measurable (Q k) ∧ (∀ X, (Q k X)ᵀ * Q k X = 1) ∧
        defect (Q k) ρ ≤ ENNReal.ofReal η) →
      ∀ᶠ k in atTop, gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k X)) (region r u)} <
          ENNReal.ofReal δ := by
  obtain ⟨e, e0, hcells⟩ := cells_near_two r hu (half_pos hε)
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ (r + 10) * κ + 10 * κ ^ 2 ≤ e / 2 := by
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    refine ⟨min 1 (e / (2 * (r + 20))), lt_min one_pos (by positivity), ?_⟩
    set κ := min 1 (e / (2 * ((r : ℝ) + 20))) with hκ
    have k0 : 0 ≤ κ := le_min zero_le_one (by positivity)
    have k1 : κ ≤ 1 := min_le_left _ _
    have k2 : κ ≤ e / (2 * ((r : ℝ) + 20)) := min_le_right _ _
    have k3 : κ ^ 2 ≤ κ := by nlinarith
    rw [le_div_iff₀ (by positivity)] at k2
    nlinarith
  refine ⟨δ * κ ^ 2 / 8, by positivity, fun ρ ρ0 ρ1 n d hg Q hQ => ?_⟩
  by_contra hcon
  have hfreq : ∃ᶠ k in atTop, ENNReal.ofReal δ ≤ gmat (Fin (n k)) (Fin (d k))
      {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k X)) (region r u)} :=
    (not_eventually.1 hcon).mono fun k hk => not_lt.1 hk
  -- the number of blocks
  obtain ⟨m, hm, hmb⟩ : ∃ m : ℕ, 0 < m ∧ bound ρ r / (m * κ ^ 4) ≤ δ / 2 / 4 := by
    obtain ⟨m, h1⟩ := exists_nat_ge (bound ρ r * 8 / (δ * κ ^ 4))
    refine ⟨m + 1, Nat.succ_pos _, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) ≤ δ * κ ^ 4 := by positivity
    push_cast
    nlinarith
  obtain ⟨τ0, τ00, hτ0⟩ := hcells m (6 * r * (m + 1))
  obtain ⟨τ, hτ, hτle, hτ1⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ0 ∧ τ ≤ 1 :=
    ⟨min τ0 1, lt_min τ00 one_pos, min_le_left _ _, min_le_right _ _⟩
  have hcl := hτ0 τ hτ hτle
  -- the number of branches
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b : ℕ, 0 < b ∧ 3 / √(b : ℝ) ≤ e / 2 ∧ 1 / √(b : ℝ) ≤ τ / 4 := by
    obtain ⟨b, h1⟩ := exists_nat_ge (max ((6 / e) ^ 2) ((4 / τ) ^ 2))
    have q : (0 : ℝ) < b + 1 := by positivity
    have s : 0 < √((b : ℝ) + 1) := Real.sqrt_pos.2 q
    have big : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ b → x ≤ √((b : ℝ) + 1) := fun x _ hx =>
      Real.le_sqrt_of_sq_le (by linarith)
    have h2 := big (6 / e) (by positivity) ((le_max_left _ _).trans h1)
    have h3 := big (4 / τ) (by positivity) ((le_max_right _ _).trans h1)
    refine ⟨b + 1, Nat.succ_pos _, ?_, ?_⟩
    · push_cast
      rw [div_le_iff₀ s]
      rw [div_le_iff₀ e0] at h2
      nlinarith
    · push_cast
      rw [div_le_iff₀ s]
      rw [div_le_iff₀ hτ] at h3
      nlinarith
  -- the net and the grid
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 81 * (u ^ 2 + 2) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨β, β0, B1, B2, B3, B4⟩ : ∃ β : ℝ, 0 < β ∧ β * √(r * T) ≤ τ / 12 ∧
      β * √(4 * r * T + 2) ≤ τ / 12 ∧ β * √(2 * r) ≤ τ / 12 ∧
      β * √((2 + 2 * r) * τ⁻¹) ≤ τ / 12 := by
    set S : ℝ := √(r * T) + √(4 * r * T + 2) + √(2 * r) + √((2 + 2 * r) * τ⁻¹) with hS
    have S0 : 0 ≤ S := by positivity
    have S1 : 0 < S + 1 := by linarith
    have key : ∀ x : ℝ, x ≤ S → τ / (12 * (S + 1)) * x ≤ τ / 12 := by
      intro x hx
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right zero_le_one)) hτ.le
      linarith
    have a1 := Real.sqrt_nonneg (r * T)
    have a2 := Real.sqrt_nonneg (4 * r * T + 2)
    have a3 := Real.sqrt_nonneg (2 * r)
    have a4 := Real.sqrt_nonneg ((2 + 2 * r) * τ⁻¹)
    exact ⟨τ / (12 * (S + 1)), by positivity, key _ (by linarith), key _ (by linarith),
      key _ (by linarith), key _ (by linarith)⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin r → ℝ), ∀ v : Fin r → ℝ, v ⬝ᵥ v ≤ τ⁻¹ →
      ∃ w ∈ N, (v - w) ⬝ᵥ (v - w) ≤ β ^ 2 ∧ w ⬝ᵥ w ≤ r * τ⁻¹ := by
    have sr : 0 < √(r : ℝ) + 1 := by positivity
    have ti : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ.le
    obtain ⟨N, h1, -, h2⟩ := exists_net (Fin r → ℝ) (R := √τ⁻¹) (θ := β / (√r + 1))
      (Real.sqrt_nonneg _) (div_pos β0 sr)
    refine ⟨N, fun v hv => ?_⟩
    have vn : ‖v‖ ≤ √τ⁻¹ := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt (le_trans ?_ hv)
      rw [sq]
      exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    obtain ⟨w, hw, h3⟩ := h2 v vn
    have coord : ∀ (x : Fin r → ℝ) (c : ℝ), ‖x‖ ≤ c → x ⬝ᵥ x ≤ r * c ^ 2 := by
      intro x c hx
      have h4 : ∀ i, x i * x i ≤ c ^ 2 := fun i => by
        have h5 := (norm_le_pi_norm x i).trans hx
        rw [Real.norm_eq_abs] at h5
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h5 2
      refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨w, hw, (coord _ _ h3).trans ?_, (coord _ _ (h1 w hw)).trans_eq ?_⟩
    · have h4 : √(r : ℝ) * (β / (√r + 1)) ≤ β := by
        rw [mul_div_assoc', div_le_iff₀ sr]
        nlinarith [Real.sqrt_nonneg (r : ℝ)]
      have h5 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (div_pos β0 sr).le) h4 2
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h5
    · rw [Real.sq_sqrt ti]
  obtain ⟨G, G0, G1, G2⟩ : ∃ G : ℕ, 0 < G ∧ 1 / (G : ℝ) ≤ τ / 3 ∧ r * (T / G) ≤ τ / 2 := by
    obtain ⟨G, h1⟩ := exists_nat_ge (max (3 / τ) (2 * r * T / τ))
    have q : (0 : ℝ) < G + 1 := by positivity
    have h2 := (le_max_left _ _).trans h1
    have h3 := (le_max_right _ _).trans h1
    rw [div_le_iff₀ hτ] at h2 h3
    refine ⟨G + 1, Nat.succ_pos _, ?_, ?_⟩
    · push_cast
      rw [div_le_iff₀ q]
      nlinarith
    · push_cast
      rw [mul_div_assoc', div_le_iff₀ q]
      nlinarith
  have TG : T / G ≤ T := by
    refine div_le_self T0.le ?_
    exact_mod_cast G0
  obtain ⟨D0, D00, D01, D02, D03⟩ : ∃ D0 : ℝ, 0 < D0 ∧ D0 ≤ 1 ∧
      √(r * τ⁻¹) * √D0 ≤ τ / 3 ∧ √D0 * √(16 * r * T + 2) ≤ τ / 2 := by
    have s1 : 0 < √(r * τ⁻¹) + 1 := by positivity
    have s2 : 0 < √(16 * r * T + 2) := Real.sqrt_pos.2 (by positivity)
    set a : ℝ := τ / (3 * (√(r * τ⁻¹) + 1)) with ha
    set c : ℝ := τ / (2 * √(16 * r * T + 2)) with hc
    have a0 : 0 < a := by positivity
    have c0 : 0 < c := by positivity
    refine ⟨min 1 (min (a ^ 2) (c ^ 2)), lt_min one_pos (lt_min (by positivity) (by positivity)),
      min_le_left _ _, ?_, ?_⟩
    · have h1 : √(min 1 (min (a ^ 2) (c ^ 2))) ≤ a :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
          (Real.sqrt_sq a0.le)
      refine (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans ?_
      rw [ha, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (r * τ⁻¹)]
    · have h1 : √(min 1 (min (a ^ 2) (c ^ 2))) ≤ c :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq c0.le)
      refine (mul_le_mul_of_nonneg_right h1 s2.le).trans_eq ?_
      rw [hc]
      field_simp
  -- the record of an input
  let C : Type := (N × Fin 2 → Fin (2 * G + 1)) × (Fin r × Fin r → Fin (2 * G + 1))
  let record : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ → C := fun k X =>
    (fun p => grid G (cstat (X * Q k X) p.1.1 (turn p.2)),
      fun q => grid G (mstat (X * Q k X) q.1 q.2 / T))
  have tree := fun j : ℕ => stable_tree m r b hm κ0 (θ := 1 / ((j : ℝ) + 1)) (by positivity)
    (δ := δ / 2) (half_pos hδ) C
  choose c c0 htree using tree
  let A : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ) := fun k =>
    {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k X)) (region r u)}
  let V : ∀ k, Set (Matrix (Fin (n k)) (Fin (d k)) ℝ) := fun k =>
    A k ∩ {X | opn X ≤ 9 * √((n k : ℝ) + d k)}
  let Pk : ℕ → Prop := fun k => (Measurable (Q k) ∧ (∀ X, (Q k X)ᵀ * Q k X = 1) ∧
      defect (Q k) ρ ≤ ENNReal.ofReal (δ * κ ^ 2 / 8)) ∧
    ENNReal.ofReal δ ≤ gmat (Fin (n k)) (Fin (d k)) (A k) ∧ 8 / δ ≤ (d k : ℝ)
  have dcast : Tendsto (fun k => (d k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg.large
  have hP : ∃ᶠ k in atTop, Pk k :=
    (hfreq.and_eventually (hQ.and (dcast.eventually_ge_atTop (8 / δ)))).mono
      fun k h => ⟨h.2.1, h.1, h.2.2⟩
  have : (atTop ⊓ 𝓟 {k | Pk k}).NeBot := frequently_mem_iff_neBot.1 hP
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {k | Pk k})
  have hlat : (l : Filter ℕ) ≤ atTop := hl.trans inf_le_left
  have hlP : ∀ᶠ k in (l : Filter ℕ), Pk k := hl.trans inf_le_right (mem_principal_self _)
  have Vm : ∀ k, Pk k → MeasurableSet (V k) := by
    intro k hk
    refine MeasurableSet.inter ?_ (isClosed_le continuous_opn continuous_const).measurableSet
    exact (measurableSet_far (hg.pos k) (region r u) (ENNReal.ofReal ε)).preimage
      (measurable_times hk.1.1)
  have Vp : ∀ k, Pk k → ENNReal.ofReal (δ / 2) ≤ gmat (Fin (n k)) (Fin (d k)) (V k) := by
    intro k hk
    set t : ℝ := (n k : ℝ) + d k with ht
    have n0 : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    have d8 : 8 / δ ≤ t := hk.2.2.trans (le_add_of_nonneg_left n0.le)
    have t0 : 0 < t := lt_of_lt_of_le (by positivity) d8
    have big : (gmat (Fin (n k)) (Fin (d k))).real {X | 9 * √t ≤ opn X} ≤ δ / 2 := by
      have h1 := opn_tail (Fin (n k)) (Fin (d k)) (s := √t) (Real.sqrt_pos.2 t0)
      have e1 : √(64 * ((Fintype.card (Fin (n k)) : ℝ) + Fintype.card (Fin (d k)))) + √t =
          9 * √t := by
        rw [Fintype.card_fin, Fintype.card_fin, ← ht, Real.sqrt_mul (by norm_num),
          show √(64 : ℝ) = 8 by
            rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [e1, Real.sq_sqrt t0.le] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ t0]
      rw [div_le_iff₀ hδ] at d8
      linarith
    have hA : δ ≤ (gmat (Fin (n k)) (Fin (d k))).real (A k) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hk.2.1
    have sub : A k ⊆ V k ∪ {X | 9 * √t ≤ opn X} := by
      intro X hX
      rcases le_or_gt (opn X) (9 * √t) with h | h
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h.le
    have h2 := (measureReal_mono (μ := gmat (Fin (n k)) (Fin (d k))) sub).trans
      (measureReal_union_le _ _)
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 ?_
    change δ / 2 ≤ (gmat (Fin (n k)) (Fin (d k))).real (V k)
    linarith
  have recm : ∀ k, Pk k → ∀ v, MeasurableSet (record k ⁻¹' {v}) := by
    intro k hk v
    refine (measurableSet_singleton v).preimage (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_iff.2 fun p => (measurable_grid G).comp ?_
      exact (continuous_cstat p.1.1 (turn p.2)).measurable.comp (measurable_times hk.1.1)
    · refine measurable_pi_iff.2 fun q => (measurable_grid G).comp ?_
      exact ((continuous_mstat q.1 q.2).measurable.comp (measurable_times hk.1.1)).div_const _
  let E : ∀ k, ℕ → C → (ℕ → Matrix (Fin r) (Fin r) ℝ) →
      Set (Site m b → Fin (n k) × Fin (d k) → ℝ) := fun k j v R =>
    {ω | (∀ α : Leaf m b, mat (Access.Grove.blend (path ω α)) ∈ V k ∧ record k (mat (Access.Grove.blend (path ω α))) = v) ∧
      ∀ jj (α γ : Leaf m b), Splits α γ jj → ∀ a a',
        |((Q k (mat (Access.Grove.blend (path ω α))))ᵀ * Q k (mat (Access.Grove.blend (path ω γ)))) a a' - R jj a a'| ≤
          1 / ((j : ℝ) + 1)}
  have pick : ∀ k j : ℕ, ∃ vR : C × (ℕ → Matrix (Fin r) (Fin r) ℝ), Pk k →
      Track m r κ (1 / ((j : ℝ) + 1)) vR.2 ∧
      c j ≤ (Measure.pi fun _ : Site m b => gv (Fin (n k) × Fin (d k))).real
        (E k j vR.1 vR.2) := by
    intro k j
    by_cases hk : Pk k
    · have e1 : δ / 2 * κ ^ 2 / 4 = δ * κ ^ 2 / 8 := by ring
      obtain ⟨v, R, h1, h2⟩ := htree j (n k) (d k) (Q k) hk.1.1 hk.1.2.1 ρ ρ0 ρ1
        (e1 ▸ hk.1.2.2) hmb (V k) (Vm k hk) (Vp k hk) (record k) (recm k hk)
      exact ⟨(v, R), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(Classical.arbitrary C, fun _ => 0), fun h => absurd h hk⟩
  choose vR hvR using pick
  -- the limit of the overlap paths
  let Rk : ℕ → ℕ → ℕ → Matrix (Fin r) (Fin r) ℝ := fun k j => (vR k j).2
  have th : ∀ j : ℕ, 0 ≤ 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := by
    intro j
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have single : ∀ (M : Matrix (Fin r) (Fin r) ℝ) (a : Fin r),
      Pi.single a 1 ⬝ᵥ M *ᵥ Pi.single a 1 = M a a := fun M a => by
    rw [mulVec_single_one, single_one_dotProduct]
    rfl
  have Rbound : ∀ k j, Pk k → ∀ t ≤ m, ∀ a a', |Rk k j t a a'| ≤ m + 2 := by
    intro k j hk t ht a a'
    have tr := (hvR k j hk).1
    have θ := th j
    have diag : ∀ a, ∀ t ≤ m, Rk k j t a a ≤ 2 + (m - t : ℕ) := by
      intro a t ht
      induction ht using Nat.decreasingInduction with
      | self =>
        have h1 := (abs_le.1 (tr.last a a)).2
        rw [if_pos rfl] at h1
        rw [Nat.sub_self, Nat.cast_zero, add_zero]
        change (vR k j).2 m a a ≤ 2
        linarith [θ.2]
      | of_succ t ht ih =>
        have h1 := tr.mono t ht (Pi.single a 1)
        rw [single, single, single_one_dotProduct, Pi.single_eq_same, mul_one] at h1
        have e1 : (m - t : ℕ) = (m - (t + 1)) + 1 := by omega
        rw [e1, Nat.cast_add, Nat.cast_one]
        change (vR k j).2 t a a ≤ _
        change (vR k j).2 (t + 1) a a ≤ _ at ih
        linarith [θ.2]
    have nonneg : ∀ a, 0 ≤ Rk k j t a a := fun a => by
      have h1 := tr.nonneg t (Pi.single a 1)
      rwa [single] at h1
    have le : ∀ a, Rk k j t a a ≤ m + 2 := fun a => by
      refine (diag a t ht).trans ?_
      have : ((m - t : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m t
      linarith
    have cross : ∀ s : ℝ, s ^ 2 = 1 → 0 ≤ Rk k j t a a + 2 * s * Rk k j t a a' +
        Rk k j t a' a' := by
      intro s hs
      have h1 := tr.nonneg t (Pi.single a 1 + s • Pi.single a' 1)
      have sym : (vR k j).2 t a' a = (vR k j).2 t a a' := tr.symm t a' a
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, mulVec_single_one, single_one_dotProduct, col_apply] at h1
      rw [sym] at h1
      change 0 ≤ (vR k j).2 t a a + 2 * s * (vR k j).2 t a a' + (vR k j).2 t a' a'
      have e1 : s * (s * (vR k j).2 t a' a') = (vR k j).2 t a' a' := by
        rw [← mul_assoc, ← sq, hs, one_mul]
      linarith
    have h1 := cross 1 (one_pow 2)
    have h2 := cross (-1) (by norm_num)
    have h3 := le a
    have h4 := le a'
    rw [abs_le]
    constructor <;> linarith
  let R1 : ℕ → ℕ → Matrix (Fin r) (Fin r) ℝ := fun j t =>
    Matrix.of fun a a' => limUnder (l : Filter ℕ) fun k => Rk k j t a a'
  have R1lim : ∀ j, ∀ t ≤ m, ∀ a a', Tendsto (fun k => Rk k j t a a') l (𝓝 (R1 j t a a')) :=
    fun j t ht a a' => bounded_limit l (hlP.mono fun k hk => Rbound k j hk t ht a a')
  have R1bound : ∀ j, ∀ t ≤ m, ∀ a a', |R1 j t a a'| ≤ m + 2 := fun j t ht a a' =>
    le_of_tendsto (R1lim j t ht a a').abs (hlP.mono fun k hk => Rbound k j hk t ht a a')
  let l2 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl2 : (l2 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let R : ℕ → Matrix (Fin r) (Fin r) ℝ := fun t =>
    if t ≤ m then Matrix.of fun a a' => limUnder (l2 : Filter ℕ) fun j => R1 j t a a' else 1
  have Rlim : ∀ t ≤ m, ∀ a a', Tendsto (fun j => R1 j t a a') l2 (𝓝 (R t a a')) := by
    intro t ht a a'
    have e1 : R t a a' = limUnder (l2 : Filter ℕ) fun j => R1 j t a a' := by
      simp only [R, if_pos ht, of_apply]
    rw [e1]
    exact bounded_limit l2 (Eventually.of_forall fun j => R1bound j t ht a a')
  have θlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) l2 (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl2
  have hsym : ∀ t, (R t)ᵀ = R t := by
    intro t
    by_cases ht : t ≤ m
    · ext a a'
      rw [transpose_apply]
      have s1 : ∀ j, R1 j t a' a = R1 j t a a' := fun j =>
        tendsto_nhds_unique (R1lim j t ht a' a) ((R1lim j t ht a a').congr'
          (hlP.mono fun k hk => (hvR k j hk).1.symm t a a'))
      exact tendsto_nhds_unique (Rlim t ht a' a)
        ((Rlim t ht a a').congr fun j => (s1 j).symm)
    · simp only [R, if_neg ht, transpose_one]
  have q1 : ∀ j, ∀ t ≤ m, ∀ a, Tendsto (fun k => a ⬝ᵥ Rk k j t *ᵥ a) l
      (𝓝 (a ⬝ᵥ R1 j t *ᵥ a)) := fun j t ht a => tendsto_quad (R1lim j t ht) a
  have q2 : ∀ t ≤ m, ∀ a, Tendsto (fun j => a ⬝ᵥ R1 j t *ᵥ a) l2 (𝓝 (a ⬝ᵥ R t *ᵥ a)) :=
    fun t ht a => tendsto_quad (Rlim t ht) a
  have hpsd : ∀ t ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R t *ᵥ a := fun t ht a =>
    ge_of_tendsto' (q2 t ht a) fun j => ge_of_tendsto (q1 j t ht a)
      (hlP.mono fun k hk => (hvR k j hk).1.nonneg t a)
  have mono1 : ∀ t < m, ∀ a : Fin r → ℝ, a ⬝ᵥ R t *ᵥ a ≤ a ⬝ᵥ R (t + 1) *ᵥ a := by
    intro t ht a
    have h1 : ∀ j, a ⬝ᵥ R1 j t *ᵥ a ≤
        a ⬝ᵥ R1 j (t + 1) *ᵥ a + 1 / ((j : ℝ) + 1) * (a ⬝ᵥ a) := fun j =>
      le_of_tendsto_of_tendsto (q1 j t ht.le a) ((q1 j (t + 1) ht a).add_const _)
        (hlP.mono fun k hk => (hvR k j hk).1.mono t ht a)
    have h2 := (q2 (t + 1) ht a).add (θlim.mul_const (a ⬝ᵥ a))
    rw [zero_mul, add_zero] at h2
    exact le_of_tendsto_of_tendsto' (q2 t ht.le a) h2 h1
  have hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a := by
    intro i j hij
    induction hij with
    | refl => exact fun _ _ => le_rfl
    | step _ ih => exact fun hj a => (ih (Nat.le_of_succ_le hj) a).trans (mono1 _ hj a)
  have trlim1 : ∀ j, ∀ t ≤ m, Tendsto (fun k => (Rk k j t).trace) l (𝓝 (R1 j t).trace) :=
    fun j t ht => tendsto_finsetSum _ fun a _ => R1lim j t ht a a
  have trlim2 : ∀ t ≤ m, Tendsto (fun j => (R1 j t).trace) l2 (𝓝 (R t).trace) :=
    fun t ht => tendsto_finsetSum _ fun a _ => Rlim t ht a a
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (r + 10) * κ + 10 * κ ^ 2 := ⟨_, rfl⟩
  have trstep : ∀ t < m, (R (t + 1)).trace ≤ (R t).trace + σ := by
    intro t ht
    have h1 : ∀ j, (R1 j (t + 1)).trace ≤ (R1 j t).trace + (σ + 1 / ((j : ℝ) + 1)) := fun j =>
      le_of_tendsto_of_tendsto (trlim1 j (t + 1) ht) ((trlim1 j t ht.le).add_const _)
        (hlP.mono fun k hk => by
          rw [hσ]
          exact (hvR k j hk).1.step t ht)
    have h2 := (trlim2 t ht.le).add ((tendsto_const_nhds (x := σ)).add θlim)
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' (trlim2 (t + 1) ht) h2 h1
  have diffpsd : ∀ t < m, (R (t + 1) - R t).PosSemidef := by
    intro t ht
    refine psd_of_form (by rw [transpose_sub, hsym, hsym]) fun a => ?_
    rw [sub_mulVec, dotProduct_sub]
    have := mono1 t ht a
    linarith
  have hstep : ∀ t < m, ∀ a : Fin r → ℝ,
      a ⬝ᵥ R (t + 1) *ᵥ a ≤ a ⬝ᵥ R t *ᵥ a + σ * (a ⬝ᵥ a) := by
    intro t ht a
    have h1 := quad_le_trace (diffpsd t ht) a
    rw [sub_mulVec, dotProduct_sub, trace_sub] at h1
    have h2 : ((R (t + 1)).trace - (R t).trace) * (a ⬝ᵥ a) ≤ σ * (a ⬝ᵥ a) :=
      mul_le_mul_of_nonneg_right (by linarith [trstep t ht]) (dot_nonneg' a)
    linarith
  have hlast : R m = 1 := by
    ext a a'
    have h1 : ∀ j, |R1 j m a a' - (1 : Matrix (Fin r) (Fin r) ℝ) a a'| ≤ 1 / ((j : ℝ) + 1) :=
      fun j => le_of_tendsto ((R1lim j m le_rfl a a').sub_const _).abs
        (hlP.mono fun k hk => by
          rw [one_apply]
          exact (hvR k j hk).1.last a a')
    have h2 : Tendsto (fun j => R1 j m a a') l2 (𝓝 ((1 : Matrix (Fin r) (Fin r) ℝ) a a')) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun j => ?_) θlim)
      rw [Real.norm_eq_abs]
      exact h1 j
    exact tendsto_nhds_unique (Rlim m le_rfl a a') h2
  -- the tree of covariances
  have stepsd : ∀ a ≤ m, (step R a).PosSemidef := by
    intro a ha
    unfold step
    split_ifs with h
    · exact psd_of_form (hsym 0) (hpsd 0 (Nat.zero_le m))
    · have e1 : a - 1 + 1 = a := by omega
      have h1 := diffpsd (a - 1) (by omega)
      rwa [e1] at h1
  have Bex : ∀ a, ∃ B : Matrix (Fin r) (Fin r) ℝ, a ≤ m → Bᵀ * B = step R a := by
    intro a
    by_cases ha : a ≤ m
    · obtain ⟨B, hB⟩ := psd_factor (stepsd a ha)
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose B hB using Bex
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  have CtC : (coefMat B m b)ᵀ * coefMat B m b = gramT R m b := coef_gram R B hB
  have Kpsd : (gramT R m b).PosSemidef := by
    rw [← CtC, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨Rt, hRt⟩ := psd_factor Kpsd
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Fintype.card (Leaf m b × Fin r) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ Nat.cast_nonneg _
  obtain ⟨S1, hS1⟩ : ∃ z : ℝ, z = Fintype.card (Site m b) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ z : ℝ, z = Fintype.card (Leaf m b) := ⟨_, rfl⟩
  have S10 : 0 < S1 := hS1 ▸ Nat.cast_pos.2 Fintype.card_pos
  have S11 : 1 ≤ S1 := by
    rw [hS1]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Site m b))
  have L10 : 0 < L1 := hL1 ▸ Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨t0, ht0⟩ : ∃ z : ℝ, z = (8 * √(u ^ 2 + 3) + 1) ^ 2 := ⟨_, rfl⟩
  have t00 : 0 < t0 := by rw [ht0]; positivity
  obtain ⟨e6, he6⟩ : ∃ z : ℝ, z = D0 * L1 / (32 * S1) := ⟨_, rfl⟩
  have e60 : 0 < e6 := by rw [he6]; positivity
  obtain ⟨κc, κc0, N0, hrot⟩ := common_rotation (gramT R m b) Rt hRt (√(8 * p * t0)) (u ^ 2 + 2) e60
  obtain ⟨lam, lam0, lam1, lam2⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 / 3 ∧
      3 * p * t0 * lam ≤ κc ^ 2 := by
    have q : 0 < 3 * p * t0 + 1 := by positivity
    refine ⟨min (1 / 3) (κc ^ 2 / (3 * p * t0 + 1)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 / 3 : ℝ) (κc ^ 2 / (3 * p * t0 + 1))
    rw [le_div_iff₀ q] at h1
    have h2 : 0 ≤ min (1 / 3 : ℝ) (κc ^ 2 / (3 * p * t0 + 1)) :=
      le_min (by norm_num) (by positivity)
    nlinarith
  obtain ⟨lam', lam'0, lam'p⟩ : ∃ lam' : ℝ, 0 < lam' ∧ p * lam' ≤ lam := by
    refine ⟨lam / (p + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨ηH, ηH0, ηH1, ηH2⟩ : ∃ ηH : ℝ, 0 < ηH ∧ ηH ≤ 1 ∧ 6 * u ^ 2 * r * ηH ≤ D0 / 2 := by
    have q : 0 < 12 * u ^ 2 * r + 1 := by positivity
    refine ⟨min 1 (D0 / (12 * u ^ 2 * r + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right (1 : ℝ) (D0 / (12 * u ^ 2 * r + 1))
    rw [le_div_iff₀ q] at h1
    have h2 : 0 ≤ min (1 : ℝ) (D0 / (12 * u ^ 2 * r + 1)) := le_min zero_le_one (by positivity)
    nlinarith
  obtain ⟨ε1, ε10, ε11, ε12, ε13⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ τ / 4 ∧ r * z ≤ τ ∧ z ≤ 1 := by
    have q : (0 : ℝ) < r + 1 := by positivity
    refine ⟨min (τ / 4) (τ / (r + 1)), lt_min (by positivity) (by positivity), min_le_left _ _,
      ?_, (min_le_left _ _).trans (by linarith)⟩
    have h1 := min_le_right (τ / 4) (τ / ((r : ℝ) + 1))
    rw [le_div_iff₀ q] at h1
    have h2 : 0 ≤ min (τ / 4) (τ / ((r : ℝ) + 1)) := le_min (by positivity) (by positivity)
    nlinarith
  -- the tests on the node inputs
  let I := (Leaf m b × Fin r × Fin r) ⊕ (Fin m × Leaf m b × N) ⊕ (Fin m × Leaf m b × Fin r)
  let f : I → (Site m b × (Node m b × Fin r) → ℝ) → ℝ := Sum.elim
    (fun q x => (x ⬝ᵥ total B q.1 (Pi.single q.2.1 1)) * (x ⬝ᵥ total B q.1 (Pi.single q.2.2 1)))
    (Sum.elim (fun q x => ‖dev B R q.1 q.2.1 q.2.2.1 x‖)
      (fun q x => (x ⬝ᵥ Access.Canopy.coef B q.1 q.2.1 (Pi.single q.2.2 1)) *
        (x ⬝ᵥ Access.Canopy.coef B q.1 q.2.1 (Pi.single q.2.2 1))))
  have Mpsd : ∀ (j : Fin m) (w : Fin r → ℝ),
      0 ≤ w ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w ∧
      w ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w ≤ w ⬝ᵥ w := fun j w =>
    increment_le hm hlast hpsd hmono j.2 w
  have fL : ∀ i, MemLp (f i) 2 (gv (Site m b × (Node m b × Fin r))) := by
    rintro (q | q | q)
    · exact memLp_lin_mul _ _
    · exact memLp_dev B hb q.1 q.2.1 q.2.2.1 (Mpsd q.1 _).1
    · exact memLp_lin_mul _ _
  obtain ⟨CL, hCL⟩ : ∃ z : ℝ, z = ∑ i, (∫ x, f i x ^ 2 ∂(gv (Site m b × (Node m b × Fin r)))) /
      ε1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨CH, hCH⟩ : ∃ z : ℝ, z = ∑ q : Leaf m b × Fin r, ∑ q' : Leaf m b × Fin r,
      (∫ x, ((x ⬝ᵥ Pi.single q 1) * (x ⬝ᵥ Pi.single q' 1)) ^ 2 ∂(gv (Leaf m b × Fin r))) /
        (ηH / (Fintype.card (Leaf m b × Fin r) + 1)) ^ 2 := ⟨_, rfl⟩
  -- the choice of the tolerance and of the dimensions
  have jev : ∀ᶠ j : ℕ in (l2 : Filter ℕ), 1 / ((j : ℝ) + 1) ≤ lam' / 3 ∧
      ∀ t : Fin (m + 1), ∀ a a', |R1 j t.val a a' - R t.val a a'| ≤ lam' / 3 := by
    have q : 0 < lam' / 3 := by positivity
    refine (θlim.eventually_le_const q).and ?_
    refine eventually_all.2 fun t => eventually_all.2 fun a => eventually_all.2 fun a' => ?_
    have h1 := (Metric.tendsto_nhds.1 (Rlim t.val (Nat.le_of_lt_succ t.2) a a')) _ q
    exact h1.mono fun j hj => by
      rw [← Real.dist_eq]
      exact hj.le
  obtain ⟨j, hj1, hj2⟩ := jev.exists
  have ncast : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have q : (0 : ℝ) < (u + 1) ^ 2 := by positivity
    filter_upwards [dcast.eventually_ge_atTop ((u + 1) ^ 2 * M),
      hg.ratio.eventually_le_const (show u < u + 1 by linarith)] with k h1 h2
    have n0 : (0 : ℝ) < n k := by exact_mod_cast hg.pos k
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ n0] at h3
    exact le_of_mul_le_mul_left (h1.trans h3) q
  have ratio : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) := by
    refine (hg.ratio.pow 2).congr fun k => ?_
    exact Real.sq_sqrt (by positivity)
  have pn : Tendsto (fun k => p / (n k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ncast
  have kev : ∀ᶠ k in atTop, (N0 : ℝ) ≤ n k ∧ (d k : ℝ) / n k ≤ u ^ 2 + 1 ∧
      ((d k : ℝ) / n k + p / n k) * (1 + ηH) / u ^ 2 ≤ 1 + 2 * ηH ∧
      4 / (n k : ℝ) + Real.exp (-(κc * n k)) ≤ c j ∧ 8 * CL ≤ n k ∧ 8 * CH ≤ d k ∧
      p ≤ n k := by
    have u2 : 0 < u ^ 2 := by positivity
    have l1 : Tendsto (fun k => ((d k : ℝ) / n k + p / n k) * (1 + ηH) / u ^ 2) atTop
        (𝓝 (1 + ηH)) := by
      have h1 := ((ratio.add pn).mul_const (1 + ηH)).div_const (u ^ 2)
      have e1 : (u ^ 2 + 0) * (1 + ηH) / u ^ 2 = 1 + ηH := by
        rw [add_zero, mul_div_cancel_left₀ _ u2.ne']
      rwa [e1] at h1
    have l3 : Tendsto (fun k => 4 / (n k : ℝ) + Real.exp (-(κc * n k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => Real.exp (-(κc * n k))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (ncast.const_mul_atTop κc0)
      have h2 := (tendsto_const_nhds (x := (4 : ℝ))).div_atTop ncast |>.add h1
      rwa [add_zero] at h2
    refine (ncast.eventually_ge_atTop _).and ((ratio.eventually_le_const (by linarith)).and
      ((l1.eventually_le_const (by linarith)).and ((l3.eventually_le_const (c0 j)).and
      ((ncast.eventually_ge_atTop _).and ((dcast.eventually_ge_atTop _).and
      (ncast.eventually_ge_atTop _))))))
  have lev : ∀ᶠ k in (l : Filter ℕ), Pk k ∧
      ∀ t : Fin (m + 1), ∀ a a', |Rk k j t.val a a' - R1 j t.val a a'| ≤ lam' / 3 := by
    have q : 0 < lam' / 3 := by positivity
    refine hlP.and (eventually_all.2 fun t => eventually_all.2 fun a =>
      eventually_all.2 fun a' => ?_)
    have h1 := (Metric.tendsto_nhds.1 (R1lim j t.val (Nat.le_of_lt_succ t.2) a a')) _ q
    exact h1.mono fun k hk => by
      rw [← Real.dist_eq]
      exact hk.le
  obtain ⟨k, ⟨hk, hk2⟩, hn0, hdn, hh, hcj, hCLn, hCHd, hpn⟩ := (lev.and (hlat kev)).exists
  -- from here on the dimensions are fixed
  have npos : 0 < n k := hg.pos k
  have n0 : (0 : ℝ) < n k := by exact_mod_cast npos
  have dpos : 0 < d k := by
    have h1 : (0 : ℝ) < d k := lt_of_lt_of_le (by positivity) hk.2.2
    exact_mod_cast h1
  have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.1 npos
  have : Nonempty (Fin (d k)) := Fin.pos_iff_nonempty.1 dpos
  have hQm := hk.1.1
  have hQo := hk.1.2.1
  obtain ⟨-, hE⟩ := hvR k j hk
  set v := (vR k j).1 with hv
  obtain ⟨M, hM⟩ : ∃ z : ℝ, z = Fintype.card (Site m b × Fin (n k)) := ⟨_, rfl⟩
  have MS : M = S1 * n k := by
    rw [hM, hS1, Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
  have nM : (n k : ℝ) ≤ M := by
    rw [MS]
    exact le_mul_of_one_le_left n0.le S11
  have M0 : 0 < M := n0.trans_le nM
  have dcard : (Fintype.card (Fin (d k) ⊕ (Leaf m b × Fin r)) : ℝ) = d k + p := by
    rw [Fintype.card_sum, Nat.cast_add, Fintype.card_fin, hp]
  have dM : (d k : ℝ) + p ≤ (u ^ 2 + 2) * M := by
    have h1 : (d k : ℝ) ≤ (u ^ 2 + 1) * n k := (div_le_iff₀ n0).1 hdn
    have h2 : (u ^ 2 + 2) * (n k : ℝ) ≤ (u ^ 2 + 2) * M :=
      mul_le_mul_of_nonneg_left nM (by positivity)
    have h3 : (u ^ 2 + 2) * (n k : ℝ) = (u ^ 2 + 1) * n k + n k := by ring
    linarith
  -- all inputs in the tree event have their statistics in one small box
  have TB : ∀ X ∈ V k, ∀ a a', |mstat (X * Q k X) a a'| ≤ T := by
    intro X hX a a'
    refine abs_mstat_le X (Q k X) (hQo X) ?_ npos a a'
    have h1 : opn X ≤ 9 * √((n k : ℝ) + d k) := hX.2
    have h2 := pow_le_pow_left₀ (opn_nonneg X) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    refine h2.trans ?_
    have h3 : (d k : ℝ) ≤ (u ^ 2 + 1) * n k := (div_le_iff₀ n0).1 hdn
    rw [hT]
    nlinarith
  let unpack : Matrix (Site m b × Fin (n k)) (Fin (d k)) ℝ →
      Site m b → Fin (n k) × Fin (d k) → ℝ := fun X s q => X (s, q.1) q.2
  have unpackm : Measurable unpack := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun q => ?_
    change Measurable fun X : Site m b × Fin (n k) → Fin (d k) → ℝ => X (s, q.1) q.2
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have leafm : ∀ α : Leaf m b, Measurable fun ω : Site m b → Fin (n k) × Fin (d k) → ℝ =>
      mat (Access.Grove.blend (path ω α)) := fun α =>
    measurable_mat.comp (Access.Grove.measurable_blend.comp (measurable_path α))
  have Em : MeasurableSet (E k j v (Rk k j)) := by
    simp only [E, Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun α => MeasurableSet.inter
      ((Vm k hk).preimage (leafm α)) ((recm k hk v).preimage (leafm α))) ?_
    refine MeasurableSet.iInter fun jj => MeasurableSet.iInter fun α =>
      MeasurableSet.iInter fun γ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun a => MeasurableSet.iInter fun a' => ?_
    refine measurableSet_le (Measurable.abs (Measurable.sub_const ?_ _)) measurable_const
    simp only [mul_apply, transpose_apply]
    refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ ?_
    · exact (measurable_pi_apply a).comp ((measurable_pi_apply x).comp (hQm.comp (leafm α)))
    · exact (measurable_pi_apply a').comp ((measurable_pi_apply x).comp (hQm.comp (leafm γ)))
  let E2 : Set (Matrix (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r)) ℝ) :=
    {Xh | unpack (Xh.submatrix id Sum.inl) ∈ E k j v (Rk k j) ∧ opn Xh ≤ √(t0 * M)}
  have E2p : Real.exp (-(κc * M)) ≤
      (gmat (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r))).real E2 := by
    set μ := gmat (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r)) with hμ
    set A1 := {Xh : Matrix (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r)) ℝ |
      unpack (Xh.submatrix id Sum.inl) ∈ E k j v (Rk k j)} with hA1
    have mA1 : μ.real A1 = (Measure.pi fun _ : Site m b => gv (Fin (n k) × Fin (d k))).real
        (E k j v (Rk k j)) := by
      have msub : Measurable fun Xh : Matrix (Site m b × Fin (n k))
          (Fin (d k) ⊕ (Leaf m b × Fin r)) ℝ => Xh.submatrix id (Sum.inl : Fin (d k) → _) := by
        refine measurable_pi_iff.2 fun q => measurable_pi_iff.2 fun x => ?_
        change Measurable fun Xh : Site m b × Fin (n k) → Fin (d k) ⊕ (Leaf m b × Fin r) → ℝ =>
          Xh q (Sum.inl x)
        exact (measurable_pi_apply _).comp (measurable_pi_apply _)
      rw [← gmat_sites m b (n k) (d k), map_measureReal_apply unpackm Em,
        ← gmat_first (Site m b × Fin (n k)) (Fin (d k)) (Leaf m b × Fin r),
        map_measureReal_apply msub (Em.preimage unpackm)]
      rfl
    have tail : μ.real {Xh | √(t0 * M) < opn Xh} ≤ 4 / M := by
      have h1 := opn_tail (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r)) (s := √M)
        (Real.sqrt_pos.2 M0)
      rw [Real.sq_sqrt M0.le, dcard, ← hM] at h1
      refine (measureReal_mono fun Xh hX => ?_).trans h1
      have h2 : √(64 * (M + (d k + p))) + √M ≤ √(t0 * M) := by
        have h3 : √(64 * (M + (d k + p))) ≤ 8 * √(u ^ 2 + 3) * √M := by
          have h4 : 64 * (M + (d k + p)) ≤ 8 ^ 2 * ((u ^ 2 + 3) * M) := by linarith
          refine (Real.sqrt_le_sqrt h4).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
            Real.sqrt_mul (by positivity)]
          ring
        rw [Real.sqrt_mul t00.le, ht0, Real.sqrt_sq (by positivity)]
        linarith
      exact h2.trans (le_of_lt hX)
    have sub : A1 ⊆ E2 ∪ {Xh | √(t0 * M) < opn Xh} := by
      intro Xh hX
      rcases le_or_gt (opn Xh) (√(t0 * M)) with h | h
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h
    have h1 := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    have h2 : 4 / M ≤ 4 / (n k : ℝ) := div_le_div_of_nonneg_left (by norm_num) n0 nM
    have h3 : Real.exp (-(κc * M)) ≤ Real.exp (-(κc * n k)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left nM κc0.le))
    rw [mA1] at h1
    linarith
  have E2ne : E2.Nonempty := by
    refine nonempty_of_measureReal_ne_zero (μ := gmat (Site m b × Fin (n k))
      (Fin (d k) ⊕ (Leaf m b × Fin r))) ?_
    exact (lt_of_lt_of_le (Real.exp_pos _) E2p).ne'
  obtain ⟨X0h, hX0h⟩ := E2ne
  have α0 : Leaf m b := fun _ => Classical.arbitrary _
  set X0 := mat (Access.Grove.blend (path (unpack (X0h.submatrix id Sum.inl)) α0)) with hX0
  have X0V : X0 ∈ V k := (hX0h.1.1 α0).1
  have X0r : record k X0 = v := (hX0h.1.1 α0).2
  set y0 : Matrix (Fin (n k)) (Fin r) ℝ := X0 * Q k X0 with hy0
  have boxmem : ∀ X ∈ V k, record k X = v → X * Q k X ∈ box N (1 / G) (T / G) y0 := by
    intro X hX hr
    have e1 : record k X = record k X0 := by rw [hr, X0r]
    refine ⟨fun w hw t => ?_, fun a a' => ?_⟩
    · have h1 := congrFun (congrArg Prod.fst e1) (⟨w, hw⟩, t)
      exact grid_close G0 (abs_cstat_le _ _ _ npos) (abs_cstat_le _ _ _ npos) h1
    · have h1 := congrFun (congrArg Prod.snd e1) (a, a')
      have bd : ∀ Z ∈ V k, |mstat (Z * Q k Z) a a' / T| ≤ 1 := fun Z hZ => by
        rw [abs_div, abs_of_pos T0, div_le_one T0]
        exact TB Z hZ a a'
      have h2 := grid_close G0 (bd X hX) (bd X0 X0V) h1
      rw [div_sub_div_same, abs_div, abs_of_pos T0, div_le_iff₀ T0] at h2
      refine h2.trans_eq ?_
      rw [one_div_mul_eq_div]
  -- the compact set
  let Ω : Set (Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
      Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ) :=
    {q | q.1ᵀ * q.1 = gramT R m b ∧ sqn q.2 ≤ √(8 * p * t0) ^ 2 * M ∧
      ∀ α : Leaf m b, Access.Canopy.lift α q.2 ∈ box N (1 / G) (T / G) y0}
  have Kdiag : ∀ q : Leaf m b × Fin r, gramT R m b q q = 1 := by
    intro q
    simp only [gramT, of_apply, lev_self, hlast, one_apply_eq]
  have Cc2 : √(8 * p * t0) ^ 2 = 8 * p * t0 := Real.sq_sqrt (by positivity)
  have Ωc : IsCompact Ω := by
    have cl : IsClosed Ω := by
      have h1 : Continuous fun q : Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
          Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ => q.1ᵀ * q.1 :=
        continuous_fst.matrix_transpose.matrix_mul continuous_fst
      have h2 : Continuous fun q : Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
          Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ => sqn q.2 := by
        unfold sqn
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
          (continuous_snd.matrix_elem a c).pow 2
      have h3 : ∀ α : Leaf m b, Continuous fun q :
          Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
          Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ => Access.Canopy.lift α q.2 := by
        intro α
        refine continuous_pi fun i => continuous_pi fun a => ?_
        change Continuous fun q :
          Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
          Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ =>
          (√(m : ℝ))⁻¹ * ∑ t : Fin m, q.2 (site α t, i) (α, a)
        exact continuous_const.mul (continuous_finsetSum _ fun t _ =>
          continuous_snd.matrix_elem (site α t, i) (α, a))
      simp only [Ω, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_eq h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_iInter fun α => (isClosed_box N _ _ y0).preimage (h3 α)))
    set B1s : Set (Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1 with hB1s
    set B2s : Set (Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ =>
        Set.Icc (-√(8 * p * t0 * M)) (√(8 * p * t0 * M)) with hB2s
    have c1 : IsCompact B1s := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have c2 : IsCompact B2s := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine (c1.prod c2).of_isClosed_subset cl fun q hq => ?_
    refine ⟨fun x _ a _ => ?_, fun x _ a _ => ?_⟩
    · have h1 : (q.1ᵀ * q.1) a a = 1 := by rw [hq.1, Kdiag]
      rw [mul_apply] at h1
      have h2 : q.1 x a * q.1 x a ≤ 1 := by
        rw [← h1]
        exact Finset.single_le_sum (f := fun y => q.1ᵀ a y * q.1 y a)
          (fun y _ => mul_self_nonneg _) (Finset.mem_univ x)
      exact abs_le.1 (abs_le_of_sq_le_sq (by rw [one_pow, sq]; exact h2) zero_le_one)
    · have h1 : q.2 x a ^ 2 ≤ sqn q.2 := by
        unfold sqn
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ c, q.2 i c ^ 2)
          (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x))
        exact Finset.single_le_sum (f := fun c => q.2 x c ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)
      have h2 := h1.trans hq.2.1
      rw [Cc2] at h2
      exact abs_le.1 (Real.abs_le_sqrt h2)
  -- every input of the event is close to the compact set
  have near : ∀ Xh ∈ E2, ∃ q ∈ Ω, sqn (Xh * q.1 - q.2) ≤ κc ^ 2 * M := by
    intro Xh hXh
    set ω := unpack (Xh.submatrix id Sum.inl) with hω
    obtain ⟨⟨hV, hov⟩, hopn⟩ := hXh
    set Qt : Matrix (Fin (d k)) (Leaf m b × Fin r) ℝ :=
      Matrix.of fun x q => Q k (mat (Access.Grove.blend (path ω q.1))) x q.2 with hQt
    have gram : ∀ q q', |(Qtᵀ * Qt) q q' - gramT R m b q q'| ≤ lam' := by
      rintro ⟨α, a⟩ ⟨γ, a'⟩
      have e1 : (Qtᵀ * Qt) (α, a) (γ, a') =
          ((Q k (mat (Access.Grove.blend (path ω α))))ᵀ * Q k (mat (Access.Grove.blend (path ω γ)))) a a' := by
        simp only [mul_apply, transpose_apply, hQt, of_apply]
      have e2 : gramT R m b (α, a) (γ, a') = R (Access.Canopy.lev α γ) a a' := rfl
      rw [e1, e2]
      by_cases h : α = γ
      · subst h
        rw [hQo, lev_self, hlast, sub_self, abs_zero]
        exact lam'0.le
      have tm : Access.Canopy.lev α γ < m := by
        refine lt_of_le_of_ne (lev_le α γ) fun h1 => h ?_
        have h2 := (agree_iff (le_refl m)).2 h1.ge
        exact funext fun i => h2 i i.2
      set t := Access.Canopy.lev α γ with ht
      have sp : Splits α γ t := by
        have h1 : agree t α γ := (agree_iff tm.le).2 le_rfl
        refine ⟨h1, ⟨t, tm⟩, rfl, fun h2 => ?_⟩
        have h3 : agree (t + 1) α γ := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h4 | h4
          · exact h1 i h4
          · have e3 : i = ⟨t, tm⟩ := Fin.ext h4
            rw [e3]; exact h2
        have h4 := (agree_iff (Nat.succ_le_of_lt tm)).1 h3
        omega
      have a1 := hov t α γ sp a a'
      have a2 := hk2 ⟨t, Nat.lt_succ_of_lt tm⟩ a a'
      have a3 := hj2 ⟨t, Nat.lt_succ_of_lt tm⟩ a a'
      have b1 := abs_le.1 a1
      have b2 := abs_le.1 a2
      have b3 := abs_le.1 a3
      rw [abs_le]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
    have form : ∀ x : Leaf m b × Fin r → ℝ,
        |x ⬝ᵥ (Qtᵀ * Qt) *ᵥ x - x ⬝ᵥ gramT R m b *ᵥ x| ≤ lam * (x ⬝ᵥ x) := by
      intro x
      refine (quad_entry lam'0.le gram x).trans ?_
      rw [← hp]
      exact mul_le_mul_of_nonneg_right lam'p (dot_nonneg' x)
    obtain ⟨Am, Bm, g1, g2, g3⟩ := gram_repair Kpsd Qt lam0 form
    set Qh := fromRows (Qt * Am) Bm with hQh
    obtain ⟨Y, y1, y2⟩ := relift hm (Xh * Qh) (Xh * fromRows Qt 0)
    have o2 : opn Xh ^ 2 ≤ t0 * M := by
      have h1 := pow_le_pow_left₀ (opn_nonneg Xh) hopn 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have dQ : sqn (Qh - fromRows Qt 0) ≤ 3 * lam * p := by
      have e1 : Qh - fromRows Qt 0 = fromRows (Qt * Am - Qt) Bm := by
        ext (x | x) q <;> simp [hQh]
      rw [e1, sqn_fromRows]
      rw [← hp] at g2 g3
      linarith
    have d1 : sqn (Xh * Qh - Y) ≤ t0 * M * (3 * lam * p) := by
      refine y2.trans ?_
      rw [← Matrix.mul_sub]
      exact (sqn_mul_opn _ _).trans (mul_le_mul o2 dQ (sqn_nonneg _) (by positivity))
    have zQ : sqn Qh = p := by
      have h1 : ∀ q, ∑ x, Qh x q ^ 2 = 1 := by
        intro q
        have h2 := congrFun (congrFun g1 q) q
        rw [mul_apply, Kdiag] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun x _ => sq _
      rw [sqn, Finset.sum_comm]
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hp]
    have d2 : sqn (Xh * Qh) ≤ t0 * M * p := by
      refine (sqn_mul_opn _ _).trans ?_
      rw [zQ]
      exact mul_le_mul_of_nonneg_right o2 p0
    have liftW : ∀ α : Leaf m b, Access.Canopy.lift α (Xh * fromRows Qt 0) =
        mat (Access.Grove.blend (path ω α)) * Q k (mat (Access.Grove.blend (path ω α))) := by
      intro α
      ext i a
      have eX : ∀ x, mat (Access.Grove.blend (path ω α)) i x =
          (√(m : ℝ))⁻¹ * ∑ t : Fin m, Xh (site α t, i) (Sum.inl x) := by
        intro x
        simp only [mat, Access.Grove.blend, of_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rfl
      have eW : ∀ t : Fin m,
          (Xh * fromRows Qt (0 : Matrix (Leaf m b × Fin r) (Leaf m b × Fin r) ℝ))
            (site α t, i) (α, a) =
          ∑ x, Xh (site α t, i) (Sum.inl x) * Q k (mat (Access.Grove.blend (path ω α))) x a := by
        intro t
        rw [mul_apply, Fintype.sum_sum_type]
        simp only [fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, hQt, of_apply]
      rw [mul_apply]
      simp only [Access.Canopy.lift, of_apply, eW, eX]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc, Finset.sum_mul]
    refine ⟨(Qh, Y), ⟨g1, ?_, fun α => ?_⟩, ?_⟩
    · have e1 : Y = Xh * Qh - (Xh * Qh - Y) := by abel
      have h1 := sqn_sub_le (Xh * Qh) (Xh * Qh - Y)
      rw [← e1] at h1
      rw [Cc2]
      have h2 : t0 * M * (3 * lam * p) ≤ t0 * M * p := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_of_le_one_left p0 (by linarith)
      have h3 : 8 * p * t0 * M = 8 * (t0 * M * p) := by ring
      have h4 : 0 ≤ t0 * M * p := by positivity
      change sqn Y ≤ _
      linarith
    · change Access.Canopy.lift α Y ∈ _
      rw [y1, liftW]
      exact boxmem _ (hV α).1 (hV α).2
    · refine d1.trans ?_
      have e1 : t0 * M * (3 * lam * p) = 3 * p * t0 * lam * M := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right lam2 M0.le
  have Ωne : Ω.Nonempty := by
    obtain ⟨q, hq, -⟩ := near X0h hX0h
    exact ⟨q, hq⟩
  have prob : Real.exp (-(κc * M)) ≤
      (gmat (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r))).real
        {X | ∃ q ∈ Ω, sqn (X * q.1 - q.2) ≤ κc ^ 2 * M} :=
    E2p.trans (measureReal_mono near)
  have N0M : N0 ≤ Fintype.card (Site m b × Fin (n k)) := by
    have h1 : (N0 : ℝ) ≤ M := hn0.trans nM
    rw [hM] at h1
    exact_mod_cast h1
  have rot := hrot (Site m b × Fin (n k)) (Fin (d k) ⊕ (Leaf m b × Fin r)) N0M
    (by rw [dcard, ← hM]; exact dM) Ω Ωc Ωne
    (fun q hq => ⟨hq.1, by rw [← hM]; exact hq.2.1⟩) (by rw [← hM]; exact prob)
  rw [← hM] at rot
  -- the value of the minimum
  set Con := contractions (Site m b × Fin (n k)) (Leaf m b × Fin r) with hCon
  have Conc : IsCompact Con := isCompact_contractions
  let obj : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ ×
      Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ →
      (Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
        Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ) ×
        Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ → ℝ :=
    fun w z => sqn (w.1 - z.1.2 - z.2 * w.2ᵀ * z.1.1)
  have objc : Continuous ↿obj := by
    have h1 : Continuous fun x : (Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ ×
        Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ) ×
        ((Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ ×
        Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ) ×
        Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ) =>
        x.1.1 - x.2.1.2 - x.2.2 * x.1.2ᵀ * x.2.1.1 :=
      ((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).sub
        (((continuous_snd.comp continuous_snd).matrix_mul
          (continuous_snd.comp continuous_fst).matrix_transpose).matrix_mul
          (continuous_fst.comp (continuous_fst.comp continuous_snd)))
    have h2 : Continuous (sqn : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ → ℝ) := by
      unfold sqn
      exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun c _ =>
        ((continuous_apply c).comp (continuous_apply a)).pow 2
    exact h2.comp h1
  set F := fun w => sInf (obj w '' (Ω ×ˢ Con)) with hF
  have Fc : Continuous F := (Ωc.prod Conc).continuous_sInf objc
  have imne : ∀ w, (obj w '' (Ω ×ˢ Con)).Nonempty := fun w =>
    (Ωne.prod ⟨0, zero_mem⟩).image _
  have bdd : ∀ w, BddBelow (obj w '' (Ω ×ˢ Con)) := fun w =>
    ⟨0, by
      rintro _ ⟨z, -, rfl⟩
      exact sqn_nonneg _⟩
  have F0 : ∀ w, 0 ≤ F w := fun w => le_csInf (imne w) (by
    rintro _ ⟨z, -, rfl⟩
    exact sqn_nonneg _)
  obtain ⟨q0, hq0⟩ := Ωne
  have Fle : ∀ w, F w ≤ 2 * (sqn w.1 + sqn q0.2) := by
    intro w
    refine (csInf_le (bdd w) ⟨(q0, 0), ⟨hq0, zero_mem⟩, rfl⟩).trans ?_
    have e1 : obj w (q0, 0) = sqn (w.1 - q0.2) := by
      simp only [obj, Matrix.zero_mul, sub_zero]
    rw [e1]
    exact sqn_sub_le _ _
  set μG := gmat (Site m b × Fin (n k)) (Leaf m b × Fin r) with hμG
  set μH := gmat (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) with hμH
  set Pξ := Measure.pi fun _ : Fin (n k) => gv (Site m b × (Node m b × Fin r)) with hPξ
  have : IsProbabilityMeasure μG := gmat_probability _ _
  have : IsProbabilityMeasure μH := gmat_probability _ _
  have mR : Measurable fun G : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ => G * Rt :=
    measurable_rmul Rt
  have mF : Measurable fun w : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ ×
      Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ => F (w.1 * Rt, w.2) :=
    Fc.measurable.comp ((mR.comp measurable_fst).prodMk measurable_snd)
  have iF : Integrable (fun w => F (w.1 * Rt, w.2)) (μG.prod μH) := by
    obtain ⟨Fop, Fop0, iFop, -, bFop⟩ := operator_bound (Site m b × Fin (n k)) (Leaf m b × Fin r)
    have dom : Integrable (fun w : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ ×
        Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ =>
        2 * (Fop w.1 * sqn Rt + sqn q0.2)) (μG.prod μH) :=
      (((iFop.mul_const _).add (integrable_const _)).const_mul 2).comp_fst μH
    refine dom.mono' mF.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (F0 _)]
    refine (Fle _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) zero_le_two)
    exact bFop _ _ _
  have intF : ∫ w, F (w.1 * Rt, w.2) ∂(μG.prod μH) ≤ e6 * M := by
    rw [integral_prod _ iF]
    exact rot
  have markov : (μG.prod μH).real {w | 8 * e6 * M ≤ F (w.1 * Rt, w.2)} ≤ 1 / 8 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μG.prod μH)
      (f := fun w => F (w.1 * Rt, w.2)) (Eventually.of_forall fun w => F0 _) iF (8 * e6 * M)
    have h2 := h1.trans intF
    have h3 : 0 < e6 * M := mul_pos e60 M0
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) (show 0 < 8 * e6 * M by positivity)
    ring
  -- the same for the node inputs
  have mfield : Measurable fun ξ : Fin (n k) → Site m b × (Node m b × Fin r) → ℝ => field ξ := by
    refine measurable_pi_iff.2 fun q => measurable_pi_iff.2 fun x => ?_
    change Measurable fun ξ : Fin (n k) → Site m b × (Node m b × Fin r) → ℝ => ξ q.2 (q.1, x)
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have mC : Measurable fun ξ : Fin (n k) → Site m b × (Node m b × Fin r) → ℝ =>
      field ξ * coefMat B m b := (measurable_rmul (coefMat B m b)).comp mfield
  have same : Pξ.map (fun ξ => field ξ * coefMat B m b) = μG.map (fun G => G * Rt) := by
    have h1 := map_rmul (m := Site m b × Fin (n k)) (coefMat B m b) Rt (CtC.trans hRt.symm)
    rw [← h1, ← law_field, Measure.map_map (measurable_rmul _) mfield]
    rfl
  have : IsProbabilityMeasure Pξ := by rw [hPξ]; infer_instance
  set Bad1 := {w : (Fin (n k) → Site m b × (Node m b × Fin r) → ℝ) ×
      Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ |
      8 * e6 * M ≤ F (field w.1 * coefMat B m b, w.2)} with hBad1
  have b1 : (Pξ.prod μH).real Bad1 ≤ 1 / 8 := by
    have mS : MeasurableSet {w : Matrix (Site m b × Fin (n k)) (Leaf m b × Fin r) ℝ ×
        Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ | 8 * e6 * M ≤ F w} :=
      measurableSet_le measurable_const Fc.measurable
    have h1 : (Pξ.map fun ξ => field ξ * coefMat B m b).prod (μH.map id) =
        (Pξ.prod μH).map (Prod.map (fun ξ => field ξ * coefMat B m b) id) :=
      Measure.map_prod_map _ _ mC measurable_id
    have h2 : (μG.map fun G => G * Rt).prod (μH.map id) =
        (μG.prod μH).map (Prod.map (fun G => G * Rt) id) :=
      Measure.map_prod_map _ _ mR measurable_id
    rw [same] at h1
    have h3 := congrArg (fun μ => μ.real {w | 8 * e6 * M ≤ F w}) (h1.symm.trans h2)
    rw [map_measureReal_apply (mC.prodMap measurable_id) mS,
      map_measureReal_apply (mR.prodMap measurable_id) mS] at h3
    exact h3.trans_le markov
  set Bad2 := {ξ : Fin (n k) → Site m b × (Node m b × Fin r) → ℝ |
      ¬∀ i, |(n k : ℝ)⁻¹ * ∑ t, f i (ξ t) - ∫ x, f i x ∂(gv _)| ≤ ε1} with hBad2
  have b2 : Pξ.real Bad2 ≤ 1 / 8 := by
    refine (lln_family f fL ε10 npos).trans ?_
    rw [← hCL, div_le_iff₀ n0]
    linarith
  set Bad3 := {H : Matrix (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ℝ |
      ¬∀ w : Fin (d k) ⊕ (Leaf m b × Fin r) → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤
        Fintype.card (Fin (d k) ⊕ (Leaf m b × Fin r)) * (1 + ηH) * (w ⬝ᵥ w)} with hBad3
  have b3 : μH.real Bad3 ≤ 1 / 8 := by
    refine (good_H (Fin (d k) ⊕ (Leaf m b × Fin r)) (Leaf m b × Fin r) ηH0).trans ?_
    have c0' : (0 : ℝ) < d k + p := by
      have : (0 : ℝ) < d k := by exact_mod_cast dpos
      linarith
    rw [← hCH, dcard, div_le_iff₀ c0']
    linarith
  obtain ⟨⟨ξ, H⟩, hgood⟩ : ∃ w, w ∉ Bad1 ∪ (Bad2 ×ˢ Set.univ ∪ Set.univ ×ˢ Bad3) := by
    by_contra h
    push Not at h
    have h1 : (Pξ.prod μH).real (Bad1 ∪ (Bad2 ×ˢ Set.univ ∪ Set.univ ×ˢ Bad3)) = 1 := by
      rw [Set.eq_univ_of_forall h, probReal_univ]
    have h2 := (measureReal_union_le (μ := Pξ.prod μH) Bad1
      (Bad2 ×ˢ Set.univ ∪ Set.univ ×ˢ Bad3)).trans (add_le_add le_rfl (measureReal_union_le _ _))
    rw [h1, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one,
      one_mul] at h2
    linarith
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hgood
  obtain ⟨g1, g2, g3⟩ := hgood
  have hH : ∀ w : Fin (d k) ⊕ (Leaf m b × Fin r) → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤
      (d k + p) * (1 + ηH) * (w ⬝ᵥ w) := by
    have h1 : H ∉ Bad3 := fun h => g3 ⟨Set.mem_univ _, h⟩
    have h2 := not_not.1 h1
    intro w
    rw [← dcard]
    exact h2 w
  have hlln : ∀ i, |(n k : ℝ)⁻¹ * ∑ t, f i (ξ t) - ∫ x, f i x ∂(gv _)| ≤ ε1 := by
    have h1 : ξ ∉ Bad2 := fun h => g2 ⟨h, Set.mem_univ _⟩
    exact not_not.1 h1
  obtain ⟨z, hz, hzmin⟩ : F (field ξ * coefMat B m b, H) ∈
      obj (field ξ * coefMat B m b, H) '' (Ω ×ˢ Con) :=
    ((Ωc.prod Conc).image (objc.comp (continuous_const.prodMk continuous_id))).sInf_mem (imne _)
  have small : sqn (field ξ * coefMat B m b - z.1.2 - z.2 * Hᵀ * z.1.1) ≤ 8 * e6 * M := by
    have h1 : ¬8 * e6 * M ≤ F (field ξ * coefMat B m b, H) := g1
    change obj (field ξ * coefMat B m b, H) z ≤ _
    rw [hzmin]
    exact (not_le.1 h1).le
  -- the three families of averages
  have incf : ∀ (j : Fin m) (α : Leaf m b) (a : Fin r),
      (avg fun i => inc B j α (ξ i) a ^ 2) ≤ 2 := by
    intro j α a
    have h1 := (abs_le.1 (hlln (Sum.inr (Sum.inr (j, α, a))))).2
    have h2 : ∫ x, f (Sum.inr (Sum.inr (j, α, a))) x ∂(gv _) ≤ 1 := by
      change ∫ x, (x ⬝ᵥ Access.Canopy.coef B j α (Pi.single a 1)) * (x ⬝ᵥ Access.Canopy.coef B j α (Pi.single a 1))
        ∂(gv _) ≤ 1
      rw [integral_lin_mul, coef_dot R B hm hB, lev_self, if_pos ⟨rfl, j.2⟩]
      refine (Mpsd j _).2.trans_eq ?_
      rw [single_one_dotProduct, Pi.single_eq_same]
    have h3 : (avg fun i => inc B j α (ξ i) a ^ 2) =
        (n k : ℝ)⁻¹ * ∑ t, f (Sum.inr (Sum.inr (j, α, a))) (ξ t) := by
      rw [avg, Fintype.card_fin]
      exact congrArg _ (Finset.sum_congr rfl fun t _ => sq _)
    rw [h3]
    linarith
  have hinc : ∀ (j : Fin m) (α : Leaf m b),
      (avg fun i => inc B j α (ξ i) ⬝ᵥ inc B j α (ξ i)) ≤ 2 * r := by
    intro j α
    have e1 : (fun i => inc B j α (ξ i) ⬝ᵥ inc B j α (ξ i)) =
        fun i => ∑ a, inc B j α (ξ i) a ^ 2 :=
      funext fun i => Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [e1, avg_sum]
    refine (Finset.sum_le_sum fun a _ => incf j α a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hdev : ∀ (j : Fin m) (α : Leaf m b), ∀ w ∈ N,
      (avg fun i => ‖dev B R j α w (ξ i)‖) ≤ τ / 2 := by
    intro j α w hw
    have h1 := (abs_le.1 (hlln (Sum.inr (Sum.inl (j, α, ⟨w, hw⟩))))).2
    have h2 : ∫ x, f (Sum.inr (Sum.inl (j, α, ⟨w, hw⟩))) x ∂(gv _) ≤ τ / 4 := by
      refine (integral_le_sqrt (memLp_dev B hb j α w (Mpsd j w).1)
        (dev_sq B hm hb hB j α w)).trans ?_
      rw [Real.sqrt_inv, ← one_div]
      exact hb2
    have h3 : (avg fun i => ‖dev B R j α w (ξ i)‖) =
        (n k : ℝ)⁻¹ * ∑ t, f (Sum.inr (Sum.inl (j, α, ⟨w, hw⟩))) (ξ t) := by
      rw [avg, Fintype.card_fin]
      rfl
    rw [h3]
    linarith
  have hZ : ∀ (α : Leaf m b) (a : Fin r → ℝ),
      (avg fun i => (a ⬝ᵥ ∑ j : Fin m, inc B j α (ξ i)) ^ 2) ≤ (1 + τ) * (a ⬝ᵥ a) := by
    intro α a
    set y : Matrix (Fin (n k)) (Fin r) ℝ := Matrix.of fun i => ∑ j : Fin m, inc B j α (ξ i) with hy
    have entry : ∀ a a', |Matrix.of (mstat y) a a' - (1 : Matrix (Fin r) (Fin r) ℝ) a a'| ≤ ε1 := by
      intro a a'
      have h1 := hlln (Sum.inl (α, a, a'))
      have h2 : ∫ x, f (Sum.inl (α, a, a')) x ∂(gv _) = (1 : Matrix (Fin r) (Fin r) ℝ) a a' := by
        change ∫ x, (x ⬝ᵥ total B α (Pi.single a 1)) * (x ⬝ᵥ total B α (Pi.single a' 1))
          ∂(gv _) = _
        rw [integral_lin_mul, total_dot B hm hB hlast, single_one_dotProduct, Pi.single_apply,
          one_apply]
      have h3 : mstat y a a' = (n k : ℝ)⁻¹ * ∑ t, f (Sum.inl (α, a, a')) (ξ t) := by
        rw [mstat, avg, Fintype.card_fin]
        refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
        have e1 : ∀ a, y t a = ξ t ⬝ᵥ total B α (Pi.single a 1) := by
          intro a
          rw [← dot_total, single_one_dotProduct]
          rfl
        rw [e1, e1]
        rfl
      rw [of_apply, h3, ← h2]
      exact h1
    have h1 := (abs_le.1 (quad_close entry a)).2
    rw [quad_mstat, one_mulVec] at h1
    have h2 : (r : ℝ) * ε1 * (a ⬝ᵥ a) ≤ τ * (a ⬝ᵥ a) :=
      mul_le_mul_of_nonneg_right ε12 (dot_nonneg' a)
    have e1 : (fun i => (a ⬝ᵥ ∑ j : Fin m, inc B j α (ξ i)) ^ 2) = fun i => (a ⬝ᵥ y i) ^ 2 := rfl
    rw [e1]
    linarith
  have htest := test_all B R hm hb npos hsym hpsd hmono hlast hτ β0.le N hN ξ hdev hinc
    (B3.trans (by linarith)) (B4.trans (by linarith))
  -- the dimension of the noise and the normalisation
  obtain ⟨h, hh'⟩ : ∃ z : ℝ, z = (d k + p) * (1 + ηH) := ⟨_, rfl⟩
  have h0 : 0 ≤ h := by rw [hh']; positivity
  have hrat : h / (u ^ 2 * n k) ≤ 1 + 2 * ηH := by
    refine le_of_eq_of_le ?_ hh
    rw [hh']
    have := n0.ne'
    have := hu.ne'
    field_simp
  obtain ⟨cc, hcc⟩ : ∃ z : ℝ, z = √(max 1 (h / (u ^ 2 * n k))) := ⟨_, rfl⟩
  have cc1 : 1 ≤ cc := by
    rw [hcc]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_max_left _ _)
  have cc0 : cc ≠ 0 := (lt_of_lt_of_le one_pos cc1).ne'
  have hcn : h / (u ^ 2 * n k) ≤ cc ^ 2 := by
    rw [hcc, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
    exact le_max_right _ _
  have ccle : cc ≤ 1 + ηH := by
    rw [hcc]
    have h1 : max 1 (h / (u ^ 2 * n k)) ≤ (1 + ηH) ^ 2 := by
      refine max_le ?_ (hrat.trans ?_)
      · nlinarith
      · nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  -- the gap between the tree and the box
  let O : Leaf m b → Matrix (Fin (n k)) (Fin r) ℝ := fun α => Matrix.of fun i =>
    out u (Access.Arbor.row u z.2 H z.1.1 B ξ cc (α, i))
  let Y : Leaf m b → Matrix (Fin (n k)) (Fin r) ℝ := fun α => Access.Canopy.lift α z.1.2
  have hzΩ : z.1 ∈ Ω := hz.1
  have hU : z.2 ∈ contractions (Site m b × Fin (n k)) (Leaf m b × Fin r) := hz.2
  rw [← hh'] at hH
  have hD : (avg fun q : Leaf m b × Fin (n k) =>
      (O q.1 q.2 - Y q.1 q.2) ⬝ᵥ (O q.1 q.2 - Y q.1 q.2)) ≤ D0 := by
    have g := Access.Arbor.gap (n := n k) u z.2 H z.1.1 B ξ cc hm hb npos (h := h) cc0 hU hH hzΩ.1 hlast
      hu.ne' z.1.2
    have e1 : (avg fun q : Leaf m b × Fin (n k) =>
        (O q.1 q.2 - Y q.1 q.2) ⬝ᵥ (O q.1 q.2 - Y q.1 q.2)) =
        (Fintype.card (Leaf m b) : ℝ)⁻¹ * ∑ α, (n k : ℝ)⁻¹ * ∑ i, ∑ a,
          (out u (Access.Arbor.row u z.2 H z.1.1 B ξ cc (α, i)) a -
            Access.Canopy.lift α z.1.2 i a) ^ 2 := by
      rw [avg_prod fun α i => (O α i - Y α i) ⬝ᵥ (O α i - Y α i)]
      simp only [avg, Fintype.card_fin]
      refine congrArg _ (Finset.sum_congr rfl fun α _ => congrArg _
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_))
      exact (sq _).symm
    rw [e1]
    refine g.trans ?_
    have t1 : 2 * (sqn (field ξ * coefMat B m b - z.1.2 - z.2 * Hᵀ * z.1.1) /
        (Fintype.card (Leaf m b) * n k)) ≤ D0 / 2 := by
      have h1 : sqn (field ξ * coefMat B m b - z.1.2 - z.2 * Hᵀ * z.1.1) /
          (Fintype.card (Leaf m b) * n k) ≤ 8 * e6 * M / (L1 * n k) := by
        rw [← hL1]
        exact div_le_div_of_nonneg_right small (by positivity)
      have h2 : 8 * e6 * M / (L1 * n k) = D0 / 4 := by
        rw [he6, MS]
        have := n0.ne'
        have := L10.ne'
        have := S10.ne'
        field_simp
        ring
      linarith
    have t2 : 2 * u ^ 2 * (1 - cc⁻¹) ^ 2 * r * (h / (u ^ 2 * n k)) ≤ D0 / 2 := by
      have c0' : 0 < cc := lt_of_lt_of_le one_pos cc1
      have i1 : cc⁻¹ ≤ 1 := inv_le_one_of_one_le₀ cc1
      have i2 : 1 - cc⁻¹ ≤ ηH := by
        have i3 : 1 - cc⁻¹ ≤ cc - 1 := by
          have i4 : cc * cc⁻¹ = 1 := mul_inv_cancel₀ cc0
          nlinarith only [mul_nonneg (sub_nonneg.2 cc1) (sub_nonneg.2 i1), i4]
        exact i3.trans (by linarith only [ccle])
      have i5 : (1 - cc⁻¹) ^ 2 ≤ ηH := by
        have i6 := pow_le_pow_left₀ (sub_nonneg.2 i1) i2 2
        have i6' : ηH ^ 2 ≤ ηH := by
          rw [sq]
          exact mul_le_of_le_one_left ηH0.le ηH1
        exact i6.trans i6'
      have i7 : h / (u ^ 2 * n k) ≤ 3 := by linarith only [hrat, ηH1]
      have i8 : 0 ≤ h / (u ^ 2 * n k) := div_nonneg h0 (by positivity)
      have i9 : 2 * u ^ 2 * (1 - cc⁻¹) ^ 2 * r ≤ 2 * u ^ 2 * ηH * r := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i5 (by positivity))
          (Nat.cast_nonneg _)
      refine (mul_le_mul i9 i7 i8 (by positivity)).trans ?_
      have e2 : 2 * u ^ 2 * ηH * r * 3 = 6 * u ^ 2 * r * ηH := by ring
      rw [e2]
      exact ηH2
    linarith
  have hY : ∀ α, Y α ∈ box N (1 / G) (T / G) y0 := hzΩ.2.2
  have y0T : ∀ a, mstat y0 a a ≤ T := fun a => (le_abs_self _).trans (TB X0 X0V a a)
  have hcos := compare_cos (A := Leaf m b) npos y0 Y O N hD hY y0T TG D01 hτ β0.le hN
    (B1.trans (by linarith)) (B2.trans (by linarith)) G1 D02
  have hsq := compare_sq (A := Leaf m b) npos y0 Y O N hD hY y0T TG D01 G2 D03
  -- the conclusion
  obtain ⟨ν, hν, hW⟩ := finish (ε := ε / 2) (e := e) (σ := σ) hτ.le hm hb npos hcl z.2 H z.1.1
    B R ξ cc h h0 cc0 hcn hU hH hzΩ.1 hsym hpsd hmono hstep hlast
    (by rw [hσ]; linarith) htest hZ hinc y0 hsq hcos
  exact far_of_near outputs_prob hε ⟨ν, hν, hW⟩ X0V.1

/-- **Theorem 1 for noise-stable rules,** as a limit: if the rules have orthonormal columns and
are uniformly noise stable, the rows of the output lie near the region with probability tending
to one. -/
theorem stable_confinement (r : ℕ) {u : ℝ} (hu : 0 < u) (n d : ℕ → ℕ) (hg : Growing n d u)
    (Q : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ)
    (hQ : ∀ᶠ k in atTop, Measurable (Q k) ∧ ∀ X, (Q k X)ᵀ * Q k X = 1)
    (stable : ∀ η > (0 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ k in atTop, defect (Q k) ρ ≤ ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ENNReal.ofReal ε ≤ distW2 (rowLaw (X * Q k X)) (region r u)}) atTop (𝓝 0) := by
  refine tendsto_of_small fun δ hδ => ?_
  obtain ⟨η, η0, h⟩ := stable_core r hu hε hδ
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ := stable η η0
  exact (h ρ ρ0 ρ1 n d hg Q ((hQ.and hρ).mono fun k hk => ⟨hk.1.1, hk.1.2, hk.2⟩)).mono
    fun k hk => hk.le

end Access.Summit

#print axioms Access.Summit.stable_core
#print axioms Access.Summit.stable_confinement
