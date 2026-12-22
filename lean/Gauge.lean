import Arbor
import Stable

/-! The Gaussian events used by the tree construction hold with high probability, and a few facts
which join the tree to the common rotation lemma. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access.Gauge

open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift Access.Timber

variable {m b r n : ℕ}

/-! ### Laws -/

/-- The rows at the sites are independent Gaussian blocks. -/
lemma gmat_sites (m b n d : ℕ) :
    (gmat (Site m b × Fin n) (Fin d)).map (fun X s (p : Fin n × Fin d) => X (s, p.1) p.2) =
      Measure.pi fun _ : Site m b => gv (Fin n × Fin d) := by
  have hm : Measurable fun (X : Matrix (Site m b × Fin n) (Fin d) ℝ) (s : Site m b)
      (p : Fin n × Fin d) => X (s, p.1) p.2 := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun p => ?_
    change Measurable fun X : Site m b × Fin n → Fin d → ℝ => X (s, p.1) p.2
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h0 : IsProbabilityMeasure ((gmat (Site m b × Fin n) (Fin d)).map
      fun X s (p : Fin n × Fin d) => X (s, p.1) p.2) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  change _ = gm (Site m b) (Fin n × Fin d)
  refine ext_char fun a => ?_
  rw [char_gm]
  refine (integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable).trans ?_
  set c : Site m b × Fin n → Fin d → ℝ := fun q j => a q.1 (q.2, j) with hc
  have e : ∀ X : Matrix (Site m b × Fin n) (Fin d) ℝ,
      (∑ s, (fun p : Fin n × Fin d => X (s, p.1) p.2) ⬝ᵥ a s) = ∑ q, X q ⬝ᵥ c q := by
    intro X
    rw [Fintype.sum_prod_type (f := fun q : Site m b × Fin n => X q ⬝ᵥ c q)]
    exact Finset.sum_congr rfl fun s _ =>
      Fintype.sum_prod_type (f := fun p : Fin n × Fin d => X (s, p.1) p.2 * a s p)
  have e2 : ∑ q, c q ⬝ᵥ c q = ∑ s, a s ⬝ᵥ a s := by
    rw [Fintype.sum_prod_type (f := fun q : Site m b × Fin n => c q ⬝ᵥ c q)]
    exact Finset.sum_congr rfl fun s _ =>
      (Fintype.sum_prod_type (f := fun p : Fin n × Fin d => a s p * a s p)).symm
  simp only [e]
  rw [← e2]
  exact char_gm (ι := Site m b × Fin n) (κ := Fin d) c

/-- The first block of columns of a Gaussian matrix is a Gaussian matrix. -/
lemma gmat_first (μ : Type) [Fintype μ] (d P : Type) [Fintype d] [Fintype P] [DecidableEq d] :
    (gmat μ (d ⊕ P)).map (fun X => X.submatrix id Sum.inl) = gmat μ d := by
  set J : Matrix (d ⊕ P) d ℝ := fromRows 1 0 with hJ
  have e : (fun X : Matrix μ (d ⊕ P) ℝ => X.submatrix id Sum.inl) = fun X => X * J := by
    funext X
    ext i j
    rw [submatrix_apply, mul_apply, Fintype.sum_sum_type]
    simp [hJ, fromRows_apply_inl, fromRows_apply_inr, one_apply]
  have h : Jᵀ * J = (1 : Matrix d d ℝ)ᵀ * 1 := by
    rw [hJ, transpose_fromRows, fromCols_mul_fromRows]
    simp
  rw [e, map_rmul (m := μ) J (1 : Matrix d d ℝ) h]
  have e2 : (fun G : Matrix μ d ℝ => G * (1 : Matrix d d ℝ)) = id := by
    funext G
    exact Matrix.mul_one G
  rw [e2, Measure.map_id]

/-! ### Forms -/

lemma quad_le_trace {s : Type} [Fintype s] {M : Matrix s s ℝ} (hM : M.PosSemidef)
    (a : s → ℝ) : a ⬝ᵥ M *ᵥ a ≤ trace M * (a ⬝ᵥ a) := by
  obtain ⟨B, hB⟩ := psd_factor hM
  rw [← hB, quad_gram, ← sqn_trace, dotProduct, sqn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) a
  have e : a ⬝ᵥ a = ∑ j, a j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [e, ← sq]
  exact h

lemma psd_of_form {M : Matrix (Fin r) (Fin r) ℝ} (hs : Mᵀ = M) (h : ∀ a, 0 ≤ a ⬝ᵥ M *ᵥ a) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · change Mᴴ = M
    rw [conjTranspose_eq_transpose_of_trivial, hs]
  · rw [star_trivial]
    exact h a

lemma tendsto_quad {α : Type*} {l : Filter α} {A : α → Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (h : ∀ i j, Tendsto (fun k => A k i j) l (𝓝 (B i j)))
    (a : Fin r → ℝ) : Tendsto (fun k => a ⬝ᵥ A k *ᵥ a) l (𝓝 (a ⬝ᵥ B *ᵥ a)) := by
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  change Tendsto (fun k => ∑ j, A k i j * a j) l (𝓝 (∑ j, B i j * a j))
  exact tendsto_finsetSum _ fun j _ => (h i j).mul_const _

lemma bounded_limit {α : Type*} (l : Ultrafilter α) {f : α → ℝ} {C : ℝ}
    (h : ∀ᶠ k in (l : Filter α), |f k| ≤ C) :
    Tendsto f l (𝓝 (limUnder (l : Filter α) f)) := by
  refine tendsto_nhds_limUnder ?_
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1
    (isCompact_Icc (a := -C) (b := C)) (l.map f) (by
      rw [le_principal_iff]
      exact mem_map.2 (h.mono fun k hk => abs_le.1 hk))
  exact ⟨x, hx⟩

/-! ### The events -/

section events
variable {S : Type*} [Fintype S]

/-- A Gaussian matrix with many rows has an almost scalar Gram matrix. -/
lemma good_H (D P : Type) [Fintype D] [Nonempty D] [Fintype P] [DecidableEq P] {η : ℝ}
    (hη : 0 < η) : (gmat D P).real
      {H | ¬∀ w : D → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ Fintype.card D * (1 + η) * (w ⬝ᵥ w)} ≤
      (∑ p : P, ∑ q : P, (∫ x, ((x ⬝ᵥ Pi.single p 1) * (x ⬝ᵥ Pi.single q 1)) ^ 2 ∂(gv P)) /
        (η / (Fintype.card P + 1)) ^ 2) / Fintype.card D := by
  set η1 : ℝ := η / (Fintype.card P + 1) with hη1
  have η10 : 0 < η1 := by positivity
  have N0 : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  set E : P → P → Set (Matrix D P ℝ) := fun p q =>
    {H | η1 ≤ |(Fintype.card D : ℝ)⁻¹ * ∑ i, (H i ⬝ᵥ Pi.single p 1) * (H i ⬝ᵥ Pi.single q 1) -
      ∫ x, (x ⬝ᵥ Pi.single p 1) * (x ⬝ᵥ Pi.single q 1) ∂(gv P)|} with hE
  have each : ∀ p q, (gmat D P).real (E p q) ≤
      (∫ x, ((x ⬝ᵥ Pi.single p 1) * (x ⬝ᵥ Pi.single q 1)) ^ 2 ∂(gv P)) /
        (Fintype.card D * η1 ^ 2) := fun p q =>
    lln (ι := D) (memLp_lin_mul (Pi.single p 1) (Pi.single q 1)) η10
  have sub : {H : Matrix D P ℝ | ¬∀ w : D → ℝ,
      (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ Fintype.card D * (1 + η) * (w ⬝ᵥ w)} ⊆ ⋃ p, ⋃ q, E p q := by
    intro H hH
    by_contra hc
    refine hH fun w => ?_
    simp only [Set.mem_iUnion, not_exists, hE, Set.mem_ofPred_eq, not_le] at hc
    have gram : ∀ p q, |(Hᵀ * H) p q - Fintype.card D * (1 : Matrix P P ℝ) p q| ≤
        Fintype.card D * η1 := by
      intro p q
      have h1 := (hc p q).le
      have e1 : ∫ x, (x ⬝ᵥ Pi.single p 1) * (x ⬝ᵥ Pi.single q 1) ∂(gv P) =
          (1 : Matrix P P ℝ) p q := by
        rw [integral_lin_mul, single_one_dotProduct, Pi.single_apply, one_apply]
      have e2 : ∑ i, (H i ⬝ᵥ Pi.single p 1) * (H i ⬝ᵥ Pi.single q 1) = (Hᵀ * H) p q := by
        rw [mul_apply]
        simp only [dotProduct_single_one, transpose_apply]
      rw [e1, e2] at h1
      have e3 : (Hᵀ * H) p q - Fintype.card D * (1 : Matrix P P ℝ) p q = Fintype.card D *
          ((Fintype.card D : ℝ)⁻¹ * (Hᵀ * H) p q - (1 : Matrix P P ℝ) p q) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ N0.ne', one_mul]
      rw [e3, abs_mul, abs_of_pos N0]
      exact mul_le_mul_of_nonneg_left h1 N0.le
    have op : ∀ x : P → ℝ, (H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≤ Fintype.card D * (1 + η) * (x ⬝ᵥ x) := by
      intro x
      have xx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have e : (H *ᵥ x) ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (Hᵀ * H) *ᵥ x := (quad_gram H x).symm
      set M : Matrix P P ℝ := Hᵀ * H - (Fintype.card D : ℝ) • 1 with hM
      have e2 : x ⬝ᵥ (Hᵀ * H) *ᵥ x = Fintype.card D * (x ⬝ᵥ x) + x ⬝ᵥ M *ᵥ x := by
        rw [hM, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        ring
      have small : x ⬝ᵥ M *ᵥ x ≤ Fintype.card D * η1 * (∑ p, |x p|) ^ 2 := by
        have e3 : x ⬝ᵥ M *ᵥ x = ∑ p, ∑ q, x p * (M p q * x q) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
        rw [e3, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        have h2 : |M p q| ≤ Fintype.card D * η1 := by
          rw [hM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          exact gram p q
        calc x p * (M p q * x q) ≤ |x p * (M p q * x q)| := le_abs_self _
          _ = |M p q| * (|x p| * |x q|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ Fintype.card D * η1 * (|x p| * |x q|) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
      have cs : (∑ p, |x p|) ^ 2 ≤ Fintype.card P * (x ⬝ᵥ x) := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset P))
          (f := fun p => |x p|)
        simpa [dotProduct, sq_abs, sq] using h3
      have frac : η1 * Fintype.card P ≤ η := by
        rw [hη1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      rw [e, e2]
      have : x ⬝ᵥ M *ᵥ x ≤ Fintype.card D * η * (x ⬝ᵥ x) := by
        refine small.trans ((mul_le_mul_of_nonneg_left cs (by positivity)).trans ?_)
        have : (Fintype.card D : ℝ) * η1 * (Fintype.card P * (x ⬝ᵥ x)) =
            Fintype.card D * (η1 * Fintype.card P) * (x ⬝ᵥ x) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left frac N0.le) xx
      linarith
    set v := Hᵀ *ᵥ w with hv
    have ww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have vv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have e1 : v ⬝ᵥ v = w ⬝ᵥ (H *ᵥ v) := by
      conv_lhs => arg 1; rw [hv]
      rw [mulVec_transpose, ← dotProduct_mulVec]
    have cs : (w ⬝ᵥ (H *ᵥ v)) ^ 2 ≤ (w ⬝ᵥ w) * ((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (H *ᵥ v)
      simpa [dotProduct, sq] using h
    have h2 : (v ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (Fintype.card D * (1 + η) * (v ⬝ᵥ v)) := by
      calc (v ⬝ᵥ v) ^ 2 = (w ⬝ᵥ (H *ᵥ v)) ^ 2 := by rw [← e1]
        _ ≤ (w ⬝ᵥ w) * ((H *ᵥ v) ⬝ᵥ (H *ᵥ v)) := cs
        _ ≤ _ := mul_le_mul_of_nonneg_left (op v) ww
    rcases eq_or_lt_of_le vv with h0 | h0
    · rw [← h0]
      positivity
    · have h3 : (v ⬝ᵥ v) * (v ⬝ᵥ v) ≤ (Fintype.card D * (1 + η) * (w ⬝ᵥ w)) * (v ⬝ᵥ v) := by
        rw [← sq]
        exact h2.trans_eq (by ring)
      exact le_of_mul_le_mul_right h3 h0
  refine (measureReal_mono sub).trans ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun q _ => (each p q).trans_eq ?_
  rw [div_div, mul_comm]

end events

/-! ### The node averages -/

section node
variable (B : ℕ → Matrix (Fin r) (Fin r) ℝ)

/-- The linear functional giving one coordinate of the path of a leaf. -/
noncomputable def total (α : Leaf m b) (a : Fin r → ℝ) : Site m b × (Node m b × Fin r) → ℝ :=
  ∑ j : Fin m, coef B j α a

lemma dot_total (α : Leaf m b) (a : Fin r → ℝ) (x : Site m b × (Node m b × Fin r) → ℝ) :
    a ⬝ᵥ ∑ j : Fin m, inc B j α x = x ⬝ᵥ total B α a := by
  rw [total, dotProduct_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => inc_dot B j α x a

lemma total_basis (α : Leaf m b) (a : Fin r → ℝ) :
    total B α a = ∑ k, a k • total B (m := m) (b := b) α (Pi.single k 1) := by
  unfold total
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => coef_sum B j α a

variable {R : ℕ → Matrix (Fin r) (Fin r) ℝ}

lemma total_dot (hm : 0 < m) (hB : ∀ a ≤ m, (B a)ᵀ * B a = step R a) (hlast : R m = 1)
    (α : Leaf m b) (v w : Fin r → ℝ) : total B α v ⬝ᵥ total B α w = v ⬝ᵥ w := by
  have h : ∀ j j' : Fin m, coef B j α v ⬝ᵥ coef B j' α w =
      if j = j' then v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w else 0 := by
    intro j j'
    rw [coef_dot R B hm hB, lev_self]
    simp only [j.2, and_true]
  rw [total, total, sum_dotProduct]
  simp only [dotProduct_sum, h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec,
    Fin.sum_univ_eq_sum_range (fun j => qc R m (j + 1) - qc R m j),
    Finset.sum_range_sub (qc R m)]
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e : qc R m m - qc R m 0 = 1 := by
    rw [qc, qc, div_self m0, one_smul, hlast]
    simp
  rw [e, one_mulVec]

/-- The increment at one depth has covariance at most the identity. -/
lemma increment_le (hm : 0 < m) (hlast : R m = 1) (hpsd : ∀ j ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R j *ᵥ a)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    {j : ℕ} (hj : j < m) (a : Fin r → ℝ) :
    0 ≤ a ⬝ᵥ (qc R m (j + 1) - qc R m j) *ᵥ a ∧
      a ⬝ᵥ (qc R m (j + 1) - qc R m j) *ᵥ a ≤ a ⬝ᵥ a := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : a ⬝ᵥ (qc R m (j + 1) - qc R m j) *ᵥ a =
      ((j : ℝ) + 1) / m * (a ⬝ᵥ R (j + 1) *ᵥ a) - (j : ℝ) / m * (a ⬝ᵥ R j *ᵥ a) := by
    simp only [qc, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  have h1 := hmono j (j + 1) (Nat.le_succ j) hj a
  have h2 := hpsd j hj.le a
  have h3 := hmono (j + 1) m hj le_rfl a
  rw [hlast, one_mulVec] at h3
  have h4 := hpsd (j + 1) hj a
  have f1 : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) m0.le
  have f2 : ((j : ℝ) + 1) / m ≤ 1 := by
    rw [div_le_one m0]
    exact_mod_cast hj
  have f0 : 0 ≤ (j : ℝ) / m := by positivity
  rw [e]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul f1 h1 h2 (by positivity)
    linarith
  · have h5 := mul_le_mul_of_nonneg_right f2 h4
    have h6 := mul_nonneg f0 h2
    linarith

lemma inc_coord (j : Fin m) (α : Leaf m b) (x : Site m b × (Node m b × Fin r) → ℝ) (k : Fin r) :
    inc B j α x k = x ⬝ᵥ coef B j α (Pi.single k 1) := rfl

/-- The error of the characteristic function of one increment, averaged over the children. -/
noncomputable def dev (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : Fin m) (α : Leaf m b)
    (v : Fin r → ℝ) (x : Site m b × (Node m b × Fin r) → ℝ) : ℂ :=
  (b : ℂ)⁻¹ * ∑ a : Fin b,
    Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) x : ℝ) * Complex.I) -
    (Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) : ℂ)

lemma measurable_dev (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ) :
    Measurable (dev B R j α v) := by
  unfold dev
  simp only [inc_dot]
  refine Measurable.sub_const (Measurable.const_mul (Finset.measurable_sum _ fun a _ => ?_) _) _
  exact ((Complex.measurable_ofReal.comp (measurable_lin _)).mul_const _).cexp

lemma norm_dev_le (hb : 0 < b) (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ)
    (x : Site m b × (Node m b × Fin r) → ℝ)
    (hv : 0 ≤ v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) : ‖dev B R j α v x‖ ≤ 2 := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(b : ℂ)⁻¹ * ∑ a : Fin b,
      Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) x : ℝ) * Complex.I)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ b0, mul_one]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : ‖(Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma memLp_dev (hb : 0 < b) (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ)
    (hv : 0 ≤ v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) :
    MemLp (fun x => ‖dev B R j α v x‖) 2 (gv (Site m b × (Node m b × Fin r))) :=
  MemLp.of_bound (measurable_dev B j α v).norm.aestronglyMeasurable 2
    (Eventually.of_forall fun x => by
      rw [norm_norm]
      exact norm_dev_le B hb j α v x hv)

/-- Distinct children have independent increments, so their average is accurate. -/
lemma dev_sq (hm : 0 < m) (hb : 0 < b) (hB : ∀ a ≤ m, (B a)ᵀ * B a = step R a) (j : Fin m)
    (α : Leaf m b) (v : Fin r → ℝ) :
    ∫ x, ‖dev B R j α v x‖ ^ 2 ∂(gv (Site m b × (Node m b × Fin r))) ≤ (b : ℝ)⁻¹ := by
  set s : ℝ := v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v with hs
  set lam : ℝ := Real.exp (-s / 2) with hlam
  set c : Fin b → Site m b × (Node m b × Fin r) → ℝ :=
    fun a => coef B j (Function.update α j a) v with hc
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have cc : ∀ a a', c a ⬝ᵥ c a' = if a = a' then s else 0 := by
    intro a a'
    rw [hc]
    simp only
    rw [coef_dot R B hm hB]
    by_cases h : a = a'
    · subst h
      rw [if_pos ⟨rfl, by rw [lev_self]; exact j.2⟩, if_pos rfl]
    · rw [if_neg, if_neg h]
      rintro ⟨-, h1⟩
      have h2 : agree (j.val + 1) (Function.update α j a) (Function.update α j a') :=
        (agree_iff (m := m) (b := b) j.2).2 h1
      have h3 := h2 j (Nat.lt_succ_self _)
      rw [Function.update_self, Function.update_self] at h3
      exact h h3
  have lamsq : lam * lam = Real.exp (-s) := by
    rw [hlam, ← Real.exp_add]; congr 1; ring
  have expand : ∀ x, ‖dev B R j α v x‖ ^ 2 = (b : ℝ)⁻¹ ^ 2 * ∑ a, ∑ a',
      (Real.cos (x ⬝ᵥ (c a - c a')) - lam * Real.cos (x ⬝ᵥ c a) -
        lam * Real.cos (x ⬝ᵥ c a') + lam * lam) := by
    intro x
    set C : ℝ := ∑ a, (Real.cos (x ⬝ᵥ c a) - lam) with hC
    set S : ℝ := ∑ a, Real.sin (x ⬝ᵥ c a) with hS
    have e : dev B R j α v x = (((b : ℝ)⁻¹ * C : ℝ) : ℂ) +
        (((b : ℝ)⁻¹ * S : ℝ) : ℂ) * Complex.I := by
      have e1 : ∀ a : Fin b, Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) x : ℝ) *
          Complex.I) = (Real.cos (x ⬝ᵥ c a) : ℂ) + (Real.sin (x ⬝ᵥ c a) : ℂ) * Complex.I := by
        intro a
        rw [inc_dot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      unfold dev
      rw [← hs, ← hlam]
      simp only [e1]
      rw [hC, hS, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have b0' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
      push_cast
      field_simp
      ring
    rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
    have e2 : C * C + S * S = ∑ a, ∑ a', (Real.cos (x ⬝ᵥ (c a - c a')) -
        lam * Real.cos (x ⬝ᵥ c a) - lam * Real.cos (x ⬝ᵥ c a') + lam * lam) := by
      rw [hC, hS, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [dotProduct_sub, Real.cos_sub]
      ring
    rw [← e2]
    ring
  have ic : ∀ w : Site m b × (Node m b × Fin r) → ℝ,
      Integrable (fun x => Real.cos (x ⬝ᵥ w)) (gv (Site m b × (Node m b × Fin r))) := fun w =>
    Integrable.of_bound (Real.measurable_cos.comp (measurable_lin w)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have term : ∀ a a', Integrable (fun x => Real.cos (x ⬝ᵥ (c a - c a')) -
      lam * Real.cos (x ⬝ᵥ c a) - lam * Real.cos (x ⬝ᵥ c a') + lam * lam)
      (gv (Site m b × (Node m b × Fin r))) ∧
      ∫ x, (Real.cos (x ⬝ᵥ (c a - c a')) - lam * Real.cos (x ⬝ᵥ c a) -
        lam * Real.cos (x ⬝ᵥ c a') + lam * lam) ∂(gv (Site m b × (Node m b × Fin r))) =
      if a = a' then 1 - lam * lam else 0 := by
    intro a a'
    have i1 := ic (c a - c a')
    have i2 := (ic (c a)).const_mul lam
    have i3 := (ic (c a')).const_mul lam
    have i12 : Integrable (fun x => Real.cos (x ⬝ᵥ (c a - c a')) - lam * Real.cos (x ⬝ᵥ c a))
        (gv (Site m b × (Node m b × Fin r))) := i1.sub i2
    have i123 : Integrable (fun x => Real.cos (x ⬝ᵥ (c a - c a')) - lam * Real.cos (x ⬝ᵥ c a) -
        lam * Real.cos (x ⬝ᵥ c a')) (gv (Site m b × (Node m b × Fin r))) := i12.sub i3
    refine ⟨i123.add (integrable_const _), ?_⟩
    have single : ∀ a0, ∫ x, Real.cos (x ⬝ᵥ c a0) ∂(gv (Site m b × (Node m b × Fin r))) =
        lam := by
      intro a0
      rw [cos_lin, cc, if_pos rfl, hlam]
    rw [integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, single, single, integral_const, probReal_univ,
      one_smul, cos_lin]
    have q : (c a - c a') ⬝ᵥ (c a - c a') = if a = a' then 0 else 2 * s := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, cc, cc, cc, cc]
      by_cases h : a = a'
      · subst h; simp
      · rw [if_pos rfl, if_neg h, if_neg (Ne.symm h), if_pos rfl, if_neg h]; ring
    rw [q]
    by_cases h : a = a'
    · rw [if_pos h, if_pos h, neg_zero, zero_div, Real.exp_zero]; ring
    · have e : Real.exp (-(2 * s) / 2) = lam * lam := by
        rw [lamsq]; congr 1; ring
      rw [if_neg h, if_neg h, e]; ring
  simp only [expand]
  rw [integral_const_mul, integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun a' _ => (term a a').1]
  have inner : ∀ a, ∫ x, ∑ a', (Real.cos (x ⬝ᵥ (c a - c a')) - lam * Real.cos (x ⬝ᵥ c a) -
      lam * Real.cos (x ⬝ᵥ c a') + lam * lam) ∂(gv (Site m b × (Node m b × Fin r))) =
      1 - lam * lam := by
    intro a
    rw [integral_finsetSum _ fun a' _ => (term a a').1]
    simp only [(term a _).2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (b : ℝ)⁻¹ ^ 2 * (b * (1 - lam * lam)) = (b : ℝ)⁻¹ * (1 - lam * lam) := by
    have := b0.ne'
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (inv_nonneg.2 b0.le)
    (by nlinarith [mul_self_nonneg lam])

/-- The node average changes slowly with the frequency. -/
lemma dev_close (hb : 0 < b) (j : Fin m) (α : Leaf m b) (v w : Fin r → ℝ)
    (x : Site m b × (Node m b × Fin r) → ℝ) :
    ‖dev B R j α v x‖ ≤ ‖dev B R j α w x‖ +
      (b : ℝ)⁻¹ * ∑ a : Fin b, |(v - w) ⬝ᵥ inc B j (Function.update α j a) x| +
      |Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) -
        Real.exp (-(w ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w) / 2)| := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  set X : Fin b → ℝ := fun a => v ⬝ᵥ inc B j (Function.update α j a) x with hX
  set Y : Fin b → ℝ := fun a => w ⬝ᵥ inc B j (Function.update α j a) x with hY
  set lv := Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) with hlv
  set lw := Real.exp (-(w ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w) / 2) with hlw
  have dv : dev B R j α v x = (b : ℂ)⁻¹ * ∑ a, Complex.exp ((X a : ℝ) * Complex.I) - (lv : ℂ) :=
    rfl
  have dw : dev B R j α w x = (b : ℂ)⁻¹ * ∑ a, Complex.exp ((Y a : ℝ) * Complex.I) - (lw : ℂ) :=
    rfl
  have e : dev B R j α v x = dev B R j α w x +
      (b : ℂ)⁻¹ * ∑ a, (Complex.exp ((X a : ℝ) * Complex.I) -
        Complex.exp ((Y a : ℝ) * Complex.I)) - ((lv - lw : ℝ) : ℂ) := by
    rw [dv, dw, Finset.sum_sub_distrib]
    push_cast
    ring
  have lip : ∀ a, ‖Complex.exp ((X a : ℝ) * Complex.I) - Complex.exp ((Y a : ℝ) * Complex.I)‖ ≤
      |(v - w) ⬝ᵥ inc B j (Function.update α j a) x| := by
    intro a
    have e1 : Complex.exp ((X a : ℝ) * Complex.I) - Complex.exp ((Y a : ℝ) * Complex.I) =
        Complex.exp ((Y a : ℝ) * Complex.I) *
          (Complex.exp (Complex.I * ((X a - Y a : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, sub_dotProduct]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add le_rfl ?_)) (by rw [Complex.norm_real, Real.norm_eq_abs]))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => lip a))
    (inv_nonneg.2 b0.le)

end node

end Access.Gauge

#print axioms Access.Gauge.gmat_sites
#print axioms Access.Gauge.good_H
#print axioms Access.Gauge.dev_sq
#print axioms Access.Gauge.dev_close
