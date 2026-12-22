import Timber

/-! The finite row law on the tree satisfies all the conditions of the finite theorem, provided
the Gaussian averages at the nodes are accurate. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Arbor

open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift Access.Timber

variable {m b r n : ℕ} {d : Type} [Fintype d]

/-! ### Dependence on the letters -/

lemma inc_congr (B : ℕ → Matrix (Fin r) (Fin r) ℝ) (j : Fin m) {α α' : Leaf m b}
    (h : agree (j.val + 1) α α') (x : Site m b × (Node m b × Fin r) → ℝ) :
    inc B j α x = inc B j α' x := by
  have e : ∀ v, coef B j α v = coef B j α' v := by
    intro v
    funext p
    unfold coef
    congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : max a.val (t.val + 1) = j.val + 1
    · have h1 : site α t = site α' t :=
        site_eq.2 ⟨rfl, agree_mono (by omega) h⟩
      have h2 : anc a α = anc a α' := anc_eq.2 ⟨rfl, agree_mono (by omega) h⟩
      rw [h1, h2]
    · simp only [hc, and_false, if_false]
  funext k
  unfold inc
  rw [e]

variable (u : ℝ) (U : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ)
  (H Q : Matrix d (Leaf m b × Fin r) ℝ)

lemma node_congr (i : ℕ) {α α' : Leaf m b} (h : agree i α α') :
    node u U H Q i α = node u U H Q i α' := by
  have e1 : ∀ γ : Leaf m b, merge i α γ = merge i α' γ := by
    intro γ
    funext k
    unfold merge
    split_ifs with hk
    · exact h k hk
    · rfl
  have hs : ∀ t : Fin m, t.val < i → site α t = site α' t :=
    fun t ht => site_eq.2 ⟨rfl, agree_mono (by omega) h⟩
  ext row k
  simp only [node, of_apply, e1]
  refine congrArg (fun z => (√(m : ℝ))⁻¹ * z) (Finset.sum_congr rfl fun t _ => ?_)
  by_cases ht : t.val < i
  · rw [if_pos ht, if_pos ht, hs t ht]
  · rw [if_neg ht, if_neg ht]

/-! ### The size of a node average -/

lemma node_sq (hm : 0 < m) (hb : 0 < b) {R : ℕ → Matrix (Fin r) (Fin r) ℝ} {h : ℝ}
    (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hlast : R m = 1) (i : ℕ) (α : Leaf m b) (a : Fin r → ℝ) :
    ∑ row, (a ⬝ᵥ node u U H Q i α row) ^ 2 ≤ h / u ^ 2 * (a ⬝ᵥ a) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = (Fintype.card (Leaf m b) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  set w : Site m b × Fin n → ℝ := fun p => N⁻¹ * ∑ γ, av u U H Q (merge i α γ) a p with hw
  have h1 : ∀ row, (a ⬝ᵥ node u U H Q i α row) ^ 2 ≤ ∑ s, w (s, row) ^ 2 := by
    intro row
    have e : a ⬝ᵥ node u U H Q i α row =
        (√(m : ℝ))⁻¹ * ∑ t : Fin m, if t.val < i then w (site α t, row) else 0 := by
      rw [node_dot, ← hN]
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun t => if t.val < i then w (site α t, row) else 0)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : ∑ t : Fin m, (if t.val < i then w (site α t, row) else 0) ^ 2 ≤
        ∑ s, w (s, row) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (g := fun t => w (site α t, row) ^ 2) fun t _ => ?_) ?_
      · split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [← sum_path α fun s => w (s, row) ^ 2]
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [e, mul_pow, inv_sqrt_sq]
    refine le_trans ?_ h3
    rw [inv_mul_le_iff₀ hm']
    exact h2
  have h4 : ∀ p, w p ^ 2 ≤ N⁻¹ * ∑ γ, av u U H Q (merge i α γ) a p ^ 2 := by
    intro p
    have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Leaf m b)))
      (f := fun γ => av u U H Q (merge i α γ) a p)
    rw [Finset.card_univ, ← hN] at h5
    rw [hw]
    simp only
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans_eq ?_
    rw [← mul_assoc, sq, mul_assoc N⁻¹, inv_mul_cancel₀ N0.ne', mul_one]
  have h6 : ∀ γ : Leaf m b, ∑ p, av u U H Q γ a p ^ 2 ≤ h / u ^ 2 * (a ⬝ᵥ a) := by
    intro γ
    refine le_trans (le_of_eq ?_) (cap u U H Q hU hH hQ hlast γ a)
    exact Finset.sum_congr rfl fun p _ => sq _
  calc ∑ row, (a ⬝ᵥ node u U H Q i α row) ^ 2 ≤ ∑ row, ∑ s, w (s, row) ^ 2 :=
        Finset.sum_le_sum fun row _ => h1 row
    _ = ∑ p, w p ^ 2 := by rw [Finset.sum_comm, Fintype.sum_prod_type (f := fun p => w p ^ 2)]
    _ ≤ ∑ p, N⁻¹ * ∑ γ, av u U H Q (merge i α γ) a p ^ 2 := Finset.sum_le_sum fun p _ => h4 p
    _ = N⁻¹ * ∑ γ, ∑ p, av u U H Q (merge i α γ) a p ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ N⁻¹ * ∑ _γ : Leaf m b, h / u ^ 2 * (a ⬝ᵥ a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ => h6 _) (inv_nonneg.2 N0.le)
    _ = h / u ^ 2 * (a ⬝ᵥ a) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← mul_assoc,
          inv_mul_cancel₀ N0.ne', one_mul]

/-! ### The rows -/

variable (B : ℕ → Matrix (Fin r) (Fin r) ℝ)
  (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ) (c : ℝ)

/-- A row: the increments along the path of a leaf and the changes of the node averages. -/
noncomputable def row (p : Leaf m b × Fin n) : Rows r (m + 1) :=
  (fun j => if h : j.val < m then inc B ⟨j.val, h⟩ p.1 (ξ p.2) else 0,
    fun j => c⁻¹ • (node u U H Q j.val p.1 p.2 - node u U H Q (j.val - 1) p.1 p.2))

lemma incr_row (p : Leaf m b × Fin n) :
    incr (row u U H Q B ξ c p) = ∑ j : Fin m, inc B j p.1 (ξ p.2) := by
  unfold incr row
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_irrefl, dite_false, add_zero, Fin.val_castSucc, Fin.is_lt,
    dite_true, Fin.eta]

lemma telescope {M : Type*} [AddCommGroup M] (f : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (f j - f (j - 1)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    abel

lemma marks_upto (p : Leaf m b × Fin n) {i : ℕ} (hi : i ≤ m) :
    (∑ j : Fin (m + 1), if j.val ≤ i then (row u U H Q B ξ c p).2 j else 0) =
      c⁻¹ • node u U H Q i p.1 p.2 := by
  set f : ℕ → Fin r → ℝ := fun j => node u U H Q j p.1 p.2 with hf
  have e : (∑ j : Fin (m + 1), if j.val ≤ i then (row u U H Q B ξ c p).2 j else 0) =
      ∑ j ∈ Finset.range (m + 1), if j ≤ i then c⁻¹ • (f j - f (j - 1)) else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if j ≤ i then c⁻¹ • (f j - f (j - 1)) else 0) (m + 1)
  have e2 : (Finset.range (m + 1)).filter (fun j => j ≤ i) = Finset.range (i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have f0 : f 0 = 0 := by rw [hf]; simp only [node_zero]; rfl
  rw [e, ← Finset.sum_filter, e2, ← Finset.smul_sum, telescope, f0, sub_zero]

lemma disp_row (p : Leaf m b × Fin n) :
    disp (row u U H Q B ξ c p) = c⁻¹ • node u U H Q m p.1 p.2 := by
  rw [← marks_upto u U H Q B ξ c p le_rfl, disp]
  exact Finset.sum_congr rfl fun j _ => by rw [if_pos (Nat.lt_succ_iff.1 j.2)]

lemma late_row (p : Leaf m b × Fin n) {i : ℕ} (hi : i ≤ m) :
    (∑ j : Fin (m + 1), if i < j.val then (row u U H Q B ξ c p).2 j else 0) =
      c⁻¹ • (node u U H Q m p.1 p.2 - node u U H Q i p.1 p.2) := by
  have h : (∑ j : Fin (m + 1), if i < j.val then (row u U H Q B ξ c p).2 j else 0) +
      (∑ j : Fin (m + 1), if j.val ≤ i then (row u U H Q B ξ c p).2 j else 0) =
      disp (row u U H Q B ξ c p) := by
    rw [← Finset.sum_add_distrib, disp]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i < j.val
    · rw [if_pos hj, if_neg (by omega), add_zero]
    · rw [if_neg hj, if_pos (by omega), zero_add]
  rw [marks_upto u U H Q B ξ c p hi, disp_row] at h
  rw [eq_sub_of_add_eq h, smul_sub]

/-! ### The uniform law on the rows -/

/-- The uniform law on the rows. -/
noncomputable def law : Measure (Rows r (m + 1)) :=
  (Fintype.card (Leaf m b × Fin n) : ℝ≥0∞)⁻¹ • ∑ p, Measure.dirac (row u U H Q B ξ c p)

lemma integral_law {f : Rows r (m + 1) → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(law u U H Q B ξ c) =
      (Fintype.card (Leaf m b × Fin n) : ℝ)⁻¹ * ∑ p, f (row u U H Q B ξ c p) := by
  unfold law
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac' f _ hf.stronglyMeasurable, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
  · intro p _
    exact integrable_dirac' hf.stronglyMeasurable enorm_lt_top

lemma law_prob (hb : 0 < b) (hn : 0 < n) : IsProbabilityMeasure (law u U H Q B ξ c) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  refine ⟨?_⟩
  rw [law, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

lemma law_memLp : MemLp (fun y => y) 2 (law u U H Q B ξ c) ∨ Fintype.card (Leaf m b × Fin n) = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card (Leaf m b × Fin n)) with h | h
  · exact Or.inr h
  refine Or.inl ?_
  have hc : (Fintype.card (Leaf m b × Fin n) : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 h.ne')
  refine MemLp.smul_measure ?_ hc
  refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_
  refine integrable_finsetSum_measure.2 fun p _ => ?_
  exact integrable_dirac' (continuous_norm.pow 2).stronglyMeasurable enorm_lt_top

/-! ### The conditions -/

/-- The schedule of the tree. -/
noncomputable def sched (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (m j : ℕ) :
    Matrix (Fin r) (Fin r) ℝ := qc R m (min j m)

lemma schedule_sched (hm : 0 < m) {R : ℕ → Matrix (Fin r) (Fin r) ℝ}
    (hsym : ∀ j, (R j)ᵀ = R j) (hpsd : ∀ j ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R j *ᵥ a)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    (hlast : R m = 1) : Schedule (m + 1) (sched R m) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp [sched, qc]
  · rw [sched, min_eq_right (Nat.le_succ m), qc, div_self hm', one_smul, hlast]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [sched, sched, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
      · change (qc R m (j + 1) - qc R m j)ᴴ = _
        rw [conjTranspose_eq_transpose_of_trivial]
        simp only [qc, transpose_sub, transpose_smul, hsym]
      rw [star_trivial]
      simp only [qc, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        sub_nonneg]
      refine mul_le_mul ?_ (hmono j (j + 1) (Nat.le_succ j) (Nat.succ_le_of_lt h) a)
        (hpsd j h.le a) (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (Nat.cast_nonneg _)
    · rw [sched, sched, h, min_self, min_eq_right (Nat.le_succ m), sub_self]
      exact PosSemidef.zero

set_option maxHeartbeats 2000000 in
/-- The conditions of the finite theorem, from accurate averages at the nodes. -/
theorem cell_tree (hm : 0 < m) (hb : 0 < b) (hn : 0 < n) {R : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {h σ τ : ℝ} (h0 : 0 ≤ h) (hτ : 0 ≤ τ) (hc : c ≠ 0)
    (hcn : h / (u ^ 2 * n) ≤ c ^ 2)
    (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hsym : ∀ j, (R j)ᵀ = R j)
    (hpsd : ∀ j ≤ m, ∀ a, 0 ≤ a ⬝ᵥ R j *ᵥ a)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    (hstep : ∀ j < m, ∀ a : Fin r → ℝ, a ⬝ᵥ R (j + 1) *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a + σ * (a ⬝ᵥ a))
    (hlast : R m = 1)
    (htest : ∀ (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(b : ℂ)⁻¹ * ∑ a : Fin b,
          Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) (ξ i) : ℝ) * Complex.I) -
          (Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) : ℂ)‖ ≤ τ)
    (hZ : ∀ (α : Leaf m b) (a : Fin r → ℝ),
      (n : ℝ)⁻¹ * ∑ i, (a ⬝ᵥ ∑ j : Fin m, inc B j α (ξ i)) ^ 2 ≤ (1 + τ) * (a ⬝ᵥ a))
    (hg : ∀ (j : Fin m) (α : Leaf m b),
      (n : ℝ)⁻¹ * ∑ i, ∑ k, inc B j α (ξ i) k ^ 2 ≤ 2 * r) :
    Cell r m 0 (σ + 3 / √(b : ℝ)) u (6 * r * (m + 1)) τ (law u U H Q B ξ c)
      ((law u U H Q B ξ c).map (out u)) (sched R m) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  set x := row u U H Q B ξ c with hx
  set N : ℕ := Fintype.card (Leaf m b) with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have c2 : 0 < c ^ 2 := by positivity
  have mean : ∀ f : Rows r (m + 1) → ℝ, Measurable f → ∫ y, f y ∂(law u U H Q B ξ c) =
      (N : ℝ)⁻¹ * ∑ α, (n : ℝ)⁻¹ * ∑ i, f (x (α, i)) := by
    intro f hf
    rw [integral_law u U H Q B ξ c hf, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      ← hN, mul_inv, mul_assoc, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    rfl
  have avg_le : ∀ (F : Leaf m b → ℝ) (C : ℝ), (∀ α, F α ≤ C) → (N : ℝ)⁻¹ * ∑ α, F α ≤ C := by
    intro F C hF
    rw [inv_mul_le_iff₀ N0]
    refine (Finset.sum_le_sum fun α _ => hF α).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  -- the displacement part of one node, per row
  have ratio : h / u ^ 2 * (n : ℝ)⁻¹ * (c ^ 2)⁻¹ ≤ 1 := by
    have e : h / u ^ 2 * (n : ℝ)⁻¹ = h / (u ^ 2 * n) := by
      rw [← div_eq_mul_inv, div_div]
    rw [e, ← div_eq_mul_inv, div_le_one c2]
    exact hcn
  have hu2 : 0 ≤ h / u ^ 2 := div_nonneg h0 (sq_nonneg _)
  have nodeavg : ∀ (i : ℕ) (α : Leaf m b) (a : Fin r → ℝ),
      (n : ℝ)⁻¹ * ∑ row, (c⁻¹ * (a ⬝ᵥ node u U H Q i α row)) ^ 2 ≤ a ⬝ᵥ a := by
    intro i α a
    have h1 := node_sq u U H Q hm hb hU hH hQ hlast i α a
    have aa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [mul_pow, ← Finset.mul_sum, inv_pow]
    calc (n : ℝ)⁻¹ * ((c ^ 2)⁻¹ * ∑ row, (a ⬝ᵥ node u U H Q i α row) ^ 2)
        ≤ (n : ℝ)⁻¹ * ((c ^ 2)⁻¹ * (h / u ^ 2 * (a ⬝ᵥ a))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 c2.le))
            (inv_nonneg.2 n0.le)
      _ = (h / u ^ 2 * (n : ℝ)⁻¹ * (c ^ 2)⁻¹) * (a ⬝ᵥ a) := by ring
      _ ≤ 1 * (a ⬝ᵥ a) := mul_le_mul_of_nonneg_right ratio aa
      _ = _ := one_mul _
  have S1 : ∀ j < m, sched R m (j + 1) - sched R m j = qc R m (j + 1) - qc R m j := by
    intro j hj
    rw [sched, sched, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
  refine
    { prob := law_prob u U H Q B ξ c hb hn
      sched := schedule_sched hm hsym hpsd hmono hlast
      sq := ?_
      bound := ?_
      test := ?_
      incr := ?_
      disp := ?_
      late := ?_
      near := ?_ }
  · refine (law_memLp u U H Q B ξ c).resolve_right ?_
    exact Fintype.card_ne_zero
  · have m1 : Measurable fun y : Rows r (m + 1) => ‖y‖ ^ 2 := (continuous_norm.pow 2).measurable
    rw [mean _ m1]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (g := fun α => (n : ℝ)⁻¹ * ∑ i, ((∑ j : Fin (m + 1), ∑ k, (x (α, i)).1 j k ^ 2) +
        ∑ j : Fin (m + 1), ∑ k, (x (α, i)).2 j k ^ 2)) fun α _ => ?_) (inv_nonneg.2 N0.le))
      (avg_le _ _ fun α => ?_)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 n0.le)
      have bnd : ∀ (z : Fin (m + 1) → Fin r → ℝ), ‖z‖ ^ 2 ≤ ∑ j, ∑ k, z j k ^ 2 := by
        intro z
        have s0 : 0 ≤ ∑ j, ∑ k, z j k ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : ‖z‖ ≤ √(∑ j, ∑ k, z j k ^ 2) := by
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
          refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
          rw [Real.norm_eq_abs]
          refine Real.abs_le_sqrt ?_
          refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, z j k ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
          exact Finset.single_le_sum (f := fun k => z j k ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ k)
        have h2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
        rwa [Real.sq_sqrt s0] at h2
      have s1 : 0 ≤ ∑ j, ∑ k, (x (α, i)).1 j k ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have s2 : 0 ≤ ∑ j, ∑ k, (x (α, i)).2 j k ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Prod.norm_def]
      rcases max_cases ‖(x (α, i)).1‖ ‖(x (α, i)).2‖ with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e]; exact (bnd _).trans (le_add_of_nonneg_right s2)
      · rw [e]; exact (bnd _).trans (le_add_of_nonneg_left s1)
    · have split : (n : ℝ)⁻¹ * ∑ i, ((∑ j : Fin (m + 1), ∑ k, (x (α, i)).1 j k ^ 2) +
          ∑ j : Fin (m + 1), ∑ k, (x (α, i)).2 j k ^ 2) =
          (∑ j : Fin (m + 1), (n : ℝ)⁻¹ * ∑ i, ∑ k, (x (α, i)).1 j k ^ 2) +
          ∑ j : Fin (m + 1), (n : ℝ)⁻¹ * ∑ i, ∑ k, (x (α, i)).2 j k ^ 2 := by
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (f := fun i j => ∑ k, (x (α, i)).1 j k ^ 2),
          Finset.sum_comm (f := fun i j => ∑ k, (x (α, i)).2 j k ^ 2)]
      rw [split]
      have b1 : ∀ j : Fin (m + 1), (n : ℝ)⁻¹ * ∑ i, ∑ k, (x (α, i)).1 j k ^ 2 ≤ 2 * r := by
        intro j
        by_cases hj : j.val < m
        · have e : ∀ i, (x (α, i)).1 j = inc B ⟨j.val, hj⟩ α (ξ i) := fun i => dif_pos hj
          simp only [e]
          exact hg _ _
        · have e : ∀ i, (x (α, i)).1 j = 0 := fun i => dif_neg hj
          simp only [e, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
          positivity
      have b2 : ∀ j : Fin (m + 1), (n : ℝ)⁻¹ * ∑ i, ∑ k, (x (α, i)).2 j k ^ 2 ≤ 4 * r := by
        intro j
        have one : ∀ k : Fin r, (n : ℝ)⁻¹ * ∑ i, (x (α, i)).2 j k ^ 2 ≤ 4 := by
          intro k
          have h1 := nodeavg j.val α (Pi.single k 1)
          have h2 := nodeavg (j.val - 1) α (Pi.single k 1)
          have u1 : (Pi.single k 1 : Fin r → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
          simp only [single_one_dotProduct, Pi.single_eq_same] at h1 h2
          have h3 : ∀ i, (x (α, i)).2 j k ^ 2 ≤
              2 * (c⁻¹ * node u U H Q j.val α i k) ^ 2 +
              2 * (c⁻¹ * node u U H Q (j.val - 1) α i k) ^ 2 := by
            intro i
            have e : (x (α, i)).2 j k = c⁻¹ * node u U H Q j.val α i k -
                c⁻¹ * node u U H Q (j.val - 1) α i k := by
              change c⁻¹ * (node u U H Q j.val α i k - node u U H Q (j.val - 1) α i k) = _
              ring
            rw [e]
            nlinarith [sq_nonneg (c⁻¹ * node u U H Q j.val α i k +
              c⁻¹ * node u U H Q (j.val - 1) α i k)]
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i)
            (inv_nonneg.2 n0.le)).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
            mul_left_comm, mul_left_comm (n : ℝ)⁻¹]
          linarith
        rw [Finset.sum_comm, Finset.mul_sum]
        refine (Finset.sum_le_sum fun k _ => one k).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      refine (add_le_add (Finset.sum_le_sum fun j _ => b1 j)
        (Finset.sum_le_sum fun j _ => b2 j)).trans_eq ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul]
      push_cast
      ring
  · intro j s t v θ _ hs _
    have mp : Measurable fun y : Rows r (m + 1) => probe j.val s t y := by
      unfold probe dotProduct
      refine Measurable.add ?_ ?_
      · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
          Measurable.const_mul ?_ _
        exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
          ((continuous_cut j.val).measurable.comp measurable_fst))
      · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
          Measurable.const_mul ?_ _
        exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp
          ((continuous_cut (j.val + 1)).measurable.comp measurable_snd))
    have mv : Measurable fun y : Rows r (m + 1) => y.1 j ⬝ᵥ v := by
      unfold dotProduct
      refine Finset.measurable_sum _ fun k _ => Measurable.mul_const ?_ _
      exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
    have m1 : Measurable fun y : Rows r (m + 1) =>
        Real.cos (θ + (probe j.val s t y + y.1 j ⬝ᵥ v)) :=
      Real.measurable_cos.comp (measurable_const.add (mp.add mv))
    have m2 : Measurable fun y : Rows r (m + 1) => Real.cos (θ + probe j.val s t y) :=
      Real.measurable_cos.comp (measurable_const.add mp)
    have vv : v ⬝ᵥ v ≤ τ⁻¹ := by
      have : 0 ≤ ∑ i, s i ⬝ᵥ s i :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      linarith
    by_cases hj : j.val < m
    swap
    · have jm : j.val = m := le_antisymm (Nat.lt_succ_iff.1 j.2) (not_lt.1 hj)
      have e0 : sched R m (j.val + 1) - sched R m j.val = 0 := by
        rw [sched, sched, jm, min_self, min_eq_right (Nat.le_succ m), sub_self]
      have e1 : ∫ y, Real.cos (θ + (probe j.val s t y + y.1 j ⬝ᵥ v))
          ∂(law u U H Q B ξ c) = ∫ y, Real.cos (θ + probe j.val s t y)
          ∂(law u U H Q B ξ c) := by
        rw [mean _ m1, mean _ m2]
        refine congrArg _ (Finset.sum_congr rfl fun α _ => congrArg _
          (Finset.sum_congr rfl fun i _ => ?_))
        have e : (x (α, i)).1 j = 0 := dif_neg hj
        rw [e, zero_dotProduct, add_zero]
      rw [e1, e0, zero_mulVec, dotProduct_zero, neg_zero, zero_div, Real.exp_zero, one_mul,
        sub_self, abs_zero]
      exact hτ
    set jj : Fin m := ⟨j.val, hj⟩ with hjj
    set lam := Real.exp (-(v ⬝ᵥ (sched R m (j.val + 1) - sched R m j.val) *ᵥ v) / 2) with hlam
    have lam' : lam = Real.exp (-(v ⬝ᵥ (qc R m (jj.val + 1) - qc R m jj.val) *ᵥ v) / 2) := by
      rw [hlam, S1 _ hj]
    rw [mean _ m1, mean _ m2, mul_left_comm lam, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    set F : Leaf m b → ℝ := fun α =>
      (n : ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j.val s t (x (α, i)) + (x (α, i)).1 j ⬝ᵥ v)) -
        lam * ((n : ℝ)⁻¹ * ∑ i, Real.cos (θ + probe j.val s t (x (α, i)))) with hF
    change |(N : ℝ)⁻¹ * ∑ α, F α| ≤ τ
    -- resample the letter at depth `j`
    have same : ∀ (α : Leaf m b) (a : Fin b) (i : Fin n),
        probe j.val s t (x (Function.update α jj a, i)) = probe j.val s t (x (α, i)) := by
      intro α a i
      have ag : agree j.val (Function.update α jj a) α := by
        intro k hk
        exact Function.update_of_ne (fun h => by rw [h] at hk; exact lt_irrefl _ hk) _ _
      unfold probe
      refine congrArg₂ (fun y z : ℝ => y + z) (Finset.sum_congr rfl fun l _ => ?_)
        (Finset.sum_congr rfl fun l _ => ?_)
      · refine congrArg (fun z => s l ⬝ᵥ z) ?_
        unfold cut
        split_ifs with hl
        · have hl' : l.val < m := lt_of_lt_of_le hl hj.le
          change (if h : l.val < m then inc B ⟨l.val, h⟩ (Function.update α jj a) (ξ i) else 0) =
            if h : l.val < m then inc B ⟨l.val, h⟩ α (ξ i) else 0
          rw [dif_pos hl', dif_pos hl']
          exact inc_congr B _ (fun k hk => ag k (lt_of_lt_of_le hk (Nat.succ_le_of_lt hl))) _
        · rfl
      · refine congrArg (fun z => t l ⬝ᵥ z) ?_
        unfold cut
        split_ifs with hl
        · have h1 : agree l.val (Function.update α jj a) α := agree_mono (by omega) ag
          have h2 : agree (l.val - 1) (Function.update α jj a) α :=
            agree_mono (by omega) ag
          change c⁻¹ • (node u U H Q l.val (Function.update α jj a) i -
              node u U H Q (l.val - 1) (Function.update α jj a) i) =
            c⁻¹ • (node u U H Q l.val α i - node u U H Q (l.val - 1) α i)
          rw [node_congr u U H Q _ h1, node_congr u U H Q _ h2]
        · rfl
    have key : ∀ α, |(b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a)| ≤ τ := by
      intro α
      have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
      set G : Fin n → ℂ := fun i => (b : ℂ)⁻¹ * ∑ a : Fin b,
        Complex.exp ((v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) * Complex.I) -
          (lam : ℂ) with hG
      set P : Fin n → ℝ := fun i => θ + probe j.val s t (x (α, i)) with hP
      have e1 : (b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a) =
          (n : ℝ)⁻¹ * ∑ i, (Complex.exp ((P i : ℝ) * Complex.I) * G i).re := by
        have inner : ∀ i, (b : ℝ)⁻¹ * ∑ a : Fin b,
            (Real.cos (P i + v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i)) -
              lam * Real.cos (P i)) =
            (Complex.exp ((P i : ℝ) * Complex.I) * G i).re := by
          intro i
          have h1 : Complex.exp ((P i : ℝ) * Complex.I) * G i =
              (b : ℂ)⁻¹ * (∑ a : Fin b, Complex.exp (((P i +
                v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) : ℂ) * Complex.I)) -
              (lam : ℂ) * Complex.exp ((P i : ℝ) * Complex.I) := by
            have e : ∀ a : Fin b, Complex.exp (((P i +
                v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) : ℂ) * Complex.I) =
                Complex.exp ((P i : ℝ) * Complex.I) *
                Complex.exp ((v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) * Complex.I) := by
              intro a
              rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
            simp only [e, ← Finset.mul_sum]
            rw [hG]
            ring
          have h2 : ((b : ℂ))⁻¹ = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
            Complex.re_sum]
          simp only [Complex.exp_ofReal_mul_I_re]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc (b : ℝ)⁻¹ (b : ℝ), inv_mul_cancel₀ b0, one_mul]
        have eF : ∀ a : Fin b, F (Function.update α jj a) = (n : ℝ)⁻¹ * ∑ i,
            (Real.cos (P i + v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i)) -
              lam * Real.cos (P i)) := by
          intro a
          have e2 : ∀ i, (x (Function.update α jj a, i)).1 j =
              inc B jj (Function.update α jj a) (ξ i) := fun i => dif_pos hj
          simp only [hF, same, e2, hP]
          rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
          rw [mul_left_comm lam]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_comm, add_assoc]
        simp only [eF, ← inner, ← Finset.mul_sum]
        rw [mul_left_comm, Finset.sum_comm]
      rw [e1]
      refine le_trans ?_ (htest jj α v vv)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 n0.le)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 n0.le)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hG, lam']
    have res : (N : ℝ)⁻¹ * ∑ α, F α =
        (N : ℝ)⁻¹ * ∑ α, (b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a) := by
      rw [← Finset.mul_sum Finset.univ _ ((b : ℝ)⁻¹), sum_update jj F, ← mul_assoc (b : ℝ)⁻¹,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hb.ne' : (b : ℝ) ≠ 0), one_mul]
    rw [res, abs_mul, abs_of_nonneg (inv_nonneg.2 N0.le)]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.2 N0.le)) (avg_le _ _ key)
  · intro a
    have m1 : Measurable fun y : Rows r (m + 1) => (a ⬝ᵥ incr y) ^ 2 := by
      unfold dotProduct
      exact (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp
        measurable_incr).const_mul _).pow_const 2
    rw [mean _ m1]
    refine avg_le _ _ fun α => ?_
    have e : ∀ i, incr (x (α, i)) = ∑ j : Fin m, inc B j α (ξ i) :=
      fun i => incr_row u U H Q B ξ c (α, i)
    simp only [e]
    exact hZ α a
  · intro a
    have m1 : Measurable fun y : Rows r (m + 1) => (a ⬝ᵥ disp y) ^ 2 := by
      unfold dotProduct
      exact (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp
        measurable_disp).const_mul _).pow_const 2
    rw [mean _ m1, zero_smul, sub_zero, one_mulVec]
    refine avg_le _ _ fun α => ?_
    have e : ∀ i, a ⬝ᵥ disp (x (α, i)) = c⁻¹ * (a ⬝ᵥ node u U H Q m α i) := by
      intro i
      rw [hx, disp_row, dotProduct_smul, smul_eq_mul]
    simp only [e]
    exact nodeavg m α a
  · intro i hi a
    have m1 : Measurable fun y : Rows r (m + 1) =>
        (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then y.2 j else 0) ^ 2 := by
      have m2 : Measurable fun y : Rows r (m + 1) =>
          ∑ j : Fin (m + 1), if i < j.1 then y.2 j else 0 := by
        refine Finset.measurable_sum _ fun j _ => ?_
        split_ifs
        · exact (measurable_pi_apply j).comp measurable_snd
        · exact measurable_const
      unfold dotProduct
      exact (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp
        m2).const_mul _).pow_const 2
    rw [mean _ m1]
    have e : ∀ α i', (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then (x (α, i')).2 j else 0) =
        c⁻¹ * (a ⬝ᵥ (shift u U H Q α i' - node u U H Q i α i')) := by
      intro α i'
      rw [hx, late_row u U H Q B ξ c (α, i') hi.le, dotProduct_smul, smul_eq_mul,
        node_last u U H Q hb]
    simp only [e]
    set aa : ℝ := a ⬝ᵥ a with haa
    set aT : ℝ := a ⬝ᵥ a - a ⬝ᵥ R i *ᵥ a with haT
    have aa0 : 0 ≤ aa := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have aT0 : 0 ≤ aT := by
      have := hmono i m hi.le le_rfl a
      rw [hlast, one_mulVec] at this
      linarith
    have aTa : aT ≤ aa := by
      have := hpsd i hi.le a
      linarith
    set F : Leaf m b → ℝ := fun β => ∑ row : Fin n,
      (a ⬝ᵥ (shift u U H Q β row - node u U H Q i β row)) ^ 2 with hF
    set E : ℝ := h / u ^ 2 * (√aT + √aa / √(b : ℝ)) ^ 2 with hE
    have est : ∀ α, (N : ℝ)⁻¹ * ∑ γ, F (merge i α γ) ≤ E := by
      intro α
      have h1 := node_estimate u U H Q hm hb hU h0 hH hQ hlast hmono ⟨i, hi⟩ α a
      refine le_trans (le_of_eq ?_) h1
      rw [← hN]
      refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
      have e2 : node u U H Q i (merge i α γ) = node u U H Q i α :=
        node_congr u U H Q i fun k hk => if_pos hk
      simp only [hF, e2]
    have total : (N : ℝ)⁻¹ * ∑ β, F β ≤ E := by
      have h1 := avg_le _ E est
      have h2 : ∑ α, ∑ γ, F (merge i α γ) = (N : ℝ) * ∑ β, F β := by
        rw [sum_merge i F, hN]
      rwa [← Finset.mul_sum, h2, inv_mul_cancel_left₀ N0.ne'] at h1
    have e3 : ∀ α, (n : ℝ)⁻¹ * ∑ i', (c⁻¹ * (a ⬝ᵥ (shift u U H Q α i' -
        node u U H Q i α i'))) ^ 2 = (n : ℝ)⁻¹ * (c ^ 2)⁻¹ * F α := by
      intro α
      simp only [mul_pow, inv_pow, hF, ← Finset.mul_sum, mul_assoc]
    simp only [e3, ← Finset.mul_sum]
    have h3 : (N : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (c ^ 2)⁻¹ * ∑ α, F α) ≤
        (√aT + √aa / √(b : ℝ)) ^ 2 := by
      have h4 : (N : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (c ^ 2)⁻¹ * ∑ α, F α) =
          (n : ℝ)⁻¹ * (c ^ 2)⁻¹ * ((N : ℝ)⁻¹ * ∑ α, F α) := by ring
      rw [h4]
      refine (mul_le_mul_of_nonneg_left total (mul_nonneg (inv_nonneg.2 n0.le)
        (inv_nonneg.2 c2.le))).trans ?_
      rw [hE, ← mul_assoc]
      refine mul_le_of_le_one_left (sq_nonneg _) (le_trans (le_of_eq ?_) ratio)
      ring
    refine h3.trans ?_
    have b1 : (1 : ℝ) ≤ √(b : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hb)
    have h5 : (√aT + √aa / √(b : ℝ)) ^ 2 ≤ aT + 3 / √(b : ℝ) * aa := by
      have s1 : √aT ≤ √aa := Real.sqrt_le_sqrt aTa
      have s2 : √aT * √aa ≤ aa := by
        refine (mul_le_mul_of_nonneg_right s1 (Real.sqrt_nonneg _)).trans_eq ?_
        exact Real.mul_self_sqrt aa0
      set w := (√(b : ℝ))⁻¹ with hw
      have w0 : 0 ≤ w := inv_nonneg.2 (Real.sqrt_nonneg _)
      have w1 : w ≤ 1 := inv_le_one_of_one_le₀ b1
      have e : (√aT + √aa / √(b : ℝ)) ^ 2 =
          aT + 2 * (√aT * √aa) * w + aa * w ^ 2 := by
        rw [div_eq_mul_inv, ← hw, add_sq, mul_pow, Real.sq_sqrt aT0, Real.sq_sqrt aa0]
        ring
      have e2 : 3 / √(b : ℝ) * aa = 3 * w * aa := by rw [div_eq_mul_inv, ← hw]
      rw [e, e2]
      have h6 : w ^ 2 ≤ w := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right s2 w0, mul_le_mul_of_nonneg_left h6 aa0]
    refine h5.trans ?_
    have step' := hstep i hi a
    have S2 : a ⬝ᵥ sched R m (i + 1) *ᵥ a ≤ a ⬝ᵥ R (i + 1) *ᵥ a := by
      rw [sched, min_eq_left (Nat.succ_le_of_lt hi), qc, smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      refine mul_le_of_le_one_left (hpsd _ (Nat.succ_le_of_lt hi) a) ?_
      rw [div_le_one (by exact_mod_cast hm)]
      exact_mod_cast Nat.succ_le_of_lt hi
    rw [sub_mulVec, one_mulVec, dotProduct_sub, ← haa, add_mul]
    linarith
  · rw [W2_self]
    exact bot_le

/-! ### Closeness to the data -/

lemma gap (hm : 0 < m) (hb : 0 < b) (hn : 0 < n) {R : ℕ → Matrix (Fin r) (Fin r) ℝ}
    {h : ℝ} (hc : c ≠ 0)
    (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hlast : R m = 1) (hu : u ≠ 0)
    (Y : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    (Fintype.card (Leaf m b) : ℝ)⁻¹ * ∑ α, (n : ℝ)⁻¹ * ∑ i, ∑ k,
        (out u (row u U H Q B ξ c (α, i)) k - lift α Y i k) ^ 2 ≤
      2 * (sqn (field ξ * coefMat B m b - Y - U * Hᵀ * Q) /
          (Fintype.card (Leaf m b) * n)) +
        2 * u ^ 2 * (1 - c⁻¹) ^ 2 * r * (h / (u ^ 2 * n)) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = (Fintype.card (Leaf m b) : ℝ) := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← hN]
  set E := field ξ * coefMat B m b - Y - U * Hᵀ * Q with hE
  have value : ∀ α i k, out u (row u U H Q B ξ c (α, i)) k - lift α Y i k =
      lift α E i k + (1 - c⁻¹) * (-u * shift u U H Q α i k) := by
    intro α i k
    have e1 : incr (row u U H Q B ξ c (α, i)) k = lift α (field ξ * coefMat B m b) i k := by
      rw [incr_row, lift_node, Finset.sum_apply]
    have e2 : disp (row u U H Q B ξ c (α, i)) k = c⁻¹ * shift u U H Q α i k := by
      rw [disp_row, node_last u U H Q hb]
      rfl
    have e3 : u * shift u U H Q α i k = -lift α (U * Hᵀ * Q) i k := by
      change u * (-u⁻¹ * lift α (U * Hᵀ * Q) i k) = _
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hu, neg_one_mul]
    have e4 : lift α E i k = lift α (field ξ * coefMat B m b) i k - lift α Y i k -
        lift α (U * Hᵀ * Q) i k := by
      rw [hE, lift_sub, lift_sub]
      rfl
    change incr (row u U H Q B ξ c (α, i)) k + u * disp (row u U H Q B ξ c (α, i)) k -
      lift α Y i k = _
    rw [e1, e2, e4]
    linear_combination e3
  have shift_le : ∀ α, ∑ i, ∑ k, shift u U H Q α i k ^ 2 ≤ r * (h / u ^ 2) := by
    intro α
    rw [Finset.sum_comm]
    have one : ∀ k : Fin r, ∑ i, shift u U H Q α i k ^ 2 ≤ h / u ^ 2 := by
      intro k
      have h1 := node_sq u U H Q hm hb hU hH hQ hlast m α (Pi.single k 1)
      have u1 : (Pi.single k 1 : Fin r → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
      rw [node_last u U H Q hb, u1, mul_one] at h1
      simpa only [single_one_dotProduct] using h1
    refine (Finset.sum_le_sum fun k _ => one k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have each : ∀ α, ∑ i, ∑ k, (out u (row u U H Q B ξ c (α, i)) k - lift α Y i k) ^ 2 ≤
      2 * sqn (lift α E) + 2 * (1 - c⁻¹) ^ 2 * u ^ 2 * (r * (h / u ^ 2)) := by
    intro α
    have h1 : ∀ i k, (out u (row u U H Q B ξ c (α, i)) k - lift α Y i k) ^ 2 ≤
        2 * lift α E i k ^ 2 + 2 * (1 - c⁻¹) ^ 2 * u ^ 2 * shift u U H Q α i k ^ 2 := by
      intro i k
      rw [value]
      nlinarith [sq_nonneg (lift α E i k - (1 - c⁻¹) * (-u * shift u U H Q α i k))]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h1 i k).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (shift_le α) (by positivity))
  have total := sqn_lift_le hm E
  have h2 : ∑ α, ∑ i, ∑ k, (out u (row u U H Q B ξ c (α, i)) k - lift α Y i k) ^ 2 ≤
      2 * sqn E + N * (2 * (1 - c⁻¹) ^ 2 * u ^ 2 * (r * (h / u ^ 2))) := by
    refine (Finset.sum_le_sum fun α _ => each α).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hN]
    linarith
  rw [← Finset.mul_sum, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.2 N0.le)
    (inv_nonneg.2 n0.le))).trans_eq ?_
  have u2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  field_simp

end Access.Arbor

#print axioms Access.Arbor.cell_tree
#print axioms Access.Arbor.gap
