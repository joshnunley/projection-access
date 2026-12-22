import Lift
import PathSum
import Cells

/-! The finite row law read from a good point on the tree. A row is a leaf and an index. Its
increments are the Gaussian increments along the path of the leaf, and its marks are the changes of
the node averages of the displacement. This is the construction in Section 7 of the paper. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Timber

open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift

variable {m b r n : ℕ} {d : Type} [Fintype d]

/-! ### Resampling letters -/

/-- A leaf with the first `i` letters of `α` and the other letters of `γ`. -/
def merge (i : ℕ) (α γ : Leaf m b) : Leaf m b := fun k => if k.val < i then α k else γ k

lemma merge_merge (i : ℕ) (α γ : Leaf m b) : merge i (merge i α γ) (merge i γ α) = α := by
  funext k
  unfold merge
  split_ifs <;> rfl

/-- Averaging over `α` after resampling is averaging over `α`. -/
lemma sum_merge (i : ℕ) (f : Leaf m b → ℝ) :
    ∑ α : Leaf m b, ∑ γ : Leaf m b, f (merge i α γ) =
      (Fintype.card (Leaf m b) : ℝ) * ∑ α, f α := by
  have h : ∑ p : Leaf m b × Leaf m b, f (merge i p.1 p.2) = ∑ p : Leaf m b × Leaf m b, f p.1 := by
    let e : Leaf m b × Leaf m b ≃ Leaf m b × Leaf m b :=
      { toFun := fun p => (merge i p.1 p.2, merge i p.2 p.1)
        invFun := fun p => (merge i p.1 p.2, merge i p.2 p.1)
        left_inv := fun p => Prod.ext (merge_merge i p.1 p.2) (merge_merge i p.2 p.1)
        right_inv := fun p => Prod.ext (merge_merge i p.1 p.2) (merge_merge i p.2 p.1) }
    exact Fintype.sum_equiv e _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp

/-- Averaging over `α` after redrawing one letter is averaging over `α`. -/
lemma sum_update (j : Fin m) (f : Leaf m b → ℝ) :
    ∑ α : Leaf m b, ∑ c : Fin b, f (Function.update α j c) = (b : ℝ) * ∑ α, f α := by
  have h : ∑ p : Leaf m b × Fin b, f (Function.update p.1 j p.2) =
      ∑ p : Leaf m b × Fin b, f p.1 := by
    have inv : ∀ p : Leaf m b × Fin b,
        (Function.update (Function.update p.1 j p.2) j (p.1 j),
          Function.update p.1 j p.2 j) = p := by
      intro p
      refine Prod.ext ?_ (Function.update_self _ _ _)
      rw [Function.update_idem, Function.update_eq_self]
    let e : Leaf m b × Fin b ≃ Leaf m b × Fin b :=
      { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
        invFun := fun p => (Function.update p.1 j p.2, p.1 j)
        left_inv := inv
        right_inv := inv }
    exact Fintype.sum_equiv e _ _ fun p => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by simp

/-! ### The displacement -/

/-- One block of a vector. -/
def vec (γ : Leaf m b) (a : Fin r → ℝ) : Leaf m b × Fin r → ℝ :=
  fun p => if p.1 = γ then a p.2 else 0

lemma mulVec_vec {ρ : Type*} (M : Matrix ρ (Leaf m b × Fin r) ℝ) (γ : Leaf m b) (a : Fin r → ℝ)
    (x : ρ) : (M *ᵥ vec γ a) x = ∑ k, M x (γ, k) * a k := by
  change ∑ p : Leaf m b × Fin r, M x p * vec γ a p = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single γ]
  · exact Finset.sum_congr rfl fun k _ => by rw [vec, if_pos rfl]
  · intro γ' _ h
    exact Finset.sum_eq_zero fun k _ => by rw [vec, if_neg h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma form_gram (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (γ γ' : Leaf m b) (a : Fin r → ℝ) :
    vec γ a ⬝ᵥ gramT R m b *ᵥ vec γ' a = a ⬝ᵥ R (lev γ γ') *ᵥ a := by
  change ∑ p : Leaf m b × Fin r, vec γ a p * (gramT R m b *ᵥ vec γ' a) p = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single γ]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [vec, if_pos rfl, mulVec_vec]
    rfl
  · intro γ'' _ h
    exact Finset.sum_eq_zero fun k _ => by rw [vec, if_neg h, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (u : ℝ) (U : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ)
  (H Q : Matrix d (Leaf m b × Fin r) ℝ)

/-- The tall displacement. -/
def tall : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ := U * Hᵀ * Q

/-- The part of the displacement belonging to one block, applied to a vector. -/
noncomputable def av (γ : Leaf m b) (a : Fin r → ℝ) : Site m b × Fin n → ℝ :=
  fun p => -u⁻¹ * (tall U H Q *ᵥ vec γ a) p

lemma av_sum (γ : Leaf m b) (a : Fin r → ℝ) (p : Site m b × Fin n) :
    av u U H Q γ a p = ∑ k, a k * av u U H Q γ (Pi.single k 1) p := by
  have h : ∀ k, av u U H Q γ (Pi.single k 1) p = -u⁻¹ * tall U H Q p (γ, k) := by
    intro k
    rw [av, mulVec_vec, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [h]
  rw [av, mulVec_vec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The average over the leaves below the node of `α` at depth `i`, read along the path up to
that node. -/
noncomputable def node (i : ℕ) (α : Leaf m b) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun row k => (√(m : ℝ))⁻¹ * ∑ t : Fin m,
    if t.val < i then (Fintype.card (Leaf m b) : ℝ)⁻¹ *
      ∑ γ : Leaf m b, av u U H Q (merge i α γ) (Pi.single k 1) (site α t, row) else 0

lemma node_dot (i : ℕ) (α : Leaf m b) (row : Fin n) (a : Fin r → ℝ) :
    a ⬝ᵥ node u U H Q i α row = (√(m : ℝ))⁻¹ * ∑ t : Fin m,
      if t.val < i then (Fintype.card (Leaf m b) : ℝ)⁻¹ *
        ∑ γ : Leaf m b, av u U H Q (merge i α γ) a (site α t, row) else 0 := by
  have e : ∀ k : Fin r, a k * ((√(m : ℝ))⁻¹ * ∑ t : Fin m, if t.val < i then
        (Fintype.card (Leaf m b) : ℝ)⁻¹ *
          ∑ γ : Leaf m b, av u U H Q (merge i α γ) (Pi.single k 1) (site α t, row) else 0) =
      (√(m : ℝ))⁻¹ * ∑ t : Fin m, if t.val < i then (Fintype.card (Leaf m b) : ℝ)⁻¹ *
        ∑ γ : Leaf m b, a k * av u U H Q (merge i α γ) (Pi.single k 1) (site α t, row)
        else 0 := by
    intro k
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ (a k)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [mul_left_comm, Finset.mul_sum Finset.univ _ (a k)]
    · exact mul_zero _
  change ∑ k, a k * ((√(m : ℝ))⁻¹ * ∑ t : Fin m, if t.val < i then
    (Fintype.card (Leaf m b) : ℝ)⁻¹ *
      ∑ γ : Leaf m b, av u U H Q (merge i α γ) (Pi.single k 1) (site α t, row) else 0) = _
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun γ _ => (av_sum u U H Q _ a _).symm
  · exact Finset.sum_const_zero

lemma node_zero (α : Leaf m b) : node u U H Q 0 α = 0 := by
  ext row k
  simp [node]

/-- The displacement of a leaf. -/
noncomputable def shift (α : Leaf m b) : Matrix (Fin n) (Fin r) ℝ :=
  (-u⁻¹) • lift α (tall U H Q)

lemma shift_dot (α : Leaf m b) (row : Fin n) (a : Fin r → ℝ) :
    a ⬝ᵥ shift u U H Q α row =
      (√(m : ℝ))⁻¹ * ∑ t : Fin m, av u U H Q α a (site α t, row) := by
  have h : ∀ k, shift u U H Q α row k = (√(m : ℝ))⁻¹ *
      ∑ t : Fin m, av u U H Q α (Pi.single k 1) (site α t, row) := by
    intro k
    have h1 : ∀ p, av u U H Q α (Pi.single k 1) p = -u⁻¹ * tall U H Q p (α, k) := by
      intro p
      rw [av, mulVec_vec, Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one]
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [h1, shift, Matrix.smul_apply, lift, of_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have h2 : ∀ t : Fin m, av u U H Q α a (site α t, row) =
      ∑ k, a k * av u U H Q α (Pi.single k 1) (site α t, row) := fun t => av_sum u U H Q α a _
  simp only [h2]
  change ∑ k, a k * shift u U H Q α row k = _
  simp only [h, mul_left_comm (a _), ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma node_last (hb : 0 < b) (α : Leaf m b) : node u U H Q m α = shift u U H Q α := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have hmg : ∀ γ : Leaf m b, merge m α γ = α := fun γ => funext fun k => if_pos k.2
  have hN : (Fintype.card (Leaf m b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ a : Fin r → ℝ, ∀ row,
      a ⬝ᵥ node u U H Q m α row = a ⬝ᵥ shift u U H Q α row := by
    intro a row
    rw [node_dot, shift_dot]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [if_pos t.2]
    simp only [hmg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  ext row k
  simpa using e (Pi.single k 1) row

/-! ### Sizes -/

section size

variable {R : ℕ → Matrix (Fin r) (Fin r) ℝ} {h : ℝ}

/-- The norm of a block of the displacement, from the Gram matrix. -/
lemma av_le (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (w : Leaf m b × Fin r → ℝ) :
    (fun p => -u⁻¹ * (tall U H Q *ᵥ w) p) ⬝ᵥ (fun p => -u⁻¹ * (tall U H Q *ᵥ w) p) ≤
      h / u ^ 2 * (w ⬝ᵥ (Qᵀ * Q) *ᵥ w) := by
  have e : (fun p => -u⁻¹ * (tall U H Q *ᵥ w) p) = (-u⁻¹) • (tall U H Q *ᵥ w) := rfl
  have e2 : tall U H Q *ᵥ w = U *ᵥ (Hᵀ *ᵥ (Q *ᵥ w)) := by
    rw [tall, ← mulVec_mulVec, ← mulVec_mulVec]
  have h1 := hU (Hᵀ *ᵥ (Q *ᵥ w))
  have h2 := hH (Q *ᵥ w)
  rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, e2, quad_gram,
    ← mul_assoc]
  have e3 : -u⁻¹ * -u⁻¹ = (u ^ 2)⁻¹ := by rw [neg_mul_neg, ← mul_inv, sq]
  rw [e3, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (sq_nonneg _))

lemma cap (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hlast : R m = 1) (γ : Leaf m b) (a : Fin r → ℝ) :
    av u U H Q γ a ⬝ᵥ av u U H Q γ a ≤ h / u ^ 2 * (a ⬝ᵥ a) := by
  refine (av_le u U H Q hU hH (vec γ a)).trans_eq ?_
  rw [hQ, form_gram, lev_self, hlast, one_mulVec]

lemma spread (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r))
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hlast : R m = 1) (γ γ' : Leaf m b) (a : Fin r → ℝ) :
    (av u U H Q γ a - av u U H Q γ' a) ⬝ᵥ (av u U H Q γ a - av u U H Q γ' a) ≤
      2 * (h / u ^ 2 * (a ⬝ᵥ a - a ⬝ᵥ R (lev γ γ') *ᵥ a)) := by
  have e : av u U H Q γ a - av u U H Q γ' a =
      fun p => -u⁻¹ * (tall U H Q *ᵥ (vec γ a - vec γ' a)) p := by
    funext p
    rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply, mul_sub]
    rfl
  rw [e]
  refine (av_le u U H Q hU hH _).trans_eq ?_
  rw [hQ, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, form_gram, form_gram,
    form_gram, form_gram, lev_self, lev_self, lev_comm γ' γ, hlast, one_mulVec]
  ring

end size

/-! ### The estimate at a node -/

section estimate

variable {R : ℕ → Matrix (Fin r) (Fin r) ℝ} {h : ℝ}

set_option maxHeartbeats 1000000 in
open Access.Tree in
/-- The displacement of a leaf is close to the average at its node, on average over the leaves. -/
lemma node_estimate (hm : 0 < m) (hb : 0 < b)
    (hU : U ∈ contractions (Site m b × Fin n) (Leaf m b × Fin r)) (h0 : 0 ≤ h)
    (hH : ∀ w : d → ℝ, (Hᵀ *ᵥ w) ⬝ᵥ (Hᵀ *ᵥ w) ≤ h * (w ⬝ᵥ w))
    (hQ : Qᵀ * Q = gramT R m b) (hlast : R m = 1)
    (hmono : ∀ i j, i ≤ j → j ≤ m → ∀ a : Fin r → ℝ, a ⬝ᵥ R i *ᵥ a ≤ a ⬝ᵥ R j *ᵥ a)
    (i : Fin m) (α : Leaf m b) (a : Fin r → ℝ) :
    (Fintype.card (Leaf m b) : ℝ)⁻¹ * ∑ γ : Leaf m b, ∑ row : Fin n,
      (a ⬝ᵥ (shift u U H Q (merge i.val α γ) row - node u U H Q i.val α row)) ^ 2 ≤
      h / u ^ 2 * (√(a ⬝ᵥ a - a ⬝ᵥ R i.val *ᵥ a) + √(a ⬝ᵥ a) / √(b : ℝ)) ^ 2 := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  set aa : ℝ := a ⬝ᵥ a with haa
  set aT : ℝ := a ⬝ᵥ a - a ⬝ᵥ R i.val *ᵥ a with haT
  have aa0 : 0 ≤ aa := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have aT0 : 0 ≤ aT := by
    have := hmono i.val m i.2.le le_rfl a
    rw [hlast, one_mulVec] at this
    linarith
  have hh : 0 ≤ h / u ^ 2 := div_nonneg h0 (sq_nonneg _)
  set g : Fin b × Leaf m b → Leaf m b :=
    fun q => merge i.val α (Function.update q.2 i q.1) with hg
  have gi : ∀ q, g q i = q.1 := fun q => by
    simp [hg, merge, Function.update_self]
  have gk : ∀ q (k : Fin m), k.val < i.val → g q k = α k := fun q k hk => by
    simp [hg, merge, hk]
  set E := Blocks (Site m b) (EuclideanSpace ℝ (Fin n)) with hE
  set v : Fin b × Leaf m b → E := fun q =>
    WithLp.toLp 2 fun s => WithLp.toLp 2 fun row => av u U H Q (g q) a (s, row) with hv
  set T : Fin b × Leaf m b → E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := fun q =>
    path (√(m : ℝ))⁻¹ (Finset.univ.image (site (g q))) with hT
  set early : Finset (Fin m) := Finset.univ.filter fun t => t.val < i.val with hearly
  set P : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := path (√(m : ℝ))⁻¹ (early.image (site α)) with hP
  set below : Fin b → Finset (Site m b) := fun c => Finset.univ.filter fun s =>
    i.val ≤ s.1.val ∧ (∀ k : Fin m, k.val < i.val → s.2 k = (α k).castSucc) ∧
      s.2 i = c.castSucc with hbelow
  set budget : Fin b → E → ℝ := fun c x => ∑ s ∈ below c, ‖x s‖ ^ 2 with hbud
  have t2 : ∀ s : Finset (Site m b), s.card ≤ m → ((√(m : ℝ))⁻¹) ^ 2 * s.card ≤ 1 := by
    intro s hs
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [inv_sqrt_sq, inv_mul_le_iff₀ hm', mul_one]
    exact_mod_cast hs
  have card_img : ∀ γ : Leaf m b, (Finset.univ.image (site γ)).card ≤ m := fun γ =>
    Finset.card_image_le.trans (by simp)
  have normv : ∀ x : Site m b × Fin n → ℝ,
      ‖(WithLp.toLp 2 fun s => WithLp.toLp 2 fun row => x (s, row) : E)‖ ^ 2 = x ⬝ᵥ x := by
    intro x
    have e1 : ‖(WithLp.toLp 2 fun s => WithLp.toLp 2 fun row => x (s, row) : E)‖ ^ 2 =
        ∑ s : Site m b, ∑ row : Fin n, x (s, row) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun s _ => EuclideanSpace.real_norm_sq_eq _
    rw [e1]
    unfold dotProduct
    rw [Fintype.sum_prod_type (f := fun p : Site m b × Fin n => x p * x p)]
    simp only [sq]
  have capv : ∀ q, ‖v q‖ ^ 2 ≤ h / u ^ 2 * aa := fun q => by
    rw [hv]
    exact (normv (av u U H Q (g q) a)).trans_le (cap u U H Q hU hH hQ hlast _ _)
  have diffv : ∀ q q', ‖v q - v q'‖ ^ 2 ≤ 2 * (h / u ^ 2 * aa * (aT / aa)) := by
    intro q q'
    have e : v q - v q' = WithLp.toLp 2 fun s => WithLp.toLp 2 fun row =>
        (av u U H Q (g q) a - av u U H Q (g q') a) (s, row) := by
      rfl
    have lv : i.val ≤ lev (g q) (g q') := (agree_iff i.2.le).1 fun k hk => by
      rw [gk q k hk, gk q' k hk]
    have h1 := spread u U H Q hU hH hQ hlast (g q) (g q') a
    have h2 := hmono i.val (lev (g q) (g q')) lv (lev_le _ _) a
    have h3 : h / u ^ 2 * aa * (aT / aa) = h / u ^ 2 * aT := by
      rcases eq_or_lt_of_le aa0 with h4 | h4
      · have a0 : a = 0 := dotProduct_self_eq_zero.1 h4.symm
        have : aT = 0 := by rw [haT, a0]; simp
        rw [this, zero_div, mul_zero, mul_zero]
      · rw [mul_assoc, mul_div_cancel₀ _ h4.ne']
    rw [e, normv, h3]
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hh) (by norm_num))
    rw [haT]; linarith
  have contract : ∀ q x, ‖T q x‖ ≤ ‖x‖ := fun q x =>
    path_contraction (t2 _ (card_img _)) x
  have disjoint : ∀ x : E, ∑ c, budget c x ≤ ‖x‖ ^ 2 := by
    intro x
    refine Access.Tree.budget below ?_ x
    intro c _ c' _ hc
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs hs'
    simp only [hbelow, Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    exact hc (Fin.castSucc_injective b (hs.2.2.symm.trans hs'.2.2))
  have support : ∀ q x, ‖T q x - P x‖ ^ 2 ≤ budget q.1 x := by
    intro q x
    have sites : ∀ t : Fin m, t.val < i.val → site α t = site (g q) t := by
      intro t ht
      refine site_eq.2 ⟨rfl, fun k hk => (gk q k ?_).symm⟩
      omega
    refine supported (t2 _ (card_img _)) ?_ ?_ x
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      rw [hearly, Finset.mem_filter] at ht
      exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, (sites t ht.2).symm⟩
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.1 hs
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hs1
      have ht : i.val ≤ t.val := by
        by_contra hc
        exact hs2 (Finset.mem_image.2 ⟨t, by
          rw [hearly, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by omega⟩, sites t (by omega)⟩)
      simp only [hbelow, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ht, fun k hk => ?_, ?_⟩
      · change stem (g q) t k = _
        rw [stem, if_pos (show k ≤ t from Fin.le_def.2 (by omega)), gk q k hk]
      · change stem (g q) t i = _
        rw [stem, if_pos (show i ≤ t from Fin.le_def.2 ht), gi]
  have main := Access.Tree.node v T P budget (c := h / u ^ 2 * aa) (a := aT / aa)
    (mul_nonneg hh aa0) (div_nonneg aT0 aa0) capv diffv contract disjoint support
  have hrhs : h / u ^ 2 * aa * (√(aT / aa) + 1 / √(Fintype.card (Fin b) : ℝ)) ^ 2 =
      h / u ^ 2 * (√aT + √aa / √(b : ℝ)) ^ 2 := by
    rw [Fintype.card_fin, mul_assoc]
    congr 1
    rcases eq_or_lt_of_le aa0 with h4 | h4
    · have a0 : a = 0 := dotProduct_self_eq_zero.1 h4.symm
      have : aT = 0 := by rw [haT, a0]; simp
      rw [this, ← h4]
      simp
    · have s0 : √aa ≠ 0 := (Real.sqrt_pos.2 h4).ne'
      have e : √aT + √aa / √(b : ℝ) = √aa * (√(aT / aa) + 1 / √(b : ℝ)) := by
        rw [Real.sqrt_div aT0]
        field_simp
      rw [e, mul_pow, Real.sq_sqrt aa0]
  rw [hrhs] at main
  refine le_trans (le_of_eq ?_) main
  -- the left side is the energy at this node
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = (Fintype.card (Leaf m b) : ℝ) := ⟨_, rfl⟩
  rw [← hN]
  have N0 : N ≠ 0 := hN ▸ Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have nodeg : ∀ q, node u U H Q i.val α = node u U H Q i.val (g q) := by
    intro q
    ext row k
    have e1 : ∀ γ, merge i.val (g q) γ = merge i.val α γ := fun γ => by
      funext l
      unfold merge
      split_ifs with hl
      · exact gk q l hl
      · rfl
    simp only [node, of_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · have e2 : site α t = site (g q) t := by
        refine site_eq.2 ⟨rfl, fun l hl => (gk q l ?_).symm⟩
        omega
      simp only [e1, e2]
    · rfl
  have Pavg : ∀ row, (P (avg v)) row = a ⬝ᵥ node u U H Q i.val α row := by
    intro row
    have vrow : ∀ s, (avg v s) row = N⁻¹ * ∑ γ, av u U H Q (merge i.val α γ) a (s, row) := by
      intro s
      have h1 : (avg v s) row = ((Fintype.card (Fin b × Leaf m b) : ℝ))⁻¹ *
          ∑ q, av u U H Q (g q) a (s, row) := by
        let ev : E →ₗ[ℝ] ℝ :=
          { toFun := fun x => x s row
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        change ev (((Fintype.card (Fin b × Leaf m b) : ℝ))⁻¹ • ∑ q, v q) = _
        rw [map_smul, map_sum]
        rfl
      have h2 : ∑ q, av u U H Q (g q) a (s, row) =
          (b : ℝ) * ∑ γ, av u U H Q (merge i.val α γ) a (s, row) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact sum_update i fun γ => av u U H Q (merge i.val α γ) a (s, row)
      rw [h1, h2, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← hN, mul_inv,
        mul_comm (b : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ b0]
    have h3 : (P (avg v)) row = (√(m : ℝ))⁻¹ * ∑ t ∈ early, (avg v (site α t)) row := by
      change ((√(m : ℝ))⁻¹ • ∑ s ∈ early.image (site α), avg v s) row = _
      rw [Finset.sum_image fun t _ t' _ e => site_injective α e]
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [h3, node_dot, hearly, Finset.sum_filter]
    simp only [vrow, hN]
  have Tv : ∀ q row, (T q (v q)) row = a ⬝ᵥ shift u U H Q (g q) row := by
    intro q row
    change ((√(m : ℝ))⁻¹ • ∑ s ∈ Finset.univ.image (site (g q)), v q s) row = _
    rw [Finset.sum_image fun t _ t' _ e => site_injective (g q) e, shift_dot]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rfl
  set F : Leaf m b → ℝ := fun γ => ∑ row : Fin n,
    (a ⬝ᵥ (shift u U H Q γ row - node u U H Q i.val γ row)) ^ 2 with hF
  have term : ∀ q, ‖T q (v q) - P (avg v)‖ ^ 2 = F (g q) := by
    intro q
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun row _ => ?_
    rw [WithLp.ofLp_sub, Pi.sub_apply, Tv, Pavg, dotProduct_sub, ← nodeg q]
  have lhs : ∀ γ, (∑ row : Fin n,
      (a ⬝ᵥ (shift u U H Q (merge i.val α γ) row - node u U H Q i.val α row)) ^ 2) =
      F (merge i.val α γ) := by
    intro γ
    have e1 : node u U H Q i.val (merge i.val α γ) = node u U H Q i.val α := by
      ext row k
      have e1 : ∀ γ', merge i.val (merge i.val α γ) γ' = merge i.val α γ' := fun γ' => by
        funext l
        unfold merge
        split_ifs <;> rfl
      simp only [node, of_apply]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · have e2 : site (merge i.val α γ) t = site α t := by
          refine site_eq.2 ⟨rfl, fun l hl => if_pos (by omega)⟩
        simp only [e1, e2]
      · rfl
    rw [hF]
    simp only [e1]
  rw [Access.Tree.energy]
  simp only [term, lhs]
  have h5 : ∑ q, F (g q) = (b : ℝ) * ∑ γ, F (merge i.val α γ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact sum_update i fun γ => F (merge i.val α γ)
  rw [h5, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← hN, mul_div_mul_left _ _ b0,
    inv_mul_eq_div]

end estimate

end Access.Timber

#print axioms Access.Timber.sum_merge
#print axioms Access.Timber.node_estimate
