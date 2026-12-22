import Nodes
import Micro
import Smooth
import Mathlib.Probability.Moments.Variance

/-! The Gaussian tree with a given path of overlaps. One matrix with independent entries, with a
column block for each node, gives each leaf a matrix whose rows are a sum of independent increments
along the path of the leaf. Two leaves share the increments up to their last common node. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace Access.Canopy

open Access.Grove Access.Exposure

variable {m b r n : ℕ}

/-! ### Common prefixes -/

/-- Two leaves have the same first `a` letters. -/
def agree (a : ℕ) (α γ : Leaf m b) : Prop := ∀ k : Fin m, k.val < a → α k = γ k

instance (a : ℕ) (α γ : Leaf m b) : Decidable (agree a α γ) := by unfold agree; infer_instance

lemma agree_zero (α γ : Leaf m b) : agree 0 α γ := fun _ h => absurd h (Nat.not_lt_zero _)

lemma agree_mono {a a' : ℕ} (h : a ≤ a') {α γ : Leaf m b} (h' : agree a' α γ) : agree a α γ :=
  fun k hk => h' k (lt_of_lt_of_le hk h)

/-- The length of the common prefix. -/
def lev (α γ : Leaf m b) : ℕ := Nat.findGreatest (fun a => agree a α γ) m

lemma lev_le (α γ : Leaf m b) : lev α γ ≤ m := Nat.findGreatest_le m

lemma agree_iff {a : ℕ} (ha : a ≤ m) {α γ : Leaf m b} : agree a α γ ↔ a ≤ lev α γ := by
  refine ⟨fun h => Nat.le_findGreatest ha h, fun h => agree_mono h ?_⟩
  exact Nat.findGreatest_spec (P := fun a => agree a α γ) (Nat.zero_le m) (agree_zero α γ)

lemma lev_self (α : Leaf m b) : lev α α = m :=
  le_antisymm (lev_le _ _) ((agree_iff le_rfl).1 fun _ _ => rfl)

lemma lev_comm (α γ : Leaf m b) : lev α γ = lev γ α := by
  have h : (fun a => agree a α γ) = fun a => agree a γ α := by
    funext a
    exact propext ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  unfold lev
  simp only [h]

/-- Labels of nodes, including the root. -/
abbrev Node (m b : ℕ) := Fin (m + 1) × (Fin m → Fin (b + 1))

/-- The ancestor of a leaf at depth `a`. -/
def anc (a : Fin (m + 1)) (α : Leaf m b) : Node m b :=
  (a, fun k => if k.val < a.val then (α k).castSucc else Fin.last b)

lemma anc_eq {a a' : Fin (m + 1)} {α γ : Leaf m b} :
    anc a α = anc a' γ ↔ a = a' ∧ agree a.val α γ := by
  constructor
  · intro h
    have h1 : a = a' := congrArg Prod.fst h
    subst h1
    refine ⟨rfl, fun k hk => ?_⟩
    have h2 := congrFun (congrArg Prod.snd h) k
    simp only [anc, if_pos hk] at h2
    exact Fin.castSucc_injective b h2
  · rintro ⟨rfl, h⟩
    refine Prod.ext rfl (funext fun k => ?_)
    change (if k.val < a.val then (α k).castSucc else Fin.last b) =
      if k.val < a.val then (γ k).castSucc else Fin.last b
    split_ifs with hk
    · rw [h k hk]
    · rfl

lemma site_eq {t t' : Fin m} {α γ : Leaf m b} :
    site α t = site γ t' ↔ t = t' ∧ agree (t.val + 1) α γ := by
  constructor
  · intro h
    have h1 : t = t' := congrArg Prod.fst h
    subst h1
    refine ⟨rfl, fun k hk => ?_⟩
    exact stem_inj (congrArg Prod.snd h) (show k ≤ t from Nat.lt_succ_iff.1 hk)
  · rintro ⟨rfl, h⟩
    refine Prod.ext rfl (funext fun k => ?_)
    change stem α t k = stem γ t k
    unfold stem
    split_ifs with hk
    · rw [h k (Nat.lt_succ_iff.2 hk)]
    · rfl

/-! ### The Gram matrix of the tree -/

/-- Increments of a path of matrices. -/
def step (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (a : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  if a = 0 then R 0 else R a - R (a - 1)

lemma sum_step (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), step R a = R k := by
  induction k with
  | zero => simp [step]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, step, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    abel

variable (R B : ℕ → Matrix (Fin r) (Fin r) ℝ)

/-- The coefficients giving each leaf the sum of the blocks of its ancestors. -/
def coefMat (m b : ℕ) : Matrix (Node m b × Fin r) (Leaf m b × Fin r) ℝ :=
  Matrix.of fun p q => if anc p.1.1 q.1 = p.1 then B p.1.1.val p.2 q.2 else 0

/-- The overlaps of all pairs of leaves. -/
def gramT (m b : ℕ) : Matrix (Leaf m b × Fin r) (Leaf m b × Fin r) ℝ :=
  Matrix.of fun p q => R (lev p.1 q.1) p.2 q.2

/-- A sum over node labels of a quantity carried by one ancestor at each depth. -/
lemma sum_anc {M : Type*} [AddCommMonoid M] (α : Leaf m b) (f : Node m b → M) :
    (∑ v : Node m b, if anc v.1 α = v then f v else 0) = ∑ a : Fin (m + 1), f (anc a α) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (anc a α).2]
  · exact if_pos rfl
  · intro w _ hw
    exact if_neg fun h => hw (congrArg Prod.snd h).symm
  · exact fun h => absurd (Finset.mem_univ _) h

lemma coef_gram (hB : ∀ a ≤ m, (B a)ᵀ * B a = step R a) :
    (coefMat B m b)ᵀ * coefMat B m b = gramT R m b := by
  ext ⟨α, k⟩ ⟨γ, k'⟩
  have h1 : ((coefMat B m b)ᵀ * coefMat B m b) (α, k) (γ, k') =
      ∑ v : Node m b, if anc v.1 α = v then
        (if anc v.1 γ = v then (B v.1.val)ᵀ * B v.1.val else 0) k k' else 0 := by
    rw [mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [transpose_apply, coefMat, of_apply]
    by_cases h2 : anc v.1 α = v
    · by_cases h3 : anc v.1 γ = v
      · simp only [if_pos h2, if_pos h3]
        rw [mul_apply]
        rfl
      · simp [if_pos h2, if_neg h3]
    · simp [if_neg h2]
  have h4 : ∀ a : Fin (m + 1), (if anc (anc a α).1 γ = anc a α then
      (B (anc a α).1.val)ᵀ * B (anc a α).1.val else 0) k k' =
      if a.val < lev α γ + 1 then step R a.val k k' else 0 := by
    intro a
    have ha : a.val ≤ m := Nat.lt_succ_iff.1 a.2
    have h5 : anc (anc a α).1 γ = anc a α ↔ a.val < lev α γ + 1 := by
      change anc a γ = anc a α ↔ _
      rw [eq_comm, anc_eq, Nat.lt_succ_iff, ← agree_iff ha]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    by_cases h6 : a.val < lev α γ + 1
    · rw [if_pos (h5.2 h6), if_pos h6]
      change ((B a.val)ᵀ * B a.val) k k' = _
      rw [hB _ ha]
    · rw [if_neg (fun h => h6 (h5.1 h)), if_neg h6]
      rfl
  rw [h1, sum_anc α fun v => (if anc v.1 γ = v then (B v.1.val)ᵀ * B v.1.val else 0) k k']
  simp only [h4]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < lev α γ + 1 then step R a k k' else 0),
    ← Finset.sum_filter]
  have h7 : (Finset.range (m + 1)).filter (fun a => a < lev α γ + 1) =
      Finset.range (lev α γ + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    have := lev_le α γ
    omega
  rw [h7, ← Matrix.sum_apply, sum_step]
  rfl

/-! ### Increments -/

/-- The coefficients of the increment at depth `j + 1` of the path of a leaf. -/
noncomputable def coef (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ) :
    Site m b × (Node m b × Fin r) → ℝ := fun p =>
  (√(m : ℝ))⁻¹ * ∑ t : Fin m, ∑ a : Fin (m + 1),
    if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
      (B a.val *ᵥ v) p.2.2 else 0

/-- The increment itself, read from the inputs of one row. -/
noncomputable def inc (j : Fin m) (α : Leaf m b) (x : Site m b × (Node m b × Fin r) → ℝ) :
    Fin r → ℝ := fun k => x ⬝ᵥ coef B j α (Pi.single k 1)

lemma coef_sum (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ) :
    coef B j α v = ∑ k, v k • coef B j α (Pi.single k 1) := by
  funext p
  have h : ∀ a : ℕ, (B a *ᵥ v) p.2.2 = ∑ k, v k * (B a *ᵥ Pi.single k 1) p.2.2 := by
    intro a
    simp only [mulVec_single_one, Matrix.col_apply]
    change ∑ k, B a p.2.2 k * v k = ∑ k, v k * B a p.2.2 k
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [coef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (v _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k : Fin r) (t : Fin m) => ∑ a : Fin (m + 1),
      if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
        v k * (B a.val *ᵥ Pi.single k 1) p.2.2 else 0)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hc
  · exact h _
  · rw [Finset.sum_const_zero]

lemma inc_dot (j : Fin m) (α : Leaf m b) (x : Site m b × (Node m b × Fin r) → ℝ)
    (v : Fin r → ℝ) : v ⬝ᵥ inc B j α x = x ⬝ᵥ coef B j α v := by
  rw [coef_sum B j α v, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rfl

/-- Summing over the labels which a pair of ancestors can take. -/
lemma sum_match (s : Site m b) (v : Node m b) (f : Fin r → ℝ)
    (x : Site m b × (Node m b × Fin r) → ℝ) :
    ∑ p, x p * (if p.1 = s ∧ p.2.1 = v then f p.2.2 else 0) = ∑ l, x (s, (v, l)) * f l := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · exact Finset.sum_congr rfl fun l _ => by rw [if_pos ⟨rfl, rfl⟩]
    · intro w _ hw
      exact Finset.sum_eq_zero fun l _ => by rw [if_neg fun h => hw h.2, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro s' _ hs
    exact Finset.sum_eq_zero fun p _ => by rw [if_neg fun h => hs h.1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The matrix of node inputs, one row block for each row. -/
def field (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ) :
    Matrix (Site m b × Fin n) (Node m b × Fin r) ℝ := Matrix.of fun p c => ξ p.2 (p.1, c)

/-- The part of a tall matrix belonging to one leaf: the normalized sum of its blocks along the
path of the leaf. -/
noncomputable def lift (α : Leaf m b) (Y : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k => (√(m : ℝ))⁻¹ * ∑ t : Fin m, Y (site α t, i) (α, k)

lemma lift_node (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ) (α : Leaf m b) (i : Fin n)
    (k : Fin r) : lift α (field ξ * coefMat B m b) i k = ∑ j : Fin m, inc B j α (ξ i) k := by
  set x := ξ i with hx
  have h1 : ∀ t : Fin m, (field ξ * coefMat B m b) (site α t, i) (α, k) =
      ∑ a : Fin (m + 1), ∑ l, x (site α t, (anc a α, l)) * B a.val l k := by
    intro t
    rw [mul_apply, Fintype.sum_prod_type]
    have h2 : ∀ v : Node m b, ∑ l, field ξ (site α t, i) (v, l) * coefMat B m b (v, l) (α, k) =
        if anc v.1 α = v then ∑ l, x (site α t, (v, l)) * B v.1.val l k else 0 := by
      intro v
      split_ifs with h
      · exact Finset.sum_congr rfl fun l _ => by
          simp only [coefMat, of_apply, if_pos h]; rfl
      · exact Finset.sum_eq_zero fun l _ => by simp only [coefMat, of_apply, if_neg h, mul_zero]
    simp only [h2]
    exact sum_anc α fun v => ∑ l, x (site α t, (v, l)) * B v.1.val l k
  have h3 : ∀ j : Fin m, inc B j α x k = (√(m : ℝ))⁻¹ * ∑ t : Fin m, ∑ a : Fin (m + 1),
      if max a.val (t.val + 1) = j.val + 1 then
        ∑ l, x (site α t, (anc a α, l)) * B a.val l k else 0 := by
    intro j
    have h4 : ∀ p : Site m b × (Node m b × Fin r), x p * coef B j α (Pi.single k 1) p =
        (√(m : ℝ))⁻¹ * ∑ t : Fin m, ∑ a : Fin (m + 1),
          if max a.val (t.val + 1) = j.val + 1 then
            x p * (if p.1 = site α t ∧ p.2.1 = anc a α then B a.val p.2.2 k else 0) else 0 := by
      intro p
      rw [coef, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h5 : max a.val (t.val + 1) = j.val + 1
      · simp only [h5, and_true, if_true, mulVec_single_one, Matrix.col_apply]
      · simp only [h5, and_false, if_false, mul_zero]
    change ∑ p, x p * coef B j α (Pi.single k 1) p = _
    simp only [h4]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h5
    · exact sum_match (site α t) (anc a α) (fun l => B a.val l k) x
    · exact Finset.sum_const_zero
  have h6 : ∀ (t : Fin m) (a : Fin (m + 1)) (c : ℝ),
      ∑ j : Fin m, (if max a.val (t.val + 1) = j.val + 1 then c else 0) = c := by
    intro t a c
    have h7 : max a.val (t.val + 1) - 1 < m := by
      have := a.2
      have := t.2
      omega
    rw [Finset.sum_eq_single ⟨max a.val (t.val + 1) - 1, h7⟩]
    · exact if_pos (by simp only; omega)
    · intro j _ hj
      refine if_neg fun h => hj (Fin.ext ?_)
      simp only
      omega
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [h3]
  rw [← Finset.mul_sum, Finset.sum_comm]
  change (√(m : ℝ))⁻¹ * ∑ t : Fin m, (field ξ * coefMat B m b) (site α t, i) (α, k) = _
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h1]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (h6 t a _).symm

/-! ### Covariances -/

/-- The covariance of the path up to depth `j`. -/
noncomputable def qc (R : ℕ → Matrix (Fin r) (Fin r) ℝ) (m j : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  ((j : ℝ) / m) • R j

/-- Counting the pairs of blocks whose later member is at depth `j + 1`. -/
lemma sum_depth {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : j < m) (f : ℕ → M) :
    (∑ t ∈ Finset.range m, ∑ a ∈ Finset.range (m + 1),
      if max a (t + 1) = j + 1 then f a else 0) =
      (∑ a ∈ Finset.range (j + 1), f a) + (j + 1) • f (j + 1) := by
  have h1 : ∀ t a : ℕ, (if max a (t + 1) = j + 1 then f a else 0) =
      (if t = j then (if a < j + 1 then f a else 0) else 0) +
        (if t < j + 1 then (if a = j + 1 then f a else 0) else 0) := by
    intro t a
    by_cases h2 : a = j + 1
    · subst h2
      by_cases h3 : t < j + 1
      · rw [if_pos (by omega), if_pos h3, if_pos rfl, if_neg (lt_irrefl _)]
        simp
      · rw [if_neg (by omega), if_neg h3, if_neg (by omega), add_zero]
    · rw [if_neg h2]
      by_cases h3 : t = j
      · subst h3
        by_cases h4 : a < t + 1
        · rw [if_pos (by omega), if_pos rfl, if_pos h4]
          simp
        · rw [if_neg (by omega), if_pos rfl, if_neg h4]
          simp
      · rw [if_neg (by omega), if_neg h3]
        simp
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp only [if_true]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro t _ ht
      exact Finset.sum_eq_zero fun a _ => if_neg ht
    · intro h
      exact absurd (Finset.mem_range.2 hj) h
  · have h2 : ∀ t : ℕ, (∑ a ∈ Finset.range (m + 1),
        if t < j + 1 then (if a = j + 1 then f a else 0) else 0) =
        if t < j + 1 then f (j + 1) else 0 := by
      intro t
      split_ifs with h
      · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) (j + 1) f,
          if_pos (Finset.mem_range.2 (by omega))]
      · exact Finset.sum_const_zero
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const]
    have h3 : (Finset.range m).filter (fun t => t < j + 1) = Finset.range (j + 1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h3, Finset.card_range]

lemma coef_dot (hm : 0 < m) (hB : ∀ a ≤ m, (B a)ᵀ * B a = step R a) (j j' : Fin m)
    (α γ : Leaf m b) (v w : Fin r → ℝ) :
    coef B j α v ⬝ᵥ coef B j' γ w =
      if j = j' ∧ j.val < lev α γ then v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ w else 0 := by
  set cond : Fin m → Fin (m + 1) → Prop := fun t a =>
    agree (t.val + 1) α γ ∧ agree a.val α γ ∧
      max a.val (t.val + 1) = j.val + 1 ∧ max a.val (t.val + 1) = j'.val + 1 with hcond
  -- the inner product of two single terms
  have pair : ∀ (t t' : Fin m) (a a' : Fin (m + 1)),
      ∑ p : Site m b × (Node m b × Fin r),
        (if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
          (B a.val *ᵥ v) p.2.2 else 0) *
        (if p.1 = site γ t' ∧ p.2.1 = anc a' γ ∧ max a'.val (t'.val + 1) = j'.val + 1 then
          (B a'.val *ᵥ w) p.2.2 else 0) =
      if t = t' ∧ a = a' ∧ cond t a then v ⬝ᵥ step R a.val *ᵥ w else 0 := by
    intro t t' a a'
    have h1 : (site α t = site γ t' ∧ anc a α = anc a' γ) ↔
        (t = t' ∧ a = a' ∧ agree (t.val + 1) α γ ∧ agree a.val α γ) := by
      rw [site_eq, anc_eq]; tauto
    by_cases h2 : site α t = site γ t' ∧ anc a α = anc a' γ
    · obtain ⟨rfl, rfl, h3, h4⟩ := h1.1 h2
      by_cases h5 : max a.val (t.val + 1) = j.val + 1 ∧ max a.val (t.val + 1) = j'.val + 1
      · rw [if_pos ⟨rfl, rfl, h3, h4, h5.1, h5.2⟩]
        have h6 : ∀ p : Site m b × (Node m b × Fin r),
            (if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
              (B a.val *ᵥ v) p.2.2 else 0) *
            (if p.1 = site γ t ∧ p.2.1 = anc a γ ∧ max a.val (t.val + 1) = j'.val + 1 then
              (B a.val *ᵥ w) p.2.2 else 0) =
            (fun q : Site m b × (Node m b × Fin r) => (B a.val *ᵥ v) q.2.2) p *
              (if p.1 = site α t ∧ p.2.1 = anc a α then (B a.val *ᵥ w) p.2.2 else 0) := by
          intro p
          rw [← h2.1, ← h2.2]
          by_cases h7 : p.1 = site α t ∧ p.2.1 = anc a α
          · rw [if_pos ⟨h7.1, h7.2, h5.1⟩, if_pos ⟨h7.1, h7.2, h5.2⟩, if_pos h7]
          · rw [if_neg fun h => h7 ⟨h.1, h.2.1⟩, if_neg h7, zero_mul, mul_zero]
        simp only [h6]
        rw [sum_match (site α t) (anc a α) (fun l => (B a.val *ᵥ w) l)
          (fun q : Site m b × (Node m b × Fin r) => (B a.val *ᵥ v) q.2.2)]
        change (B a.val *ᵥ v) ⬝ᵥ (B a.val *ᵥ w) = _
        rw [← hB a.val (Nat.lt_succ_iff.1 a.2), ← mulVec_mulVec, dotProduct_mulVec v,
          vecMul_transpose]
      · rw [if_neg fun h => h5 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h6 : max a.val (t.val + 1) = j.val + 1
        · have h7 : ¬max a.val (t.val + 1) = j'.val + 1 := fun h => h5 ⟨h6, h⟩
          simp only [h7, and_false, if_false, mul_zero]
        · simp only [h6, and_false, if_false, zero_mul]
    · rw [if_neg fun h => h2 (h1.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h3 : p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1
      · rw [if_neg (c := p.1 = site γ t' ∧ _), mul_zero]
        rintro ⟨h4, h5, -⟩
        exact h2 ⟨h3.1.symm.trans h4, h3.2.1.symm.trans h5⟩
      · rw [if_neg h3, zero_mul]
  have expand : coef B j α v ⬝ᵥ coef B j' γ w = (m : ℝ)⁻¹ *
      ∑ t : Fin m, ∑ a : Fin (m + 1), if cond t a then v ⬝ᵥ step R a.val *ᵥ w else 0 := by
    have h1 : ((√(m : ℝ))⁻¹) * (√(m : ℝ))⁻¹ = (m : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have h2 : ∀ p, coef B j α v p * coef B j' γ w p = (m : ℝ)⁻¹ *
        ∑ t : Fin m, ∑ a : Fin (m + 1), ∑ t' : Fin m, ∑ a' : Fin (m + 1),
          (if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
            (B a.val *ᵥ v) p.2.2 else 0) *
          (if p.1 = site γ t' ∧ p.2.1 = anc a' γ ∧ max a'.val (t'.val + 1) = j'.val + 1 then
            (B a'.val *ᵥ w) p.2.2 else 0) := by
      intro p
      rw [coef, coef, mul_mul_mul_comm, h1, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => Finset.mul_sum _ _ _
    unfold dotProduct
    simp only [h2]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ t' : Fin m, (∑ p : Site m b × (Node m b × Fin r), ∑ a' : Fin (m + 1),
        (if p.1 = site α t ∧ p.2.1 = anc a α ∧ max a.val (t.val + 1) = j.val + 1 then
          (B a.val *ᵥ v) p.2.2 else 0) *
        (if p.1 = site γ t' ∧ p.2.1 = anc a' γ ∧ max a'.val (t'.val + 1) = j'.val + 1 then
          (B a'.val *ᵥ w) p.2.2 else 0)) =
        if t = t' then (if cond t a then v ⬝ᵥ step R a.val *ᵥ w else 0) else 0 := by
      intro t'
      rw [Finset.sum_comm]
      simp only [pair]
      by_cases h4 : t = t'
      · subst h4
        rw [if_pos rfl, Finset.sum_eq_single a]
        · simp only [true_and]
        · intro a' _ ha'
          exact if_neg fun h => ha' h.2.1.symm
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [if_neg h4]
        exact Finset.sum_eq_zero fun a' _ => if_neg fun h => h4 h.1
    simp only [h3]
    rw [Finset.sum_ite_eq Finset.univ t, if_pos (Finset.mem_univ _)]
    rfl
  rw [expand]
  have hiff : ∀ t : Fin m, ∀ a : Fin (m + 1), cond t a ↔
      (j = j' ∧ j.val < lev α γ) ∧ max a.val (t.val + 1) = j.val + 1 := by
    intro t a
    have hj : j.val + 1 ≤ m := j.2
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨Fin.ext (by omega), ?_⟩, h3⟩
      have h5 : agree (j.val + 1) α γ := by
        rw [← h3]
        rcases le_total a.val (t.val + 1) with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      exact (agree_iff hj).1 h5
    · rintro ⟨⟨rfl, h1⟩, h2⟩
      have h3 : agree (j.val + 1) α γ := (agree_iff hj).2 h1
      exact ⟨agree_mono (h2 ▸ le_max_right _ _) h3, agree_mono (h2 ▸ le_max_left _ _) h3, h2, h2⟩
  by_cases h : j = j' ∧ j.val < lev α γ
  · rw [if_pos h]
    have h1 : ∀ t : Fin m, ∀ a : Fin (m + 1),
        (if cond t a then v ⬝ᵥ step R a.val *ᵥ w else 0) =
        if max a.val (t.val + 1) = j.val + 1 then v ⬝ᵥ step R a.val *ᵥ w else 0 := by
      intro t a
      by_cases h2 : max a.val (t.val + 1) = j.val + 1
      · rw [if_pos ((hiff t a).2 ⟨h, h2⟩), if_pos h2]
      · rw [if_neg fun hc => h2 ((hiff t a).1 hc).2, if_neg h2]
    simp only [h1]
    have h2 : (∑ t : Fin m, ∑ a : Fin (m + 1),
        if max a.val (t.val + 1) = j.val + 1 then v ⬝ᵥ step R a.val *ᵥ w else 0) =
        ∑ t ∈ Finset.range m, ∑ a ∈ Finset.range (m + 1),
          if max a (t + 1) = j.val + 1 then v ⬝ᵥ step R a *ᵥ w else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ a ∈ Finset.range (m + 1),
        if max a (t + 1) = j.val + 1 then v ⬝ᵥ step R a *ᵥ w else 0)]
      exact Finset.sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range
        (fun a => if max a (t.val + 1) = j.val + 1 then v ⬝ᵥ step R a *ᵥ w else 0) (m + 1)
    rw [h2, sum_depth j.2 fun a => v ⬝ᵥ step R a *ᵥ w]
    have h3 : ∑ a ∈ Finset.range (j.val + 1), v ⬝ᵥ step R a *ᵥ w = v ⬝ᵥ R j.val *ᵥ w := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_step]
    have h4 : step R (j.val + 1) = R (j.val + 1) - R j.val := by
      rw [step, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    rw [h3, h4]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simp only [qc, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · rw [if_neg h]
    have h1 : ∀ t : Fin m, ∀ a : Fin (m + 1),
        (if cond t a then v ⬝ᵥ step R a.val *ᵥ w else 0) = 0 := fun t a =>
      if_neg fun hc => h ((hiff t a).1 hc).1
    simp only [h1, Finset.sum_const_zero, mul_zero]

/-! ### Laws -/

lemma law_field : (Measure.pi fun _ : Fin n => gv (Site m b × (Node m b × Fin r))).map field =
    gmat (Site m b × Fin n) (Node m b × Fin r) := by
  set g : (Fin n → Site m b × (Node m b × Fin r) → ℝ) →
      Site m b × Fin n → Node m b × Fin r → ℝ := fun ξ p c => ξ p.2 (p.1, c) with hg
  have hm : Measurable g := by
    refine measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun c => ?_
    change Measurable fun ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ => ξ p.2 (p.1, c)
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h0 : IsProbabilityMeasure ((Measure.pi fun _ : Fin n =>
      gv (Site m b × (Node m b × Fin r))).map g) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  change Measure.map g _ = gm (Site m b × Fin n) (Node m b × Fin r)
  refine ext_char (ι := Site m b × Fin n) (κ := Node m b × Fin r) fun a => ?_
  rw [char_gm]
  refine (integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable).trans ?_
  set c : Fin n → Site m b × (Node m b × Fin r) → ℝ := fun i p => a (p.1, i) p.2 with hc
  have h1 : ∀ ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ,
      Complex.exp ((∑ p, g ξ p ⬝ᵥ a p : ℝ) * Complex.I) =
        ∏ i, Complex.exp ((ξ i ⬝ᵥ c i : ℝ) * Complex.I) := by
    intro ξ
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Fintype.sum_prod_type (f := fun p : Site m b × (Node m b × Fin r) =>
      ξ i p * c i p)).symm
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i (x : Site m b × (Node m b × Fin r) → ℝ) =>
      Complex.exp ((x ⬝ᵥ c i : ℝ) * Complex.I))]
  simp_rw [char_gv, ← Complex.exp_sum]
  congr 1
  have h2 : ∑ i, c i ⬝ᵥ c i = ∑ p, a p ⬝ᵥ a p := by
    rw [Fintype.sum_prod_type (f := fun p : Site m b × Fin n => a p ⬝ᵥ a p), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fintype.sum_prod_type (f := fun p : Site m b × (Node m b × Fin r) => c i p * c i p)
  rw [← h2, Complex.ofReal_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_div]

/-! ### Moments of linear functionals -/

section gauss
variable {S : Type*} [Fintype S]

lemma measurable_lin (c : S → ℝ) : Measurable fun x : S → ℝ => x ⬝ᵥ c := by
  unfold dotProduct; fun_prop

lemma cos_lin (c : S → ℝ) : ∫ x, Real.cos (x ⬝ᵥ c) ∂(gv S) = Real.exp (-(c ⬝ᵥ c) / 2) := by
  have h := char_gv c
  have i1 : Integrable (fun x : S → ℝ => Complex.exp ((x ⬝ᵥ c : ℝ) * Complex.I)) (gv S) :=
    Integrable.of_bound ((Complex.measurable_ofReal.comp (measurable_lin c)).mul_const
      _).cexp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have h1 := integral_re i1
  rw [h] at h1
  have h2 : ∀ x : S → ℝ, RCLike.re (Complex.exp ((x ⬝ᵥ c : ℝ) * Complex.I)) =
      Real.cos (x ⬝ᵥ c) := fun x => Complex.exp_ofReal_mul_I_re _
  simp_rw [h2] at h1
  rw [h1]
  have h3 : -((c ⬝ᵥ c : ℝ) : ℂ) / 2 = ((-(c ⬝ᵥ c) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h3, ← Complex.ofReal_exp]
  exact RCLike.ofReal_re _

lemma memLp_lin (c : S → ℝ) : MemLp (fun x : S → ℝ => x ⬝ᵥ c) 2 (gv S) :=
  (memLp_two_iff_integrable_sq (measurable_lin c).aestronglyMeasurable).2 (gv_dot_sq c).1

lemma integral_lin_mul (c d : S → ℝ) : ∫ x, (x ⬝ᵥ c) * (x ⬝ᵥ d) ∂(gv S) = c ⬝ᵥ d := by
  have e : ∀ x : S → ℝ, (x ⬝ᵥ c) * (x ⬝ᵥ d) =
      ((x ⬝ᵥ (c + d)) ^ 2 - (x ⬝ᵥ c) ^ 2 - (x ⬝ᵥ d) ^ 2) / 2 := by
    intro x
    rw [dotProduct_add]; ring
  have i1 : Integrable (fun x : S → ℝ => (x ⬝ᵥ (c + d)) ^ 2 - (x ⬝ᵥ c) ^ 2) (gv S) :=
    (gv_dot_sq (c + d)).1.sub (gv_dot_sq c).1
  simp_rw [e]
  rw [integral_div, integral_sub i1 (gv_dot_sq d).1,
    integral_sub (gv_dot_sq (c + d)).1 (gv_dot_sq c).1, (gv_dot_sq _).2, (gv_dot_sq _).2,
    (gv_dot_sq _).2]
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm d c]
  ring

lemma memLp_lin_mul (c d : S → ℝ) : MemLp (fun x : S → ℝ => (x ⬝ᵥ c) * (x ⬝ᵥ d)) 2 (gv S) := by
  refine (memLp_two_iff_integrable_sq ((measurable_lin c).mul
    (measurable_lin d)).aestronglyMeasurable).2 ?_
  simp only [Pi.mul_apply, mul_pow]
  exact (fourth_pair c d).1

/-! ### Averages over independent rows -/

/-- Chebyshev's inequality for the average over independent rows. -/
lemma lln {ι : Type*} [Fintype ι] [Nonempty ι] {f : (S → ℝ) → ℝ} (hf : MemLp f 2 (gv S))
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι => gv S).real
      {ξ | ε ≤ |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(gv S)|} ≤
      (∫ x, f x ^ 2 ∂(gv S)) / (Fintype.card ι * ε ^ 2) := by
  set P := Measure.pi fun _ : ι => gv S with hP
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set X : (ι → S → ℝ) → ℝ := fun ξ => ∑ i, f (ξ i) with hX
  have hev : ∀ i, MeasurePreserving (Function.eval i) P (gv S) := fun i =>
    measurePreserving_eval (fun _ : ι => gv S) i
  have hfi : ∀ i, MemLp (fun ξ : ι → S → ℝ => f (ξ i)) 2 P := fun i =>
    hf.comp_measurePreserving (hev i)
  have hXL : MemLp X 2 P := memLp_finsetSum _ fun i _ => hfi i
  have hE : ∫ ξ, X ξ ∂P = N * ∫ x, f x ∂(gv S) := by
    rw [hX, integral_finsetSum _ fun i _ => (hfi i).integrable one_le_two]
    have h1 : ∀ i, ∫ ξ, f (ξ i) ∂P = ∫ x, f x ∂(gv S) := fun i =>
      integral_comp_eval (μ := fun _ : ι => gv S) (i := i) hf.1
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hV : variance X P ≤ N * ∫ x, f x ^ 2 ∂(gv S) := by
    have h1 : X = ∑ i, fun ξ : ι → S → ℝ => f (ξ i) := by
      funext ξ; rw [hX, Finset.sum_apply]
    rw [h1, hP, variance_sum_pi (μ := fun _ : ι => gv S) (X := fun _ => f) fun _ => hf,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
    exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq hf.1) hN0.le
  have h2 := meas_ge_le_variance_div_sq hXL (c := N * ε) (by positivity)
  have h3 : {ξ : ι → S → ℝ | ε ≤ |N⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(gv S)|} =
      {ξ | N * ε ≤ |X ξ - ∫ ξ, X ξ ∂P|} := by
    ext ξ
    have h4 : X ξ - ∫ ξ, X ξ ∂P = N * (N⁻¹ * ∑ i, f (ξ i) - ∫ x, f x ∂(gv S)) := by
      rw [hE, mul_sub, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
    simp only [Set.mem_ofPred_eq, h4, abs_mul, abs_of_pos hN0]
    exact (mul_le_mul_iff_of_pos_left hN0).symm
  rw [h3, Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (integral_nonneg fun x => sq_nonneg _)
    (by positivity)) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  have h5 : (∫ x, f x ^ 2 ∂(gv S)) / (N * ε ^ 2) =
      N * (∫ x, f x ^ 2 ∂(gv S)) / (N * ε) ^ 2 := by
    field_simp
  rw [h5]
  exact div_le_div_of_nonneg_right hV (sq_nonneg _)

end gauss

end Access.Canopy

#print axioms Access.Canopy.agree_iff
#print axioms Access.Canopy.coef_gram
#print axioms Access.Canopy.lift_node
#print axioms Access.Canopy.coef_dot
#print axioms Access.Canopy.law_field
#print axioms Access.Canopy.lln
