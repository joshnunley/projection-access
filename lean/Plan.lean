import Samples

/-! A finite plan for reaching a law: bounded continuous functions of a row seed and of the
Gaussian coordinates of earlier rounds, with coefficients for the returned frame. The
alternating algorithm of a plan is a procedure with the prescribed number of rounds. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

section chain
variable {E : Type*} [Zero E]

/-- A sequence defined step by step. Step `k` sees the earlier entries, and zeros after them. -/
def chain (F : ℕ → (ℕ → E) → E) : ℕ → ℕ → E
  | 0 => fun _ => 0
  | k + 1 => Function.update (chain F k) k (F k (chain F k))

/-- Entry `k` of the sequence. -/
def link (F : ℕ → (ℕ → E) → E) (k : ℕ) : E := F k (chain F k)

lemma chain_apply (F : ℕ → (ℕ → E) → E) (k l : ℕ) :
    chain F k l = if l < k then link F l else 0 := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain]
    rcases eq_or_ne l k with rfl | h
    · simp [link]
    · rw [Function.update_of_ne h, ih]
      have : l < k + 1 ↔ l < k := by omega
      simp only [this]

lemma chain_of_lt (F : ℕ → (ℕ → E) → E) {k l : ℕ} (h : l < k) : chain F k l = link F l := by
  rw [chain_apply, if_pos h]

lemma measurable_chain {α : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {F : α → ℕ → (ℕ → E) → E} (hF : ∀ k, Measurable fun p : α × (ℕ → E) => F p.1 k p.2) (k : ℕ) :
    Measurable fun a => chain (F a) k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact Procedure.measurable_update ih ((hF k).comp (measurable_id.prodMk ih)) k

lemma measurable_link {α : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {F : α → ℕ → (ℕ → E) → E} (hF : ∀ k, Measurable fun p : α × (ℕ → E) => F p.1 k p.2) (k : ℕ) :
    Measurable fun a => link (F a) k :=
  (hF k).comp (measurable_id.prodMk (measurable_chain hF k))

end chain

/-- One step of orthogonalization against the first `k` vectors. -/
noncomputable def gs {κ : Type*} [Fintype κ] [DecidableEq κ] (k : ℕ) (v : ℕ → κ → ℝ)
    (x : κ → ℝ) : κ → ℝ :=
  nrm ((1 - ∑ l ∈ Finset.range k, vecMulVec (v l) (v l)) *ᵥ x)

section gs
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma gs_congr {k : ℕ} {v v' : ℕ → κ → ℝ} (h : ∀ l < k, v l = v' l) (x : κ → ℝ) :
    gs k v x = gs k v' x := by
  unfold gs
  rw [Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]]

@[fun_prop] lemma measurable_gs {α : Type*} [MeasurableSpace α] (k : ℕ) {v : α → ℕ → κ → ℝ}
    {x : α → κ → ℝ} (hv : Measurable v) (hx : Measurable x) :
    Measurable fun a => gs k (v a) (x a) := by
  have h1 : Measurable fun a => ∑ l ∈ Finset.range k, vecMulVec (v a l) (v a l) :=
    measurable_matrix fun i j => by
      simp only [Matrix.sum_apply]
      refine Finset.measurable_sum _ fun l _ => ?_
      have h2 := (measurable_pi_iff.1 hv) l
      exact measurable_entry (measurable_vmv h2 h2) i j
  exact measurable_nrm.comp (measurable_mvec (measurable_msub measurable_const h1) hx)

end gs

/-- Data of one row: a uniform seed and independent standard Gaussian coordinates. -/
abbrev Datum (K : ℕ) := unitInterval × (Fin K → ℝ)

/-- Their joint law. -/
noncomputable def datum (K : ℕ) : Measure (Datum K) :=
  (volume : Measure unitInterval).prod (gv (Fin K))

instance (K : ℕ) : IsProbabilityMeasure (datum K) := by unfold datum; infer_instance

/-- Keep the first `s` coordinates. -/
def trim {K : ℕ} (s : ℕ) (x : Fin K → ℝ) : Fin K → ℝ := fun l => if l.1 < s then x l else 0

/-- A plan with `m + 1` groups of `w` directions. The first group is deterministic. A direction
of a later group follows a function of the seed and of the coordinates of the directions used
in earlier groups. The functions that are used are orthonormal, and `c` gives the returned
frame. -/
structure Plan (r m w : ℕ) where
  φ : ℕ → Datum ((m + 1) * w) → ℝ
  c : ℕ → Fin r → ℝ
  cont : ∀ k, UniformContinuous (φ k)
  bdd : ∀ k, ∃ M, ∀ x, |φ k x| ≤ M
  first : ∀ k < w, φ k = 0
  past : ∀ k s x y, (∀ l : Fin ((m + 1) * w), l.1 < k / w * w → l.1 < w ∨ φ l ≠ 0 → x l = y l) →
    φ k (s, x) = φ k (s, y)
  orth : ∀ k l, k ≠ l → ∫ x, φ k x * φ l x ∂(datum ((m + 1) * w)) = 0
  unit : ∀ k, φ k = 0 ∨ ∫ x, φ k x ^ 2 ∂(datum ((m + 1) * w)) = 1
  idle : ∀ k, w ≤ k → φ k = 0 → c k = 0
  frame : ∑ k ∈ Finset.range ((m + 1) * w), vecMulVec (c k) (c k) = 1

namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- The row aimed at by a plan. -/
noncomputable def row (u : ℝ) (x : Datum ((m + 1) * w)) : Fin r → ℝ :=
  ∑ k : Fin ((m + 1) * w), (x.2 k + u * p.φ k x) • p.c k

/-- The law of that row. -/
noncomputable def law (u : ℝ) : Measure (Fin r → ℝ) := (datum ((m + 1) * w)).map (p.row u)

section algorithm
variable {n d : ℕ}

/-- The values of function `k` on all rows, from the noise `g` found so far. -/
def rows (ω : Fin n → unitInterval) (g : ℕ → Fin n → ℝ) (k : ℕ) (a : Fin n) : ℝ :=
  p.φ k (ω a, trim (k / w * w) fun l => g l a)

/-- Coordinate direction `k`. -/
def axis (d k : ℕ) : Fin d → ℝ := fun a => if a.1 = k then 1 else 0

/-- Next left direction, from the images `g` of the right directions. -/
noncomputable def leftStep (d : ℕ) (ω : Fin n → unitInterval) (g : ℕ → Fin n → ℝ) (k : ℕ)
    (b : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  if k < w then 0 else gs k b (p.rows ω (fun l => g l - √d • b l) k)

/-- Next right direction, from the replies `z` to the left directions. -/
noncomputable def rightStep (w : ℕ) (z : ℕ → Fin d → ℝ) (k : ℕ) (v : ℕ → Fin d → ℝ) :
    Fin d → ℝ :=
  gs k v (if k < w then axis d k else z k)

/-- Left directions from forward replies. -/
noncomputable def lefts (d : ℕ) (ω : Fin n → unitInterval) (g : ℕ → Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ := link (p.leftStep d ω g) k

/-- Right directions from backward replies. -/
noncomputable def rights (w : ℕ) (z : ℕ → Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  link (rightStep w z) k

/-- Column `k` of a sequence of blocks of width `w`. -/
def column (w : ℕ) (H : ℕ → Matrix (Fin n) (Fin w) ℝ) (k : ℕ) : Fin n → ℝ := fun a =>
  if h : k % w < w then H (k / w) a ⟨k % w, h⟩ else 0

/-- The combination of right directions returned at the end. -/
noncomputable def combine (v : ℕ → Fin d → ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  fun a s => ∑ k ∈ Finset.range ((m + 1) * w), v k a * p.c k s

/-- A fixed frame, returned when the combination is not orthonormal. -/
def spare (d r : ℕ) : Matrix (Fin d) (Fin r) ℝ := fun a s => if a.1 = s.1 then 1 else 0

lemma spare_orth (h : r ≤ d) : (spare d r)ᵀ * spare d r = 1 := by
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨s.1, s.2.trans_le h⟩ : Fin d)]
  · simp only [transpose_apply, spare, Matrix.one_apply, Fin.ext_iff, if_true, one_mul]
  · intro a _ ha
    have : a.1 ≠ s.1 := fun h => ha (Fin.ext h)
    simp [spare, this]
  · simp

lemma measurable_rows (k : ℕ) : Measurable fun q : (Fin n → unitInterval) × (ℕ → Fin n → ℝ) =>
    p.rows q.1 q.2 k := by
  refine measurable_pi_iff.2 fun a => ?_
  refine (p.cont k).continuous.measurable.comp ?_
  refine ((measurable_pi_apply a).comp measurable_fst).prodMk (measurable_pi_iff.2 fun l => ?_)
  unfold trim
  split_ifs
  · exact (measurable_pi_apply a).comp ((measurable_pi_apply l.1).comp measurable_snd)
  · exact measurable_const

lemma measurable_lefts (d k : ℕ) :
    Measurable fun q : (Fin n → unitInterval) × (ℕ → Fin n → ℝ) => p.lefts d q.1 q.2 k := by
  refine measurable_link (F := fun q : (Fin n → unitInterval) × (ℕ → Fin n → ℝ) =>
    p.leftStep d q.1 q.2) (fun k => ?_) k
  unfold leftStep
  split_ifs
  · exact measurable_const
  · have h1 : Measurable fun q : ((Fin n → unitInterval) × (ℕ → Fin n → ℝ)) × (ℕ → Fin n → ℝ) =>
        fun l => q.1.2 l - √(d : ℝ) • q.2 l := by
      refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun a => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have e1 : Measurable fun q : ((Fin n → unitInterval) × (ℕ → Fin n → ℝ)) ×
          (ℕ → Fin n → ℝ) => q.1.2 l a :=
        (measurable_pi_apply a).comp ((measurable_pi_apply l).comp
          (measurable_snd.comp measurable_fst))
      have e2 : Measurable fun q : ((Fin n → unitInterval) × (ℕ → Fin n → ℝ)) ×
          (ℕ → Fin n → ℝ) => q.2 l a :=
        (measurable_pi_apply a).comp ((measurable_pi_apply l).comp measurable_snd)
      exact e1.sub (e2.const_mul _)
    have h2 := (p.measurable_rows (n := n) k).comp ((measurable_fst.comp measurable_fst).prodMk h1)
    exact measurable_gs k measurable_snd h2

lemma measurable_rights (w k : ℕ) : Measurable fun z : ℕ → Fin d → ℝ => rights w z k := by
  refine measurable_link (F := fun z : ℕ → Fin d → ℝ => rightStep w z) (fun k => ?_) k
  unfold rightStep
  split_ifs
  · exact measurable_gs k measurable_snd measurable_const
  · exact measurable_gs k measurable_snd ((measurable_pi_apply k).comp measurable_fst)

lemma measurable_column (w : ℕ) :
    Measurable fun H : ℕ → Matrix (Fin n) (Fin w) ℝ => column w H := by
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun a => ?_
  unfold column
  split_ifs
  · exact measurable_entry (measurable_pi_apply _) _ _
  · exact measurable_const

/-- Left directions computed from the replies. -/
noncomputable def leftsOf (x : (Fin n → unitInterval) × Reply n d w) (k : ℕ) : Fin n → ℝ :=
  p.lefts d x.1 (column w x.2.1) k

/-- Right directions computed from the replies. -/
noncomputable def rightsOf (h : Reply n d w) (k : ℕ) : Fin d → ℝ :=
  rights w (fun k => column w h.2 (k - w)) k

lemma measurable_leftsOf (k : ℕ) : Measurable fun x : (Fin n → unitInterval) × Reply n d w =>
    p.leftsOf x k := by
  have h1 : Measurable fun x : (Fin n → unitInterval) × Reply n d w =>
      (x.1, column w x.2.1) :=
    measurable_fst.prodMk ((measurable_column w).comp (measurable_fst.comp measurable_snd))
  have h2 := (p.measurable_lefts (n := n) d k).comp h1
  unfold leftsOf
  exact h2

lemma measurable_rightsOf (k : ℕ) : Measurable fun h : Reply n d w => rightsOf h k :=
  (measurable_rights w k).comp (measurable_pi_iff.2 fun k => (measurable_pi_apply (k - w)).comp
    ((measurable_column w).comp measurable_snd))

lemma measurable_combine {α : Type*} [MeasurableSpace α] {v : α → ℕ → Fin d → ℝ}
    (hv : ∀ k, Measurable fun a => v a k) : Measurable fun a => p.combine (v a) := by
  refine measurable_matrix fun i s => ?_
  unfold combine
  exact Finset.measurable_sum _ fun k _ => ((measurable_pi_apply i).comp (hv k)).mul_const _

/-- The returned frame, computed from the right directions. -/
noncomputable def finish (v : ℕ → Fin d → ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  open Classical in if (p.combine v)ᵀ * p.combine v = 1 then p.combine v else spare d r

lemma finish_orth (hr : r ≤ d) (v : ℕ → Fin d → ℝ) : (p.finish v)ᵀ * p.finish v = 1 := by
  unfold finish
  split_ifs with h
  · exact h
  · exact spare_orth hr

lemma measurable_finish {α : Type*} [MeasurableSpace α] {v : α → ℕ → Fin d → ℝ}
    (hv : ∀ k, Measurable fun a => v a k) : Measurable fun a => p.finish (v a) := by
  classical
  have h1 := p.measurable_combine hv
  have h2 : Measurable fun a => (p.combine (v a))ᵀ * p.combine (v a) :=
    measurable_mmul (measurable_mtrans h1) h1
  have h3 : MeasurableSet {a | (p.combine (v a))ᵀ * p.combine (v a) = 1} := by
    have e : {a | (p.combine (v a))ᵀ * p.combine (v a) = 1} =
        ⋂ i, ⋂ j, {a | ((p.combine (v a))ᵀ * p.combine (v a)) i j = (1 : Matrix _ _ ℝ) i j} := by
      ext a
      simp only [Set.mem_iInter]
      exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (measurable_entry h2 i j) measurable_const
  unfold finish
  exact Measurable.ite h3 h1 measurable_const

/-- The alternating algorithm. -/
noncomputable def procedure (n : ℕ) (hr : r ≤ d) :
    Procedure (Fin n → unitInterval) n d w r where
  forward j x := fun a i => rightsOf x.2 (j * w + i) a
  backward j x := fun a i => p.leftsOf x ((j + 1) * w + i) a
  frame x := p.finish (rightsOf x.2)
  forward_meas _ := measurable_matrix fun a _ =>
    (measurable_pi_apply a).comp ((measurable_rightsOf _).comp measurable_snd)
  backward_meas _ := measurable_matrix fun a _ =>
    (measurable_pi_apply a).comp (p.measurable_leftsOf _)
  frame_meas := p.measurable_finish fun k => (measurable_rightsOf k).comp measurable_snd
  orth _ := p.finish_orth hr _

end algorithm

end Plan

end Access

#print axioms Access.Plan.procedure
