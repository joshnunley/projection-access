import Reveal

/-! Law of an adaptively explored Gaussian matrix: one exposed column or row at a time. -/

open MeasureTheory ProbabilityTheory Matrix

namespace Access.Exposure

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace α]

instance matrixMeasurable {m n : Type*} : MeasurableSpace (Matrix m n ℝ) := MeasurableSpace.pi

/-- The Gaussian law on matrices. -/
noncomputable def gmat (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (Matrix ι κ ℝ) := gm ι κ

instance {ι κ : Type*} [Fintype ι] [Fintype κ] : IsProbabilityMeasure (gmat ι κ) :=
  inferInstanceAs (IsProbabilityMeasure (gm ι κ))

/-- Expand products of rectangular matrices and compare the terms. -/
macro "mat_abel" : tactic => `(tactic|
  (simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]; try abel))

section measurability
variable {l m n : Type*} [Fintype m]

lemma measurable_matrix {f : α → Matrix l n ℝ} (h : ∀ i j, Measurable fun a => f a i j) :
    Measurable f := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j

lemma measurable_entry {f : α → Matrix l n ℝ} (h : Measurable f) (i : l) (j : n) :
    Measurable fun a => f a i j := (measurable_pi_iff.1 ((measurable_pi_iff.1 h) i)) j

@[fun_prop] lemma measurable_mmul {f : α → Matrix l m ℝ} {g : α → Matrix m n ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a * g a := by
  refine measurable_matrix fun i j => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (measurable_entry hf i k).mul (measurable_entry hg k j)

@[fun_prop] lemma measurable_madd {f g : α → Matrix l n ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a + g a :=
  measurable_matrix fun i j => (measurable_entry hf i j).add (measurable_entry hg i j)

@[fun_prop] lemma measurable_msub {f g : α → Matrix l n ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a - g a :=
  measurable_matrix fun i j => (measurable_entry hf i j).sub (measurable_entry hg i j)

@[fun_prop] lemma measurable_mtrans {f : α → Matrix l n ℝ}
    (hf : Measurable f) : Measurable fun a => (f a)ᵀ :=
  measurable_matrix fun i j => measurable_entry hf j i

@[fun_prop] lemma measurable_mvec {f : α → Matrix l m ℝ} {g : α → m → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a *ᵥ g a := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_entry hf i k).mul ((measurable_pi_iff.1 hg) k)

@[fun_prop] lemma measurable_vmv {f : α → l → ℝ} {g : α → n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => vecMulVec (f a) (g a) :=
  measurable_matrix fun i j => ((measurable_pi_iff.1 hf) i).mul ((measurable_pi_iff.1 hg) j)

@[fun_prop] lemma measurable_dot {f g : α → m → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a ⬝ᵥ g a := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun k _ =>
    ((measurable_pi_iff.1 hf) k).mul ((measurable_pi_iff.1 hg) k)

end measurability

/-- Known left projection, known right projection, and the known part of the matrix. -/
abbrev State (ι κ : Type*) := Matrix ι ι ℝ × Matrix κ κ ℝ × Matrix ι κ ℝ

/-- Projections are orthogonal and the known part vanishes on the unseen block. -/
structure Valid (s : State ι κ) : Prop where
  symA : s.1ᵀ = s.1
  idemA : s.1 * s.1 = s.1
  symC : s.2.1ᵀ = s.2.1
  idemC : s.2.1 * s.2.1 = s.2.1
  known : (1 - s.1) * s.2.2 * (1 - s.2.1) = 0

/-- Fill the unseen block with the corresponding block of a matrix. -/
def fill (s : State ι κ) (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  s.2.2 + (1 - s.1) * X * (1 - s.2.1)

@[fun_prop] lemma measurable_fill : Measurable fun p : State ι κ × Matrix ι κ ℝ => fill p.1 p.2 := by
  unfold fill; fun_prop

/-- A vector of length one or zero. -/
def Unit0 {ι : Type*} [Fintype ι] (v : ι → ℝ) : Prop := v = 0 ∨ v ⬝ᵥ v = 1

lemma Unit0.smul_self {ι : Type*} [Fintype ι] {v : ι → ℝ} (h : Unit0 v) : (v ⬝ᵥ v) • v = v := by
  rcases h with rfl | h <;> simp [*]

/-- Update after learning the image `g` of the right direction `v`. -/
def putR (s : State ι κ) (v : κ → ℝ) (g : ι → ℝ) : State ι κ :=
  (s.1, s.2.1 + vecMulVec v v, s.2.2 + vecMulVec (g - s.2.2 *ᵥ v) v)

/-- Update after learning the combination `z` of rows given by `b`. -/
def putL (s : State ι κ) (b : ι → ℝ) (z : κ → ℝ) : State ι κ :=
  (s.1 + vecMulVec b b, s.2.1, s.2.2 + vecMulVec b (z - s.2.2ᵀ *ᵥ b))

/-- Simulated answer to a forward query, from fresh Gaussian coordinates. -/
def ansR (s : State ι κ) (v : κ → ℝ) (G : ι → ℝ) : ι → ℝ :=
  s.2.2 *ᵥ v + (v ⬝ᵥ v) • ((1 - s.1) *ᵥ G)

/-- Simulated answer to a backward query, from fresh Gaussian coordinates. -/
def ansL (s : State ι κ) (b : ι → ℝ) (c : κ → ℝ) : κ → ℝ :=
  s.2.2ᵀ *ᵥ b + (b ⬝ᵥ b) • ((1 - s.2.1) *ᵥ c)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma vmv0 (w : ι → ℝ) : vecMulVec w (0 : κ → ℝ) = 0 := by ext; simp [vecMulVec_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma sub_vmv {v : κ → ℝ} (h : Unit0 v) (w : ι → ℝ) :
    vecMulVec w v * vecMulVec v v = vecMulVec w v := by
  rcases h with rfl | h
  · simp
  · rw [vecMulVec_mul_vecMulVec, h, one_smul]

lemma vecMul_right {s : State ι κ} (hs : Valid s) {v : κ → ℝ} (hC : s.2.1 *ᵥ v = 0) :
    v ᵥ* s.2.1 = 0 := by rw [← hs.symC, vecMul_transpose, hC]

lemma known_mulVec {s : State ι κ} (hs : Valid s) {v : κ → ℝ} (hC : s.2.1 *ᵥ v = 0) :
    (1 - s.1) *ᵥ (s.2.2 *ᵥ v) = 0 := by
  have h := congrArg (fun M => M *ᵥ v) hs.known
  simpa [← mulVec_mulVec, sub_mulVec, hC] using h

lemma valid_putR {s : State ι κ} (hs : Valid s) {v : κ → ℝ} (hv : Unit0 v) (hC : s.2.1 *ᵥ v = 0)
    (g : ι → ℝ) : Valid (putR s v g) := by
  have hC' := vecMul_right hs hC
  refine ⟨hs.symA, hs.idemA, ?_, ?_, ?_⟩
  · simp [putR, hs.symC, transpose_vecMulVec]
  · simp only [putR, add_mul, mul_add, hs.idemC, mul_vecMulVec, vecMulVec_mul, hC, hC',
      zero_vecMulVec, vmv0, add_zero, zero_add, sub_vmv hv]
  · have h1 : (1 - s.1) * s.2.2 * vecMulVec v v = 0 := by
      rw [mul_vecMulVec, ← mulVec_mulVec, known_mulVec hs hC, zero_vecMulVec]
    have h2 : (1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v * s.2.1 = 0 := by
      rw [Matrix.mul_assoc, vecMulVec_mul, hC', vmv0, Matrix.mul_zero]
    have h3 : (1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v * vecMulVec v v =
        (1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v := by
      rw [Matrix.mul_assoc, sub_vmv hv]
    calc (1 - s.1) * (s.2.2 + vecMulVec (g - s.2.2 *ᵥ v) v) * (1 - (s.2.1 + vecMulVec v v))
        = (1 - s.1) * s.2.2 * (1 - s.2.1) - (1 - s.1) * s.2.2 * vecMulVec v v
          + ((1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v
            - (1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v * s.2.1
            - (1 - s.1) * vecMulVec (g - s.2.2 *ᵥ v) v * vecMulVec v v) := by mat_abel
      _ = 0 := by rw [hs.known, h1, h2, h3]; simp

/-- Exchange rows and columns. -/
def swap (s : State ι κ) : State κ ι := (s.2.1, s.1, s.2.2ᵀ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] lemma swap_swap (s : State ι κ) : swap (swap s) = s := rfl

lemma Valid.swap {s : State ι κ} (hs : Valid s) : Valid (swap s) := by
  refine ⟨hs.symC, hs.idemC, hs.symA, hs.idemA, ?_⟩
  have h := congrArg transpose hs.known
  simpa [Exposure.swap, transpose_mul, transpose_sub, hs.symA, hs.symC, Matrix.mul_assoc] using h

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma putL_eq (s : State ι κ) (b : ι → ℝ) (z : κ → ℝ) :
    putL s b z = swap (putR (swap s) b z) := by
  simp [putL, putR, swap, transpose_vecMulVec, transpose_add]

lemma valid_putL {s : State ι κ} (hs : Valid s) {b : ι → ℝ} (hb : Unit0 b) (hA : s.1 *ᵥ b = 0)
    (z : κ → ℝ) : Valid (putL s b z) := by
  rw [putL_eq]
  exact (valid_putR hs.swap hb hA z).swap

omit [DecidableEq ι] in
lemma ansL_eq (s : State ι κ) (b : ι → ℝ) (c : κ → ℝ) : ansL s b c = ansR (swap s) b c := rfl

lemma fill_swap (s : State ι κ) (hs : Valid s) (X : Matrix ι κ ℝ) :
    fill (swap s) Xᵀ = (fill s X)ᵀ := by
  simp [fill, swap, transpose_mul, transpose_sub, hs.symA, hs.symC, Matrix.mul_assoc]

/-- Law of one exposed forward image, together with the completed matrix. -/
lemma law_right {s : State ι κ} (hs : Valid s) {v : κ → ℝ} (hv : Unit0 v)
    (hC : s.2.1 *ᵥ v = 0) :
    (gmat ι κ).map (fun X : Matrix ι κ ℝ => (fill s X *ᵥ v, fill s X)) =
      ((gv ι).prod (gmat ι κ)).map
        (fun p : (ι → ℝ) × Matrix ι κ ℝ =>
          (ansR s v p.1, fill (putR s v (ansR s v p.1)) p.2)) := by
  rcases hv with rfl | hv
  · have h : (fun p : (ι → ℝ) × Matrix ι κ ℝ =>
        (ansR s 0 p.1, fill (putR s 0 (ansR s 0 p.1)) p.2)) =
        (fun X : Matrix ι κ ℝ => (fill s X *ᵥ 0, fill s X)) ∘ Prod.snd := by
      funext p
      simp [ansR, putR, fill]
    rw [h, ← Measure.map_map (by fun_prop) measurable_snd]
    congr 1
    exact (measurePreserving_snd (μ := gv ι) (ν := gmat ι κ)).map_eq.symm
  · have hC' := vecMul_right hs hC
    let F : (ι → ℝ) × Matrix ι κ ℝ → (ι → ℝ) × Matrix ι κ ℝ :=
      fun p => (s.2.2 *ᵥ v + (1 - s.1) *ᵥ p.1, fill s p.2)
    have hF : Measurable F := by fun_prop
    have h1 : Measurable fun X : Matrix ι κ ℝ => (X *ᵥ v, X) := by fun_prop
    have h2 : Measurable fun p : (ι → ℝ) × Matrix ι κ ℝ =>
        (p.1, p.2 - vecMulVec (p.2 *ᵥ v) v + vecMulVec p.1 v) := by fun_prop
    have key : (gmat ι κ).map (fun X : Matrix ι κ ℝ => (X *ᵥ v, X)) =
        ((gv ι).prod (gmat ι κ)).map (fun p : (ι → ℝ) × Matrix ι κ ℝ =>
          (p.1, p.2 - vecMulVec (p.2 *ᵥ v) v + vecMulVec p.1 v)) := reveal_right v hv
    have h := congrArg (Measure.map F) key
    rw [Measure.map_map hF h1, Measure.map_map hF h2] at h
    convert h using 2
    · funext X
      simp only [F, Function.comp, fill, Prod.mk.injEq, and_true]
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 s.2.1, one_mulVec, hC, sub_zero]
    · funext p
      have e1 : ∀ w : ι → ℝ, (1 - s.1) * vecMulVec w v * (1 - s.2.1) =
          vecMulVec ((1 - s.1) *ᵥ w) v := by
        intro w
        rw [Matrix.mul_assoc, vecMulVec_mul, vecMul_sub, vecMul_one, hC', sub_zero, mul_vecMulVec]
      simp only [F, Function.comp, ansR, hv, one_smul, putR, fill, Prod.mk.injEq, true_and,
        add_sub_cancel_left]
      have e2 : (1 - s.1) * p.2 * vecMulVec v v = vecMulVec ((1 - s.1) *ᵥ (p.2 *ᵥ v)) v := by
        rw [mul_vecMulVec, mulVec_mulVec]
      refine Eq.symm ?_
      calc s.2.2 + (1 - s.1) * (p.2 - vecMulVec (p.2 *ᵥ v) v + vecMulVec p.1 v) * (1 - s.2.1)
          = s.2.2 + ((1 - s.1) * p.2 * (1 - s.2.1) -
              (1 - s.1) * vecMulVec (p.2 *ᵥ v) v * (1 - s.2.1) +
              (1 - s.1) * vecMulVec p.1 v * (1 - s.2.1)) := by mat_abel
        _ = s.2.2 + ((1 - s.1) * p.2 * (1 - s.2.1) - (1 - s.1) * p.2 * vecMulVec v v +
              vecMulVec ((1 - s.1) *ᵥ p.1) v) := by rw [e1, e1, e2]
        _ = _ := by mat_abel

/-- Law of one exposed backward image, together with the completed matrix. -/
lemma law_left {s : State ι κ} (hs : Valid s) {b : ι → ℝ} (hb : Unit0 b)
    (hA : s.1 *ᵥ b = 0) :
    (gmat ι κ).map (fun X : Matrix ι κ ℝ => ((fill s X)ᵀ *ᵥ b, fill s X)) =
      ((gv κ).prod (gmat ι κ)).map
        (fun p : (κ → ℝ) × Matrix ι κ ℝ =>
          (ansL s b p.1, fill (putL s b (ansL s b p.1)) p.2)) := by
  rcases hb with rfl | hb
  · have h : (fun p : (κ → ℝ) × Matrix ι κ ℝ =>
        (ansL s 0 p.1, fill (putL s 0 (ansL s 0 p.1)) p.2)) =
        (fun X : Matrix ι κ ℝ => ((fill s X)ᵀ *ᵥ 0, fill s X)) ∘ Prod.snd := by
      funext p
      simp [ansL, putL, fill]
    rw [h, ← Measure.map_map (by fun_prop) measurable_snd]
    congr 1
    exact (measurePreserving_snd (μ := gv κ) (ν := gmat ι κ)).map_eq.symm
  · have hA' : b ᵥ* s.1 = 0 := by rw [← hs.symA, vecMul_transpose, hA]
    let F : (κ → ℝ) × Matrix ι κ ℝ → (κ → ℝ) × Matrix ι κ ℝ :=
      fun p => (s.2.2ᵀ *ᵥ b + (1 - s.2.1) *ᵥ p.1, fill s p.2)
    have hF : Measurable F := by fun_prop
    have h1 : Measurable fun X : Matrix ι κ ℝ => (Xᵀ *ᵥ b, X) := by fun_prop
    have h2 : Measurable fun p : (κ → ℝ) × Matrix ι κ ℝ =>
        (p.1, p.2 - vecMulVec b (p.2ᵀ *ᵥ b) + vecMulVec b p.1) := by fun_prop
    have e0 : ∀ X : Matrix ι κ ℝ, ∑ l, b l • X l = Xᵀ *ᵥ b := by
      intro X
      ext j
      simp [mulVec, dotProduct, mul_comm]
    have key : (gmat ι κ).map (fun X : Matrix ι κ ℝ => (Xᵀ *ᵥ b, X)) =
        ((gv κ).prod (gmat ι κ)).map (fun p : (κ → ℝ) × Matrix ι κ ℝ =>
          (p.1, p.2 - vecMulVec b (p.2ᵀ *ᵥ b) + vecMulVec b p.1)) := by
      have f1 : (fun X : Matrix ι κ ℝ => (Xᵀ *ᵥ b, X)) =
          fun X : Matrix ι κ ℝ => ((∑ l, b l • X l : κ → ℝ), X) := by
        funext X; rw [← e0]
      have f2 : (fun p : (κ → ℝ) × Matrix ι κ ℝ =>
          (p.1, p.2 - vecMulVec b (p.2ᵀ *ᵥ b) + vecMulVec b p.1)) =
          fun p : (κ → ℝ) × Matrix ι κ ℝ =>
            (p.1, fun i => p.2 i - b i • (∑ l, b l • p.2 l) + b i • p.1) := by
        funext p; rw [← e0]; rfl
      rw [f1, f2]
      exact reveal_left (κ := κ) b hb
    have h := congrArg (Measure.map F) key
    rw [Measure.map_map hF h1, Measure.map_map hF h2] at h
    convert h using 2
    · funext X
      simp only [F, Function.comp, fill, Prod.mk.injEq, and_true]
      rw [transpose_add, add_mulVec, transpose_mul, transpose_mul, transpose_sub, transpose_sub,
        hs.symA, hs.symC, transpose_one, transpose_one, ← mulVec_mulVec, ← mulVec_mulVec,
        sub_mulVec 1 s.1, one_mulVec, hA, sub_zero]
    · funext p
      have e1 : ∀ w : κ → ℝ, (1 - s.1) * vecMulVec b w * (1 - s.2.1) =
          vecMulVec b ((1 - s.2.1) *ᵥ w) := by
        intro w
        rw [mul_vecMulVec, sub_mulVec, one_mulVec, hA, sub_zero, vecMulVec_mul]
        congr 1
        rw [← vecMul_transpose, transpose_sub, transpose_one, hs.symC]
      have e2 : vecMulVec b b * p.2 * (1 - s.2.1) =
          vecMulVec b ((1 - s.2.1) *ᵥ (p.2ᵀ *ᵥ b)) := by
        rw [vecMulVec_mul, vecMulVec_mul]
        congr 1
        rw [mulVec_transpose, ← vecMul_transpose, transpose_sub, transpose_one, hs.symC]
      simp only [F, Function.comp, ansL, hb, one_smul, putL, fill, Prod.mk.injEq, true_and,
        add_sub_cancel_left]
      refine Eq.symm ?_
      calc s.2.2 + (1 - s.1) * (p.2 - vecMulVec b (p.2ᵀ *ᵥ b) + vecMulVec b p.1) * (1 - s.2.1)
          = s.2.2 + ((1 - s.1) * p.2 * (1 - s.2.1) -
              (1 - s.1) * vecMulVec b (p.2ᵀ *ᵥ b) * (1 - s.2.1) +
              (1 - s.1) * vecMulVec b p.1 * (1 - s.2.1)) := by mat_abel
        _ = s.2.2 + ((1 - s.1) * p.2 * (1 - s.2.1) - vecMulVec b b * p.2 * (1 - s.2.1) +
              vecMulVec b ((1 - s.2.1) *ᵥ p.1)) := by rw [e1, e1, e2]
        _ = _ := by mat_abel

end Access.Exposure

#print axioms Access.Exposure.law_right
#print axioms Access.Exposure.law_left
