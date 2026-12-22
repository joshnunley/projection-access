import Run

/-! The simulated transcript as a sum of fresh Gaussian columns and orthogonal shifts. -/

set_option linter.unusedSectionVars false

open Matrix

namespace Access.Exposure

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Everything known about the matrix is carried by the known right directions. -/
def Closed (s : State ι κ) : Prop := s.2.2 * (1 - s.2.1) = 0

lemma Closed.mulVec_eq_zero {s : State ι κ} (h : Closed s) {v : κ → ℝ} (hv : s.2.1 *ᵥ v = 0) :
    s.2.2 *ᵥ v = 0 := by
  have h1 := congrArg (fun M => M *ᵥ v) h
  simpa [← mulVec_mulVec, sub_mulVec, hv] using h1

/-- New part of the answer to a backward request. -/
noncomputable def Query.fresh (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : κ → ℝ :=
  (q.left s ⬝ᵥ q.left s) • ((1 - s.2.1) *ᵥ c)

/-- Its length. -/
noncomputable def Query.len (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : ℝ :=
  √(q.fresh s c ⬝ᵥ q.fresh s c)

/-- The new right direction in one simulated request. -/
noncomputable def Query.dir (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : κ → ℝ :=
  q.right s (ansL s (q.left s) c)

/-- The image of the new right direction in one simulated request. -/
noncomputable def Query.img (q : Query ι κ) (s : State ι κ) (ξ : (κ → ℝ) × (ι → ℝ)) : ι → ℝ :=
  ansR (putL s (q.left s) (ansL s (q.left s) ξ.1)) (q.dir s ξ.1) ξ.2

lemma Query.fresh_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s) (c : κ → ℝ) :
    q.fresh s c = q.len s c • q.dir s c := by
  cases hb : q.back
  · have : q.left s = 0 := by simp [Query.left, hb]
    simp [Query.len, Query.fresh, this]
  · have h1 : (1 - s.2.1) *ᵥ (ansL s (q.left s) c) = q.fresh s c := by
      have h0 : (1 - s.2.1) * s.2.2ᵀ = 0 := by
        have := congrArg transpose hc
        simpa [transpose_mul, transpose_sub, hs.symC] using this
      have h2 : (1 - s.2.1) * (1 - s.2.1) = 1 - s.2.1 := by
        rw [mul_sub, mul_one, sub_mul, one_mul, hs.idemC, sub_self, sub_zero]
      rw [ansL, mulVec_add, mulVec_mulVec, h0, zero_mulVec, zero_add, mulVec_smul, mulVec_mulVec,
        h2, Query.fresh]
    rw [Query.dir, Query.right, if_pos hb, h1, Query.len, nrm_scale]

lemma Query.dir_unit (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : Unit0 (q.dir s c) :=
  q.right_unit s _

lemma Query.dir_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) (c : κ → ℝ) :
    s.2.1 *ᵥ q.dir s c = 0 := q.right_new hs _

/-- The answer is a shift along the new left direction plus a fresh Gaussian column. -/
lemma Query.img_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) :
    q.img s ξ = (q.dir s ξ.1 ⬝ᵥ q.dir s ξ.1) •
      (q.len s ξ.1 • q.left s + (1 - (s.1 + vecMulVec (q.left s) (q.left s))) *ᵥ ξ.2) := by
  have h1 : ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s = q.fresh s ξ.1 := by
    rw [ansL, add_sub_cancel_left, Query.fresh]
  have h2 : (putL s (q.left s) (ansL s (q.left s) ξ.1)).2.2 *ᵥ q.dir s ξ.1 =
      (q.dir s ξ.1 ⬝ᵥ q.dir s ξ.1) • (q.len s ξ.1 • q.left s) := by
    simp only [putL]
    rw [h1, add_mulVec, hc.mulVec_eq_zero (q.dir_new hs _), zero_add, q.fresh_eq hs hc,
      vecMulVec_mulVec, smul_dotProduct]
    ext i
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring
  rw [Query.img, ansR, h2, smul_add]
  rfl

lemma Query.draw_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) :
    q.draw s ξ = (s.1 + vecMulVec (q.left s) (q.left s),
      s.2.1 + vecMulVec (q.dir s ξ.1) (q.dir s ξ.1),
      s.2.2 + vecMulVec (q.img s ξ) (q.dir s ξ.1)) := by
  have h1 : ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s = q.fresh s ξ.1 := by
    rw [ansL, add_sub_cancel_left, Query.fresh]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change s.2.2 + vecMulVec (q.left s) (ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s) +
    vecMulVec (q.img s ξ - (s.2.2 + vecMulVec (q.left s)
      (ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s)) *ᵥ q.dir s ξ.1) (q.dir s ξ.1) = _
  rw [h1, q.fresh_eq hs hc, add_mulVec, hc.mulVec_eq_zero (q.dir_new hs _), zero_add,
    vecMulVec_mulVec, smul_dotProduct, op_smul_eq_smul]
  have hu := (q.dir_unit s ξ.1).smul_self
  set v := q.dir s ξ.1
  set t := q.len s ξ.1
  have hu' : ∀ j, (v ⬝ᵥ v) * v j = v j := fun j => congrFun hu j
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(q.left s i * t)) * hu' j

lemma Query.closed_draw (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) : Closed (q.draw s ξ) := by
  have hv := q.dir_new hs ξ.1
  have hu := q.dir_unit s ξ.1
  rw [q.draw_eq hs hc, Closed]
  set v := q.dir s ξ.1
  have h1 : s.2.2 * vecMulVec v v = 0 := by
    rw [mul_vecMulVec, hc.mulVec_eq_zero hv, zero_vecMulVec]
  have h2 : vecMulVec (q.img s ξ) v * s.2.1 = 0 := by
    rw [vecMulVec_mul, vecMul_right hs hv, vmv0]
  calc (s.2.2 + vecMulVec (q.img s ξ) v) * (1 - (s.2.1 + vecMulVec v v))
      = s.2.2 * (1 - s.2.1) - s.2.2 * vecMulVec v v + (vecMulVec (q.img s ξ) v
        - vecMulVec (q.img s ξ) v * s.2.1 - vecMulVec (q.img s ξ) v * vecMulVec v v) := by mat_abel
    _ = 0 := by rw [show s.2.2 * (1 - s.2.1) = 0 from hc, h1, h2, sub_vmv hu]; simp

section path
variable (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ))

/-- Left direction, right direction, image and shift length at each simulated request. -/
noncomputable def lft (k : ℕ) : ι → ℝ := (q k).left (sim q ξ k)
noncomputable def rgt (k : ℕ) : κ → ℝ := (q k).dir (sim q ξ k) (ξ k).1
noncomputable def img (k : ℕ) : ι → ℝ := (q k).img (sim q ξ k) (ξ k)
noncomputable def len (k : ℕ) : ℝ := (q k).len (sim q ξ k) (ξ k).1

lemma closed_sim (k : ℕ) : Closed (sim q ξ k) := by
  induction k with
  | zero => simp [sim, Closed]
  | succ k ih => exact (q k).closed_draw (valid_sim q ξ k) ih _

lemma sim_eq (k : ℕ) : sim q ξ k =
    (∑ l ∈ Finset.range k, vecMulVec (lft q ξ l) (lft q ξ l),
      ∑ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l),
      ∑ l ∈ Finset.range k, vecMulVec (img q ξ l) (rgt q ξ l)) := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    have h := (q k).draw_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k)
    rw [sim, h]
    simp only [Finset.sum_range_succ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (· + vecMulVec (lft q ξ k) (lft q ξ k)) (congrArg Prod.fst ih)
    · exact congrArg (· + vecMulVec (rgt q ξ k) (rgt q ξ k)) (congrArg (fun s => s.2.1) ih)
    · exact congrArg (· + vecMulVec (img q ξ k) (rgt q ξ k)) (congrArg (fun s => s.2.2) ih)

lemma sim_A (k : ℕ) : (sim q ξ k).1 =
    ∑ l ∈ Finset.range k, vecMulVec (lft q ξ l) (lft q ξ l) := congrArg Prod.fst (sim_eq q ξ k)

lemma sim_C (k : ℕ) : (sim q ξ k).2.1 =
    ∑ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l) :=
  congrArg (fun s => s.2.1) (sim_eq q ξ k)

lemma sim_K (k : ℕ) : (sim q ξ k).2.2 =
    ∑ l ∈ Finset.range k, vecMulVec (img q ξ l) (rgt q ξ l) :=
  congrArg (fun s => s.2.2) (sim_eq q ξ k)

lemma lft_unit (k : ℕ) : Unit0 (lft q ξ k) := (q k).left_unit _
lemma rgt_unit (k : ℕ) : Unit0 (rgt q ξ k) := (q k).dir_unit _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma orthogonal_of_new {κ : Type*} [Fintype κ] {v : ℕ → κ → ℝ} {k : ℕ}
    (h : (∑ l ∈ Finset.range k, vecMulVec (v l) (v l)) *ᵥ v k = 0) {l : ℕ} (hl : l < k) :
    v l ⬝ᵥ v k = 0 := by
  have h1 : v k ⬝ᵥ ((∑ l ∈ Finset.range k, vecMulVec (v l) (v l)) *ᵥ v k) =
      ∑ l ∈ Finset.range k, (v l ⬝ᵥ v k) ^ 2 := by
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm (v k)]
    ring
  rw [h, dotProduct_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (v l ⬝ᵥ v k)).1 h1.symm l
    (Finset.mem_range.2 hl)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

lemma lft_orthogonal {k l : ℕ} (h : l ≠ k) : lft q ξ l ⬝ᵥ lft q ξ k = 0 := by
  have H : ∀ {l k : ℕ}, l < k → lft q ξ l ⬝ᵥ lft q ξ k = 0 := by
    intro l k hl
    refine orthogonal_of_new ?_ hl
    have := (q k).left_new (valid_sim q ξ k)
    rw [← sim_A]
    exact this
  rcases lt_or_gt_of_ne h with h | h
  · exact H h
  · rw [dotProduct_comm]; exact H h

lemma rgt_orthogonal {k l : ℕ} (h : l ≠ k) : rgt q ξ l ⬝ᵥ rgt q ξ k = 0 := by
  have H : ∀ {l k : ℕ}, l < k → rgt q ξ l ⬝ᵥ rgt q ξ k = 0 := by
    intro l k hl
    refine orthogonal_of_new ?_ hl
    have := (q k).dir_new (valid_sim q ξ k) (ξ k).1
    rw [← sim_C]
    exact this
  rcases lt_or_gt_of_ne h with h | h
  · exact H h
  · rw [dotProduct_comm]; exact H h

/-- Each answer is an orthogonal shift plus a fresh Gaussian column, up to the projection
onto the left directions known so far. -/
theorem img_eq (k : ℕ) : img q ξ k = (rgt q ξ k ⬝ᵥ rgt q ξ k) •
    (len q ξ k • lft q ξ k + ((ξ k).2 -
      ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) • lft q ξ l)) := by
  have h := (q k).img_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k)
  rw [img, h]
  congr 2
  rw [sub_mulVec, one_mulVec]
  congr 1
  have h2 : (sim q ξ k).1 + vecMulVec ((q k).left (sim q ξ k)) ((q k).left (sim q ξ k)) =
      ∑ l ∈ Finset.range (k + 1), vecMulVec (lft q ξ l) (lft q ξ l) := by
    rw [Finset.sum_range_succ, lft]
    rw [sim_A]
  rw [h2, sum_mulVec]
  exact Finset.sum_congr rfl fun l _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]

end path

end Access.Exposure

#print axioms Access.Exposure.sim_eq
#print axioms Access.Exposure.img_eq
