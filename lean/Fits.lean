import Witness
import Blowup

/-! Laws that can be fitted with full knowledge of the sample, and the step from a small chance of a
fit to near certainty by Gaussian concentration. -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal Topology

namespace Access

open Exposure

/-- Some frame fits the law `ν` to the sample `X` with error below `ε`. -/
def FitsWithin {n d r : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (ν : Measure (Fin r → ℝ)) (ε : ℝ) : Prop :=
  ∃ Q : Matrix (Fin d) (Fin r) ℝ, Qᵀ * Q = 1 ∧ W2 (rowLaw (X * Q)) ν < ENNReal.ofReal ε

/-- The region `U_r(u)` of the paper along given dimensions: the laws that can be fitted to every
fixed accuracy, with probability tending to one, by frames without any restriction. -/
def free (r : ℕ) (n d : ℕ → ℕ) : Set (Measure (Fin r → ℝ)) :=
  {ν | IsProbabilityMeasure ν ∧ ∀ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
    {X | ¬FitsWithin X ν ε}) atTop (𝓝 0)}

/-- Multiplying a row by a frame does not increase its length. -/
lemma row_contract {d r : ℕ} {Q : Matrix (Fin d) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (v : Fin d → ℝ) :
    (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) ≤ v ⬝ᵥ v := by
  have h1 : (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) = v ⬝ᵥ (Q *ᵥ (v ᵥ* Q)) := (dotProduct_mulVec _ _ _).symm
  have h2 : (Q *ᵥ (v ᵥ* Q)) ⬝ᵥ (Q *ᵥ (v ᵥ* Q)) = (v ᵥ* Q) ⬝ᵥ (v ᵥ* Q) := by
    rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]
  have h3 := dot_nonneg' (v - Q *ᵥ (v ᵥ* Q))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, ← h1,
    dotProduct_comm (Q *ᵥ (v ᵥ* Q)) v, ← h1] at h3
  linarith

/-- A frame that fits one sample fits every nearby sample. -/
lemma FitsWithin.near {n d r : ℕ} (hn : 0 < n) {X Y : Matrix (Fin n) (Fin d) ℝ} {ν : Measure (Fin r → ℝ)}
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (h : FitsWithin Y ν ε)
    (hXY : ∑ i, (X i - Y i) ⬝ᵥ (X i - Y i) ≤ η ^ 2 * n) : FitsWithin X ν (ε + η) := by
  obtain ⟨Q, hQ, h1⟩ := h
  refine ⟨Q, hQ, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2 : W2 (rowLaw (X * Q)) (rowLaw (Y * Q)) ≤ ENNReal.ofReal η := by
    refine (W2_rowLaw (X * Q) (Y * Q) hn).trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.sqrt_le_iff.2 ⟨hη, ?_⟩
    have h3 : ∀ i, ((X * Q) i - (Y * Q) i) ⬝ᵥ ((X * Q) i - (Y * Q) i) ≤
        (X i - Y i) ⬝ᵥ (X i - Y i) := fun i => by
      have h4 : (X * Q) i - (Y * Q) i = (X i - Y i) ᵥ* Q := by
        rw [sub_vecMul]; rfl
      rw [h4]
      exact row_contract hQ _
    calc _ ≤ (n : ℝ)⁻¹ * (η ^ 2 * n) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => h3 i).trans hXY) (by positivity)
      _ = _ := by field_simp
  have := rowLaw_prob hn (Y * Q)
  refine (W2_triangle _ (rowLaw (Y * Q)) _).trans_lt ?_
  rw [add_comm ε, ENNReal.ofReal_add hη hε.le]
  exact ENNReal.add_lt_add_of_le_of_lt (h2.trans_lt ENNReal.ofReal_lt_top).ne h2 h1

section split
variable {n d r : ℕ}

/-- The first `d` columns and the remaining `r` columns. -/
def split (X : Fin n → Fin (d + r) → ℝ) : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ) :=
  (fun i j => X i (Fin.castAdd r j), fun i j => X i (Fin.natAdd d j))

/-- Two blocks of columns side by side. -/
def join (x : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ)) : Fin n → Fin (d + r) → ℝ :=
  fun i => Fin.append (x.1 i) (x.2 i)

lemma split_join (x : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ)) : split (join x) = x := by
  refine Prod.ext ?_ ?_
  · funext i j; simp [split, join]
  · funext i j; simp [split, join]

lemma measurable_split : Measurable (split : (Fin n → Fin (d + r) → ℝ) → _) := by
  unfold split; fun_prop

lemma measurable_join : Measurable
    (join : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ) → Fin n → Fin (d + r) → ℝ) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [join, Fin.append_left]; fun_prop
  · simp only [join, Fin.append_right]; fun_prop

lemma dot_append (x : Fin d → ℝ) (y : Fin r → ℝ) (a : Fin (d + r) → ℝ) :
    Fin.append x y ⬝ᵥ a =
      x ⬝ᵥ (fun j => a (Fin.castAdd r j)) + y ⬝ᵥ (fun j => a (Fin.natAdd d j)) := by
  simp [dotProduct, Fin.sum_univ_add]

/-- Independent Gaussian blocks form a Gaussian matrix. -/
lemma join_law : ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))).map join =
    gm (Fin n) (Fin (d + r)) := by
  have : IsProbabilityMeasure (((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))).map join) :=
    Measure.isProbabilityMeasure_map measurable_join.aemeasurable
  refine ext_char fun a => ?_
  rw [integral_map measurable_join.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h1 : ∀ x : (Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ),
      Complex.exp ((∑ i, join x i ⬝ᵥ a i : ℝ) * Complex.I) =
      Complex.exp ((∑ i, x.1 i ⬝ᵥ (fun j => a i (Fin.castAdd r j)) : ℝ) * Complex.I) *
        Complex.exp ((∑ i, x.2 i ⬝ᵥ (fun j => a i (Fin.natAdd d j)) : ℝ) * Complex.I) := by
    intro x
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    simp only [join, dot_append]
  simp_rw [h1]
  rw [integral_prod_mul (fun X : Fin n → Fin d → ℝ =>
      Complex.exp ((∑ i, X i ⬝ᵥ (fun j => a i (Fin.castAdd r j)) : ℝ) * Complex.I))
    (fun H : Fin n → Fin r → ℝ =>
      Complex.exp ((∑ i, H i ⬝ᵥ (fun j => a i (Fin.natAdd d j)) : ℝ) * Complex.I)),
    char_gm, char_gm, ← Complex.exp_add]
  congr 1
  have h2 : ∑ i, a i ⬝ᵥ a i =
      ∑ i, (fun j => a i (Fin.castAdd r j)) ⬝ᵥ (fun j => a i (Fin.castAdd r j)) +
      ∑ i, (fun j => a i (Fin.natAdd d j)) ⬝ᵥ (fun j => a i (Fin.natAdd d j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [dotProduct, Fin.sum_univ_add]
  rw [h2]
  push_cast
  ring

/-- The two blocks of a Gaussian matrix are independent. -/
lemma split_law (A : Set ((Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ))) (hA : MeasurableSet A) :
    gmat (Fin n) (Fin (d + r)) (split ⁻¹' A) =
      ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))) A := by
  have h1 : gm (Fin n) (Fin (d + r)) (split ⁻¹' A) =
      ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))) A := by
    rw [← join_law, Measure.map_apply measurable_join (measurable_split hA)]
    congr 1
    ext x
    simp only [Set.mem_preimage, split_join]
  exact h1

/-- The frame made of a unit vector in the first block and the coordinate vectors of the second. -/
def frame (r : ℕ) (q : Fin d → ℝ) : Matrix (Fin (d + r)) (Fin (r + 1)) ℝ := fun j c =>
  (vecCons (Fin.append q 0) fun m => Fin.append 0 (Pi.single m 1) :
    Fin (r + 1) → Fin (d + r) → ℝ) c j

lemma frame_mul (X : Matrix (Fin n) (Fin (d + r)) ℝ) (q : Fin d → ℝ) (i : Fin n) :
    (X * frame r q) i = vecCons ((split X).1 i ⬝ᵥ q) ((split X).2 i) := by
  funext c
  have h1 : (X * frame r q) i c = (vecCons (Fin.append q 0) fun m => Fin.append 0 (Pi.single m 1) :
      Fin (r + 1) → Fin (d + r) → ℝ) c ⬝ᵥ X i := by
    rw [Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1]
  refine Fin.cases ?_ (fun m => ?_) c
  · simp only [cons_val_zero]
    rw [dot_append, zero_dotProduct, add_zero, dotProduct_comm]
    rfl
  · simp only [cons_val_succ]
    rw [dot_append, zero_dotProduct, zero_add, single_one_dotProduct]
    rfl

lemma frame_orth {q : Fin d → ℝ} (hq : q ⬝ᵥ q = 1) :
    (frame r q)ᵀ * frame r q = 1 := by
  ext a b
  have h1 : ((frame r q)ᵀ * frame r q) a b =
      (vecCons (Fin.append q 0) fun m => Fin.append 0 (Pi.single m 1) :
        Fin (r + 1) → Fin (d + r) → ℝ) a ⬝ᵥ
      (vecCons (Fin.append q 0) fun m => Fin.append 0 (Pi.single m 1) :
        Fin (r + 1) → Fin (d + r) → ℝ) b := rfl
  rw [h1]
  refine Fin.cases ?_ (fun m => ?_) a
  · refine Fin.cases ?_ (fun m' => ?_) b
    · simp only [cons_val_zero]
      rw [dot_append, zero_dotProduct, add_zero, Matrix.one_apply_eq, ← hq]
      simp only [Fin.append_left]
    · simp only [cons_val_zero, cons_val_succ]
      rw [dot_append, zero_dotProduct, add_zero, Matrix.one_apply_ne (Fin.succ_ne_zero m').symm]
      simp [dotProduct]
  · refine Fin.cases ?_ (fun m' => ?_) b
    · simp only [cons_val_zero, cons_val_succ]
      rw [dot_append, zero_dotProduct, zero_add, Matrix.one_apply_ne (Fin.succ_ne_zero m)]
      simp [dotProduct]
    · simp only [cons_val_succ]
      rw [dot_append, zero_dotProduct, zero_add, single_one_dotProduct]
      simp only [Fin.append_right, Matrix.one_apply, Fin.succ_inj, Pi.single_apply]

/-- **From a small chance to near certainty.** If the pairs of blocks in `A` have a good fit in some
direction of the first block, then samples without a slightly worse fit are rare. -/
theorem fits_prob (hn : 0 < n) {A : Set ((Fin n → Fin d → ℝ) × (Fin n → Fin r → ℝ))}
    (hA : MeasurableSet A) {ν : Measure (Fin (r + 1) → ℝ)} {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η)
    (h : ∀ x ∈ A, ∃ w : Fin n → ℝ, 0 < comb w x.1 ⬝ᵥ comb w x.1 ∧
      W2 (rowLaw (fitRows w x.1 x.2)) ν < ENNReal.ofReal ε) :
    ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))) A *
      gmat (Fin n) (Fin (d + r)) {X | ¬FitsWithin X ν (ε + η)} ≤
        ENNReal.ofReal (Real.exp (-(2 * η ^ 2 * n / Real.pi ^ 2))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : ∀ F : ℝ≥0∞, ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin r))) A * F =
      gmat (Fin n) (Fin (d + r)) (split ⁻¹' A) * F := fun F => by rw [split_law A hA]
  have h1 := Blow.blowup_mat (ι := Fin n) (κ := Fin (d + r)) (measurable_split hA)
    (show 0 ≤ η * √n by positivity)
  have h2 : (η * √(n : ℝ)) ^ 2 = η ^ 2 * n := by rw [mul_pow, Real.sq_sqrt hn'.le]
  rw [h2, ← mul_assoc] at h1
  have h6 : {X : Matrix (Fin n) (Fin (d + r)) ℝ | ¬FitsWithin X ν (ε + η)} ⊆
      {X | ∀ Y ∈ split ⁻¹' A, η ^ 2 * n ≤ ∑ i, (X i - Y i) ⬝ᵥ (X i - Y i)} := by
    intro X hX Y' hY
    by_contra h3
    let Y : Matrix (Fin n) (Fin (d + r)) ℝ := Y'
    refine hX (FitsWithin.near (Y := Y) hn hε hη ?_ (not_le.1 h3).le)
    obtain ⟨w, hw, h4⟩ := h _ hY
    refine ⟨frame r (unitize (comb w (split Y).1)), frame_orth (unitize_unit hw), ?_⟩
    have h5 : Y * frame r (unitize (comb w (split Y).1)) = fitRows w (split Y).1 (split Y).2 :=
      funext fun i => frame_mul Y _ i
    rw [h5]
    exact h4
  rw [h0]
  exact le_trans (mul_le_mul_right (measure_mono h6) _) h1

end split

end Access

#print axioms Access.fits_prob
