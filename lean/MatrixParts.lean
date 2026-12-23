import MatrixPrice
import Gauge
import Mathlib.Analysis.Matrix.Order

-- Copied from the empty-bands companion, commit 454d7fe, lean/MatrixParts.lean.

/-! Integrals of the trace pairing against a matrix path: comparison, integration by parts, and
functions that decrease in matrix order. -/

noncomputable section
open MeasureTheory Set Filter Topology Matrix
namespace Band

variable {r : ℕ}

/-! ### The trace pairing -/

lemma tracePair_sub_left (A B C : Matrix (Fin r) (Fin r) ℝ) :
    tracePair (A - B) C = tracePair A C - tracePair B C := by
  simp only [tracePair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma tracePair_add_left (A B C : Matrix (Fin r) (Fin r) ℝ) :
    tracePair (A + B) C = tracePair A C + tracePair B C := by
  simp only [tracePair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma tracePair_sub_right (A B C : Matrix (Fin r) (Fin r) ℝ) :
    tracePair A (B - C) = tracePair A B - tracePair A C := by
  simp only [tracePair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma tracePair_add_right (A B C : Matrix (Fin r) (Fin r) ℝ) :
    tracePair A (B + C) = tracePair A B + tracePair A C := by
  simp only [tracePair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma tracePair_smul_left (c : ℝ) (A B : Matrix (Fin r) (Fin r) ℝ) :
    tracePair (c • A) B = c * tracePair A B := by
  simp only [tracePair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma tracePair_smul_right (c : ℝ) (A B : Matrix (Fin r) (Fin r) ℝ) :
    tracePair A (c • B) = c * tracePair A B := by
  simp only [tracePair, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma tracePair_comm (A B : Matrix (Fin r) (Fin r) ℝ) : tracePair A B = tracePair B A := by
  simp only [tracePair, mul_comm]

lemma tracePair_zero_left (B : Matrix (Fin r) (Fin r) ℝ) : tracePair 0 B = 0 := by simp [tracePair]

lemma tracePair_zero_right (A : Matrix (Fin r) (Fin r) ℝ) : tracePair A 0 = 0 := by simp [tracePair]

lemma tracePair_one_left (B : Matrix (Fin r) (Fin r) ℝ) : tracePair 1 B = B.trace := by
  simp [tracePair, Matrix.one_apply, Matrix.trace]

/-- The pairing of two positive semidefinite matrices is nonnegative. -/
lemma tracePair_nonneg {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ tracePair A B := by
  have h : tracePair A B = (fun _ => 1) ⬝ᵥ (A ⊙ B) *ᵥ fun _ => 1 := by
    simp [tracePair, dotProduct, mulVec]
  rw [h]
  exact form_nonneg (hA.hadamard hB) _

lemma tracePair_mono_left {A B C : Matrix (Fin r) (Fin r) ℝ} (h : (B - A).PosSemidef)
    (hC : C.PosSemidef) : tracePair A C ≤ tracePair B C := by
  have h1 := tracePair_nonneg h hC
  rw [tracePair_sub_left] at h1
  linarith

/-! ### Functions that can be integrated -/

lemma Gentle.of_entries {g : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hb : ∀ i j, ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, |g t i j| ≤ C)
    (hc : ∀ i j, {t | ¬ ContinuousAt (fun t => g t i j) t}.Countable) : Gentle g := by
  choose C hC using hb
  refine ⟨⟨∑ i, ∑ j, |C i j|, fun t ht i j => ?_⟩, hc⟩
  refine ((hC i j t ht).trans (le_abs_self _)).trans ?_
  refine (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma Gentle.of_cont {g : ℝ → Matrix (Fin r) (Fin r) ℝ} (hg : Continuous g) : Gentle g := by
  have h : ∀ i j, Continuous fun t => g t i j := fun i j => hg.matrix_elem i j
  refine Gentle.of_entries (fun i j => ?_) fun i j => ?_
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (h i j).continuousOn
    exact ⟨C, hC⟩
  · have : {t | ¬ ContinuousAt (fun t => g t i j) t} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun t ht => ht (h i j).continuousAt
    rw [this]; exact countable_empty

/-- Positive semidefinite matrices that decrease can be integrated. -/
lemma Gentle.of_anti {g : ℝ → Matrix (Fin r) (Fin r) ℝ} (h0 : ∀ t, (g t).PosSemidef)
    (h : ∀ s t, s ≤ t → (g s - g t).PosSemidef) : Gentle g := by
  have ha : ∀ a : Fin r → ℝ, Antitone fun t => a ⬝ᵥ g t *ᵥ a := fun a s t hst => by
    have h1 := form_nonneg (h s t hst) a
    rw [form_sub] at h1
    exact sub_nonneg.1 h1
  have he : ∀ i j t, g t i j = _ := fun i j t => entry_of_forms (h0 t) i j
  refine Gentle.of_entries (fun i j => ⟨((Pi.single i 1 + Pi.single j 1) ⬝ᵥ g 0 *ᵥ
      (Pi.single i 1 + Pi.single j 1) + Pi.single i 1 ⬝ᵥ g 0 *ᵥ Pi.single i 1 +
      Pi.single j 1 ⬝ᵥ g 0 *ᵥ Pi.single j 1) / 2, fun t ht => ?_⟩) fun i j => ?_
  · rw [he i j t]
    have h1 := ha (Pi.single i 1 + Pi.single j 1) ht.1
    have h2 := ha (Pi.single i 1) ht.1
    have h3 := ha (Pi.single j 1) ht.1
    have p1 := form_nonneg (h0 t) (Pi.single i 1 + Pi.single j 1)
    have p2 := form_nonneg (h0 t) (Pi.single i 1)
    have p3 := form_nonneg (h0 t) (Pi.single j 1)
    simp only at h1 h2 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (((ha (Pi.single i 1 + Pi.single j 1)).countable_not_continuousAt.union
      (ha (Pi.single i 1)).countable_not_continuousAt).union
      (ha (Pi.single j 1)).countable_not_continuousAt).mono fun t ht => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    refine ht ?_
    have h1 := ((hn.1.1.sub hn.1.2).sub hn.2).div_const 2
    exact h1.congr (Eventually.of_forall fun s => (he i j s).symm)

/-! ### Comparison and integration by parts -/

lemma cell_mem {N l : ℕ} (hl : l ∈ Finset.range (N + 1)) :
    (l : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 := by
  have h : (l : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (Finset.mem_range.1 hl).le
  exact ⟨by positivity, (div_le_one (by positivity)).2 h⟩

lemma cell_le (N l : ℕ) : (l : ℝ) / ((N : ℝ) + 1) ≤ ((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) :=
  div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)

/-- The integral is monotone in matrix order. -/
lemma MatrixPath.integral_mono (A : MatrixPath r) {g h : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hg : Gentle g) (hh : Gentle h) (hgh : ∀ t ∈ Icc (0 : ℝ) 1, (h t - g t).PosSemidef) :
    A.integral g ≤ A.integral h := by
  refine le_of_tendsto_of_tendsto' (A.integral_tendsto hg le_rfl zero_le_one)
    (A.integral_tendsto hh le_rfl zero_le_one) fun N => Finset.sum_le_sum fun l hl => ?_
  refine tracePair_mono_left (hgh _ ?_) (A.mono _ _ (cell_le N l))
  rw [add_zero]; exact cell_mem hl

lemma cells_sum (N : ℕ) (f : ℝ → ℝ) : ∑ l ∈ Finset.range (N + 1),
    (f (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - f ((l : ℝ) / ((N : ℝ) + 1))) = f 1 - f 0 := by
  rw [Finset.sum_range_sub (fun l : ℕ => f ((l : ℝ) / ((N : ℝ) + 1)))]
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp [hN]

/-- A multiple of the identity adds a multiple of the trace of the total increment. -/
lemma MatrixPath.integral_shift (A : MatrixPath r) {g : ℝ → Matrix (Fin r) (Fin r) ℝ}
    (hg : Continuous g) (w : ℝ) : A.integral (fun t => g t + w • 1) =
      A.integral g + w * (A.val 1 - A.val 0).trace := by
  have h1 := A.integral_tendsto (Gentle.of_cont (hg.add continuous_const)) (θ := 0) le_rfl
    zero_le_one (g := fun t => g t + w • 1)
  have h2 := (A.integral_tendsto (Gentle.of_cont hg) (θ := 0) le_rfl zero_le_one).add_const
    (w * (A.val 1 - A.val 0).trace)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  simp only [tracePair_add_left, tracePair_smul_left, tracePair_one_left, Finset.sum_add_distrib,
    ← Finset.mul_sum, Matrix.trace_sub]
  rw [cells_sum N fun t => (A.val t).trace]

/-- **Integration by parts**, as in the proof of the theorem. -/
theorem PathSchedule.budget_parts (S : PathSchedule r) (K : PathPrice r) :
    S.budget K = tracePair (K.val 0) 1 + K.integral fun t => 1 - S.val t := by
  have h1 := S.integral_tendsto (Gentle.of_cont K.cont) (θ := 1) zero_le_one le_rfl
  have h2 := (K.integral_tendsto (Gentle.of_cont (continuous_const.sub S.cont))
    (g := fun t => 1 - S.val t) (θ := 0) le_rfl zero_le_one).const_add (tracePair (K.val 0) 1)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  have h3 := cells_sum N fun t => tracePair (1 - S.val t) (K.val t)
  simp only [S.one, S.zero, sub_self, sub_zero, tracePair_zero_left, zero_sub] at h3
  rw [tracePair_comm (K.val 0)]
  have h4 : ∀ l : ℕ, tracePair (K.val (((l : ℝ) + 1) / ((N : ℝ) + 1)))
      (S.val (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - S.val ((l : ℝ) / ((N : ℝ) + 1))) =
      tracePair (1 - S.val (((l : ℝ) + 0) / ((N : ℝ) + 1)))
        (K.val (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - K.val ((l : ℝ) / ((N : ℝ) + 1))) -
      (tracePair (1 - S.val (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)))
          (K.val (((l + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))) -
        tracePair (1 - S.val ((l : ℝ) / ((N : ℝ) + 1))) (K.val ((l : ℝ) / ((N : ℝ) + 1)))) := by
    intro l
    rw [tracePair_comm (K.val _), add_zero]
    simp only [tracePair_sub_left, tracePair_sub_right, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_sub_distrib, h3]
  ring

end Band

#print axioms Band.PathSchedule.budget_parts
