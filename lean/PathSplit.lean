import PathRealize
import Mathlib.Analysis.LocallyConvex.Separation

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathSplit.lean.

/-! The second moments of the total and of the errors at finitely many dates, over all laws of rows
with independent steps and a given output law. They form a convex set, so either some law of rows
satisfies given bounds up to a small error, or positive semidefinite weights separate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal Pointwise
namespace Band

variable {r : ℕ}

/-- The laws of rows with independent steps and output law `ν`. -/
def rowLaws (n : ℕ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (u : ℝ) (ν : Measure (Fin r → ℝ)) :
    Set (Measure (Access.Rows r n)) :=
  {ρ | IsProbabilityMeasure ρ ∧ MemLp (fun x => x) 2 ρ ∧ FreshSteps T ρ ∧
    ρ.map (Access.out u) = ν}

/-- The displacement, and then what is left of it after each date. -/
def remains {n : ℕ} : ℕ → Access.Rows r n → Fin r → ℝ
  | 0, x => Access.disp x
  | i + 1, x => ∑ j : Fin n, if i < j.1 then x.2 j else 0

lemma remains_cont {n : ℕ} (i : ℕ) : Continuous (remains i : Access.Rows r n → Fin r → ℝ) := by
  cases i with
  | zero => change Continuous Access.disp; unfold Access.disp; fun_prop
  | succ i =>
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs <;> fun_prop

lemma remains_memLp {n : ℕ} {ρ : Measure (Access.Rows r n)} (h : MemLp (fun x => x) 2 ρ) (i : ℕ) :
    MemLp (remains i : Access.Rows r n → Fin r → ℝ) 2 ρ := by
  cases i with
  | zero =>
    have h1 : MemLp (fun x : Access.Rows r n => ∑ j, x.2 j) 2 ρ :=
      memLp_finsetSum _ fun j _ => Access.memLp_mark h j
    exact h1
  | succ i =>
    refine memLp_finsetSum _ fun j _ => ?_
    split_ifs
    · exact Access.memLp_mark h j
    · exact MemLp.zero

/-- The second moments, as a point of a finite dimensional space. -/
def moments (n k : ℕ) (ρ : Measure (Access.Rows r n)) : Fin k → Fin r → Fin r → ℝ :=
  fun i => secondMoment ρ (remains i.1)

lemma moments_mix {n k : ℕ} {ρ σ : Measure (Access.Rows r n)} (h : MemLp (fun x => x) 2 ρ)
    (h' : MemLp (fun x => x) 2 σ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    moments n k (ENNReal.ofReal a • ρ + ENNReal.ofReal b • σ) =
      a • moments n k ρ + b • moments n k σ := by
  have hi : ∀ {τ : Measure (Access.Rows r n)}, MemLp (fun x => x) 2 τ → ∀ (l : ℕ) (i j : Fin r),
      Integrable (fun x => remains l x i * remains l x j) τ := fun hτ l i j =>
    ((memLp_pi_iff.1 (remains_memLp hτ l)) i).integrable_mul
      ((memLp_pi_iff.1 (remains_memLp hτ l)) j)
  funext l i j
  change ∫ x, remains l.1 x i * remains l.1 x j ∂_ = a * ∫ x, remains l.1 x i * remains l.1 x j ∂ρ +
    b * ∫ x, remains l.1 x i * remains l.1 x j ∂σ
  rw [integral_add_measure ((hi h l i j).smul_measure ENNReal.ofReal_ne_top)
    ((hi h' l i j).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul,
    smul_eq_mul]

/-- **The second moments form a convex set.** -/
lemma moments_convex (n k : ℕ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (u : ℝ)
    (ν : Measure (Fin r → ℝ)) : Convex ℝ (moments n k '' rowLaws n T u ν) := by
  rintro _ ⟨ρ, ⟨p1, m1, s1, o1⟩, rfl⟩ _ ⟨σ, ⟨p2, m2, s2, o2⟩, rfl⟩ a b ha hb hab
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have ho : Measurable (Access.out u : Access.Rows r n → Fin r → ℝ) := by
    unfold Access.out Access.incr Access.disp; fun_prop
  refine ⟨ENNReal.ofReal a • ρ + ENNReal.ofReal b • σ, ⟨⟨?_⟩, ?_, s1.mix s2 _ _, ?_⟩,
    moments_mix m1 m2 ha hb⟩
  · simp [hab']
  · refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (integrable_add_measure.2 ⟨?_, ?_⟩)
    · exact (m1.integrable_norm_pow two_ne_zero).smul_measure ENNReal.ofReal_ne_top
    · exact (m2.integrable_norm_pow two_ne_zero).smul_measure ENNReal.ofReal_ne_top
  · rw [Measure.map_add _ _ ho, Measure.map_smul, Measure.map_smul, o1, o2, ← add_smul, hab',
      one_smul]

/-- Entries at most `δ` bound the form. -/
lemma form_small {E : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ} (hE : ∀ i j, |E i j| ≤ δ)
    (a : Fin r → ℝ) : |a ⬝ᵥ E *ᵥ a| ≤ δ * (r * (a ⬝ᵥ a)) := by
  have h1 : |a ⬝ᵥ E *ᵥ a| ≤ ∑ i, ∑ j, δ * (|a i| * |a j|) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul, abs_mul]
    calc |a i| * (|E i j| * |a j|) = |E i j| * (|a i| * |a j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hE i j) (by positivity)
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hE ⟨0, hr⟩ ⟨0, hr⟩)
  simp only [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  rw [← Finset.sum_mul, ← pow_two]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |a i|)).trans (le_of_eq ?_)
  simp [dotProduct, pow_two]

/-- **Either rows with the bounds up to `δ` exist, or weights separate.** -/
theorem rows_or_weights {n k : ℕ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} {u : ℝ}
    {ν : Measure (Fin r → ℝ)} (C : Fin k → Matrix (Fin r) (Fin r) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∃ ρ ∈ rowLaws n T u ν, ∀ (i : Fin k) (a : Fin r → ℝ),
      ∫ x, (a ⬝ᵥ remains i.1 x) ^ 2 ∂ρ ≤ a ⬝ᵥ C i *ᵥ a + δ * (a ⬝ᵥ a)) ∨
    ∃ (B : Fin k → Matrix (Fin r) (Fin r) ℝ) (α : ℝ), (∀ i, (B i).PosSemidef) ∧
      ((∀ i, (C i)ᵀ = C i) → ∑ i, tracePair (B i) (C i) < α) ∧
      ∀ ρ ∈ rowLaws n T u ν, α ≤ ∑ i, tracePair (B i) (secondMoment ρ (remains i.1)) := by
  let c : Fin k → Fin r → Fin r → ℝ := fun i => C i
  let η : ℝ := δ / (r + 1)
  have hη : 0 < η := by positivity
  let N : Set (Fin k → Fin r → Fin r → ℝ) := {Z | ∀ i, (Matrix.of (Z i)).PosSemidef}
  let O : Set (Fin k → Fin r → Fin r → ℝ) := Metric.ball c η - N
  have hN : Convex ℝ N := fun Y hY Z hZ a b ha hb _ i =>
    ((hY i).smul ha).add ((hZ i).smul hb)
  have hO : IsOpen O := Metric.isOpen_ball.sub_right
  have hOc : Convex ℝ O := (convex_ball c η).sub hN
  by_cases hd : Disjoint O (moments n k '' rowLaws n T u ν)
  · right
    obtain ⟨f, α, h1, h2⟩ := geometric_hahn_banach_open hOc hO (moments_convex n k T u ν) hd
    let A : Fin k → Matrix (Fin r) (Fin r) ℝ := fun i => Matrix.of fun a b =>
      f (Pi.single i (Pi.single a (Pi.single b 1)))
    have hf : ∀ Y, f Y = ∑ i, tracePair (A i) (Matrix.of (Y i)) := fun Y => by
      have e : Y = ∑ i, ∑ a, ∑ b, Y i a b •
          (Pi.single i (Pi.single a (Pi.single b (1 : ℝ))) : Fin k → Fin r → Fin r → ℝ) := by
        funext i a b
        simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, ite_apply]
      conv_lhs => rw [e]
      simp only [map_sum, map_smul, smul_eq_mul, tracePair, A, Matrix.of_apply, mul_comm]
    let B : Fin k → Matrix (Fin r) (Fin r) ℝ := fun i => (1 / 2 : ℝ) • (A i + (A i)ᵀ)
    have hsym : ∀ i (M : Matrix (Fin r) (Fin r) ℝ), Mᵀ = M →
        tracePair (B i) M = tracePair (A i) M := fun i M hM => by
      have h3 : tracePair (A i)ᵀ M = tracePair (A i) M := by
        simp only [tracePair, transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h4 : M b a = M a b := congrFun (congrFun hM a) b
        rw [h4]
      rw [tracePair_smul_left, tracePair_add_left, h3]; ring
    have hc : c ∈ O := ⟨c, Metric.mem_ball_self hη, 0, fun i => PosSemidef.zero, sub_zero c⟩
    have hneg : ∀ Z ∈ N, 0 ≤ f Z := fun Z hZ => by
      by_contra hlt
      have hlt := not_le.1 hlt
      -- moving far along the cone would exceed the bound
      obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ α ≤ f c - t * f Z := by
        refine ⟨max 0 ((α - f c) / (-f Z)), le_max_left _ _, ?_⟩
        have h3 := mul_le_mul_of_nonneg_right (le_max_right 0 ((α - f c) / (-f Z)))
          (neg_pos.2 hlt).le
        rw [div_mul_cancel₀ _ (neg_pos.2 hlt).ne'] at h3
        linarith
      have h3 : c - t • Z ∈ O := ⟨c, Metric.mem_ball_self hη, t • Z, fun i => (hZ i).smul ht0, rfl⟩
      have h4 := h1 _ h3
      rw [map_sub, map_smul, smul_eq_mul] at h4
      linarith
    refine ⟨B, α, fun i => ?_, fun hC => ?_, fun ρ hρ => ?_⟩
    · refine Access.Gauge.psd_of_form ?_ fun a => ?_
      · simp only [B, transpose_smul, transpose_add, transpose_transpose, add_comm]
      · have h3 := hneg (Pi.single i fun x y => a x * a y) fun j => by
          by_cases hj : j = i
          · subst hj
            rw [Pi.single_eq_same]
            have h4 := posSemidef_vecMulVec_self_star a
            simpa [vecMulVec, Matrix.of] using h4
          · rw [Pi.single_eq_of_ne hj]; exact PosSemidef.zero
        rw [hf, Finset.sum_eq_single i (fun j _ hj => by
          rw [Pi.single_eq_of_ne hj]; exact tracePair_zero_right _) (by simp),
          Pi.single_eq_same, ← hsym i _ (by ext x y; simp [mul_comm])] at h3
        refine h3.trans_eq ?_
        simp only [tracePair, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · have h3 := h1 c hc
      rw [hf] at h3
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) h3
      rw [hsym i _ (hC i)]; rfl
    · have h3 := h2 _ ⟨ρ, hρ, rfl⟩
      rw [hf] at h3
      refine h3.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [hsym i _ (secondMoment_symm _)]; rfl
  · left
    obtain ⟨_, ⟨Y, hY, Z, hZ, rfl⟩, ρ, hρ, he⟩ := not_disjoint_iff.1 hd
    refine ⟨ρ, hρ, fun i a => ?_⟩
    have h3 : ∀ x y, |(Matrix.of (Y i) - C i) x y| ≤ η := fun x y => by
      have h4 := (Metric.mem_ball.1 hY).le
      have h5 := ((dist_pi_le_iff hη.le).1 ((dist_pi_le_iff hη.le).1 ((dist_pi_le_iff hη.le).1 h4 i)
        x)) y
      rwa [Real.dist_eq] at h5
    have h4 := (le_abs_self _).trans (form_small h3 a)
    have h5 := form_nonneg (hZ i) a
    have h6 : secondMoment ρ (remains i.1) = Matrix.of (Y i) - Matrix.of (Z i) :=
      congrFun he i
    rw [← form_secondMoment (remains_memLp hρ.2.1 i.1), h6, form_sub]
    rw [form_sub] at h4
    have h7 : η * (r * (a ⬝ᵥ a)) ≤ δ * (a ⬝ᵥ a) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Access.Exposure.dot_self_nonneg a)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

end Band

#print axioms Band.rows_or_weights
