import MatrixParts

-- Copied from the empty-bands companion, commit 454d7fe, lean/PathMotion.lean.


/-! Gaussian motions along a continuous schedule, the prediction errors of a displacement at every
time, its cost for a price, and the least cost of a law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal
namespace Band

local notation "I" => unitInterval

variable {r : ℕ} {S : PathSchedule r}

/-- A motion with independent centered Gaussian increments of covariance `S t - S s`, an increasing
family of σ-algebras to which it is adapted and of which later increments are independent, and a
uniform seed known at time zero. Continuity of sample paths is not needed. -/
structure PathMotion {Ω : Type*} [m : MeasurableSpace Ω] (S : PathSchedule r)
    (P : Measure Ω) where
  past : ℝ → MeasurableSpace Ω
  path : ℝ → Ω → Fin r → ℝ
  seed : Ω → I
  le : ∀ t, past t ≤ m
  mono : Monotone past
  zero : ∀ ω, path 0 ω = 0
  known : ∀ t ∈ Icc (0 : ℝ) 1, Measurable[past t] (path t)
  fresh : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    Indep (past s) (MeasurableSpace.comap (fun ω => path t ω - path s ω) inferInstance) P
  step : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    P.map (fun ω => path t ω - path s ω) = Access.gauss (S.val t - S.val s)
  seed_known : Measurable[past 0] seed
  seed_law : P.map seed = volume

section
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- The matrix of second moments of a random vector. -/
def secondMoment (P : Measure Ω) (D : Ω → Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => ∫ ω, D ω i * D ω j ∂P

lemma form_secondMoment {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P) (a : Fin r → ℝ) :
    a ⬝ᵥ secondMoment P D *ᵥ a = ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P := by
  have hi : ∀ i j, Integrable (fun ω => D ω i * D ω j) P := fun i j =>
    ((memLp_pi_iff.1 hD) i).integrable_mul ((memLp_pi_iff.1 hD) j)
  have e : ∀ ω, (a ⬝ᵥ D ω) ^ 2 = ∑ i, ∑ j, a i * a j * (D ω i * D ω j) := fun ω => by
    rw [pow_two, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  simp only [dotProduct, mulVec, secondMoment, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

lemma secondMoment_symm (D : Ω → Fin r → ℝ) : (secondMoment P D)ᵀ = secondMoment P D := by
  ext i j; simp only [secondMoment, transpose_apply, Matrix.of_apply, mul_comm]

lemma secondMoment_psd {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P) :
    (secondMoment P D).PosSemidef :=
  Access.Gauge.psd_of_form (secondMoment_symm D) fun a => by
    rw [form_secondMoment hD]; exact integral_nonneg fun _ => sq_nonneg _

/-- Matrices with ordered forms are ordered, when both are symmetric. -/
lemma psd_sub {A B : Matrix (Fin r) (Fin r) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (h : ∀ a, a ⬝ᵥ A *ᵥ a ≤ a ⬝ᵥ B *ᵥ a) : (B - A).PosSemidef :=
  Access.Gauge.psd_of_form (by rw [transpose_sub, hA, hB]) fun a => by
    rw [form_sub]; exact sub_nonneg.2 (h a)

/-- The second moments of the error of the best prediction at time `t`. -/
def PathMotion.miss (M : PathMotion S P) (D : Ω → Fin r → ℝ) (t : ℝ) :
    Matrix (Fin r) (Fin r) ℝ := secondMoment P fun ω => D ω - (P[D | M.past t]) ω

/-- The cost `C` of a displacement for a price. -/
def PathMotion.cost (M : PathMotion S P) (K : PathPrice r) (D : Ω → Fin r → ℝ) : ℝ :=
  tracePair (K.val 0) (secondMoment P D) + K.integral (M.miss D)

/-- Square integrable and known at time one. -/
structure PathMotion.Admits (M : PathMotion S P) (D : Ω → Fin r → ℝ) : Prop where
  known : Measurable[M.past 1] D
  sq : MemLp D 2 P

/-- The displacements that give the output law `ν`. -/
def PathMotion.reach (M : PathMotion S P) (u : ℝ) (ν : Measure (Fin r → ℝ)) :
    Set (Ω → Fin r → ℝ) := {D | M.Admits D ∧ P.map (fun ω => M.path 1 ω + u • D ω) = ν}

/-- The least cost `I(ν)` of a law. It is infinite when no displacement gives the law. -/
def PathMotion.least (M : PathMotion S P) (K : PathPrice r) (u : ℝ) (ν : Measure (Fin r → ℝ)) :
    ℝ≥0∞ := ⨅ D ∈ M.reach u ν, ENNReal.ofReal (M.cost K D)

variable (M : PathMotion S P) {D : Ω → Fin r → ℝ}

lemma PathMotion.Admits.meas {M : PathMotion S P} (h : M.Admits D) : Measurable D :=
  h.known.mono (M.le 1) le_rfl

lemma PathMotion.path_meas {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Measurable (M.path t) :=
  (M.known t ht).mono (M.le t) le_rfl

lemma PathMotion.err_memLp (hD : MemLp D 2 P) (t : ℝ) :
    MemLp (fun ω => D ω - (P[D | M.past t]) ω) 2 P := hD.sub (hD.condExp (by norm_num))

lemma PathMotion.miss_form (hD : MemLp D 2 P) (t : ℝ) (a : Fin r → ℝ) :
    a ⬝ᵥ M.miss D t *ᵥ a = ∫ ω, (a ⬝ᵥ (D ω - (P[D | M.past t]) ω)) ^ 2 ∂P :=
  form_secondMoment (M.err_memLp hD t) a

lemma PathMotion.miss_psd (hD : MemLp D 2 P) (t : ℝ) : (M.miss D t).PosSemidef :=
  secondMoment_psd (M.err_memLp hD t)

variable [IsProbabilityMeasure P]

/-- The conditional expectation is the best predictor. -/
lemma PathMotion.miss_le (hD : MemLp D 2 P) {t : ℝ} {G : Ω → Fin r → ℝ} (hG : MemLp G 2 P)
    (hGm : Measurable[M.past t] G) (a : Fin r → ℝ) :
    a ⬝ᵥ M.miss D t *ᵥ a ≤ ∫ ω, (a ⬝ᵥ (D ω - G ω)) ^ 2 ∂P := by
  rw [M.miss_form hD]
  exact Access.delay_of_predictor (M.le t) hD hG hGm.stronglyMeasurable a le_rfl

lemma PathMotion.miss_anti (hD : MemLp D 2 P) {s t : ℝ} (hst : s ≤ t) :
    (M.miss D s - M.miss D t).PosSemidef := by
  refine psd_sub (secondMoment_symm _) (secondMoment_symm _) fun a => ?_
  rw [M.miss_form hD s]
  exact M.miss_le hD (hD.condExp (by norm_num))
    ((stronglyMeasurable_condExp.mono (M.mono hst)).measurable) a

lemma PathMotion.miss_tame (hD : MemLp D 2 P) : Gentle (M.miss D) :=
  Gentle.of_anti (M.miss_psd hD) fun _ _ hst => M.miss_anti hD hst

lemma PathMotion.miss_one (hD : M.Admits D) : M.miss D 1 = 0 := by
  have h : P[D | M.past 1] = D := condExp_of_stronglyMeasurable (M.le 1)
    hD.known.stronglyMeasurable (hD.sq.integrable (by norm_num))
  ext i j
  simp [PathMotion.miss, secondMoment, h]

lemma PathMotion.cost_nonneg (hD : MemLp D 2 P) (K : PathPrice r) : 0 ≤ M.cost K D := by
  refine add_nonneg (tracePair_nonneg (K.pos 0).posSemidef (secondMoment_psd hD)) ?_
  have h0 : K.integral (fun _ => 0) = 0 := by simp [MatrixPath.integral, MatrixPath.entry]
  rw [← h0]
  refine K.integral_mono (Gentle.of_cont continuous_const) (M.miss_tame hD) fun t _ => ?_
  rw [sub_zero]; exact M.miss_psd hD t

/-- **Residual bounds bound the cost by the budget.** If the total is at most the identity and the
error at time `t` is at most what remains of the schedule plus `w`, then the cost is at most the
budget plus `w` times the total increase of the price. -/
theorem PathMotion.cost_le (hD : MemLp D 2 P) (K : PathPrice r) {w : ℝ}
    (h0 : ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ D ω) ^ 2 ∂P ≤ a ⬝ᵥ a)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Fin r → ℝ,
      a ⬝ᵥ M.miss D t *ᵥ a ≤ a ⬝ᵥ (1 - S.val t) *ᵥ a + w * (a ⬝ᵥ a)) :
    M.cost K D ≤ S.budget K + w * (K.val 1 - K.val 0).trace := by
  have hc : Continuous fun t => 1 - S.val t := continuous_const.sub S.cont
  have hs : ∀ t, 0 ≤ t → (S.val t)ᵀ = S.val t := fun t ht => by
    have h2 := (S.mono 0 t ht).isHermitian
    rwa [S.zero, sub_zero, IsHermitian, conjTranspose_eq_transpose_of_trivial] at h2
  have h2 : tracePair (K.val 0) (secondMoment P D) ≤ tracePair (K.val 0) 1 := by
    rw [tracePair_comm, tracePair_comm _ 1]
    refine tracePair_mono_left (psd_sub (secondMoment_symm _) transpose_one fun a => ?_)
      (K.pos 0).posSemidef
    rw [form_secondMoment hD, one_mulVec]; exact h0 a
  have h3 : K.integral (M.miss D) ≤ K.integral fun t => (1 - S.val t) + w • 1 := by
    refine K.integral_mono (M.miss_tame hD) (Gentle.of_cont (hc.add continuous_const))
      fun t ht => psd_sub (secondMoment_symm _) ?_ fun a => (h1 t ht a).trans (le_of_eq ?_)
    · rw [transpose_add, transpose_sub, transpose_smul, transpose_one, hs t ht.1]
    · rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, one_mulVec, smul_eq_mul]
  rw [K.integral_shift hc] at h3
  rw [S.budget_parts K, PathMotion.cost]
  linarith

end

end Band

#print axioms Band.PathMotion.cost_le
