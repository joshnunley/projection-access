import Chrono

/-! Every delayed displacement is a combination of orthonormal functions that become
available in time, with coefficients matched to the Gaussian increments. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

namespace Access

open Exposure

section lp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x a b
  rw [a, b]
  simp [mul_comm]

lemma norm_toLp_sq {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [sq]

lemma sum_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → Lp ℝ 2 P) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, F i =ᵐ[P] f i) :
    (∑ i ∈ s, c i • F i : Lp ℝ 2 P) =ᵐ[P] fun x => ∑ i ∈ s, c i * f i x := by
  have h1 : ∀ᵐ x ∂P, ∀ i ∈ s, (c i • F i : Lp ℝ 2 P) x = c i * f i x := by
    refine (ae_ball_iff s.countable_toSet).2 fun i hi => ?_
    filter_upwards [Lp.coeFn_smul (c i) (F i), h i hi] with x a b
    rw [a, Pi.smul_apply, b, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s fun i => c i • F i, h1] with x a b
  rw [a, Finset.sum_apply]
  exact Finset.sum_congr rfl b

variable {r : ℕ}

lemma memLp_dotProduct {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P) (a : Fin r → ℝ) :
    MemLp (fun p => a ⬝ᵥ D p) 2 P := by
  have h : MemLp (fun p => ∑ i, a i * D p i) 2 P :=
    memLp_finsetSum _ fun i _ => ((memLp_pi_iff.1 hD) i).const_mul (a i)
  exact h

/-- A displacement as a linear map into the square integrable functions. -/
noncomputable def lift {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] Lp ℝ 2 P where
  toFun x := (memLp_dotProduct hD x.ofLp).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => add_dotProduct _ _ _)
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => smul_dotProduct _ _ _)

end lp

/-- Disjoint seed events of positive probability. -/
lemma seed_events (r J : ℕ) (S : ℕ → Matrix (Fin r) (Fin r) ℝ) : ∃ s : ℕ → Set (Input r J),
    (∀ j, MeasurableSet[before r J 0] (s j)) ∧ (∀ j, 0 < inputs J S (s j)) ∧
      Pairwise fun i j => Disjoint (s i) (s j) := by
  let q : ℕ → unitInterval := fun j => ⟨1 / ((j : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith⟩
  have hq : ∀ i j, i < j → q j < q i := by
    intro i j h
    rw [← Subtype.coe_lt_coe]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)
  have hqm : Antitone q := (strictAnti_nat_of_succ_lt fun n => hq n (n + 1) (Nat.lt_succ_self n)).antitone
  refine ⟨fun j => Prod.fst ⁻¹' Set.Ioc (q (j + 1)) (q j), fun j => ?_, fun j => ?_, ?_⟩
  · exact ⟨Prod.fst ⁻¹' Set.Ioc (q (j + 1)) (q j), measurable_fst measurableSet_Ioc, rfl⟩
  · have h1 : inputs J S (Prod.fst ⁻¹' Set.Ioc (q (j + 1)) (q j)) =
        volume (Set.Ioc (q (j + 1)) (q j)) := by
      rw [← Measure.map_apply measurable_fst measurableSet_Ioc, inputs, Measure.map_fst_prod,
        measure_univ, one_smul]
    rw [h1, unitInterval.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
    exact hq j (j + 1) (Nat.lt_succ_self j)
  · intro i j h
    refine Disjoint.preimage _ (Set.disjoint_left.2 fun x hx hy => ?_)
    rcases lt_or_gt_of_ne h with h | h
    · exact absurd (hx.1.trans_le hy.2) (not_lt.2 (hqm h))
    · exact absurd (hy.1.trans_le hx.2) (not_lt.2 (hqm h))

lemma before_mono (r J : ℕ) : Monotone (before r J) := by
  intro i j h
  let f : unitInterval × ({k : Fin J // k.1 < j} → Fin r → ℝ) →
      unitInterval × ({k : Fin J // k.1 < i} → Fin r → ℝ) :=
    fun p => (p.1, fun k => p.2 ⟨k.1, k.2.trans_le h⟩)
  have hf : Measurable f := by unfold f; fun_prop
  have e : (fun p : Input r J => (p.1, fun k : {k : Fin J // k.1 < i} => p.2 k)) =
      f ∘ fun p : Input r J => (p.1, fun k : {k : Fin J // k.1 < j} => p.2 k) := rfl
  unfold before
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

/-- A positive semidefinite matrix is the sum of the squares of as many rows as its size. -/
lemma square_rows {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) :
    ∃ v : Fin r → Fin r → ℝ, ∑ i, vecMulVec (v i) (v i) = A := by
  open scoped MatrixOrder ComplexOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨fun i => B i, ?_⟩
  ext s t
  rw [hB, Matrix.sum_apply, star_eq_conjTranspose, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [vecMulVec_apply]

/-- Rows for the increments of a schedule, at most `r` per block. -/
lemma schedule_rows {r m : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (hS : Schedule (m + 1) S) :
    ∃ R : ℕ → ℕ → Fin r → ℝ, (∀ j i, r ≤ i → R j i = 0) ∧
      ∀ j ≤ m, ∑ i ∈ Finset.range r, vecMulVec (R j i) (R j i) = S (j + 1) - S j := by
  have h1 : ∀ j, ∃ v : ℕ → Fin r → ℝ, (∀ i, r ≤ i → v i = 0) ∧
      (j ≤ m → ∑ i ∈ Finset.range r, vecMulVec (v i) (v i) = S (j + 1) - S j) := by
    intro j
    by_cases hj : j ≤ m
    · obtain ⟨v, hv⟩ := square_rows (hS.mono j (Nat.lt_succ_of_le hj))
      refine ⟨fun i => if h : i < r then v ⟨i, h⟩ else 0, fun i hi => dif_neg (not_lt.2 hi),
        fun _ => ?_⟩
      rw [← hv, Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [i.2, dif_pos]
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => absurd h hj⟩
  choose v h2 h3 using h1
  exact ⟨v, h2, h3⟩

end Access

#print axioms Access.schedule_rows
#print axioms Access.seed_events
