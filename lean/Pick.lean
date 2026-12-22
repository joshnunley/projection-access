import Grow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
-- Copied from the multiclass-margins companion, commit 1a3e89b, lean/Pick.lean.
/-! A measurable choice of a direction in which a symmetric matrix is large. The direction is an eigenvector up to an
error of at most one, and it lies exactly in the range of a given projection. -/
open MeasureTheory WithLp Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Simulate
variable {m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Gram matrix of the rows of a family of vectors. -/
def marg (B : Fin m → Fin l → H) : Vc m →L[ℝ] Vc m := ∑ i, ∑ i', (∑ j, ⟪B i j, B i' j⟫) • dyad (unit i) (unit i')

theorem inner_marg (B : Fin m → Fin l → H) (u u' : Vc m) : ⟪u, marg B u'⟫ = ∑ j, ⟪∑ i, u i • B i j, ∑ i, u' i • B i j⟫ := by
  have e (i i' : Fin m) : ⟪u, ((∑ j, ⟪B i j, B i' j⟫) • dyad (unit i) (unit i')) u'⟫ = ∑ j, ⟪u i • B i j, u' i' • B i' j⟫ := by
    rw [smul_apply, dyad_apply, inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; simp; ring
  simp only [marg, sum_apply, inner_sum, e]
  simp only [sum_inner]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_comm)).trans Finset.sum_comm

theorem marg_sym (B : Fin m → Fin l → H) (u u' : Vc m) : ⟪marg B u, u'⟫ = ⟪u, marg B u'⟫ := by
  rw [real_inner_comm, inner_marg, inner_marg]
  exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _

theorem marg_meas {α : Type*} [MeasurableSpace α] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {B : α → Fin m → Fin l → H} (hB : ∀ i j, Measurable fun a => B a i j) :
    Measurable fun a => marg (B a) := by
  unfold marg
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ => Measurable.smul_const ?_ _
  exact Finset.measurable_sum _ fun j _ => (hB i j).inner (hB i' j)

/-- A symmetric operator with a large value has an eigenvector with a large eigenvalue. -/
theorem top_vector {M : Vc m →L[ℝ] Vc m} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) {h : ℝ} {u : Vc m} (hu : h * ‖u‖ ^ 2 < ⟪u, M u⟫) :
    ∃ (w : Vc m) (c : ℝ), ‖w‖ = 1 ∧ h < c ∧ M w = c • w := by
  have hs : (M : Vc m →ₗ[ℝ] Vc m).IsSymmetric := fun x y => hM x y
  have hn : Module.finrank ℝ (Vc m) = m := by simp
  let b := hs.eigenvectorBasis hn
  have hb (i) : M (b i) = hs.eigenvalues hn i • b i := hs.apply_eigenvectorBasis hn i
  by_contra hno
  push Not at hno
  have h1 (i) : hs.eigenvalues hn i ≤ h := by
    by_contra hh
    exact hno (b i) _ (b.orthonormal.1 i) (not_le.1 hh) (hb i)
  refine absurd hu (not_lt.2 ?_)
  have h2 : ⟪u, M u⟫ = ∑ i, hs.eigenvalues hn i * ⟪b i, u⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner u (M u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hM, hb, real_inner_smul_left, real_inner_comm]; ring
  rw [h2, ← b.sum_sq_inner_right u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)

/-- Unit vectors in the range of `p` on which `M` is large, and which are nearly eigenvectors. -/
structure Good (h : ℝ) (M p : Vc m →L[ℝ] Vc m) (w : Vc m) : Prop where
  fix : p w = w
  unit : ‖w‖ = 1
  big : h / 2 < ⟪w, M w⟫
  eigen : ‖M w - ⟪w, M w⟫ • w‖ < 1

/-- The normalized projection of the vector number `j` of a dense sequence. -/
def cand (p : Vc m →L[ℝ] Vc m) (j : ℕ) : Vc m := ‖p (TopologicalSpace.denseSeq (Vc m) j)‖⁻¹ • p (TopologicalSpace.denseSeq (Vc m) j)

/-- The candidate number `j` can be used. -/
def Hit (h : ℝ) (M p : Vc m →L[ℝ] Vc m) (j : ℕ) : Prop := ‖cand p j‖ = 1 ∧ h / 2 < ⟪cand p j, M (cand p j)⟫ ∧ ‖M (cand p j) - ⟪cand p j, M (cand p j)⟫ • cand p j‖ < 1

open Classical in
/-- A good direction if there is one, and zero otherwise. -/
def pick (h : ℝ) (M p : Vc m →L[ℝ] Vc m) : Vc m := if hh : ∃ j, Hit h M p j then cand p (Nat.find hh) else 0

theorem pick_spec (h : ℝ) (M : Vc m →L[ℝ] Vc m) {p : Vc m →L[ℝ] Vc m} (hp : IsP p) : pick h M p = 0 ∨ Good h M p (pick h M p) := by
  classical
  unfold pick
  split_ifs with hh
  · right
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hh
    exact ⟨by rw [cand, map_smul, hp.idem], h1, h2, h3⟩
  · exact Or.inl rfl

/-- If no direction is chosen, then the operator is small. -/
theorem pick_zero {h : ℝ} (hh : 0 < h) {M p : Vc m →L[ℝ] Vc m} (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫) (hp : ∀ x, p (M x) = M x) (h0 : pick h M p = 0) (u : Vc m) : ⟪u, M u⟫ ≤ h * ‖u‖ ^ 2 := by
  classical
  by_contra hno
  obtain ⟨w, c, w1, w2, w3⟩ := top_vector hM (not_le.1 hno)
  have c0 : 0 < c := hh.trans w2
  have w4 : p w = w := by
    have : w = c⁻¹ • M w := by rw [w3, smul_smul, inv_mul_cancel₀ c0.ne', one_smul]
    rw [this, map_smul, hp]
  let g (x : Vc m) : Vc m := ‖p x‖⁻¹ • p x
  have g0 : g w = w := by simp only [g]; rw [w4, w1]; simp
  have gc : ContinuousAt g w := by
    refine ContinuousAt.smul (ContinuousAt.inv₀ p.continuous.norm.continuousAt ?_) p.continuous.continuousAt
    rw [w4, w1]; exact one_ne_zero
  have v0 : ⟪w, M w⟫ = c := by rw [w3, real_inner_smul_right, real_inner_self_eq_norm_sq, w1]; simp
  have o1 : IsOpen {v : Vc m | h / 2 < ⟪v, M v⟫ ∧ ‖M v - ⟪v, M v⟫ • v‖ < 1} := by
    have k1 : Continuous fun v : Vc m => ⟪v, M v⟫ := continuous_id.inner M.continuous
    exact (isOpen_lt continuous_const k1).inter (isOpen_lt (M.continuous.sub (k1.smul continuous_id)).norm continuous_const)
  have o2 : g w ∈ {v : Vc m | h / 2 < ⟪v, M v⟫ ∧ ‖M v - ⟪v, M v⟫ • v‖ < 1} := by
    rw [g0]
    refine ⟨by rw [v0]; linarith, ?_⟩
    rw [v0, w3, sub_self, norm_zero]; exact one_pos
  have e1 : ∀ᶠ x in 𝓝 w, g x ∈ {v : Vc m | h / 2 < ⟪v, M v⟫ ∧ ‖M v - ⟪v, M v⟫ • v‖ < 1} := gc.eventually (o1.mem_nhds o2)
  have e3 : ∀ᶠ x in 𝓝 w, p x ≠ 0 := by
    refine p.continuous.continuousAt.eventually_ne ?_
    rw [w4]; intro h2; rw [h2, norm_zero] at w1; exact zero_ne_one w1
  obtain ⟨x, ⟨j, rfl⟩, ⟨f1, f2⟩, f3⟩ := (TopologicalSpace.denseRange_denseSeq (Vc m)).inter_nhds_nonempty (e1.and e3)
  have hit : ∃ j, Hit h M p j := by
    refine ⟨j, ?_, f1, f2⟩
    rw [cand, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 f3)]
  have := (Nat.find_spec hit).1
  unfold pick at h0
  rw [dif_pos hit] at h0
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem pick_meas {α : Type*} [MeasurableSpace α] (h : ℝ) {M p : α → Vc m →L[ℝ] Vc m} (hM : Measurable M) (hp : Measurable p) : Measurable fun a => pick h (M a) (p a) := by
  classical
  have ap {f : α → Vc m →L[ℝ] Vc m} {g : α → Vc m} (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a (g a) :=
    (isBoundedBilinearMap_apply.continuous.measurable).comp (hf.prodMk hg)
  have c1 (j : ℕ) : Measurable fun a => cand (p a) j := (ap hp measurable_const).norm.inv.smul (ap hp measurable_const)
  have c2 (j : ℕ) : Measurable fun a => ⟪cand (p a) j, M a (cand (p a) j)⟫ := (c1 j).inner (ap hM (c1 j))
  have c3 (j : ℕ) : MeasurableSet {a | Hit h (M a) (p a) j} :=
    (measurableSet_eq_fun (c1 j).norm measurable_const).inter ((measurableSet_lt measurable_const (c2 j)).inter
      (measurableSet_lt ((ap hM (c1 j)).sub ((c2 j).smul (c1 j))).norm measurable_const))
  have c4 : MeasurableSet {a | ∃ j, Hit h (M a) (p a) j} := by
    have : {a | ∃ j, Hit h (M a) (p a) j} = ⋃ j, {a | Hit h (M a) (p a) j} := by ext a; simp
    rw [this]; exact MeasurableSet.iUnion c3
  have c5 : ∀ a, ∃ j, Hit h (M a) (p a) j ∨ ¬ ∃ i, Hit h (M a) (p a) i := fun a => by
    by_cases hh : ∃ j, Hit h (M a) (p a) j
    · obtain ⟨j, hj⟩ := hh; exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr hh⟩
  have c7 (j : ℕ) : MeasurableSet {a | Hit h (M a) (p a) j ∨ ¬ ∃ i, Hit h (M a) (p a) i} := (c3 j).union c4.compl
  have c6 : Measurable fun a => cand (p a) (Nat.find (c5 a)) := Measurable.find c1 c7 c5
  have e : (fun a => pick h (M a) (p a)) = {a | ∃ j, Hit h (M a) (p a) j}.indicator fun a => cand (p a) (Nat.find (c5 a)) := by
    funext a
    by_cases hh : ∃ j, Hit h (M a) (p a) j
    · rw [Set.indicator_of_mem (by exact hh), pick, dif_pos hh]
      congr 1
      refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ (Or.inl (Nat.find_spec hh)))
      exact (Nat.find_spec (c5 a)).resolve_right fun h1 => h1 hh
    · rw [Set.indicator_of_notMem (by exact hh), pick, dif_neg hh]
  rw [e]; exact c6.indicator c4
end Simulate
#print axioms Simulate.pick_meas
