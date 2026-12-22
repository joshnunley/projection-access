import Assemble

/-! Every output law of a delayed displacement is a limit of target laws of finite plans. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

namespace Frame
variable {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (F : Frame r m w S)

/-- The plan that uses given functions in place of those of the frame. -/
noncomputable def plan (hS : Schedule (m + 1) S) (G : ℕ → Datum ((m + 1) * w) → ℝ)
    (h1 : ∀ k, Nice (fun l : Fin ((m + 1) * w) => l.1 < k / w * w ∧ (l.1 < w ∨ F.ψ l ≠ 0)) (G k))
    (h2 : ∀ k, G k = 0 ∨ ∫ x, G k x ^ 2 ∂(datum ((m + 1) * w)) = 1)
    (h3 : ∀ k l, k ≠ l → ∫ x, G k x * G l x ∂(datum ((m + 1) * w)) = 0)
    (h4 : ∀ k, F.ψ k = 0 ∨ (m + 1) * w ≤ k → G k = 0)
    (h5 : ∀ k < (m + 1) * w, F.ψ k ≠ 0 → G k ≠ 0) : Plan r m w where
  φ := G
  c := fun k => if k < (m + 1) * w then F.coeff k else 0
  cont k := (h1 k).cont
  bdd k := (h1 k).bdd
  first k hk := h4 k (Or.inl (F.first k hk))
  past k s x y h := (h1 k).dep s x y fun l hl => h l hl.1 (hl.2.imp_right (h5 l l.2))
  orth := h3
  unit := h2
  idle k hk h := by
    split_ifs with h6
    · refine F.coeff_zero hk ?_
      by_contra h7
      exact h5 k h6 h7 h
    · rfl
  frame := by
    rw [← F.coeff_frame hS]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.1 hk)]

/-- Plans whose target law is close to the output law of a frame. -/
theorem plan_near (hS : Schedule (m + 1) S) {D : Input r (m + 1) → Fin r → ℝ}
    (hD : Measurable D) (h : D =ᵐ[inputs (m + 1) S]
      fun p => ∑ k ∈ Finset.range ((m + 1) * w), F.ψ k p • F.coeff k) (u : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : Plan r m w, W2 (p.law u) (outputLaw (m + 1) S u D) ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m + 1) * w : ℕ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (1 + u ^ 2 * N) := ⟨_, rfl⟩
  have hpos : 0 < 1 + u ^ 2 * N := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : N * (u ^ 2 * η ^ 2) ≤ ε ^ 2 := by
    have e : ε = η * (1 + u ^ 2 * N) := by rw [hη]; field_simp
    rw [e, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg u) hN0, sq_nonneg η,
      mul_nonneg (sq_nonneg η) (sq_nonneg (u ^ 2 * N)),
      mul_nonneg (sq_nonneg η) (mul_nonneg (sq_nonneg u) hN0)]
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ := F.smooth hS hη0
  refine ⟨F.plan hS G h1 h2 h3 h4 h5, ?_⟩
  have hout : Measurable fun q : Input r (m + 1) => ∑ j, q.2 j + u • D q := by fun_prop
  have e1 : outputLaw (m + 1) S u D =
      (datum ((m + 1) * w)).map fun x => ∑ j, (F.build x).2 j + u • D (F.build x) := by
    rw [outputLaw, ← F.build_law hS, Measure.map_map hout F.measurable_build]
    rfl
  rw [e1, Plan.law]
  refine W2_map_le (Plan.measurable_row _ u) (hout.comp F.measurable_build) hε.le ?_
  have hae := (F.build_preserving hS).quasiMeasurePreserving.ae_eq_comp h
  have hG : ∀ k, MemLp (fun x => G k x - F.seen k x) 2 (datum ((m + 1) * w)) := fun k =>
    (h1 k).memLp.sub (F.memLp_seen hS k)
  have hint : ∀ k, Integrable (fun x => u ^ 2 * (G k x - F.seen k x) ^ 2)
      (datum ((m + 1) * w)) := fun k => (hG k).integrable_sq.const_mul _
  calc ∫⁻ x, ENNReal.ofReal (((F.plan hS G h1 h2 h3 h4 h5).row u x -
        (∑ j, (F.build x).2 j + u • D (F.build x))) ⬝ᵥ ((F.plan hS G h1 h2 h3 h4 h5).row u x -
        (∑ j, (F.build x).2 j + u • D (F.build x)))) ∂(datum ((m + 1) * w)) ≤
      ∫⁻ x, ENNReal.ofReal (∑ k ∈ Finset.range ((m + 1) * w),
        u ^ 2 * (G k x - F.seen k x) ^ 2) ∂(datum ((m + 1) * w)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 : (F.plan hS G h1 h2 h3 h4 h5).row u x =
            ∑ k : Fin ((m + 1) * w), (x.2 k + u * G k x) • F.coeff k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          change (x.2 k + u * G k x) • (if k.1 < (m + 1) * w then F.coeff k else 0) = _
          rw [if_pos k.2]
        have hx' : D (F.build x) = ∑ k : Fin ((m + 1) * w), F.seen k x • F.coeff k := by
          rw [← Finset.sum_range fun k => F.seen k x • F.coeff k]
          exact hx
        have e3 : (F.plan hS G h1 h2 h3 h4 h5).row u x -
            (∑ j, (F.build x).2 j + u • D (F.build x)) =
            ∑ k ∈ Finset.range ((m + 1) * w), (u * (G k x - F.seen k x)) • F.coeff k := by
          rw [e2, F.sum_build, hx', Finset.smul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib, Finset.sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul, ← add_smul, ← sub_smul]
          congr 1
          ring
        rw [e3]
        refine (frame_contract (F.coeff_frame hS) _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range ((m + 1) * w),
          u ^ 2 * ∫ x, (G k x - F.seen k x) ^ 2 ∂(datum ((m + 1) * w))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun k _ => hint k)
          (Eventually.of_forall fun x => Finset.sum_nonneg fun k _ => by positivity),
          integral_finsetSum _ fun k _ => hint k]
        congr 1
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ENNReal.ofReal (ε ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hη1)
        calc _ ≤ ∑ _k ∈ Finset.range ((m + 1) * w), u ^ 2 * η ^ 2 :=
              Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                (h6 k (Finset.mem_range.1 hk)) (sq_nonneg u)
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]

end Frame

/-- Every output law of `m` rounds is within any distance of the target law of a finite plan. -/
theorem plan_exists {r m : ℕ} {u : ℝ} {ν : Measure (Fin r → ℝ)} (hν : ν ∈ roundOutputs r m u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ) (p : Plan r m w), W2 (p.law u) ν ≤ ENNReal.ofReal ε := by
  obtain ⟨S, D, hS, hD, rfl⟩ := hν
  obtain ⟨w, F, hF⟩ := frame_exists hS hD
  exact ⟨w, F.plan_near hS hD.meas hF u hε⟩

end Access

#print axioms Access.plan_exists
