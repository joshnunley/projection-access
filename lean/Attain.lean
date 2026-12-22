import Assemble

/-! Every output law of a delayed displacement is a limit of target laws of finite plans whose
functions only use the increments, with at most `r` functions per block. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace Access

open Exposure

lemma uniform_sum {α ι : Type*} [UniformSpace α] (s : Finset ι) {f : ι → α → ℝ}
    (h : ∀ i, UniformContinuous (f i)) : UniformContinuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using uniformContinuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

/-- A plan whose functions only use the seed and the increments of earlier blocks, where an
increment has `r` coordinates, and with at most `r` functions per block. -/
structure Narrow {r m w : ℕ} (p : Plan r m w) where
  part : ℕ → ℕ → Fin r → ℝ
  g : ℕ → Input r (m + 1) → ℝ
  room : r ≤ w
  meas : ∀ k, Measurable (g k)
  eq : ∀ k x, p.φ k x = g k (x.1, fun j => ∑ l : Fin ((m + 1) * w), x.2 l • part j l)
  dep : ∀ k s x y, (∀ j : Fin (m + 1), j.1 < k / w → x j = y j) → g k (s, x) = g k (s, y)
  lower : ∀ j l, part j l ≠ 0 → l / w ≤ j
  small : ∀ k, r ≤ k % w → p.φ k = 0
  lip : ∀ k, ∃ K, LipschitzWith K (p.φ k)

namespace Frame
variable {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (F : Frame r m w S)

lemma uniform_build : UniformContinuous F.build := by
  unfold build
  refine uniformContinuous_fst.prodMk (uniformContinuous_pi.2 fun j =>
    uniformContinuous_pi.2 fun s => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine uniform_sum _ fun k => ?_
  have h1 : UniformContinuous fun x : Datum ((m + 1) * w) => x.2 k :=
    (Pi.uniformContinuous_proj _ k).comp uniformContinuous_snd
  have h2 := h1.const_mul' (F.part j k s)
  simpa only [mul_comm] using h2

lemma lipschitz_build : ∃ K, LipschitzWith K F.build := by
  obtain ⟨L, hL⟩ : ∃ L : (Fin ((m + 1) * w) → ℝ) →L[ℝ] (Fin (m + 1) → Fin r → ℝ),
      ∀ v, L v = fun (j : Fin (m + 1)) => ∑ k : Fin ((m + 1) * w), v k • F.part j k := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun v (j : Fin (m + 1)) => ∑ k : Fin ((m + 1) * w), v k • F.part j k
        map_add' := fun a b => ?_
        map_smul' := fun c a => ?_ }, fun v => rfl⟩
    · funext j
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · funext j
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  have h2 := L.lipschitz.comp (LipschitzWith.prod_snd (α := unitInterval)
    (β := Fin ((m + 1) * w) → ℝ))
  have h3 : LipschitzWith (‖L‖₊ * 1) fun x : Datum ((m + 1) * w) =>
      fun (j : Fin (m + 1)) => ∑ k : Fin ((m + 1) * w), x.2 k • F.part j k := by
    have e : (fun x : Datum ((m + 1) * w) => fun (j : Fin (m + 1)) => ∑ k : Fin ((m + 1) * w), x.2 k • F.part j k) =
        L ∘ Prod.snd := by
      funext x
      rw [Function.comp_apply, hL]
    rw [e]; exact h2
  exact ⟨_, (LipschitzWith.prod_fst (α := unitInterval)
    (β := Fin ((m + 1) * w) → ℝ)).prodMk h3⟩

variable (hS : Schedule (m + 1) S) {G : ℕ → Input r (m + 1) → ℝ}
    (h1 : ∀ k, Nice (k / w) (G k))
    (h2 : ∀ k, G k = 0 ∨ ∫ x, G k x ^ 2 ∂(inputs (m + 1) S) = 1)
    (h3 : ∀ k l, k ≠ l → ∫ x, G k x * G l x ∂(inputs (m + 1) S) = 0)
    (h4 : ∀ k, F.ψ k = 0 ∨ (m + 1) * w ≤ k → G k = 0)
    (h5 : ∀ k < (m + 1) * w, F.ψ k ≠ 0 → G k ≠ 0)

include hS h1 h2 in
/-- A function that is not zero stays so on the coordinates. -/
lemma seen_ne {k : ℕ} (h : G k ≠ 0) : (fun x => G k (F.build x)) ≠ 0 := by
  intro h'
  have e1 := (h2 k).resolve_left h
  have hm : Measurable fun p => G k p ^ 2 := (h1 k).cont.continuous.measurable.pow_const 2
  rw [← F.integral_build hS hm] at e1
  have e2 : ∀ x, G k (F.build x) = 0 := fun x => congrFun h' x
  simp [e2] at e1

/-- The plan that uses given functions in place of those of the frame. -/
noncomputable def plan : Plan r m w where
  φ := fun k x => G k (F.build x)
  c := fun k => if k < (m + 1) * w then F.coeff k else 0
  cont k := (h1 k).cont.comp F.uniform_build
  bdd k := (h1 k).bdd.imp fun _ h x => h (F.build x)
  first k hk := by rw [h4 k (Or.inl (F.first k hk))]; rfl
  past k s x y h := (h1 k).dep s _ _ (F.build_past fun l hl hu =>
    h l hl (hu.imp_right fun h6 => F.seen_ne hS h1 h2 (h5 l l.2 h6)))
  orth k l h := by
    rw [← h3 k l h]
    exact F.integral_build hS
      ((h1 k).cont.continuous.measurable.mul (h1 l).cont.continuous.measurable)
  unit k := by
    refine (h2 k).imp (fun h => by rw [h]; rfl) fun h => ?_
    rw [← h]
    exact F.integral_build hS ((h1 k).cont.continuous.measurable.pow_const 2)
  idle k hk h := by
    split_ifs with h6
    · refine F.coeff_zero hk ?_
      by_contra h7
      exact F.seen_ne hS h1 h2 (h5 k h6 h7) h
    · rfl
  frame := by
    rw [← F.coeff_frame hS]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.1 hk)]

/-- It only uses the increments. -/
noncomputable def narrow (hr : r ≤ w) : Narrow (F.plan hS h1 h2 h3 h4 h5) where
  part := F.part
  g := G
  room := hr
  meas k := (h1 k).cont.continuous.measurable
  eq _ _ := rfl
  dep k := (h1 k).dep
  lower _ _ h := (F.part_lower h).1
  small k hk := by
    change (fun x => G k (F.build x)) = 0
    rw [h4 k (Or.inl (F.small k hk))]
    rfl
  lip k := by
    obtain ⟨K, hK⟩ := (h1 k).lip
    obtain ⟨K', hK'⟩ := F.lipschitz_build
    exact ⟨_, hK.comp hK'⟩

include hS in
/-- Plans whose target law is close to the output law of a frame. -/
theorem plan_near (hr : r ≤ w) {D : Input r (m + 1) → Fin r → ℝ}
    (hD : Measurable D) (h : D =ᵐ[inputs (m + 1) S]
      fun p => ∑ k ∈ Finset.range ((m + 1) * w), F.ψ k p • F.coeff k) (u : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : Plan r m w, Nonempty (Narrow p) ∧
      W2 (p.law u) (outputLaw (m + 1) S u D) ≤ ENNReal.ofReal ε := by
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
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ := F.smooth hη0
  refine ⟨F.plan hS h1 h2 h3 h4 h5, ⟨F.narrow hS h1 h2 h3 h4 h5 hr⟩, ?_⟩
  have hout : Measurable fun q : Input r (m + 1) => ∑ j, q.2 j + u • D q := by fun_prop
  have e1 : outputLaw (m + 1) S u D =
      (datum ((m + 1) * w)).map fun x => ∑ j, (F.build x).2 j + u • D (F.build x) := by
    rw [outputLaw, ← F.build_law hS, Measure.map_map hout F.measurable_build]
    rfl
  rw [e1, Plan.law]
  refine W2_map_le (Plan.measurable_row _ u) (hout.comp F.measurable_build) hε.le ?_
  have hae := (F.build_preserving hS).quasiMeasurePreserving.ae_eq_comp h
  have hint : ∀ k, Integrable (fun x => u ^ 2 * (G k x - F.ψ k x) ^ 2) (inputs (m + 1) S) :=
    fun k => (((h1 k).memLp _).sub (F.mem k)).integrable_sq.const_mul _
  have hsum : Measurable fun q => ENNReal.ofReal (∑ k ∈ Finset.range ((m + 1) * w),
      u ^ 2 * (G k q - F.ψ k q) ^ 2) := by
    refine (Finset.measurable_sum _ fun k _ => ?_).ennreal_ofReal
    exact (((h1 k).cont.continuous.measurable.sub (F.measurable_fun k)).pow_const 2).const_mul _
  calc ∫⁻ x, ENNReal.ofReal (((F.plan hS h1 h2 h3 h4 h5).row u x -
        (∑ j, (F.build x).2 j + u • D (F.build x))) ⬝ᵥ ((F.plan hS h1 h2 h3 h4 h5).row u x -
        (∑ j, (F.build x).2 j + u • D (F.build x)))) ∂(datum ((m + 1) * w)) ≤
      ∫⁻ x, ENNReal.ofReal (∑ k ∈ Finset.range ((m + 1) * w),
        u ^ 2 * (G k (F.build x) - F.ψ k (F.build x)) ^ 2) ∂(datum ((m + 1) * w)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 : (F.plan hS h1 h2 h3 h4 h5).row u x =
            ∑ k : Fin ((m + 1) * w), (x.2 k + u * G k (F.build x)) • F.coeff k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          change (x.2 k + u * G k (F.build x)) •
            (if k.1 < (m + 1) * w then F.coeff k else 0) = _
          rw [if_pos k.2]
        have hx' : D (F.build x) =
            ∑ k : Fin ((m + 1) * w), F.ψ k (F.build x) • F.coeff k := by
          rw [← Finset.sum_range fun k => F.ψ k (F.build x) • F.coeff k]
          exact hx
        have e3 : (F.plan hS h1 h2 h3 h4 h5).row u x -
            (∑ j, (F.build x).2 j + u • D (F.build x)) =
            ∑ k ∈ Finset.range ((m + 1) * w),
              (u * (G k (F.build x) - F.ψ k (F.build x))) • F.coeff k := by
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
          u ^ 2 * ∫ x, (G k x - F.ψ k x) ^ 2 ∂(inputs (m + 1) S)) := by
        rw [← lintegral_map hsum F.measurable_build, F.build_law hS,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun k _ => hint k)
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

/-- Every output law of `m` rounds is within any distance of the target law of a finite plan
that only uses the increments. -/
theorem plan_exists {r m : ℕ} {u : ℝ} {ν : Measure (Fin r → ℝ)} (hν : ν ∈ roundOutputs r m u)
    {ε : ℝ} (hε : 0 < ε) : ∃ (w : ℕ) (p : Plan r m w), 0 < w ∧ Nonempty (Narrow p) ∧
      W2 (p.law u) ν ≤ ENNReal.ofReal ε := by
  obtain ⟨S, D, hS, hD, rfl⟩ := hν
  obtain ⟨w, hr, F, hF⟩ := frame_exists hS hD
  obtain ⟨p, hp, h⟩ := F.plan_near hS hr hD.meas hF u hε
  exact ⟨w, p, F.width, hp, h⟩

end Access

#print axioms Access.plan_exists
