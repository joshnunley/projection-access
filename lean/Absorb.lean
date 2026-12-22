import Common
import Mathlib.Analysis.Matrix.Order

/-! **The common rotation lemma, assembled.** A random tilt bounds how far the overlaps are from
nonnegative, finitely many moment tests turn that into cross Gram matrices near the order
interval, a net replaces the compact family by finitely many states, and many small
interpolation steps move the field. -/

open MeasureTheory ProbabilityTheory Real Matrix Set Access.Exposure Access.Gibbs Access.Rotation
open scoped ENNReal Topology

namespace Access.Hull

/-! ### The smallest value over the states -/

section low

variable {S : Type} [Fintype S] [Nonempty S]

/-- The smallest value over the states. -/
noncomputable def low (f : S → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty f

lemma low_le (f : S → ℝ) (σ : S) : low f ≤ f σ := Finset.inf'_le f (Finset.mem_univ σ)

lemma le_low {f : S → ℝ} {c : ℝ} (h : ∀ σ, c ≤ f σ) : c ≤ low f :=
  Finset.le_inf' _ _ fun σ _ => h σ

lemma exists_low (f : S → ℝ) : ∃ σ, low f = f σ := by
  obtain ⟨σ, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨σ, h⟩

lemma continuous_low {X : Type*} [TopologicalSpace X] {f : X → S → ℝ}
    (h : ∀ σ, Continuous fun x => f x σ) : Continuous fun x => low (f x) :=
  Continuous.finset_inf'_apply _ fun σ _ => h σ

end low

/-! ### How far the tilt reaches -/

section reach

variable {S : Type} [Fintype S] [Nonempty S] {Kt : Type} [Fintype Kt] {Mt : Kt → Type}
  [∀ k, Fintype (Mt k)] (Φ : (k : Kt) → S → Mt k → ℝ)

/-- A bound on the tilt that does not depend on the state. -/
noncomputable def reach (st : ℝ) (g : ((k : Kt) × Mt k) → ℝ) : ℝ :=
  2 * st * ∑ k, Finset.univ.sup' Finset.univ_nonempty fun σ => |lin Φ g k σ|

lemma abs_tilt_le {st : ℝ} (st0 : 0 ≤ st) {x : Kt → ℝ} (hx : ∀ k, x k ∈ Icc (1 : ℝ) 2)
    (g : ((k : Kt) × Mt k) → ℝ) (σ : S) : |tilt Φ st x g σ| ≤ reach Φ st g := by
  unfold tilt reach
  rw [abs_mul, abs_of_nonneg st0, mul_comm 2 st, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ st0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have x0 : 0 ≤ x k := le_trans zero_le_one (hx k).1
  rw [abs_mul, abs_of_nonneg x0]
  exact mul_le_mul (hx k).2 (Finset.le_sup' (fun σ => |lin Φ g k σ|) (Finset.mem_univ σ))
    (abs_nonneg _) zero_le_two

omit [Fintype S] [Nonempty S] [Fintype Kt] in
lemma continuous_lin (k : Kt) (σ : S) :
    Continuous fun g : ((k : Kt) × Mt k) → ℝ => lin Φ g k σ := by
  unfold lin
  exact continuous_finsetSum _ fun i _ => (continuous_apply _).mul continuous_const

lemma integral_reach (hΦ : ∀ k σ, ∑ i, Φ k σ i ^ 2 = 1) {st lam : ℝ} (st0 : 0 ≤ st)
    (lam0 : 0 < lam) :
    Integrable (reach Φ st) (gv ((k : Kt) × Mt k)) ∧
      ∫ g, reach Φ st g ∂(gv ((k : Kt) × Mt k)) ≤
        2 * st * (Fintype.card Kt * ((log (2 * Fintype.card S) + lam ^ 2 / 2) / lam)) := by
  classical
  set μ := gv ((k : Kt) × Mt k) with hμ
  set Yk : Kt → (((k : Kt) × Mt k) → ℝ) → ℝ := fun k g =>
    Finset.univ.sup' Finset.univ_nonempty fun σ => |lin Φ g k σ| with hY
  have one : ∀ k : Kt, Integrable (Yk k) μ ∧
      ∫ g, Yk k g ∂μ ≤ (log (2 * Fintype.card S) + lam ^ 2 / 2) / lam := by
    intro k
    set a : ℝ → S → ((k : Kt) × Mt k) → ℝ := fun c σ p =>
      c * (Pi.single (M := fun k => Mt k → ℝ) k (Φ k σ)) p.1 p.2 with ha
    have pick : ∀ (f : ((k : Kt) × Mt k) → ℝ) (c : ℝ) (σ : S),
        f ⬝ᵥ a c σ = c * ∑ i, f ⟨k, i⟩ * Φ k σ i := by
      intro f c σ
      unfold dotProduct
      rw [Fintype.sum_sigma, Finset.sum_eq_single k]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ha, Pi.single_eq_same]
        ring
      · intro k' _ hk
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [ha, Pi.single_eq_of_ne hk, Pi.zero_apply, mul_zero]
      · exact fun h => absurd (Finset.mem_univ k) h
    have norm : ∀ (c : ℝ) (σ : S), a c σ ⬝ᵥ a c σ = c ^ 2 := by
      intro c σ
      rw [pick]
      have e : ∀ i, a c σ ⟨k, i⟩ = c * Φ k σ i := fun i => by
        simp only [ha, Pi.single_eq_same]
      simp only [e]
      have e2 : ∑ i, c * Φ k σ i * Φ k σ i = c * ∑ i, Φ k σ i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e2, hΦ, mul_one, sq]
    have ex : ∀ (c : ℝ) (σ : S), Integrable (fun g => rexp (c * lin Φ g k σ)) μ ∧
        ∫ g, rexp (c * lin Φ g k σ) ∂μ = rexp (c ^ 2 / 2) := by
      intro c σ
      have e : (fun g => rexp (c * lin Φ g k σ)) = fun g => rexp (g ⬝ᵥ a c σ) := by
        funext g
        rw [pick]
        rfl
      rw [e]
      exact ⟨integrable_exp_linear _, by rw [integral_exp_linear, norm]⟩
    have Y0 : ∀ g, 0 ≤ Yk k g := fun g =>
      (abs_nonneg _).trans (Finset.le_sup' (fun σ => |lin Φ g k σ|)
        (Finset.mem_univ (Classical.arbitrary S)))
    have cY : Continuous (Yk k) :=
      Continuous.finset_sup'_apply _ fun σ _ => (continuous_lin Φ k σ).abs
    have dom : ∀ g, rexp (lam * Yk k g) ≤
        ∑ σ, (rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ)) := by
      intro g
      obtain ⟨σ, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := S))
        fun σ => |lin Φ g k σ|
      have h1 : rexp (lam * |lin Φ g k σ|) ≤
          rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ) := by
        rcases abs_cases (lin Φ g k σ) with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e]
          linarith [exp_pos (-lam * lin Φ g k σ)]
        · rw [e, mul_neg, ← neg_mul]
          linarith [exp_pos (lam * lin Φ g k σ)]
      have h2 : Yk k g = |lin Φ g k σ| := h
      rw [h2]
      exact h1.trans (Finset.single_le_sum (f := fun σ =>
        rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ))
        (fun _ _ => add_nonneg (exp_pos _).le (exp_pos _).le) (Finset.mem_univ σ))
    have isum : Integrable (fun g =>
        ∑ σ, (rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ))) μ :=
      integrable_finsetSum _ fun σ _ => (ex lam σ).1.add (ex (-lam) σ).1
    have iE : Integrable (fun g => rexp (lam * Yk k g)) μ := by
      refine isum.mono' (continuous_const.mul cY).rexp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact dom g
    have iY : Integrable (Yk k) μ := by
      refine (iE.const_mul lam⁻¹).mono' cY.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => ?_)
      rw [Real.norm_of_nonneg (Y0 g), inv_mul_eq_div, le_div_iff₀ lam0, mul_comm]
      have := add_one_le_exp (lam * Yk k g)
      linarith
    refine ⟨iY, ?_⟩
    set M : ℝ := 2 * Fintype.card S * rexp (lam ^ 2 / 2) with hM
    have cS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    have M0 : 0 < M := by positivity
    have EM : ∫ g, rexp (lam * Yk k g) ∂μ ≤ M := by
      refine (integral_mono iE isum dom).trans_eq ?_
      rw [integral_finsetSum _ fun σ _ => (show Integrable (fun g =>
        rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ)) μ from
          (ex lam σ).1.add (ex (-lam) σ).1)]
      have e : ∀ σ : S, ∫ g, (rexp (lam * lin Φ g k σ) + rexp (-lam * lin Φ g k σ)) ∂μ =
          2 * rexp (lam ^ 2 / 2) := fun σ => by
        rw [integral_add (ex lam σ).1 (ex (-lam) σ).1, (ex lam σ).2, (ex (-lam) σ).2, neg_sq]
        ring
      simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM]
      ring
    have jen : ∀ g, lam * Yk k g - log M + 1 ≤ rexp (lam * Yk k g) / M := fun g => by
      have h := add_one_le_exp (lam * Yk k g - log M)
      rwa [exp_sub, exp_log M0] at h
    have il : Integrable (fun g => lam * Yk k g - log M + 1) μ :=
      ((iY.const_mul lam).sub (integrable_const _)).add (integrable_const _)
    have h := integral_mono il (iE.div_const M) jen
    rw [integral_add (f := fun g => lam * Yk k g - log M) ((iY.const_mul lam).sub
      (integrable_const _)) (integrable_const _), integral_sub (iY.const_mul lam)
      (integrable_const _), integral_const_mul, integral_const, integral_const, probReal_univ,
      one_smul, one_smul, integral_div] at h
    have h1 : (∫ g, rexp (lam * Yk k g) ∂μ) / M ≤ 1 := (div_le_one M0).2 EM
    have lM : log M = log (2 * Fintype.card S) + lam ^ 2 / 2 := by
      rw [hM, log_mul (by positivity) (exp_pos _).ne', log_exp]
    rw [le_div_iff₀ lam0, mul_comm, ← lM]
    linarith
  have isum : Integrable (fun g => ∑ k, Yk k g) μ := integrable_finsetSum _ fun k _ => (one k).1
  refine ⟨isum.const_mul (2 * st), ?_⟩
  unfold reach
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [integral_finsetSum _ fun k _ => (one k).1]
  refine (Finset.sum_le_sum fun k _ => (one k).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end reach

/-! ### Finitely many moment tests -/

section probes

variable {s : Type} [Fintype s]

/-- The size of the test vector under `K`. -/
noncomputable def quad (K : Matrix s s ℝ) (x y : s → ℝ) : ℝ := x ⬝ᵥ (K *ᵥ x) + y ⬝ᵥ (K *ᵥ y)

lemma dot_gram {d : Type} [Fintype d] (P Q : Matrix d s ℝ) (x y : s → ℝ) :
    x ⬝ᵥ ((Pᵀ * Q) *ᵥ y) = (P *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The complex vector read from a frame. -/
noncomputable def cvec {d : Type} (Q : Matrix d s ℝ) (x y : s → ℝ) (j : d) : ℂ :=
  ⟨(Q *ᵥ x) j, (Q *ᵥ y) j⟩

/-- The real feature map of one test. -/
noncomputable def feat {d : Type} [Fintype d] (K : Matrix s s ℝ) (Q : Matrix d s ℝ) (a : Probe s) :
    (Fin a.n → d) × Bool → ℝ := fun f =>
  (if f.2 then (∏ t, cvec Q a.x a.y (f.1 t)).im else (∏ t, cvec Q a.x a.y (f.1 t)).re) /
    √(quad K a.x a.y) ^ a.n

lemma feat_overlap {d : Type} [Fintype d] {K : Matrix s s ℝ} (Q₁ Q₂ : Matrix d s ℝ) (a : Probe s)
    (h : 0 < quad K a.x a.y) :
    ∑ f, feat K Q₁ a f * feat K Q₂ a f =
      (test (Q₁ᵀ * Q₂) a.x a.y ^ a.n).re / quad K a.x a.y ^ a.n := by
  classical
  have sq : √(quad K a.x a.y) ^ a.n * √(quad K a.x a.y) ^ a.n = quad K a.x a.y ^ a.n := by
    rw [← mul_pow, mul_self_sqrt h.le]
  have pair : ∀ g : Fin a.n → d, ∑ b : Bool, feat K Q₁ a (g, b) * feat K Q₂ a (g, b) =
      ((starRingEnd ℂ) (∏ t, cvec Q₁ a.x a.y (g t)) * ∏ t, cvec Q₂ a.x a.y (g t)).re /
        quad K a.x a.y ^ a.n := by
    intro g
    rw [Fintype.sum_bool]
    simp only [feat, if_true, Bool.false_eq_true, if_false]
    rw [div_mul_div_comm, div_mul_div_comm, sq, ← add_div, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have one : ∑ j, (starRingEnd ℂ) (cvec Q₁ a.x a.y j) * cvec Q₂ a.x a.y j =
      test (Q₁ᵀ * Q₂) a.x a.y := by
    simp only [test, dot_gram]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, cvec,
        dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im, cvec,
        dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_prod_type]
  simp only [pair]
  rw [← Finset.sum_div, ← Complex.re_sum, ← one]
  congr 2
  rw [← Fin.prod_const a.n (∑ j, (starRingEnd ℂ) (cvec Q₁ a.x a.y j) * cvec Q₂ a.x a.y j),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

lemma test_gram {d : Type} [Fintype d] {K : Matrix s s ℝ} (Q : Matrix d s ℝ) (h : Qᵀ * Q = K)
    (x y : s → ℝ) : test K x y = (quad K x y : ℂ) := by
  apply Complex.ext
  · rfl
  · change x ⬝ᵥ (K *ᵥ y) - y ⬝ᵥ (K *ᵥ x) = 0
    rw [← h, dot_gram, dot_gram, dotProduct_comm, sub_self]

lemma feat_unit {d : Type} [Fintype d] {K : Matrix s s ℝ} (Q : Matrix d s ℝ) (h : Qᵀ * Q = K)
    (a : Probe s) (q : 0 < quad K a.x a.y) : ∑ f, feat K Q a f ^ 2 = 1 := by
  simp only [sq]
  rw [feat_overlap Q Q a q, h, test_gram Q h, ← Complex.ofReal_pow, Complex.ofReal_re,
    div_self (pow_pos q _).ne']

lemma probes (K : Matrix s s ℝ) {γ : ℝ} (γ0 : 0 < γ) :
    ∃ (p : Finset (Probe s)) (δ : ℝ), 0 < δ ∧ (∀ a ∈ p, 0 < quad K a.x a.y) ∧
      ∀ (d : Type) [Fintype d] (Q₁ Q₂ : Matrix d s ℝ), Q₁ᵀ * Q₁ = K → Q₂ᵀ * Q₂ = K →
        (∀ B : Matrix s s ℝ, B.PosSemidef → (K - B).PosSemidef →
          γ ^ 2 < sqn (Q₁ᵀ * Q₂ - B)) →
        ∃ a ∈ p, (test (Q₁ᵀ * Q₂) a.x a.y ^ a.n).re / quad K a.x a.y ^ a.n ≤ -δ := by
  classical
  -- every cross Gram is realized with twice as many rows as columns
  set W : Set (Matrix (s ⊕ s) s ℝ × Matrix (s ⊕ s) s ℝ) :=
    {q | q.1ᵀ * q.1 = K ∧ q.2ᵀ * q.2 = K} with hW
  set I : Set (Matrix s s ℝ) := (fun q => q.1ᵀ * q.2) '' W with hI
  have compactW : IsCompact W := by
    set R0 : ℝ := trace K + 1 with hR0
    have box : IsCompact (X := Matrix (s ⊕ s) s ℝ)
        (Set.pi univ fun _ => Set.pi univ fun _ => Icc (-R0) R0) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have closed : IsClosed W :=
      (isClosed_eq (continuous_fst.matrix_transpose.matrix_mul continuous_fst)
        continuous_const).inter
        (isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd) continuous_const)
    have inbox : ∀ P : Matrix (s ⊕ s) s ℝ, Pᵀ * P = K →
        P ∈ (Set.pi univ fun _ => Set.pi univ fun _ => Icc (-R0) R0 :
          Set (Matrix (s ⊕ s) s ℝ)) := by
      intro P hP i _ j _
      have h1 : P i j ^ 2 ≤ trace K := by
        rw [← sqn_of_gram hP]
        unfold sqn
        exact (Finset.single_le_sum (f := fun j => P i j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, P i j ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have h2 : |P i j| ≤ R0 := by
        have t0 : 0 ≤ trace K := (sq_nonneg _).trans h1
        refine abs_le_of_sq_le_sq ?_ (by linarith)
        rw [hR0]
        nlinarith
      exact abs_le.1 h2
    exact (box.prod box).of_isClosed_subset closed fun q hq => ⟨inbox _ hq.1, inbox _ hq.2⟩
  have compactI : IsCompact I :=
    compactW.image (continuous_fst.matrix_transpose.matrix_mul continuous_snd)
  have realize : ∀ (d : Type) [Fintype d] (Q₁ Q₂ : Matrix d s ℝ), Q₁ᵀ * Q₁ = K →
      Q₂ᵀ * Q₂ = K → Q₁ᵀ * Q₂ ∈ I := by
    intro d _ Q₁ Q₂ h1 h2
    obtain ⟨P, hP⟩ : ∃ P : Matrix d (s ⊕ s) ℝ, P = Matrix.of fun i => Sum.elim (Q₁ i) (Q₂ i) :=
      ⟨_, rfl⟩
    have psd : (Pᵀ * P).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_conjTranspose_mul_self P
    obtain ⟨W0, hW0⟩ : ∃ W0 : Matrix (s ⊕ s) (s ⊕ s) ℝ, Pᵀ * P = W0ᵀ * W0 := by
      open scoped MatrixOrder ComplexOrder in
      obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
        (Matrix.nonneg_iff_posSemidef.2 psd)
      exact ⟨X, by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using hX⟩
    have block : ∀ (i j : s ⊕ s), (W0ᵀ * W0) i j = (Pᵀ * P) i j := fun i j => by rw [hW0]
    have sub : ∀ (f g : s → s ⊕ s) (A B : Matrix d s ℝ),
        (∀ i x, P i (f x) = A i x) → (∀ i x, P i (g x) = B i x) →
        (W0.submatrix id f)ᵀ * W0.submatrix id g = Aᵀ * B := by
      intro f g A B hf hg
      ext x y
      have h := block (f x) (g y)
      rw [Matrix.mul_apply, Matrix.mul_apply] at h
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [transpose_apply, submatrix_apply, id_eq] at h ⊢
      rw [h]
      exact Finset.sum_congr rfl fun i _ => by rw [hf, hg]
    have il : ∀ i x, P i (Sum.inl x) = Q₁ i x := fun i x => by rw [hP]; rfl
    have ir : ∀ i x, P i (Sum.inr x) = Q₂ i x := fun i x => by rw [hP]; rfl
    refine ⟨(W0.submatrix id Sum.inl, W0.submatrix id Sum.inr), ⟨?_, ?_⟩, ?_⟩
    · exact (sub _ _ _ _ il il).trans h1
    · exact (sub _ _ _ _ ir ir).trans h2
    · exact sub _ _ _ _ il ir
  have compat : ∀ B ∈ I, compatible K B := by
    rintro B ⟨q, hq, rfl⟩
    set f := (Fintype.equivFin (s ⊕ s)).symm with hf
    have sub : ∀ A A' : Matrix (s ⊕ s) s ℝ,
        (A.submatrix f id)ᵀ * A'.submatrix f id = Aᵀ * A' := fun A A' => by
      rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    exact ⟨_, q.1.submatrix f id, q.2.submatrix f id, (sub _ _).trans hq.1,
      (sub _ _).trans hq.2, sub _ _⟩
  set Dn : Set (Matrix s s ℝ) :=
    {B | ∀ B' : Matrix s s ℝ, B'.PosSemidef → (K - B').PosSemidef → γ ^ 2 ≤ sqn (B - B')} with hDn
  have closedD : IsClosed Dn := by
    have e : Dn = ⋂ (B' : Matrix s s ℝ) (_ : B'.PosSemidef) (_ : (K - B').PosSemidef),
        {B | γ ^ 2 ≤ sqn (B - B')} := by
      ext B
      simp only [hDn, mem_ofPred_eq, mem_iInter]
    rw [e]
    refine isClosed_iInter fun B' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const ?_
    unfold sqn
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.sub continuous_const).matrix_elem i j).pow 2
  obtain ⟨p, hp⟩ := finite_tests (K := K) (C := I ∩ Dn) (compactI.inter_right closedD)
    (fun B hB => compat B hB.1) (fun B hB ⟨h1, h2⟩ => by
      have h := hB.2 B h1 h2
      rw [sub_self, sqn_zero] at h
      exact absurd h (not_le.2 (pow_pos γ0 2)))
  set p' := p.filter fun a => 0 < quad K a.x a.y with hp'
  have key : ∀ B ∈ I ∩ Dn, ∃ a ∈ p', fails a B := by
    intro B hB
    obtain ⟨a, ha, hf⟩ := hp B hB
    refine ⟨a, Finset.mem_filter.2 ⟨ha, ?_⟩, hf⟩
    obtain ⟨n, Q, R, hQ, hR, hQR⟩ := compat B hB.1
    have q0 : quad K a.x a.y = (Q *ᵥ a.x) ⬝ᵥ (Q *ᵥ a.x) + (Q *ᵥ a.y) ⬝ᵥ (Q *ᵥ a.y) := by
      unfold quad
      rw [← hQ, dot_gram, dot_gram]
    have nn : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine lt_of_le_of_ne (q0 ▸ add_nonneg (nn _) (nn _)) fun h => ?_
    rw [q0] at h
    have x0 : Q *ᵥ a.x = 0 :=
      dotProduct_self_eq_zero.1 (le_antisymm (by linarith [nn (Q *ᵥ a.y)]) (nn _))
    have y0 : Q *ᵥ a.y = 0 :=
      dotProduct_self_eq_zero.1 (le_antisymm (by linarith [nn (Q *ᵥ a.x)]) (nn _))
    have t0 : test B a.x a.y = 0 := by
      apply Complex.ext
      · change a.x ⬝ᵥ (B *ᵥ a.x) + a.y ⬝ᵥ (B *ᵥ a.y) = 0
        rw [← hQR, dot_gram, dot_gram, x0, y0, zero_dotProduct, zero_dotProduct, add_zero]
      · change a.x ⬝ᵥ (B *ᵥ a.y) - a.y ⬝ᵥ (B *ᵥ a.x) = 0
        rw [← hQR, dot_gram, dot_gram, x0, y0, zero_dotProduct, zero_dotProduct, sub_zero]
    unfold fails at hf
    rw [t0, zero_pow a.pos.ne', Complex.zero_re] at hf
    linarith [a.strict]
  set val : Probe s → ℝ := fun a => a.margin / quad K a.x a.y ^ a.n with hval
  have vpos : ∀ a ∈ p', 0 < val a := fun a ha =>
    div_pos a.strict (pow_pos (Finset.mem_filter.1 ha).2 _)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ p', δ ≤ val a := by
    by_cases ne : p'.Nonempty
    · refine ⟨p'.inf' ne val, ?_, fun a ha => Finset.inf'_le val ha⟩
      exact (Finset.lt_inf'_iff ne).2 vpos
    · exact ⟨1, one_pos, fun a ha => absurd ⟨a, ha⟩ ne⟩
  refine ⟨p', δ, δ0, fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  intro d _ Q₁ Q₂ h1 h2 far
  have mem : Q₁ᵀ * Q₂ ∈ I ∩ Dn :=
    ⟨realize d Q₁ Q₂ h1 h2, fun B' b1 b2 => (far B' b1 b2).le⟩
  obtain ⟨a, ha, hf⟩ := key _ mem
  refine ⟨a, ha, ?_⟩
  have q := (Finset.mem_filter.1 ha).2
  have le : (test (Q₁ᵀ * Q₂) a.x a.y ^ a.n).re / quad K a.x a.y ^ a.n ≤
      -a.margin / quad K a.x a.y ^ a.n :=
    div_le_div_of_nonneg_right hf.le (pow_nonneg q.le _)
  refine le.trans ?_
  rw [neg_div]
  exact neg_le_neg (hδ a ha)

end probes

/-! ### A net of frames -/

lemma frames_net {d m s : Type} [Fintype d] [Fintype m] [Fintype s]
    {Ω : Set (Matrix d s ℝ × Matrix m s ℝ)} {K : Matrix s s ℝ} {C ξ : ℝ} (ξ0 : 0 < ξ)
    (hm : 0 < Fintype.card m)
    (hΩ : ∀ p ∈ Ω, p.1ᵀ * p.1 = K ∧ sqn p.2 ≤ C ^ 2 * Fintype.card m) (hne : Ω.Nonempty) :
    ∃ N : Finset (Matrix d s ℝ × Matrix m s ℝ), ↑N ⊆ Ω ∧ N.Nonempty ∧
      (N.card : ℝ) ≤ (1 + 4 * √(trace K + C ^ 2) / ξ) ^
        ((Fintype.card d + Fintype.card m) * Fintype.card s) ∧
      ∀ p ∈ Ω, ∃ σ ∈ N, sqn (p.1 - σ.1) ≤ ξ ^ 2 ∧
        sqn (p.2 - σ.2) ≤ ξ ^ 2 * Fintype.card m := by
  classical
  have m0 : (0 : ℝ) < Fintype.card m := by exact_mod_cast hm
  set n : ℝ := (Fintype.card m : ℝ) with hn
  set E : Matrix d s ℝ × Matrix m s ℝ → EuclideanSpace ℝ ((d × s) ⊕ (m × s)) := fun p =>
    WithLp.toLp 2 (Sum.elim (fun q => p.1 q.1 q.2) fun q => p.2 q.1 q.2 / √n) with hE
  have dist : ∀ p q, ‖E p - E q‖ ^ 2 = sqn (p.1 - q.1) + sqn (p.2 - q.2) / n := by
    intro p q
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    congr 1
    · unfold sqn
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [hE, PiLp.sub_apply, Sum.elim_inl, Real.norm_eq_abs, sq_abs, Matrix.sub_apply]
    · unfold sqn
      rw [Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hE, PiLp.sub_apply, Sum.elim_inr, Real.norm_eq_abs, sq_abs, Matrix.sub_apply]
      rw [← sub_div, div_pow, sq_sqrt m0.le]
  have E0 : E (0, 0) = 0 := by
    ext i
    rcases i with q | q <;> simp [hE]
  set R : ℝ := √(trace K + C ^ 2) with hR
  have bounded : ∀ p ∈ Ω, ‖E p‖ ≤ R := by
    intro p hp
    have h := dist p (0, 0)
    rw [E0, sub_zero] at h
    simp only [sub_zero] at h
    rw [sqn_of_gram (hΩ p hp).1] at h
    have h2 : sqn p.2 / n ≤ C ^ 2 := by
      rw [div_le_iff₀ m0]
      exact (hΩ p hp).2
    rw [hR, ← sqrt_sq (norm_nonneg (E p))]
    exact sqrt_le_sqrt (by linarith)
  obtain ⟨s0, _, card0, cover⟩ := exists_net (EuclideanSpace ℝ ((d × s) ⊕ (m × s)))
    (R := R) (θ := ξ / 2) (sqrt_nonneg _) (by linarith)
  set s1 := s0.filter fun c => ∃ p ∈ Ω, ‖E p - c‖ ≤ ξ / 2 with hs1
  have pick : ∀ c : s1, ∃ p ∈ Ω, ‖E p - c.1‖ ≤ ξ / 2 := fun c => (Finset.mem_filter.1 c.2).2
  choose r rΩ rn using pick
  set N := s1.attach.image r with hN
  have cov : ∀ p ∈ Ω, ∃ σ ∈ N, ‖E p - E σ‖ ≤ ξ := by
    intro p hp
    obtain ⟨c, hc, hd⟩ := cover (E p) (bounded p hp)
    have c1 : c ∈ s1 := Finset.mem_filter.2 ⟨hc, p, hp, hd⟩
    refine ⟨r ⟨c, c1⟩, Finset.mem_image.2 ⟨⟨c, c1⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have h := rn ⟨c, c1⟩
    have t := norm_sub_le_norm_sub_add_norm_sub (E p) c (E (r ⟨c, c1⟩))
    rw [norm_sub_rev c] at t
    linarith
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hσ)
    exact rΩ c
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨σ, hσ, _⟩ := cov p hp
    exact ⟨σ, hσ⟩
  · have h1 : N.card ≤ s0.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_attach]
      exact Finset.card_filter_le _ _
    refine (show (N.card : ℝ) ≤ s0.card by exact_mod_cast h1).trans (card0.trans_eq ?_)
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      ← add_mul]
    congr 1
    field_simp
    ring
  · intro p hp
    obtain ⟨σ, hσ, hd⟩ := cov p hp
    refine ⟨σ, hσ, ?_⟩
    have h := dist p σ
    have h2 : ‖E p - E σ‖ ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have a := sqn_nonneg (p.1 - σ.1)
    have b : 0 ≤ sqn (p.2 - σ.2) / n := div_nonneg (sqn_nonneg _) m0.le
    refine ⟨by linarith, ?_⟩
    rw [← div_le_iff₀ m0]
    linarith

/-! ### The pieces of the interpolation -/

attribute [local irreducible] energy resid turn best

lemma sqn_four {a b : Type} [Fintype a] [Fintype b] (A B C D : Matrix a b ℝ) :
    sqn (A + B - C + D) ≤ 4 * (sqn A + sqn B + sqn C + sqn D) := by
  have e : A + B - C + D = (A + B) + (-C + D) := by abel
  rw [e]
  have h1 := sqn_add_le (A + B) (-C + D)
  have h2 := sqn_add_le A B
  have h3 := sqn_add_le (-C) D
  rw [sqn_neg] at h3
  linarith

lemma ae_det {s : Type} [Fintype s] [DecidableEq s] (M : Matrix s s ℝ) :
    ∀ᵐ ζ : ℝ, (M + ζ • (1 : Matrix s s ℝ)).det ≠ 0 := by
  have sub : {ζ : ℝ | ¬(M + ζ • (1 : Matrix s s ℝ)).det ≠ 0} ⊆ ((-M).charpoly.roots.toFinset) := by
    intro ζ h
    simp only [mem_ofPred_eq, not_not] at h
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (charpoly_monic (-M)).ne_zero, Polynomial.IsRoot.def, eval_charpoly]
    have e : scalar s ζ - -M = M + ζ • (1 : Matrix s s ℝ) := by
      rw [sub_neg_eq_add, add_comm, scalar_apply, smul_one_eq_diagonal]
    rw [e]
    exact h
  rw [ae_iff]
  exact measure_mono_null sub (Finset.measure_zero _ _)

lemma shrink {a b : Type} [Fintype a] [Fintype b] {x : ℝ} (hx : |x| ≤ 1) (A : Matrix a b ℝ) :
    sqn (x • A) ≤ sqn A := by
  rw [sqn_smul]
  refine mul_le_of_le_one_left (sqn_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hx

/-- Averaging a pointwise inequality over two independent sources. -/
lemma average {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z] (μ : Measure A)
    (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : A → ℝ) (t : Z → ℝ)
    (U : A × Z → ℝ) (iE : Integrable E μ) (it : Integrable t ν) (iU : Integrable U (μ.prod ν))
    {β c0 c1 M : ℝ} (h : ∀ᵐ q ∂(μ.prod ν), β * E q.1 ≤ c0 + 2 * t q.2 + c1 * U q)
    (hU : ∫ q, U q ∂(μ.prod ν) ≤ M) (c1nn : 0 ≤ c1) :
    β * ∫ a, E a ∂μ ≤ c0 + 2 * ∫ z, t z ∂ν + c1 * M := by
  have l : Integrable (fun q : A × Z => β * E q.1) (μ.prod ν) := (iE.comp_fst ν).const_mul _
  have r1 : Integrable (fun q : A × Z => c0 + 2 * t q.2) (μ.prod ν) :=
    (integrable_const _).add ((it.comp_snd μ).const_mul _)
  have r2 : Integrable (fun q : A × Z => c0 + 2 * t q.2 + c1 * U q) (μ.prod ν) :=
    r1.add (iU.const_mul _)
  have tot := integral_mono_ae l r2 h
  rw [integral_add r1 (iU.const_mul _),
    integral_add (integrable_const _) ((it.comp_snd μ).const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fun_fst E, integral_fun_snd t, probReal_univ, probReal_univ, one_smul,
    one_smul] at tot
  have := mul_le_mul_of_nonneg_left hU c1nn
  linarith

section pieces

variable {S m d s : Type} [Fintype S] [Nonempty S] [Fintype m] [Fintype d] [Fintype s]
  [DecidableEq s]

omit [Nonempty S] [Fintype d] [DecidableEq s] in
lemma apart_bounds {p : S → ℝ} (p0 : ∀ σ, 0 ≤ p σ) (p1 : ∑ σ, p σ = 1) (far : S → S → Prop)
    [DecidableRel far] : 0 ≤ apart p far ∧ apart p far ≤ 1 := by
  have pt : ∀ σ τ, 0 ≤ p σ * p τ * (if far σ τ then (1 : ℝ) else 0) ∧
      p σ * p τ * (if far σ τ then (1 : ℝ) else 0) ≤ p σ * p τ := fun σ τ => by
    have := mul_nonneg (p0 σ) (p0 τ)
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  unfold apart
  refine ⟨Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => (pt σ τ).1, ?_⟩
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => (pt σ τ).2).trans_eq ?_
  rw [← Finset.sum_mul_sum, p1, mul_one]

/-- The log of the partition sum, as a function of the three fixed blocks. -/
noncomputable def blk (β : ℝ) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (T : S → ℝ) (ζ : ℝ) (M : Matrix m s ℝ) (X : Matrix m d ℝ) (N : Matrix d s ℝ) : ℝ :=
  lz β T (fun σ => M * R + X * Q σ - Y σ) (fun σ => Nᵀ * Q σ + ζ • 1)

/-- A constant for the growth of one state. -/
noncomputable def cst (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (σ : S) : ℝ := size R + size (Q σ) + size (Y σ)

/-- The smallest energy of the finished field. -/
noncomputable def lowE (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (ζ : ℝ) (p : Matrix m s ℝ × Matrix d s ℝ) : ℝ :=
  low fun σ => energy (p.1 * R - Y σ) (p.2ᵀ * Q σ + ζ • 1)

/-- The smallest misfit of the data field. -/
noncomputable def lowX (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (X : Matrix m d ℝ) : ℝ :=
  low fun σ => sqn (X * Q σ - Y σ)

/-- The effects built from the fixed blocks. -/
noncomputable def aff (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (a b : ℝ) (o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) (σ : S) : Matrix m s ℝ :=
  (a • o.1) * R + (b • o.2.1) * Q σ - Y σ

/-- The frame blocks built from the fixed blocks. -/
noncomputable def frm (Q : S → Matrix d s ℝ) (a ζ : ℝ)
    (o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) (σ : S) : Matrix s s ℝ :=
  (a • o.2.2)ᵀ * Q σ + ζ • 1

/-- The error term of one step. -/
noncomputable def err (β γ τ : ℝ) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far] (T : S → ℝ) (a b ζ η : ℝ)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) : ℝ :=
  top (fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R)) *
    (2 * γ + 3 * τ * apart (gib β T (fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R))
      (frm Q a ζ p.1)) far)

/-- The bound on the largest norm in terms of operator norms. -/
noncomputable def opb (τ Cy : ℝ) (Fs : Matrix m s ℝ → ℝ) (Fd : Matrix m d ℝ → ℝ)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) : ℝ :=
  4 * (τ * (Fs p.1.1 + Fs p.2 + Fd p.1.2.1) + Cy)

omit [Nonempty S] [Fintype S] [DecidableEq s] in
lemma cst_nonneg (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (σ : S) :
    0 ≤ cst R Q Y σ := by
  unfold cst
  have := size_nonneg R
  have := size_nonneg (Q σ)
  have := size_nonneg (Y σ)
  positivity

omit [Nonempty S] [Fintype S] [DecidableEq s] in
lemma size_aff (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (σ : S)
    (M : Matrix m s ℝ) (X : Matrix m d ℝ) :
    size (M * R + X * Q σ - Y σ) ≤ cst R Q Y σ * ((1 + size M) * (1 + size X)) := by
  have a1 := size_add (M * R + X * Q σ) (-(Y σ))
  rw [← sub_eq_add_neg] at a1
  have a2 := size_add (M * R) (X * Q σ)
  have a3 := size_mul_le M R
  have a4 := size_mul_le X (Q σ)
  have a5 : size (-(Y σ)) = size (Y σ) := by
    have h := size_smul (-1 : ℝ) (Y σ)
    rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h
  have mz := size_nonneg M
  have xz := size_nonneg X
  have rz := size_nonneg R
  have qz := size_nonneg (Q σ)
  have yz := size_nonneg (Y σ)
  have b1 : size M * size R ≤ size R * ((1 + size M) * (1 + size X)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith)
      (le_mul_of_one_le_right (by linarith) (by linarith))) rz
  have b2 : size X * size (Q σ) ≤ size (Q σ) * ((1 + size M) * (1 + size X)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (by linarith))) qz
  have b3 : size (Y σ) ≤ size (Y σ) * ((1 + size M) * (1 + size X)) :=
    le_mul_of_one_le_right yz (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have e : cst R Q Y σ * ((1 + size M) * (1 + size X)) =
      size R * ((1 + size M) * (1 + size X)) + size (Q σ) * ((1 + size M) * (1 + size X)) +
        size (Y σ) * ((1 + size M) * (1 + size X)) := by
    unfold cst
    ring
  linarith

lemma continuous_blk (β : ℝ) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (T : S → ℝ) (ζ : ℝ) :
    Continuous fun p : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      blk β R Q Y T ζ p.1 p.2.1 p.2.2 := by
  unfold blk
  refine continuous_lz β T
    (A := fun (p : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) σ => p.1 * R + p.2.1 * Q σ - Y σ)
    (D := fun (p : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) σ => p.2.2ᵀ * Q σ + ζ • 1)
    (fun σ => ?_) fun σ => ?_
  · fun_prop
  · fun_prop

/-- The growth constant of the log of the partition sum. -/
noncomputable def bcst (β : ℝ) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    (T : S → ℝ) : ℝ :=
  log (Fintype.card S) + β / 2 * (∑ σ, cst R Q Y σ ^ 2) + ∑ σ, |T σ|

omit [DecidableEq s] in
lemma bcst_nonneg {β : ℝ} (β0 : 0 ≤ β) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) (T : S → ℝ) : 0 ≤ bcst β R Q Y T := by
  have lS : 0 ≤ log (Fintype.card S) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have sq0 : 0 ≤ β / 2 * (∑ σ, cst R Q Y σ ^ 2) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have : 0 ≤ ∑ σ, |T σ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold bcst
  linarith

lemma blk_bound {β : ℝ} (β0 : 0 ≤ β) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) (T : S → ℝ) (ζ : ℝ) (M : Matrix m s ℝ) (X : Matrix m d ℝ)
    (N : Matrix d s ℝ) : ‖blk β R Q Y T ζ M X N‖ ≤ bcst β R Q Y T * (wt M * wt X) := by
  have lS : 0 ≤ log (Fintype.card S) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [Real.norm_eq_abs]
  unfold blk
  refine (abs_lz_le β0 _ _ _).trans ?_
  have w1 : 1 ≤ wt M * wt X := one_le_mul_of_one_le_of_one_le (one_le_wt M) (one_le_wt X)
  have each : ∀ σ, sqn (M * R + X * Q σ - Y σ) ≤ cst R Q Y σ ^ 2 * (wt M * wt X) := fun σ => by
    refine (sqn_le_size _).trans ((pow_le_pow_left₀ (size_nonneg _)
      (size_aff R Q Y σ M X) 2).trans_eq ?_)
    unfold wt
    ring
  have s1 : β / 2 * (∑ σ, sqn (M * R + X * Q σ - Y σ)) ≤
      β / 2 * (∑ σ, cst R Q Y σ ^ 2) * (wt M * wt X) := by
    rw [mul_assoc, Finset.sum_mul Finset.univ (fun σ => cst R Q Y σ ^ 2)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => each σ) (by linarith)
  have s2 := le_mul_of_one_le_right lS w1
  have s3 : ∑ σ, |T σ| ≤ (∑ σ, |T σ|) * (wt M * wt X) :=
    le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) w1
  have e : bcst β R Q Y T * (wt M * wt X) = log (Fintype.card S) * (wt M * wt X) +
      β / 2 * (∑ σ, cst R Q Y σ ^ 2) * (wt M * wt X) + (∑ σ, |T σ|) * (wt M * wt X) := by
    unfold bcst
    ring
  linarith

/-! #### The growth of the effects -/

omit [Nonempty S] [DecidableEq s] in
lemma moment6 (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Integrable (fun o => (1 + ∑ σ, size (aff R Q Y a b o σ)) ^ 6) (pi3 m d s) ∧
      ∫ o, (1 + ∑ σ, size (aff R Q Y a b o σ)) ^ 6 ∂(pi3 m d s) ≤
        (1 + ∑ σ, cst R Q Y σ) ^ 6 *
          ((∫ G, (1 + size G) ^ 6 ∂(gmat m s)) * ∫ X, (1 + size X) ^ 6 ∂(gmat m d)) := by
  have h0 : ∀ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ,
      0 ≤ 1 + ∑ σ, size (aff R Q Y a b o σ) := fun o => by
    have : 0 ≤ ∑ σ, size (aff R Q Y a b o σ) := Finset.sum_nonneg fun _ _ => size_nonneg _
    linarith
  have hle : ∀ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ,
      (1 + ∑ σ, size (aff R Q Y a b o σ)) ^ 6 ≤
        (1 + ∑ σ, cst R Q Y σ) ^ 6 * ((1 + size o.1) ^ 6 * (1 + size o.2.1) ^ 6) := by
    intro o
    have w1 : 1 ≤ (1 + size o.1) * (1 + size o.2.1) :=
      one_le_mul_of_one_le_of_one_le (by linarith [size_nonneg o.1])
        (by linarith [size_nonneg o.2.1])
    have each : ∀ σ, size (aff R Q Y a b o σ) ≤
        cst R Q Y σ * ((1 + size o.1) * (1 + size o.2.1)) := fun σ => by
      unfold aff
      refine (size_aff R Q Y σ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (cst_nonneg R Q Y σ))
      have s1 : size (a • o.1) ≤ size o.1 := by
        rw [size_smul]
        exact mul_le_of_le_one_left (size_nonneg _) ha
      have s2 : size (b • o.2.1) ≤ size o.2.1 := by
        rw [size_smul]
        exact mul_le_of_le_one_left (size_nonneg _) hb
      exact mul_le_mul (by linarith) (by linarith)
        (by linarith [size_nonneg (b • o.2.1)]) (by linarith [size_nonneg o.1])
    have tot : 1 + ∑ σ, size (aff R Q Y a b o σ) ≤
        (1 + ∑ σ, cst R Q Y σ) * ((1 + size o.1) * (1 + size o.2.1)) := by
      rw [add_mul, one_mul, Finset.sum_mul Finset.univ (cst R Q Y)]
      exact add_le_add w1 (Finset.sum_le_sum fun σ _ => each σ)
    refine (pow_le_pow_left₀ (h0 o) tot 6).trans_eq ?_
    rw [mul_pow, mul_pow]
  have idom : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      (1 + ∑ σ, cst R Q Y σ) ^ 6 * ((1 + size o.1) ^ 6 * (1 + size o.2.1) ^ 6)) (pi3 m d s) :=
    ((mom6 m s).mul_prod ((mom6 m d).comp_fst (gmat d s))).const_mul _
  have ch : Continuous fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      1 + ∑ σ, size (aff R Q Y a b o σ) := by
    refine continuous_const.add (continuous_finsetSum _ fun σ _ => continuous_size.comp ?_)
    unfold aff
    fun_prop
  have ih : Integrable (fun o => (1 + ∑ σ, size (aff R Q Y a b o σ)) ^ 6) (pi3 m d s) := by
    refine idom.mono' (ch.pow 6).aestronglyMeasurable (Filter.Eventually.of_forall fun o => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (h0 o) _)]
    exact hle o
  refine ⟨ih, (integral_mono ih idom hle).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  unfold pi3
  rw [integral_prod_mul (fun G : Matrix m s ℝ => (1 + size G) ^ 6)
    (fun q : Matrix m d ℝ × Matrix d s ℝ => (1 + size q.1) ^ 6),
    integral_fun_fst (fun X : Matrix m d ℝ => (1 + size X) ^ 6), probReal_univ, one_smul]

/-! #### The error term -/

omit [Fintype m] [Fintype d] [Fintype s] [DecidableEq s] in
lemma opb_nonneg {τ Cy : ℝ} (τ0 : 0 ≤ τ) (Cy0 : 0 ≤ Cy) {Fs : Matrix m s ℝ → ℝ}
    {Fd : Matrix m d ℝ → ℝ} (Fs0 : ∀ X, 0 ≤ Fs X) (Fd0 : ∀ X, 0 ≤ Fd X)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) :
    0 ≤ opb τ Cy Fs Fd p := by
  unfold opb
  have := Fs0 p.1.1
  have := Fs0 p.2
  have := Fd0 p.1.2.1
  positivity

omit [DecidableEq s] in
lemma opb_integral {τ Cy : ℝ} (τ0 : 0 ≤ τ) {Fs : Matrix m s ℝ → ℝ} {Fd : Matrix m d ℝ → ℝ}
    (iFs : Integrable Fs (gmat m s)) (iFd : Integrable Fd (gmat m d))
    (eFs : ∫ X, Fs X ∂(gmat m s) ≤ 64 * (Fintype.card m + Fintype.card s))
    (eFd : ∫ X, Fd X ∂(gmat m d) ≤ 64 * (Fintype.card m + Fintype.card d)) :
    Integrable (opb (d := d) τ Cy Fs Fd) ((pi3 m d s).prod (gmat m s)) ∧
      ∫ p, opb τ Cy Fs Fd p ∂((pi3 m d s).prod (gmat m s)) ≤
        4 * (τ * (2 * (64 * (Fintype.card m + Fintype.card s)) +
          64 * (Fintype.card m + Fintype.card d)) + Cy) := by
  have i1 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      Fs p.1.1) ((pi3 m d s).prod (gmat m s)) :=
    (iFs.comp_fst ((gmat m d).prod (gmat d s))).comp_fst (gmat m s)
  have i2 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      Fs p.2) ((pi3 m d s).prod (gmat m s)) := iFs.comp_snd (pi3 m d s)
  have i3 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      Fd p.1.2.1) ((pi3 m d s).prod (gmat m s)) :=
    ((iFd.comp_fst (gmat d s)).comp_snd (gmat m s)).comp_fst (gmat m s)
  have i12 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      Fs p.1.1 + Fs p.2) ((pi3 m d s).prod (gmat m s)) := i1.add i2
  have i123 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      Fs p.1.1 + Fs p.2 + Fd p.1.2.1) ((pi3 m d s).prod (gmat m s)) := i12.add i3
  have i4 : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ =>
      τ * (Fs p.1.1 + Fs p.2 + Fd p.1.2.1) + Cy) ((pi3 m d s).prod (gmat m s)) :=
    (i123.const_mul τ).add (integrable_const _)
  have iTb : Integrable (opb (d := d) τ Cy Fs Fd) ((pi3 m d s).prod (gmat m s)) :=
    i4.const_mul 4
  refine ⟨iTb, ?_⟩
  have e1 : ∫ p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ, Fs p.1.1
      ∂((pi3 m d s).prod (gmat m s)) = ∫ G, Fs G ∂(gmat m s) := by
    rw [integral_fun_fst (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => Fs o.1),
      probReal_univ, one_smul]
    unfold pi3
    rw [integral_fun_fst Fs, probReal_univ, one_smul]
  have e2 : ∫ p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ, Fs p.2
      ∂((pi3 m d s).prod (gmat m s)) = ∫ G, Fs G ∂(gmat m s) := by
    rw [integral_fun_snd Fs, probReal_univ, one_smul]
  have e3 : ∫ p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ, Fd p.1.2.1
      ∂((pi3 m d s).prod (gmat m s)) = ∫ X, Fd X ∂(gmat m d) := by
    rw [integral_fun_fst (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => Fd o.2.1),
      probReal_univ, one_smul]
    unfold pi3
    rw [integral_fun_snd (fun q : Matrix m d ℝ × Matrix d s ℝ => Fd q.1), probReal_univ,
      one_smul, integral_fun_fst Fd, probReal_univ, one_smul]
  have eq : ∫ p, opb (d := d) τ Cy Fs Fd p ∂((pi3 m d s).prod (gmat m s)) =
      4 * (τ * ((∫ G, Fs G ∂(gmat m s)) + (∫ G, Fs G ∂(gmat m s)) +
        ∫ X, Fd X ∂(gmat m d)) + Cy) := by
    unfold opb
    rw [integral_const_mul, integral_add (i123.const_mul τ) (integrable_const _),
      integral_const_mul, integral_add i12 i3, integral_add i1 i2, e1, e2, e3, integral_const,
      probReal_univ, one_smul]
  rw [eq]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ τ0
  linarith

omit [DecidableEq s] in
lemma top_aff (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) {τ Cy : ℝ}
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fs : Matrix m s ℝ → ℝ} {Fd : Matrix m d ℝ → ℝ}
    (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ)
    (XQ : ∀ (X : Matrix m d ℝ) σ, sqn (X * Q σ) ≤ Fd X * τ) {a b η : ℝ} (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hη : |η| ≤ 1)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) :
    top (fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R)) ≤ opb τ Cy Fs Fd p := by
  refine Finset.sup'_le _ _ fun σ _ => ?_
  unfold aff
  refine (sqn_four _ _ _ _).trans ?_
  have a1 : sqn ((a • p.1.1) * R) ≤ Fs p.1.1 * τ := by
    rw [Matrix.smul_mul]
    exact (shrink ha _).trans (GR _)
  have a2 : sqn ((b • p.1.2.1) * Q σ) ≤ Fd p.1.2.1 * τ := by
    rw [Matrix.smul_mul]
    exact (shrink hb _).trans (XQ _ _)
  have a3 : sqn (η • (p.2 * R)) ≤ Fs p.2 * τ := (shrink hη _).trans (GR _)
  have e : τ * (Fs p.1.1 + Fs p.2 + Fd p.1.2.1) =
      Fs p.1.1 * τ + Fs p.2 * τ + Fd p.1.2.1 * τ := by ring
  unfold opb
  rw [e]
  linarith [hY σ]

lemma err_nonneg {β γ τ : ℝ} (γ0 : 0 ≤ γ) (τ0 : 0 ≤ τ) (R : Matrix s s ℝ)
    (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far]
    (T : S → ℝ) (a b ζ η : ℝ)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) :
    0 ≤ err β γ τ R Q Y far T a b ζ η p := by
  unfold err
  have h := (apart_bounds (pr_nonneg (height β T
    (fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R)) (frm Q a ζ p.1)) (w := fun _ => (1 : ℝ))
    fun _ => one_pos) (pr_sum _ (w := fun _ => (1 : ℝ)) fun _ => one_pos) far).1
  have := mul_nonneg (by linarith : 0 ≤ 3 * τ) h
  exact mul_nonneg (top_nonneg _) (by
    unfold gib
    linarith)

lemma err_le {β γ τ Cy : ℝ} (γ0 : 0 ≤ γ) (τ0 : 0 ≤ τ) (Cy0 : 0 ≤ Cy) (R : Matrix s s ℝ)
    (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far]
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fs : Matrix m s ℝ → ℝ} {Fd : Matrix m d ℝ → ℝ}
    (Fs0 : ∀ X, 0 ≤ Fs X) (Fd0 : ∀ X, 0 ≤ Fd X)
    (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ)
    (XQ : ∀ (X : Matrix m d ℝ) σ, sqn (X * Q σ) ≤ Fd X * τ) (T : S → ℝ) {a b ζ η : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hη : |η| ≤ 1)
    (p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) :
    err β γ τ R Q Y far T a b ζ η p ≤ opb τ Cy Fs Fd p * (2 * γ + 3 * τ) := by
  unfold err
  have h := apart_bounds (pr_nonneg (height β T
    (fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R)) (frm Q a ζ p.1)) (w := fun _ => (1 : ℝ))
    fun _ => one_pos) (pr_sum _ (w := fun _ => (1 : ℝ)) fun _ => one_pos) far
  have k0 : 0 ≤ 3 * τ := by linarith
  have := mul_le_of_le_one_right k0 h.2
  have := mul_nonneg k0 h.1
  refine mul_le_mul (top_aff R Q Y hY GR XQ ha hb hη p) ?_ ?_ (opb_nonneg τ0 Cy0 Fs0 Fd0 p)
  · unfold gib
    linarith
  · unfold gib
    linarith

lemma continuous_gib_joint {X : Type*} [TopologicalSpace X] (β : ℝ) {T : X → S → ℝ}
    {A : X → S → Matrix m s ℝ} {D : X → S → Matrix s s ℝ} (hT : ∀ σ, Continuous fun x => T x σ)
    (hA : ∀ σ, Continuous fun x => A x σ) (hD : ∀ σ, Continuous fun x => D x σ) (σ : S) :
    Continuous fun x => gib β (T x) (A x) (D x) σ := by
  have h : ∀ τ, Continuous fun x => height β (T x) (A x) (D x) τ := fun τ =>
    (continuous_const.mul (continuous_energy.comp ((hA τ).prodMk (hD τ)))).add (hT τ)
  unfold gib pr total
  refine Continuous.div (continuous_const.mul (h σ).rexp)
    (continuous_finsetSum _ fun τ _ => continuous_const.mul (h τ).rexp) fun x => ?_
  exact (total_pos (height β (T x) (A x) (D x)) (w := fun _ => (1 : ℝ)) fun _ => one_pos).ne'

lemma continuous_err {X : Type*} [TopologicalSpace X] (β γ τ : ℝ) (R : Matrix s s ℝ)
    (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far]
    {T : X → S → ℝ} (a b η : ℝ) {ζ : X → ℝ}
    {p : X → (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ}
    (cT : ∀ σ, Continuous fun x => T x σ) (cζ : Continuous ζ) (cp : Continuous p) :
    Continuous fun x => err β γ τ R Q Y far (T x) a b (ζ x) η (p x) := by
  have cA : ∀ σ, Continuous fun x => aff R Q Y a b (p x).1 σ + η • ((p x).2 * R) := fun σ => by
    unfold aff
    fun_prop
  have cD : ∀ σ, Continuous fun x => frm Q a (ζ x) (p x).1 σ := fun σ => by
    unfold frm
    fun_prop
  unfold err
  refine Continuous.mul ?_ (continuous_const.add (continuous_const.mul ?_))
  · refine Continuous.finset_sup'_apply _ fun σ _ => ?_
    unfold sqn
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((cA σ).matrix_elem i j).pow 2
  · unfold apart
    have cg : ∀ σ, Continuous fun x =>
        gib β (T x) (fun σ => aff R Q Y a b (p x).1 σ + η • ((p x).2 * R))
          (frm Q a (ζ x) (p x).1) σ := fun σ =>
      continuous_gib_joint β cT cA cD σ
    exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
      ((cg σ).mul (cg τ)).mul continuous_const

attribute [local irreducible] err opb aff frm

/-! #### The end points -/

omit [DecidableEq s] in
lemma continuous_lowE [DecidableEq s] (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) :
    Continuous fun q : ℝ × (Matrix m s ℝ × Matrix d s ℝ) => lowE R Q Y q.1 q.2 := by
  unfold lowE
  refine continuous_low fun σ => ?_
  have c1 : Continuous fun q : ℝ × (Matrix m s ℝ × Matrix d s ℝ) => q.2.1 * R - Y σ := by
    fun_prop
  have c2 : Continuous fun q : ℝ × (Matrix m s ℝ × Matrix d s ℝ) =>
      q.2.2ᵀ * Q σ + q.1 • (1 : Matrix s s ℝ) := by
    fun_prop
  exact continuous_energy.comp (c1.prodMk c2)

lemma lowE_bounds (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) {τ Cy : ℝ}
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fs : Matrix m s ℝ → ℝ}
    (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ) (ζ : ℝ)
    (p : Matrix m s ℝ × Matrix d s ℝ) : 0 ≤ lowE R Q Y ζ p ∧ lowE R Q Y ζ p ≤ Fs p.1 * τ + Cy := by
  set σ₀ : S := Classical.arbitrary S
  unfold lowE
  refine ⟨le_low fun _ => energy_nonneg _ _, (low_le _ σ₀).trans
    ((energy_le_self _ _).trans ?_)⟩
  have h := sqn_add_le (p.1 * R) (-(Y σ₀))
  rw [← sub_eq_add_neg, sqn_neg] at h
  linarith [GR p.1, hY σ₀]

attribute [local irreducible] lowE

lemma integrable_lowE (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    {τ Cy : ℝ} (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fs : Matrix m s ℝ → ℝ}
    (iFs : Integrable Fs (gmat m s)) (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ) (ζ : ℝ) :
    Integrable (lowE R Q Y ζ) ((gmat m s).prod (gmat d s)) := by
  have dom : Integrable (fun p : Matrix m s ℝ × Matrix d s ℝ => Fs p.1 * τ + Cy)
      ((gmat m s).prod (gmat d s)) :=
    ((iFs.comp_fst (gmat d s)).mul_const τ).add (integrable_const _)
  refine dom.mono' ((continuous_lowE R Q Y).comp
    (Continuous.prodMk_right ζ)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have h := lowE_bounds R Q Y hY GR ζ p
  rw [Real.norm_of_nonneg h.1]
  exact h.2

lemma integrable_meanE (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ)
    {τ Cy : ℝ} (τ0 : 0 ≤ τ) (Cy0 : 0 ≤ Cy) (hY : ∀ σ, sqn (Y σ) ≤ Cy)
    {Fs : Matrix m s ℝ → ℝ} (Fs0 : ∀ X, 0 ≤ Fs X) (iFs : Integrable Fs (gmat m s))
    (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun ζ => ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))) μ := by
  have dom : Integrable (fun p : Matrix m s ℝ × Matrix d s ℝ => Fs p.1 * τ + Cy)
      ((gmat m s).prod (gmat d s)) :=
    ((iFs.comp_fst (gmat d s)).mul_const τ).add (integrable_const _)
  have i : ∀ ζ, Integrable (lowE R Q Y ζ) ((gmat m s).prod (gmat d s)) := fun ζ =>
    integrable_lowE R Q Y hY iFs GR ζ
  have hc : ∀ p : Matrix m s ℝ × Matrix d s ℝ, Continuous fun ζ => lowE R Q Y ζ p := fun p =>
    Continuous.comp (g := fun q : ℝ × (Matrix m s ℝ × Matrix d s ℝ) => lowE R Q Y q.1 q.2)
      (f := fun ζ : ℝ => (ζ, p)) (continuous_lowE R Q Y) (Continuous.prodMk_left p)
  have c : Continuous fun ζ => ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s)) := by
    refine cont_int (f := fun ζ p => lowE R Q Y ζ p) (g := fun _ => 1)
      (b := fun p : Matrix m s ℝ × Matrix d s ℝ => Fs p.1 * τ + Cy) continuous_const (fun _ => zero_le_one) dom
      (fun p => add_nonneg (mul_nonneg (Fs0 _) τ0) Cy0)
      (fun ζ => (i ζ).aestronglyMeasurable)
      hc fun ζ p => ?_
    have h := lowE_bounds R Q Y hY GR ζ p
    rw [one_mul, Real.norm_of_nonneg h.1]
    exact h.2
  refine (integrable_const (∫ p : Matrix m s ℝ × Matrix d s ℝ, (Fs p.1 * τ + Cy)
    ∂((gmat m s).prod (gmat d s)))).mono' c.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun p => (lowE_bounds R Q Y hY GR ζ p).1)]
  exact integral_mono (i ζ) dom fun p => (lowE_bounds R Q Y hY GR ζ p).2

omit [DecidableEq s] in
lemma integrable_lowX (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) {τ Cy : ℝ}
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fd : Matrix m d ℝ → ℝ} (iFd : Integrable Fd (gmat m d))
    (XQ : ∀ (X : Matrix m d ℝ) σ, sqn (X * Q σ) ≤ Fd X * τ) :
    Integrable (lowX Q Y) (gmat m d) := by
  set σ₀ : S := Classical.arbitrary S
  have mnX : ∀ X : Matrix m d ℝ, 0 ≤ lowX Q Y X ∧ lowX Q Y X ≤ 2 * (Fd X * τ + Cy) := by
    intro X
    unfold lowX
    refine ⟨le_low fun _ => sqn_nonneg _, (low_le _ σ₀).trans ?_⟩
    have h := sqn_add_le (X * Q σ₀) (-(Y σ₀))
    rw [← sub_eq_add_neg, sqn_neg] at h
    linarith [XQ X σ₀, hY σ₀]
  have cmn : Continuous (lowX Q Y) := by
    unfold lowX
    refine continuous_low fun σ => ?_
    have c : Continuous fun X : Matrix m d ℝ => X * Q σ - Y σ := by fun_prop
    unfold sqn
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (c.matrix_elem i j).pow 2
  refine (((iFd.mul_const τ).add (integrable_const Cy)).const_mul 2).mono'
    cmn.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (mnX X).1]
  exact (mnX X).2

lemma end_bound {β : ℝ} (β0 : 0 ≤ β) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) (T : S → ℝ) (ζ : ℝ) {t : ℝ} (hz : ∀ σ, |T σ| ≤ t)
    (iE : Integrable (lowE R Q Y ζ) ((gmat m s).prod (gmat d s)))
    (iX : Integrable (lowX Q Y) (gmat m d)) :
    (∫ o, blk β R Q Y T ζ o.1 0 o.2.2 ∂(pi3 m d s)) -
        (∫ o, blk β R Q Y T ζ 0 o.2.1 0 ∂(pi3 m d s)) ≤
      log (Fintype.card S) + 2 * t - β * (∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))) +
        β / 2 * ∫ X, lowX Q Y X ∂(gmat m d) := by
  have i1 := integrable_three (F := blk β R Q Y T ζ) (u := 1) (v := 0) (w := 1)
    (continuous_blk β R Q Y T ζ) (bcst_nonneg β0 R Q Y T) (blk_bound β0 R Q Y T ζ)
    (by rw [abs_one]) (by rw [abs_zero]; exact zero_le_one)
  have i0 := integrable_three (F := blk β R Q Y T ζ) (u := 0) (v := 1) (w := 0)
    (continuous_blk β R Q Y T ζ) (bcst_nonneg β0 R Q Y T) (blk_bound β0 R Q Y T ζ)
    (by rw [abs_zero]; exact zero_le_one) (by rw [abs_one])
  simp only [one_smul, zero_smul] at i0 i1
  have q : Measure.QuasiMeasurePreserving
      (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => (o.1, o.2.2)) (pi3 m d s)
      ((gmat m s).prod (gmat d s)) := by
    unfold pi3
    exact (MeasureTheory.MeasurePreserving.prod (MeasurePreserving.id (gmat m s))
      (measurePreserving_snd (μ := gmat m d) (ν := gmat d s))).quasiMeasurePreserving
  have mp : MeasurePreserving
      (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => (o.1, o.2.2)) (pi3 m d s)
      ((gmat m s).prod (gmat d s)) := by
    unfold pi3
    exact MeasureTheory.MeasurePreserving.prod (MeasurePreserving.id (gmat m s))
      (measurePreserving_snd (μ := gmat m d) (ν := gmat d s))
  have gH : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      lowE R Q Y ζ (o.1, o.2.2)) (pi3 m d s) := mp.integrable_comp_of_integrable iE
  have gHe : ∫ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ, lowE R Q Y ζ (o.1, o.2.2)
      ∂(pi3 m d s) = ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s)) := by
    rw [← mp.map_eq]
    refine (integral_map mp.measurable.aemeasurable ?_).symm
    rw [mp.map_eq]
    exact iE.aestronglyMeasurable
  have gX : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => lowX Q Y o.2.1)
      (pi3 m d s) := (iX.comp_fst (gmat d s)).comp_snd (gmat m s)
  have gXe : ∫ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ, lowX Q Y o.2.1 ∂(pi3 m d s) =
      ∫ X, lowX Q Y X ∂(gmat m d) := by
    unfold pi3
    rw [integral_fun_snd (fun q : Matrix m d ℝ × Matrix d s ℝ => lowX Q Y q.1), probReal_univ,
      one_smul, integral_fun_fst (lowX Q Y), probReal_univ, one_smul]
  have up : ∀ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ, blk β R Q Y T ζ o.1 0 o.2.2 ≤
      log (Fintype.card S) + t - β * lowE R Q Y ζ (o.1, o.2.2) := by
    intro o
    have eA : (fun σ => o.1 * R + (0 : Matrix m d ℝ) * Q σ - Y σ) = fun σ => o.1 * R - Y σ := by
      funext σ
      rw [Matrix.zero_mul, add_zero]
    unfold blk lowE
    rw [eA]
    have h := (lz_bounds β T (fun σ => o.1 * R - Y σ) (fun σ => o.2.2ᵀ * Q σ + ζ • 1)
      (t := t) hz (e := low (fun σ => energy (o.1 * R - Y σ) (o.2.2ᵀ * Q σ + ζ • 1)))
      (fun σ => low_le (fun σ => energy (o.1 * R - Y σ) (o.2.2ᵀ * Q σ + ζ • 1)) σ)
      (σ₀ := Classical.arbitrary S) le_rfl (β0 := β0)).2
    linarith
  have lo : ∀ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ,
      -(β / 2 * lowX Q Y o.2.1) - t ≤ blk β R Q Y T ζ 0 o.2.1 0 := by
    intro o
    have eA : (fun σ => (0 : Matrix m s ℝ) * R + o.2.1 * Q σ - Y σ) =
        fun σ => o.2.1 * Q σ - Y σ := by
      funext σ
      rw [Matrix.zero_mul, zero_add]
    have eD : (fun σ => (0 : Matrix d s ℝ)ᵀ * Q σ + ζ • (1 : Matrix s s ℝ)) =
        fun _ => ζ • 1 := by
      funext σ
      rw [transpose_zero, Matrix.zero_mul, zero_add]
    unfold blk lowX
    rw [eA, eD]
    obtain ⟨σ1, h1⟩ := exists_low (fun σ => sqn (o.2.1 * Q σ - Y σ))
    have h := (lz_bounds β T (fun σ => o.2.1 * Q σ - Y σ) (fun _ => ζ • 1) (t := t) hz
      (e := 0) (fun σ => energy_nonneg _ _) (σ₀ := σ1)
      (e₀ := sqn (o.2.1 * Q σ1 - Y σ1) / 2) (energy_le_self _ _) (β0 := β0)).1
    rw [h1]
    have e : -β * (sqn (o.2.1 * Q σ1 - Y σ1) / 2) =
        -(β / 2 * sqn (o.2.1 * Q σ1 - Y σ1)) := by ring
    linarith
  have k1 : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      log (Fintype.card S) + t - β * lowE R Q Y ζ (o.1, o.2.2)) (pi3 m d s) :=
    (integrable_const _).sub (gH.const_mul _)
  have k0 : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      -(β / 2 * lowX Q Y o.2.1) - t) (pi3 m d s) :=
    ((gX.const_mul _).neg).sub (integrable_const _)
  have h1 := integral_mono i1 k1 up
  have h0 := integral_mono k0 i0 lo
  rw [integral_sub (integrable_const _) (gH.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, gHe] at h1
  rw [integral_sub (f := fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      -(β / 2 * lowX Q Y o.2.1)) (gX.const_mul _).neg (integrable_const _), integral_neg,
    integral_const_mul, gXe, integral_const, probReal_univ, one_smul] at h0
  linarith

/-! #### One step -/

lemma one_step {β γ τ C M6 t' η ζ : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t') (η0 : 0 ≤ η)
    (tη : t' + η ^ 2 ≤ 1) (C0 : 0 ≤ C) (R : Matrix s s ℝ) (Q : S → Matrix d s ℝ)
    (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far] (T : S → ℝ)
    (hstep : ∀ (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ), (∀ σ, IsUnit (D σ).det) →
      -(η ^ 2 * β * Fintype.card s * τ / 2) - β ^ 2 * η ^ 2 / 2 *
          (∫ G, top (fun σ => A σ + η • (G * R)) *
            (2 * γ + 3 * τ * apart (gib β T (fun σ => A σ + η • (G * R)) D) far) ∂(gmat m s)) -
        C * η ^ 3 * (1 + ∑ σ, size (A σ)) ^ 6 ≤
      (∫ G, ∫ H, lz β T (fun σ => A σ + η • (G * R)) (fun σ => D σ + η • (Hᵀ * Q σ))
          ∂(gmat d s) ∂(gmat m s)) -
        ∫ X, lz β T (fun σ => A σ + η • (X * Q σ)) D ∂(gmat m d))
    (hunit : ∀ᵐ N ∂(gmat d s), ∀ σ,
      IsUnit (√t' • (Nᵀ * Q σ) + ζ • (1 : Matrix s s ℝ)).det)
    (iW : Integrable (err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η)
      ((pi3 m d s).prod (gmat m s)))
    (i6 : Integrable (fun o => (1 + ∑ σ, size (aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ)) ^ 6)
      (pi3 m d s))
    (h6 : ∫ o, (1 + ∑ σ, size (aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ)) ^ 6 ∂(pi3 m d s) ≤
      M6) :
    -(η ^ 2 * β * Fintype.card s * τ / 2) -
        β ^ 2 * η ^ 2 / 2 * (∫ p, err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η p
          ∂((pi3 m d s).prod (gmat m s))) - C * η ^ 3 * M6 ≤
      (∫ o, blk β R Q Y T ζ (√(t' + η ^ 2) • o.1) (√(1 - (t' + η ^ 2)) • o.2.1)
          (√(t' + η ^ 2) • o.2.2) ∂(pi3 m d s)) -
        ∫ o, blk β R Q Y T ζ (√t' • o.1) (√(1 - t') • o.2.1) (√t' • o.2.2) ∂(pi3 m d s) := by
  have v0 : 0 ≤ 1 - t' - η ^ 2 := by linarith
  have η1 : η ≤ 1 := by nlinarith
  have abs1 : ∀ x : ℝ, x ≤ 1 → |√x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.2 hx
  have aη : |η| ≤ 1 := by rwa [abs_of_nonneg η0]
  have t1 : t' ≤ 1 := by nlinarith
  have cF := continuous_blk β R Q Y T ζ
  have B00 := bcst_nonneg β0 R Q Y T
  have bF := blk_bound β0 R Q Y T ζ
  have e1 := smooth_field (F := blk β R Q Y T ζ) cF B00 bF
    (u := √t') (v := √(1 - t' - η ^ 2)) (η := η) (u' := √(t' + η ^ 2))
    (abs1 _ t1) (abs1 _ (by nlinarith)) aη (abs1 _ tη)
    (by rw [sq_sqrt (by positivity), sq_sqrt t0])
  have e2 := smooth_data (F := blk β R Q Y T ζ) cF B00 bF
    (u := √t') (v := √(1 - t' - η ^ 2)) (w := √t') (η := η) (v' := √(1 - t'))
    (abs1 _ t1) (abs1 _ (by nlinarith)) aη (abs1 _ (by linarith))
    (by rw [sq_sqrt (by linarith), sq_sqrt v0]; ring)
  have ev : 1 - (t' + η ^ 2) = 1 - t' - η ^ 2 := by ring
  rw [ev, ← e1.2, ← e2.2, ← integral_sub e1.1 e2.1]
  have iV : Integrable (fun o => ∫ G, err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η (o, G)
      ∂(gmat m s)) (pi3 m d s) := iW.integral_prod_left
  have pt : ∀ᵐ o ∂(pi3 m d s),
      -(η ^ 2 * β * Fintype.card s * τ / 2) -
          β ^ 2 * η ^ 2 / 2 * (∫ G, err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η (o, G)
            ∂(gmat m s)) -
          C * η ^ 3 * (1 + ∑ σ, size (aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ)) ^ 6 ≤
        (∫ G, ∫ H, blk β R Q Y T ζ (√t' • o.1 + η • G) (√(1 - t' - η ^ 2) • o.2.1)
          (√t' • o.2.2 + η • H) ∂(gmat d s) ∂(gmat m s)) -
        ∫ X, blk β R Q Y T ζ (√t' • o.1) (√(1 - t' - η ^ 2) • o.2.1 + η • X) (√t' • o.2.2)
          ∂(gmat m d) := by
    have q : Measure.QuasiMeasurePreserving
        (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => o.2.2) (pi3 m d s)
        (gmat d s) := by
      unfold pi3
      exact Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
    filter_upwards [q.ae hunit] with o ho
    have unit : ∀ σ, IsUnit (frm Q (√t') ζ o σ).det := by
      intro σ
      unfold frm
      rw [transpose_smul, Matrix.smul_mul]
      exact ho σ
    have h := hstep (aff R Q Y (√t') (√(1 - t' - η ^ 2)) o) (frm Q (√t') ζ o) unit
    have eG : ∫ G, ∫ H, lz β T
          (fun σ => aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ + η • (G * R))
          (fun σ => frm Q (√t') ζ o σ + η • (Hᵀ * Q σ)) ∂(gmat d s) ∂(gmat m s) =
        ∫ G, ∫ H, blk β R Q Y T ζ (√t' • o.1 + η • G) (√(1 - t' - η ^ 2) • o.2.1)
          (√t' • o.2.2 + η • H) ∂(gmat d s) ∂(gmat m s) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
      unfold blk aff frm
      simp only
      congr 1
      · funext σ
        rw [Matrix.add_mul, Matrix.smul_mul η]
        abel
      · funext σ
        rw [transpose_add, transpose_smul η, Matrix.add_mul, Matrix.smul_mul η]
        abel
    have eX : ∫ X, lz β T
          (fun σ => aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ + η • (X * Q σ))
          (frm Q (√t') ζ o) ∂(gmat m d) =
        ∫ X, blk β R Q Y T ζ (√t' • o.1) (√(1 - t' - η ^ 2) • o.2.1 + η • X) (√t' • o.2.2)
          ∂(gmat m d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      unfold blk aff
      simp only
      congr 1
      · funext σ
        rw [Matrix.add_mul, Matrix.smul_mul η]
        abel
      · funext σ
        unfold frm
        rfl
    rw [eG, eX] at h
    unfold err
    exact h
  have j1 : Integrable (fun _ : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      -(η ^ 2 * β * Fintype.card s * τ / 2)) (pi3 m d s) := integrable_const _
  have j2 : Integrable (fun o => -(η ^ 2 * β * Fintype.card s * τ / 2) -
      β ^ 2 * η ^ 2 / 2 * ∫ G, err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η (o, G)
        ∂(gmat m s)) (pi3 m d s) := j1.sub (iV.const_mul _)
  have j3 : Integrable (fun o => -(η ^ 2 * β * Fintype.card s * τ / 2) -
      β ^ 2 * η ^ 2 / 2 * (∫ G, err β γ τ R Q Y far T (√t') (√(1 - t' - η ^ 2)) ζ η (o, G)
        ∂(gmat m s)) -
      C * η ^ 3 * (1 + ∑ σ, size (aff R Q Y (√t') (√(1 - t' - η ^ 2)) o σ)) ^ 6)
      (pi3 m d s) := j2.sub (i6.const_mul _)
  have big := integral_mono_ae j3 (e1.1.sub e2.1) pt
  rw [integral_sub j2 (i6.const_mul _), integral_sub j1 (iV.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    ← integral_prod _ iW] at big
  have := mul_le_mul_of_nonneg_left h6 (mul_nonneg C0 (pow_nonneg η0 3))
  exact le_trans (by linarith) big

/-! #### The averaged error -/

lemma mean_err {β γ τ Cy B : ℝ} (γ0 : 0 ≤ γ) (τ0 : 0 ≤ τ) (Cy0 : 0 ≤ Cy) (R : Matrix s s ℝ)
    (Q : S → Matrix d s ℝ) (Y : S → Matrix m s ℝ) (far : S → S → Prop) [DecidableRel far]
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) {Fs : Matrix m s ℝ → ℝ} {Fd : Matrix m d ℝ → ℝ}
    (Fs0 : ∀ X, 0 ≤ Fs X) (Fd0 : ∀ X, 0 ≤ Fd X)
    (GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ)
    (XQ : ∀ (X : Matrix m d ℝ) σ, sqn (X * Q σ) ≤ Fd X * τ) {H2 : ℝ}
    (iTb : Integrable (opb (d := d) τ Cy Fs Fd) ((pi3 m d s).prod (gmat m s)))
    (eTb : ∫ p, opb τ Cy Fs Fd p ∂((pi3 m d s).prod (gmat m s)) ≤ H2)
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] (ν : Measure Z) [IsProbabilityMeasure ν] (T : Z → S → ℝ)
    (cT : ∀ σ, Continuous fun z => T z σ)
    (hbad : ∀ (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ),
      ∫ z, apart (gib β (T z) A D) far ∂ν ≤ B) {a b η : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hη : |η| ≤ 1) (ζ : ℝ) :
    ∫ z, ∫ p, err β γ τ R Q Y far (T z) a b ζ η p ∂((pi3 m d s).prod (gmat m s)) ∂ν ≤
      (2 * γ + 3 * τ * B) * H2 := by
  have gb : ∀ (z : Z) (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ),
      0 ≤ apart (gib β (T z) A D) far ∧ apart (gib β (T z) A D) far ≤ 1 := fun z A D =>
    apart_bounds (pr_nonneg _ fun _ => one_pos) (pr_sum _ fun _ => one_pos) far
  have k0 : 0 ≤ 3 * τ := by linarith
  have B00 : 0 ≤ B := by
    refine le_trans ?_ (hbad (fun _ => 0) fun _ => 0)
    exact integral_nonneg fun z => (gb z _ _).1
  have fac : 0 ≤ 2 * γ + 3 * τ * B := by
    have := mul_nonneg k0 B00
    linarith
  have joint : Integrable (fun q : Z ×
        ((Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) =>
      err β γ τ R Q Y far (T q.1) a b ζ η q.2) (ν.prod ((pi3 m d s).prod (gmat m s))) := by
    have c : Continuous fun q : Z ×
        ((Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) =>
          err β γ τ R Q Y far (T q.1) a b ζ η q.2 :=
      continuous_err β γ τ R Q Y far a b η
        (T := fun q : Z × ((Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) => T q.1)
        (ζ := fun _ => ζ) (p := fun q => q.2) (fun σ => (cT σ).comp continuous_fst)
        continuous_const continuous_snd
    refine ((iTb.mul_const (2 * γ + 3 * τ)).comp_snd ν).mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (err_nonneg γ0 τ0 R Q Y far _ _ _ _ _ _)]
    exact err_le γ0 τ0 Cy0 R Q Y far hY Fs0 Fd0 GR XQ _ ha hb hη _
  have inner : ∀ p, ∫ z, err β γ τ R Q Y far (T z) a b ζ η p ∂ν ≤
      opb τ Cy Fs Fd p * (2 * γ + 3 * τ * B) := by
    intro p
    unfold err
    set A : S → Matrix m s ℝ := fun σ => aff R Q Y a b p.1 σ + η • (p.2 * R) with hA
    set D : S → Matrix s s ℝ := frm Q a ζ p.1 with hD
    have ia : Integrable (fun z => apart (gib β (T z) A D) far) ν := by
      have c : Continuous fun z => apart (gib β (T z) A D) far := by
        unfold apart
        have cg : ∀ σ, Continuous fun z => gib β (T z) A D σ := fun σ =>
          continuous_gib_joint β (A := fun _ => A) (D := fun _ => D) cT (fun _ => continuous_const)
            (fun _ => continuous_const) σ
        exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ =>
          ((cg σ).mul (cg τ)).mul continuous_const
      refine (integrable_const (1 : ℝ)).mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (gb z A D).1]
      exact (gb z A D).2
    rw [integral_const_mul, integral_add (integrable_const _) (ia.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hbad A D) k0
    have h2 : 0 ≤ ∫ z, apart (gib β (T z) A D) far ∂ν := integral_nonneg fun z => (gb z _ _).1
    have h3 := mul_nonneg k0 h2
    exact mul_le_mul (top_aff R Q Y hY GR XQ ha hb hη p) (by linarith) (by linarith)
      (opb_nonneg τ0 Cy0 Fs0 Fd0 p)
  rw [integral_integral_swap
    (f := fun z p => err β γ τ R Q Y far (T z) a b ζ η p) joint]
  refine (integral_mono joint.integral_prod_right (iTb.mul_const _) inner).trans ?_
  rw [integral_mul_const, mul_comm]
  exact mul_le_mul_of_nonneg_left eTb fac

/-! #### Almost every shift -/

omit [Nonempty S] in
lemma good_shift (Q : S → Matrix d s ℝ) (μ : Measure ℝ) [SFinite μ] (ac : μ ≪ volume) :
    ∀ᵐ ζ ∂μ, ∀ L k : ℕ, ∀ᵐ N ∂(gmat d s), ∀ σ,
      IsUnit (√((k : ℝ) / L) • (Nᵀ * Q σ) + ζ • (1 : Matrix s s ℝ)).det := by
  rw [ae_all_iff]
  intro L
  rw [ae_all_iff]
  intro k
  have ms : MeasurableSet {x : Matrix d s ℝ × ℝ | ∀ σ,
      IsUnit (√((k : ℝ) / L) • (x.1ᵀ * Q σ) + x.2 • (1 : Matrix s s ℝ)).det} := by
    simp only [isUnit_iff_ne_zero, ofPred_forall]
    refine (isOpen_iInter_of_finite fun σ => ?_).measurableSet
    have c : Continuous fun x : Matrix d s ℝ × ℝ =>
        √((k : ℝ) / L) • (x.1ᵀ * Q σ) + x.2 • (1 : Matrix s s ℝ) := by
      fun_prop
    exact isOpen_ne_fun c.matrix_det continuous_const
  refine (Measure.ae_ae_comm ms).1 (Filter.Eventually.of_forall fun N => ?_)
  exact ac.ae_le (ae_all_iff.2 fun σ => (ae_det _).mono fun ζ h => isUnit_iff_ne_zero.2 h)

end pieces

/-! ### The interpolation -/

attribute [local irreducible] blk cst bcst lowE lowX err opb aff frm

section interpolation

variable {S m d s : Type} [Fintype S] [Nonempty S] [Fintype m] [Fintype d] [Fintype s]
  [DecidableEq s]

set_option maxHeartbeats 1000000 in
/-- **The interpolation**, for finitely many states. -/
lemma interpolate {β γ : ℝ} (β0 : 0 ≤ β) (γ0 : 0 ≤ γ) (K R : Matrix s s ℝ) (hR : Rᵀ * R = K)
    (Q : S → Matrix d s ℝ) (hQ : ∀ σ, (Q σ)ᵀ * Q σ = K) (Y : S → Matrix m s ℝ) {Cy : ℝ}
    (hY : ∀ σ, sqn (Y σ) ≤ Cy) (far : S → S → Prop) [DecidableRel far]
    (near : ∀ σ τ, ¬far σ τ → ∃ B : Matrix s s ℝ, B.PosSemidef ∧ (K - B).PosSemidef ∧
      sqn ((Q σ)ᵀ * Q τ - B) ≤ γ ^ 2)
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [SecondCountableTopology Z] (ν : Measure Z) [IsProbabilityMeasure ν] (T : Z → S → ℝ)
    (cT : ∀ σ, Continuous fun z => T z σ) (t : Z → ℝ) (it : Integrable t ν)
    (ht : ∀ᵐ z ∂ν, ∀ σ, |T z σ| ≤ t z) {B : ℝ}
    (hbad : ∀ (A : S → Matrix m s ℝ) (D : S → Matrix s s ℝ),
      ∫ z, apart (gib β (T z) A D) far ∂ν ≤ B) :
    β * ∫ ζ, ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))
        ∂(volume.restrict (Icc (1 : ℝ) 2)) ≤
      log (Fintype.card S) + 2 * ∫ z, t z ∂ν + β / 2 * ∫ X, lowX Q Y X ∂(gmat m d) +
        β * Fintype.card s * trace K / 2 +
        β ^ 2 / 2 * (2 * γ + 3 * trace K * B) *
          (4 * (trace K * (2 * (64 * (Fintype.card m + Fintype.card s)) +
            64 * (Fintype.card m + Fintype.card d)) + Cy)) := by
  set σ₀ : S := Classical.arbitrary S
  obtain ⟨μζ, hμζ⟩ : ∃ μ : Measure ℝ, μ = volume.restrict (Icc (1 : ℝ) 2) := ⟨_, rfl⟩
  have pζ : IsProbabilityMeasure μζ := by
    rw [hμζ]
    infer_instance
  have acζ : μζ ≪ volume := by
    rw [hμζ]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  rw [← hμζ]
  obtain ⟨τ, hτ⟩ : ∃ z, z = trace K := ⟨_, rfl⟩
  rw [← hτ]
  have sqnQ : ∀ σ, sqn (Q σ) = τ := fun σ => by rw [hτ, sqn_of_gram (hQ σ)]
  have sqnR : sqn R = τ := by rw [hτ, sqn_of_gram hR]
  have τ0 : 0 ≤ τ := sqnR ▸ sqn_nonneg _
  have Cy0 : 0 ≤ Cy := (sqn_nonneg _).trans (hY σ₀)
  obtain ⟨Fs, Fs0, iFs, eFs, bFs⟩ := operator_bound m s
  obtain ⟨Fd, Fd0, iFd, eFd, bFd⟩ := operator_bound m d
  have GR : ∀ G : Matrix m s ℝ, sqn (G * R) ≤ Fs G * τ := fun G => sqnR ▸ bFs s G R
  have XQ : ∀ (X : Matrix m d ℝ) σ, sqn (X * Q σ) ≤ Fd X * τ := fun X σ =>
    sqnQ σ ▸ bFd s X (Q σ)
  obtain ⟨H2, hH2⟩ : ∃ z, z = 4 * (τ * (2 * (64 * (Fintype.card m + Fintype.card s)) +
      64 * (Fintype.card m + Fintype.card d)) + Cy) := ⟨_, rfl⟩
  rw [← hH2]
  have opbI := opb_integral (d := d) (Cy := Cy) τ0 iFs iFd eFs eFd
  have iTb := opbI.1
  have eTb := opbI.2.trans_eq hH2.symm
  obtain ⟨C, C0, hstep⟩ := stride (m := m) β0 γ0 K R Q hQ hR far near
  obtain ⟨M6, hM6⟩ : ∃ z, z = (1 + ∑ σ, cst R Q Y σ) ^ 6 *
      ((∫ G, (1 + size G) ^ 6 ∂(gmat m s)) * ∫ X, (1 + size X) ^ 6 ∂(gmat m d)) := ⟨_, rfl⟩
  have goodζ := good_shift Q μζ acζ
  have k0 : 0 ≤ 3 * τ := by linarith
  have iX : Integrable (lowX Q Y) (gmat m d) := integrable_lowX Q Y hY iFd XQ
  have iE : Integrable (fun ζ => ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))) μζ :=
    integrable_meanE R Q Y τ0 Cy0 hY Fs0 iFs GR μζ
  -- the finitely many steps
  have main : ∀ L : ℕ, 1 ≤ L →
      β * ∫ ζ, ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s)) ∂μζ ≤
        log (Fintype.card S) + 2 * ∫ z, t z ∂ν + β / 2 * ∫ X, lowX Q Y X ∂(gmat m d) +
          β * Fintype.card s * τ / 2 + β ^ 2 / 2 * (2 * γ + 3 * τ * B) * H2 +
          C * M6 * √(1 / L) := by
    intro L L1
    have Lr : (1 : ℝ) ≤ L := by exact_mod_cast L1
    have L0 : (0 : ℝ) < L := by linarith
    obtain ⟨η, hη⟩ : ∃ z, z = √(1 / (L : ℝ)) := ⟨_, rfl⟩
    have η0 : 0 ≤ η := hη ▸ sqrt_nonneg _
    have η1 : η ≤ 1 := hη ▸ sqrt_le_one.2 ((div_le_one L0).2 Lr)
    have η2 : η ^ 2 = 1 / L := by rw [hη, sq_sqrt (by positivity)]
    have Lη : (L : ℝ) * η ^ 2 = 1 := by
      rw [η2]
      field_simp
    rw [← hη]
    have aη : |η| ≤ 1 := by rwa [abs_of_nonneg η0]
    have abs1 : ∀ x : ℝ, x ≤ 1 → |√x| ≤ 1 := fun x hx => by
      rw [abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_one.2 hx
    have tk : ∀ k ∈ Finset.range L, 0 ≤ (k : ℝ) / L ∧ (k : ℝ) / L + η ^ 2 ≤ 1 ∧
        (k : ℝ) / L + η ^ 2 = ((k + 1 : ℕ) : ℝ) / L := by
      intro k hk
      have kL : (k : ℝ) + 1 ≤ L := by exact_mod_cast Finset.mem_range.1 hk
      have e : (k : ℝ) / L + η ^ 2 = ((k + 1 : ℕ) : ℝ) / L := by
        rw [η2]
        push_cast
        ring
      refine ⟨by positivity, ?_, e⟩
      rw [e, div_le_one L0]
      push_cast
      exact kL
    have a1 : ∀ k ∈ Finset.range L, |√((k : ℝ) / L)| ≤ 1 ∧
        |√(1 - (k : ℝ) / L - η ^ 2)| ≤ 1 := by
      intro k hk
      obtain ⟨t0, t1, _⟩ := tk k hk
      exact ⟨abs1 _ (by nlinarith), abs1 _ (by nlinarith)⟩
    obtain ⟨V, hV⟩ : ∃ f : ℕ → ℝ × Z → ℝ, f = fun (k : ℕ) (q : ℝ × Z) =>
        ∫ p, err β γ τ R Q Y far (T q.2) (√((k : ℝ) / L)) (√(1 - (k : ℝ) / L - η ^ 2)) q.1 η p
          ∂((pi3 m d s).prod (gmat m s)) := ⟨_, rfl⟩
    have iW : ∀ k ∈ Finset.range L, ∀ (z : Z) (ζ : ℝ),
        Integrable (err β γ τ R Q Y far (T z) (√((k : ℝ) / L))
          (√(1 - (k : ℝ) / L - η ^ 2)) ζ η) ((pi3 m d s).prod (gmat m s)) := by
      intro k hk z ζ
      have c : Continuous fun p => err β γ τ R Q Y far (T z) (√((k : ℝ) / L))
          (√(1 - (k : ℝ) / L - η ^ 2)) ζ η p :=
        continuous_err β γ τ R Q Y far _ _ η (T := fun _ => T z) (ζ := fun _ => ζ)
          (p := fun p => p) (fun _ => continuous_const) continuous_const continuous_id
      refine (iTb.mul_const (2 * γ + 3 * τ)).mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (err_nonneg γ0 τ0 R Q Y far _ _ _ _ _ _)]
      exact err_le γ0 τ0 Cy0 R Q Y far hY Fs0 Fd0 GR XQ _ (a1 k hk).1 (a1 k hk).2 aη _
    -- sum the steps, for fixed shift and tilt
    have pointwise : ∀ (z : Z) (ζ : ℝ), (∀ L k : ℕ, ∀ᵐ N ∂(gmat d s), ∀ σ,
          IsUnit (√((k : ℝ) / L) • (Nᵀ * Q σ) + ζ • (1 : Matrix s s ℝ)).det) →
        (∀ σ, |T z σ| ≤ t z) →
        β * (∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))) ≤
          (log (Fintype.card S) + β / 2 * (∫ X, lowX Q Y X ∂(gmat m d)) +
            β * Fintype.card s * τ / 2 + C * M6 * η) + 2 * t z +
          β ^ 2 / 2 * (η ^ 2 * ∑ k ∈ Finset.range L, V k (ζ, z)) := by
      intro z ζ good hz
      obtain ⟨Λ, hΛ⟩ : ∃ f : ℕ → ℝ, f = fun (k : ℕ) =>
          ∫ o, blk β R Q Y (T z) ζ (√((k : ℝ) / L) • o.1) (√(1 - (k : ℝ) / L) • o.2.1)
            (√((k : ℝ) / L) • o.2.2) ∂(pi3 m d s) := ⟨_, rfl⟩
      have step : ∀ k ∈ Finset.range L,
          -(η ^ 2 * β * Fintype.card s * τ / 2) - β ^ 2 * η ^ 2 / 2 * V k (ζ, z) -
            C * η ^ 3 * M6 ≤ Λ (k + 1) - Λ k := by
        intro k hk
        obtain ⟨t0, t1, tη⟩ := tk k hk
        have m6 := moment6 R Q Y (a1 k hk).1 (a1 k hk).2
        have h := one_step (M6 := M6) (t' := (k : ℝ) / L) (η := η) (ζ := ζ) β0 t0 η0 t1 C0 R Q Y
          far (T z) (γ := γ) (τ := τ)
          (fun A D hD => by
            have h := hstep η η0 η1 A D (T z) hD
            rw [← hτ] at h
            exact h)
          (good L k) (iW k hk z ζ) m6.1 (m6.2.trans_eq hM6.symm)
        rw [tη] at h
        simp only [hV, hΛ]
        exact h
      have s1 := Finset.sum_le_sum step
      rw [Finset.sum_range_sub Λ] at s1
      have s2 : ∑ k ∈ Finset.range L, (-(η ^ 2 * β * Fintype.card s * τ / 2) -
          β ^ 2 * η ^ 2 / 2 * V k (ζ, z) - C * η ^ 3 * M6) =
          -(β * Fintype.card s * τ / 2) -
            β ^ 2 / 2 * (η ^ 2 * ∑ k ∈ Finset.range L, V k (ζ, z)) - C * M6 * η := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
        have a : (L : ℝ) * -(η ^ 2 * β * Fintype.card s * τ / 2) =
            -(β * Fintype.card s * τ / 2) := by
          have : (L : ℝ) * -(η ^ 2 * β * Fintype.card s * τ / 2) =
              -((L : ℝ) * η ^ 2 * (β * Fintype.card s * τ / 2)) := by ring
          rw [this, Lη, one_mul]
        have b : (L : ℝ) * (C * η ^ 3 * M6) = C * M6 * η := by
          have : (L : ℝ) * (C * η ^ 3 * M6) = (L : ℝ) * η ^ 2 * (C * M6 * η) := by ring
          rw [this, Lη, one_mul]
        rw [a, b]
        ring
      have s3 := end_bound β0 R Q Y (T z) ζ hz (integrable_lowE R Q Y hY iFs GR ζ) iX
      have e1 : ((L : ℕ) : ℝ) / L = 1 := div_self L0.ne'
      have e0 : ((0 : ℕ) : ℝ) / L = 0 := by rw [Nat.cast_zero, zero_div]
      have l1 : Λ L = ∫ o, blk β R Q Y (T z) ζ o.1 0 o.2.2 ∂(pi3 m d s) := by
        simp only [hΛ, e1, sub_self, sqrt_one, sqrt_zero, one_smul, zero_smul]
      have l0 : Λ 0 = ∫ o, blk β R Q Y (T z) ζ 0 o.2.1 0 ∂(pi3 m d s) := by
        simp only [hΛ, e0, sub_zero, sqrt_one, sqrt_zero, one_smul, zero_smul]
      rw [← l1, ← l0] at s3
      linarith
    -- average over the shift and the tilt
    have aeζ : ∀ᵐ q ∂(μζ.prod ν), ∀ L k : ℕ, ∀ᵐ N ∂(gmat d s), ∀ σ,
        IsUnit (√((k : ℝ) / L) • (Nᵀ * Q σ) + q.1 • (1 : Matrix s s ℝ)).det :=
      Measure.quasiMeasurePreserving_fst.ae goodζ
    have aez : ∀ᵐ q ∂(μζ.prod ν), ∀ σ, |T q.2 σ| ≤ t q.2 :=
      Measure.quasiMeasurePreserving_snd.ae ht
    have mV : ∀ k, StronglyMeasurable (V k) := by
      intro k
      have c : Continuous fun x : (ℝ × Z) ×
          ((Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) =>
          err β γ τ R Q Y far (T x.1.2) (√((k : ℝ) / L)) (√(1 - (k : ℝ) / L - η ^ 2)) x.1.1 η
            x.2 :=
        continuous_err β γ τ R Q Y far _ _ η
          (T := fun x : (ℝ × Z) × ((Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m s ℝ) =>
            T x.1.2) (ζ := fun x => x.1.1) (p := fun x => x.2)
          (fun σ => (cT σ).comp (continuous_snd.comp continuous_fst))
          (continuous_fst.comp continuous_fst) continuous_snd
      have e : V k = fun q : ℝ × Z => ∫ p, err β γ τ R Q Y far (T q.2) (√((k : ℝ) / L))
          (√(1 - (k : ℝ) / L - η ^ 2)) q.1 η p ∂((pi3 m d s).prod (gmat m s)) := by rw [hV]
      rw [e]
      exact c.stronglyMeasurable.integral_prod_right'
    have iTbc : ∫ p, opb τ Cy Fs Fd p * (2 * γ + 3 * τ) ∂((pi3 m d s).prod (gmat m s)) ≤
        H2 * (2 * γ + 3 * τ) := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right eTb (by linarith)
    have iV : ∀ k ∈ Finset.range L, Integrable (V k) (μζ.prod ν) := by
      intro k hk
      refine (integrable_const (H2 * (2 * γ + 3 * τ))).mono' (mV k).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_)
      have e : V k q = ∫ p, err β γ τ R Q Y far (T q.2) (√((k : ℝ) / L))
          (√(1 - (k : ℝ) / L - η ^ 2)) q.1 η p ∂((pi3 m d s).prod (gmat m s)) := by rw [hV]
      rw [e, Real.norm_of_nonneg (integral_nonneg fun p => err_nonneg γ0 τ0 R Q Y far _ _ _ _ _ _)]
      exact (integral_mono (iW k hk _ _) (iTb.mul_const _)
        fun p => err_le γ0 τ0 Cy0 R Q Y far hY Fs0 Fd0 GR XQ _ (a1 k hk).1 (a1 k hk).2 aη _).trans
        iTbc
    have bV : ∀ k ∈ Finset.range L, ∫ q, V k q ∂(μζ.prod ν) ≤ (2 * γ + 3 * τ * B) * H2 := by
      intro k hk
      rw [integral_prod _ (iV k hk)]
      have each : ∀ ζ : ℝ, ∫ z, V k (ζ, z) ∂ν ≤ (2 * γ + 3 * τ * B) * H2 := by
        intro ζ
        simp only [hV]
        exact mean_err γ0 τ0 Cy0 R Q Y far hY Fs0 Fd0 GR XQ iTb eTb ν T cT hbad (a1 k hk).1
          (a1 k hk).2 aη ζ
      refine (integral_mono (iV k hk).integral_prod_left (integrable_const _) each).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    have isum : Integrable (fun q : ℝ × Z => ∑ k ∈ Finset.range L, V k q) (μζ.prod ν) :=
      integrable_finsetSum _ iV
    have esum : ∫ q, η ^ 2 * ∑ k ∈ Finset.range L, V k q ∂(μζ.prod ν) ≤
        (2 * γ + 3 * τ * B) * H2 := by
      rw [integral_const_mul, integral_finsetSum _ iV]
      have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum bV) (sq_nonneg η)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
      have e : η ^ 2 * ((L : ℝ) * ((2 * γ + 3 * τ * B) * H2)) =
          (L : ℝ) * η ^ 2 * ((2 * γ + 3 * τ * B) * H2) := by ring
      rw [e, Lη, one_mul] at h
      exact h
    have av := average μζ ν (fun ζ => ∫ p, lowE R Q Y ζ p ∂((gmat m s).prod (gmat d s))) t
      (fun q => η ^ 2 * ∑ k ∈ Finset.range L, V k q) iE it (isum.const_mul _)
      (β := β) (c1 := β ^ 2 / 2)
      (c0 := log (Fintype.card S) + β / 2 * (∫ X, lowX Q Y X ∂(gmat m d)) +
        β * Fintype.card s * τ / 2 + C * M6 * η) (by
        filter_upwards [aeζ, aez] with q h1 h2
        exact pointwise q.2 q.1 h1 h2) esum (by positivity)
    have e2 : β ^ 2 / 2 * (2 * γ + 3 * τ * B) * H2 =
        β ^ 2 / 2 * ((2 * γ + 3 * τ * B) * H2) := by ring
    rw [e2]
    linarith
  -- let the steps become small
  have lim : Filter.Tendsto (fun L : ℕ => log (Fintype.card S) + 2 * ∫ z, t z ∂ν +
      β / 2 * ∫ X, lowX Q Y X ∂(gmat m d) + β * Fintype.card s * τ / 2 +
      β ^ 2 / 2 * (2 * γ + 3 * τ * B) * H2 + C * M6 * √(1 / L)) Filter.atTop
      (𝓝 (log (Fintype.card S) + 2 * ∫ z, t z ∂ν + β / 2 * ∫ X, lowX Q Y X ∂(gmat m d) +
        β * Fintype.card s * τ / 2 + β ^ 2 / 2 * (2 * γ + 3 * τ * B) * H2 + C * M6 * √0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt))
  rw [sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  exact main L hL

end interpolation

end Access.Hull

#print axioms Access.Hull.integral_reach
#print axioms Access.Hull.probes
#print axioms Access.Hull.frames_net
#print axioms Access.Hull.interpolate
