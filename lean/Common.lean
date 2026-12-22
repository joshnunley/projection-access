import Stride
import Cone
import Tests

/-! **The common rotation lemma.** If with probability not exponentially small some frame in a
compact family explains the data `X Q - Y` almost exactly, then a fresh Gaussian field `G R` is
almost completely explained by `Y + U Hᵀ Q` for some frame of the family and one contraction
`U`. The proof sums many small interpolation steps: the errors with a sign drop out, the others
are killed by a small random tilt of the weights, and finitely many moment tests turn
"nearly nonnegative overlaps" into "Gram matrices near the order interval". -/

open MeasureTheory ProbabilityTheory Real Matrix Access.Exposure Access.Gibbs Access.Rotation
open scoped ENNReal Topology

instance (a b : Type) [Fintype a] [Fintype b] : SecondCountableTopology (Matrix a b ℝ) :=
  inferInstanceAs (SecondCountableTopology (a → b → ℝ))

instance (a b : Type) [Fintype a] [Fintype b] : BorelSpace (Matrix a b ℝ) :=
  inferInstanceAs (BorelSpace (a → b → ℝ))

namespace Access.Hull

/-! ### Weights for domination -/

/-- The weight used to dominate integrands. -/
noncomputable def wt {a b : Type} [Fintype a] [Fintype b] (Z : Matrix a b ℝ) : ℝ :=
  (1 + size Z) ^ 2

section weight

variable {a b : Type} [Fintype a] [Fintype b]

lemma one_le_wt (Z : Matrix a b ℝ) : 1 ≤ wt Z :=
  one_le_pow₀ (by linarith [size_nonneg Z])

lemma wt_nonneg (Z : Matrix a b ℝ) : 0 ≤ wt Z := le_trans zero_le_one (one_le_wt Z)

lemma continuous_size : Continuous fun Z : Matrix a b ℝ => size Z := by
  unfold size
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs

lemma continuous_wt : Continuous fun Z : Matrix a b ℝ => wt Z :=
  (continuous_const.add continuous_size).pow 2

lemma integrable_wt : Integrable (fun Z : Matrix a b ℝ => wt Z) (gmat a b) := by
  refine (mom6 a b).mono' continuous_wt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_of_nonneg (wt_nonneg Z)]
  exact pow_le_pow_right₀ (by linarith [size_nonneg Z]) (by norm_num)

lemma size_blend {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) (Z Z' : Matrix a b ℝ) :
    size (c • Z + d • Z') ≤ size Z + size Z' := by
  refine (size_add _ _).trans ?_
  rw [size_smul, size_smul]
  exact add_le_add (mul_le_of_le_one_left (size_nonneg _) hc)
    (mul_le_of_le_one_left (size_nonneg _) hd)

lemma wt_blend {c d : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ 1) (Z Z' : Matrix a b ℝ) :
    wt (c • Z + d • Z') ≤ wt Z * wt Z' := by
  unfold wt
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by linarith [size_nonneg (c • Z + d • Z')]) ?_ 2
  have h := size_blend hc hd Z Z'
  have := mul_nonneg (size_nonneg Z) (size_nonneg Z')
  nlinarith

lemma wt_scale {c : ℝ} (hc : |c| ≤ 1) (Z : Matrix a b ℝ) : wt (c • Z) ≤ wt Z := by
  unfold wt
  refine pow_le_pow_left₀ (by linarith [size_nonneg (c • Z)]) ?_ 2
  rw [size_smul]
  linarith [mul_le_of_le_one_left (size_nonneg Z) hc]

end weight

/-- Continuity of an integral whose integrand is dominated locally. -/
lemma cont_int {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P] [MeasurableSpace α]
    {μ : Measure α} {f : P → α → ℝ} {g : P → ℝ} {b : α → ℝ} (hg : Continuous g)
    (_g0 : ∀ x, 0 ≤ g x) (hb : Integrable b μ) (b0 : ∀ a, 0 ≤ b a)
    (hm : ∀ x, AEStronglyMeasurable (f x) μ) (hc : ∀ a, Continuous fun x => f x a)
    (h : ∀ x a, ‖f x a‖ ≤ g x * b a) : Continuous fun x => ∫ a, f x a ∂μ := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  refine continuousAt_of_dominated (bound := fun a => (g x0 + 1) * b a)
    (Filter.Eventually.of_forall hm) ?_ (hb.const_mul _)
    (Filter.Eventually.of_forall fun a => (hc a).continuousAt)
  have : ∀ᶠ x in 𝓝 x0, g x < g x0 + 1 := hg.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [this] with x hx
  exact Filter.Eventually.of_forall fun a =>
    (h x a).trans (mul_le_mul_of_nonneg_right hx.le (b0 a))

/-! ### Two smoothing identities -/

section smoothing

variable {m d s : Type} [Fintype m] [Fintype d] [Fintype s]

/-- The law of the three fixed blocks. -/
noncomputable def pi3 (m d s : Type) [Fintype m] [Fintype d] [Fintype s] :
    Measure (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) :=
  (gmat m s).prod ((gmat m d).prod (gmat d s))

instance : IsProbabilityMeasure (pi3 m d s) := by
  unfold pi3
  infer_instance

variable {F : Matrix m s ℝ → Matrix m d ℝ → Matrix d s ℝ → ℝ} {B0 : ℝ}
  (cF : Continuous fun p : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ => F p.1 p.2.1 p.2.2)
  (B00 : 0 ≤ B0) (bF : ∀ M X N, ‖F M X N‖ ≤ B0 * (wt M * wt X))

omit [Fintype m] [Fintype d] [Fintype s] in
include cF in
lemma cF3 {α : Type*} [TopologicalSpace α] {M : α → Matrix m s ℝ} {X : α → Matrix m d ℝ}
    {N : α → Matrix d s ℝ} (hM : Continuous M) (hX : Continuous X) (hN : Continuous N) :
    Continuous fun x => F (M x) (X x) (N x) :=
  cF.comp (hM.prodMk (hX.prodMk hN))

include cF B00 bF in
lemma integrable_three {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      F (u • o.1) (v • o.2.1) (w • o.2.2)) (pi3 m d s) := by
  have dom : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      B0 * (wt o.1 * wt o.2.1)) (pi3 m d s) :=
    (integrable_wt.mul_prod (integrable_wt.comp_fst (gmat d s))).const_mul _
  refine dom.mono' (cF3 cF (continuous_fst.const_smul u)
    ((continuous_fst.comp continuous_snd).const_smul v)
    ((continuous_snd.comp continuous_snd).const_smul w)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun o => (bF _ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_scale hu _) (wt_scale hv _) (wt_nonneg _)
    (wt_nonneg _)) B00

include cF B00 bF in
/-- Adding a small block on the data side. -/
lemma smooth_data {u v w η v' : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hη : |η| ≤ 1)
    (hv' : |v'| ≤ 1) (h : v' ^ 2 = v ^ 2 + η ^ 2) :
    Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
        ∫ X, F (u • o.1) (v • o.2.1 + η • X) (w • o.2.2) ∂(gmat m d)) (pi3 m d s) ∧
      ∫ o, ∫ X, F (u • o.1) (v • o.2.1 + η • X) (w • o.2.2) ∂(gmat m d) ∂(pi3 m d s) =
        ∫ o, F (u • o.1) (v' • o.2.1) (w • o.2.2) ∂(pi3 m d s) := by
  have joint : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
      F (u • p.1.1) (v • p.1.2.1 + η • p.2) (w • p.1.2.2)) ((pi3 m d s).prod (gmat m d)) := by
    have dom : Integrable
        (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
          B0 * ((wt p.1.1 * wt p.1.2.1) * wt p.2)) ((pi3 m d s).prod (gmat m d)) :=
      ((integrable_wt.mul_prod (integrable_wt.comp_fst (gmat d s))).mul_prod
        integrable_wt).const_mul _
    have c : Continuous fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
        F (u • p.1.1) (v • p.1.2.1 + η • p.2) (w • p.1.2.2) :=
      cF3 cF ((continuous_fst.comp continuous_fst).const_smul u)
        ((((continuous_fst.comp (continuous_snd.comp continuous_fst))).const_smul v).add
          (continuous_snd.const_smul η))
        (((continuous_snd.comp (continuous_snd.comp continuous_fst))).const_smul w)
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (bF _ _ _).trans (mul_le_mul_of_nonneg_left ?_ B00))
    refine (mul_le_mul (wt_scale hu _) (wt_blend hv hη _ _) (wt_nonneg _)
      (wt_nonneg _)).trans_eq ?_
    ring
  refine ⟨joint.integral_prod_left, ?_⟩
  have i1 := joint.integral_prod_left
  have i2 := integrable_three (w := w) cF B00 bF hu hv'
  unfold pi3 at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  simp only
  have j1 : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
      ∫ X, F (u • G) (v • q.1 + η • X) (w • q.2) ∂(gmat m d)) ((gmat m d).prod (gmat d s)) := by
    have big : Integrable (fun p : (Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
        F (u • G) (v • p.1.1 + η • p.2) (w • p.1.2))
        (((gmat m d).prod (gmat d s)).prod (gmat m d)) := by
      have dom : Integrable (fun p : (Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
          B0 * wt G * (wt p.1.1 * wt p.2)) (((gmat m d).prod (gmat d s)).prod (gmat m d)) :=
        ((integrable_wt.comp_fst (gmat d s)).mul_prod integrable_wt).const_mul _
      have c : Continuous fun p : (Matrix m d ℝ × Matrix d s ℝ) × Matrix m d ℝ =>
          F (u • G) (v • p.1.1 + η • p.2) (w • p.1.2) :=
        cF3 cF continuous_const
          (((continuous_fst.comp continuous_fst).const_smul v).add (continuous_snd.const_smul η))
          ((continuous_snd.comp continuous_fst).const_smul w)
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => (bF _ _ _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_scale hu _) (wt_blend hv hη _ _)
        (wt_nonneg _) (wt_nonneg _)) B00
    exact big.integral_prod_left
  have j2 : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
      F (u • G) (v' • q.1) (w • q.2)) ((gmat m d).prod (gmat d s)) := by
    have dom : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ => B0 * wt G * wt q.1)
        ((gmat m d).prod (gmat d s)) := (integrable_wt.comp_fst (gmat d s)).const_mul _
    have c : Continuous fun q : Matrix m d ℝ × Matrix d s ℝ => F (u • G) (v' • q.1) (w • q.2) :=
      cF3 cF continuous_const (continuous_fst.const_smul v') (continuous_snd.const_smul w)
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_scale hu _) (wt_scale hv' _)
      (wt_nonneg _) (wt_nonneg _)) B00
  rw [integral_prod _ j1, integral_prod _ j2]
  -- exchange the added block with the block on the other side
  have inner : ∀ X0 : Matrix m d ℝ,
      ∫ H, ∫ X, F (u • G) (v • X0 + η • X) (w • H) ∂(gmat m d) ∂(gmat d s) =
        ∫ X, ∫ H, F (u • G) (v • X0 + η • X) (w • H) ∂(gmat d s) ∂(gmat m d) := by
    intro X0
    refine integral_integral_swap ?_
    have dom : Integrable (fun p : Matrix d s ℝ × Matrix m d ℝ =>
        B0 * wt G * wt X0 * wt p.2) ((gmat d s).prod (gmat m d)) :=
      (integrable_wt.comp_snd (gmat d s)).const_mul _
    have c : Continuous fun p : Matrix d s ℝ × Matrix m d ℝ =>
        F (u • G) (v • X0 + η • p.2) (w • p.1) :=
      cF3 cF continuous_const (continuous_const.add (continuous_snd.const_smul η))
        (continuous_fst.const_smul w)
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (bF _ _ _).trans ?_)
    have e : B0 * wt G * wt X0 * wt p.2 = B0 * (wt G * (wt X0 * wt p.2)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_scale hu _) (wt_blend hv hη _ _)
      (wt_nonneg _) (wt_nonneg _)) B00
  simp only [inner]
  -- combine the two data blocks
  have cK : Continuous fun M : Matrix m d ℝ => ∫ H, F (u • G) M (w • H) ∂(gmat d s) := by
    refine cont_int (g := fun M : Matrix m d ℝ => B0 * wt G * wt M) (b := fun _ => 1)
      (continuous_const.mul continuous_wt)
      (fun M => mul_nonneg (mul_nonneg B00 (wt_nonneg _)) (wt_nonneg _)) (integrable_const _)
      (fun _ => zero_le_one) (fun M => ?_) (fun H => ?_) fun M H => ?_
    · exact (cF3 cF continuous_const continuous_const
        (continuous_id.const_smul w)).aestronglyMeasurable
    · exact cF3 cF continuous_const continuous_id continuous_const
    · rw [mul_one, mul_assoc]
      exact (bF _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (wt_scale hu _) (wt_nonneg _)) B00)
  refine integral_combine v η v' h cK ?_
  have big : Integrable (fun p : (Matrix m d ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
      F (u • G) (v • p.1.1 + η • p.1.2) (w • p.2))
      (((gmat m d).prod (gmat m d)).prod (gmat d s)) := by
    have dom : Integrable (fun p : (Matrix m d ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
        B0 * wt G * (wt p.1.1 * wt p.1.2)) (((gmat m d).prod (gmat m d)).prod (gmat d s)) :=
      ((integrable_wt.mul_prod integrable_wt).comp_fst (gmat d s)).const_mul _
    have c : Continuous fun p : (Matrix m d ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
        F (u • G) (v • p.1.1 + η • p.1.2) (w • p.2) :=
      cF3 cF continuous_const
        (((continuous_fst.comp continuous_fst).const_smul v).add
          ((continuous_snd.comp continuous_fst).const_smul η))
        (continuous_snd.const_smul w)
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (bF _ _ _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_scale hu _) (wt_blend hv hη _ _)
      (wt_nonneg _) (wt_nonneg _)) B00
  exact big.integral_prod_left

include cF B00 bF in
/-- Adding one small block on each side of the field. -/
lemma smooth_field {u v η u' : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hη : |η| ≤ 1)
    (hu' : |u'| ≤ 1) (h : u' ^ 2 = u ^ 2 + η ^ 2) :
    Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
        ∫ G, ∫ H, F (u • o.1 + η • G) (v • o.2.1) (u • o.2.2 + η • H) ∂(gmat d s) ∂(gmat m s))
        (pi3 m d s) ∧
      ∫ o, ∫ G, ∫ H, F (u • o.1 + η • G) (v • o.2.1) (u • o.2.2 + η • H)
          ∂(gmat d s) ∂(gmat m s) ∂(pi3 m d s) =
        ∫ o, F (u' • o.1) (v • o.2.1) (u' • o.2.2) ∂(pi3 m d s) := by
  have joint : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) ×
        (Matrix m s ℝ × Matrix d s ℝ) =>
      F (u • p.1.1 + η • p.2.1) (v • p.1.2.1) (u • p.1.2.2 + η • p.2.2))
      ((pi3 m d s).prod ((gmat m s).prod (gmat d s))) := by
    have dom : Integrable (fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) ×
          (Matrix m s ℝ × Matrix d s ℝ) => B0 * ((wt p.1.1 * wt p.1.2.1) * wt p.2.1))
        ((pi3 m d s).prod ((gmat m s).prod (gmat d s))) :=
      ((integrable_wt.mul_prod (integrable_wt.comp_fst (gmat d s))).mul_prod
        (integrable_wt.comp_fst (gmat d s))).const_mul _
    have c : Continuous fun p : (Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ) ×
          (Matrix m s ℝ × Matrix d s ℝ) =>
        F (u • p.1.1 + η • p.2.1) (v • p.1.2.1) (u • p.1.2.2 + η • p.2.2) :=
      cF3 cF
        (((continuous_fst.comp continuous_fst).const_smul u).add
          ((continuous_fst.comp continuous_snd).const_smul η))
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).const_smul v)
        (((continuous_snd.comp (continuous_snd.comp continuous_fst)).const_smul u).add
          ((continuous_snd.comp continuous_snd).const_smul η))
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => (bF _ _ _).trans (mul_le_mul_of_nonneg_left ?_ B00))
    refine (mul_le_mul (wt_blend hu hη _ _) (wt_scale hv _) (wt_nonneg _)
      (mul_nonneg (wt_nonneg _) (wt_nonneg _))).trans_eq ?_
    ring
  have asProd : ∀ o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ,
      Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ =>
        F (u • o.1 + η • q.1) (v • o.2.1) (u • o.2.2 + η • q.2)) ((gmat m s).prod (gmat d s)) := by
    intro o
    have dom : Integrable (fun q : Matrix m s ℝ × Matrix d s ℝ =>
        B0 * wt o.1 * wt o.2.1 * wt q.1) ((gmat m s).prod (gmat d s)) :=
      (integrable_wt.comp_fst (gmat d s)).const_mul _
    have c : Continuous fun q : Matrix m s ℝ × Matrix d s ℝ =>
        F (u • o.1 + η • q.1) (v • o.2.1) (u • o.2.2 + η • q.2) :=
      cF3 cF (continuous_const.add (continuous_fst.const_smul η)) continuous_const
        (continuous_const.add (continuous_snd.const_smul η))
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
    have e : B0 * wt o.1 * wt o.2.1 * wt q.1 = B0 * (wt o.1 * wt q.1 * wt o.2.1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_blend hu hη _ _) (wt_scale hv _)
      (wt_nonneg _) (mul_nonneg (wt_nonneg _) (wt_nonneg _))) B00
  have eq : (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
        ∫ G, ∫ H, F (u • o.1 + η • G) (v • o.2.1) (u • o.2.2 + η • H) ∂(gmat d s) ∂(gmat m s)) =
      fun o => ∫ q, F (u • o.1 + η • q.1) (v • o.2.1) (u • o.2.2 + η • q.2)
        ∂((gmat m s).prod (gmat d s)) := by
    funext o
    exact (integral_prod _ (asProd o)).symm
  have i1 : Integrable (fun o : Matrix m s ℝ × Matrix m d ℝ × Matrix d s ℝ =>
      ∫ G, ∫ H, F (u • o.1 + η • G) (v • o.2.1) (u • o.2.2 + η • H) ∂(gmat d s) ∂(gmat m s))
      (pi3 m d s) := by
    rw [eq]
    exact joint.integral_prod_left
  refine ⟨i1, ?_⟩
  have i2 := integrable_three (w := u') cF B00 bF hu' hv
  unfold pi3 at i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2]
  -- the integrals over the two blocks of the last pair
  have lvl : ∀ G0 : Matrix m s ℝ,
      ∫ q : Matrix m d ℝ × Matrix d s ℝ, ∫ G, ∫ H,
          F (u • G0 + η • G) (v • q.1) (u • q.2 + η • H) ∂(gmat d s) ∂(gmat m s)
          ∂((gmat m d).prod (gmat d s)) =
        ∫ G, ∫ X, ∫ Z, F (u • G0 + η • G) (v • X) (u' • Z) ∂(gmat d s) ∂(gmat m d)
          ∂(gmat m s) := by
    intro G0
    have big : Integrable (fun p : (Matrix m d ℝ × Matrix d s ℝ) × (Matrix m s ℝ × Matrix d s ℝ) =>
        F (u • G0 + η • p.2.1) (v • p.1.1) (u • p.1.2 + η • p.2.2))
        (((gmat m d).prod (gmat d s)).prod ((gmat m s).prod (gmat d s))) := by
      have dom : Integrable
          (fun p : (Matrix m d ℝ × Matrix d s ℝ) × (Matrix m s ℝ × Matrix d s ℝ) =>
            B0 * wt G0 * (wt p.1.1 * wt p.2.1))
          (((gmat m d).prod (gmat d s)).prod ((gmat m s).prod (gmat d s))) :=
        ((integrable_wt.comp_fst (gmat d s)).mul_prod
          (integrable_wt.comp_fst (gmat d s))).const_mul _
      have c : Continuous
          fun p : (Matrix m d ℝ × Matrix d s ℝ) × (Matrix m s ℝ × Matrix d s ℝ) =>
            F (u • G0 + η • p.2.1) (v • p.1.1) (u • p.1.2 + η • p.2.2) :=
        cF3 cF (continuous_const.add ((continuous_fst.comp continuous_snd).const_smul η))
          ((continuous_fst.comp continuous_fst).const_smul v)
          (((continuous_snd.comp continuous_fst).const_smul u).add
            ((continuous_snd.comp continuous_snd).const_smul η))
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => (bF _ _ _).trans ?_)
      have e : B0 * wt G0 * (wt p.1.1 * wt p.2.1) = B0 * (wt G0 * wt p.2.1 * wt p.1.1) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (wt_blend hu hη _ _) (wt_scale hv _)
        (wt_nonneg _) (mul_nonneg (wt_nonneg _) (wt_nonneg _))) B00
    have one : ∀ q : Matrix m d ℝ × Matrix d s ℝ,
        ∫ G, ∫ H, F (u • G0 + η • G) (v • q.1) (u • q.2 + η • H) ∂(gmat d s) ∂(gmat m s) =
          ∫ r, F (u • G0 + η • r.1) (v • q.1) (u • q.2 + η • r.2)
            ∂((gmat m s).prod (gmat d s)) := fun q =>
      (integral_prod _ (asProd (G0, q.1, q.2))).symm
    simp only [one]
    rw [integral_integral_swap (f := fun (q : Matrix m d ℝ × Matrix d s ℝ)
      (r : Matrix m s ℝ × Matrix d s ℝ) =>
        F (u • G0 + η • r.1) (v • q.1) (u • q.2 + η • r.2)) big]
    have flip : ∀ G : Matrix m s ℝ, ∀ H : Matrix d s ℝ,
        ∫ q : Matrix m d ℝ × Matrix d s ℝ, F (u • G0 + η • G) (v • q.1) (u • q.2 + η • H)
            ∂((gmat m d).prod (gmat d s)) =
          ∫ X, ∫ H', F (u • G0 + η • G) (v • X) (u • H' + η • H) ∂(gmat d s) ∂(gmat m d) := by
      intro G H
      refine integral_prod _ ?_
      have dom : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
          B0 * wt (u • G0 + η • G) * wt q.1) ((gmat m d).prod (gmat d s)) :=
        (integrable_wt.comp_fst (gmat d s)).const_mul _
      have c : Continuous fun q : Matrix m d ℝ × Matrix d s ℝ =>
          F (u • G0 + η • G) (v • q.1) (u • q.2 + η • H) :=
        cF3 cF continuous_const (continuous_fst.const_smul v)
          ((continuous_snd.const_smul u).add continuous_const)
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_scale hv _)
        (wt_nonneg _)) B00
    have i3 := big.integral_prod_right
    rw [integral_prod _ i3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
    simp only [flip]
    -- swap to have the two added blocks innermost
    have sw : ∫ H, ∫ X, ∫ H', F (u • G0 + η • G) (v • X) (u • H' + η • H)
          ∂(gmat d s) ∂(gmat m d) ∂(gmat d s) =
        ∫ X, ∫ H, ∫ H', F (u • G0 + η • G) (v • X) (u • H' + η • H)
          ∂(gmat d s) ∂(gmat d s) ∂(gmat m d) := by
      refine integral_integral_swap ?_
      have big3 : Integrable (fun p : (Matrix d s ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
          F (u • G0 + η • G) (v • p.1.2) (u • p.2 + η • p.1.1))
          (((gmat d s).prod (gmat m d)).prod (gmat d s)) := by
        have dom : Integrable (fun p : (Matrix d s ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
            B0 * wt (u • G0 + η • G) * wt p.1.2)
            (((gmat d s).prod (gmat m d)).prod (gmat d s)) :=
          ((integrable_wt.comp_snd (gmat d s)).comp_fst (gmat d s)).const_mul _
        have c : Continuous fun p : (Matrix d s ℝ × Matrix m d ℝ) × Matrix d s ℝ =>
            F (u • G0 + η • G) (v • p.1.2) (u • p.2 + η • p.1.1) :=
          cF3 cF continuous_const ((continuous_snd.comp continuous_fst).const_smul v)
            ((continuous_snd.const_smul u).add
              ((continuous_fst.comp continuous_fst).const_smul η))
        refine dom.mono' c.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => (bF _ _ _).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_scale hv _)
          (wt_nonneg _)) B00
      exact big3.integral_prod_left
    rw [sw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only
    have cN : Continuous fun N : Matrix d s ℝ => F (u • G0 + η • G) (v • X) N :=
      cF3 cF continuous_const continuous_const continuous_id
    have pair : Integrable (fun p : Matrix d s ℝ × Matrix d s ℝ =>
        F (u • G0 + η • G) (v • X) (u • p.1 + η • p.2)) ((gmat d s).prod (gmat d s)) := by
      have c : Continuous fun p : Matrix d s ℝ × Matrix d s ℝ =>
          F (u • G0 + η • G) (v • X) (u • p.1 + η • p.2) :=
        cN.comp ((continuous_fst.const_smul u).add (continuous_snd.const_smul η))
      exact (integrable_const (B0 * (wt (u • G0 + η • G) * wt (v • X)))).mono'
        c.aestronglyMeasurable (Filter.Eventually.of_forall fun p => bF _ _ _)
    rw [integral_integral_swap (f := fun (H : Matrix d s ℝ) (H' : Matrix d s ℝ) =>
      F (u • G0 + η • G) (v • X) (u • H' + η • H)) pair.swap]
    exact integral_combine u η u' h cN pair
  simp only [lvl]
  -- combine the two outer blocks
  have cK : Continuous fun M : Matrix m s ℝ =>
      ∫ X, ∫ Z, F M (v • X) (u' • Z) ∂(gmat d s) ∂(gmat m d) := by
    have asProd2 : ∀ M : Matrix m s ℝ,
        Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ => F M (v • q.1) (u' • q.2))
          ((gmat m d).prod (gmat d s)) := fun M => by
      have dom : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ => B0 * wt M * wt q.1)
          ((gmat m d).prod (gmat d s)) := (integrable_wt.comp_fst (gmat d s)).const_mul _
      have c : Continuous fun q : Matrix m d ℝ × Matrix d s ℝ => F M (v • q.1) (u' • q.2) :=
        cF3 cF continuous_const (continuous_fst.const_smul v) (continuous_snd.const_smul u')
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_scale hv _)
        (wt_nonneg _)) B00
    have e : (fun M : Matrix m s ℝ =>
          ∫ X, ∫ Z, F M (v • X) (u' • Z) ∂(gmat d s) ∂(gmat m d)) =
        fun M => ∫ q, F M (v • q.1) (u' • q.2) ∂((gmat m d).prod (gmat d s)) := by
      funext M
      exact (integral_prod _ (asProd2 M)).symm
    rw [e]
    refine cont_int (g := fun M : Matrix m s ℝ => B0 * wt M)
      (b := fun q : Matrix m d ℝ × Matrix d s ℝ => wt q.1) (continuous_const.mul continuous_wt)
      (fun M => mul_nonneg B00 (wt_nonneg _)) (integrable_wt.comp_fst (gmat d s))
      (fun q => wt_nonneg _) (fun M => (asProd2 M).aestronglyMeasurable) (fun q => ?_)
      fun M q => ?_
    · exact cF3 cF continuous_id continuous_const continuous_const
    · rw [mul_assoc]
      exact (bF _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (wt_scale hv _) (wt_nonneg _)) B00)
  have last : ∫ G0, ∫ G, ∫ X, ∫ Z, F (u • G0 + η • G) (v • X) (u' • Z)
        ∂(gmat d s) ∂(gmat m d) ∂(gmat m s) ∂(gmat m s) =
      ∫ M, ∫ X, ∫ Z, F (u' • M) (v • X) (u' • Z) ∂(gmat d s) ∂(gmat m d) ∂(gmat m s) := by
    refine integral_combine u η u' h cK ?_
    have big : Integrable (fun p : (Matrix m s ℝ × Matrix m s ℝ) × (Matrix m d ℝ × Matrix d s ℝ) =>
        F (u • p.1.1 + η • p.1.2) (v • p.2.1) (u' • p.2.2))
        (((gmat m s).prod (gmat m s)).prod ((gmat m d).prod (gmat d s))) := by
      have dom : Integrable
          (fun p : (Matrix m s ℝ × Matrix m s ℝ) × (Matrix m d ℝ × Matrix d s ℝ) =>
            B0 * ((wt p.1.1 * wt p.1.2) * wt p.2.1))
          (((gmat m s).prod (gmat m s)).prod ((gmat m d).prod (gmat d s))) :=
        ((integrable_wt.mul_prod integrable_wt).mul_prod
          (integrable_wt.comp_fst (gmat d s))).const_mul _
      have c : Continuous
          fun p : (Matrix m s ℝ × Matrix m s ℝ) × (Matrix m d ℝ × Matrix d s ℝ) =>
            F (u • p.1.1 + η • p.1.2) (v • p.2.1) (u' • p.2.2) :=
        cF3 cF
          (((continuous_fst.comp continuous_fst).const_smul u).add
            ((continuous_snd.comp continuous_fst).const_smul η))
          ((continuous_fst.comp continuous_snd).const_smul v)
          ((continuous_snd.comp continuous_snd).const_smul u')
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => (bF _ _ _).trans (mul_le_mul_of_nonneg_left ?_ B00))
      exact mul_le_mul (wt_blend hu hη _ _) (wt_scale hv _) (wt_nonneg _)
        (mul_nonneg (wt_nonneg _) (wt_nonneg _))
    refine big.integral_prod_left.congr (Filter.Eventually.of_forall fun p => ?_)
    have h3 : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
        F (u • p.1 + η • p.2) (v • q.1) (u' • q.2)) ((gmat m d).prod (gmat d s)) := by
      have dom : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
          B0 * wt (u • p.1 + η • p.2) * wt q.1) ((gmat m d).prod (gmat d s)) :=
        (integrable_wt.comp_fst (gmat d s)).const_mul _
      have c : Continuous fun q : Matrix m d ℝ × Matrix d s ℝ =>
          F (u • p.1 + η • p.2) (v • q.1) (u' • q.2) :=
        cF3 cF continuous_const (continuous_fst.const_smul v) (continuous_snd.const_smul u')
      refine dom.mono' c.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_scale hv _)
        (wt_nonneg _)) B00
    exact integral_prod _ h3
  rw [last]
  refine integral_congr_ae (Filter.Eventually.of_forall fun M => ?_)
  simp only
  have h4 : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ =>
      F (u' • M) (v • q.1) (u' • q.2)) ((gmat m d).prod (gmat d s)) := by
    have dom : Integrable (fun q : Matrix m d ℝ × Matrix d s ℝ => B0 * wt (u' • M) * wt q.1)
        ((gmat m d).prod (gmat d s)) := (integrable_wt.comp_fst (gmat d s)).const_mul _
    have c : Continuous fun q : Matrix m d ℝ × Matrix d s ℝ => F (u' • M) (v • q.1) (u' • q.2) :=
      cF3 cF continuous_const (continuous_fst.const_smul v) (continuous_snd.const_smul u')
    refine dom.mono' c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (bF _ _ _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wt_scale hv _)
      (wt_nonneg _)) B00
  exact (integral_prod _ h4).symm

end smoothing

end Access.Hull

#print axioms Access.Hull.cont_int
#print axioms Access.Hull.smooth_data
#print axioms Access.Hull.smooth_field
