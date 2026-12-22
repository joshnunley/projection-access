import Region
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic

set_option linter.unusedSectionVars false

/-! A law of increments and marks, in which every increment is independent of all earlier
increments and of the marks up to its own, can be realized from one uniform seed and fresh
increments. Each mark is then a function of the seed and the earlier increments. -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Access

section marks
variable {V : Type*} [Zero V] {J : ℕ}

/-- Keep the first `j` entries and replace the others by zero. -/
def cut (j : ℕ) (x : Fin J → V) : Fin J → V := fun i => if i.1 < j then x i else 0

lemma cut_all (x : Fin J → V) : cut J x = x := by
  funext i; simp [cut]

lemma cut_zero (x : Fin J → V) : cut 0 x = 0 := by
  funext i; simp [cut]

lemma cut_succ (x : Fin J → V) (j : Fin J) :
    cut (j.1 + 1) x = Function.update (cut j.1 x) j (x j) := by
  funext i
  by_cases h : i = j
  · subst h; simp [cut]
  · have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
    rw [Function.update_of_ne h]
    simp only [cut]
    congr 1
    simp only [eq_iff_iff]
    omega

variable [MeasurableSpace V]

@[fun_prop] lemma measurable_cut (j : ℕ) : Measurable (cut j : (Fin J → V) → Fin J → V) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i.1 < j
  · simpa [cut, h] using measurable_pi_apply i
  · simp [cut, h]

/-- One step: append an increment and a mark. -/
def append (F : Fin J → (Fin J → V) × (Fin J → V) → I → V) (j : Fin J)
    (s : (Fin J → V) × (Fin J → V)) (z : I × V) : (Fin J → V) × (Fin J → V) :=
  (Function.update s.1 j z.2, Function.update s.2 j (F j s z.1))

/-- Generate the first increments and marks. -/
def grow (F : Fin J → (Fin J → V) × (Fin J → V) → I → V) (z : Fin J → I × V) :
    ℕ → (Fin J → V) × (Fin J → V)
  | 0 => 0
  | j + 1 => if h : j < J then append F ⟨j, h⟩ (grow F z j) (z ⟨j, h⟩) else grow F z j

lemma grow_congr (F : Fin J → (Fin J → V) × (Fin J → V) → I → V) {z y : Fin J → I × V} {j : ℕ}
    (h : ∀ i : Fin J, i.1 < j → z i = y i) : grow F z j = grow F y j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [grow]
    rw [ih fun i hi => h i (hi.trans (Nat.lt_succ_self j))]
    split_ifs with hj
    · rw [h ⟨j, hj⟩ (Nat.lt_succ_self j)]
    · rfl

variable {F : Fin J → (Fin J → V) × (Fin J → V) → I → V}

lemma measurable_append (hF : ∀ j, Measurable (Function.uncurry (F j))) (j : Fin J) :
    Measurable fun p : ((Fin J → V) × (Fin J → V)) × (I × V) => append F j p.1 p.2 := by
  have h1 : Measurable fun p : ((Fin J → V) × (Fin J → V)) × (I × V) => F j p.1 p.2.1 :=
    (hF j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (measurable_update'.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd))).prodMk
    (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk h1))

lemma measurable_grow (hF : ∀ j, Measurable (Function.uncurry (F j))) (j : ℕ) :
    Measurable fun z => grow F z j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    simp only [grow]
    split_ifs with hj
    · exact (measurable_append hF ⟨j, hj⟩).comp (ih.prodMk (measurable_pi_apply _))
    · exact ih

lemma grow_fst (F : Fin J → (Fin J → V) × (Fin J → V) → I → V) (z : Fin J → I × V) (j : ℕ) :
    (grow F z j).1 = cut j fun i => (z i).2 := by
  induction j with
  | zero => rw [cut_zero]; rfl
  | succ j ih =>
    simp only [grow]
    split_ifs with hj
    · rw [cut_succ _ ⟨j, hj⟩]; simp only [append]; rw [ih]
    · rw [ih]; funext i
      have := i.2
      simp only [cut]
      rw [if_pos (by omega), if_pos (by omega)]

/-- A mark, once generated, does not change. -/
lemma grow_snd (F : Fin J → (Fin J → V) × (Fin J → V) → I → V) (z : Fin J → I × V) (i : Fin J)
    {j : ℕ} (h : i.1 < j) : (grow F z j).2 i = F i (grow F z i) (z i).1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [grow]
    split_ifs with hj
    · by_cases hi : i.1 = j
      · have : i = ⟨j, hj⟩ := Fin.ext hi
        subst this
        simp [append]
      · have hne : i ≠ ⟨j, hj⟩ := fun e => hi (congrArg Fin.val e)
        simp only [append]
        rw [Function.update_of_ne hne]
        exact ih (by omega)
    · exact ih (by have := i.2; omega)

/-- The generated past is independent of the next seed and increment. -/
lemma grow_indep (hF : ∀ j, Measurable (Function.uncurry (F j))) (γ : Fin J → Measure V)
    [∀ j, IsProbabilityMeasure (γ j)] (j : Fin J) :
    (Measure.pi fun i => (volume : Measure I).prod (γ i)).map (fun z => (grow F z j, z j)) =
      ((Measure.pi fun i => (volume : Measure I).prod (γ i)).map fun z => grow F z j).prod
        ((volume : Measure I).prod (γ j)) := by
  set P := Measure.pi fun i => (volume : Measure I).prod (γ i)
  have hind : iIndepFun (fun (i : Fin J) (z : Fin J → I × V) => z i) P :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  let T : Finset (Fin J) := Finset.univ.filter fun i => i.1 < j.1
  have h := hind.indepFun_finset T {j} (by simp [T]) fun _ => measurable_pi_apply _
  let E : ((l : T) → I × V) → Fin J → I × V := fun z l => if h : l ∈ T then z ⟨l, h⟩ else (0, 0)
  have hE : Measurable E := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases hl : l ∈ T
    · have : (fun z : (l : T) → I × V => E z l) = fun z => z ⟨l, hl⟩ := by
        funext z; simp only [E, dif_pos hl]
      rw [this]; exact measurable_pi_apply _
    · have : (fun z : (l : T) → I × V => E z l) = fun _ => (0, 0) := by
        funext z; simp only [E, dif_neg hl]
      rw [this]; exact measurable_const
  have hlast : Measurable fun z : (l : ({j} : Finset (Fin J))) → I × V => z ⟨j, by simp⟩ :=
    measurable_pi_apply _
  have h2 := h.comp (φ := fun z => grow F (E z) j) ((measurable_grow hF j).comp hE) hlast
  have h3 : IndepFun (fun z => grow F z j) (fun z => z j) P := by
    have e : (fun z => grow F z j) =
        (fun z => grow F (E z) j) ∘ fun z (i : T) => z i := by
      funext z
      refine grow_congr F fun l hl => ?_
      have : l ∈ T := by simpa [T] using hl
      simp [E, this]
    rw [e]
    exact h2
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_grow hF j).aemeasurable
    (measurable_pi_apply j).aemeasurable] at h3
  rw [h3]
  congr 1
  exact (measurePreserving_eval (fun i => (volume : Measure I).prod (γ i)) j).map_eq

end marks

section law
variable {V : Type*} [Zero V] [MeasurableSpace V] [StandardBorelSpace V] {J : ℕ}

/-- The joint law is rebuilt one increment at a time. -/
lemma grow_law {ρ : Measure ((Fin J → V) × (Fin J → V))} [IsProbabilityMeasure ρ]
    {γ : Fin J → Measure V} [∀ j, IsProbabilityMeasure (γ j)]
    (hρ : ∀ j : Fin J, ρ.map (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      (ρ.map fun x => (cut j x.1, cut (j + 1) x.2)).prod (γ j))
    {F : Fin J → (Fin J → V) × (Fin J → V) → I → V}
    (hF : ∀ j, Measurable (Function.uncurry (F j)))
    (hF' : ∀ j s, (volume : Measure I).map (F j s) =
      condDistrib (fun x : (Fin J → V) × (Fin J → V) => x.2 j)
        (fun x => (cut j x.1, cut j x.2)) ρ s) {j : ℕ} (hj : j ≤ J) :
    (Measure.pi fun i => (volume : Measure I).prod (γ i)).map (fun z => grow F z j) =
      ρ.map fun x => (cut j x.1, cut j x.2) := by
  induction j with
  | zero =>
    simp only [grow, cut_zero]
    rw [Measure.map_const, Measure.map_const]
    simp
    rfl
  | succ j ih =>
    have hj' : j < J := hj
    let i : Fin J := ⟨j, hj'⟩
    have ih := ih hj'.le
    set P := Measure.pi fun i => (volume : Measure I).prod (γ i)
    set μ := ρ.map fun x => (cut j x.1, cut j x.2) with hμ
    have hcm : Measurable fun x : (Fin J → V) × (Fin J → V) => (cut j x.1, cut j x.2) := by fun_prop
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hcm.aemeasurable
    have e1 : (fun z => grow F z (j + 1)) =
        (fun p : ((Fin J → V) × (Fin J → V)) × (I × V) => append F i p.1 p.2) ∘
          fun z => (grow F z i, z i) := by
      funext z; simp only [grow, dif_pos hj', Function.comp_apply]; rfl
    rw [e1, ← Measure.map_map (measurable_append hF i)
      ((measurable_grow hF _).prodMk (measurable_pi_apply _)), grow_indep hF γ i]
    change (Measure.prod (P.map fun z => grow F z j) _).map _ = _
    rw [ih]
    -- the mark
    let G : ((Fin J → V) × (Fin J → V)) × I → (Fin J → V) × (Fin J → V) :=
      fun p => (p.1.1, Function.update p.1.2 i (F i p.1 p.2))
    have hup : Measurable fun p : (Fin J → V) × V => Function.update p.1 i p.2 :=
      measurable_update'
    have hG : Measurable G := (measurable_fst.comp measurable_fst).prodMk
      (hup.comp ((measurable_snd.comp measurable_fst).prodMk (hF i)))
    have hmark : (μ.prod (volume : Measure I)).map G =
        ρ.map fun x => (cut j x.1, cut (j + 1) x.2) := by
      have h1 : μ ⊗ₘ condDistrib (fun x : (Fin J → V) × (Fin J → V) => x.2 i)
          (fun x => (cut j x.1, cut j x.2)) ρ =
          ρ.map fun x => ((cut j x.1, cut j x.2), x.2 i) :=
        compProd_map_condDistrib ((measurable_pi_apply i).comp measurable_snd).aemeasurable
      have hFi : Measurable fun p : ((Fin J → V) × (Fin J → V)) × I => (p.1, F i p.1 p.2) :=
        measurable_fst.prodMk (hF i)
      have h2 : (μ.prod (volume : Measure I)).map (fun p => (p.1, F i p.1 p.2)) =
          ρ.map fun x => ((cut j x.1, cut j x.2), x.2 i) := by
        rw [← h1]
        ext A hA
        rw [Measure.map_apply hFi hA, Measure.prod_apply (hFi hA), Measure.compProd_apply hA]
        refine lintegral_congr fun s => ?_
        have hFs : Measurable (F i s) := (hF i).comp measurable_prodMk_left
        rw [← hF' i s, Measure.map_apply hFs (measurable_prodMk_left hA)]
        rfl
      have h3 := congrArg (Measure.map fun p : ((Fin J → V) × (Fin J → V)) × V =>
        (p.1.1, Function.update p.1.2 i p.2)) h2
      have hm : Measurable fun p : ((Fin J → V) × (Fin J → V)) × V =>
          (p.1.1, Function.update p.1.2 i p.2) := (measurable_fst.comp measurable_fst).prodMk
        (hup.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hX : Measurable fun x : (Fin J → V) × (Fin J → V) =>
          ((cut j x.1, cut j x.2), x.2 i) :=
        hcm.prodMk ((measurable_pi_apply i).comp measurable_snd)
      rw [Measure.map_map hm hFi, Measure.map_map hm hX] at h3
      refine h3.trans ?_
      congr 1
      funext x
      simp only [Function.comp_apply]
      rw [← cut_succ x.2 i]
    -- the increment
    let U : ((Fin J → V) × (Fin J → V)) × V → (Fin J → V) × (Fin J → V) :=
      fun p => (Function.update p.1.1 i p.2, p.1.2)
    have hU : Measurable U :=
      (hup.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    have e2 : ρ.map (fun x => (cut (j + 1) x.1, cut (j + 1) x.2)) =
        (((μ.prod (volume : Measure I)).map G).prod (γ i)).map U := by
      rw [hmark, ← hρ i, Measure.map_map hU (by fun_prop)]
      congr 1
      funext x
      simp only [U, Function.comp_apply]
      rw [← cut_succ x.1 i]
    have e3 : ((μ.prod (volume : Measure I)).map G).prod (γ i) =
        ((μ.prod (volume : Measure I)).prod (γ i)).map (Prod.map G id) := by
      rw [← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id]
    have e4 : μ.prod ((volume : Measure I).prod (γ i)) =
        ((μ.prod (volume : Measure I)).prod (γ i)).map MeasurableEquiv.prodAssoc :=
      (measurePreserving_prodAssoc _ _ _).map_eq.symm
    rw [e2, e3, Measure.map_map hU (hG.prodMap measurable_id), e4,
      Measure.map_map (measurable_append hF i) (MeasurableEquiv.measurable _)]
    rfl

/-- Realization from one seed. -/
theorem marks {ρ : Measure ((Fin J → V) × (Fin J → V))} [IsProbabilityMeasure ρ]
    {γ : Fin J → Measure V} [∀ j, IsProbabilityMeasure (γ j)]
    (hρ : ∀ j : Fin J, ρ.map (fun x => ((cut j x.1, cut (j + 1) x.2), x.1 j)) =
      (ρ.map fun x => (cut j x.1, cut (j + 1) x.2)).prod (γ j)) :
    ∃ H : Fin J → I × (Fin J → V) → V, (∀ j, Measurable (H j)) ∧
      (∀ j p, H j p = H j (p.1, cut j p.2)) ∧
      ((volume : Measure I).prod (Measure.pi γ)).map (fun p => (p.2, fun j => H j p)) = ρ := by
  have hne : Nonempty V := ⟨0⟩
  choose F hF hF' using fun j : Fin J => Kernel.exists_measurable_map_eq_unitInterval
    (condDistrib (fun x : (Fin J → V) × (Fin J → V) => x.2 j)
        (fun x => (cut j x.1, cut j x.2)) ρ)
  have hlaw := grow_law hρ hF hF' (j := J) le_rfl
  simp only [cut_all, Prod.mk.eta, Measure.map_id'] at hlaw
  obtain ⟨seeds, hseeds, hseeds'⟩ := Measure.exists_measurable_map_eq
    (Measure.pi fun _ : Fin J => (volume : Measure I))
  let join : I × (Fin J → V) → Fin J → I × V := fun p i => (seeds p.1 i, p.2 i)
  have hjoin : Measurable join := measurable_pi_iff.2 fun i =>
    (((measurable_pi_apply i).comp hseeds).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨fun j p => (grow F (join p) J).2 j, fun j => (measurable_pi_apply j).comp
    (measurable_snd.comp ((measurable_grow hF J).comp hjoin)), fun j p => ?_, ?_⟩
  · beta_reduce
    rw [grow_snd F _ j j.2, grow_snd F _ j j.2]
    have : grow F (join p) j = grow F (join (p.1, cut j p.2)) j := by
      refine grow_congr F fun i hi => ?_
      simp [join, cut, hi]
    rw [this]
  · have h1 : ((volume : Measure I).prod (Measure.pi γ)).map join =
        Measure.pi fun i => (volume : Measure I).prod (γ i) := by
      have h2 := (measurePreserving_arrowProdEquivProdArrow I V (Fin J)
        (fun _ => (volume : Measure I)) γ).symm.map_eq
      have h3 : ((volume : Measure I).prod (Measure.pi γ)).map (Prod.map seeds id) =
          (Measure.pi fun _ : Fin J => (volume : Measure I)).prod (Measure.pi γ) := by
        rw [← Measure.map_prod_map _ _ hseeds measurable_id, hseeds', Measure.map_id]
      rw [← h2, ← h3, Measure.map_map (MeasurableEquiv.measurable _) (hseeds.prodMap measurable_id)]
      rfl
    have h4 := congrArg (Measure.map fun z => grow F z J) h1
    rw [Measure.map_map (measurable_grow hF J) hjoin, hlaw] at h4
    refine Eq.trans ?_ h4
    congr 1
    funext p
    refine Prod.ext ?_ rfl
    change p.2 = (grow F (join p) J).1
    rw [grow_fst, cut_all]

end law

/-- The seed together with the first increments is known before step `j`. -/
lemma measurable_before (r J j : ℕ) : Measurable[before r J j]
    fun p : Input r J => ((p.1, cut j p.2) : Input r J) := by
  have h : (fun p : Input r J => ((p.1, cut j p.2) : Input r J)) =
      (fun q : unitInterval × ({i : Fin J // i.1 < j} → Fin r → ℝ) =>
        ((q.1, fun i => if h : i.1 < j then q.2 ⟨i, h⟩ else 0) : Input r J)) ∘
      fun p => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) := by
    funext p
    refine Prod.ext rfl ?_
    funext i
    simp only [cut, Function.comp_apply]
    split_ifs <;> rfl
  rw [h]
  refine Measurable.comp ?_ (comap_measurable _)
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
  by_cases hi : i.1 < j
  · simp only [dif_pos hi]
    exact (measurable_pi_apply (⟨i, hi⟩ : {i : Fin J // i.1 < j})).comp measurable_snd
  · simp [hi]

end Access

#print axioms Access.marks
