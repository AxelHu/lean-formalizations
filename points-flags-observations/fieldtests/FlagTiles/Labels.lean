import FlagTiles.Rounding

/-! # Countable measurable labels and their exact boundaries -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace FlagTiles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles

section Labels

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}

@[ext]
structure Label (d : ℕ) where
  frame : Frame d
  integral : Integral frame

instance : One (Label d) := ⟨⟨1,integral_one⟩⟩
instance : Inhabited (Label d) := ⟨1⟩
instance : MeasurableSpace (Label d) := ⊤
instance : MeasurableSingletonClass (Label d) where
  measurableSet_singleton _ := trivial

def entries (X : Frame d) (i j : Fin d) := ⌊X.val i j⌋

lemma Whole.exact (h : Whole X) (i j : Fin d) :
    (entries X i j : ℝ) = X.val i j := by
  obtain ⟨z,hz⟩ := h i j
  rw [entries,← hz,Int.floor_intCast]

lemma Whole.eq (hx : Whole X) (hy : Whole Y) (he : entries X = entries Y) : X = Y := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  exact (hx.exact i j).symm.trans (by rw [he]; exact hy.exact i j)

instance : Countable (Label d) := by
  apply Function.Injective.countable (f := fun q : Label d ↦ entries q.frame)
  exact fun a b h ↦ Label.ext (a.integral.whole.eq b.integral.whole h)

def label (X : Frame d) : Label d :=
  if h : CutRecovery.Lower X then
    ⟨(exists_fit h).choose,(exists_fit h).choose_spec.1⟩
  else 1

def rest (X : Frame d) := (label X).frame⁻¹ * X

lemma fractional (hx : CutRecovery.Lower X) : Box (rest X) := by
  unfold rest label
  rw [dif_pos hx]
  exact (exists_fit hx).choose_spec.2

lemma rest_lower (hx : CutRecovery.Lower X) : CutRecovery.Lower (rest X) :=
  lower_mul (label X).integral.inv.lower hx

lemma decompose (X : Frame d) : (label X).frame * rest X = X :=
  mul_inv_cancel_left _ _

theorem criterion (hx : CutRecovery.Lower X) (q : Label d) :
    label X = q ↔ Box (q.frame⁻¹ * X) := by
  refine ⟨fun h ↦ h ▸ fractional hx,fun h ↦ Label.ext ?_⟩
  exact unique_fit hx ⟨(label X).integral,fractional hx⟩ ⟨q.integral,h⟩

end Labels

section Measurable

variable {d : ℕ} {X Y Z M N : Frame d} {i j k : Fin d}
variable {Ω : Type*} [MeasurableSpace Ω] {F G : Ω → Frame d}

lemma times_m (hf : BorelFrame F) (hg : BorelFrame G) :
    BorelFrame (fun x ↦ F x * G x) := by
  intro i j
  simp only [Units.val_mul,Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ ↦ (hf i k).mul (hg k j)

lemma lower_m (hf : BorelFrame F) : MeasurableSet {x | CutRecovery.Lower (F x)} := by
  have e : {x | CutRecovery.Lower (F x)} =
      {x | ∀ a b, a < b → (F x).val a b = 0} ∩
      {x | ∀ a b, a < b → (F x).inv a b = 0} ∩
      {x | ∀ a, (F x).val a a = 1} ∩ {x | ∀ a, (F x).inv a a = 1} := by
    ext x
    exact ⟨fun h ↦ ⟨⟨⟨h.left,h.right⟩,h.unit⟩,h.counit⟩,
      fun h ↦ ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [e]
  simp only [setOf_forall]
  exact (((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_eq_fun (hf i j) measurable_const).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun (hf.inverse i j) measurable_const)).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hf i i) measurable_const)).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (hf.inverse i i) measurable_const)

lemma box_m (hf : BorelFrame F) : MeasurableSet {x | Box (F x)} := by
  simp only [Box,setOf_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_Ico.preimage (hf i j)

theorem label_m (hf : BorelFrame F) : Measurable fun x ↦ label (F x) := by
  apply measurable_to_countable
  intro y
  let q := label (F y)
  have e : (fun x ↦ label (F x)) ⁻¹' {q} =
      {x | CutRecovery.Lower (F x)} ∩ {x | Box (q.frame⁻¹ * F x)} ∪
      {x | CutRecovery.Lower (F x)}ᶜ ∩ {x | (1 : Label d) = q} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_inter_iff,mem_setOf_eq,mem_compl_iff]
    by_cases hx : CutRecovery.Lower (F x)
    · simp only [hx,criterion hx,true_and,not_true_eq_false,false_and,or_false]
    · simp [label,hx]
  rw [e]
  have hc : BorelFrame (fun _ : Ω ↦ q.frame⁻¹) := fun _ _ ↦ measurable_const
  exact ((lower_m hf).inter (box_m (times_m hc hf))).union
    ((lower_m hf).compl.inter (measurableSet_setOf.mpr measurable_const))

end Measurable

end FlagTiles
end
