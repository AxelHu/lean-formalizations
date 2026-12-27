module
public import FractionalOrbit.SlackRepair
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.Packing
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
 [FiniteDimensional K V] [Fintype I]

omit [Fintype I] in
theorem repair_quot_rank (H W : Submodule K V) :
    finrank K (W.map H.mkQ)+finrank K (W⊓H : Submodule K V)=finrank K W := by
  let L := H.mkQ.domRestrict W
  have hrange : LinearMap.range L=W.map H.mkQ := LinearMap.range_domRestrict W H.mkQ
  have hker : (LinearMap.ker L).map W.subtype=W⊓H := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,?_⟩
      have hh : H.mkQ w.val=0 := hw
      exact (Submodule.Quotient.mk_eq_zero H).mp hh
    · rintro ⟨hw,hH⟩
      exact ⟨⟨v,hw⟩,by change H.mkQ v=0; exact (Submodule.Quotient.mk_eq_zero H).mpr hH,rfl⟩
  have hh := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange,← hker,Submodule.finrank_map_subtype_eq] at *
  exact hh

/-- Projecting a feasible packing through H produces an additively
slack-feasible quotient packing, with slack precisely bounded by the
unused capacity of the actual test H. -/
theorem quotient_slack (U : I→Submodule K V) (H : Submodule K V)
    (x : I→ℚ) (hf : feasible U x) (A : Submodule K (V⧸H)) :
    rowValue x (profile (fun i=>(U i).map H.mkQ) A) ≤
      (finrank K A:ℚ)+((finrank K H:ℚ)-rowValue x (profile U H)) := by
  let B:=A.comap H.mkQ
  have hB : B.map H.mkQ=A := Submodule.map_comap_eq_of_surjective H.mkQ_surjective _
  have hHB : H≤B := Submodule.le_comap_mkQ H A
  have hdim := repair_quot_rank H B
  rw [hB,inf_eq_right.mpr hHB] at hdim
  have hprof (i : I) : profile (fun i=>(U i).map H.mkQ) A i + profile U H i=profile U B i := by
    unfold profile
    have he : (U i⊓B).map H.mkQ=(U i).map H.mkQ⊓A := by
      exact Submodule.map_inf_eq_map_inf_comap.symm
    have hh := repair_quot_rank H (U i⊓B)
    rw [he,show (U i⊓B)⊓H=U i⊓H by rw [inf_assoc,inf_eq_right.mpr hHB]] at hh
    exact hh
  have hrow : rowValue x (profile (fun i=>(U i).map H.mkQ) A)+rowValue x (profile U H)=
      rowValue x (profile U B) := by
    unfold rowValue
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add,← Nat.cast_add,hprof]
  have hdQ : (finrank K A:ℚ)+finrank K H=finrank K B := by exact_mod_cast hdim
  linarith [hf B]

/-- Repair quotient weights at a cost at most the slack of the tested H. -/
theorem quotient_slack_repair (U : I→Submodule K V) (H : Submodule K V)
    (x : I→ℚ) (hx : ∀ i,0≤x i) (hf : feasible U x) :
    ∃ y : I→ℚ,(∀ i,0≤y i) ∧ (∀ i,y i≤x i) ∧
      feasible (fun i=>(U i).map H.mkQ) y ∧
      (∑ i,x i)-((finrank K H:ℚ)-rowValue x (profile U H))≤∑ i,y i :=
  additive_slack_repair (fun i=>(U i).map H.mkQ) x _ hx (sub_nonneg.mpr (hf H))
    (quotient_slack U H x hf)

end DotExplore.Packing

end
