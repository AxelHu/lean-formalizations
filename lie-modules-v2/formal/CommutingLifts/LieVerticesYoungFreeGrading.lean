module

public import CommutingLifts.LieVerticesYoungFreeBasis
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# The intrinsic homogeneous pieces span and are independent
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Classical TensorProduct

variable {A D R : Type} [CommRing R] {w : A → Multiset D} {α β : Multiset D} {x : A}

theorem sup_bracket {u v : FreeLieAlgebra R A} (hu : u ∈ ⨆ α, freePiece R w α)
    (hv : v ∈ ⨆ β, freePiece R w β) : ⁅u,v⁆ ∈ ⨆ γ, freePiece R w γ := by
  induction hu using Submodule.iSup_induction' with
  | mem α a ha =>
    induction hv using Submodule.iSup_induction' with
    | mem β b hb =>
      exact mem_iSup_of_mem (α+β) (Generated.lie ((free_mem _).mp ha) ((free_mem _).mp hb))
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
  | zero => rw [zero_lie]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂

theorem free_sup (R : Type) [CommRing R] (w : A → Multiset D) :
    (⨆ α, freePiece R w α) = ⊤ := by
  let L : LieSubalgebra R (FreeLieAlgebra R A) :=
    ⟨⨆ α, freePiece R w α,fun hu hv => sup_bracket hu hv⟩
  let f : A → L := fun a => ⟨FreeLieAlgebra.of R a,
    mem_iSup_of_mem (p := freePiece R w) (w a) (Generated.letter a)⟩
  have h : L.incl.comp (FreeLieAlgebra.lift R f) = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro a
    rw [LieHom.comp_apply,FreeLieAlgebra.lift_of_apply]
    rfl
  refine eq_top_iff.mpr ?_
  intro u _
  have he : (FreeLieAlgebra.lift R f u).val = u := DFunLike.congr_fun h u
  exact he ▸ (FreeLieAlgebra.lift R f u).property

def project (w : A → Multiset D) (α : Multiset D) : W R A →ₗ[R] W R A :=
  extend fun v => if degree w v = α then letterWord R v else 0

theorem project_grade (α : Multiset D) {u : W R A} (h : u ∈ homogeneous R w β) :
    project w α u = if β = α then u else 0 := by
  induction h using span_induction with
  | mem _ h =>
    obtain ⟨v,hv,rfl⟩ := h
    change degree w v = β at hv
    rw [project,extend_word,hv]
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [map_add,ha,hb]
    split <;> simp
  | smul _ _ _ ih =>
    rw [map_smul,ih]
    split <;> simp

theorem project_read (α : Multiset D) {u : FreeLieAlgebra R A} (h : u ∈ freePiece R w β) :
    project w α (readFree R A u) = if β = α then readFree R A u else 0 :=
  project_grade α (ordinary_le R w β (readFree_generated h)).1

theorem free_independent (R A : Type) [CommRing R] [Finite A] :
    iSupIndep (freePiece R (@singleWeight A)) := by
  intro α
  rw [disjoint_def]
  intro u hu hu'
  have h : project singleWeight α (readFree R A u) = 0 := by
    clear hu
    induction hu' using Submodule.iSup_induction' with
    | mem β v hv =>
      induction hv using Submodule.iSup_induction' with
      | mem h v hv => rw [project_read α hv,ite_eq_right h]
      | zero => rw [map_zero,map_zero]
      | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | zero => rw [map_zero,map_zero]
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  rw [project_read α hu,ite_eq_left rfl] at h
  exact readFree_zero (single_positive A) (single_bounded A α.card) le_rfl hu h

/-- Faithful associative realization of the free Lie algebra on a finite alphabet.
No hypothesis on the characteristic or the absence of torsion is needed. -/
theorem readFree_injective (R A : Type) [CommRing R] [Finite A] :
    Function.Injective (readFree R A) := by
  change Function.Injective (readFree R A).toLinearMap
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  change readFree R A u = 0 at hu
  have hm : u ∈ ⨆ α, freePiece R singleWeight α := by rw [free_sup]; exact mem_top
  obtain ⟨f,hf,rfl⟩ := (mem_iSup_iff_exists_finsupp _ _).mp hm
  rw [Finsupp.sum,map_sum] at hu
  rw [Finsupp.sum]
  apply sum_eq_zero
  intro α hα
  have he := congrArg (project singleWeight α) hu
  rw [map_sum,map_zero,sum_eq_single_of_mem α hα,project_read α (hf α),ite_eq_left rfl] at he
  · exact readFree_zero (single_positive A) (single_bounded A α.card) le_rfl (hf α) he
  intro β _ hβ
  rw [project_read α (hf β),ite_eq_right hβ]

end
end CommutingLifts.LieVertices.Young
