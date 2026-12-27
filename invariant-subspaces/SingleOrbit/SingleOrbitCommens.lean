module
public import SingleOrbit.SingleOrbitReader
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

open Module
namespace DotExplore.SingleOrbit
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem relFinite_quot (A B : Submodule K V) :
    relFinite A B↔FiniteDimensional K (A⧸B.comap A.subtype) := by
  let L:=B.mkQ.domRestrict A
  have hker : LinearMap.ker L=B.comap A.subtype := by
    ext x
    change (B.mkQ x.val=0) ↔ x.val∈B
    exact Submodule.Quotient.mk_eq_zero B
  have hRange : LinearMap.range L=A.map B.mkQ := LinearMap.range_domRestrict A B.mkQ
  unfold relFinite
  rw [←hker,←hRange]
  exact ⟨fun h=>L.quotKerEquivRange.symm.finiteDimensional,fun h=>L.quotKerEquivRange.finiteDimensional⟩

theorem relFinite_mono_left {A A' B : Submodule K V} (h : A≤A')
    (hf : relFinite A' B) : relFinite A B := by
  unfold relFinite at *
  exact Submodule.finiteDimensional_of_le (Submodule.map_mono h)

theorem relDist_mono_left {A A' B : Submodule K V} (h : A≤A')
    (hf : relFinite A' B) : relDist A B≤relDist A' B := by
  unfold relFinite at hf
  unfold relDist
  exact Submodule.finrank_mono (Submodule.map_mono h)

theorem relFinite_of_le {A B : Submodule K V} (h : A≤B) : relFinite A B := by
  have hh : A.map B.mkQ=⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.map_le_iff_le_comap.mpr
    change A≤LinearMap.ker B.mkQ
    rwa [Submodule.ker_mkQ]
  unfold relFinite
  rw [hh]
  infer_instance

theorem relFinite_sup_left {A B C : Submodule K V} (ha : relFinite A C)
    (hb : relFinite B C) : relFinite (A⊔B) C := by
  unfold relFinite at *
  rw [Submodule.map_sup]
  infer_instance

theorem relFinite_triangle {A B C : Submodule K V} (ha : relFinite A B)
    (hb : relFinite B C) : relFinite A C ∧ relDist A C≤relDist A B+relDist B C := by
  let P:=B.comap A.subtype
  obtain ⟨Q,hQ⟩:=Submodule.exists_isCompl P
  have hP : FiniteDimensional K (A⧸P) := (relFinite_quot A B).mp ha
  have hQfin : FiniteDimensional K Q := (P.quotientEquivOfIsCompl Q hQ).finiteDimensional
  have hQdim : finrank K Q=relDist A B := by
    rw [relDist_quot]
    exact (P.quotientEquivOfIsCompl Q hQ).finrank_eq.symm
  have hPA : P.map A.subtype≤B := Submodule.map_comap_le _ _
  have hsum : P.map A.subtype⊔Q.map A.subtype=A := by
    rw [←Submodule.map_sup,hQ.sup_eq_top,Submodule.map_top,Submodule.range_subtype]
  have hpfin := relFinite_mono_left hPA hb
  have hQmap : FiniteDimensional K (Q.map A.subtype) := inferInstance
  have hqfin : relFinite (Q.map A.subtype) C := by unfold relFinite; infer_instance
  have hfin : relFinite A C := by rw [←hsum]; exact relFinite_sup_left hpfin hqfin
  refine ⟨hfin,?_⟩
  have hp : relDist (P.map A.subtype) C≤relDist B C := relDist_mono_left hPA hb
  have hq : relDist (Q.map A.subtype) C≤relDist A B := by
    unfold relDist
    calc
      finrank K ((Q.map A.subtype).map C.mkQ)≤finrank K (Q.map A.subtype) :=
        Submodule.finrank_map_le _ _
      _=finrank K Q := (Submodule.equivMapOfInjective A.subtype Subtype.val_injective Q).finrank_eq.symm
      _=relDist A B:=hQdim
  have hsup : relDist A C≤relDist (P.map A.subtype) C+relDist (Q.map A.subtype) C := by
    unfold relDist
    have he := congrArg (fun Z : Submodule K V=>finrank K (Z.map C.mkQ)) hsum
    change finrank K ((P.map A.subtype⊔Q.map A.subtype).map C.mkQ)=_ at he
    rw [Submodule.map_sup] at he
    unfold relFinite at hpfin hqfin
    have hh := Submodule.finrank_sup_add_finrank_inf_eq ((P.map A.subtype).map C.mkQ)
      ((Q.map A.subtype).map C.mkQ)
    omega
  omega

theorem relFinite_pair_inf {A B C : Submodule K V} (ha : relFinite A B) (hb : relFinite A C) :
    relFinite A (B⊓C) := by
  let F : Bool→Submodule K V := fun b=>if b then B else C
  have he : (⨅ b,F b)=B⊓C := by
    apply le_antisymm
    · exact le_inf (iInf_le F true) (iInf_le F false)
    · apply le_iInf
      intro b
      cases b
      · exact inf_le_right
      · exact inf_le_left
  rw [←he]
  apply relFinite_iInf
  intro b
  cases b
  · exact hb
  · exact ha

def commensurable (A B : Submodule K V) : Prop := relFinite A B ∧ relFinite B A

theorem commens_trans {A B C : Submodule K V} (h : commensurable A B)
    (h' : commensurable B C) : commensurable A C :=
  ⟨(relFinite_triangle h.1 h'.1).1,(relFinite_triangle h'.2 h.2).1⟩

/-- Commensurability class as a genuine sublattice. -/
def commensLattice (A : Submodule K V) : Sublattice (Submodule K V) where
  carrier := {B | commensurable B A}
  supClosed' := by
    intro B hb C hc
    change commensurable B A at hb
    change commensurable C A at hc
    exact ⟨relFinite_sup_left hb.1 hc.1,(relFinite_triangle hb.2 (relFinite_of_le le_sup_left)).1⟩
  infClosed' := by
    intro B hb C hc
    change commensurable B A at hb
    change commensurable C A at hc
    exact ⟨relFinite_mono_left inf_le_left hb.1,relFinite_pair_inf hb.2 hc.2⟩

end DotExplore.SingleOrbit

end
