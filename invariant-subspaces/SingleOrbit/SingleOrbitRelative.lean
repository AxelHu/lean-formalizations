module
public import SingleOrbit.SingleOrbitBounds
public import FractionalOrbit.SlackRepairQuotient
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

open Module
open scoped BigOperators
namespace DotExplore.SingleOrbit
variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup W] [Module K W]

/-- Actual directed quotient distance; finite-dimensionality of its
image is separately required whenever this natural number is a bound. -/
noncomputable def relDist (A B : Submodule K V) : ℕ :=
  finrank K (A.map B.mkQ)

def relFinite (A B : Submodule K V) : Prop :=
  FiniteDimensional K (A.map B.mkQ)

/-- The map image definition is the genuine quotient A/(A intersect B). -/
theorem relDist_quot (A B : Submodule K V) :
    relDist A B=finrank K (A⧸B.comap A.subtype) := by
  let L:=B.mkQ.domRestrict A
  have hker : LinearMap.ker L=B.comap A.subtype := by
    ext x
    change (B.mkQ x.val=0) ↔ x.val∈B
    exact Submodule.Quotient.mk_eq_zero B
  have hRange : LinearMap.range L=A.map B.mkQ := LinearMap.range_domRestrict A B.mkQ
  have he := L.quotKerEquivRange.finrank_eq
  rw [hker,hRange] at he
  exact he.symm

/-- Distance is preserved by a map whose kernel lies in the second
space. No surjectivity or finite-dimensional ambient assumption. -/
theorem relDist_map (f : V→ₗ[K] W) (A B : Submodule K V)
    (hker : LinearMap.ker f≤B) :
    relDist (A.map f) (B.map f)=relDist A B := by
  let L:=B.mapQ (B.map f) f (Submodule.le_comap_map _ _)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    dsimp [L]
    rw [Submodule.ker_mapQ,Submodule.comap_map_eq,sup_eq_left.mpr hker]
    exact Submodule.mkQ_map_self _
  have he : (A.map B.mkQ).map L=(A.map f).map (B.map f).mkQ := by
    rw [← Submodule.map_comp,← Submodule.map_comp]
    congr 1
  unfold relDist
  rw [← he,← (Submodule.equivMapOfInjective L hL (A.map B.mkQ)).finrank_eq]

/-- Same transfer for finite-dimensionality, in both directions. -/
theorem relFinite_map (f : V→ₗ[K] W) (A B : Submodule K V)
    (hker : LinearMap.ker f≤B) :
    relFinite (A.map f) (B.map f)↔relFinite A B := by
  let L:=B.mapQ (B.map f) f (Submodule.le_comap_map _ _)
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    dsimp [L]
    rw [Submodule.ker_mapQ,Submodule.comap_map_eq,sup_eq_left.mpr hker]
    exact Submodule.mkQ_map_self _
  have he : (A.map B.mkQ).map L=(A.map f).map (B.map f).mkQ := by
    rw [← Submodule.map_comp,← Submodule.map_comp]
    congr 1
  unfold relFinite
  rw [← he]
  let e:=Submodule.equivMapOfInjective L hL (A.map B.mkQ)
  exact ⟨fun h=>e.symm.finiteDimensional,fun h=>e.finiteDimensional⟩

/-- In finite ambient dimension it is the dimension-difference distance. -/
theorem relDist_eq_dist [FiniteDimensional K V] (A B : Submodule K V) :
    relDist A B=dist A B := by
  have hh := DotExplore.Packing.repair_quot_rank B A
  unfold relDist dist
  omega

variable [Fintype I]
/-- Finite simultaneous quotient image: if all images of A under
the individual quotient maps are finite-dimensional, so is its
image under quotient by their common intersection. -/
theorem relFinite_iInf (A : Submodule K V) (B : I→Submodule K V)
    (h : ∀ i,relFinite A (B i)) :
    relFinite A (⨅ i,B i) := by
  classical
  let C : Submodule K V := ⨅ i,B i
  let W' (i : I) := A.map (B i).mkQ
  let : ∀ i,FiniteDimensional K (W' i) := h
  let L : A→ₗ[K](∀ i,W' i) := LinearMap.pi (fun i=>
    ((B i).mkQ.comp A.subtype).codRestrict (W' i)
      (fun x=>Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩))
  have hker : LinearMap.ker L=C.comap A.subtype := by
    ext x
    rw [LinearMap.mem_ker,Submodule.mem_comap]
    change L x=0 ↔ x.val∈C
    constructor
    · intro he
      apply (Submodule.mem_iInf B).mpr
      intro i
      have hh := congrArg (fun z : (∀ i,W' i)=>(z i).val) he
      change (B i).mkQ x.val=0 at hh
      exact (Submodule.Quotient.mk_eq_zero (B i)).mp hh
    · intro hx
      ext i
      change (B i).mkQ x.val=0
      exact (Submodule.Quotient.mk_eq_zero (B i)).mpr (((Submodule.mem_iInf B).mp hx) i)
  have hr : FiniteDimensional K (A⧸C.comap A.subtype) := by
    rw [← hker]
    have hf : FiniteDimensional K ((i : I) → W' i) := inferInstance
    have hrange : FiniteDimensional K (LinearMap.range L) := inferInstance
    let e : (A⧸LinearMap.ker L) →ₗ[K] LinearMap.range L := L.quotKerEquivRange.toLinearMap
    exact Module.Finite.of_injective e (by exact L.quotKerEquivRange.injective)
  let Lc:=C.mkQ.domRestrict A
  have hc : LinearMap.ker Lc=C.comap A.subtype := by
    ext x
    change C.mkQ x.val=0 ↔ x.val∈C
    exact Submodule.Quotient.mk_eq_zero C
  have hR : LinearMap.range Lc=A.map C.mkQ := LinearMap.range_domRestrict A C.mkQ
  unfold relFinite
  change FiniteDimensional K (A.map C.mkQ)
  rw [← hR]
  have : FiniteDimensional K (A⧸LinearMap.ker Lc) := by rwa [hc]
  exact Lc.quotKerEquivRange.finiteDimensional

end DotExplore.SingleOrbit

end
