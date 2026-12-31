module

public import CommutingLifts.LieVerticesIndFixedTerm

/-!
# Equivariant trace to the actual kernel invariants
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {R G T A : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)
    (S : Subgroup G) (hs : Function.Surjective (φ.comp S.subtype))

/-- The unnormalised transfer. Infinite index gives zero, in agreement with
the index convention in mathlib. Only a unit index is used for the splitting. -/
def traceMap : small ρ φ S →ₗ[R] A :=
  if _h : Finite (G ⧸ S) then
    letI := Fintype.ofFinite (G ⧸ S)
    ∑ q : G ⧸ S, term ρ φ S hs q
  else 0

theorem traceMap_finite [Fintype (G ⧸ S)] :
    traceMap ρ φ S hs = ∑ q : G ⧸ S, term ρ φ S hs q := by
  rw [traceMap,dite_eq_left (inferInstance : Finite (G ⧸ S))]
  congr 1
  ext
  simp

theorem traceMap_move (g : G) (x : small ρ φ S) :
    traceMap ρ φ S hs (deflate (Norms.sub ρ S) (φ.comp S.subtype) hs (φ g) x) =
      ρ g (traceMap ρ φ S hs x) := by
  by_cases h : Finite (G ⧸ S)
  · let _ := Fintype.ofFinite (G ⧸ S)
    rw [traceMap_finite,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    rw [← Equiv.sum_comp (MulAction.toPerm (β := G ⧸ S) g)]
    exact sum_congr rfl (fun q _ => term_move ρ φ S hs g q x)
  · simp [traceMap,h]

theorem traceMap_fixed (x : small ρ φ S) : traceMap ρ φ S hs x ∈ invariants ρ φ := by
  intro k
  change ρ k.val (traceMap ρ φ S hs x) = _
  rw [← traceMap_move,MonoidHom.mem_ker.mp k.property,map_one]
  rfl

def transfer : small ρ φ S →ₗ[R] invariants ρ φ :=
  (traceMap ρ φ S hs).codRestrict (invariants ρ φ) (traceMap_fixed ρ φ S hs)

@[simp] theorem transfer_apply (x : small ρ φ S) :
    (transfer ρ φ S hs x).val = traceMap ρ φ S hs x := rfl

theorem transfer_move (t : T) (x : small ρ φ S) :
    transfer ρ φ S hs (deflate (Norms.sub ρ S) (φ.comp S.subtype) hs t x) =
      deflate ρ φ hφ t (transfer ρ φ S hs x) := by
  obtain ⟨g,rfl⟩ := hφ t
  apply Subtype.ext
  rw [deflate_move]
  exact traceMap_move ρ φ S hs g x

end
end CommutingLifts.LieVertices.IndFixed
