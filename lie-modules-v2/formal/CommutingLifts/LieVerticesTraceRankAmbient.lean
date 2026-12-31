module

public import CommutingLifts.LieVerticesTraceRankBound

/-!
# Realizing the range of the Lie norm on a single free group ring
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Smith

variable {n : ℕ} (R : Type) [CommRing R] (P : Subgroup (Sn n))

/-- One integral presentation for the norms in all characteristics. -/
def ambient : End R (A R (Sn n)) :=
  (sub (regular R (Sn n)) P).norm.comp (right (element R n))

variable {R}

theorem ambient_apply (x : A R (Sn n)) (v : ideal (element R n))
    (hx : right (element R n) x = v.val) :
    ambient R P x = ((sub (lieRep R n) P).norm v).val := by
  rw [ambient,LinearMap.comp_apply,hx,norm_apply,norm_apply]
  change _ = (ideal (element R n)).subtype (∑ g : P, sub (lieRep R n) P g v)
  rw [map_sum]
  rfl

theorem ambient_image (x : ideal (element R n)) :
    x.val ∈ (ambient R P).range ↔ x ∈ LinearMap.range (sub (lieRep R n) P).norm := by
  constructor
  · rintro ⟨z,hz⟩
    let v : ideal (element R n) := ⟨right (element R n) z,z,rfl⟩
    exact ⟨v,Subtype.ext ((ambient_apply P z v rfl).symm.trans hz)⟩
  rintro ⟨v,rfl⟩
  obtain ⟨z,hz⟩ := v.property
  exact ⟨z,ambient_apply P z v hz⟩

variable (R)

def ambient_equiv : LinearMap.range (sub (lieRep R n) P).norm ≃ₗ[R] (ambient R P).range := by
  let L := ideal (element R n)
  let f := (sub (lieRep R n) P).norm
  let j : f.range →ₗ[R] (ambient R P).range :=
    (L.subtype.comp f.range.subtype).codRestrict _ fun x =>
      (ambient_image P x.val).mpr x.property
  apply LinearEquiv.ofBijective j
  constructor
  · intro x y h
    have hz := congrArg (fun a : (ambient R P).range => a.val) h
    exact Subtype.ext (Subtype.ext hz)
  intro w
  obtain ⟨z,hz⟩ := w.property
  let v : L := ⟨right (element R n) z,z,rfl⟩
  exact ⟨⟨f v,v,rfl⟩,Subtype.ext ((ambient_apply P z v rfl).symm.trans hz)⟩

theorem ambient_rank :
    finrank R (ambient R P).range = finrank R (LinearMap.range (sub (lieRep R n) P).norm) :=
  (ambient_equiv R P).finrank_eq.symm

end
end CommutingLifts.LieVertices.TraceRank
