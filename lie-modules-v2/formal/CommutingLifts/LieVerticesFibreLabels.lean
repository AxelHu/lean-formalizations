module
public import CommutingLifts.LieVerticesNormOperators

/-!
# Transfer of primitive labels, projectivity and isomorphism through a split extension
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Fibre
namespace Section

open MonoidAlgebra Module Submodule

variable {K G H : Type} [Field K] [Group G] [Group H] (s : Section G H)

local notation "A" => MonoidAlgebra K G
local notation "R" => MonoidAlgebra K H

local notation "I" => Submodule.span (MonoidAlgebra K H)
local notation "J" => Submodule.span (MonoidAlgebra K G)

variable (w : MonoidAlgebra K H)

open Actual

theorem by_generator (f g : End A ↥(J {s.up K w}))
    (h : f (s.start w) = g (s.start w)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨b,rfl⟩ := s.generated w x
  rw [map_smul,map_smul,h]

def extend : End R ↥(I {w}) →+* End A ↥(J {s.up K w}) where
  toFun := s.lift w
  map_zero' := by
    apply s.by_generator
    rw [s.lift_start]
    exact Subtype.ext (map_zero (s.up K))
  map_one' := by
    apply s.by_generator
    rw [s.lift_start]
    rfl
  map_add' f g := by
    apply s.by_generator
    rw [s.lift_start,LinearMap.add_apply,LinearMap.add_apply,s.lift_start,s.lift_start]
    exact Subtype.ext (map_add (s.up K) _ _)
  map_mul' f g := by
    apply s.by_generator
    rw [s.lift_start, mul_apply_eq_comp,mul_apply_eq_comp,s.lift_start,s.lift_enter]

theorem retract (x : End R ↥(I {w})) : s.reduce w (s.extend w x) = x := by
  apply LinearMap.ext
  intro y
  change s.exit w (s.lift w x (s.enter w y)) = x y
  rw [s.lift_enter,s.exit_enter]

theorem stable [Fintype G] : StablePowers (End A ↥(J {s.up K w})) := by
  let : FiniteDimensional K A := Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  let V := J {s.up K w}
  let : FiniteDimensional K V := Module.Finite.of_injective (V.subtype.restrictScalars K)
    V.subtype_injective
  exact group_stable (K := K) (P := V)

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (h : s.Elementary p)
    {e f : Module.End (MonoidAlgebra K G) ↥(Submodule.span (MonoidAlgebra K G) {s.up K w})}

include h in
theorem reduce_primitive (he : Primitive e) : Primitive (s.reduce w e) := by
  let := s.stable w
  exact he.image (s.reduce w) (fun hz => he.nonzero (s.reflects_zero w h e he.idem hz))
    (fun y _ => s.surjective w y)

include h in
theorem same_iff (he : Primitive e) (hf : Primitive f) :
    Same (s.reduce w e) (s.reduce w f) ↔ Same e f := by
  let := s.stable w
  exact ⟨he.lift_same (B := End R ↥(I {w})) hf (s.reduce w) (s.reduce_primitive w h he).nonzero
    (s.reduce_primitive w h hf).nonzero (fun _ => s.surjective w _)
    (fun _ => s.surjective w _), fun hil => hil.map (B := End R ↥(I {w})) (s.reduce w)⟩

include h in
theorem projective_iff [Fintype H] (he : Primitive e) :
    Projective R (s.reduce w e).range ↔ Projective A e.range := by
  let := s.stable w
  rw [projective_right (he.idem.map (s.reduce w)),projective_right he.idem]
  constructor
  · rintro ⟨v,hv⟩
    let y := rightOp (s.enter w v)
    have hy : s.reduce w (e*y*e) = s.reduce w e := by
      rw [map_mul,map_mul,show s.reduce w y = _ from s.lift_right w v,hv,
        ← map_mul,he.idem.eq,← map_mul,he.idem.eq]
    have hp := s.reduce_primitive w h he
    obtain ⟨z,hz⟩ := he.inverse_of_image (B := End R ↥(I {w})) (Inside.sandwich he.idem y) (s.reduce w)
      (by rw [hy];exact hp.idem) (by rw [hy];exact hp.nonzero)
    apply (norm_right_iff e).mp
    have ht := (norm_right_iff y).mpr ⟨_,rfl⟩
    rw [← hz,map_mul,map_mul,map_mul]
    exact ((ht.left _).right _).left _
  · rintro ⟨v,hv⟩
    exact ⟨s.exit w v,(s.reduce_right w v).symm.trans (congrArg (s.reduce w) hv)⟩

end Section
end Fibre

end LieVertices

end
end CommutingLifts
