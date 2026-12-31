module
public import CommutingLifts.LieVerticesFibreIdeal

/-!
# Lifting all ideal endomorphisms along a split group projection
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

def generate (v : ↥(J {s.up K w})) : A →ₗ[A] ↥(J {s.up K w}) :=
  LinearMap.toSpanSingleton A _ v

theorem generates : Function.Surjective (s.generate w (s.start w)) :=
  s.generated w

theorem relations (f : End R ↥(I {w})) :
    (s.generate w (s.start w)).ker ≤ (s.generate w (s.enter w (f (point w)))).ker := by
  intro a ha
  have he : a * s.up K w = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  refine s.annihilator a w (f (point w)).val ?_ he
  intro b hb
  have h0 : b • point w = 0 := Subtype.ext hb
  have ht : b • f (point w) = 0 := by rw [← map_smul,h0,map_zero]
  exact congrArg Subtype.val ht

def lift (f : End R ↥(I {w})) : End A ↥(J {s.up K w}) :=
  LinearMap.liftOfSurjective (s.generates w)
    ⟨s.generate w (s.enter w (f (point w))),s.relations w f⟩

theorem lift_start (f : End R ↥(I {w})) :
    s.lift w f (s.start w) = s.enter w (f (point w)) := by
  have he := LinearMap.equivOfSurjective_apply (s.generates w) (s.relations w f) (m := 1)
  change s.lift w f ((1 : A) • s.start w) = (1 : A) • s.enter w (f (point w)) at he
  simpa only [one_smul] using he

theorem lift_enter (f : End R ↥(I {w})) (x : ↥(I {w})) :
    s.lift w f (s.enter w x) = s.enter w (f x) := by
  obtain ⟨b,hb⟩ := mem_span_singleton.mp x.property
  have he : b • point w = x := Subtype.ext hb
  rw [← he,s.enter_smul,map_smul,map_smul,s.enter_smul]
  exact congrArg (s.up K b • ·) (s.lift_start w f)

theorem surjective : Function.Surjective (s.reduce w) := by
  intro f
  refine ⟨s.lift w f, LinearMap.ext fun x => ?_⟩
  rw [reduce_apply,lift_enter,exit_enter]

variable [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (h : s.Elementary p)

include h in
theorem reflects_zero (f : End A ↥(J {s.up K w})) (hf : IsIdempotentElem f)
    (hz : s.reduce w f = 0) : f = 0 := by
  let u := s.start w
  obtain ⟨a,ha⟩ := s.generated w (f u)
  have van : s.down K a • point w = 0 := by
    have he := LinearMap.congr_fun hz (point w)
    change s.exit w (f u) = 0 at he
    rwa [← ha,exit_smul,start,exit_enter] at he
  let k := a - s.up K (s.down K a)
  have hk : s.down K k = 0 := by rw [show k = a - s.up K (s.down K a) from rfl,map_sub,s.left,sub_self]
  have zero : s.up K (s.down K a) • u = 0 := by
    rw [show u = s.start w from rfl,start,← enter_smul,van]
    exact Subtype.ext (map_zero (s.up K))
  have he : k • u = f u := by
    have hs : k • u = a • u - s.up K (s.down K a) • u :=
      _root_.sub_smul a (s.up K (s.down K a)) u
    exact hs.trans ((congrArg (a • u - ·) zero).trans ((sub_zero _).trans ha))
  have hf0 : k • f u = f u := by rw [← map_smul,he];exact LinearMap.congr_fun hf.eq u
  have hzero : f u = 0 := Subtype.ext
    (s.no_left_fixed h k (f u).val hk (congrArg Subtype.val hf0))
  apply LinearMap.ext
  intro x
  obtain ⟨b,rfl⟩ := s.generated w x
  change f (b • u) = 0
  rw [map_smul,hzero,smul_zero]

end Section
end Fibre

end LieVertices

end
end CommutingLifts
