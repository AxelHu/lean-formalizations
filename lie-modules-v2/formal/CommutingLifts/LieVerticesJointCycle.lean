module
public import CommutingLifts.LieVerticesJointReduction

/-!
# Extending a cycle by zero on the complementary complex commutes with both readings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Actual ChainPass Matrix MulAction
namespace Joint

variable {G X Y Z K : Type} [Group G] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable {A : Data G K X} {B : Data G K Y} {C : Data G K Z}

open LocalBasis

abbrev Data.readAt (A : Data G K X) := read (A := A.space) A.square A.h.asModuleEquiv.symm

namespace Section

variable (s : Section A B) (x : cycles A.d)

def extend : cycles B.d :=
  ⟨s.i.f * x.val * s.r.f,by
    change B.d * (s.i.f * x.val * s.r.f) = s.i.f * x.val * s.r.f * B.d
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.i.closed,Matrix.mul_assoc _ _ x.val,cycle]
    simp only [Matrix.mul_assoc,s.r.closed]⟩

theorem read_extend (v : B.space) : B.readAt (s.extend x) v =
    s.i.hom (A.readAt x (s.r.hom v)) := by
  obtain ⟨y,rfl⟩ := B.h.asModuleEquiv.symm.surjective v
  obtain ⟨v,rfl⟩ := (boundaries _).mkQ_surjective y
  unfold Data.readAt
  rw [read_mk,Arrow.hom_at,Arrow.slide,at_cycle,read_mk,Arrow.hom_at,Arrow.slide,at_cycle]
  apply congrArg
  apply congrArg
  apply Subtype.ext
  change (s.i.f * x.val * s.r.f) *ᵥ v.val = s.i.f *ᵥ (x.val *ᵥ (s.r.f *ᵥ v.val))
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]


open LocalBasis
variable {P : Subgroup G} [MulAction P X] [MulAction P Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (a : Based P A.ρ) (b : Based P B.ρ)

omit [Fact p.Prime] [CharP K p] in
include a b in
theorem stable_first (hx : ∀ (g : P) i j, x.val (g • i) (g • j) = x.val i j)
    (g : P) (i : Y) (j : X) : (s.i.f * x.val) (g • i) (g • j) =
      (s.i.f * x.val) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (toPerm (β := X) g)
    (fun k => s.i.f (g • i) k * x.val k (g • j))]
  exact sum_congr rfl fun k _ => congrArg₂ (· * ·) (s.i.fixed_arrow a b g i k) (hx g k j)

omit [Fact p.Prime] [CharP K p] in
include a b in
theorem stable_extend (hx : ∀ (g : P) i j, x.val (g • i) (g • j) = x.val i j)
    (g : P) (i j : Y) : (s.extend x).val (g • i) (g • j) = (s.extend x).val i j := by
  have hm := s.stable_first x a b hx
  change (s.i.f * x.val * s.r.f) (g • i) (g • j) = _
  rw [Matrix.mul_apply,← Equiv.sum_comp (toPerm (β := X) g)
    (fun k => (s.i.f * x.val) (g • i) k * s.r.f k (g • j))]
  exact sum_congr rfl fun k _ => congrArg₂ (· * ·) (hm g i k) (s.r.fixed_arrow b a g k j)

include hp in
theorem cut_extend (hx : ∀ (g : P) i j, x.val (g • i) (g • j) = x.val i j)
    (z : cycles (cut P A.d)) (hz : z.val = cut P x.val) :
    ((s.below hp a b).extend z).val = cut P (s.extend x).val := by
  have hi : Term.Carries P (s.i.f * x.val) := by
    have hm := s.stable_first x a b hx
    exact ⟨fun g => ⟨g,hm g⟩,fun g => ⟨g,hm g⟩⟩
  change Term.part P s.i.f * z.val * Term.part P s.r.f = Term.part P (s.i.f * x.val * s.r.f)
  rw [hz,part_mul hp hi (s.r.carries b a),part_mul hp (s.i.carries a b) (stable hx)]
  rfl

end Section
end Joint

end LieVertices

end
end CommutingLifts
