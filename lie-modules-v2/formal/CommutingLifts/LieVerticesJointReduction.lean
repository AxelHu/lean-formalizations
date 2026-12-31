module
public import CommutingLifts.LieVerticesJointChain

/-!
# Taking fixed coordinates of rectangular maps and of genuine chain summands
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
variable {P : Subgroup G} [MulAction P X] [MulAction P Y]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (a : Based P A.ρ) (b : Based P B.ρ)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
include hp in
theorem part_mul [MulAction P Z] {x : Matrix Z Y K} {y : Matrix Y X K}
    (hx : Term.Carries P x) (hy : Term.Carries P y) :
    Term.part P (x*y) = Term.part P x * Term.part P y := by
  ext i j
  change (x*y) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Moving.sum_fixed hp (fun t => x i.val t * y t j.val)
  intro g t
  obtain ⟨u,hu⟩ := hx.2 g
  obtain ⟨v,hv⟩ := hy.1 g
  have e := hu i.val t
  have f := hv t j.val
  rw [i.property u] at e
  rw [j.property v] at f
  rw [e,f]

def Data.below (hp : IsPGroup p P) (a : Based P A.ρ) : Data (Weyl P) K (fixedPoints P X) where
  d := cut P A.d
  ρ := weyl a hp
  comm := commutes a hp A.comm
  square := cut_square hp (fixed_cycle a A.comm) A.square

namespace Arrow

variable (t : Arrow A B)

omit [Fact p.Prime] [CharP K p] in
include a b in
theorem fixed_arrow (g : P) (i : Y) (j : X) : t.f (g • i) (g • j) = t.f i j := by
  have h := t.linear g.val
  rw [a g,b g] at h
  have u := congrArg (fun m => m (g • i) j) h
  change (∑ k, perm K (toPerm g) (g • i) k * t.f k j) =
    ∑ k, t.f (g • i) k * perm K (toPerm g) k j at u
  have hg : ∀ k : Y, g • i = g • k ↔ i = k := fun k => (toPerm g : Y ≃ Y).injective.eq_iff
  simpa [perm,ite_mul,mul_ite,hg] using u.symm

omit [Fact p.Prime] [CharP K p] in
include a b in
theorem carries : Term.Carries P t.f :=
  ⟨fun g => ⟨g,t.fixed_arrow a b g⟩,fun g => ⟨g,t.fixed_arrow a b g⟩⟩

def below : Arrow (Data.below hp a) (Data.below hp b) where
  f := Term.part P t.f
  closed := by
    change Term.part P B.d * Term.part P t.f = Term.part P t.f * Term.part P A.d
    rw [← part_mul hp (fixed_cycle b B.comm) (t.carries a b),
      ← part_mul hp (t.carries a b) (fixed_cycle a A.comm),t.closed]
  linear g := by
    obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective g
    change Term.part P (B.ρ r.val) * Term.part P t.f = Term.part P t.f * Term.part P (A.ρ r.val)
    rw [← part_mul hp (moves b r) (t.carries a b),
      ← part_mul hp (t.carries a b) (moves a r),t.linear]

end Arrow

def Section.below (s : Section A B) : Section (Data.below hp a) (Data.below hp b) where
  i := s.i.below hp a b
  r := s.r.below hp b a
  left := by
    change Term.part P s.r.f * Term.part P s.i.f = _
    rw [← part_mul hp (s.r.carries b a) (s.i.carries a b),s.left]
    exact cut_one

end Joint

end LieVertices

end
end CommutingLifts
