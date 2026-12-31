module
public import CommutingLifts.LieVerticesJointCycle

/-!
# Compatibility of actual algebra comparisons with every split chain inclusion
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

open Cancellation
variable [Fintype G]

/-- The same function m may be used on two complexes. A zero homology
    imposes no restriction on the chosen degree at that subgroup. -/
def At (P : Subgroup G) [MulAction P X] (A : Data G K X) (m : Subgroup P → ℤ) :=
  ∃ w : X → ℤ, (∀ (g : P) i, w (g • i) = w i) ∧ Step w A.d ∧
    ∀ Q : Subgroup P, Concentrated (fun i : fixedPoints Q X => w i.val) (restriction Q A.d) (m Q)

def Coherent (hp : IsPGroup p P) (a : Based P A.ρ)
    (c : Model K P A.space (A.below hp a).space) :=
  Tracks a hp A.comm A.square A.h.asModuleEquiv.symm (A.below hp a).h.asModuleEquiv.symm c

variable {m : Subgroup P → ℤ}
    {c : Model K P A.space (A.below hp a).space}
    {u : Model K P B.space (B.below hp b).space}
    {U : Type} [AddCommGroup U] [Module (MonoidAlgebra K G) U]


theorem get (h : At P A m) :
    ∃ c : Model K P A.space (A.below hp a).space, Coherent hp a c := by
  obtain ⟨w,hw,step,loc⟩ := h
  exact (result a hp A.comm A.square hw step (fun Q => ⟨_,loc Q⟩)).2

omit [Fintype G] in
theorem extend_projector (s : Section A B) (t : Retract (MonoidAlgebra K G) A.space U)
    (x : cycles A.d) (h : t.projector.val = A.readAt x) :
    (s.retract.comp t).projector.val = B.readAt (s.extend x) := by
  apply LinearMap.ext
  intro y
  rw [s.read_extend,← h]
  rfl

theorem move_projector (hh : At P A m) (hc : Coherent hp a c) (hu : Coherent hp b u)
    (s : Section A B) (t : Retract (MonoidAlgebra K G) A.space U) :
    u.onEnd (localize P (s.retract.comp t).projector) =
      (s.below hp a b).retract.push (c.onEnd (localize P t.projector)) := by
  obtain ⟨_,hw,step,loc⟩ := hh
  obtain ⟨x,hx,hxy⟩ := lifting a hp A.comm A.square A.h.asModuleEquiv.symm
    (on_homology A.comm A.square) hw step (fun Q => ⟨_,loc Q⟩)
    (LieVertices.restrict P t.projector)
  let z : cycles (cut P A.d) := ⟨cut P x.val,by
    change cut P A.d * cut P x.val = cut P x.val * cut P A.d
    rw [← cut_mul hp (fixed_cycle a A.comm) (stable hx),
      ← cut_mul hp (stable hx) (fixed_cycle a A.comm),cycle]⟩
  let v := (s.below hp a b).extend z
  have ea : c.iso (br P (LieVertices.restrict P t.projector)) = (A.below hp a).readAt z :=
    hc x hx _ hxy z rfl
  have eb : u.iso (br P (LieVertices.restrict P (s.retract.comp t).projector)) =
      (B.below hp b).readAt v :=
    hu (s.extend x) (s.stable_extend x a b hx) _ (extend_projector s t x hxy) v
      (s.cut_extend x hp a b hx z rfl)
  apply LinearMap.ext
  intro y
  let j := s.below hp a b
  change u.iso (br P (LieVertices.restrict P (s.retract.comp t).projector)) y =
    j.i.hom (c.iso (br P (LieVertices.restrict P t.projector)) (j.r.hom y))
  rw [ea,eb]
  exact j.read_extend z y

end Joint

end LieVertices

end
end CommutingLifts
