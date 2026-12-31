module
public import CommutingLifts.LieVerticesFlatQuotient
public import CommutingLifts.LieVerticesWeylPreimage
public import Mathlib.Algebra.Module.ZMod

/-!
# The Weyl group of a translation subgroup acts by the regular quotient translations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction
namespace Flags.Flat.Shift
variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
    (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

variable (R : Type) [Field R] [Module R V]

def qmap : NormGroup P →* Multiplicative (V ⧸ s.span R P) where
  toFun g := Multiplicative.ofAdd ((s.span R P).mkQ (s.move g.val))
  map_one' := by simp [s.one]
  map_mul' g h := by
    change Multiplicative.ofAdd ((s.span R P).mkQ (s.move (g.val*h.val))) = _
    rw [s.add,map_add]
    rfl

theorem contained : P.subgroupOf (NormGroup P) ≤ (s.qmap P R).ker := by
  intro g hg
  change (s.span R P).mkQ (s.move g.val) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact s.part R P ⟨g.val,Subgroup.mem_subgroupOf.mp hg⟩

def reduced : Shift (Weyl P) (V ⧸ s.span R P) :=
  let f := QuotientGroup.lift _ (s.qmap P R) (s.contained P R)
  ⟨fun g => (f g).toAdd,fun g h => by rw [map_mul]; rfl⟩

theorem reduced_at (g : NormGroup P) :
    (s.reduced P R).move (toWeyl P g) = (s.span R P).mkQ (s.move g.val) := rfl

def subgroup : AddSubgroup V where
  carrier := Set.range fun g : P => s.move g.val
  zero_mem' := ⟨1,s.one⟩
  add_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨g*h,s.add _ _⟩
  neg_mem' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g⁻¹,s.inv _⟩

theorem contains_iff (h : Function.Injective s.move) (g : G) :
    s.move g ∈ s.span (ZMod p) P ↔ g ∈ P := by
  constructor
  · intro hg
    have le : s.span (ZMod p) P ≤ (s.subgroup P).toZModSubmodule p :=
      Submodule.span_le.mpr (fun _ hx => hx)
    obtain ⟨u,hu⟩ := show ∃ u : P, s.move u.val = s.move g from le hg
    exact h hu ▸ u.property
  · exact fun hg => s.part (ZMod p) P ⟨g,hg⟩

theorem all_normal (h : Function.Injective s.move) (g : G) :
    g ∈ NormGroup P := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have e : g*x*g⁻¹ = x := by
    apply h
    rw [s.add,s.add,s.inv]; abel
  rw [e]

theorem regular_quotient (h : Function.Bijective s.move) :
    Function.Bijective (s.reduced P (ZMod p)).move := by
  let a := s.reduced P (ZMod p)
  constructor
  · intro x y he
    have hz : a.move (x*y⁻¹) = 0 := by
      rw [a.add,a.inv,add_neg_eq_zero]
      exact he
    apply mul_inv_eq_one.mp
    generalize x*y⁻¹ = w at *
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective w
    apply (Beyond.in_base g).mpr
    rw [← s.contains_iff P (p := p) h.1,← Submodule.ker_mkQ (s.span (ZMod p) P)]
    exact hz
  · intro v
    obtain ⟨x,rfl⟩ := (s.span (ZMod p) P).mkQ_surjective v
    obtain ⟨g,rfl⟩ := h.2 x
    exact ⟨toWeyl P ⟨g,s.all_normal P h.1 g⟩,rfl⟩

theorem proper (h : Function.Injective s.move) (ne : P ≠ ⊤) :
    Nontrivial (V ⧸ s.span (ZMod p) P) := by
  by_contra! sub
  apply ne
  apply top_unique
  intro g _
  rw [← s.contains_iff P (p := p) h,← Submodule.ker_mkQ (s.span (ZMod p) P)]
  exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
