module
public import CommutingLifts.LieVerticesNormalizer
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Homotopy endomorphisms and additive maps on Brauer quotients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

variable {R S : Type} [Ring R] [Ring S]

/-- Forget degrees. In an endosplit complex the extra shifted homotopy classes vanish.
A degree sign on the domain identifies the odd part with the usual signed complex. -/
def cycles (d : R) : Subring R where
  carrier := {x | d * x = x * d}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change d * x = x * d at hx
    change d * y = y * d at hy
    change d * (x+y) = (x+y) * d
    rw [mul_add, hx, hy, add_mul]
  neg_mem' := by
    intro x hx
    change d * x = x * d at hx
    change d * (-x) = -x * d
    rw [mul_neg, hx, neg_mul]
  mul_mem' := by
    intro x y hx hy
    change d * x = x * d at hx
    change d * y = y * d at hy
    change d * (x*y) = (x*y) * d
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

theorem cycle {d : R} (x : cycles d) : d * x.val = x.val * d := x.property

def nulls (d : R) : Ideal (cycles d) where
  carrier := {x | ∃ h : R, d*h+h*d = x.val}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨h, hh⟩ ⟨g, hg⟩
    refine ⟨h+g, ?_⟩
    rw [mul_add, add_mul, add_add_add_comm, hh, hg]
    rfl
  smul_mem' x y := by
    rintro ⟨h, hh⟩
    refine ⟨x.val*h, ?_⟩
    rw [← mul_assoc, cycle, mul_assoc, mul_assoc, ← mul_add, hh]
    rfl

instance (d : R) : (nulls d).IsTwoSided where
  mul_mem_of_left := by
    intro y x hy
    obtain ⟨h, hh⟩ := hy
    refine ⟨h*x.val, ?_⟩
    rw [← mul_assoc, mul_assoc h, ← cycle, ← mul_assoc h, ← add_mul, hh]
    rfl

abbrev Homotopy (d : R) := (cycles d) ⧸ nulls d

def onCycles {d : R} {e : S} (f : R →+* S) (hf : f d = e) :
    cycles d →+* cycles e where
  toFun x := ⟨f x.val, by
    change e * f x.val = f x.val * e
    rw [← hf, ← map_mul, ← map_mul, cycle]⟩
  map_one' := Subtype.ext (map_one f)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

def onHomotopy {d : R} {e : S} (f : R →+* S) (hf : f d = e) :
    Homotopy d →+* Homotopy e :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (onCycles f hf)) (by
    rintro x ⟨h, hh⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨f h, by
      change e * f h + f h * e = f x.val
      rw [← hf, ← map_mul, ← map_mul, ← map_add, hh]⟩)

variable {G : Type} [Group G] [MulSemiringAction G R] [MulSemiringAction G S]
    {P : Subgroup G}

theorem small_map {x : R} (hx : Small P x) (f : R →+ S)
    (hf : ∀ (g : P) a, f (g • a) = g • f a) : Small P (f x) := by
  obtain ⟨X, fX, aX, b, hb, h0, rfl⟩ := hx
  refine ⟨X, fX, aX, fun i => f (b i), ?_, ?_, (map_sum f b univ).symm⟩
  · intro g i
    dsimp only
    rw [hb g i, hf]
  · intro i hi
    dsimp only
    rw [h0 i hi, map_zero]

def fixedMap (f : R →+ S) (hf : ∀ (g : P) a, f (g • a) = g • f a) :
    invariantRing P R →+ invariantRing P S where
  toFun x := ⟨f x.val, fun g => by rw [← hf, invariant]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

variable [Fintype G]

def brauerMap (f : R →+ S) (hf : ∀ (g : P) a, f (g • a) = g • f a) :
    Brauer P R →+ Brauer P S :=
  QuotientAddGroup.lift (properTraces P R).toAddSubgroup
    ((br P).toAddMonoidHom.comp (fixedMap f hf)) (fun _ hx =>
      br_zero.mpr (small_map hx f hf))

@[simp] theorem brauerMap_br (f : R →+ S) (hf : ∀ (g : P) a, f (g • a) = g • f a)
    (x : invariantRing P R) : brauerMap f hf (br P x) = br P (fixedMap f hf x) := rfl

end Differential

end LieVertices

end
end CommutingLifts
