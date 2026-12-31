module
public import CommutingLifts.LieVerticesLocalQuotient

/-!
# Rectangular matrices on the actual relative-trace quotients, including twisted intertwiners
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module
namespace LocalBasis.Term

variable {T X K : Type} [Group T] [MulAction T X] [Field K]

open Matrix

variable {Y : Type} [MulAction T Y] [Fintype X] {f : Matrix Y X K}


def Carries (T : Type) [Group T] [MulAction T X] [MulAction T Y] (f : Matrix Y X K) :=
  (∀ a : T, ∃ b : T, ∀ i j, f (a • i) (b • j) = f i j) ∧
  (∀ b : T, ∃ a : T, ∀ i j, f (a • i) (b • j) = f i j)

def part (T : Type) [Group T] [MulAction T X] [MulAction T Y] (f : Matrix Y X K) :
    Matrix (fixedPoints T Y) (fixedPoints T X) K := f.submatrix Subtype.val Subtype.val

variable (h : Carries T f)

def fixedMap (h : Carries T f) : inv T X K →ₗ[K] inv T Y K :=
  (f.mulVecLin.comp (inv T X K).subtype).codRestrict _ (by
    intro v a i
    obtain ⟨b,hb⟩ := h.1 a
    change (∑ j, f (a • i) j * v.val j) = ∑ j, f i j * v.val j
    rw [← Equiv.sum_comp (toPerm (β := X) b) (fun j => f (a • i) j * v.val j)]
    exact sum_congr rfl fun j _ => congrArg₂ (· * ·) (hb i j) (v.property b j))

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p T)

include hp in
theorem read_map (v : inv T X K) :
    readFixed T Y K (fixedMap h v) = (part T f).mulVecLin (readFixed T X K v) := by
  funext i
  change (∑ j, f i.val j * v.val j) = _
  apply Moving.sum_fixed hp (fun j => f i.val j * v.val j)
  intro b j
  obtain ⟨a,ha⟩ := h.2 b
  have e := ha i.val j
  rw [i.property a] at e
  rw [e,v.property b]

variable [Fintype T] [Fintype Y]

include hp in
theorem maps_traces : denominator T X K ≤ (denominator T Y K).comap (fixedMap h) := by
  intro v hv
  rw [kernel hp,LinearMap.mem_ker] at hv
  rw [Submodule.mem_comap,kernel hp,LinearMap.mem_ker,read_map h hp,hv,map_zero]

def induce (h : Carries T f) (hp : IsPGroup p T) :
    Quot T X K →ₗ[K] Quot T Y K :=
  Submodule.mapQ _ _ (fixedMap h) (maps_traces h hp)

theorem induce_mk (v : inv T X K) : induce h hp ((denominator T X K).mkQ v) =
    (denominator T Y K).mkQ (fixedMap h v) := rfl

theorem conjugacy (v : Quot T X K) :
    fixedIso (K := K) (X := Y) hp (induce h hp v) =
      (part T f).mulVecLin (fixedIso (K := K) (X := X) hp v) := by
  obtain ⟨x,rfl⟩ := (denominator T X K).mkQ_surjective v
  exact read_map h hp x

theorem detection :
    (Function.Injective (induce h hp) ↔ Function.Injective (part T f).mulVecLin) ∧
    (Function.Surjective (induce h hp) ↔ Function.Surjective (part T f).mulVecLin) := by
  let e := fixedIso (K := K) (X := X) hp
  let t := fixedIso (K := K) (X := Y) hp
  have eq : t ∘ induce h hp = (part T f).mulVecLin ∘ e := funext (conjugacy h hp)
  constructor
  · constructor
    · intro hi a b hab
      obtain ⟨x,rfl⟩ := e.surjective a
      obtain ⟨y,rfl⟩ := e.surjective b
      exact congrArg e (hi (t.injective (by
        rw [conjugacy,conjugacy]; exact hab)))
    · intro hi a b hab
      apply e.injective
      apply hi
      rw [← conjugacy h hp,← conjugacy h hp,hab]
  · constructor
    · intro hs y
      obtain ⟨x,hx⟩ := t.surjective.comp hs y
      rw [eq] at hx
      exact ⟨_,hx⟩
    · intro hs y
      obtain ⟨x,hx⟩ := hs.comp e.surjective (t y)
      rw [← eq] at hx
      exact ⟨x,t.injective hx⟩

end LocalBasis.Term

end LieVertices

end
end CommutingLifts
