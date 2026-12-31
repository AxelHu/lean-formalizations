module
public import CommutingLifts.LieVerticesGreenTransfer

/-!
# Detecting a normalizer vertex and comparing normalizer summands in the ambient local ring.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual MulAction
namespace Green

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]
    [Fintype G] (P : Subgroup G)

variable [StablePowers A] {e f : invariantRing (N P) A}

theorem vertex (he : Primitive e) :
    AtVertex (E P) e ↔ normal P e ≠ 0 ∧ InNorm (normal P e) := by
  rw [vertex_iff he.idem,ne_eq,← normal_zero P e,normal_inNorm]
  constructor
  · exact fun ⟨h,n⟩ => ⟨n,e,h,rfl⟩
  · rintro ⟨n,a,ha,h⟩
    have hw : normal P (e * a * e) = normal P e := by
      rw [map_mul,map_mul,h,← map_mul,he.idem.eq,← map_mul,he.idem.eq]
    obtain ⟨v,hv⟩ := he.inverse_of_image (Inside.sandwich he.idem a)
      (normal P) (by rw [hw]; exact he.idem.map _) (by rwa [hw])
    refine ⟨?_,n⟩
    rw [← hv]
    exact ((ha.left e).right e).left _

omit [StablePowers A] in
theorem sandwich {x : localRing P A} (h : InNorm x) (u v : localRing P A) :
    ∃ a : invariantRing (N P) A, normal P a = x * u * v := by
  obtain ⟨a,_,ha⟩ := (normal_inNorm P _).mp ((h.right u).right v)
  exact ⟨a,ha⟩

theorem primitive (he : Primitive e) (hv : AtVertex (E P) e) : Primitive (normal P e) := by
  obtain ⟨h,h'⟩ := (vertex P he).mp hv
  apply he.image _ h
  intro z hz
  obtain ⟨a,_,ha⟩ := (normal_inNorm P _).mp (h'.right z)
  exact ⟨a,ha.trans hz.1⟩

theorem same (he : Primitive e) (hf : Primitive f)
    (hv : AtVertex (E P) e) (hw : AtVertex (E P) f) :
    Same (normal P e) (normal P f) ↔ Same e f := by
  obtain ⟨he₁,he₂⟩ := (vertex P he).mp hv
  obtain ⟨hf₁,hf₂⟩ := (vertex P hf).mp hw
  exact ⟨he.lift_same hf (normal P) he₁ hf₁ (fun z => sandwich P he₂ z _)
    (fun z => sandwich P hf₂ z _),fun h => h.map _⟩

end Green

end LieVertices

end
end CommutingLifts
