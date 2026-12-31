module
public import CommutingLifts.LieVerticesIntegralNatural

/-!
# Cycle lifting and detection of homogeneous boundaries
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral

variable {D : Type} [PartialOrder D] {l m r : D}

variable (R : Type) [CommRing R]
variable (a : Rule l r) [Fintype D]

variable {I : Type} (f : I → Chain l r)


variable {a f} (b : Listing a f)

namespace Listing

omit [Fintype D] in
theorem read_degree {x : Chain l r → R} {n : ℤ} (hx : Degree R rank n x) :
    Degree R (rank ∘ f) n (read R f x) := fun i hi => hx (f i) hi

theorem lift_cycle {v : I → R} {n : ℤ} (hv : Degree R (rank ∘ f) n v)
    (hz : b.edge R v = 0) :
    ∃ x, Degree R rank n x ∧ d R l r x = 0 ∧ read R f x = v := by
  refine ⟨b.back R v,b.back_degree R hv,?_,b.identity R v⟩
  rw [b.back_edge R,hz,map_zero]

theorem reflects_boundaries {x : Chain l r → R} {n : ℤ} (hx : Degree R rank n x)
    (hz : d R l r x = 0) :
    (∃ y, Degree R rank (n+1) y ∧ d R l r y = x) ↔
      ∃ v, Degree R (rank ∘ f) (n+1) v ∧ b.edge R v = read R f x := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨_,read_degree R (f := f) hy,by rw [← b.read_edge R,h]⟩
  rintro ⟨v,hv,h⟩
  refine ⟨b.back R v + homotopy R a x,?_,?_⟩
  · intro i hi
    rw [Pi.add_apply,b.back_degree R hv _ hi,homotopy_degree R a hx _ hi,zero_add]
  have t := b.retract R x
  rw [hz,map_zero,add_zero] at t
  rw [map_add,b.back_edge R,h,t]

end Listing

end Flags.Integral

end LieVertices

end
end CommutingLifts
