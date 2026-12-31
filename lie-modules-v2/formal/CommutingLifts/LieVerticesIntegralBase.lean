module
public import CommutingLifts.LieVerticesIntegralQuasi

/-!
# The integral contraction specializes under arbitrary change of coefficients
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


variable {R} {S : Type} [CommRing S] (φ : R →+* S)

theorem d_base (x : Chain l r → R) :
    d S l r (φ ∘ x) = φ ∘ d R l r x := by
  funext i
  simp only [d_apply,Function.comp_apply,map_sum,map_mul,map_intCast]

theorem homotopy_base (x : Chain l r → R) :
    homotopy S a (φ ∘ x) = φ ∘ homotopy R a x := by
  apply identify
  · intro i hi
    rw [Function.comp_apply,homotopy_high R a x i hi,map_zero]
  intro i hi
  rw [d_base,Function.comp_apply,Function.comp_apply]
  exact congrArg φ (congrFun (clear R a x) ⟨i,hi⟩)

theorem reduce_base (x : Chain l r → R) :
    reduce S l r a (φ ∘ x) = φ ∘ reduce R l r a x := by
  rw [reduce_apply,reduce_apply,homotopy_base,d_base,d_base,homotopy_base]
  funext i
  simp only [Function.comp_apply,Pi.sub_apply,map_sub]

variable {a f} (b : Listing a f)
namespace Listing

theorem back_base (x : I → R) :
    b.back S (φ ∘ x) = φ ∘ b.back R x := by
  have h : read S f (φ ∘ b.back R x) = φ ∘ x :=
    congrArg (fun v => φ ∘ v) (b.identity R x)
  rw [← h,b.reconstruct S,reduce_base,← b.reconstruct R,b.identity R]

theorem edge_base (x : I → R) :
    b.edge S (φ ∘ x) = φ ∘ b.edge R x := by
  have h := b.read_edge R (b.back R x)
  rw [b.identity R] at h
  have k := b.read_edge S (b.back S (φ ∘ x))
  rw [b.identity S,b.back_base φ,d_base] at k
  rw [← h,← k]
  rfl

end Listing

end Flags.Integral

end LieVertices

end
end CommutingLifts
