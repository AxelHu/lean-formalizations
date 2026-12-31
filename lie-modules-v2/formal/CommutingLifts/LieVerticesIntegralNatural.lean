module
public import CommutingLifts.LieVerticesIntegralPivot

/-!
# The section and the entire homotopy are equivariant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral.Split

variable {D : Type} [Lattice D] {l z r : D}
variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)

variable (g : D ≃o D) (gl : g l = l) (gz : g z = z) (gr : g r = r)

open Send

variable [Fintype D]

variable (R : Type) [CommRing R]

include gz in
theorem high_move {u : Chain l r → R} (hu : High R (matching hl hr anti) u) :
    High R (matching hl hr anti) (u ∘ relabel g gl gr) := by
  apply high_of_zero
  · intro i hi
    apply High.vanishes R _ hu (relabel g gl gr i)
    rw [point hl hr anti g gl gz gr,hi]
    rfl
  funext i
  exact congrFun (High.lows_zero R _ hu)
    ⟨_,low hl hr anti g gl gz gr i.val i.property⟩

include gz in
theorem homotopy_move (u : Chain l r → R) :
    homotopy R (matching hl hr anti) (u ∘ relabel g gl gr) =
      homotopy R (matching hl hr anti) u ∘ relabel g gl gr := by
  apply identify
  · exact high_move hl hr anti g gl gz gr R (homotopy_high R _ u)
  intro i hi
  rw [boundary_move]
  exact congrFun (clear R (matching hl hr anti) u)
    ⟨_,low hl hr anti g gl gz gr i hi⟩

include gz in
theorem reduce_move (u : Chain l r → R) :
    reduce R l r (matching hl hr anti) (u ∘ relabel g gl gr) =
      reduce R l r (matching hl hr anti) u ∘ relabel g gl gr := by
  rw [reduce_apply,reduce_apply,homotopy_move hl hr anti g gl gz gr,boundary_move,
    boundary_move,homotopy_move hl hr anti g gl gz gr]
  rfl

omit [Fintype D] in
theorem read_move (u : Chain l r → R) :
    Listing.read R join (u ∘ relabel g gl gr) =
      Listing.read R join u ∘ turn g gl gz gr := by
  funext i
  exact congrArg u (join_turn g gl gz gr i).symm

theorem back_move (v : Pair l z r → R) :
    (listing hl hr anti).back R (v ∘ turn g gl gz gr) =
      (listing hl hr anti).back R v ∘ relabel g gl gr := by
  have h := read_move g gl gz gr R ((listing hl hr anti).back R v)
  rw [(listing hl hr anti).identity R] at h
  rw [← h,Listing.reconstruct,reduce_move hl hr anti g gl gz gr,
    ← (listing hl hr anti).reconstruct R,Listing.identity]

theorem edge_move (v : Pair l z r → R) :
    (listing hl hr anti).edge R (v ∘ turn g gl gz gr) =
      (listing hl hr anti).edge R v ∘ turn g gl gz gr := by
  have h := read_move g gl gz gr R (d R l r ((listing hl hr anti).back R v))
  rw [← boundary_move,(listing hl hr anti).read_edge R,read_move,
    (listing hl hr anti).read_edge R,Listing.identity] at h
  exact h

end Flags.Integral.Split

end LieVertices

end
end CommutingLifts
