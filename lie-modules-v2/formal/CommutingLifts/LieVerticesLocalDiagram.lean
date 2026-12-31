module
public import CommutingLifts.LieVerticesIntervalAction

/-!
# Comparing a cohomology representation with an interval model
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

variable {D K Y T : Type} [PartialOrder D] [Fintype D] [Field K] [Fintype Y] [dy : DecidableEq Y]
    [Group T] {l r : D}

set_option maxHeartbeats 550000 in
theorem traverse {d : Matrix Y Y K} (σ : T →* Equiv.Perm Y)
    (hs : ∀ g i j, d (σ g i) (σ g j) = d i j) (sq : d*d = 0)
    (s : Chain l r ≃ Y) (he : ∀ i j, d (s i) (s j) = coboundary K l r i j)
    (g : T) (u : D ≃o D) (ul : u l = l) (ur : u r = r)
    (h : ∀ i, σ g (s i) = s (Send.send u.toOrderEmbedding ul ur i))
    (v : Cut.H K l r) :
    rho σ hs sq g (Move.hom s he v) =
      Move.hom s he (Send.byIso K u ul ur v) := by
  refine (@Move.rho_eq K Y _ _ d dy T _ σ hs sq g (Move.hom s he v)).trans ?_
  have hc : ∀ i, σ g (s i) =
      s (Send.iso u.toOrderEmbedding ul ur (fun z _ _ => u.surjective z) i) := h
  unfold Send.byIso Send.pass
  exact Move.square (d := coboundary K l r) (e := d) s he
    (Send.iso u.toOrderEmbedding ul ur (fun z _ _ => u.surjective z))
    (σ g) s (a := coboundary K l r) (b := d)
    (Send.differential u.toOrderEmbedding ul ur K) (hs g) he hc v

end Flags

end LieVertices

end
end CommutingLifts
