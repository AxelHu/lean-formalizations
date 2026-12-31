module
public import CommutingLifts.LieVerticesSeamNatural

/-!
# Transport diagrams for subintervals and signed cochain actions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags
open Cut

namespace Send

variable {K D E : Type} [Field K] [PartialOrder D] [PartialOrder E]
    {l m r : D} {u w v : E} {a b : D} {i j : E}
    (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (sur : ∀ y, u ≤ y → y ≤ v → ∃ x, f x = y)
    (g : D ↪o E) (ga : g a = i) (gb : g b = j)
    (all : ∀ y, i ≤ y → y ≤ j → ∃ x, g x = y)
    (p : D ≃o D) (pl : p l = a) (pr : p r = b)
    (q : E ≃o E) (qu : q u = i) (qv : q v = j)

theorem commuting (h : ∀ x, q (f x) = g (p x)) (s : Chain l r) :
    send q.toOrderEmbedding qu qv (send f fl fr s) =
      send g ga gb (send p.toOrderEmbedding pl pr s) := by
  apply Subtype.ext
  simp only [send,map_map]
  exact congrArg (s.val.map ·) (Function.Embedding.ext h)

variable [Fintype D] [Fintype E]

def byIso (K : Type) [Field K] (p : D ≃o D) (pl : p l = a) (pr : p r = b) :
    H K l r ≃ₗ[K] H K a b :=
  pass K p.toOrderEmbedding pl pr (fun y _ _ => p.surjective y)

set_option maxHeartbeats 600000 in
theorem diagram (h : ∀ x, q (f x) = g (p x)) (s : H K l r) :
    byIso K q qu qv (pass K f fl fr sur s) =
      pass K g ga gb all (byIso K p pl pr s) := by
  let hp := fun (y : D) (_ : a ≤ y) (_ : y ≤ b) => p.surjective y
  let hq := fun (y : E) (_ : i ≤ y) (_ : y ≤ j) => q.surjective y
  have hc : ∀ x, iso q.toOrderEmbedding qu qv hq (iso f fl fr sur x) =
      iso g ga gb all (iso p.toOrderEmbedding pl pr hp x) :=
    commuting f fl fr g ga gb p pl pr q qu qv h
  exact Move.square (d := coboundary K l r) (e := coboundary K u v)
    (a := coboundary K a b) (b := coboundary K i j)
    (iso f fl fr sur) (differential f fl fr K)
    (iso p.toOrderEmbedding pl pr hp) (iso q.toOrderEmbedding qu qv hq)
    (iso g ga gb all) (differential p.toOrderEmbedding pl pr K)
    (differential q.toOrderEmbedding qu qv K) (differential g ga gb K) hc s

theorem byIso_pair (p : D ≃o D) {c : D} (pm : p m = c)
    (x : H K l m) (y : H K m r) (h₁ : p l = a) (h₂ : p r = b) :
    byIso K p h₁ h₂ (pair x y) = pair (byIso K p h₁ pm x) (byIso K p pm h₂ y) :=
  pair_transport p.toOrderEmbedding h₁ pm h₂ (fun z _ _ => p.surjective z)
    (fun z _ _ => p.surjective z) (fun z _ _ => p.surjective z) x y

end Send

theorem equal_hom {K X Y : Type} [Field K] [Fintype X] [Fintype Y]
    {d : Matrix X X K} {e : Matrix Y Y K} (p q : X ≃ Y)
    (hp : ∀ i j, e (p i) (p j) = d i j) (hq : ∀ i j, e (q i) (q j) = d i j)
    (h : ∀ i, p i = q i) :
    Move.hom p hp = Move.hom q hq := by
  obtain rfl := Equiv.ext h
  rfl

namespace Symmetry
open MulAction

variable {K D G : Type} [Field K] [Lattice D] [BoundedOrder D]
    [Fintype D] [Group G] [Symmetry G D]

theorem outer_eq (K : Type) [Field K] (g : G) (v : H K (⊥ : D) ⊤) :
    outer (d := mat D K) (matrix (G := G) K) (square K _ _) g v =
      Send.byIso K (relabel g) (relabel g).map_bot (relabel g).map_top v := by
  refine (Move.rho_eq (d := mat D K) (toPermHom G (Full D)) (matrix (G := G) K)
    (square K _ _) g v).trans ?_
  unfold Send.byIso Send.pass
  exact congrArg (fun e : H K (⊥ : D) ⊤ ≃ₗ[K] H K (⊥ : D) ⊤ => e v)
    (equal_hom (d := mat D K) (e := mat D K) (toPermHom G (Full D) g)
      (Send.iso (relabel g).toOrderEmbedding (relabel g).map_bot (relabel g).map_top
        (fun y _ _ => (relabel g).surjective y)) (matrix (G := G) K g)
      (Send.differential (relabel g).toOrderEmbedding (relabel g).map_bot (relabel g).map_top K) (fun _ => rfl))

end Symmetry
end Flags

end LieVertices

end
end CommutingLifts
