module
public import CommutingLifts.LieVerticesHomologyNaturality
public import CommutingLifts.LieVerticesSeamTensor
public import CommutingLifts.LieVerticesRetarget

/-!
# The gluing product commutes with isomorphisms of intervals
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
    {l m r : D} {u w v : E}
    (f : D ↪o E) (fl : f l = u) (fm : f m = w) (fr : f r = v)
    (sur : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i)

theorem concatenate (x : Chain l m) (y : Chain m r) :
    send f fl fr (concat x y) = concat (send f fl fm x) (send f fm fr y) :=
  Subtype.ext (map_union (f := f.toEmbedding) x.val y.val)

theorem stitch_transport (a : Chain l m → K) (b : Chain m r → K)
    (a' : Chain u w → K) (b' : Chain w v → K)
    (ha : ∀ x, a' (send f fl fm x) = a x) (hb : ∀ y, b' (send f fm fr y) = b y)
    (z : Chain l r) : stitch a' b' (send f fl fr z) = stitch a b z := by
  by_cases h : m ∈ z.val
  · have he := concatenate f fl fm fr (lower z h) (upper z h)
    rw [recover] at he
    rw [he,stitch_apply,ha,hb,stitch,dite_eq_left h]
  · have h' : w ∉ (send f fl fr z).val := by
      rw [← fm]
      exact mt (mem f fl fr z m).mp h
    rw [stitch,dite_eq_right h',stitch,dite_eq_right h]

variable [Fintype D] [Fintype E]

def pass (K : Type) [Field K] (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (sur : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i) :
    H K l r ≃ₗ[K] H K u v :=
  Move.hom (d := coboundary K l r) (e := coboundary K u v) (iso f fl fr sur) (differential f fl fr K)

def route (K : Type) [Field K] (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (sur : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i) :
    Z K l r ≃ₗ[K] Z K u v :=
  Move.cyclesMap (d := coboundary K l r) (e := coboundary K u v) (iso f fl fr sur)
    (differential f fl fr K)

theorem pass_class (x : Z K l r) :
    pass K f fl fr sur (q K x) = q K (route K f fl fr sur x) := rfl

theorem route_at (x : Z K l r) (z : Chain l r) :
    (route K f fl fr sur x).val (send f fl fr z) = x.val z :=
  Move.at_image (iso f fl fr sur) x.val z

theorem pair_transport (sa : ∀ i, u ≤ i → i ≤ w → ∃ a, f a = i)
    (sb : ∀ i, w ≤ i → i ≤ v → ∃ a, f a = i)
    (a : H K l m) (b : H K m r) :
    pass K f fl fr sur (pair a b) =
      pair (pass K f fl fm sa a) (pass K f fm fr sb b) := by
  obtain ⟨x,hx⟩ := (boundaries (d K l m)).mkQ_surjective a
  obtain ⟨y,hy⟩ := (boundaries (d K m r)).mkQ_surjective b
  change q K x = a at hx
  change q K y = b at hy
  rw [← hx,← hy,pair_apply,pass_class,pass_class,pass_class,pair_apply]
  apply congrArg
  apply Subtype.ext
  funext z
  obtain ⟨s,rfl⟩ := (iso f fl fr sur).surjective z
  refine (route_at f fl fr sur (woven x y) s).trans ?_
  exact (stitch_transport f fl fm fr x.val y.val _ _
    (route_at f fl fm sa x) (route_at f fm fr sb y) s).symm

end Send
end Flags

end LieVertices

end
end CommutingLifts
