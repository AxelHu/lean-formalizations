module
public import CommutingLifts.LieVerticesGreenFibreAction

/-!
# Matching the degree for each conjugate fibre at every subgroup.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Equiv
open Flags Flags.Symmetry Flags.Partition.Normal
open scoped Flags.Boolean Flags.Symmetry Flags.Flat
namespace Green

variable {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {p : ℕ}
    [Fact p.Prime] (h : Source.Elementary P p) (B : Grid P X)
    (K : Type) [Field K] [CharP K p]

open Flags.Partition Flags.Flat.Shift
open scoped Flags.Partition

variable (s : Supported P X p)

omit [Fintype X] [DecidableEq X] [Fact p.Prime] in
include s in
theorem below_supported {Q : Subgroup (Perm X)} (l : Q ≤ P) : Supported Q X p := by
  let f := Subgroup.inclusion l
  constructor
  · intro x y
    exact Subtype.ext (congrArg (fun z : P => z.val) (s.1 (f x) (f y)))
  constructor
  · intro x
    apply (Subgroup.inclusion_injective l)
    rw [map_pow,map_one,s.2.1]
  · exact fun x y e => Subtype.ext (congrArg (fun z : P => z.val) (s.2.2 (f x) y e))

omit [Fintype X] [DecidableEq X] [Fact p.Prime] in
include s in
theorem within_supported (V : Subgroup P) : Supported V X p := by
  refine ⟨fun x y => Subtype.ext (s.1 _ _),?_,fun x y e => Subtype.ext (s.2.2 _ y e)⟩
  intro x
  apply Subtype.ext
  rw [Subgroup.coe_pow,Subgroup.coe_one,s.2.1]

omit [DecidableEq X] [Fact p.Prime] in
include s in
theorem same_orbits {Q : Subgroup (Perm X)} (l : Q ≤ P)
    (i : fixedPoints Q (Perm X ⧸ P)) :
    Fintype.card (Index (Bundle.seen i) X) = Fintype.card (Index Q X) := by
  obtain ⟨a⟩ := Grid.exists_grid (below_supported s l)
  obtain ⟨b⟩ := Grid.exists_grid (within_supported s (Bundle.seen i))
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q))
  calc
    _ = Nat.card (Bundle.seen i × Index (Bundle.seen i) X) := by
        rw [Nat.card_prod,Bundle.seen_card]
    _ = Nat.card X := Nat.card_congr b.e
    _ = _ := (Nat.card_congr a.e).symm.trans (Nat.card_prod _ _)

variable (x : X)

include x s in
theorem degrees :
    letI := h.abelian
    letI := h.vector
    letI := h.action.symmetry (ZMod p)
    ∀ Q ≤ P, ∃ n, (up (Perm X) (Setoid X) K).At Q n ∧ (Bundle.induced (fibre h K)).At Q n := by
  let := h.abelian
  let := h.vector
  let := h.action.symmetry (ZMod p)
  intro Q l
  have gq := h.pgroup.to_le l
  obtain ⟨a,ha,_⟩ := fixed_rule gq x
  have hz : stabilizer Q x = ⊥ := eq_bot_iff.mpr fun u hu =>
    (below_supported s l).2.2 u x hu
  rw [degree,hz,Chart.rank,Subgroup.index_bot] at ha
  refine ⟨_,co_degree K gq a ha,Bundle.at_induced _ _ ?_⟩
  intro i
  have reg : Function.Bijective h.action.move :=
    ⟨fun _ _ e => congrArg Additive.toMul e,fun y => ⟨y.toMul,rfl⟩⟩
  have gv := Bundle.seen_p gq i
  have ht := Box.System.at_prod _ _ gv (Boolean.orbits (X := X) K gv)
    (chains_at K gv h.action reg)
  have hc := Box.System.at_adjust _ _ ht (-(Flat.Shift.height p P : ℤ))
  have eq : -(Fintype.card (Index (Bundle.seen i) X) : ℤ) +
      ((Flat.Shift.height p P : ℤ) - Flat.Shift.height p (Bundle.seen i) + 1) + -(Flat.Shift.height p P : ℤ) =
      -((Fintype.card (Index Q X) : ℤ) - 1 + Nat.log p (Nat.card Q)) := by
    rw [same_orbits s l i]
    unfold Flat.Shift.height
    rw [Bundle.seen_card]
    omega
  rw [eq] at hc
  exact hc

end Green

end LieVertices

end
end CommutingLifts
