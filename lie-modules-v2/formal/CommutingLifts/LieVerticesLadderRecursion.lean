module
public import CommutingLifts.LieVerticesLadderSequence

/-!
# An ordinary coefficient ladder on the actual affine cycles in every positive rank.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Higher.PrimeLine
open Flags.Flat
open scoped Flags.Flat.Shift
namespace Recurring

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]


variable [Finite V] (R : Type) [CommRing R]
open Relative
namespace Axis

variable {U : Submodule (ZMod p) V} (a : Axis U) {I : Type} [Fintype I]

theorem count (e : Option I ≃ Planes U) (hu : finrank (ZMod p) U = 1) :
    Fintype.card I + 1 = Fintype.card (B p) ^ finrank (ZMod p) (V ⧸ U) := by
  rw [← Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_congr e,
    Affine.complement_count p U hu,Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card,ZMod.card,PrimeLine.card]

def step {m : ℕ} (hu : finrank (ZMod p) U = 1)
    (hv : finrank (ZMod p) (V ⧸ U) = m+1)
    (d : Ladder R (B p) (Affine.rep p R (standard (V ⧸ U))) m) :
    Ladder R (B p) (Affine.rep p R a.shift) (m+1) := by
  letI := Fintype.ofFinite a.others
  exact d.extend (a.sequence R a.index hu)
    ((count a.index hu).trans (by rw [hv])) (Affine.covariant p R a.shift a.regular)

end Axis

theorem ladder {G : Type} [CommGroup G] (s : Shift G V) (hs : Function.Bijective s.move)
    {m : ℕ} (h : finrank (ZMod p) V = m+1) :
    Nonempty (Ladder R (B p) (Affine.rep p R s) m) := by
  induction m generalizing V G with
  | zero => exact begin_at_one R s hs h
  | succ m ih =>
    have := Module.nontrivial_of_finrank_pos (show 0 < finrank (ZMod p) V by omega)
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    let U := Submodule.span (ZMod p) {v}
    have hu : finrank (ZMod p) U = 1 := finrank_span_singleton hv
    obtain ⟨a⟩ := Axis.exists_axis U hu
    have hq := U.finrank_quotient_add_finrank
    rw [hu,h] at hq
    have hd := Nat.add_right_cancel hq
    obtain ⟨d⟩ := ih (standard (V ⧸ U)) Multiplicative.toAdd.bijective hd
    exact ⟨(a.step R hu hd d).change (exchange R a.shift s a.regular hs)⟩

end Recurring

end LieVertices

end
end CommutingLifts
