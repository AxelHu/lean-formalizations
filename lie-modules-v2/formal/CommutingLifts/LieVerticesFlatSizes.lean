module
public import CommutingLifts.LieVerticesAffineDimension

/-!
# Dimensions of the affine source and its local homology at every translation subgroup
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Actual FlagAction
namespace Flags.Flat.Shift
variable {G V : Type} [Group G] [AddCommGroup V] (s : Shift G V)
    (P : Subgroup G) {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

def height (p : ℕ) (G : Type) := Nat.log p (Nat.card G)

variable [Finite V] (h : Function.Bijective s.move)

omit [Finite V] [Module (ZMod p) V] in
include h in
theorem exact_elements : Nat.card V = Nat.card G :=
  (Nat.card_congr (Equiv.ofBijective s.move h)).symm

omit [Finite V] in
include h in
theorem span_card : Nat.card (s.span (ZMod p) P) = Nat.card P := by
  let f (g : P) : s.span (ZMod p) P := ⟨s.move g.val,s.part (ZMod p) P g⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · exact fun x y he => Subtype.ext (h.1 (congrArg Subtype.val he))
  · intro y
    obtain ⟨x,hx⟩ := h.2 y.val
    have hx' : s.move x ∈ s.span (ZMod p) P := hx.symm ▸ y.property
    exact ⟨⟨x,(s.contains_iff P h.1 x).mp hx'⟩,Subtype.ext hx⟩

theorem log_dim (p : ℕ) [hp : Fact p.Prime] {U : Type} [AddCommGroup U]
    [Module (ZMod p) U] [Finite U] :
    Nat.log p (Nat.card U) = finrank (ZMod p) U := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,Nat.log_pow hp.out.one_lt]

include h in
theorem shift_rank : finrank (ZMod p) V = height p G := by
  rw [height,← s.exact_elements h,log_dim]

include h in
theorem shift_codim : finrank (ZMod p) (V ⧸ s.span (ZMod p) P) =
    height p G - height p P := by
  have e := (s.span (ZMod p) P).finrank_quotient_add_finrank
  rw [← log_dim p (U := s.span (ZMod p) P),s.span_card P h,s.shift_rank h] at e
  change _ = height p G - Nat.log p (Nat.card P)
  omega

variable (K : Type) [Field K]

theorem homology_size :
    finrank K (s.homology (p := p) K).asModule = size p (finrank (ZMod p) V) := by
  rw [s.same_dimension,(s.rho (ZMod p) K).asModuleEquiv.finrank_eq]
  exact (dimension K (R := ZMod p) (V := V)).trans (by rw [ZMod.card])

include h in
theorem residual_size [CharP K p] (grp : IsPGroup p P) :
    finrank K (s.localHomology K grp).asModule =
      size p (height p G - height p P) := by
  rw [s.same_local,(s.localRep (ZMod p) K grp).asModuleEquiv.finrank_eq,
    (s.read (ZMod p) P K).symm.finrank_eq,dimension,ZMod.card,s.shift_codim P h]

end Flags.Flat.Shift

end LieVertices

end
end CommutingLifts
