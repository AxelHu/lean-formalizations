module
public import CommutingLifts.LieVerticesDadeWord
public import CommutingLifts.LieVerticesDadeLocal
public import CommutingLifts.LieVerticesMarksAffine

/-!
# A signed tensor product with a unique cap of prescribed type
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
open Box.System
namespace Dade

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [Field K]

open scoped TensorProduct


namespace Space

variable {a b : Space G K} {s t : Subgroup G → ℤ}

variable [DecidableEq X] {c : Box.System G K X}
    {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype G] {P : Subgroup G}
    (gp : IsPGroup p P)

open Flags.Flat Flags.Flat.Shift

omit [Fact p.Prime] [CharP K p] [Fintype G] in
theorem Witness.finite (h : a.Witness s) : FiniteDimensional K a.ρ.asModule := by
  obtain ⟨Y,fi,de,ac,d,m,_,_⟩ := h
  let : FiniteDimensional K d.space := d.space_finite
  let f := m.iso.some
  exact Module.Finite.of_injective (f.toLinearMap.restrictScalars K) f.injective

theorem cap_criterion (e : Source.Elementary G p) (k : ℤ)
    (h : a.Witness (fun V => k - height p V + 1)) :
    EndoPermutation K (⊤ : Subgroup G) a.ρ.asModule ∧
    ∀ (ι : Type) [Fintype ι] (d : Parts K G a.ρ.asModule ι),
      Fintype.card (d.Occurs ⊤) = 1 ∧ ∀ i : d.Occurs ⊤,
        Nonempty (d.summand i.val ≃ₗ[MonoidAlgebra K G] e.affine K) := by
  let : FiniteDimensional K a.ρ.asModule := h.finite
  obtain ⟨Y,fi,de,ac,b,m,hm,ht⟩ := h
  let gt := e.pgroup.to_subgroup ⊤
  obtain ⟨⟨r⟩,he⟩ := Models.at_subgroup gt m hm
  refine ⟨he,?_⟩
  intro ι _ d
  refine ⟨?_,fun i => ?_⟩
  · rw [← count_caps r.iso d,(inner gt b.hd b.square).asModuleEquiv.finrank_eq]
    exact line ht b.step_at (restricted_square gt b.hd b.square)
  · exact b.affine_top e hm ((Source.usingIso m.iso.some).comp (d.summandRet i.val))
      (d.indecomp i.val) i.property

end Space
end Dade

end LieVertices

end
end CommutingLifts
