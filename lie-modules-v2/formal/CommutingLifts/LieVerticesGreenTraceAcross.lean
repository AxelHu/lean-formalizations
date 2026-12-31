module
public import CommutingLifts.LieVerticesVisibleCopiesTransport
public import CommutingLifts.LieVerticesCapRestrict

/-!
# Trace minimality through a change of coordinates on restriction.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green

variable {G A B : Type} [Group G] (H : Subgroup G) [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction H B]
    (φ : B ≃+* A) (hφ : ∀ (g : H) b, φ (g • b) = g.val • φ b)

local notation "Φ" => fixedTransport H φ hφ

def transferInput (Q : Subgroup H) :
    invariantRing Q B ≃+* invariantRing Q A where
  toFun b := ⟨φ b.val,fun q => (hφ q.val _).symm.trans (congrArg φ (b.property q))⟩
  invFun a := ⟨φ.symm a.val, by
    intro q
    apply φ.injective
    change φ (q.val • _) = _
    rw [hφ, φ.apply_symm_apply]
    exact a.property q⟩
  left_inv b := Subtype.ext (φ.symm_apply_apply b.val)
  right_inv a := Subtype.ext (φ.apply_symm_apply a.val)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
  map_add' _ _ := Subtype.ext (map_add φ _ _)

variable [Fintype H]

theorem send_trace (Q : Subgroup H) (x : invariantRing Q B) :
    Φ (transfer Q x) = transfer Q (transferInput H φ hφ Q x) := by
  apply Subtype.ext
  change φ (∑ q : H ⧸ Q, rep q • x.val) = ∑ q : H ⧸ Q, rep q • φ x.val
  rw [map_sum]
  exact sum_congr rfl (fun q _ => hφ (rep q) _)

theorem send_traced (Q : Subgroup H) (x : invariantRing H B) :
    Traced Q (Φ x) ↔ Traced Q x := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨v,rfl⟩ := (transferInput H φ hφ Q).surjective u
    exact ⟨v,(Φ).injective ((send_trace H φ hφ Q v).trans hu)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_, (send_trace H φ hφ Q u).symm⟩

theorem send_vertex [StablePowers A] [StablePowers B] (Q : Subgroup H)
    (x : invariantRing H B) (hx : Primitive x) :
    AtVertex Q (Φ x) ↔ AtVertex Q x := by
  rw [(primitive_map Φ hx).vertex_minimal,hx.vertex_minimal,send_traced]
  exact and_congr_right fun _ => forall_congr' fun D => imp_congr_right fun _ =>
    not_congr (send_traced H φ hφ D x)

end Green

end LieVertices

end
end CommutingLifts
