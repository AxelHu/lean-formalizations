module

public import CommutingLifts.LieVerticesSmallRegularVertex
public import CommutingLifts.LieVerticesSmallPairs

/-!
# Regular vertices at every prime-power degree

Put the additive group of the prime-field vector space on the
actual letters and take the range of the translation action.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual

namespace FreeAction

variable {n d p : ℕ} [hp : Fact p.Prime]

theorem regular (hn : n = p^d) :
    ∃ P : Subgroup (Sn n), Supported P (Letter n) p ∧ Nat.card P = n := by
  let E := Multiplicative (Fin d → ZMod p)
  have hsize : Nat.card E = n := by
    change Nat.card (Fin d → ZMod p) = _
    rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin,hn]
  have hexp (g : E) : g^p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_one]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rfl
  let e : E ≃ Letter n := Fintype.equivOfCardEq (by
    rw [letter_card,← Nat.card_eq_fintype_card,hsize])
  let f : E →* Sn n := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom E E)
  have he (x y : E) : f x (e y) = e (x*y) := by
    change e ((Equiv.mulLeft x) (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    rfl
  have hi : Function.Injective f := by
    intro x y h
    have hx := he x 1
    rw [h,he,mul_one,mul_one] at hx
    exact (e.injective hx).symm
  let u : E ≃ f.range := Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  refine ⟨f.range,⟨?_,?_,?_⟩,(Nat.card_congr u.symm).trans hsize⟩
  · rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
    exact Subtype.ext (show f g * f h = f h * f g by rw [← map_mul,← map_mul,mul_comm])
  · rintro ⟨_,g,rfl⟩
    exact Subtype.ext (show f g ^ p = 1 by rw [← map_pow,hexp,map_one])
  · rintro ⟨_,g,rfl⟩ x hx
    obtain ⟨z,rfl⟩ := e.surjective x
    change f g (e z) = e z at hx
    rw [he] at hx
    have hg := mul_right_cancel ((e.injective hx).trans (one_mul z).symm)
    exact Subtype.ext (show f g = 1 by rw [hg,map_one])

end FreeAction

theorem regular_row {n d p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p]
    [Fintype ι] (D : Parts K (Sn n) (lie K n) ι) (hn : n = p^d) :
    ∃ P : Subgroup (Sn n), Supported P (Letter n) p ∧ Nat.card P = n ∧
      Fintype.card (D.Occurs P) = 1 := by
  obtain ⟨P,hs,ha⟩ := FreeAction.regular hn
  exact ⟨P,hs,ha,Bounds.regular_once D hs ha⟩

end
end CommutingLifts.LieVertices.Small
