module
public import CommutingLifts.LieVerticesCountingReconstruction

/-!
# Counting nontrivial maps onto the block cycle and identifying each kernel
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Module

def reparametrize {D E G X : Type} [Group D] [Group E] [Group G] [MulAction G X]
    (e : D ≃* E) : Maps E G X ≃ Maps D G X where
  toFun w := ⟨w.val.comp e.toMonoidHom,
    fun _ x h => e.injective ((w.property _ x h).trans (map_one e).symm)⟩
  invFun w := ⟨w.val.comp e.symm.toMonoidHom,
    fun _ x h => e.symm.injective ((w.property _ x h).trans (map_one e.symm).symm)⟩
  left_inv w := Subtype.ext (MonoidHom.ext fun u => congrArg w.val (e.apply_symm_apply u))
  right_inv w := Subtype.ext (MonoidHom.ext fun u => congrArg w.val (e.symm_apply_apply u))

abbrev Cycle (p : ℕ) := Multiplicative (ZMod p)

theorem cycle_card (p : ℕ) : Nat.card (Cycle p) = p := Nat.card_zmod p

variable {p b : ℕ} [hp : Fact p.Prime]

theorem shift_count (p b : ℕ) [Fact p.Prime] :
    Nat.card (Coordinates p b →* Cycle p) = p^b := by
  let e := AddMonoidHom.toMultiplicative (α := Fin b → ZMod p) (β := ZMod p)
  let l := AddMonoidHom.toZModLinearMapEquiv p (M := Fin b → ZMod p) (M₁ := ZMod p)
  rw [Nat.card_congr e.symm,Nat.card_congr l.toEquiv]
  change Nat.card (Module.Dual (ZMod p) (Fin b → ZMod p)) = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,Subspace.dual_finrank_eq,
    finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem shift_onto {t : Coordinates p b →* Cycle p} (ht : t ≠ 1) :
    Function.Surjective t := by
  have hd := t.range.card_subgroup_dvd_card
  rw [cycle_card] at hd
  rcases hp.out.eq_one_or_self_of_dvd _ hd with hc | hc
  · have hh : t.range = ⊥ := (Subgroup.eq_of_le_of_card_ge bot_le
      (by rw [hc,Subgroup.card_bot])).symm
    apply False.elim
    apply ht
    apply MonoidHom.ext
    intro u
    have h : t u ∈ t.range := ⟨u,rfl⟩
    rw [hh] at h
    exact h
  · have hh := Subgroup.eq_of_le_of_card_ge (show t.range ≤ ⊤ from le_top)
      (by rw [Subgroup.card_top,cycle_card,hc])
    exact MonoidHom.range_eq_top.mp hh

theorem shift_kernel {t : Coordinates p (b+1) →* Cycle p} (ht : t ≠ 1) :
    Nonempty (Coordinates p b ≃* t.ker) := by
  have hc := Subgroup.card_ker_mul_card_of_surjective (shift_onto ht)
  rw [cycle_card,coordinates_card,pow_succ] at hc
  have he : Nat.card t.ker = p^b := Nat.eq_of_mul_eq_mul_right hp.out.pos hc
  have hs : Supported t.ker (Coordinates p (b+1)) p :=
    ⟨fun _ _ => mul_comm _ _,fun u => Subtype.ext (coordinates_exponent p _ u.val),
    fun u x h => Subtype.ext (mul_right_cancel
      (show u.val * x = 1 * x from h.trans (one_mul _).symm))⟩
  apply iso_exists hs
  change Nat.log p (Nat.card t.ker) = _
  rw [he,Nat.log_pow hp.out.one_lt]

end
end CommutingLifts.LieVertices.Counting
