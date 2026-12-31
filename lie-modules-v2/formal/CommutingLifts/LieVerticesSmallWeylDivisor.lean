module

public import CommutingLifts.LieVerticesSmallShears
public import CommutingLifts.LieVerticesSmallWeylOrder

/-!
# The matching divisor of the Weyl group

For P free elementary abelian of rank a with t orbits, the Weyl
order is divisible by the critical-flag bound with t! replacing
(t−1)!. In small quotient degrees this leaves too little space
for a nonzero projective summand.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Actual

namespace Bounds

variable {p : ℕ} [Fact p.Prime]

private def conjugateAut {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃+ W) : AddAut V ≃ AddAut W where
  toFun u := (e.symm.trans u).trans e
  invFun u := (e.trans u).trans e.symm
  left_inv u := by ext x; simp
  right_inv u := by ext x; simp

theorem stair_add {a : ℕ} {V : Type} [AddCommGroup V] [Fintype V] [Module (ZMod p) V]
    (ha : Nat.card V = p^a) : stair p a ∣ Nat.card (AddAut V) := by
  induction a generalizing V with
  | zero => rw [stair]; exact one_dvd _
  | succ a ih =>
    let W := Fin a → ZMod p
    have hw : Nat.card W = p^a := by
      unfold W
      rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]
    have ht : Nat.card V = Nat.card (ZMod p × W) := by
      rw [ha,Nat.card_prod,Nat.card_zmod,hw,pow_succ']
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := V),
      Module.card_eq_pow_finrank (K := ZMod p) (V := ZMod p × W),ZMod.card] at ht
    have hd := (pow_right_strictMono₀ (Fact.out : Nat.Prime p).one_lt).injective ht
    let e := LinearEquiv.ofFinrankEq V (ZMod p × W) hd
    rw [Nat.card_congr (conjugateAut e.toAddEquiv),stair,← hw]
    exact (mul_dvd_mul_left _ (ih hw)).trans shear_divides

private theorem stair_mul {a : ℕ} {H : Type} [CommGroup H] [Fintype H]
    (ha : Nat.card H = p^a) (hp : ∀ g : H, g^p = 1) : stair p a ∣ Nat.card (MulAut H) := by
  let : Module (ZMod p) (Additive H) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (hp x.toMul))
  rw [Nat.card_congr (MulEquiv.toAdditive (G := H) (H := H))]
  exact stair_add (V := Additive H) ha

variable {n a : ℕ} {P : Subgroup (Sn n)}

theorem aut_divisor (h : Supported P (Letter n) p) (ha : Nat.card P = p^a) :
    stair p a ∣ Nat.card (MulAut P) := by
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := h.1 }
  exact stair_mul ha h.2.1

theorem weyl_divisor (hn : 1 ≤ n) (h : Supported P (Letter n) p) (ha : Nat.card P = p^a) :
    stair p a * (Nat.card P ^ (Nat.card (Index P (Letter n)) - 1) *
      (Nat.card (Index P (Letter n))).factorial) ∣ Nat.card (Weyl P) := by
  rw [FreeAction.weyl_order h hn]
  exact mul_dvd_mul_right (aut_divisor h ha) _

end Bounds

end
end CommutingLifts.LieVertices.Small
