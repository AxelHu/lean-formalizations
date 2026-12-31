module
public import CommutingLifts.LieVerticesCountingFrames
public import CommutingLifts.LieVerticesCountingTail

/-!
# The coordinate group and the order of its isomorphisms onto a given image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Module

/-- Multiplicative notation for the elementary abelian group of rank b. -/
abbrev Coordinates (p b : ℕ) := Multiplicative (Fin b → ZMod p)

theorem coordinates_card (p b : ℕ) : Nat.card (Coordinates p b) = p^b := by
  change Nat.card (Fin b → ZMod p) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]

theorem coordinates_exponent (p b : ℕ) (u : Coordinates p b) : u^p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

def linearize (p : ℕ) {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod p) A] [Module (ZMod p) B] :
    (A ≃+ B) ≃ (A ≃ₗ[ZMod p] B) where
  toFun e := { e with map_smul' := fun a v => ZMod.map_smul e a v }
  invFun e := e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl

variable {G X : Type} [Group G] [Fintype G] [MulAction G X]
    {Q : Subgroup G} {p b : ℕ} [hp : Fact p.Prime]

theorem iso_count (hQ : Supported Q X p) (hb : height p Q = b) :
    Nat.card (Coordinates p b ≃* Q) = size p b * p^(b.choose 2) := by
  let := (elementary hQ).abelian
  let := (elementary hQ).vector
  have hd : finrank (ZMod p) (Additive Q) = b := (log_dim p (U := Additive Q)).symm.trans hb
  rw [Nat.card_congr (MulEquiv.toAdditive (G := Coordinates p b) (H := Q))]
  change Nat.card ((Fin b → ZMod p) ≃+ Additive Q) = _
  rw [Nat.card_congr (linearize p (A := Fin b → ZMod p) (B := Additive Q))]
  exact frame_order p hd

theorem iso_exists (hQ : Supported Q X p) (hb : height p Q = b) :
    Nonempty (Coordinates p b ≃* Q) := by
  have hpos : 0 < size p b := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))
  have ht := iso_count hQ hb
  exact Nat.card_pos_iff.mp (ht.symm ▸ Nat.mul_pos hpos (pow_pos hp.out.pos _)) |>.1

theorem aut_count (hQ : Supported Q X p) (hb : height p Q = b) :
    Nat.card (MulAut Q) = size p b * p^(b.choose 2) := by
  obtain ⟨e⟩ := iso_exists hQ hb
  let f : MulAut Q ≃ (Coordinates p b ≃* Q) :=
    { toFun := fun u => e.trans u
      invFun := fun v => e.symm.trans v
      left_inv := fun u => by ext x; simp
      right_inv := fun v => by ext x; simp }
  rw [Nat.card_congr f,iso_count hQ hb]

end
end CommutingLifts.LieVertices.Counting
