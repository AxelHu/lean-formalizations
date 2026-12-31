module

public import CommutingLifts.LieVerticesSmallOrbits
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

/-!
# Free elementary abelian subgroups of equal order are conjugate

Two finite elementary abelian p-groups of equal order are
isomorphic by linearizing over the prime field. The chosen orbit
coordinates turn the isomorphism into a conjugating permutation.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Flags.Partition Module

namespace FreeAction

variable {n p : ℕ} [Fact p.Prime] {P Q : Subgroup (Sn n)}

private theorem vector_equiv (p : ℕ) [Fact p.Prime] {V W : Type} [AddCommGroup V]
    [AddCommGroup W] [Fintype V] [Fintype W] [Module (ZMod p) V] [Module (ZMod p) W]
    (he : Nat.card V = Nat.card W) : Nonempty (V ≃+ W) := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p) (V := V),
    Module.card_eq_pow_finrank (K := ZMod p) (V := W),ZMod.card] at he
  have hd := (pow_right_strictMono₀ (Fact.out : Nat.Prime p).one_lt).injective he
  let e := LinearEquiv.ofFinrankEq V W hd
  exact ⟨e.toAddEquiv⟩

private theorem elementary_equiv {P Q : Type} [CommGroup P] [CommGroup Q] [Fintype P]
    [Fintype Q] (hp : ∀ x : P, x ^ p = 1) (hq : ∀ x : Q, x ^ p = 1)
    (he : Nat.card P = Nat.card Q) : Nonempty (P ≃* Q) := by
  let : Module (ZMod p) (Additive P) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (hp x.toMul))
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => congrArg Additive.ofMul (hq x.toMul))
  obtain ⟨e⟩ := vector_equiv p (V := Additive P) (W := Additive Q) he
  exact ⟨{ toFun := fun x => (e (Additive.ofMul x)).toMul
           invFun := fun y => (e.symm (Additive.ofMul y)).toMul
           left_inv := fun x => congrArg Additive.toMul (e.symm_apply_apply (Additive.ofMul x))
           right_inv := fun y => congrArg Additive.toMul (e.apply_symm_apply (Additive.ofMul y))
           map_mul' := fun x y =>
             congrArg Additive.toMul (e.map_add (Additive.ofMul x) (Additive.ofMul y)) }⟩

theorem group_equiv (h : Supported P (Letter n) p) (h' : Supported Q (Letter n) p)
    (he : Nat.card P = Nat.card Q) : Nonempty (P ≃* Q) := by
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := h.1 }
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := h'.1 }
  exact elementary_equiv h.2.1 h'.2.1 he

theorem conjugate (h : Supported P (Letter n) p) (h' : Supported Q (Letter n) p)
    (he : Nat.card P = Nat.card Q) :
    ∃ u : Sn n, ∀ x : Sn n, x ∈ Q ↔ u⁻¹ * x * u ∈ P :=
  conjugator h h' (Classical.choice (group_equiv h h' he))

end FreeAction

end
end CommutingLifts.LieVertices.Small
