module
public import CommutingLifts.LieVerticesCountingWreath
public import CommutingLifts.LieVerticesCountingNormalizer
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Comparing a concrete permutation action to any Sylow subgroup
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin MulAction

variable {G H X Y : Type} [Group G] [Group H] [MulAction G X] [MulAction H Y]

theorem action_congr (p b : ℕ) (e : G ≃* H) (a : X ≃ Y)
    (he : ∀ g x, e g • a x = a (g • x)) :
    actionCount p b G X = actionCount p b H Y := by
  let f (w : FreeHom p b G X) : FreeHom p b H Y :=
    ⟨e.toMonoidHom.comp w.val, by
      intro u y hu
      obtain ⟨x,rfl⟩ := a.surjective y
      change e (w.val u) • a x = a x at hu
      rw [he] at hu
      exact w.property u x (a.injective hu)⟩
  let g (w : FreeHom p b H Y) : FreeHom p b G X :=
    ⟨e.symm.toMonoidHom.comp w.val, by
      intro u x hu
      apply w.property u (a x)
      change e.symm (w.val u) • x = x at hu
      have hh := he (e.symm (w.val u)) x
      rwa [e.apply_symm_apply,hu] at hh⟩
  exact Nat.card_congr (show FreeHom p b G X ≃ FreeHom p b H Y from
    ⟨f,g,fun w => Subtype.ext (MonoidHom.ext fun u => e.symm_apply_apply (w.val u)),
      fun w => Subtype.ext (MonoidHom.ext fun u => e.apply_symm_apply (w.val u))⟩)

variable {p b n : ℕ} [hp : Fact p.Prime]

theorem sylow_congr (P Q : Sylow p (Sn n)) (b : ℕ) :
    actionCount p b P (Letter n) = actionCount p b Q (Letter n) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq (Sn n) P Q
  apply action_congr _ _ (P.equivSMul g) g
  intro x a
  change (g * x.val * g⁻¹) (g a) = g (x.val a)
  simp

theorem sylow_size (P : Sylow p (Sn n)) :
    Nat.card P = p ^ n.factorial.factorization p := by
  rw [P.card_eq_multiplicity,symmetric_card]

theorem sylow_transfer [Finite G] [Finite X] [FaithfulSMul G X]
    (hx : Nat.card X = n) (hg : Nat.card G = p ^ n.factorial.factorization p)
    (P : Sylow p (Sn n)) (b : ℕ) :
    actionCount p b G X = actionCount p b P (Letter n) := by
  obtain ⟨a⟩ := Finite.card_eq.mp (hx.trans (letter_card n).symm)
  let f : G →* Sn n := a.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  have hi : Function.Injective f := a.permCongrHom.injective.comp MulAction.toPerm_injective
  let e := MonoidHom.ofInjective hi
  have he : actionCount p b G X = actionCount p b f.range (Letter n) := by
    apply action_congr _ _ e a
    intro g x
    change a.permCongr (MulAction.toPerm g) (a x) = _
    rw [Equiv.permCongr_apply,a.symm_apply_apply]
    rfl
  have hcard : Nat.card f.range = p ^ (Nat.card (Sn n)).factorization p := by
    rw [symmetric_card,← hg]
    exact Nat.card_congr e.toEquiv.symm
  have ht : IsPGroup p f.range := IsPGroup.iff_card.mpr ⟨_,hcard⟩
  obtain ⟨Q,hQ⟩ := ht.exists_le_sylow
  have heq := Subgroup.eq_of_le_of_card_ge hQ
    (show Nat.card Q.toSubgroup ≤ Nat.card f.range from
      (Q.card_eq_multiplicity.trans hcard.symm).le)
  rw [he,heq]
  exact sylow_congr Q P b

end
end CommutingLifts.LieVertices.Counting
