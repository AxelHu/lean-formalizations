import DotLie39.PrimePowerNumerical

/-!
# Intrinsic quotient count of projective-free isomorphism types

A surjective exact class code identifies the actual quotient by module
isomorphism. The final numerical statements therefore give the actual
number of isomorphism classes, not only the number of labels.
-/
namespace DotLie39
open CommutingLifts LieVertices Actual Dynkin
open Small.Selected
open scoped Classical

noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}
    (D : Parts K (Sn n) (lie K n) ι)
local notation "R" => GroupRing K n

def nonprojectiveIsoSetoid : Setoid (Nonprojects D) where
  r x y := Nonempty (D.summand x.val ≃ₗ[R] D.summand y.val)
  iseqv :=
    ⟨fun _x => ⟨LinearEquiv.refl _ _⟩,
      fun ⟨f⟩ => ⟨f.symm⟩,
      fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

def GlobalCode.quotientEquiv {m : ℕ} (c : GlobalCode D m) :
    Quotient (nonprojectiveIsoSetoid D) ≃ Fin m := by
  let f : Quotient (nonprojectiveIsoSetoid D) → Fin m :=
    Quotient.lift c.classify (fun x y h => (c.same x y).mpr h)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((c.same x y).mp h)
  · intro i
    obtain ⟨x,hx⟩ := c.onto i
    exact ⟨Quotient.mk _ x,hx⟩

theorem GlobalCode.classCard {m : ℕ} (c : GlobalCode D m) :
    Nat.card (Quotient (nonprojectiveIsoSetoid D)) = m := by
  exact (Nat.card_congr (c.quotientEquiv D)).trans (Nat.card_fin m)

section
variable {K ι : Type} [Field K] [Fintype ι]

theorem sixteen_exact_classes [CharP K 2] (D : Parts K (Sn 16) (lie K 16) ι) :
    Fintype.card (Nonprojects D) = 16 ∧
    Nat.card (Quotient (nonprojectiveIsoSetoid D)) = 5 := by
  obtain ⟨h,⟨c⟩⟩ := sixteen_nonprojective_counts D
  exact ⟨h,c.classCard D⟩

theorem twentyfive_exact_classes [CharP K 5] (D : Parts K (Sn 25) (lie K 25) ι) :
    Fintype.card (Nonprojects D) = 4 ∧
    Nat.card (Quotient (nonprojectiveIsoSetoid D)) = 4 := by
  obtain ⟨h,⟨c⟩⟩ := twentyfive_nonprojective_counts D
  exact ⟨h,c.classCard D⟩

theorem twentyseven_exact_classes [CharP K 3] (D : Parts K (Sn 27) (lie K 27) ι) :
    Fintype.card (Nonprojects D) = 106 ∧
    Nat.card (Quotient (nonprojectiveIsoSetoid D)) = 14 := by
  obtain ⟨h,⟨c⟩⟩ := twentyseven_nonprojective_counts D
  exact ⟨h,c.classCard D⟩

end
end
end DotLie39
