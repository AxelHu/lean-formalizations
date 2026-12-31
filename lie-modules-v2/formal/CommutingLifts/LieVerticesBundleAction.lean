module
public import CommutingLifts.LieVerticesLieSource

/-!
# The induced basis and the subgroup seen in a fixed coset
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G}

/-- The group element translating a fibre over a chosen coset representative. -/
def twist (g : G) (i : G ⧸ P) : P := by
  refine ⟨(rep (g • i))⁻¹ * (g * rep i), QuotientGroup.eq.mp ?_⟩
  rw [rep_mk]
  exact congrArg (g • ·) (rep_mk i).symm

theorem twist_mul (g h : G) (i : G ⧸ P) :
    twist (g*h) i = twist g (h • i) * twist h i := by
  apply Subtype.ext
  simp only [twist,mul_smul,Subgroup.coe_mul]
  group

/-- A basis element records its coset and an original basis label. -/
structure Cell (P : Subgroup G) (X : Type) where
  slot : G ⧸ P
  label : X

def cellEq : Cell P X ≃ (G ⧸ P) × X where
  toFun c := (c.slot,c.label)
  invFun i := ⟨i.1,i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype G] [Fintype X] : Fintype (Cell P X) := Fintype.ofEquiv _ cellEq.symm

instance [MulAction P X] : MulAction G (Cell P X) where
  smul g c := ⟨g • c.slot,twist g c.slot • c.label⟩
  one_smul := by
    rintro ⟨i,x⟩
    change Cell.mk (1 • i) (twist 1 i • x) = _
    have h : twist 1 i = 1 := Subtype.ext (by simp [twist])
    rw [one_smul,h,one_smul]
  mul_smul := by
    rintro g h ⟨i,x⟩
    change Cell.mk ((g*h) • i) (twist (g*h) i • x) =
      Cell.mk (g • h • i) (twist g (h • i) • twist h i • x)
    rw [mul_smul,twist_mul,mul_smul]

def change (i : fixedPoints V (G ⧸ P)) : V →* P where
  toFun v := twist v.val i.val
  map_one' := Subtype.ext (by simp [twist])
  map_mul' v w := by
    have h : w.val • i.val = i.val := i.property w
    rw [Subgroup.coe_mul,twist_mul,h]

theorem change_val (i : fixedPoints V (G ⧸ P)) (v : V) :
    (change i v).val = (rep i.val)⁻¹ * (v.val * rep i.val) := by
  have h : v.val • i.val = i.val := i.property v
  simp only [change,MonoidHom.coe_mk,OneHom.coe_mk,twist,h]

theorem change_injective (i : fixedPoints V (G ⧸ P)) : Function.Injective (change i) := by
  intro v w e
  have h := congrArg Subtype.val e
  rw [change_val,change_val] at h
  exact Subtype.ext (mul_right_cancel (mul_left_cancel h))

abbrev seen (i : fixedPoints V (G ⧸ P)) : Subgroup P := (change i).range

theorem seen_card (i : fixedPoints V (G ⧸ P)) :
    Nat.card (seen i) = Nat.card V :=
  Nat.card_congr (MonoidHom.ofInjective (change_injective i)).toEquiv.symm

theorem seen_p {p : ℕ} (gp : IsPGroup p V) (i : fixedPoints V (G ⧸ P)) :
    IsPGroup p (seen i) :=
  gp.of_equiv (MonoidHom.ofInjective (change_injective i))

variable [MulAction P X] (i : fixedPoints V (G ⧸ P))

def embed (x : fixedPoints (seen i) X) : fixedPoints V (Cell P X) := by
  refine ⟨⟨i.val,x.val⟩,?_⟩
  intro v
  change Cell.mk (v.val • i.val) (change i v • x.val) = _
  exact congrArg₂ Cell.mk (i.property v : v.val • i.val = i.val)
    (x.property (⟨_,v,rfl⟩ : seen i) : change i v • x.val = x.val)

theorem embed_injective : Function.Injective (embed (X := X) i) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : fixedPoints V (Cell P X) => z.val.label) h)

def index (x : fixedPoints V (Cell P X)) : fixedPoints V (G ⧸ P) :=
  ⟨x.val.slot,fun v => congrArg Cell.slot (x.property v)⟩

def inside (x : fixedPoints V (Cell P X)) : fixedPoints (seen (index x)) X := by
  refine ⟨x.val.label,?_⟩
  rintro ⟨h,v,rfl⟩
  exact congrArg Cell.label (x.property v)

def cells : (Σ j : fixedPoints V (G ⧸ P), fixedPoints (seen j) X) ≃
    fixedPoints V (Cell P X) where
  toFun j := embed j.1 j.2
  invFun x := ⟨index x,inside x⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Bundle

end LieVertices

end
end CommutingLifts
