module
public import CommutingLifts.LieVerticesRelativeTransverse
public import Mathlib.FieldTheory.Finiteness

/-!
# The number of lines outside a hyperplane
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule Geometry

namespace Vector

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E H : Submodule K V}


variable [Fintype K]

theorem card (E : Submodule K V) : Nat.card E = Fintype.card K ^ dim E := by
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card,space_dim,Module.card_eq_pow_finrank (K := K) (V := E)]

theorem nonzero (l : Sections E H) :
    Nat.card {x : l.val // x ≠ 0} = Fintype.card K - 1 := by
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite l.val
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : l.val => x = 0),
    ← Nat.card_eq_fintype_card,card,l.property.2,pow_one]
  simp

theorem count (h : Cut E H) :
    Nat.card (Sections E H) = Fintype.card K ^ dim H := by
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite (Sections E H)
  let := Fintype.ofFinite E
  let := Fintype.ofFinite H
  have he := Nat.card_congr (outside E H)
  rw [Nat.card_sigma,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : E => x.val ∈ H),
    Fintype.card_congr (within h.le)] at he
  simp_rw [nonzero] at he
  rw [sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card (α := E),← Nat.card_eq_fintype_card (α := H),card,card,h.gap,pow_succ] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K)))
  rw [he,Nat.mul_sub, mul_one]

end Vector

namespace Primal

open Module Geometry

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E H : Space K V}

def dualSections (E H : Space K V) :
    Sections E H ≃ Sections (ann K V E) (ann K V H) :=
  (ann K V).toEquiv.subtypeEquiv (by
    intro l
    change Point E H l ↔ Point (ann K V E) (ann K V H) (ann K V l)
    simp only [Point,Side,OrderIso.le_iff_le]
    rfl)

theorem count [Fintype K] (h : Cut E H) :
    Nat.card (Sections E H) = Fintype.card K ^ dim H :=
  (Nat.card_congr (dualSections E H)).trans (Vector.count
    ⟨(ann K V).le_iff_le.mpr h.le,h.gap⟩)

end Primal

end
end CommutingLifts.LieVertices.Relative
