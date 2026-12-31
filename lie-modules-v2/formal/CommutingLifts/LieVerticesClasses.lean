module
public import CommutingLifts.LieVerticesActualFlags
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ordering the rows of a partition flag by the number of quotient classes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}

variable [Fintype X]

def height (s : Setoid X) := Fintype.card X - Fintype.card (Quotient s)

theorem decreases {s t : Setoid X} (h : s < t) :
    Fintype.card (Quotient t) < Fintype.card (Quotient s) := by
  let f : Quotient s → Quotient t := Quotient.map id h.le
  apply Fintype.card_lt_of_surjective_not_injective f
  · intro x
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    exact ⟨Quotient.mk s i,rfl⟩
  · intro he
    apply h.not_ge
    intro i j hij
    exact Quotient.eq.mp (he (show f (Quotient.mk s i) = f (Quotient.mk s j) from
      Quotient.eq.mpr hij))

theorem height_strict : StrictMono (height (X := X)) := by
  intro s t h
  have hs := Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
  have ht := decreases h
  unfold height
  omega

namespace Path

variable [LinearOrder X] [Nonempty X]

def line (s : Setoid X) : X :=
  Fintype.orderIsoFinOfCardEq X rfl ⟨height s, by
    have hq := Fintype.card_pos_iff.mpr (show Nonempty (Quotient s) from
      ⟨Quotient.mk s (Classical.arbitrary X)⟩)
    have := Fintype.card_pos (α := X)
    unfold height
    omega⟩

theorem line_strict : StrictMono (line (X := X)) :=
  fun _ _ h => (Fintype.orderIsoFinOfCardEq X rfl).strictMono (height_strict h)

theorem injects (x : Full (Setoid X)) : Set.InjOn line (↑x.val : Set (Setoid X)) := by
  intro s hs t ht eq
  by_contra hn
  rcases comparable x hs ht hn with he|he
  · exact (line_strict he).ne eq
  · exact (line_strict he).ne eq.symm

theorem bound (x : Full (Setoid X)) : x.val.card ≤ Fintype.card X := by
  rw [← card_image_of_injOn (injects x)]
  exact card_le_univ _

theorem covers {x : Full (Setoid X)} (h : x.val.card = Fintype.card X) (i : X) :
    ∃ s ∈ x.val, line s = i := by
  have hu : x.val.image line = univ :=
    eq_univ_of_card _ ((card_image_of_injOn (injects x)).trans h)
  exact mem_image.mp (hu.symm ▸ mem_univ i)

theorem relabel_height (e : Equiv.Perm X) (s : Setoid X) :
    line (Setoid.comap e s) = line s := by
  let f : Quotient (Setoid.comap e s) ≃ Quotient s :=
    { toFun := Quotient.map e (fun _ _ h => h)
      invFun := Quotient.map e.symm (by
        intro i j h
        change s (e (e.symm i)) (e (e.symm j))
        simpa using h)
      left_inv := fun x => by
        obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
        simp [Quotient.map_mk]
      right_inv := fun x => by
        obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
        simp [Quotient.map_mk] }
  unfold line
  apply congrArg (Fintype.orderIsoFinOfCardEq X rfl)
  apply Fin.ext
  exact congrArg (Fintype.card X - ·) (Fintype.card_congr f)

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
