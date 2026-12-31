module
public import CommutingLifts.LieVerticesEdgeRows

/-!
# Determinantal cycles for the partition lattice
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
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

open FlagAction Symmetry

abbrev diff (X K : Type) [LinearOrder X] [Fintype X] [Field K] :=
  lin (mat (Setoid X) K)

abbrev Coh (X K : Type) [LinearOrder X] [Fintype X] [Field K] :=
  Homology (diff X K)

variable (K : Type) [Field K]

def weight (e : X → X) (x : Full (Setoid X)) :=
  if x.val.card = Fintype.card X then (table K e x).det else 0

theorem annihilate (e : X → X) (x : Full (Setoid X)) :
    ∑ y, mat (Setoid X) K y x * weight K e y = 0 := by
  by_cases hn : Near x
  · have hc : Nonempty (Insertions x) ∨ IsEmpty (Insertions x) :=
      or_iff_not_imp_right.mpr fun h => not_isEmpty_iff.mp h
    have hd : ∀ y ∉ Set.range (fill x), mat (Setoid X) K y x * weight K e y = 0 := by
      intro y hy
      apply mul_eq_zero_of_left
      by_contra h
      obtain ⟨s,hs,he⟩ := (incidence_ne K).mp h
      exact hy ⟨⟨s,hs,he.symm ▸ y.property⟩,Subtype.ext he⟩
    rcases hc with has|hem
    · obtain ⟨s⟩ := has
      rw [← Fintype.sum_of_injective (fill x) (fill_injective x)
        (fun t => (-1 : K)^position x.val s.val * (table K e (fill x t)).det) _ hd]
      · rw [← mul_sum,cancels K hn,mul_zero]
      · intro t
        have he : (fill x t).val.card = Fintype.card X :=
          (card_insert_of_notMem t.property.1).trans hn
        rw [weight,ite_eq_left he,pos hn s.property t.property]
        exact congrArg (· * _) (incidence_at K t.property.1 rfl).symm
    · apply sum_eq_zero
      intro y _
      apply hd
      rintro ⟨t,_⟩
      exact hem.false t
  · apply sum_eq_zero
    intro y _
    by_cases h : mat (Setoid X) K y x = 0
    · rw [h,zero_mul]
    have ht := ((incidence_ne K).mp (show incidence K y.val x.val ≠ 0 from h)).card
    have he : y.val.card ≠ Fintype.card X := fun k => hn (ht.symm.trans k)
    rw [weight,ite_eq_right he,mul_zero]

def test (e : X → X) : (Full (Setoid X) → K) →ₗ[K] K where
  toFun f := ∑ x, f x * weight K e x
  map_add' f g := by simp [add_mul,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_assoc]

theorem boundary_zero (e : X → X) (f : Full (Setoid X) → K) :
    test K e (diff X K f) = 0 := by
  change ∑ y, (∑ x, mat (Setoid X) K y x * f x) * weight K e y = 0
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  simp_rw [mul_right_comm _ (f x)]
  rw [← sum_mul,annihilate,zero_mul]

def evaluate (e : X → X) : Coh X K →ₗ[K] K :=
  (boundaries _).liftQ ((test K e).comp (LinearMap.ker (diff X K)).subtype) (by
    intro f hf
    obtain ⟨g,hg⟩ := hf
    change test K e ((LinearMap.ker (diff X K)).subtype f) = 0
    rw [← hg,boundary_zero])

theorem eval_class (e : X → X) (f : LinearMap.ker (diff X K)) :
    evaluate K e ((boundaries _).mkQ f) = ∑ x, f.val x * weight K e x := rfl

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
