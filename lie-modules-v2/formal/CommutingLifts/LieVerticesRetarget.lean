module
public import CommutingLifts.LieVerticesFlagMaps

/-!
# Extending an interval matching along a full order embedding
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

namespace Send

variable {E : Type} [PartialOrder E] {u v : E}
    (f : D ↪o E) (fl : f l = u) (fr : f r = v)

variable (full : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i)

def iso (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (full : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i) :
    Chain l r ≃ Chain u v :=
  Equiv.ofBijective (send f fl fr) ⟨injective f fl fr,
    fun y => range f fl fr y fun i hi =>
      full i (y.property.within i hi).1 (y.property.within i hi).2⟩

theorem back (x y : Chain u v) (h : x.val ⊆ y.val) :
    ((iso f fl fr full).symm x).val ⊆ ((iso f fl fr full).symm y).val := by
  let e := iso f fl fr full
  apply (subset f fl fr _ _).mp
  change (e (e.symm x)).val ⊆ (e (e.symm y)).val
  rwa [e.apply_symm_apply,e.apply_symm_apply]

theorem back_rank (x : Chain u v) : rank ((iso f fl fr full).symm x) = rank x := by
  obtain ⟨z,rfl⟩ := (iso f fl fr full).surjective x
  rw [Equiv.symm_apply_apply]
  exact (preserves_rank f fl fr z).symm

def rule (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (full : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i) (a : Rule l r) : Rule u v :=
  let e := iso f fl fr full
  { key := fun x => a.key (e.symm x)
    point := fun x => (a.point (e.symm x)).map f
    monotone := fun x y h => a.monotone _ _ (back f fl fr full _ _ h)
    same := by
      intro x y h k
      obtain ⟨hp,hq⟩ := a.same _ _ (back f fl fr full _ _ h) k
      exact ⟨congrArg (Option.map f) hp,fun ht =>
        e.symm.injective (hq (Option.map_eq_none_iff.mp ht))⟩
    toggle := by
      intro x i h
      obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨y,hy,hk,hp⟩ := a.toggle _ _ hj
      have hf : Flip (f j) (e (e.symm x)) (e y) := flips f fl fr hy
      rw [e.apply_symm_apply] at hf
      refine ⟨e y,hf,?_,?_⟩
      · rw [e.symm_apply_apply,hk]
      · rw [e.symm_apply_apply,hp]; rfl }

variable (a : Rule l r)

theorem noPoint (x : Chain u v) : (rule f fl fr full a).point x = none ↔
    a.point ((iso f fl fr full).symm x) = none := Option.map_eq_none_iff

include a in
theorem single {n : ℤ} (h : a.Single n) : (rule f fl fr full a).Single n := by
  intro x hx
  exact (back_rank f fl fr full x).symm.trans (h _ ((noPoint f fl fr full a x).mp hx))

def biject (f : D ↪o E) (fl : f l = u) (fr : f r = v)
    (full : ∀ i, u ≤ i → i ≤ v → ∃ a, f a = i) (a : Rule l r) :
    a.cells ≃ (rule f fl fr full a).cells :=
  (iso f fl fr full).subtypeEquiv (fun x => by
    rw [noPoint,Equiv.symm_apply_apply])

end Send
end Flags

end LieVertices

end
end CommutingLifts
