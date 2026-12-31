module
public import CommutingLifts.LieVerticesSeamProduct

/-!
# Choosing cycle representatives compatible with concatenation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction
namespace Flags

open Cut

variable {D : Type} [PartialOrder D] {l m r : D} {K : Type} [Field K]

namespace Rule

variable (a : Rule l r)

def Clean (f : Chain l r → K) := ∀ i, f (a.mate i) = 0

theorem covers {i : D} {x : Chain l r} (h : a.point x = some i) :
    l ≤ i ∧ i ≤ r := by
  obtain ⟨y,h',_⟩ := a.toggle _ _ h
  exact h'.elim (fun u => y.property.within _ u.mem) (fun u => x.property.within _ u.mem)

theorem marked {x : Chain l r} {i : D} (hp : a.point x = some i)
    (hi : i ∈ x.val) {f : Chain l r → K} (h : a.Clean f) : f x = 0 := by
  by_contra hn
  have ht : ¬a.Upper x := by
    rintro ⟨j,hj,hm⟩
    exact hm ((Option.some.inj (hp.symm.trans hj)) ▸ hi)
  have hh := a.none_of_free x ht (fun y e => hn (e ▸ h y))
  simp [hp] at hh

variable [Fintype D] {n : ℤ}

theorem clean_class (ha : a.Single n) (u : H K l r) :
    ∃ f : Z K l r, a.Clean f.val ∧ q K f = u := by
  let t := a.matching K ha
  obtain ⟨x,hx⟩ := t.class_onto (square K _ _) u
  exact ⟨⟨x.val,x.property.1⟩,fun i => congrFun x.property.2 i,hx⟩

end Rule

namespace Cut

theorem clean_pair (a : Rule l m) (b : Rule m r) {i : D} {x : Chain l r}
    (hx : m ∈ x.val) (he : combine a b (lower x hx) (upper x hx) = some i)
    (hi : i ∈ x.val) {f : Chain l m → K} {g : Chain m r → K}
    (hf : a.Clean f) (hg : b.Clean g) : stitch f g x = 0 := by
  rw [stitch,dite_eq_left hx]
  cases h : a.point (lower x hx) with
  | some j =>
    have hj : a.point (lower x hx) = some i := h.trans (by simpa [combine,h] using he)
    rw [a.marked hj (mem_filter.mpr ⟨hi,(a.covers hj).2⟩) hf,zero_mul]
  | none =>
    have hj : b.point (upper x hx) = some i := by simpa [combine,h] using he
    rw [b.marked hj (mem_filter.mpr ⟨hi,(b.covers hj).1⟩) hg,mul_zero]

end Cut
end Flags

end LieVertices

end
end CommutingLifts
