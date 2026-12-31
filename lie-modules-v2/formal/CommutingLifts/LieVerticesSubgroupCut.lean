module
public import CommutingLifts.LieVerticesCombFlags
public import Mathlib.GroupTheory.Nilpotent

/-!
# Hyperplane cuts in subgroup intervals, including nonnormal lower endpoints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D P : Type} [Lattice D] [OrderTop D] [Group P]

/-- Enough of the block correspondence to cut an interval at maximal subgroups. -/
structure Chart (P : Type) [Group P] (l : D) where
  sub : D → Subgroup P
  top : sub ⊤ = ⊤
  meet : ∀ x y, sub (x ⊓ y) = sub x ⊓ sub y
  reflect : ∀ {x y}, l ≤ x → l ≤ y → sub x ≤ sub y → x ≤ y
  realizes : ∀ K, sub l ≤ K → ∃ z, l ≤ z ∧ sub z = K

def Radical (g : P) := ∀ K : Subgroup P, IsCoatom K → g ∈ K

namespace Chart

open Subgroup

variable {l z : D} (c : Chart P l) {p : ℕ} [hp : Fact p.Prime]

theorem mono : Monotone c.sub := by
  intro x y h
  exact inf_eq_left.mp ((c.meet x y).symm.trans (congrArg c.sub (inf_eq_left.mpr h)))

def above {y : D} (h : l ≤ y) : Chart P y where
  sub := c.sub
  top := c.top
  meet := c.meet
  reflect hx hy := c.reflect (h.trans hx) (h.trans hy)
  realizes K he := by
    obtain ⟨u,hu,eq⟩ := c.realizes K ((c.mono h).trans he)
    exact ⟨u,c.reflect h hu (he.trans eq.ge),eq⟩

theorem maximal [Finite P] (h : l ≠ ⊤) : ∃ z, l ≤ z ∧ IsCoatom (c.sub z) := by
  have hn : c.sub l ≠ ⊤ := by
    intro he
    exact h (top_le_iff.mp (c.reflect le_top le_rfl (he.symm ▸ le_top)))
  obtain ⟨K,hK,hle⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (c.sub l)).resolve_left hn
  obtain ⟨z,hz,rfl⟩ := c.realizes K hle
  exact ⟨z,hz,hK⟩

variable (hl : l ≤ z) (hz : IsCoatom (c.sub z))

theorem base (y : Complement l z ⊤) : l ≤ y.val :=
  y.property.2.ge.trans inf_le_left

include hl hz in
theorem transverse (y : Complement l z ⊤) : ¬ c.sub y.val ≤ c.sub z := by
  intro he
  have le := c.reflect (base y) hl he
  apply hz.1
  rw [← c.top]
  exact congrArg c.sub ((sup_eq_right.mpr le).symm.trans y.property.1)

variable [Finite P] (grp : IsPGroup p P)

include hl hz grp in
theorem prime (y : Complement l z ⊤) : (c.sub l).relIndex (c.sub y.val) = p := by
  let := grp.isNilpotent
  let : (c.sub z).Normal :=
    Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ hz
  have hv := relIndex_dvd_index_of_normal (c.sub z) (c.sub y.val)
  rw [(grp.isCoatom_iff_index_eq_prime).mp hz] at hv
  have ht := (Nat.dvd_prime hp.out).mp hv
  have hm := (c.meet y.val z).symm.trans (congrArg c.sub y.property.2)
  rw [← hm,inf_relIndex_left]
  exact ht.resolve_left (mt relIndex_eq_one.mp (c.transverse hl hz y))

include hl hz grp in
theorem atom (y : Complement l z ⊤) : Short l y.val := by
  intro i ha hb
  have ht := relIndex_mul_relIndex _ _ _ (c.mono ha) (c.mono hb)
  rw [c.prime hl hz grp y] at ht
  rcases (Nat.dvd_prime hp.out).mp (dvd_of_mul_right_eq _ ht) with eq|eq
  · exact Or.inl (le_antisymm (c.reflect ha le_rfl (relIndex_eq_one.mp eq)) ha)
  · rw [eq] at ht
    have h1 : (c.sub i).relIndex (c.sub y.val) = 1 := by
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rwa [mul_one])
    exact Or.inr (le_antisymm hb (c.reflect (base y) ha (relIndex_eq_one.mp h1)))

omit [Finite P] in
include hl hz in
theorem different (y : Complement l z ⊤) : l ≠ y.val := by
  intro h
  exact c.transverse hl hz y (c.mono (h ▸ hl))

include hl hz grp in
theorem anti (y t : Complement l z ⊤) (h : y.val ≤ t.val) : y = t :=
  Subtype.ext ((c.atom hl hz grp t y.val (base y) h).resolve_left
    (c.different hl hz y).symm)

end Chart
end Flags

end LieVertices

end
end CommutingLifts
