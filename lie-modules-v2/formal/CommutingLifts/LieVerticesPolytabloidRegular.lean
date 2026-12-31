module

public import CommutingLifts.LieVerticesPolytabloidCommon
public import CommutingLifts.LieVerticesPolytabloidRanks
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A nonzero Gram entry for every regular shape
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Matrix
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) {p : ℕ}

open Function

/-- The orbit of each letter under an equal-width column permutation
embeds into the set of rows of that width. -/
theorem period_lt (h : t.Regular p) (q : t.equalGroup) (x : Letter n) :
    minimalPeriod q.val.val x < p := by
  let m := minimalPeriod q.val.val x
  let y (i : Fin m) := (q ^ i.val).val.val x
  have hy (i : Fin m) : t.len (y i) = t.len x :=
    (t.mem_equalGroup _).mp (q ^ i.val).property x
  have hc (i : Fin m) : t.col (y i) = t.col x := (q ^ i.val).val.property x
  let f : Fin m → {r // t.width r = t.len x} := fun i => ⟨t.row (y i), hy i⟩
  have hi : Function.Injective f := by
    intro i j he
    have he' : y i = y j :=
      t.cell_injective (Prod.ext (congrArg Subtype.val he) ((hc i).trans (hc j).symm))
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod (f := q.val.val) (x := x) i.isLt j.isLt
    simpa only [y, Subgroup.coe_pow, Equiv.Perm.coe_pow] using he'
  have hcard := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hcard
  exact lt_of_le_of_lt hcard (h _ (t.len_pos x))

theorem prime_not_dvd [Fact p.Prime] (h : t.Regular p) :
    ¬ p ∣ Fintype.card t.equalGroup := by
  intro hd
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card p hd
  have hp : p.Prime := Fact.out
  have hpow : q.val.val ^ p = 1 := by
    rw [← hq, ← Subgroup.orderOf_coe q, ← Subgroup.orderOf_coe q.val, pow_orderOf_eq_one]
  have he : q = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    have hx : IsPeriodicPt q.val.val p x := by
      change (⇑q.val.val)^[p] x = x
      rw [← Equiv.Perm.coe_pow, hpow]
      rfl
    have hper := (hp.eq_one_or_self_of_dvd _ hx.minimalPeriod_dvd).resolve_right
      (t.period_lt h q x).ne
    exact minimalPeriod_eq_one_iff_isFixedPt.mp hper
  exact hp.ne_one (hq.symm.trans (orderOf_eq_one_iff.mpr he))

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem regular_nontrivial (h : t.Regular p) : Nontrivial (t.SimpleQuot K) := by
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro he
  have hu : t.orbit K t.reverse ∈ t.radical K := he.symm ▸ Submodule.mem_top
  have hz : t.pair (t.poly K) (t.orbit K t.reverse).val = 0 :=
    (t.mem_radical _).mp hu (t.seed K)
  rw [t.reverse_pair, CharP.cast_eq_zero_iff K p] at hz
  exact t.prime_not_dvd h hz

theorem regular_simple (h : t.Regular p) :
    IsSimpleModule (GroupRing K n) (t.SimpleQuot K) :=
  t.simple_quotient (t.regular_nontrivial K p h)

theorem regular_gram (h : t.Regular p) {I : Type} [Fintype I] {f : I → Sn n}
    (hf : t.Full K f) : 0 < ((t.B K f)ᵀ * t.B K f).rank := by
  let _ := t.finite_quotient K
  rw [t.dimension K hf]
  exact finrank_pos_iff.mpr (t.regular_nontrivial K p h)

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
