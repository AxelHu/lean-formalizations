module
public import PrefixChoice.TableCosts

/-!
# The exact unit price for scalar evaluations
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {I R : Type} [Fintype I] [Fintype R]

theorem Correct.unit_bound {c : R → ℤ} {p : R → I → ℤ} {D : ℤ}
    (h : Correct c p D) (ho : ¬2 ∣ D) : 2^Fintype.card I ≤ Fintype.card R := by
  have hs : Function.Surjective (fun r => centre (p r)) := by
    intro y
    obtain ⟨r,hr,_⟩ := h.close (v := 0) (by simpa using ho) y
    refine ⟨r,funext fun i => ?_⟩
    by_contra he
    have hm : i ∈ miss (centre (p r)) y := mem_filter.mpr ⟨mem_univ _,he⟩
    exact (not_lt.mpr hr) (card_pos.mpr ⟨i,hm⟩)
  simpa using Fintype.card_le_of_surjective _ hs

theorem unit_rule (I : Type) [Fintype I] : HasRule I 1 (2^Fintype.card I) := by
  refine ⟨I → Bool,inferInstance,fun x => ∏ i, sign (x i),
    fun x i => node 0 (x i),by simp,?_,?_⟩
  · intro x i
    cases hx : x i <;> norm_num [node,hx]
  intro v e
  simp_rw [point_value]
  rw [← Fintype.prod_sum,one_mul]
  exact prod_congr rfl (fun i _ => by simp [radial])

theorem unit_rule_iff (I : Type) [Fintype I] (n : ℕ) :
    (∃ m ≤ n, HasRule I 1 m) ↔ 2^Fintype.card I ≤ n := by
  constructor
  · rintro ⟨m,hm,R,hR,c,p,hc,_,h⟩
    exact (h.unit_bound (by decide)).trans (hc.trans_le hm)
  intro h
  exact ⟨_,h,unit_rule I⟩

end PrefixChoice.Stencil
