module
public import PrefixChoice.CornerTests

/-!
# A covering inequality with parity multiplicities
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

def volume (n v : ℕ) := ∑ i ∈ range (v+1), n.choose i

variable {I R : Type} [Fintype I] [Fintype R]

theorem miss_injective (x : I → Bool) : Function.Injective (miss x) := by
  intro y z h
  ext i
  have he : x i ≠ y i ↔ x i ≠ z i := by
    simpa [miss] using (show i ∈ miss x y ↔ i ∈ miss x z from h ▸ Iff.rfl)
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

theorem sphere_volume (x : I → Bool) (v : ℕ) :
    (univ.filter (fun y => (miss x y).card ≤ v)).card ≤ volume (Fintype.card I) v := by
  let A := univ.filter (fun y => (miss x y).card ≤ v)
  let B := (range (v+1)).biUnion fun i => powersetCard i (univ : Finset I)
  have h : A.card ≤ B.card := by
    refine card_le_card_of_injOn (miss x) ?_ (miss_injective x).injOn
    intro y hy
    exact mem_biUnion.mpr ⟨(miss x y).card,mem_range.mpr
      (Nat.lt_succ_of_le (mem_filter.mp hy).2),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  exact h.trans (card_biUnion_le.trans_eq
    (sum_congr rfl fun i _ => by rw [card_powersetCard,card_univ]))

def ticket (v : ℕ) (c : ℤ) (x y : I → Bool) :=
  if 2 ∣ c then (if (miss x y).card ≤ v then 2 else 0) else
    (if (miss x y).card ≤ v+1 then 1 else 0)

theorem ticket_cost (v : ℕ) (c : ℤ) (x : I → Bool) :
    ∑ y, ticket v c x y ≤
      max (volume (Fintype.card I) (v+1)) (2 * volume (Fintype.card I) v) := by
  by_cases h : 2 ∣ c
  · simp only [ticket,ite_eq_left h,← sum_filter,sum_const,smul_eq_mul]
    apply le_max_of_le_right
    simpa [mul_comm] using sphere_volume x v
  simp only [ticket,ite_eq_right h,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact le_max_of_le_left (sphere_volume x (v+1))

variable {c : R → ℤ} {p : R → I → ℤ} {D : ℤ} {v : ℕ}

theorem Correct.two_tickets (h : Correct c p D)
    (hd : 2 ∣ D) (hh : ¬2^(v+2) ∣ D) (y : I → Bool) :
    2 ≤ ∑ r, ticket v (c r) (centre (p r)) y := by
  let f := fun r => ticket v (c r) (centre (p r)) y
  obtain ⟨r,hr,hs⟩ := h.close (v := v+1) hh y
  by_cases he : 2 ∣ c r
  · have hv : f r = 2 := by simp [f,ticket,he,Nat.le_of_lt_succ (hs he)]
    exact hv.symm.trans_le (single_le_sum (f := f) (fun i _ => Nat.zero_le _) (mem_univ _))
  obtain ⟨s,hne,hn,hc⟩ := h.sibling hd he
  have hq : ∑ i ∈ ({s,r} : Finset R), f i = 2 := by simp [f,hne,ticket,he,hn,hc,hr]
  exact hq.symm.trans_le (sum_le_sum_of_subset (subset_univ _))

theorem Correct.even_bound (h : Correct c p D) (hd : 2 ∣ D) (hh : ¬2^(v+2) ∣ D) :
    2 * 2^Fintype.card I ≤ Fintype.card R *
      max (volume (Fintype.card I) (v+1)) (2 * volume (Fintype.card I) v) := by
  have he := sum_le_sum (s := univ) (fun y _ => h.two_tickets hd hh y)
  rw [sum_comm] at he
  have hq := he.trans (sum_le_sum (fun r _ => ticket_cost v (c r) (centre (p r))))
  simpa [mul_comm] using hq

theorem Correct.double_bound [Nonempty I] (h : Correct c p 2) :
    2 * 2^Fintype.card I ≤ Fintype.card R * (Fintype.card I + 1) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos
  have hl : volume (Fintype.card I) 1 = Fintype.card I + 1 := by
    simp [volume,sum_range_succ,add_comm]
  have hz : volume (Fintype.card I) 0 = 1 := by simp [volume]
  have he := h.even_bound (v := 0) (by decide) (by decide)
  rwa [zero_add,hl,hz,max_eq_left (by omega)] at he

end PrefixChoice.Stencil
