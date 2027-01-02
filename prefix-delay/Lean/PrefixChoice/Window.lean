module
public import PrefixChoice.Pairs

/-!
# The same selected leaves work in every window
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

def lag (m v : ℕ) := 4*(m+2*v)+2

theorem find_window {i n m v : ℕ} {a b c : Finset (Fin n)}
    (h : i + lag m v < 4*n+4)
    (ha : a.card < m) (hb : b.card ≤ v) (hc : c.card ≤ v) :
    ∃ j : Fin n, i ≤ 4*j.val+1 ∧ 4*j.val+4 ≤ i+lag m v ∧
      j ∉ a ∧ j ∉ b ∧ j ∉ c := by
  unfold lag at h ⊢
  let f : Fin (m+2*v) ↪ Fin n :=
    ⟨fun j => ⟨(i+2)/4+j.val,by omega⟩,by
      intro j k he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩
  have ht : (a ∪ b ∪ c).card < (univ.map f).card := by
    rw [card_map,card_univ,Fintype.card_fin]
    have := card_union_le a b
    have := card_union_le (a ∪ b) c
    omega
  obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨e,_,rfl⟩ := mem_map.mp hj
  simp only [mem_union,not_or] at hn
  have hv : (f e).val = (i+2)/4+e.val := rfl
  refine ⟨f e,?_,?_,hn.1.1,hn.1.2,hn.2⟩ <;> rw [hv] <;> omega

variable {X Y B C U V : Type*}
    {n m v p : ℕ} [Fact p.Prime] {source : ℕ → X → U} {target : ℕ → Y → V}
    {w : X → Fin n → Bool → B × C → ℤ} {g : Y → Fin n → Bool → B × C}

theorem Clock.trace (h : Clock source target w g) (u : Finset Y)
    (f : ↥u ↪ X) (s : Fin n → Trial (B × C) p)
    (hf : ∀ i, (faults p (legalPair g) (w (f i))).card < m)
    (hn : ∀ i, ¬ (p : ℤ)^(v+1) ∣ kept (w (f i)) s (g i.val)) :
    ∀ i (y z : ↥u), source (i+lag m v) (f y) = source (i+lag m v) (f z) →
      target i y.val = target i z.val := by
  intro i y z he
  by_cases ht : i+lag m v < 4*n+4
  · obtain ⟨j,hi,hk,ha,hb,hc⟩ := find_window ht (hf y)
      (mark_budget (hn y)) (mark_budget (hn z))
    simp only [faults,marks,mem_filter,mem_univ,true_and] at ha hb hc
    exact h.read i _ j (!(s j).1) hi hk he ha hb hc
  · have hh := f.injective (h.terminal _ _ _ (le_of_not_gt ht) he)
    rw [hh]

end PrefixChoice.Delay
