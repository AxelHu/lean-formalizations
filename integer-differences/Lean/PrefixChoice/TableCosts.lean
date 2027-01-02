module
public import PrefixChoice.ProductTable

/-!
# Row costs from the full integer array
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {R S X I : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype I]
  {f : R → I → X → ℤ} {t : I → X} {u v : R → S → ℤ} {d : ℤ}

theorem Decode.unit_cost {a : R → ℤ} (h : Decode u v a d) (hd : ¬2 ∣ d) :
    Fintype.card S ≤ (univ.filter fun r => ¬2 ∣ a r).card := by
  let B := univ.filter fun r => ¬2 ∣ a r
  have hh : Decode u v (fun r => 2 * a r) (2*d) := by
    intro i j
    simp only [mul_assoc,← mul_sum]
    by_cases he : i = j <;> simpa [mul_assoc,he] using h i j
  have hb (r : R) (hr : r ∉ B) : 4 ∣ 2 * a r :=
    mul_dvd_mul (dvd_refl 2) (show 2 ∣ a r by simpa [B] using hr)
  have hk := hh.half hd ∅ B (fun r _ => dvd_mul_right _ _) hb
  have hl := (width_le (reduce v (∅ : Finset R))).trans_eq (Fintype.card_coe ∅)
  have hw := (width_le (reduce u B)).trans_eq (Fintype.card_coe B)
  rw [card_empty] at hl
  exact hk.trans ((Nat.add_le_add hl hw).trans_eq (zero_add _))

noncomputable def bill (f w : I → X → ℤ) : ℕ :=
  (if exposed f w then 1 else 0) + (if ¬2 ∣ value f w then 1 else 0) +
    2 * (if ¬alive f ∧ (fails f w).card ≤ 1 then 1 else 0)

theorem Table.unit_price (h : Table f t u v d) (hd : ¬2 ∣ d)
    (w : I → X → ℤ) (hw : column w t = 1) :
    Fintype.card S ≤ (univ.filter fun r => ¬2 ∣ value (f r) w).card := by
  have ha := h.contract w
  rw [hw,mul_one] at ha
  exact ha.unit_cost hd

theorem Table.twice_price [Nonempty I] (h : Table f t u v (2*d)) (hd : ¬2 ∣ d)
    (w : I → X → ℤ) (hw : column w t = 1) :
    2 * Fintype.card S ≤ ∑ r, bill (f r) w := by
  let Q := univ.filter fun r => ¬2 ∣ value (f r) w
  let L := univ.filter fun r => exposed (f r) w
  let Z := univ.filter fun r => ¬alive (f r) ∧ (fails (f r) w).card ≤ 1
  have ha := h.contract w
  rw [hw,mul_one] at ha
  have hL : ∀ r ∈ L, ∃ b e, Decode u v b e ∧ 2 ∣ e ∧ ¬2 ∣ b r ∧ ∀ s ∉ L, 2 ∣ b s := by
    intro r hr
    obtain ⟨i,y,hy⟩ := expose_one.mp (mem_filter.mp hr).2
    refine ⟨_,_,h.contract (Function.update w i y),dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _,hy,?_⟩
    intro s hs
    by_contra hn
    exact hs (mem_filter.mpr ⟨mem_univ _,expose_one.mpr ⟨i,y,hn⟩⟩)
  have hZ (r : R) (hr : r ∉ L ∪ Z) : 4 ∣ value (f r) w := by
    have hfail : 2 ≤ (fails (f r) w).card := by
      by_contra! h₁
      have h₂ := Nat.le_of_lt_succ h₁
      by_cases h₃ : alive (f r)
      · exact hr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₃,h₂⟩))
      exact hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₃,h₂⟩))
    exact dvd_trans (show 4 ∣ (2 : ℤ)^(fails (f r) w).card from pow_dvd_pow 2 hfail)
      (value_fails (f r) w)
  have hk := ha.double_cost hd Q L Z (by simp [Q]) hZ hL
  simpa only [Q,L,Z,bill,card_filter,sum_add_distrib,← mul_sum] using hk

theorem bill_le (f w : I → X → ℤ) : bill f w ≤ 2 := by
  by_cases ha : alive f
  · simp [bill,exposed,ha]
    split_ifs <;> omega
  have he : 2 ∣ value f w := by
    by_contra hn
    exact ha (value_alive hn)
  simp [bill,exposed,ha,he]
  split <;> omega

end PrefixChoice.Stencil
