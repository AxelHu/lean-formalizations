module
public import PrefixChoice.TradeEliminate

/-!
# Exact path operators from posterior samples in a difference table
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable [Fintype U] {T : Board U} {s : ℤ} {m : ℕ}

def replies (T : Board U) (s : ℤ) (a : U) : Finset U :=
  univ.filter (fun b => s + jump T (a,b) ∈ T.places)

theorem replies_iff (a b : U) :
    b ∈ replies T s a ↔ s + jump T (a,b) ∈ T.places := by
  simp [replies]

theorem replies_eq (a b : U) :
    b ∈ replies T s a ↔ ∃ t ∈ T.places, T.digit a - s = T.digit b - t := by
  rw [replies_iff]
  change s + (T.digit b - T.digit a) ∈ T.places ↔ _
  constructor
  · exact fun h => ⟨_,h,by omega⟩
  rintro ⟨t,ht,he⟩
  rwa [show s + (T.digit b - T.digit a) = t by omega]

theorem replies_self (hs : s ∈ T.places) (a : U) : a ∈ replies T s a := by
  exact (replies_eq a a).mpr ⟨s,hs,rfl⟩

abbrev Pay (U : Type) (m : ℕ) := U → U → (Fin m → U) → ℚ

/-- A prescribed labelled step, together with independent
observations distinguishing the possible inverse weights. -/
def tester (m : ℕ) (p : Step U) : Pay U m :=
  fun a b c => if a = p.1 then
    (if b = p.2 then (Fintype.card U : ℚ) * correction a c else 0) else 0

def after (T : Board U) (s : ℤ) (a : U) (F : Pay U m) (L : ℤ → ℚ) : ℚ :=
  let D := replies T s a
  (∑ b ∈ D, ∑ c ∈ samples D m, F a b c * L (s + jump T (a,b))) / (#D : ℚ)^(m+1)

def observe (T : Board U) (s : ℤ) (F : Pay U m) (L : ℤ → ℚ) : ℚ :=
  (∑ a, after T s a F L) / Fintype.card U

theorem after_correct (hs : s ∈ T.places) (hm : Fintype.card U ≤ m)
    (p : Step U) (L : ℤ → ℚ) :
    after T s p.1 (tester m p) L =
      if s + jump T p ∈ T.places then (Fintype.card U : ℚ) * L (s + jump T p) else 0 := by
  let D := replies T s p.1
  have hd : p.2 ∈ D ↔ s + jump T p ∈ T.places := replies_iff _ _
  dsimp only [after]
  by_cases hb : p.2 ∈ D
  · rw [sum_eq_single_of_mem _ hb, ite_eq_left (hd.mp hb)]
    · have he := unbiased (replies_self hs p.1) ((card_le_univ _).trans hm)
      change (∑ c ∈ samples D m, correction p.1 c) / (#D : ℚ)^(m+1) = 1 at he
      simp only [tester,ite_true]
      rw [← sum_mul,← mul_sum]
      calc
        _ = (Fintype.card U : ℚ) * L (s + jump T p) *
            ((∑ c ∈ samples D m, correction p.1 c) / (#D : ℚ)^(m+1)) := by
              dsimp only [D]
              rw [mul_right_comm,mul_div_assoc]
        _ = _ := by rw [he,mul_one]
    intro b _ hne
    simp [tester,hne]
  rw [ite_eq_right (mt hd.mpr hb),sum_eq_zero,zero_div]
  intro b h
  have hne : b ≠ p.2 := by rintro rfl; contradiction
  simp [tester,hne]

theorem observe_correct (hs : s ∈ T.places) (hm : Fintype.card U ≤ m)
    (p : Step U) (L : ℤ → ℚ) :
    observe T s (tester m p) L =
      if s + jump T p ∈ T.places then L (s + jump T p) else 0 := by
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty U from ⟨p.1⟩)
  have hne : (Fintype.card U : ℚ) ≠ 0 := by positivity
  unfold observe
  rw [sum_eq_single_of_mem p.1 (mem_univ _),after_correct hs hm]
  · split
    · apply mul_div_cancel_left₀ _ hne
    · exact zero_div _
  intro a _ ha
  simp [after,tester,ha]

end Route

end PrefixChoice.Trade
