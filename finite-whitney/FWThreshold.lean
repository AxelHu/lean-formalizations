import FWExtremal

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {X : Type*} [MetricSpace X] [DecidableEq X]
  {t r u C d : ℝ} {a : X} {A : Set X} {q : ℕ}

/-- Product reading at a larger radius, for at most q simple poles.
On the line this follows from testing the monic polynomials at a + i r. -/
def Reads (A : Set X) (a : X) (q : ℕ) (u r C : ℝ) : Prop :=
  ∀ S : Finset X, (∀ b ∈ S, b ∈ A) → S.card ≤ q →
    ∀ v ≥ u, (∀ z ∈ A, ∏ x ∈ S, dist z x ≤ v) →
      ∏ x ∈ S, max r (dist a x) ≤ C*v

theorem remove_constant {S : Finset X} {v : ℝ}
    (hv : 0 ≤ v) (ht : 0 < t) (hr : t ≤ r) (hc : C*t ≤ r)
    (h₀ : ∏ x ∈ S, dist a x ≤ v)
    (h₁ : ∏ x ∈ S, max r (dist a x) ≤ C*v) :
    ∏ x ∈ S, max t (dist a x) ≤ v := by
  by_cases hfar : ∀ x ∈ S, t ≤ dist a x
  · rw [prod_congr (f := fun x => max t (dist a x)) (g := fun x => dist a x) rfl
      (fun x hx => max_eq_right (hfar x hx))]
    exact h₀
  push Not at hfar
  obtain ⟨b,hb,hb'⟩ := hfar
  let f (s : ℝ) (x : X) := max s (dist a x)
  have hmono : ∏ x ∈ S.erase b, f t x ≤ ∏ x ∈ S.erase b, f r x :=
    prod_le_prod (fun _ _ => le_max_of_le_left ht.le)
      (fun _ _ => max_le_max hr le_rfl)
  have hs : r * ∏ x ∈ S, f t x ≤ t * ∏ x ∈ S, f r x := by
    rw [← prod_erase_mul S (f t) hb,← prod_erase_mul S (f r) hb,
        show f t b = t from max_eq_left hb'.le,
        show f r b = r from max_eq_left (hb'.le.trans hr)]
    convert mul_le_mul_of_nonneg_left hmono (mul_nonneg (ht.le.trans hr) ht.le) using 1 <;> ring
  apply le_of_mul_le_mul_left _ (ht.trans_le hr)
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left h₁ ht.le).trans
  rw [← mul_assoc,mul_comm t]
  exact mul_le_mul_of_nonneg_right hc hv

/-- The same u controls the anchor product from above and all row
products from below. The extra row comparison has constant one. -/
theorem sharp_threshold (hcompact : IsCompact A) (ha : a ∈ A)
    (hu : 0 < u) (hsmall : u < 1) (ht : 0 < t)
    (hr : t ≤ r) (hc : C*t ≤ r)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d)
    (hq : d^q < u) (h : Reads A a q u r C) :
    ∃ S : Finset X, S.Nonempty ∧ (∀ b ∈ S, b ∈ A) ∧ S.card ≤ q ∧
      ∏ b ∈ S, max t (dist a b) ≤ u ∧
      ∀ b ∈ S, max u (∏ x ∈ S.erase b, max t (dist a x)) ≤
        ∏ x ∈ S.erase b, dist b x := by
  obtain ⟨S,hS,hsize,hadd,hrows⟩ := extremal_set hcompact ⟨a,ha⟩ hu hd hq
  refine ⟨S,?_,hS,hsize,?_,?_⟩
  · by_contra! he
    have hval := hadd a ha
    rw [he,prod_empty] at hval
    exact hsmall.not_ge hval
  · exact remove_constant hu.le ht hr hc (hadd a ha) (h S hS hsize u le_rfl hadd)
  · intro b hb
    obtain ⟨hdel,hrep⟩ := hrows b hb
    apply max_le hdel
    exact remove_constant (hu.le.trans hdel) ht hr hc (hrep a ha)
      (h _ (fun x hx => hS x (mem_of_mem_erase hx))
        ((card_le_card (erase_subset b S)).trans hsize) _ hdel hrep)

end FiniteWhitney
