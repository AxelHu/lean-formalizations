import Surrogate

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Fibre
open Real
variable {ι Ω α : Type*} {s : Finset ι} {p q : ι → ℝ} {C ε : ℝ}

theorem sandwich (hp : Compares s p q C ε) (hq : Compares s q p C ε)
    (hC : 1 ≤ C) (pos : ∀ i ∈ s, 0 ≤ q i)
    {A B : Finset ι} (ha : A ⊆ s) (hb : B ⊆ s)
    (pa : 0 < mass q A) (pb : 0 < mass q B)
    (ea : 2 * ε ≤ mass q A) (eb : 2 * ε ≤ mass q B)
    {m M u L : ℝ}
    (lo : m - u ≤ log (mass q A / mass q s))
    (hi : log (mass q B / mass q s) ≤ m + u)
    (shift : |M - m| ≤ L)
    {z : ℝ} (left : mass p A / mass p s ≤ z)
    (right : z ≤ mass p B / mass p s) :
    0 < z ∧ |log z - M| ≤ u + L + 2 * log (2*C) := by
  obtain ⟨posA, hA⟩ := proxy hp hq hC ha pa ea pos
  have hB := (proxy hp hq hC hb pb eb pos).2
  have hz := posA.trans_le left
  refine ⟨hz, ?_⟩
  have h₁ := log_le_log posA left
  have h₂ := log_le_log hz right
  rw [abs_le] at shift hA hB ⊢
  constructor <;> linarith

/-- Use the *same* likelihood transfer to bound both the loss on an
exceptional collection of centres and the cost of evaluating a ball at
a remaining centre. Letter bounds concern a finite positive proxy. -/
theorem transfer {G : Finset Ω} {d : Finset α}
    {a b : α → Ω → ℝ} {K : Ω → ι → ℝ} {t : ℝ}
    (pos : ∀ x ∈ G, ∀ i, 0 ≤ K x i)
    (pa : ∀ x ∈ G, ∀ j ∈ d, 0 ≤ a j x)
    (pb : ∀ x ∈ G, ∀ j ∈ d, 0 ≤ b j x)
    (ab : ∀ x ∈ G, ∀ j ∈ d, a j x ≤ exp t * b j x)
    (ba : ∀ x ∈ G, ∀ j ∈ d, b j x ≤ exp t * a j x)
    (hp : Tail s p (atom G (prodWeight d a) K) ε)
    (hq : Tail s q (atom G (prodWeight d b) K) ε)
    (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (hC : C = exp (d.card * t))
    {E : Finset ι} (hE : E ⊆ s) {η δ : ℝ} (hη : 0 ≤ η)
    (e : mass q E ≤ η) (hd : 0 < δ) (hz : δ ≤ mass p s)
    {A B : Finset ι} (ha : A ⊆ s) (hb : B ⊆ s)
    (qa : 0 < mass q A) (qb : 0 < mass q B)
    (ea : 2 * ((1+C) * ε) ≤ mass q A)
    (eb : 2 * ((1+C) * ε) ≤ mass q B)
    {m M u L : ℝ}
    (lo : m - u ≤ log (mass q A / mass q s))
    (hi : log (mass q B / mass q s) ≤ m + u)
    (shift : |M - m| ≤ L)
    {z : ℝ} (left : mass p A / mass p s ≤ z)
    (right : z ≤ mass p B / mass p s) :
    mass p E / mass p s ≤ (C * η + (1+C) * ε) / δ ∧
    0 < z ∧ |log z - M| ≤ u + L + 2 * log (2*C) := by
  subst C
  have pq := adjacent_product pos pa ab hp hq
  have qp := adjacent_product pos pb ba hq hp
  refine ⟨bad_set pq (Subset.refl E) hE np (by positivity) (by positivity) e hη hd hz, ?_⟩
  exact sandwich pq qp (Real.one_le_exp (by positivity)) nq ha hb qa qb ea eb lo hi
    shift left right

end Fibre
end FlagRecovery.Records
