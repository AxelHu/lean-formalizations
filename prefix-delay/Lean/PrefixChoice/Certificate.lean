module
public import PrefixChoice.Contract

/-!
# A rank-error certificate directly on uncontracted entries

The extra R columns account for the rank of the residual across the
leaf cut. The terminal observation has a free integer column for each
source leaf. All other sites occur in ordered pairs of pairs.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {X Y R J A : Type*} [Fintype X] [Fintype R] [DecidableEq Y]
  [Fintype J] {p v : ℕ} {c D : ℤ}

structure Certificate (D : ℤ) (R : Type*) [Fintype R]
    (w : X → J → Bool → A → ℤ) (g : Y → J → Bool → A) where
  term : Y → X → ℤ
  decoder : X → Y → ℤ
  err : Y → (J → Bool → A) → R → ℤ
  aux : R → Y → ℤ
  entry : ∀ i k u, (∑ x, term i x * strand (w x) u * decoder x k) +
    ∑ r, err i u r * aux r k =
    if i = k ∧ u = g k then D else 0

variable {w : X → J → Bool → A → ℤ} {g : Y → J → Bool → A}
  [DecidableEq J] [Fintype A]

namespace Certificate

noncomputable def input (C : Certificate D R w g) (l : J → Bool → A → Prop)
    (s : J → Trial A p) (i : Y) : X ⊕ R → ℤ :=
  Sum.elim (fun x => C.term i x * (kept (w x) s (g i) * tested l (w x) s))
    (fun r => ∑ z, mass l s z * C.err i (fill s (g i) z) r)

def output (C : Certificate D R w g) : X ⊕ R → Y → ℤ :=
  Sum.elim C.decoder C.aux

variable {l : J → Bool → A → Prop}

theorem diagonal (C : Certificate D R w g) (hl : ∀ i j b, l j b (g i j b))
    (s : J → Trial A p) (i k : Y) :
    (∑ a, C.input l s i a * C.output a k) = if i = k then D else 0 := by
  rw [← project_unit l s D g hl i k,Fintype.sum_sum_type]
  simp only [input,output,Sum.elim_inl,Sum.elim_inr,← C.entry,mul_add,sum_add_distrib]
  congr 1
  · simp_rw [← project_strand,mul_sum,sum_mul]
    rw [sum_comm (s := univ (α := X))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp_rw [sum_mul,mul_sum]
    rw [sum_comm (s := univ (α := R))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem match_all [Fintype Y] [Fact p.Prime]
    (C : Certificate ((p : ℤ)^v * c) R w g)
    (hl : ∀ i j b, l j b (g i j b)) (hc : (c : ZMod p) ≠ 0)
    (s : J → Trial A p) :
    ∃ f : Y ↪ X ⊕ R, ∀ i x, f i = Sum.inl x →
      ¬ (p : ℤ)^(v+1) ∣ kept (w x) s (g i) ∧
      ¬ (p : ℤ)^(v+1) ∣ tested l (w x) s := by
  obtain ⟨f,hf⟩ := precise_injection hc (C.input l s) C.output (C.diagonal hl s)
  refine ⟨f,fun i x hi => ?_⟩
  have h := hf i
  rw [hi,input,Sum.elim_inl] at h
  exact ⟨fun h' => h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h' _) _),
    fun h' => h (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h' _) _)⟩

end Certificate
end PrefixChoice.Delay
