module
public import PrefixChoice.UnitRule

/-!
# Weighted tests of integer product tables
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset
open scoped Classical

variable {R S X I J : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype I] [Fintype J]
  {f : R → I → X → ℤ} {t : I → X} {u v : R → S → ℤ} {d : ℤ}

noncomputable def reading (g : (I → X) → ℤ) (p : I → X → ℤ) :=
  ∑ x : I → X, g x * column p x

omit [Fintype S] in
theorem Table.array (h : Table f t u v d) (g : (I → X) → ℤ) :
    Decode u v (fun r => reading g (f r)) (d * g t) := by
  intro i j
  simp only [reading,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ x : I → X, g x * (∑ r, column (f r) x * u r i * v r j) := by
      simp only [mul_sum,mul_assoc]
    _ = _ := by
      simp_rw [h _ i j]
      by_cases he : i = j <;> simp [he,mul_ite,mul_comm]

theorem Table.array_price (h : Table f t u v d) (hd : ¬2 ∣ d)
    (g : (I → X) → ℤ) (hg : ¬2 ∣ g t) :
    Fintype.card S ≤ (univ.filter fun r => ¬2 ∣ reading g (f r)).card := by
  apply (h.array g).unit_cost
  rw [← parity_zero,Int.cast_mul]
  exact mul_ne_zero (mt (parity_zero _).mp hd) (mt (parity_zero _).mp hg)

/-- Each test reads one of the requested targets. The two terminal
vectors can depend on the target and no restriction is placed on
the entries of the common product rows. The cost is checked row by row. -/
theorem array_bound (f : R → I → X → ℤ) (m : J → ℕ)
    (g : J → (I → X) → ℤ) (w : J → ℕ) (c : ℕ)
    (h : ∀ j, ∃ (t : I → X) (u v : R → Fin (m j) → ℤ) (d : ℤ),
      Table f t u v d ∧ ¬2 ∣ d ∧ ¬2 ∣ g j t)
    (hw : ∀ r, ∑ j, (if ¬2 ∣ reading (g j) (f r) then w j else 0) ≤ c) :
    ∑ j, w j * m j ≤ Fintype.card R * c := by
  calc
    _ ≤ ∑ j, ∑ r, (if ¬2 ∣ reading (g j) (f r) then w j else 0) := by
      apply sum_le_sum
      intro j _
      obtain ⟨t,u,v,d,ht,hd,hg⟩ := h j
      have hs := ht.array_price hd (g j) hg
      rw [Fintype.card_fin] at hs
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ hs
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum fun r _ => hw r).trans_eq (by simp)

end PrefixChoice.Stencil
