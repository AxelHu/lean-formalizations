import FlatIncidence.BinEntropy
import Mathlib.Tactic.Ring

/-! Conditioning and the entropy cost of a bounded list on finite experiments. -/

noncomputable section

namespace FlatIncidence

namespace Bin

open Finset

variable {Ω P Z L : Type*} [Fintype Ω] [DecidableEq P] [DecidableEq Z] [DecidableEq L]

def label (w : Ω → ℝ) (p : Ω → P) : ℝ :=
  entropy w fun x => mass w p (p x)

theorem sampled_pos (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (p : Ω → P) (x : Ω) :
    0 < mass w p (p x) :=
  sum_pos (fun _ _ => hw _) ⟨⟨x, rfl⟩, mem_univ _⟩

theorem as_sum (w : Ω → ℝ) (p : Ω → P) (a : P) :
    mass w p a = ∑ x, if p x = a then w x else 0 := by
  unfold mass
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

theorem pair_mass (w : Ω → ℝ) (p : Ω → P) (i : Ω → ℤ) (a : P) (b : ℤ) :
    mass w (fun x => (p x, i x)) (a,b) = cell w p i a b := by
  rw [as_sum]
  unfold cell
  rw [← sum_subtype (univ.filter fun x => p x = a) (by simp)
      (fun x => w x * hit (fun _ : P => b) a (i x)), sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hp : p x = a <;> by_cases hi : i x = b <;> simp [hit, hp, hi]

theorem pair_chain (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (p : Ω → P) (i : Ω → ℤ) :
    label w (fun x => (p x, i x)) = label w p + entropy w (chance w p i) := by
  unfold label entropy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hc := sampled_pos w hw (fun y => (p y, i y)) x
  dsimp only
  rw [pair_mass] at hc ⊢
  unfold chance
  rw [Real.log_div hc.ne' (sampled_pos w hw p x).ne']
  ring

theorem coarsen (w : Ω → ℝ) (hw : ∀ x, 0 < w x)
    (p : Ω → P) (z : Ω → Z) (h : ∀ x y, z x = z y → p x = p y) :
    label w p ≤ label w z := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hw x).le
  apply neg_le_neg
  apply Real.log_le_log (sampled_pos w hw z x)
  dsimp only
  rw [as_sum, as_sum]
  apply sum_le_sum
  intro y _
  by_cases e : z y = z x
  · simp [e, h y x e]
  · simp only [e, if_false]
    split
    · exact (hw y).le
    · exact le_rfl

theorem list_cost [Fintype Z] [Fintype L] [Nonempty L]
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (z : Ω → Z) (l : Ω → L) :
    label w (fun x => (z x, l x)) ≤ label w z + Real.log (Fintype.card L) := by
  let b (x : Ω) := (z x, l x)
  let g (x : Ω) := mass w z (z x) / mass w b (b x)
  have hg (x : Ω) : 0 < g x := div_pos (sampled_pos w hw z x) (sampled_pos w hw b x)
  have bound : ∑ x, w x * g x ≤ Fintype.card L := by
    rw [← Fintype.sum_fiberwise b]
    calc
      _ ≤ ∑ a : Z × L, mass w z a.1 := by
        apply sum_le_sum
        intro a _
        have eq : ∑ x : {x // b x = a}, w x * g x =
            mass w b a * (mass w z a.1 / mass w b a) := by
          rw [show mass w b a * _ = _ from
            (sum_mul (s := univ) (f := fun x : {x // b x = a} => w x)
              (mass w z a.1 / mass w b a))]
          apply sum_congr rfl
          intro x _
          have hx : z x = a.1 := congrArg Prod.fst x.property
          unfold g
          rw [hx, x.property]
        rw [eq]
        by_cases hz : mass w b a = 0
        · rw [hz, zero_mul]
          exact sum_nonneg fun _ _ => (hw _).le
        · exact (mul_div_cancel₀ _ hz).le
      _ = _ := by
        have hz : ∑ u : Z, mass w z u = 1 := (Fintype.sum_fiberwise z w).trans hn
        rw [Fintype.sum_prod_type_right]
        simp [hz]
  have h := tangent w g (fun x => (hw x).le) hn hg
    (show 0 < (Fintype.card L : ℝ) by exact_mod_cast Fintype.card_pos) bound
  have iden : entropy w g = label w z - label w b := by
    unfold label entropy
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold g
    rw [Real.log_div (sampled_pos w hw z x).ne' (sampled_pos w hw b x).ne']
    ring
  rw [iden] at h
  change label w b ≤ _
  linarith

end Bin

end FlatIncidence
