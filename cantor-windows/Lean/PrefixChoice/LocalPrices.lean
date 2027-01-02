module
public import PrefixChoice.ReadSets

/-!
# A finite weighted avoidance lemma by deleting one coordinate
-/

@[expose] public section
noncomputable section
namespace PrefixChoice.Window.Sample
open Finset
open scoped Classical

variable {I V B Ω : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable [Fintype B] {A : B → Finset I} {E : B → (I → V) → Prop} {p : I → V → ℝ}

structure Local (p : I → V → ℝ) (A : B → Finset I) (E : B → (I → V) → Prop) : Prop where
  nonneg : ∀ i x, 0 ≤ p i x
  total : ∀ i, ∑ x, p i x = 1
  scope : ∀ b, reads (E b) (A b)
  used : ∀ b, (A b).Nonempty
  budget : ∀ i, ∑ b ∈ univ.filter (fun b => i ∈ A b),
      chance (law p) (E b) * 2 ^ #(A b) ≤ 1/2

def left (p : I → V → ℝ) (A : B → Finset I) (E : B → (I → V) → Prop)
    (S : Finset I) := chance (law p) (valid A E S)

namespace Local
variable (h : Local p A E)
include h

theorem left_nn (S : Finset I) : 0 ≤ left p A E S :=
  chance_nonneg (law_nonneg h.nonneg) _

theorem erase (S : Finset I) (i : I) (hi : i ∈ S) :
    left p A E (S.erase i) ≤ 2 * left p A E S := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    let U := S.erase i
    let J := univ.filter (fun b => i ∈ A b)
    have hsub (T) (ht : T ⊆ U) : T ⊂ S :=
      lt_of_le_of_lt ht (erase_ssubset hi)
    have hf (b) (_ : b ∈ J) :
        chance (law p) (fun x => E b x ∧ valid A E (U \ A b) x) ≤
          (chance (law p) (E b) * 2 ^ #(A b)) * left p A E U := by
      rw [independent h.total (h.scope b) (reads_valid h.scope _)
        (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (chance_nonneg (law_nonneg h.nonneg) _)
      exact delete_bound h.left_nn (fun T ht => ih T (hsub T ht)) (A b)
    have h1 := sum_le_sum hf
    rw [← sum_mul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (h.budget i) (h.left_nn U))
    have h3 : left p A E U ≤ left p A E S + 1/2 * left p A E U :=
      (deletion_union (law_nonneg h.nonneg) A E S i).trans (add_le_add le_rfl h2)
    change left p A E U ≤ 2 * left p A E S
    linarith

theorem bound (S : Finset I) :
    1 ≤ (2:ℝ)^#S * left p A E S := by
  have he := delete_bound h.left_nn (S := S) (fun T _ => h.erase T) S
  rw [sdiff_self] at he
  have h0 (x : I → V) : valid A E ∅ x := by
    intro b hb
    obtain ⟨j,hj⟩ := h.used b
    exact False.elim (notMem_empty _ (hb hj))
  have hh : left p A E ∅ = 1 := by
    unfold left chance
    simpa only [h0,ite_true] using law_total h.total
  exact hh.ge.trans he

theorem avoid : ∃ x, ∀ b, ¬E b x := by
  have hu := h.bound univ
  by_contra! he
  have hx (x : I → V) : ¬valid A E univ x := by
    obtain ⟨b,hb⟩ := he x
    exact fun hv => hv b (subset_univ _) hb
  have hz : left p A E univ = 0 := by
    unfold left chance
    exact sum_eq_zero fun x _ => ite_eq_right (hx x)
  rw [hz,mul_zero] at hu
  norm_num at hu

end Local

end PrefixChoice.Window.Sample
