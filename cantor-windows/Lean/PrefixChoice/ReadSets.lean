module
public import PrefixChoice.FreeSamples

/-!
# Deletion bounds for finite variable sets
-/

@[expose] public section
noncomputable section
namespace PrefixChoice.Window.Sample
open Finset
open scoped Classical

variable {I V B Ω : Type} [Fintype I] [DecidableEq I] [Fintype V]

def valid (A : B → Finset I) (E : B → Ω → Prop) (S : Finset I) (x : Ω) :=
  ∀ b, A b ⊆ S → ¬ E b x

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem reads_valid {A : B → Finset I} {E : B → (I → V) → Prop}
    (he : ∀ b, reads (E b) (A b)) (S : Finset I) :
    reads (valid A E S) S := by
  intro x y hxy
  constructor
  · exact fun h b hb hx => h b hb ((he b x y (fun i hi => hxy i (hb hi))).mpr hx)
  · exact fun h b hb hx => h b hb ((he b x y (fun i hi => hxy i (hb hi))).mp hx)

omit [Fintype I] in
theorem delete_bound {Z : Finset I → ℝ}
    (hn : ∀ s, 0 ≤ Z s) {S : Finset I}
    (h : ∀ s ⊆ S, ∀ i ∈ s, Z (s.erase i) ≤ 2 * Z s) (T : Finset I) :
    Z (S \ T) ≤ (2:ℝ)^#T * Z S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i t ht ih =>
    have he : S \ insert i t = (S \ t).erase i := by
      ext j
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [he,card_insert_of_notMem ht,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2))
    by_cases hi : i ∈ S \ t
    · exact h _ sdiff_subset i hi
    · rw [erase_eq_of_notMem hi]
      linarith [hn (S \ t)]

variable [Fintype B] {A : B → Finset I} {E : B → Ω → Prop}

omit [Fintype I] in
/-- A failure after restoring i has a witness b incident with i. It is
independent of the constraints wholly outside its support. -/
theorem deletion_union [Fintype Ω] {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (A : B → Finset I) (E : B → Ω → Prop) (S : Finset I) (i : I) :
    chance p (valid A E (S.erase i)) ≤ chance p (valid A E S) +
      ∑ b ∈ univ.filter (fun b => i ∈ A b),
        chance p (fun x => E b x ∧ valid A E ((S.erase i) \ A b) x) := by
  unfold chance
  rw [sum_comm (s := univ.filter (fun b => i ∈ A b)),← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have ha : 0 ≤ (if valid A E S x then p x else 0) := by split <;> simp [hp]
  have hb (b) (_ : b ∈ univ.filter (fun b => i ∈ A b)) :
      0 ≤ @ite ℝ (E b x ∧ valid A E ((S.erase i) \ A b) x) (Classical.propDecidable _) (p x) 0 := by
    split <;> simp [hp]
  split
  next hv =>
    by_cases hc : valid A E S x
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_right (sum_nonneg hb)
    apply le_add_of_nonneg_of_le ha
    unfold valid at hc
    push Not at hc
    obtain ⟨b,hs,he⟩ := hc
    have hi : i ∈ A b := by
      by_contra hn
      exact hv b (subset_erase.mpr ⟨hs,hn⟩) he
    have hu : valid A E ((S.erase i) \ A b) x :=
      fun c hc => hv c (hc.trans sdiff_subset)
    refine le_trans ?_ (single_le_sum hb (mem_filter.mpr ⟨mem_univ b,hi⟩))
    rw [ite_eq_left (And.intro he hu)]
  next => exact add_nonneg ha (sum_nonneg hb)

end PrefixChoice.Window.Sample
