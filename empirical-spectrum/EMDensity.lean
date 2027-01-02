import EMTree

/-! # Averaging the allowed children over the observation sites -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {α β γ : Type*}

/-- A site may depend on the word. A specified density of successful sites still
implies a branching bound with no factor for the number of sites. -/
theorem crowd (s : Finset α) (I : Finset β) (hit : α → β → Prop) {A M : ℕ}
    (hx : ∀ x ∈ s, A ≤ (I.filter (hit x)).card)
    (hr : ∀ i ∈ I, (s.filter (fun x => hit x i)).card ≤ M) :
    s.card * A ≤ I.card * M := by
  calc
    _ = ∑ _x ∈ s, A := by simp
    _ ≤ ∑ x ∈ s, ∑ i ∈ I, (if hit x i then 1 else 0 : ℕ) := by
      refine sum_le_sum (fun x h => ?_)
      simpa [← sum_filter] using hx x h
    _ = ∑ i ∈ I, ∑ x ∈ s, (if hit x i then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ _i ∈ I, M := by
      refine sum_le_sum (fun i h => ?_)
      simpa [← sum_filter] using hr i h
    _ = _ := by simp

def meets (D : Finset γ) (ok : γ → Prop) : Prop := ∃ z ∈ D, ok z

theorem dictionary (s : Finset α) (D : Finset γ) (ok : α → γ → Prop) {K : ℕ}
    (h : ∀ z ∈ D, (s.filter fun x => ok x z).card ≤ K) :
    (s.filter fun x => meets D (ok x)).card ≤ D.card * K := by
  apply le_trans (b := (D.biUnion fun z => s.filter fun x => ok x z).card) (card_le_card ?_)
  · exact card_biUnion_le.trans (by simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ h)
  · intro x hx
    obtain ⟨hxs,z,hz,hxz⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hxs,hxz⟩⟩

/-- All targets can be different at different sites. -/
theorem many_sites (s : Finset α) (I : Finset β) (D : β → Finset γ)
    (ok : α → β → γ → Prop) {A K M : ℕ}
    (ha : 0 < A)
    (hx : ∀ x ∈ s, A ≤ (I.filter fun i => meets (D i) (ok x i)).card)
    (hr : ∀ i ∈ I, ∀ z ∈ D i, (s.filter (fun x => ok x i z)).card ≤ K)
    (hm : ∀ i ∈ I, I.card * ((D i).card*K) ≤ A*M) (hi : I.Nonempty) :
    s.card ≤ M := by
  obtain ⟨j,hj,hj'⟩ := exists_max_image I (fun i => (D i).card * K) hi
  have hh := crowd s I (fun x i => meets (D i) (ok x i)) (A := A) hx
    (M := (D j).card*K) (fun i h => (dictionary s (D i) (fun x z => ok x i z)
       (hr i h)).trans (hj' i h))
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [mul_comm M]
  exact hh.trans (hm j hj)

end Empirical
