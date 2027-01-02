import WHPositive
import Mathlib.Combinatorics.SetFamily.LYM

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight

/-- With all other coefficients fixed, the orders in I have
    two possible values b j and b j + 2*p j. -/
def corner {I : Finset ℕ} (b p : ℕ → ℝ) (s : Finset I) (j : ℕ) : ℝ :=
  b j + if j ∈ s.image Subtype.val then 2*p j else 0

lemma corner_mono {I : Finset ℕ} {b p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s t : Finset I} (hst : s ⊆ t) (j : ℕ) :
    corner b p s j ≤ corner b p t j := by
  unfold corner
  by_cases h : j ∈ s.image Subtype.val
  · rw [if_pos h, if_pos (Finset.image_subset_image hst h)]
  rw [if_neg h]
  apply add_le_add_right
  split
  · exact mul_nonneg (by norm_num) (hp j)
  exact le_rfl

lemma corner_jump {I : Finset ℕ} (b p : ℕ → ℝ) {s t : Finset I}
    {i : I} (ht : i ∈ t) (hs : i ∉ s) :
    corner b p t i - corner b p s i = 2*p i := by
  have hn : i.val ∉ s.image Subtype.val := by
    intro he
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp he
    exact hs ((Subtype.ext hij : j = i) ▸ hj)
  rw [corner, corner, if_pos (Finset.mem_image_of_mem Subtype.val ht), if_neg hn]
  ring

variable (w : Weight)

/-- A cylinder of possible initial derivatives, with no restrictions
    on derivatives after m at the origin beyond the common bounds. -/
def RealizesPrefix (b : ℕ → ℝ) (m : ℕ) (T B h : ℝ) : Prop :=
  ∃ G, Tower G T ∧ Bounds w G T B h ∧ ∀ j ≤ m, G j 0 = b j

theorem comparable_prefix {p b : ℕ → ℝ} {T B h : ℝ} {m : ℕ}
    {I : Finset ℕ} {s t : Finset I} {i : I}
    (hB : 0 < B) (hh : 0 < h) (hp : ∀ j, 0 ≤ p j)
    (hi : 0 < i.val) (hm : i.val ≤ m) (hR : w.R m ≤ w.R (i.val-1)/4)
    (hT : w.spanLength h i.val ≤ T)
    (hs : w.RealizesPrefix (corner b p s) m T B h)
    (ht : w.RealizesPrefix (corner b p t) m T B h)
    (hst : s ⊆ t) (hit : i ∈ t) (his : i ∉ s) :
    p i ≤ 3*B * (16*h)^i.val * w.L i := by
  obtain ⟨F,hf,hbf,hzf⟩ := hs
  obtain ⟨G,hg,hbg,hzg⟩ := ht
  have hsub : Icc 0 (w.spanLength h i) ⊆ Icc 0 T := Icc_subset_Icc_right hT
  let D (j : ℕ) (x : ℝ) := G j x - F j x
  have hD : Tower D (w.spanLength h i) :=
    fun j x hx => (hg j x (hsub hx)).sub (hf j x (hsub hx))
  have hd : Bounds w D (w.spanLength h i) (2*B) h := by
    intro j x hx
    exact (abs_difference _ _).trans
      ((add_le_add (hbg j x (hsub hx)) (hbf j x (hsub hx))).trans_eq (by ring))
  have hz (j) (hj : j ≤ m) : (if j = i.val then 2*p i else 0) ≤ D j 0 := by
    unfold D
    rw [hzg j hj,hzf j hj]
    split
    · subst j
      exact (corner_jump b p hit his).ge
    exact sub_nonneg.mpr (corner_mono hp hst j)
  have hx := w.prefix_tower_estimate hi (by positivity) hh hD hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hp i)) hm hR hz
  linarith only [hx]

/-- On any set I of excessive orders the admissible binary choices
    form an antichain. The bound is uniform in the centre and in all
    unobserved high derivatives. -/
theorem allowed_count {p b : ℕ → ℝ} {T B h : ℝ} {m : ℕ} {I : Finset ℕ}
    (hB : 0 < B) (hh : 0 < h) (hp : ∀ j, 0 ≤ p j)
    (hbad : ∀ i ∈ I, 0 < i ∧ i ≤ m ∧ w.R m ≤ w.R (i-1)/4 ∧
      w.spanLength h i ≤ T ∧ 3*B * (16*h)^i * w.L i < p i)
    (A : Finset (Finset I)) (ha : ∀ s ∈ A, w.RealizesPrefix (corner b p s) m T B h) :
    A.card ≤ I.card.choose (I.card / 2) := by
  have hanti : IsAntichain (fun s t : Finset I => s ⊆ t) (A : Set (Finset I)) := by
    intro s hs t ht hne hst
    obtain ⟨i,hit,his⟩ := Finset.not_subset.mp
      (show ¬ t ⊆ s from fun hts => hne (subset_antisymm hst hts))
    obtain ⟨hi,hm,hR,hT,hp'⟩ := hbad i.val i.property
    exact hp'.not_ge (w.comparable_prefix hB hh hp hi hm hR hT
      (ha s hs) (ha t ht) hst hit his)
  simpa only [Fintype.card_coe] using hanti.sperner

end Weight

end MixedWhitney
