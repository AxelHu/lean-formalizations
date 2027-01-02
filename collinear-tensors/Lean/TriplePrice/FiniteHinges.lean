module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A finite supporting family of hinges

For comparison against a fixed finite spectrum it is enough to test at
most one threshold per entry. Thresholds and weights depend on that spectrum
and the objective alone. There is no restriction on the competing spectrum.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Descent

open Finset

def hinge (c x : ℝ) := max (c - x) 0

def mix : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (a, c) :: s, x => a * hinge c x + mix s x

/-- Only the positive target values need strictly decreasing support lines. -/
def Supports (g : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < g x → ∃ a : ℝ, 0 < a ∧ ∀ t, g x + a * (x - t) ≤ g t

theorem cut_line {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t) {b c : ℝ} (hb : 0 < b)
    (hline : ∀ t, b * (c - t) ≤ g t) (x : ℝ) :
    0 ≤ g x - b * hinge c x := by
  apply sub_nonneg.mpr
  unfold hinge
  rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
  exact max_le (hline x) (hg x)

/-- Remove the support with smallest absolute slope. A positive remainder
at y has a supporting line whose absolute slope is reduced by b. -/
theorem support_after_cut {g : ℝ → ℝ} {x y b c a : ℝ}
    (hn : ∀ t, 0 ≤ g t - b * hinge c t) (hb : 0 < b)
    (hx : x < c) (he : g x = b * (c - x)) (hba : b ≤ a)
    (ha : ∀ t, g y + a * (y - t) ≤ g t) :
    Supports (fun t => g t - b * hinge c t) y := by
  intro hpos
  change 0 < g y - b * hinge c y at hpos
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (c - y) 0) hb.le
  have h₂ : g y + a * (y - c) ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr hx.le)
    linarith [ha x]
  have hlt : b < a := by
    apply lt_of_le_of_ne hba
    rintro rfl
    unfold hinge at hpos
    linarith
  refine ⟨a - b, sub_pos.mpr hlt, fun t => ?_⟩
  change g y - b * hinge c y + (a - b) * (y - t) ≤ g t - b * hinge c t
  rcases le_total t c with h | h
  · have ht : hinge c t = c - t := max_eq_left (sub_nonneg.mpr h)
    rw [ht]
    unfold hinge
    linarith [ha t]
  · apply le_trans _ (hn t)
    have hm := mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr h)
    unfold hinge
    linarith

variable {ι : Type*}

theorem supporting_mix (y : ι → ℝ) (s : Finset ι) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hs : ∀ i, Supports g (y i)) (hz : ∀ i ∉ s, g (y i) = 0) :
    ∃ L : List (ℝ × ℝ), L.length ≤ s.card ∧ (∀ a ∈ L, 0 < a.1) ∧
      (∀ t, mix L t ≤ g t) ∧ ∀ i, mix L (y i) = g (y i) := by
  classical
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    let A := s.filter fun i => 0 < g (y i)
    by_cases hA : A.Nonempty
    · have existsSlope (i : ι) : ∃ a : ℝ,
          0 < g (y i) → 0 < a ∧ ∀ t, g (y i) + a * (y i - t) ≤ g t := by
        by_cases h : 0 < g (y i)
        · obtain ⟨a, ha⟩ := hs i h
          exact ⟨a, fun _ => ha⟩
        exact ⟨0, fun h' => (h h').elim⟩
      choose a ha using existsSlope
      obtain ⟨i, hi, hmin⟩ := exists_min_image A a hA
      obtain ⟨hi', hpos⟩ := mem_filter.mp hi
      obtain ⟨hb, hline⟩ := ha i hpos
      let c := y i + g (y i) / a i
      have hx : y i < c := lt_add_of_pos_right _ (div_pos hpos hb)
      have he : g (y i) = a i * (c - y i) := by
        unfold c
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hb.ne']
      have hlo (t : ℝ) : a i * (c - t) ≤ g t := by linarith [hline t]
      let g' := fun t => g t - a i * hinge c t
      have hn : ∀ t, 0 ≤ g' t := cut_line hg hb hlo
      have hg' (t : ℝ) : g' t ≤ g t :=
        sub_le_self _ (mul_nonneg hb.le (le_max_right _ _))
      have hs' (j : ι) : Supports g' (y j) := by
        intro h
        have hj := lt_of_lt_of_le h (hg' _)
        have hjs : j ∈ s := by
          by_contra hjs
          exact hj.ne' (hz j hjs)
        exact support_after_cut hn hb hx he (hmin j (mem_filter.mpr ⟨hjs, hj⟩))
          (ha j hj).2 h
      have hz' (j : ι) (hj : j ∉ s.erase i) : g' (y j) = 0 := by
        by_cases e : j = i
        · rw [e]
          change g (y i) - a i * max (c - y i) 0 = 0
          rw [max_eq_left (sub_nonneg.mpr hx.le), he, sub_self]
        have hj' : j ∉ s := fun h => hj (mem_erase.mpr ⟨e, h⟩)
        exact le_antisymm ((hg' _).trans_eq (hz _ hj')) (hn _)
      obtain ⟨L, hl, hp, hu, heq⟩ :=
        ih (s.erase i) (erase_ssubset hi') g' hn hs' hz'
      refine ⟨(a i, c) :: L, ?_, ?_, ?_, ?_⟩
      · rw [List.length_cons]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hl (card_lt_card (erase_ssubset hi')))
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hb
        exact hp t ht
      · intro t
        rw [mix]
        exact le_sub_iff_add_le'.mp (hu t)
      · intro j
        rw [mix, heq]
        exact add_sub_cancel _ _
    · refine ⟨[], by simp, by simp, fun t => hg t, fun i => ?_⟩
      change 0 = g (y i)
      apply le_antisymm (hg _)
      by_contra! hi
      have his : i ∈ s := by
        by_contra h
        exact hi.ne' (hz _ h)
      exact hA ⟨i, mem_filter.mpr ⟨his, hi⟩⟩

end TriplePrice.Descent
