module
public import CommutingLifts.LieVerticesRelativeExtension

/-!
# Mixed panels determine every coefficient, without division
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

variable {g : P → List P → A}

theorem Cut.across_mixed (h : Cut E H) (hg : Rows E H Y g)
    (a : List P) (x : P) (b : List P) (ha : Inside H a) (hx : Side E H x) :
    across E H g (a ++ [x ⊓ H]) x b +
      (∑ z : P, if z ≤ x then across E H g a z ((x ⊓ H) :: b) else 0) = 0 := by
  by_cases hq : finish ⊥ a ≤ x
  · rw [h.across_sum hg _ _ hq (ha.bound bot_le)]
    have hr : Rise E H (finish ⊥ (a ++ [x ⊓ H])) x := ⟨hx,by rw [finish_snoc]⟩
    rw [across,ite_eq_left hr,List.length_append,List.length_singleton,pow_succ,
      mul_neg_one,neg_smul,List.append_assoc]
    exact neg_add_cancel _
  · have hz (l : P) : g l (a ++ (x ⊓ H) :: b) = 0 := by
      by_contra hn
      exact hq ((walk_insert.mp (hg hn).2.walk).2.1.le.trans inf_le_left)
    simp [across,List.append_assoc,hz]

theorem Cut.recovery (h : Cut E H) (hs : Sound E H Y F) (hf : Balanced E H F) :
    F = across E H (front F) := by
  have hg := h.front_rows hs
  funext a
  induction a using List.reverseRecOn with
  | nil =>
    exact (h.front_across hg).symm
  | append_singleton a v ih =>
    funext x b
    by_cases hc : Chart E H Y (a ++ [v]) x b
    · have he := hc.rise.2
      rw [finish_snoc] at he
      subst v
      have ha := (inside_append.mp hc.inside).1
      have hx := hc.rise.1
      have h₁ := hf.mixed a x b ha hx (fun _ h' => hc.interval h')
      have h₂ := h.across_mixed hg a x b ha hx
      rw [ih] at h₁
      exact add_right_cancel (h₁.trans h₂.symm)
    · have h₁ : F (a ++ [v]) x b = 0 :=
        Classical.byContradiction fun hn => hc (hs hn)
      have h₂ : across E H (front F) (a ++ [v]) x b = 0 :=
        Classical.byContradiction fun hn => hc (across_sound hg hn)
      rw [h₁,h₂]

theorem Cut.terminal_sum (h : Cut E H) (hg : Rows E H Y g) (ha : Inside H a) :
    (∑ x : P, across E H g a x []) = (-1 : ℤ)^a.length • ∑ l, g l a := by
  have hq := ha.bound (bot_le : (⊥ : P) ≤ H)
  have he := h.across_sum hg a [] (hq.trans h.le) hq
  have hl (x : P) : (if x ≤ E then across E H g a x [] else 0) = across E H g a x [] := by
    split
    · rfl
    next hx =>
      by_contra hn
      exact hx (across_sound hg (Ne.symm hn)).rise.1.1
  have hr (l : P) : (if l ≤ E then g l a else 0) = g l a := by
    split
    · rfl
    next hx =>
      by_contra hn
      exact hx (hg (Ne.symm hn)).1.1.1
  simpa only [hl,List.append_nil,hr] using he

theorem Cut.augmentation (h : Cut E H) (hs : Sound E H Y F) (hf : Balanced E H F)
    (a : List P) : ∑ l : P, front F l a = 0 := by
  have hg := h.front_rows hs
  by_cases ha : Inside H a
  · have ht := hf.terminal a ha
    rw [h.recovery hs hf,h.terminal_sum hg ha] at ht
    have hm := congrArg (fun v : A => (-1 : ℤ)^a.length • v) ht
    simpa only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] using hm
  · apply sum_eq_zero
    intro l _
    by_contra hn
    have hw := (hg hn).2.walk
    exact ha fun z hz => (hw.bounds hz).2.trans (hw.end_le bot_le)

end
end CommutingLifts.LieVertices.Relative
