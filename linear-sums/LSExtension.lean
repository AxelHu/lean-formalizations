import LSCosts

/-! Least extension to arbitrary extra rows. No finiteness of the original
family is needed. Costs in the extension are clipped at one. -/
noncomputable section
namespace LinearSums

variable {κ : Type*}

def candidates (R : Set (Row κ)) (d : Row κ → ℝ) (f : κ → ℝ) (w : Row κ) : Set ℝ :=
  {y | ∃ v ∈ R, ∃ e : Witness v w, y = min 1 (d v + cost e f)}

def extension (R : Set (Row κ)) (d : Row κ → ℝ) (f : κ → ℝ) (w : Row κ) : ℝ :=
  sSup (candidates R d f w)

def Rule (R : Set (Row κ)) (d : Row κ → ℝ) (f : κ → ℝ) : Prop :=
  ∀ v ∈ R, ∀ w ∈ R, ∀ e : Witness v w, min 1 (d v + cost e f) ≤ d w

variable {R : Set (Row κ)} {d : Row κ → ℝ} {f : κ → ℝ} {v w : Row κ}

theorem candidates_nonempty (hR : emptyRow κ ∈ R) (d : Row κ → ℝ)
    (f : κ → ℝ) (w : Row κ) :
    (candidates R d f w).Nonempty :=
  ⟨_,emptyRow κ,hR,unused w,rfl⟩

theorem candidates_le_one {x : ℝ} (h : x ∈ candidates R d f w) : x ≤ 1 := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact min_le_left _ _

theorem extension_ge (hv : v ∈ R) (e : Witness v w) (d : Row κ → ℝ) (f : κ → ℝ) :
    min 1 (d v + cost e f) ≤ extension R d f w :=
  le_csSup ⟨1,fun _ hx => candidates_le_one hx⟩ ⟨v,hv,e,rfl⟩

theorem extension_range (hR : emptyRow κ ∈ R) (hd : d (emptyRow κ) = 0)
    (hf : ∀ i, 0 ≤ f i) (w : Row κ) :
    0 ≤ extension R d f w ∧ extension R d f w ≤ 1 := by
  constructor
  · apply le_trans _ (extension_ge hR (unused w) d f)
    rw [hd,zero_add]
    exact le_min zero_le_one (cost_nonneg _ hf)
  · exact csSup_le (candidates_nonempty hR d f w) (fun _ hx => candidates_le_one hx)

theorem agrees (hR : emptyRow κ ∈ R) (hr : Rule R d f)
    (hw : w ∈ R) (hd : d w ≤ 1) : extension R d f w = d w := by
  apply le_antisymm
  · apply csSup_le (candidates_nonempty hR d f w)
    rintro x ⟨v,hv,e,rfl⟩
    exact hr v hv w hw e
  · have h := extension_ge hw (refl w) d f
    rwa [self_cost, add_zero, min_eq_right hd] at h

theorem extension_rule (hR : emptyRow κ ∈ R) (d : Row κ → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Rule Set.univ (extension R d f) f := by
  intro v _ w _ e
  by_cases h₁ : 1 ≤ extension R d f w
  · exact (min_le_left _ _).trans h₁
  · apply le_trans (min_le_right _ _)
    apply (le_sub_iff_add_le).mp
    apply csSup_le (candidates_nonempty hR d f v)
    rintro x ⟨u,hu,g,rfl⟩
    have h := extension_ge hu (compose g e) d f
    have he := (min_le_iff.mp h).resolve_left h₁
    exact (min_le_right _ _).trans (by linarith [cost_comp g e hf])

theorem minimal (hR : emptyRow κ ∈ R)
    {S : Set (Row κ)} {d' : Row κ → ℝ} (hs : R ⊆ S)
    (hd : ∀ x ∈ R, d' x = d x) (hr : Rule S d' f) (hw : w ∈ S) :
    extension R d f w ≤ d' w := by
  apply csSup_le (candidates_nonempty hR d f w)
  rintro x ⟨v,hv,e,rfl⟩
  rw [← hd v hv]
  exact hr v (hs hv) w hw e

end LinearSums
