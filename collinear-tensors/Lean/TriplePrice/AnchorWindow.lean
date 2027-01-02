module
public import TriplePrice.AnchorColumns
public import TriplePrice.AnchorMotion

/-!
# Anchor motion for the physical weighted minors

The input for each prefix consists of the usual lower bound on every
nonzero minor and one minor attaining that bound. No nesting, exchange,
differentiability or selected flag is supplied.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Matrix Function

variable {K ι J : Type*} [Field K] [DecidableEq ι] [Fintype ι]

/-- Source coordinates are standard, output weights are b. Repeated columns
are harmless since the nonvanishing test excludes them. -/
def Prefix (w : Value K) (A : Matrix ι J K) (b : ι → ℝ) (k : ℕ) (u : ℝ) : Prop :=
  (∃ (s : Finset ι) (c : ↥s → J), s.card = k ∧ (A.submatrix Subtype.val c).det ≠ 0 ∧
    w.v (A.submatrix Subtype.val c).det - ∑ i ∈ s, b i = u) ∧
  ∀ (s : Finset ι) (c : ↥s → J), s.card = k → (A.submatrix Subtype.val c).det ≠ 0 →
    u ≤ w.v (A.submatrix Subtype.val c).det - ∑ i ∈ s, b i

theorem permute_frame (w : Value K) {C : Type*} (A : Matrix ι C K) (f : ι → C)
    (hf : (frame A f).det ≠ 0) (π : Equiv.Perm ι) :
    (frame A (f ∘ π)).det ≠ 0 ∧ w.v (frame A (f ∘ π)).det = w.v (frame A f).det := by
  have h : (frame A (f ∘ π)).det = ((frame A f).submatrix id π).det := rfl
  rw [h, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp | hp <;> simp [hp, hf, w.neg hf]

theorem Prefix.minimum {w : Value K} {A : Matrix ι J K} {b : ι → ℝ} {k : ℕ} {u : ℝ}
    (h : Prefix w A b k u) :
    Minimum w (augment A) (charge b) mark k (u + ∑ i, b i) := by
  constructor
  · obtain ⟨s, c, hs, hn, hu⟩ := h.1
    refine ⟨complete s c, by rw [complete_det]; exact hn, (complete_level _ _).trans hs, ?_⟩
    unfold score
    rw [complete_det]
    linarith only [hu, complete_charge s c b]
  · intro f hf hk
    obtain ⟨π, s, c, he⟩ := complete_permutation (frame_injective hf)
    obtain ⟨hn, hv⟩ := permute_frame w (augment A) f hf π
    have hl : level mark (f ∘ π) = level mark f := Equiv.sum_comp π (fun i => mark (f i))
    have hc : (∑ i, charge b ((f ∘ π) i)) = ∑ i, charge b (f i) :=
      Equiv.sum_comp π (fun i => charge b (f i))
    rw [he, complete_level, hk] at hl
    rw [he, complete_det] at hn hv
    rw [he] at hc
    unfold score
    linarith only [h.2 s c hl hn, hv, hc, complete_charge s c b]

theorem initial_columns {f : ι → ι ⊕ J} (hf : Injective f) (h : level mark f = 0) :
    ∃ π : Equiv.Perm ι, f ∘ π = Sum.inl := by
  obtain ⟨π, s, c, he⟩ := complete_permutation hf
  have hl : level mark (f ∘ π) = level mark f := Equiv.sum_comp π (fun i => mark (f i))
  rw [he, complete_level, h, card_eq_zero] at hl
  refine ⟨π, ?_⟩
  rw [he]
  subst s
  funext i
  simp [complete]

/-- The conclusion holds for every short step and every solution of the
ordinary weighted-minor formulas at its endpoints. -/
theorem anchor_window [Fintype J] (w : Value K) (A : Matrix ι J K) (b d : ι → ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ t, 0 < t → t ≤ a → ∀ p q : ℕ → ℝ,
      (∀ k ≤ Fintype.card ι, Prefix w A b k (p k)) →
      (∀ k ≤ Fintype.card ι, Prefix w A (line b d t) k (q k)) →
      ∀ φ : ℝ → ℝ, (∑ k ∈ range (Fintype.card ι), φ (inc q k - inc p k)) =
        ∑ i, φ (-t * d i) := by
  obtain ⟨a, ha, ha', hs⟩ := persistence w (augment A) (charge b) (charge d) mark
  refine ⟨a, ha, ha', ?_⟩
  intro t ht ht' p q hp hq φ
  have hline : (charge (J := J) (line b d t)) = line (charge b) (charge d) t := by
    funext u
    cases u <;> simp [charge, line]
  have hz (x : ι ⊕ J) : mark x ≤ 1 := by cases x <;> simp [mark]
  have hd (x : ι ⊕ J) : mark x = 1 → charge d x = 0 := by cases x <;> simp [charge, mark]
  let p' := fun k => p k + ∑ i, b i
  let q' := fun k => q k + ∑ i, line b d t i
  have hp' (k) (hk : k ≤ Fintype.card ι) :
      Minimum w (augment A) (charge b) mark k (p' k) := (hp k hk).minimum
  have hq' (k) (hk : k ≤ Fintype.card ι) :
      Minimum w (augment A) (line (charge b) (charge d) t) mark k (q' k) := by
    rw [← hline]
    exact (hq k hk).minimum
  obtain ⟨f, hf⟩ := (hq' 0 (Nat.zero_le _)).1
  obtain ⟨π, hπ⟩ := initial_columns (frame_injective hf.1) hf.2.1
  have h := spectral_motion hz hd (hs t ht ht') hp' hq' hf φ
  have he : (∑ i, φ (-t * charge d (f i))) = ∑ i, φ (-t * d i) := by
    rw [← Equiv.sum_comp π (fun i => φ (-t * charge d (f i)))]
    exact sum_congr rfl fun i _ => by rw [show f (π i) = Sum.inl i from congrFun hπ i]; rfl
  rw [he] at h
  simpa only [inc, p', q', add_sub_add_right_eq_sub] using h

end TriplePrice.Profile
