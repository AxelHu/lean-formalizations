module
public import TriplePrice.MinorEnergy
public import TriplePrice.PathWitness

/-!
# Descent for all thresholds at once

The witness depends on the integral path and its sizes only. A cap on the
amplified contraction pulls back, divided by the common width, for every
integral specialization over every value-preserving extension.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open IsLocalRing Fintype Matrix

universe v u
variable {R : Type u} [CommRing R] [IsDomain R]
variable {m n : Type} [Fintype m] [Fintype n]

theorem Cap.of_positive_sizes {w : Cost R} {c b : ℝ} {M : Matrix m n R}
    (hb : 0 ≤ b)
    (h : ∀ k : Fin (min (card m) (card n)), ∀ (s : Fin (k.val + 1) → m)
        (t : Fin (k.val + 1) → n), (M.submatrix s t).det ≠ 0 →
      ((k.val + 1 : ℕ) : ℝ) * c - w.val (M.submatrix s t).det ≤ b) :
    Cap w M c b := by
  intro ι _ _ s t hd
  have hs : Function.Injective s := by
    intro i j hij
    by_contra hne
    exact hd (det_zero_of_row_eq hne (by ext l; simp [hij]))
  have ht : Function.Injective t := by
    intro i j hij
    by_contra hne
    exact hd (det_zero_of_column_eq hne (fun l => by simp [hij]))
  have hle := le_min (card_le_of_injective s hs) (card_le_of_injective t ht)
  cases hι : card ι with
  | zero =>
    have := card_eq_zero_iff.mp hι
    simpa [w.one] using hb
  | succ j =>
    let k : Fin (min (card m) (card n)) := ⟨j, by rw [hι] at hle; exact hle⟩
    let e : Fin (j + 1) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
    have he : (M.submatrix (s ∘ e) (t ∘ e)).det = (M.submatrix s t).det :=
      det_submatrix_equiv_self e (M.submatrix s t)
    rw [← he]
    exact h k (s ∘ e) (t ∘ e) (he ▸ hd)

variable [ValuationRing R]
variable {σ U A V B : Type} [Finite σ] [DecidableEq U] [DecidableEq A]
variable [Fintype V] [Fintype B] [Fintype U] [Fintype A]
variable [Nonempty V] [Nonempty B] [Nonempty U] [Nonempty A]
variable {d : ℕ}

/-- This statement is uniform even in the cost functions, and not just in c. -/
theorem Chain.all_thresholds (p : Chain R σ U A V B d) :
    let r := min (card (V × B)) (card (U × A))
    let f := width (ResidueField R) (r * (r * d))
    ∃ x : σ → Matrix (Fin f) (Fin f) R, ∀ {S : Type v} [CommRing S] [IsDomain S]
      (w : Cost R) (w' : Cost S) (h : R →+* S)
      (_ : ∀ a, h a ≠ 0 → w'.val (h a) = w.val a)
      (y : σ → S) (c b : ℝ),
      Cap w (p.amplify x) c b → Cap w' (p.contract h y) c (b / f) := by
  let r := min (card (V × B)) (card (U × A))
  let f := width (ResidueField R) (r * (r * d))
  have hf : 0 < f := width_pos _ _
  obtain ⟨x, hx⟩ := Chain.universal.{v, u} p r
  refine ⟨x, ?_⟩
  intro S _ _ w w' h hv y c b hc
  apply Cap.of_positive_sizes (div_nonneg hc.nonneg (Nat.cast_nonneg _))
  intro k s t hd
  obtain ⟨u, v, hu⟩ := hx k
  apply Cost.expanded w w' h hv hd hf (hu h y s t)
  intro hn
  have he := hc (Prod.map u id) (Prod.map v id) hn
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at he
  exact he

end TriplePrice.Descent
