module
public import TriplePrice.NewtonBatches

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


def row (z : R) (g p : ℕ) (u : ℕ → R) (Y μ : R) :=
  newton z (p*g) Y * (∏ i ∈ range (g-1), u (i+1))^p * μ

variable (H : Level R) {z S D μ : R} {g k : ℕ} {β δ t : ℝ}

theorem collapse (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ)
    (n : ℕ) (μ : R) :
    ∃ l : R, row z g n u (z^k*S) μ = newton (z^g) n S * μ * l ∧ H.ok (l-1) (t-δ) := by
  refine ⟨∏ j ∈ range n, tailUnit z g k u S ((z^g)^j), ?_, ?_⟩
  · rw [row,batch_join]
    simp only [batch_eq z S _ hk u,prod_mul_distrib,newton]
    ring
  · exact H.near_prod (by linarith) fun j _ =>
      tail_level H hk u hr hs (H.near_pow (hδ.trans ht') (H.mono hr.level ht) j) ht ht' hδ

theorem collapse_pair (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (hd : H.ok (D-1) t)
    (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ) (n : ℕ)
    {v : ℝ} (hv : 0 ≤ v)
    (h₀ : H.ok (newton (z^g) n S * μ) 0)
    (h₁ : H.ok ((newton (z^g) n D - newton (z^g) n S)*μ) v) :
    let T := row z g n u (z^k*S) μ
    let R' := row z g n u (z^k*D) μ
    H.ok T 0 ∧ H.ok R' 0 ∧ H.ok (R'-T) (min (t-δ) v) := by
  intro T R'
  obtain ⟨l,hT,hl⟩ := collapse H hk u hr hs ht ht' hδ n μ
  obtain ⟨l',hR,hl'⟩ := collapse H hk u hr hd ht ht' hδ n μ
  rw [sub_mul] at h₁
  have ht₀ : 0 ≤ t-δ := by linarith
  have ht₁ := H.near ht₀ hl
  have ht₂ := H.near ht₀ hl'
  have h₂ := H.add (H.mono h₁ hv) h₀
  rw [sub_add_cancel] at h₂
  have h₃ := H.sub hl' hl
  rw [sub_sub_sub_cancel_right] at h₃
  unfold T R'
  rw [hT,hR]
  exact ⟨H.product h₀ ht₁, H.product h₂ ht₂,
    H.near_mul (H.mono h₁ (min_le_right ..)) (H.mono h₃ (min_le_left ..)) h₀ ht₂⟩

end TriplePrice.Charged
