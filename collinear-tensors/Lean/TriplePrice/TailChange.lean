module
public import TriplePrice.BatchCollapse

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable (H : Level R) {z S D : R} {g k : ℕ} {β δ t : ℝ}

theorem divided_tail (z S : R) {g k : ℕ} (hk : k < g) (u : ℕ → R) :
    divided z g u (z^k*S) = (S-1)*tailUnit z g k u S 1 := by
  simpa only [batch,one_mul,divided,newton] using batch_eq z S 1 hk u

/-- A stronger two-point bound. Compare two close arguments before
asking how far either unnormalized tail is from 1. No parity assumption. -/
theorem tail_change (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (hsd : H.ok (D-S) β) (ht : t ≤ β) (ht' : δ ≤ t) :
    H.ok (tailUnit z g k u D 1 - tailUnit z g k u S 1) (β-δ) := by
  let f (Y : R) (i : ℕ) := (z^k*Y-1*z^((k+(i+1))%g))*u (i+1)
  let q := range (g-1)
  have hz := H.power_zero hr.base k
  have hi (i : ℕ) (hq : i ∈ q) := hr.factors (i+1) (by omega)
    (by have := mem_range.mp hq; omega)
  have h₀ : H.ok ((1:R)-1) t := by rw [sub_self];exact H.zero _
  have hh : H.ok ((∏ i ∈ q, f D i) - ∏ i ∈ q, f S i) (β-δ) := by
    apply H.prod_diff (by linarith)
    · intro i hq
      unfold f
      rw [← sub_mul,sub_sub_sub_cancel_right,← mul_sub]
      exact H.times (H.mul hz hsd) (hi i hq).2 (by linarith)
    intro i hq
    have he := tail_factor H hk (by have := mem_range.mp hq; omega : i+1 < g)
      hr.base hr.level u (hi i hq) hs h₀ ht
    have hl := H.add (H.mono he (sub_nonneg.mpr ht')) hz
    rw [sub_add_cancel] at hl
    exact hl
  unfold tailUnit
  rw [← mul_sub]
  exact H.times hz hh (by linarith)

theorem divided_change (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (hsd : H.ok (D-S) β) (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ) :
    H.ok (divided z g u (z^k*S)) t ∧
    H.ok (divided z g u (z^k*D) - divided z g u (z^k*S) - (D-S)) (t+(β-δ)) := by
  have h₀ : H.ok ((1:R)-1) t := by rw [sub_self];exact H.zero _
  have hn := tail_level H hk u hr hs h₀ ht ht' hδ
  have hD : H.ok (D-1) t := by
    simpa only [sub_add_sub_cancel] using H.add (H.mono hsd ht) hs
  have hd := tail_change H hk u hr hs hsd ht ht'
  rw [divided_tail _ _ hk,divided_tail _ _ hk]
  refine ⟨H.times hs (H.near (sub_nonneg.mpr ht') hn) (by simp),?_⟩
  have h₁ := H.times hsd hn (show t+(β-δ) ≤ β+(t-δ) by linarith)
  convert H.add (H.mul hD hd) h₁ using 1
  ring

end TriplePrice.Charged
