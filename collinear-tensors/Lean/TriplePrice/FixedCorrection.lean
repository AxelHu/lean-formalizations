module
public import TriplePrice.TailChange

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable (H : Level R) {z S ξ : R} {g k : ℕ} {β δ t : ℝ}

theorem translated_change (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ)
    (α : R) (hα : H.ok α (-t)) (j : ℕ) :
    let T := divided z g u (z^k*S)*α
    let R' := (divided z g u (z^k*(S*(z^g)^j)) - ((z^g)^j-1))*α
    H.ok T 0 ∧ H.ok R' 0 ∧ H.ok (R'-T) (β-δ) := by
  intro T R'
  have hx := H.near_pow (hδ.trans (ht'.trans ht)) hr.level j
  have hd : H.ok (S*(z^g)^j-S) β := by
    rw [← mul_sub_one]
    exact H.times (H.near (hδ.trans ht') hs) hx (by simp)
  obtain ⟨h₀,h₁⟩ := divided_change H hk u hr hs hd ht ht' hδ
  have hT : H.ok T 0 := H.times h₀ hα (by simp)
  have herr : H.ok (R'-T) (β-δ) := by
    have h₂ := H.mono (H.mul hs hx) (show t+(β-δ) ≤ t+β by linarith)
    unfold R' T
    rw [← sub_mul]
    apply H.times _ hα (show β-δ ≤ t+(β-δ) + -t by linarith)
    convert H.add h₁ h₂ using 1
    ring
  exact ⟨hT,by simpa using H.add (H.mono herr (by linarith : 0 ≤ β-δ)) hT,herr⟩

theorem geometric_change {η : R} (hη : H.ok (η-1) β) (hξ : H.ok (ξ-1) β)
    (hb : 0 ≤ β) (v : R) (hv : v*(ξ-1) = 1) (j : ℕ) :
    H.ok (η^j-1 - (η-1)*v*(ξ^j-1)) (β+β) := by
  have h₀ : H.ok ((∑ i ∈ range j, η^i) - ∑ i ∈ range j, ξ^i) β := by
    rw [← sum_sub_distrib]
    apply H.sum
    intro i _
    simpa only [sub_sub_sub_cancel_right] using
      H.sub (H.near_pow hb hη i) (H.near_pow hb hξ i)
  have heq := H.mul hη h₀
  rw [mul_sub,mul_geom_sum] at heq
  rw [mul_assoc (η-1),← mul_geom_sum ξ,← mul_assoc v,hv,one_mul]
  exact heq

/-- The two-argument estimate works also for powers of two. Here j is
the short character t plus a fixed value of the opposing low digit. -/
theorem fixed_correction (hk : k < g) (u : ℕ → R) (hr : BlockRoots H z g u β δ)
    (hs : H.ok (S-1) t) (ht : t ≤ β) (ht' : δ ≤ t) (hδ : 0 ≤ δ)
    (α : R) (hα : H.ok α (-t)) (j : ℕ)
    (hξ : H.ok (ξ-1) β) (v : R) (hv : v*(ξ-1) = 1) :
    let T := divided z g u (z^k*S)*α
    let R' := (divided z g u (z^k*(S*(z^g)^j)) - (z^g-1)*v*(ξ^j-1))*α
    H.ok T 0 ∧ H.ok R' 0 ∧ H.ok (R'-T) (β-δ) := by
  intro T R'
  obtain ⟨hT,_,herr⟩ := translated_change H hk u hr hs ht ht' hδ α hα j
  have hw := geometric_change H hr.level hξ (by linarith) v hv j
  have h₁ := H.times hw hα (show β-δ ≤ β+β + -t by linarith)
  have hR : H.ok (R'-T) (β-δ) := by
    unfold R' T
    convert H.add herr h₁ using 1
    ring
  have ht₀ : H.ok T 0 := hT
  exact ⟨ht₀,by simpa using H.add (H.mono hR (by linarith : 0 ≤ β-δ)) ht₀,hR⟩

end TriplePrice.Charged
