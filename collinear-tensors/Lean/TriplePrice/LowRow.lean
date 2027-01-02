module
public import TriplePrice.CappedLayers

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


variable (H : Level R) {J : Type*} [Fintype J] {z S D : R} {q : ℝ}
    {k K : ℕ}

/-- The inverse normalizer is tested against the floor sum. Neither
the valuation of the evaluated product nor its change is an input. -/
theorem low_row (L : Layers J) (hz : H.ok z 0)
    (h₀ : ∀ j < K, H.ok (z^k-z^j) (L.cost j k))
    (r : R) (hr : H.ok r (-L.total K))
    (hs : H.ok (S-1) L.cap) (hd : H.ok (D-S) q) (hq : L.cap ≤ q) :
    let T := newton z K (z^k*S)*r
    let R' := newton z K (z^k*D)*r
    H.ok T 0 ∧ H.ok R' 0 ∧ H.ok (R'-T) (q-L.cap) := by
  intro T R'
  have h₁ (j) (hj : j ∈ range K) : H.ok (z^k*S-z^j) (L.cost j k) := by
    have ht := H.times (H.power_zero hz k) hs
      (show L.cost j k ≤ 0+L.cap by simpa using L.top j k)
    rw [mul_sub,mul_one] at ht
    simpa only [sub_add_sub_cancel] using H.add ht (h₀ j (mem_range.mp hj))
  have h₂ (j) (_ : j ∈ range K) :
      H.ok ((z^k*D-z^j)-(z^k*S-z^j)) (L.cost j k+(q-L.cap)) := by
    rw [sub_sub_sub_cancel_right,← mul_sub]
    exact H.times (H.power_zero hz k) hd (by linarith [L.top j k])
  have hT : H.ok T 0 := H.times (H.prod h₁) hr (by linarith [L.lower K k])
  have herr : H.ok (R'-T) (q-L.cap) := by
    unfold R' T
    rw [← sub_mul]
    exact H.times (H.mixed_product (sub_nonneg.mpr hq) h₁ h₂) hr (by linarith [L.lower K k])
  exact ⟨hT,by simpa using H.add (H.mono herr (sub_nonneg.mpr hq)) hT,herr⟩

end TriplePrice.Charged
