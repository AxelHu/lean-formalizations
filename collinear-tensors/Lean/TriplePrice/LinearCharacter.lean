module
public import TriplePrice.CharacterLevels

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {η ξ L : I → K}

theorem Ratios.remainder (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c) :
    m p c + C p ≤ B p + (B p-2*c') := by
  have hm : m p c ≤ B p := min_le_right ..
  have hh : m p c ≤ c := min_le_left ..
  have hs := h.weak_side hp he he' hc
  rcases hs.2 with h' | h'
  · linarith [(level_gaps hp).2]
  · linarith [(level_gaps hp).2,(levels_pos (show 2 ≤ p by omega)).2.2]

def update (L η : I → K) (X : I → Fin p) (t : ℕ) :=
  L * (η^t * charPow η X)

/-- Linearization at a translated base point. After correction the estimate
has no dependence on the short charge beyond the two ratio bounds. -/
theorem linear_character (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X : I → Fin p) (t : ℕ)
    (hx : H.ok (digit X) (-c')) (hη : H.ok (η-1) (B p)) (hξ : H.ok (ξ-1) (A p))
    (hL : H.ok (L-1) (m p c)) :
    H.ok (update L η X t-1) (w p c c') ∧
    H.ok (update L η X t - L - (η-1)*shifted ξ X t) (m p c + C p) := by
  have ht : 2 ≤ p := by omega
  have h₁ := (h.weak_side hp he he' hc).1
  have h₂ := (levels_pos ht).2.2
  have h₃ := (level_gaps hp).2
  have hc' : c' ≤ B p := by linarith
  have hξ' : H.ok (ξ-1) (B p) := H.mono hξ (by linarith [(level_gaps hp).1])
  have hw : 0 ≤ w p c c' := le_min (by linarith) h.hc.le
  have hwm : w p c c' ≤ m p c :=
    le_min (min_le_right ..) (min_le_of_left_le (by linarith [h.hc']))
  constructor
  · have hs := shifted_cost H hu X t h.hc'.le hx hη hc'
    apply H.near_one hw (H.mono hL hwm)
    rw [← shifted_eq]
    exact H.times hη hs (min_le_left ..)
  have hδ := H.sub (shifted_error H ht hu X t h.hc'.le hx hη hc')
    (shifted_error H ht hu X t h.hc'.le hx hξ' hc')
  rw [sub_sub_sub_cancel_right] at hδ
  have h₄ := H.times hη hδ (h.remainder hp he he' hc)
  have h₅ := H.times (H.mul hL hη) (shifted_cost H hu X t h.hc'.le hx hη hc')
    (show m p c + C p ≤ m p c + B p + -c' by linarith)
  rw [show update L η X t - L - (η-1)*shifted ξ X t =
    (η-1)*(shifted η X t - shifted ξ X t) + (L-1)*(η-1)*shifted η X t by
      unfold update
      rw [mul_sub (η-1),mul_assoc (L-1),shifted_eq]
      ring]
  exact H.add h₄ h₅

theorem base_cost (hp : 2 ≤ p) (hc : 0 ≤ c) (hca : c ≤ A p)
    (hu : smallUnits H p) (U : I → Fin p) (s : ℕ)
    (hx : H.ok (digit U) (-(A p-c))) (hη : H.ok (η-1) (B p)) (hξ : H.ok (ξ-1) (A p)) :
    H.ok (η^s * charPow ξ U - 1) (m p c) := by
  have hu' := char_cost H hu U (by linarith) hx hξ (by linarith)
  exact H.near_one (le_min hc (levels_pos hp).2.1.le)
    (H.near_pow (le_min hc (levels_pos hp).2.1.le) (H.mono hη (min_le_right ..)) s)
    (H.mono hu' (min_le_of_left_le (by linarith)))

end TriplePrice.Charged
