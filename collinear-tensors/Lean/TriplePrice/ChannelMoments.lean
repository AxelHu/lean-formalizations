module
public import TriplePrice.GridTransfer
public import TriplePrice.CappedLayers

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}


variable (H : Level (I → K)) {θ : I → K} {r s a : ℝ}

def qfall (θ : I → K) (X : I → Fin p) (i : ℕ) : I → K :=
  ∏ j ∈ range i, (bracket θ X - ∑ l ∈ range j, θ^l)

variable [CharZero K]

theorem qfall_error (hp : 2 ≤ p) (hu : smallUnits H p) (X : I → Fin p)
    (hr : 0 ≤ r) (hx : H.ok (digit X) (-r)) (hθ : H.ok (θ-1) a)
    (ha : r ≤ a) (i : ℕ) :
    H.ok (qfall θ X i - fall X i) (-(i*r)+(a-r)) := by
  have h₁ (j : ℕ) : H.ok ((∑ l ∈ range j, θ^l) - (j : I → K)) a := by
    have hh := H.sum (t := range j) (f := fun l => θ^l-1)
      fun l _ => H.near_pow (hr.trans ha) hθ l
    simpa only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using hh
  have h₂ := bracket_error H hp hu X hr hx hθ ha
  have ht : -(i*r) = ∑ _j ∈ range i, -r := by rw [sum_const,card_range,nsmul_eq_mul,mul_neg]
  unfold qfall fall
  rw [ht]
  refine H.mixed_product (sub_nonneg.mpr ha) (fun j _ =>
    H.sub hx (H.mono (H.natural j) (by linarith))) ?_
  intro j _
  rw [sub_sub_sub_comm]
  exact H.sub (H.mono h₂ (by linarith)) (H.mono (h₁ j) (by linarith))

theorem qpair_error (hp : 2 ≤ p) (hu : smallUnits H p) (X Y : I → Fin p)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : H.ok (digit X) (-r)) (hy : H.ok (digit Y) (-s))
    (hθ : H.ok (θ-1) a) (hr' : r ≤ a) (hs' : s ≤ a) (i j : ℕ) :
    H.ok (qfall θ X i*qfall θ Y j - fall X i * fall Y j)
      (min (a-r) (a-s) - (i*r+j*s)) := by
  have h₁ := qfall_error H hp hu X hr hx hθ hr' i
  have h₂ := qfall_error H hp hu Y hs hy hθ hs' j
  have h₃ := fall_cost H X hr hx i
  have h₄ := fall_cost H Y hs hy j
  have h₅ := H.add (H.mono h₂ (le_add_of_nonneg_right (sub_nonneg.mpr hs'))) h₄
  rw [sub_add_cancel] at h₅
  rw [show qfall θ X i*qfall θ Y j - fall X i * fall Y j =
      (qfall θ X i - fall X i)*qfall θ Y j + fall X i*(qfall θ Y j-fall Y j) by ring]
  exact H.add (H.times h₁ h₅ (by linarith only [min_le_left (a-r) (a-s)]))
    (H.times h₃ h₂ (by linarith only [min_le_right (a-r) (a-s)]))

theorem from_channel (w : Profile.Value K) (hp : 2 ≤ p) (X Y : I → Fin p)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : r < a) (hs' : s < a)
    (hu : ∀ j : ℕ, 0 < j → j < p → (scalarLevel w).ok (j:K)⁻¹ 0)
    (hθ : (grid (scalarLevel w) X Y r s hr hs).ok (θ-1) a)
    (L : (I → K) →ₗ[K] K)
    (hL : ∀ i j : ℕ, i < p → j < p →
      (scalarLevel w).ok (L (qfall θ X i*qfall θ Y j)) (-(i*r+j*s)))
    {f : I → K} {t : ℝ} (hf : (grid (scalarLevel w) X Y r s hr hs).ok f t) :
    (scalarLevel w).ok (L f) t := by
  let v := scalarLevel w
  let G := grid v X Y r s hr hs
  refine test_transfer w L (fun i j => qfall θ X i*qfall θ Y j) ?_ hL hf
  intro i j _ _
  exact ⟨_,lt_min (sub_pos.mpr hr') (sub_pos.mpr hs'),
    qpair_error G hp (grid_units v X Y hr hs hu) X Y hr hs (grid_left v X Y hr hs)
      (grid_right v X Y hr hs) hθ hr'.le hs'.le i j⟩

end TriplePrice.Charged
