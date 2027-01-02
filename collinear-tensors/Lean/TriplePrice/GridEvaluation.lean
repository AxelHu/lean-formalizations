module
public import TriplePrice.GridAlgebra

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}

variable {v : Level K} {X Y : I → Fin p} {r s h t : ℝ} {f g : I → K}

theorem grid_left (v : Level K) (X Y : I → Fin p) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (grid v X Y r s hr hs).ok (digit X) (-r) := by
  have h₁ : Expansion v X Y r s 0 1 := Expansion.constant v.one
  change Expansion _ _ _ _ _ _ _
  simpa using h₁.times_digit hr

theorem grid_right (v : Level K) (X Y : I → Fin p) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (grid v X Y r s hr hs).ok (digit Y) (-s) := by
  have h₁ : Expansion v X Y r s 0 1 := Expansion.constant v.one
  change Expansion _ _ _ _ _ _ _
  simpa using (h₁.swap.times_digit hs).swap

theorem grid_units (v : Level K) (X Y : I → Fin p) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : ∀ i : ℕ, 0 < i → i < p → v.ok (i : K)⁻¹ 0) :
    smallUnits (grid v X Y r s hr hs) p :=
  fun j hj hj' => Expansion.constant (hu j hj hj')

/-- A loss on all moments passes unchanged to every digit expansion,
irrespective of the number of summands. -/
theorem Expansion.test (hf : Expansion v X Y r s h f)
    (L : (I → K) →ₗ[K] K)
    (hL : ∀ i j : ℕ, i < p → j < p →
      v.ok (L (fall X i*fall Y j)) (t-(i*r+j*s))) :
    v.ok (L f) (h+t) := by
  induction hf with
  | zero => rw [map_zero]; exact v.zero _
  | atom i j hi hj a ha =>
    rw [mul_assoc]
    change v.ok (L (a • (fall X i * fall Y j))) _
    rw [map_smul,smul_eq_mul]
    exact v.times ha (hL i j hi hj) (by linarith)
  | sub _ _ hh hh' =>
    rw [map_sub]
    exact v.sub hh hh'

theorem fall_cost (H : Level (I → K)) (X : I → Fin p)
    (hr : 0 ≤ r) (hx : H.ok (digit X) (-r)) (i : ℕ) : H.ok (fall X i) (-(i*r)) := by
  have he : -(i*r) = ∑ _j ∈ range i, -r := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_neg]
  rw [he]
  exact H.prod fun j _ => H.sub hx (H.mono (H.natural j) (by linarith))

end TriplePrice.Charged
