import BZSwitch

/-! # One finite multiscale estimate from two directional readouts -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
variable {δ x y e : ℝ} {X Y : ι × κ → ℝ} {U : ι → ℝ} {V : κ → ℝ}

/-- One arbitrary block of a finite equal-branching tree.  The grid indexing the
terminal observations need not be the same as the alphabet branching at one step. -/
theorem Tree.two_directions {β : Type} [Fintype β] [Nonempty β] (T : Tree β)
    {c d τ B : ℝ} {D : ι × κ → ℝ} (m : ℕ)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (he : 0 ≤ e) (ht : 0 ≤ τ) (hb : 0 ≤ B)
    (hx : T.start ≤ 1) (hz : T.onLeaves fun z => z ≤ 1)
    (endpoints : ∀ f : ℝ → ℝ, T.readout f = avg fun z => f (X z))
    (ux : ∀ z, X z ≤ U z.1) (vy : ∀ z, Y z ≤ V z.2)
    (u : avg U ≤ T.start + e) (v : avg V ≤ y + e)
    (test : avg (fun z => jump (δ/2) d (D z)) ≤ 2*τ^2 + B) :
    δ^2 * (m * (T.readout (shoulder c) - shoulder c T.start)) ≤
      (m:ℝ) * (2*δ*(gap T.start y X Y + gap T.start d X D)
        + 2*δ*τ*activity T.start y X Y e + δ^2*B) +
      δ^2 * (2*m*T.cost loss +
        (m*cut δ m + 4*(Fintype.card β:ℝ) + 2) * T.cost travel) := by
  have b := mul_le_mul_of_nonneg_left (T.block hc hd m hx hz) (sq_nonneg δ)
  rw [endpoints (jump δ T.start)] at b
  have q := mul_le_mul_of_nonneg_left (panel hd he ht hb ux vy u v test)
    (Nat.cast_nonneg (α := ℝ) m)
  linarith only [q,b]

end BoxRank
