module
public import TriplePrice.ChannelAction

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] [CharZero K] {w : Profile.Value K}
    {ξ a y ε u : K} {p i : ℕ} {c d : ℝ}

/-- Reading the coefficient of an actual polynomial row commutes with
reduced multiplication by the linear factor. The error is bounded
uniformly in the channel index, with no strict allocation assumption. -/
theorem reduced_action (hp : p.Prime) (hw : w.v p = 1) (hξ : IsPrimitiveRoot ξ p)
    (hy : (scalarLevel w).ok y 0) (hc : c ≤ A p) (he : (scalarLevel w).ok ε c)
    (hd : d ≤ c) (ha : (scalarLevel w).ok (y-a) d) (hu : u ≠ 0) (hv : w.v u = d)
    (P : K[X]) (h : ∀ j < p, (scalarLevel w).ok (entry ξ y ε P j) 0) (hi : i < p) :
    (scalarLevel w).Close (A p-d)
      (u⁻¹*((y-a)*entry ξ y ε P i + ε*y*prev (entry ξ y ε P) i))
      (entry ξ y ε (P*(X-Polynomial.C a)*Polynomial.C u⁻¹) i) := by
  let H := scalarLevel w
  have h₀ : H.ok (ξ-1) (A p) := by
    intro _
    rw [switch w (hξ.ne_one hp.one_lt).symm]
    simpa using (distance w hp hw (show IsPrimitiveRoot ξ (p^(0+1)) by simpa using hξ)).ge
  have h₁ := H.near_pow (levels_pos hp.two_le).1.le h₀ i
  have h₂ : H.ok u⁻¹ (-d) := by intro _; rw [Roots.inverse w hu,hv]
  have h₃ : H.ok (prev (entry ξ y ε P) i) 0 := by
    cases i with
    | zero => exact H.zero _
    | succ j => exact h j (by omega)
  let x := entry ξ y ε P i
  let y₀ := prev (entry ξ y ε P) i
  have hL : H.ok (u⁻¹*((y-a)*x+ε*y*y₀)) 0 :=
    H.times h₂ (H.add (H.mul ha (h i hi)) (H.times (H.mul he hy) h₃ (by linarith)))
      (by linarith)
  have hD : H.ok (u⁻¹*((y*ξ^i-a)*x+ε*y*y₀) - u⁻¹*((y-a)*x+ε*y*y₀)) (A p-d) := by
    rw [show u⁻¹*((y*ξ^i-a)*x+ε*y*y₀) - u⁻¹*((y-a)*x+ε*y*y₀) =
      u⁻¹*(y*(ξ^i-1)*x) by ring]
    exact H.times h₂ (H.mul (H.mul hy h₁) (h i hi)) (by linarith)
  rw [scaled_action hp hξ _ _ _ _ _ hi]
  refine ⟨hL,?_,hD⟩
  simpa only [sub_add_cancel] using H.add (H.mono hD (by linarith : 0 ≤ A p-d)) hL

end TriplePrice.Charged.Moments
