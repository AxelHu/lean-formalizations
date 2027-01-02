module
public import TriplePrice.OddRow
public import TriplePrice.ChannelMoments

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}

variable [CharZero K]
variable {e e' g k N : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {z v α μ ρ : I → K} {u u' : ℕ → I → K}

/-- A right linear functional satisfying the unperturbed q-Newton moment
bounds receives integral entries with the same reduction. It need not
be a product functional. X and U need not be independent. -/
theorem odd_channel (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (w₀ : Profile.Value K) (X U : I → Fin p) (s t : ℕ)
    (hG : H = grid (scalarLevel w₀) X U c' (A p-c) h.hc'.le (sub_nonneg.mpr h.lt.le))
    (hu : ∀ j : ℕ, 0 < j → j < p → (scalarLevel w₀).ok (j:K)⁻¹ 0)
    (hk : k < g) (hr : RootData H z g u (B p) (C p))
    (hr' : RootData H (z^p) g u' (A p) (B p)) (hξ : ((z^g)^p)^p = 1)
    (hμ : H.ok μ (if c ≤ B p then -A p else -(((p:ℝ)-1)*B p+c)))
    (hv : v*((z^g)^p-1) = 1) (hα : H.ok α (-m p c))
    {J : Type*} [Fintype J] (D : Layers J) (hD : D.cap ≤ C p)
    (hz : ∀ j < N, H.ok (z^k-z^j) (D.cost j k))
    (hρ : H.ok ρ (-D.total N)) (l i j t' : ℕ)
    (τ : I → K) (hτ : H.ok τ (-(A p-c')))
    (F : (I → K) →ₗ[K] K)
    (hF : ∀ l j : ℕ, l < p → j < p →
      (scalarLevel w₀).ok (F (qfall ((z^g)^p) X l*qfall ((z^g)^p) U j))
        (-(l*c'+j*(A p-c)))) :
    let η := z^g
    let ξ := η^p
    let L := η^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let V := longVector z p g N l i u u' c ρ α μ v
    let S := ((Z-1)*τ)^j
    let M := charPow η X ^ t'
    ∃ ε : ℝ, 0 < ε ∧ (scalarLevel w₀).Close ε (F (V (z^k*L) 1*S))
      (F (V (z^k*update L η X t) Z*S*M)) := by
  intro η ξ L Z V S M
  have hA : H.ok (ξ-1) (A p) := by
    have h₁ : (z^p)^g=ξ := by unfold ξ η;rw [← pow_mul,Nat.mul_comm,pow_mul]
    rw [← h₁]
    exact hr'.level
  have hr₀ := h.hc'.le
  have hs₀ := sub_nonneg.mpr h.lt.le
  subst H
  obtain ⟨d,hd,h₀,h₁,h₂⟩ := odd_row _ hp he he' h hc
    (grid_units _ X U hr₀ hs₀ hu) X U s t (grid_left _ X U hr₀ hs₀) (grid_right _ X U hr₀ hs₀)
    hk hr hr' hξ hμ hv hα D hD hz hρ l i j t' τ hτ
  have test {f : I → K} {δ : ℝ} (hf : (grid (scalarLevel w₀) X U c' (A p-c) hr₀ hs₀).ok f δ) :
      (scalarLevel w₀).ok (F f) δ :=
    from_channel w₀ (by omega) X U hr₀ hs₀ h.lt' (by linarith [h.hc]) hu hA F hF hf
  refine ⟨d,hd,test h₀,test h₁,?_⟩
  rw [← map_sub]
  exact test h₂

end TriplePrice.Charged
