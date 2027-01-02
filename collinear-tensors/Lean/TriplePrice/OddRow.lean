module
public import TriplePrice.OddVector

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k N : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {z v α μ ρ : I → K} {u u' : ℕ → I → K}

theorem odd_row (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (hk : k < g) (hr : RootData H z g u (B p) (C p))
    (hr' : RootData H (z^p) g u' (A p) (B p)) (hξ : ((z^g)^p)^p = 1)
    (hμ : H.ok μ (if c ≤ B p then -A p else -(((p:ℝ)-1)*B p+c)))
    (hv : v*((z^g)^p-1) = 1) (hα : H.ok α (-m p c))
    {J : Type*} [Fintype J] (D : Layers J) (hD : D.cap ≤ C p)
    (hz : ∀ j < N, H.ok (z^k-z^j) (D.cost j k))
    (hρ : H.ok ρ (-D.total N)) (l i j t' : ℕ)
    (τ : I → K) (hτ : H.ok τ (-(A p-c'))) :
    let η := z^g
    let ξ := η^p
    let L := η^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let V := longVector z p g N l i u u' c ρ α μ v
    let S := ((Z-1)*τ)^j
    let M := charPow η X ^ t'
    ∃ ε : ℝ, 0 < ε ∧ H.Close ε (V (z^k*L) 1*S) (V (z^k*update L η X t) Z*S*M) := by
  intro η ξ L Z V S M
  obtain ⟨ε,hε,hV⟩ := odd_vector H hp he he' h hc hu X U s t hx hU hk hr hr' hξ hμ hv hα
    D hD hz hρ l i
  have ht : 2 ≤ p := by omega
  have h₀ := (levels_pos ht).2.1
  have hc' : c' < B p := by linarith [(h.weak_side hp he he' hc).1]
  have hA : H.ok (ξ-1) (A p) := by
    have h₁ : (z^p)^g=ξ := by unfold ξ η;rw [← pow_mul,Nat.mul_comm,pow_mul]
    rw [← h₁]
    exact hr'.level
  have hZ : H.ok (Z-1) (A p-c') := by
    unfold Z
    rw [← shifted_eq]
    exact H.mul hA (shifted_cost H hu X t h.hc'.le hx hA h.lt'.le)
  have hS : H.ok S 0 := H.power_zero (H.times hZ hτ (by simp)) j
  have hM : H.ok (M-1) (B p-c') := H.near_pow (sub_nonneg.mpr hc'.le)
    (char_cost H hu X h.hc'.le hx hr.level hc'.le) t'
  have hv' := lt_min hε (sub_pos.mpr hc')
  exact ⟨_,hv',((hV.mul_same hS).weaken (min_le_left ..)).change hv'.le
    (H.mono hM (min_le_right ..))⟩

end TriplePrice.Charged
