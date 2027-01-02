module
public import TriplePrice.OddTop

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k N : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {z v α μ ρ : I → K} {u u' : ℕ → I → K}

def longVector {R : Type*} [CommRing R] (z : R) (p g N l h : ℕ) (u u' : ℕ → R)
    (c : ℝ) (ρ α μ v Y Z : R) :=
  newton z N Y * ρ *
    ((divided z g u Y - (z^g-1)*v*(Z-1))*α)^l *
    (topFactor z p g u u' c μ Y Z)^h

theorem alternating_low (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (hr : RootData H z g u (B p) (C p))
    (hA : H.ok ((z^g)^p-1) (A p))
    {J : Type*} [Fintype J] (D : Layers J) (hD : D.cap ≤ C p)
    (hz : ∀ j < N, H.ok (z^k-z^j) (D.cost j k))
    (hρ : H.ok ρ (-D.total N)) :
    let η := z^g
    let L := η^s * charPow (η^p) U
    H.Close (w p c c' - C p)
      (newton z N (z^k*L)*ρ) (newton z N (z^k*update L η X t)*ρ) := by
  intro η L
  have ht : 2 ≤ p := by omega
  have hc₁ := (levels_pos ht).2.2
  have hB := (level_gaps hp).2
  have hc₂ := (h.weak_side hp he he' hc).1
  have hw : B p/2 ≤ w p c c' := le_min (by linarith) hc.le
  have hm : B p/2 ≤ m p c := le_min hc.le (by linarith)
  have hl := base_cost H ht h.hc.le h.lt.le hu U s hU hr.level hA
  have hd : H.ok (update L η X t-L) (w p c c') := by
    have hc' : c' ≤ B p := by linarith
    have h₁ := H.mul hr.level (shifted_cost H hu X t h.hc'.le hx hr.level hc')
    rw [shifted_eq] at h₁
    unfold update
    rw [← mul_sub_one]
    exact H.times (H.near (by linarith) hl) h₁ (by rw [zero_add]; exact min_le_left ..)
  exact Level.Close.weaken
    (low_row H D hr.base hz ρ hρ (H.mono hl (by linarith)) hd (by linarith)) (by linarith)

theorem odd_vector (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (hk : k < g) (hr : RootData H z g u (B p) (C p))
    (hr' : RootData H (z^p) g u' (A p) (B p)) (hξ : ((z^g)^p)^p = 1)
    (hμ : H.ok μ (if c ≤ B p then -A p else -(((p:ℝ)-1)*B p+c)))
    (hv : v*((z^g)^p-1) = 1) (hα : H.ok α (-m p c))
    {J : Type*} [Fintype J] (D : Layers J) (hD : D.cap ≤ C p)
    (hz : ∀ j < N, H.ok (z^k-z^j) (D.cost j k))
    (hρ : H.ok ρ (-D.total N)) (l i : ℕ) :
    let η := z^g
    let ξ := η^p
    let L := η^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let V := longVector z p g N l i u u' c ρ α μ v
    ∃ ε : ℝ, 0 < ε ∧ H.Close ε (V (z^k*L) 1) (V (z^k*update L η X t) Z) := by
  intro η ξ L Z V
  have hA : H.ok (ξ-1) (A p) := by
    have h₁ : (z^p)^g=ξ := by unfold ξ η;rw [← pow_mul,Nat.mul_comm,pow_mul]
    rw [← h₁]
    exact hr'.level
  have low := alternating_low H hp he he' h hc hu X U s t hx hU hr hA D hD hz hρ
  have mid := middle_row H hp he he' h hc hu X U s t hx hU u hk hr hA v α hv hα
  obtain ⟨d,hd,hi⟩ := odd_top H hp he he' h hc hu X U s t hx hU hk hr hr' hξ hμ
  have h₀ := (levels_pos (by omega : 2 ≤ p)).2.2
  have hl := (h.weak_side hp he he' hc).1
  have hgap := (level_gaps hp).2
  have hw : C p < w p c c' := lt_min (by linarith) (by linarith)
  let ε := min (w p c c'-C p) (min (C p) d)
  have h₁ : ε ≤ w p c c'-C p := min_le_left ..
  have h₂ : ε ≤ C p := min_le_of_right_le (min_le_left ..)
  have h₃ : ε ≤ d := min_le_of_right_le (min_le_right ..)
  refine ⟨ε,lt_min (sub_pos.mpr hw) (lt_min h₀ hd),?_⟩
  unfold V longVector
  rw [sub_self,mul_zero,sub_zero]
  exact ((low.weaken h₁).mul ((Level.Close.weaken mid h₂).pow l)).mul ((hi.weaken h₃).pow i)

end TriplePrice.Charged
