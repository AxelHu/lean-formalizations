module
public import TriplePrice.BatchCollapse
public import TriplePrice.DigitShift

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {ζ η ξ : I → K}

def residual (p : ℕ) (c c' : ℝ) := A p - c - ((p:ℝ)-1)*c'

/-- In the branch c > B the high row is the single Newton polynomial
of length p*g. The normalizer μ is R_g^p / (R_{p*g} ε). -/
theorem high_row (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (u : ℕ → I → K) (hk : k < g) (hr : RootData H ζ g u (B p) (C p))
    (hξ : H.ok ((ζ^g)^p-1) (A p)) (μ : I → K)
    (hμ : H.ok μ (-(((p:ℝ)-1)*B p+c))) :
    let η := ζ^g
    let L := η^s * charPow (η^p) U
    let T := row ζ g p u (ζ^k*L) μ
    let R := row ζ g p u (ζ^k * update L η X t) μ
    let v := min (C p) (residual p c c')
    0 < v ∧ H.ok T 0 ∧ H.ok R 0 ∧ H.ok (R-T) v := by
  intro η L T R v
  have ht : 2 ≤ p := by omega
  obtain ⟨_,hb,hc₀⟩ := levels_pos ht
  have hc₁ : B p/2 < c := by linarith
  have hc₂ := (h.weak_side hp he he' hc₁).2.resolve_right (by linarith [h.hc'])
  have hl : H.ok (L-1) (B p) := by
    have hl' := base_cost H ht h.hc.le h.lt.le hu U s hU hr.level hξ
    rw [m,min_eq_right hc.le] at hl'
    exact hl'
  have hv : 0 < residual p c c' := sub_pos.mpr (h.interpolation hp he he' hc₁)
  have hgap := (level_gaps hp).2
  have hw : 2*C p ≤ w p c c' := le_min (by linarith) (by linarith)
  have h₄ : H.ok (update L η X t - 1) (2*C p) := by
    have hm : H.ok (L-1) (m p c) := H.mono hl (min_le_right ..)
    exact H.mono (linear_character H hp he he' h hc₁ hu X t hx hr.level hξ hm).1 hw
  have hu' : H.ok (charPow (η^p) U-1) c := by
    have hq := char_cost H hu U (sub_nonneg.mpr h.lt.le) hU hξ (by linarith [h.hc])
    exact H.mono hq (by linarith)
  have hj : (((p-1:ℕ):ℝ)) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have heq : p-1+1 = p := by omega
  have hT : H.ok (newton η p L * μ) 0 := by
    have h₁ := base_charge H hb.le hr.level hu' hc.le (p-1)
    have h₂ := shift_charge H hb.le hr.level (H.mono hu' hc.le) (n := p-1)
      (by rw [heq]; exact hξ) s
    rw [heq,hj] at h₁ h₂
    have hh := H.add (H.mono h₂ (add_le_add le_rfl h.lt.le)) h₁
    rw [sub_add_cancel] at hh
    exact H.times hh hμ (by linarith)
  have hR : H.ok ((newton η p (update L η X t) - newton η p L)*μ) (residual p c c') := by
    have hδ := digit_shift H (by omega : 1 ≤ p) hb.le hr.level hl hξ hu X h.hc'.le hx t
    rw [hj] at hδ
    exact H.times hδ hμ (by unfold residual;linarith)
  refine ⟨lt_min hc₀ hv, ?_⟩
  have hs := collapse_pair H hk u (hr.block H) (H.mono hl (by linarith : 2*C p ≤ B p)) h₄
    (by linarith) (by linarith) hc₀.le p hv.le hT hR
  rw [show 2*C p-C p=C p by ring] at hs
  exact hs

end TriplePrice.Charged
