module
public import TriplePrice.LinearCharacter

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {ζ η ξ : I → K}

/-- Data at one root level. Generic in the underlying filtered ring. -/
structure RootData {R : Type*} [CommRing R] (H : Level R)
    (z : R) (g : ℕ) (u : ℕ → R) (β δ : ℝ) : Prop where
  odd : Odd g
  base : H.ok z 0
  level : H.ok (z^g-1) β
  factors : ∀ i, 0 < i → i < g → (1-z^i)*u i = 1 ∧ H.ok (u i) (-δ)

theorem RootData.estimate {R : Type*} [CommRing R] {G : Level R}
    {z X : R} {u : ℕ → R} {β δ t : ℝ}
    (h : RootData G z g u β δ) (hk : k < g)
    (hδ : 0 ≤ δ) (hβ : 2*δ ≤ β) (ht : δ ≤ t) (hx : G.ok (X-1) t) :
    G.ok (divided z g u (z^k*X) - (X-1)) (t+gain β δ t) := by
  simpa only [add_sub_cancel] using
    divided_gain G h.odd hk u h.factors h.base h.level hδ hβ ht hx

/-- This is the actual middle Newton factor in the left row. Both
evaluations use the same z and centre k. The correction may itself be
of negative level after scaling. Only the corrected row is integral. -/
theorem middle_row (hp : 3 ≤ p) (he : p+2 ≤ e) (he' : p+2 ≤ e')
    (h : Ratios p e e' c c' a b) (hc : B p/2 < c)
    (hu : smallUnits H p) (X U : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c')) (hU : H.ok (digit U) (-(A p-c)))
    (u : ℕ → I → K) (hk : k < g) (hr : RootData H ζ g u (B p) (C p))
    (hξ : H.ok (ξ-1) (A p)) (v α : I → K)
    (hv : v*(ξ-1) = 1) (hα : H.ok α (-(m p c))) :
    let L := (ζ^g)^s * charPow ξ U
    let Z := ξ^t * charPow ξ X
    let T := divided ζ g u (ζ^k*L) * α
    let R := (divided ζ g u (ζ^k * update L (ζ^g) X t) - (ζ^g-1)*v*(Z-1)) * α
    H.ok T 0 ∧ H.ok R 0 ∧ H.ok (R-T) (C p) := by
  intro L Z T R
  have ht : 2 ≤ p := by omega
  have hL := base_cost H ht h.hc.le h.lt.le hu U s hU hr.level hξ
  obtain ⟨hw,hlin⟩ := linear_character H hp he he' h hc hu X t hx hr.level hξ hL
  have h₀ := (levels_pos ht).2.2
  have hB := (level_gaps hp).2
  have h₂ : 2*C p ≤ B p := by linarith
  have hm : B p/2 ≤ m p c := le_min hc.le (by linarith)
  have h₁ := (h.weak_side hp he he' hc).1
  have h₃ : B p/2 ≤ w p c c' := le_min (by linarith) hc.le
  have hN := hr.estimate hk h₀.le h₂ (by linarith : C p ≤ m p c) hL
  have hN' := hr.estimate hk h₀.le h₂ (by linarith : C p ≤ w p c c') hw
  have hT₀ := H.mono hN (add_le_add le_rfl (gain_half hp hm))
  have hR₀ := H.mono hN' (h.margin hp he he' hc)
  have hT : H.ok T 0 := by
    have heq := H.add (H.mono hT₀ (by linarith : m p c ≤ m p c + C p)) hL
    rw [sub_add_cancel] at heq
    exact H.times heq hα (by linarith)
  have herr : H.ok (R-T) (C p) := by
    have heq : v*(Z-1) = shifted ξ X t := by
      unfold Z
      rw [← shifted_eq,← mul_assoc,hv,one_mul]
    unfold R T L
    rw [← sub_mul,mul_assoc (ζ^g-1) v,heq]
    apply H.times _ hα (show C p ≤ m p c + C p + -(m p c) by linarith)
    convert H.add (H.sub hR₀ hT₀) hlin using 1
    ring
  have hR := H.add (H.mono herr h₀.le) hT
  exact ⟨hT,by simpa using hR,herr⟩

end TriplePrice.Charged
