module
public import TriplePrice.NewtonRow

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}

variable {e e' g k : ℕ} {c c' a b : ℝ}
variable (H : Level (I → K)) {ζ η ξ : I → K}

/-- In the branch c ≤ B the high coordinate is evaluated at Y^p.
The new level is (A,B), and the error after normalization is at least B.
This estimate is independent of the length of the high block. -/
theorem power_row (hp : 3 ≤ p) (hc₀ : 0 ≤ c') (hc : c' ≤ B p/2)
    (hu : smallUnits H p) (X : I → Fin p) (s t : ℕ)
    (hx : H.ok (digit X) (-c'))
    (u : ℕ → I → K) (hk : k < g) (hr : RootData H ζ g u (A p) (B p))
    (v : I → K) (hv : H.ok v (-(A p))) :
    let ξ := ζ^g
    let Z := ξ^t * charPow ξ X
    let D := ξ^s
    let T := divided ζ g u (ζ^k*D) * v
    let R := (divided ζ g u (ζ^k*(D*Z)) - (Z-1)) * v
    H.ok T 0 ∧ H.ok R 0 ∧ H.ok (R-T) (B p) := by
  intro ξ Z D T R
  have ht : 2 ≤ p := by omega
  obtain ⟨ha,hb,_⟩ := levels_pos ht
  have h₁ := (level_gaps hp).1
  have hz : H.ok (Z-1) (A p-c') := by
    unfold Z
    rw [← shifted_eq]
    exact H.mul hr.level (shifted_cost H hu X t hc₀ hx hr.level (by linarith))
  have hd : H.ok (D-1) (A p) := H.near_pow ha.le hr.level s
  have hy : H.ok (D*Z-1) (A p-c') :=
    H.near_one (by linarith) (H.mono hd (by linarith)) hz
  have htest {Y : I → K} (hY : H.ok (Y-1) (A p-c')) :
      H.ok (divided ζ g u (ζ^k*Y) - (Y-1)) (A p+B p) := by
    have hraw := hr.estimate hk hb.le (by linarith) (by linarith : B p ≤ A p-c') hY
    have hg : B p + c' ≤ gain (A p) (B p) (A p-c') :=
      le_min (by linarith) (le_min (by linarith) (by linarith))
    exact H.mono hraw (by linarith)
  have hh := htest (H.mono hd (show A p-c' ≤ A p by linarith))
  have hT : H.ok T 0 := by
    have heq := H.add (H.mono hh (le_add_of_nonneg_right hb.le)) hd
    rw [sub_add_cancel] at heq
    exact H.times heq hv (by linarith)
  have herr : H.ok (R-T) (B p) := by
    unfold R T
    rw [← sub_mul]
    apply H.times _ hv (show B p ≤ A p+B p + -(A p) by linarith)
    have hcross := H.times hd hz (show A p+B p ≤ A p+(A p-c') by linarith)
    convert H.add (H.sub (htest hy) hh) hcross using 1
    ring
  have hR := H.add (H.mono herr hb.le) hT
  exact ⟨hT,by simpa using hR,herr⟩

end TriplePrice.Charged
