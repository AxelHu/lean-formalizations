module
public import TriplePrice.FixedHigh
public import TriplePrice.BinaryRatios

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


namespace Level

variable {H : Level R} {a b : ℝ} {P Q P' Q' : R}

/-- The reference and modified row entries are integral and their
difference lies at the indicated level. -/
def Close (H : Level R) (a : ℝ) (P Q : R) :=
  H.ok P 0 ∧ H.ok Q 0 ∧ H.ok (Q-P) a

theorem Close.weaken (h : H.Close a P Q) (h' : b ≤ a) : H.Close b P Q :=
  ⟨h.1,h.2.1,H.mono h.2.2 h'⟩

theorem Close.mul (h : H.Close a P Q) (h' : H.Close a P' Q') :
    H.Close a (P*P') (Q*Q') :=
  ⟨H.product h.1 h'.1,H.product h.2.1 h'.2.1,H.near_mul h.2.2 h'.2.2 h.1 h'.2.1⟩

theorem Close.pow (h : H.Close a P Q) (l : ℕ) : H.Close a (P^l) (Q^l) := by
  induction l with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨H.one,H.one,by rw [sub_self];exact H.zero _⟩
  | succ l ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem Close.mul_same (h : H.Close a P Q) (h₀ : H.ok P' 0) :
    H.Close a (P*P') (Q*P') :=
  h.mul ⟨h₀,h₀,by rw [sub_self];exact H.zero _⟩

theorem Close.change (h : H.Close a P Q) (h₀ : 0 ≤ a)
    {x : R} (hx : H.ok (x-1) a) : H.Close a P (Q*x) := by
  simpa only [mul_one] using h.mul (P' := 1) ⟨H.one,H.near h₀ hx,hx⟩

theorem Close.scale (h : H.Close a P Q) (h₀ : H.ok P' b) :
    H.ok (Q*P' - P*P') (a+b) := by
  rw [← sub_mul]
  exact H.mul h.2.2 h₀

end Level

variable (H : Level R)

/-- The two coefficients of the low bit are read at 0 and by the first
difference. Division by its normalizer may leave only that difference on
the first column. The second column has an extra full bit of charge. -/
theorem bit_columns {q d : ℝ} {T : R} {X S M : Bool → R}
    (h : ∀ i, H.Close d T (X i))
    (hs : ∀ i, H.ok (S i) q) (hm : ∀ i, H.ok (M i-1) d)
    (hq : 0 < q) (hd : q ≤ d) (v : R) (hv : H.ok v (-q)) :
    let E := fun i => X i * M i - T
    let F := fun i => X i * M i * S i - T * S i
    H.ok (E false) d ∧ H.ok ((E true - E false)*v) (d-q) ∧
      H.ok (F false) (d+q) ∧ H.ok ((F true - F false)*v) d := by
  intro E F
  have he (i) := (h i).change (hq.le.trans hd) (hm i)
  have h₁ (i) : H.ok (E i) d := (he i).2.2
  have h₂ (i) : H.ok (F i) (d+q) := (he i).scale (hs i)
  exact ⟨h₁ _,H.mul (H.sub (h₁ true) (h₁ false)) hv,h₂ _,
    H.times (H.sub (h₂ true) (h₂ false)) hv (by linarith)⟩

end TriplePrice.Charged
