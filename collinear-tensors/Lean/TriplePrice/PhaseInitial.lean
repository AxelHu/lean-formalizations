module
public import TriplePrice.DigitSeries
public import TriplePrice.RowProducts

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}


open Residue
variable (H : Level (I → K)) {x y : I → K} {r s : ℝ}

theorem sum_close {J : Type*} {t : Finset J} {f g : J → I → K}
    (h : ∀ j ∈ t, H.Close r (f j) (g j)) :
    H.Close r (∑ j ∈ t, f j) (∑ j ∈ t, g j) := by
  unfold Level.Close
  rw [← sum_sub_distrib]
  exact ⟨H.sum fun j hj => (h j hj).1,H.sum fun j hj => (h j hj).2.1,
    H.sum fun j hj => (h j hj).2.2⟩

variable [CharZero K]

theorem exp_close (hu : smallUnits H p) (h : H.Close r x y) :
    H.Close r (E p x) (E p y) :=
  sum_close H fun j hj => (h.pow j).mul_same (coefficient_cost H hu j (mem_range.mp hj))

theorem digit_initial (hu : smallUnits H p) (X : I → Fin p) (hr : 0 ≤ r)
    (hx : H.ok (digit X) (-r)) (hz : H.ok (x-1) r) :
    H.Close r (E p ((x-1)*digit X)) (charPow x X) := by
  rw [digit_series x X, E]
  apply sum_close
  intro j hj
  rw [← mul_assoc ((x-1)^j),mul_pow]
  apply Level.Close.mul_same _ (coefficient_cost H hu j (mem_range.mp hj))
  refine ⟨H.times (H.power hz j) (H.power hx j) (by rw [mul_neg];linarith),
    H.times (H.power hz j) (fall_cost H X hr hx j) (by linarith),?_⟩
  rw [← mul_sub]
  exact H.times (H.power hz j) (falling_error H X hr hx j) (by linarith)

/-- At equality the two digit character agrees with the truncated
exponential up to at least the charge of its outer digit. -/
theorem phase_initial (hp : 2 ≤ p) (hu : smallUnits H p)
    (X Y : I → Fin p) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : H.ok (digit X) (-r)) (hy : H.ok (digit Y) (-s))
    (hz : H.ok (x-1) (r+s)) :
    H.Close r (E p ((x-1)*digit Y*digit X)) (charPow (charPow x Y) X) := by
  have hc : H.ok (charPow x Y-1) r :=
    H.mono (char_cost H hu Y hs hy hz (by linarith)) (by linarith)
  have he := bracket_error H hp hu Y hs hy hz (by linarith)
  have hl : H.Close r ((x-1)*digit Y*digit X) ((charPow x Y-1)*digit X) := by
    refine ⟨H.times (H.mul hz hy) hx (by linarith),H.times hc hx (by linarith),?_⟩
    rw [← sub_mul,← digit_expansion,← mul_sub]
    exact H.times (H.mul hz he) hx (by linarith)
  have h₁ := exp_close H hu hl
  have h₂ := digit_initial H hu X hr hx hc
  exact ⟨h₁.1,h₂.2.1,by simpa only [sub_add_sub_cancel] using H.add h₂.2.2 h₁.2.2⟩

theorem phase_strict (hu : smallUnits H p)
    (X Y : I → Fin p) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : H.ok (digit X) (-r)) (hy : H.ok (digit Y) (-s))
    {d : ℝ} (hd : r+s ≤ d) (hz : H.ok (x-1) d) :
    H.ok (charPow (charPow x Y) X-1) (d-(r+s)) :=
  H.mono (char_cost H hu X hr hx (char_cost H hu Y hs hy hz (by linarith)) (by linarith))
    (by linarith)

omit [CharZero K] in
theorem digit_nilpotent (X : I → Fin p) (hr : 0 ≤ r)
    (hx : H.ok (digit X) (-r)) (hz : H.ok x r) :
    H.ok ((x*digit X)^p) r := by
  have he := falling_error H X hr hx p
  rw [fall_vanish _ le_rfl, zero_sub] at he
  have h₁ := H.neg he
  rw [neg_neg] at h₁
  rw [mul_pow]
  exact H.times (H.power hz p) h₁ (by linarith)

end TriplePrice.Charged
