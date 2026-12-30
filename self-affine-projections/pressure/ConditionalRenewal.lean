import ExponentChoice
import AbsorbPolynomial

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

open Real
variable {Y : Type*} [SeminormedAddCommGroup Y] {T : (Stream C d → R) →+ Y}
  {δ M G σ β κ η : ℝ}

/-- Exponential stability of two adjacent normalized observations.
    The mean-zero cylinder estimate and ordinary terminal estimate
    are the two external analytic inputs. Neither is conditional
    stability for these products. -/
theorem conditional_renewal (hn : 8 ≤ n) (hw : WindowLaw row L w c (n+1))
    (F : ℕ → Stream C d → R) (h : ∀ j, n ≤ j → j ≤ n+1 → EndsAt I (F j) j l D)
    (room : Room β G σ κ η) (hl : (l:ℝ) ≤ κ*n)
    (hC : (Fintype.card C : ℝ) ≤ exp G) (ha : 1/L.a ≤ exp G)
    (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hm : 1 ≤ M) (hJ : 1 ≤ J) (hJ' : J ≤ exp (η/2)) (hz : ‖z‖ ≤ J)
    (hd : D ≤ M * exp (η*n)) (he : 0 ≤ e) (he' : e ≤ M*exp (-β*n))
    (tail : ∀ j, n ≤ j → j ≤ n+1 → TailEstimate row z b (F j) w (n/2) (n/4) j e)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ M*exp (-β*n))
    (test : ∀ j, n ≤ j → j ≤ n+1 →
      Tests (gap row (n/2) T) (symbols d j c) (3*l+retained κ n) δ)
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw row) f) :
    ‖T (observed z I (F (n+1)) w (n+1)) - T (observed z I (F n) w n)‖ ≤
      2 * constant M η * exp (-η*n) := by
  have margins := build_margins room hn hl hC ha hr ht hm hJ hJ'
    (h n le_rfl (by omega)).nonneg hd he' hδ'
  obtain ⟨short, space⟩ := end_short room hl
  have a := adjacent hw margins.normal F h short space (by omega)
    hJ hz he tail hδ test hT
  rw [mul_assoc (2 : ℝ), two_mul]
  exact a.trans (add_le_add (exponential_error room.radius margins le_rfl)
    (exponential_error room.radius margins (by omega)))

end Scan

end FlagRecovery.Pressure
