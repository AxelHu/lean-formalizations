import TerminalComparison
import ConditionalRenewal

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real

variable {L : Rates} {N n t m k l c : ℕ} {J D A M q G σ β κ η : ℝ}

def amp (A η : ℝ) := 8*A*(1+(2+1/η)^2)

theorem amp_le (hA : 1 ≤ A) (η : ℝ) : A ≤ amp A η := by
  have h0 : 0 ≤ A := zero_le_one.trans hA
  unfold amp
  nlinarith [mul_nonneg h0 (sq_nonneg (2+1/η))]

theorem terminal_simplify (hn : m+t+l ≤ n) (L : Rates) (J D : ℝ) (hq : 0 < q) :
    tailError L (n+1) t m l J D q =
      8 * ((n:ℝ)+1) * ((n:ℝ)+2) * (J^(n+1) * (J^(n+1)*D*L.H^(n+1))) *
        q^(n-m-t-l) := by
  rw [tailError, forceScale, envelope, scale, Nat.cast_add, Nat.cast_one,
    show n+1-m-t = (l+1)+(n-m-t-l) by omega, pow_add]
  field_simp
  ring

theorem terminal_power (hβ : 0 ≤ β) (hp : 0 < q) (hq : q ≤ exp (-32*β))
    (h : n ≤ 8*(n-m-t-l)) :
    q ^ (n-m-t-l) ≤ exp (-4*β*n) := by
  refine (pow_le_pow_left₀ hp.le hq _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have h' : (n:ℝ) ≤ 8*↑(n-m-t-l) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left h' hβ]

theorem terminal_rate (room : Room β G σ κ η) (hn : 8 ≤ n) (hl : (l:ℝ) ≤ κ*n)
    (ht : L.total ≤ exp (η/2)) (hA : 1 ≤ A) (hJ : 1 ≤ J)
    (hz' : J ≤ exp (η/2)) (hd : 0 ≤ D) (hd' : D ≤ A * exp (η*n))
    (hp : 0 < q) (hq : q ≤ exp (-32*β)) :
    tailError L (n+1) (n/4) (n/2) l J D q ≤ amp A η * exp (-β*n) := by
  have h8 : 8*l ≤ n := by
    have ha : 8*(l:ℝ) ≤ (n:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right room.short (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact_mod_cast ha
  have hη := room.radius
  have hβ : 8*η ≤ β := by nlinarith [room.tests, mul_pos room.size room.retain]
  have z0 := zero_le_one.trans hJ
  have a0 := zero_le_one.trans hA
  have hs := L.H_pos
  have h1 := room.norm_growth (show 1 ≤ n by omega) z0 hz'
  have h2 := room.norm_growth (show 1 ≤ n by omega) hs.le (L.H_le.trans ht)
  have h3 := terminal_power (show 0 ≤ β by linarith) hp hq
    (show n ≤ 8*(n-n/2-n/4-l) by omega)
  have h4 : ((n:ℝ)+1)*((n:ℝ)+2) ≤ (1+(2+1/η)^2)*exp (η*n)^2 := by
    refine le_trans ?_ (absorb hη n)
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith
  let E := exp (η*n)
  have h5 : J^(n+1) * (J^(n+1)*D*L.H^(n+1)) ≤ A * E^4 := by
    refine le_trans (b := E * (E * (A*E) * E)) ?_ (le_of_eq (by ring))
    dsimp only [E]
    gcongr
  rw [terminal_simplify (by omega) L J D hp, mul_assoc 8 ((n:ℝ)+1)]
  calc
    _ ≤ 8*((1+(2+1/η)^2)*exp (η*n)^2) * (A*E^4) * exp (-4*β*n) := by
      gcongr
    _ = amp A η * (exp (η*n)^6 * exp (-4*β*n)) := by unfold amp E; ring
    _ ≤ amp A η * exp (-β*n) := by
      refine mul_le_mul_of_nonneg_left ?_ (a0.trans (amp_le hA η))
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      norm_num
      have := mul_le_mul_of_nonneg_right (show 6*η ≤ 3*β by linarith)
        (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      linarith

end Scan

end FlagRecovery.Pressure
