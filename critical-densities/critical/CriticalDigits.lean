import CertifiedLog
import NarrowCone

/-! An enclosure of width 9 × 10⁻¹¹, with all sign checks done by
rational arithmetic and the explicit remainder in CertifiedLog. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

def lowerPoint : ℝ := 20764864052/10^11
def upperPoint : ℝ := 20764864061/10^11

def firstRatio (p : ℝ) := (1-p)/(3/5)
def secondRatio (p d : ℝ) := p/d*(4/3)^4

theorem reform {p d : ℝ} (a : Range p) (b : 0 < d) :
    driftBound p d = (1-p)*log (firstRatio p) +
      p*(log (secondRatio p d)-4*log (4/3)) := by
  rw [firstRatio,secondRatio,log_mul (div_pos a.1 b).ne' (by norm_num),
    log_pow,log_div a.left.ne' (by norm_num),log_div a.1.ne' b.ne']
  unfold driftBound ent
  norm_num only [Nat.cast_ofNat]
  ring

set_option maxHeartbeats 900000 in
theorem log_first_low :
    278075273927/10^12 ≤ log (firstRatio lowerPoint) ∧
    log (firstRatio lowerPoint) ≤ 278075273930/10^12 := by
  let y := firstRatio lowerPoint
  apply log_sandwich (x := (y-1)/(y+1)) 7 <;>
    norm_num [Finset.sum_range_succ,y,firstRatio,lowerPoint]

set_option maxHeartbeats 900000 in
theorem log_first_high :
    278075273813/10^12 ≤ log (firstRatio upperPoint) ∧
    log (firstRatio upperPoint) ≤ 278075273816/10^12 := by
  let y := firstRatio upperPoint
  apply log_sandwich (x := (y-1)/(y+1)) 7 <;>
    norm_num [Finset.sum_range_succ,y,firstRatio,upperPoint]

set_option maxHeartbeats 900000 in
theorem log_second_low :
    89641057184/10^12 ≤ log (secondRatio lowerPoint highFactor) ∧
    log (secondRatio lowerPoint highFactor) ≤ 89641057187/10^12 := by
  let y := secondRatio lowerPoint highFactor
  apply log_sandwich (x := (y-1)/(y+1)) 5 <;>
    norm_num [Finset.sum_range_succ,y,secondRatio,lowerPoint,highFactor]

set_option maxHeartbeats 900000 in
theorem log_second_high :
    89641058118/10^12 ≤ log (secondRatio upperPoint lowFactor) ∧
    log (secondRatio upperPoint lowFactor) ≤ 89641058121/10^12 := by
  let y := secondRatio upperPoint lowFactor
  apply log_sandwich (x := (y-1)/(y+1)) 5 <;>
    norm_num [Finset.sum_range_succ,y,secondRatio,upperPoint,lowFactor]

theorem lower_good : Range lowerPoint := by norm_num [Range,lowerPoint]
theorem upper_good : Range upperPoint := by norm_num [Range,upperPoint]

theorem critical_signs :
    0 < driftBound lowerPoint highFactor ∧ driftBound upperPoint lowFactor < 0 := by
  rw [reform lower_good (by norm_num [highFactor] : 0 < highFactor),
    reform upper_good (by norm_num [lowFactor] : 0 < lowFactor)]
  have a := log_first_low.1
  have b := log_second_low.1
  have c := log_first_high.2
  have d := log_second_high.2
  unfold lowerPoint at a b
  unfold upperPoint at c d
  unfold lowerPoint upperPoint
  constructor <;> linarith only [a,b,c,d,log_unit.1,log_unit.2]

theorem digits {p : ℝ} (h : CriticalRate p) :
    20764864052/10^11 < p ∧ p < 20764864061/10^11 := by
  have t := (critical_iff.mp h).test
  constructor
  · by_contra! e
    have m := decreasing h.1 lower_good e (factors.1.trans factors.2)
    exact (not_lt.mpr (m.trans t.1)) critical_signs.1
  · by_contra! e
    have m := decreasing upper_good h.1 e factors.1
    exact (not_lt.mpr (t.2.trans m)) critical_signs.2

end Critical.Cantor.Walk
