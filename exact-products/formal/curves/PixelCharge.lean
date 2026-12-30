import PixelWindows
import CurveSquare

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! Realize all visits as one measurable event with counting measure
on the input sites. A fixed target and time determine at most one
input. In particular both cost factors in Charge are one. -/

def event (n : ℕ) (P T : Finset Pixel) : Set (↥P × ℝ) :=
  {z | z.2 ∈ accepts n T z.1.val}

theorem event_meas (n : ℕ) (P T : Finset Pixel) : MeasurableSet (event n P T) := by
  have e : event n P T = ⋃ p : ↥P, {p} ×ˢ accepts n T p.val := by
    ext z
    simp [event]
  rw [e]
  exact MeasurableSet.iUnion fun p => (measurableSet_singleton p).prod (accepts_meas n T p.val)

theorem event_length (n : ℕ) (P T : Finset Pixel) :
    length Measure.count (event n P T) = duration n P T := by
  rw [length,integral_count]
  exact Finset.sum_attach P (fun p => clock.real (accepts n T p))

theorem count_sites (P : Finset Pixel) :
    Measure.count.real (univ : Set ↥P) = P.card := by
  have e := Measure.count_apply_finset (Finset.univ : Finset ↥P)
  rw [Finset.coe_univ,Finset.card_univ,Fintype.card_coe] at e
  rw [measureReal_def,e,ENNReal.toReal_natCast]

theorem event_charge (n : ℕ) (P T : Finset Pixel) :
    Charge Measure.count (event n P T) id (fun _ => 1) (view n T) 1 1 := by
  classical
  refine ⟨fun _ => zero_le_one,zero_le_one,?_⟩
  intro s _
  refine ⟨fun q => Finset.univ.filter fun p : ↥P => visit n p.val q.val s, ?_, ?_⟩
  · intro q
    apply Finset.card_le_one.mpr
    intro p a r b
    exact Subtype.ext (unique_input (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  · intro p a
    obtain ⟨_,q,hq,v⟩ := a
    refine ⟨⟨q,hq⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩,?_,?_⟩
    · change Measure.count.real ({p} : Set ↥P) ≤ 1 * 1
      simp [measureReal_def]
    · intro t _ b
      obtain ⟨_,r,hr,w⟩ := b
      exact view_visit v hr w

theorem event_upper {n : ℕ} {T : Finset Pixel} (h : 3 ≤ n) (g : Separated T)
    (P : Finset Pixel) (k : ℕ) (l : 2 ≤ 2^k*(1/units n)) :
    duration n P T ^ 2 ≤ (4+16*k) * (1/units n) * P.card * T.card := by
  have s : 0 < 1/units n := one_div_pos.mpr (units_pos h)
  have r := (event_charge n P T).square Measure.count (event_meas n P T)
    s (by positivity) (view_thin h g) k l
  rw [event_length,count_sites,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,Nat.cast_one] at r
  exact r.trans_eq (by ring)

end FlagRecovery.Curve.Grid
