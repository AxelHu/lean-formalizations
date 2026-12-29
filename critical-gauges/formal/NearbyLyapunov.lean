import NearbyRoot

/-! Convert finite expectations to the almost-sure top exponent.
The auxiliary fixed coding is used only to pull back a concentration
lemma valid for **any** cost on binary words. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open MeasureTheory Tree
variable {p : ℝ}

def centeredCost (z : Params) (p : ℝ) (w : Path) :=
  ell z w - expected z p w.length

theorem centered_avg (z : Params) (p : ℝ) (n : ℕ) (u : Path) :
    avg p (centeredCost z p) n u = avg p (ell z) n u - expected z p (u.length+n) := by
  induction n generalizing u with
  | zero => simp [avg,centeredCost]
  | succ n ih =>
    simp only [avg,ih,List.length_append,List.length_singleton,add_assoc,add_comm 1 n]
    ring

theorem centered_tight (z : Params) (p : ℝ) : Tight p (centeredCost z p) := by
  intro n
  rw [centered_avg]
  simp [expected]

theorem Small.single (h : Small z) (u v : Path) (i j : Bool) :
    ell z (u++[i]++v) ≤ ell z (u++[j]++v)+14 := by
  have hi : ell z [i] ≤ 0 := log_nonpos (h.span_pos _).le
    ((h.powers _).2.trans (by norm_num))
  have lo : log (59/100) ≤ ell z [j] := log_le_log (by norm_num)
    (by simpa only [List.length_singleton,pow_one] using (h.powers [j]).1)
  have t := tangent (by norm_num : (0:ℝ) < 59/100) zero_lt_one
  rw [log_one] at t
  linarith only [hi,lo,t,log_three,(h.split (u++[i]) v).2,(h.split (u++[j]) v).1,
    (h.split u [i]).2,(h.split u [j]).1]

theorem Small.change (h : Small z) (a : Range p) (u : Path) (i j : Bool) (n : ℕ) :
    avg p (centeredCost z p) n (u++[i]) ≤ avg p (centeredCost z p) n (u++[j])+14 := by
  have s := avg_mono a.1.le a.lt.le (f := fun v => ell z ((u++[i])++v))
    (g := fun v => ell z ((u++[j])++v)+14) (fun v => h.single u v i j) n []
  rw [avg_translate,← avg_shift,← avg_shift,List.append_nil,List.append_nil] at s
  rw [centered_avg,centered_avg,List.length_append,List.length_append,
    List.length_singleton,List.length_singleton]
  linarith only [s]

theorem Small.tame (h : Small z) (a : Range p) : Tame p (centeredCost z p) := by
  intro n u i
  have m (j : Bool) {b : ℝ} (hb : 0 ≤ b) := mul_le_mul_of_nonneg_left (h.change a u i j n) hb
  simp only [avg,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h.change a u false i n) a.left.le,
      mul_le_mul_of_nonneg_left (h.change a u true i n) a.1.le]
  · linarith only [m false a.left.le,m true a.1.le]

theorem symbol_cost {f : Cost} (a : Range p) (d : Tame p f) (q : Tight p f) :
    ∀ᵐ x ∂binary p a.1 a.lt,
      Tendsto (fun n : ℕ => f (part x n) / n) atTop (𝓝 0) := by
  have e : ∀ᵐ x ∂binary p a.1 a.lt, ∀ w, Reads dust (code attractor x) w →
      Tendsto (fun n : ℕ => f (w n) / n) atTop (𝓝 0) :=
    ae_of_ae_map (code_cont attractor).measurable.aemeasurable (small_rate attractor a d q)
  filter_upwards [e] with x hx using hx (part x) fun n =>
    ⟨part_length x n,code_mem attractor x n⟩

theorem Small.lyapunov (h : Small z) (a : Range p) :
    ∀ᵐ x ∂binary p a.1 a.lt, Tendsto
      (fun n : ℕ => log ‖lin z (part x n)‖ / n) atTop (𝓝 (exponent z p)) := by
  filter_upwards [symbol_cost a (h.tame a) (centered_tight z p)] with x hx
  have t : Tendsto (fun n : ℕ => ell z (part x n) / n) atTop (𝓝 (exponent z p)) := by
    have b := hx.add (h.rate a).1
    rw [zero_add] at b
    exact b.congr fun n => by simp only [centeredCost,part_length,sub_div,sub_add_cancel]
  have r : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have d := t.add r
  rw [add_zero] at d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le t d
  · intro n
    exact div_le_div_of_nonneg_right
      (log_le_log (h.span_pos _) (h.operator _).1) (Nat.cast_nonneg _)
  intro n
  dsimp only
  rw [← add_div,add_comm,ell,← log_mul (by norm_num) (h.span_pos _).ne']
  have b := h.operator (part x n)
  exact div_le_div_of_nonneg_right (log_le_log ((h.span_pos _).trans_le b.1) b.2) (Nat.cast_nonneg _)

theorem Small.critical_iff (h : Small z) (a : Range p) :
    CriticalEntropy (system z) p a.1 a.lt ↔ Balance z p := by
  constructor
  · intro b
    haveI : IsProbabilityMeasure (binary p a.1 a.lt) := by unfold binary; infer_instance
    obtain ⟨x,xu,xv⟩ := (Filter.Eventually.and (h.lyapunov a) b).exists
    exact ⟨a,tendsto_nhds_unique xu xv⟩
  intro b
  have t := h.lyapunov a
  rw [b.2] at t
  exact t

end Critical.Cantor.Near
end
