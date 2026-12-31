import TopExponent

/-! For every admissible probability, the logarithmic matrix growth
tracks its deterministic finite-level expectation. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real Tree Filter MeasureTheory Topology

def deviation (p : ℝ) (w : Path) := log (size w) - scaleSum p w.length

theorem deviation_avg (p : ℝ) (n : ℕ) (u : Path) :
    avg p (deviation p) n u = avg p (fun w => log (size w)) n u -
      scaleSum p (u.length+n) := by
  induction n generalizing u with
  | zero => simp [avg,deviation]
  | succ n ih =>
    simp only [avg,ih,List.length_append,List.length_singleton,add_assoc,add_comm 1 n]
    ring

theorem deviation_tight (p : ℝ) : Tight p (deviation p) := by
  intro n
  rw [deviation_avg]
  simp [scaleSum]

theorem single_change (u v : Path) (i j : Bool) :
    log (size (u++[i]++v)) ≤ log (size (u++[j]++v))+14 := by
  have up : log (size (u++[i])) ≤ log (size u) :=
    log_le_log (size_pos _) ((size_step u i).2.trans
      (mul_le_of_le_one_right (size_pos u).le (by norm_num)))
  have lo := log_le_log (mul_pos (size_pos _) (by norm_num)) (size_step u j).1
  rw [log_mul (size_pos u).ne' (by norm_num)] at lo
  have t := tangent (by norm_num : (0:ℝ) < 3/5) zero_lt_one
  rw [log_one] at t
  linarith only [up,lo,t,log_three,(log_size (u++[i]) v).2,(log_size (u++[j]) v).1]

variable {p : ℝ} {K : Set Point}

theorem Range.expected_change (a : Range p) (u : Path) (i j : Bool) (n : ℕ) :
    avg p (deviation p) n (u++[i]) ≤ avg p (deviation p) n (u++[j])+14 := by
  have h := avg_mono a.1.le a.lt.le
    (f := fun v => log (size ((u++[i])++v))) (g := fun v => log (size ((u++[j])++v))+14)
    (fun v => single_change u v i j) n []
  rw [avg_translate,← avg_shift p (fun w => log (size w)) n (u++[i]),
    ← avg_shift p (fun w => log (size w)) n (u++[j]),List.append_nil,List.append_nil] at h
  rw [deviation_avg,deviation_avg,List.length_append,List.length_append,
    List.length_singleton,List.length_singleton]
  linarith only [h]

theorem Range.width_tame (a : Range p) : Tame p (deviation p) := by
  intro n u i
  have m (j : Bool) {b : ℝ} (hb : 0 ≤ b) := mul_le_mul_of_nonneg_left (a.expected_change u i j n) hb
  simp only [avg,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (a.expected_change u false i n) a.left.le,
      mul_le_mul_of_nonneg_left (a.expected_change u true i n) a.1.le]
  · linarith only [m false a.left.le,m true a.1.le]

theorem tracks (k : Attractor K) (a : Range p) :
    ∀ᵐ x ∂source k a, ∀ w, Reads K x w →
      Tendsto (fun n : ℕ => log (op (w n)) / n - scaleSum p n / n) atTop (𝓝 0) := by
  filter_upwards [small_rate k a a.width_tame (deviation_tight p)] with x hx
  intro w r
  have l : Tendsto (fun n : ℕ => log (size (w n)) / n - scaleSum p n / n) atTop (𝓝 0) := by
    apply (hx w r).congr
    intro n
    rw [deviation,(r n).1,sub_div]
  have b : Tendsto (fun n : ℕ => log 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u := l.add b
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro n
    exact sub_le_sub (div_le_div_of_nonneg_right
      (compare_logs (w n)).1 (Nat.cast_nonneg n)) le_rfl
  intro n
  have h := div_le_div_of_nonneg_right (compare_logs (w n)).2 (Nat.cast_nonneg n)
  rw [add_div] at h
  dsimp only
  linarith only [h]

theorem rate_of_exponent (k : Attractor K) (a : Range p)
    (t : ∀ᵐ x ∂source k a, ∃ w, Reads K x w ∧ tends (fun v => log (op v)) w (-ent p)) :
    CriticalRate p := by
  obtain ⟨_,⟨w,r,h⟩,g⟩ := (Filter.Eventually.and t (tracks k a)).exists
  unfold tends at h
  have d := h.sub (g w r)
  rw [sub_zero] at d
  exact ⟨a,d.congr fun n => sub_sub_cancel _ _⟩

def PathCritical (K : Set Point) (k : Attractor K) (p : ℝ) :=
  ∃ a : Range p, EqualRates K (source k a) p

theorem path_iff (k : Attractor K) : PathCritical K k p ↔ CriticalRate p := by
  constructor
  · rintro ⟨a,l⟩
    apply rate_of_exponent k a
    unfold EqualRates at l
    filter_upwards [l] with x hx
    obtain ⟨w,r⟩ := hx.1
    exact ⟨w,r,(hx.2 w r).2⟩
  · intro d
    have c := critical_iff.mp d
    exact ⟨c.1,almost_sure k c⟩

theorem unique_path (k : Attractor K) : ∃! p : ℝ, PathCritical K k p := by
  obtain ⟨q,hq,r⟩ := unique_rate
  exact ⟨q,(path_iff k).mpr hq,fun u h => r u ((path_iff k).mp h)⟩

end Critical.Cantor.Walk
