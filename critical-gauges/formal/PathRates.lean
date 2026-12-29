import LevelTail

/-! From summable estimates to every sufficiently large level of the
address of almost every point. -/

noncomputable section
namespace Critical.Cantor.Walk
open Real Tree Filter MeasureTheory Topology

variable {K : Set Point} {p ε : ℝ} {f : Cost}

def Reads (K : Set Point) (x : Point) (w : ℕ → Path) :=
  ∀ n, (w n).length = n ∧ x ∈ cyl K (w n)

theorem has_address (k : Attractor K) {x : Point} (hx : x ∈ K) :
    ∃ w, Reads K x w := by
  have a (n : ℕ) : ∃ u : Path, u.length = n ∧ x ∈ cyl K u := by
    induction n with
    | zero => exact ⟨[],rfl,by simpa using hx⟩
    | succ n ih =>
      obtain ⟨u,e,h⟩ := ih
      rw [Tree.split k] at h
      rcases h with h|h
      · exact ⟨u++[false],by simp [e],h⟩
      · exact ⟨u++[true],by simp [e],h⟩
  exact ⟨fun n => (a n).choose,fun n => (a n).choose_spec⟩

theorem small_level (k : Attractor K) (h : Range p) (d : Tame p f) (q : Tight p f)
    (e : 0 < ε) : ∀ᵐ x ∂source k h, ∀ᶠ n : ℕ in atTop,
      ∀ w : Path, w.length = n → x ∈ cyl K w → |f w| < n*ε := by
  filter_upwards [high_rare k h d q e,high_rare k h d.neg q.neg e] with x a b
  filter_upwards [a,b] with n u v
  intro w hw hx
  apply abs_lt.mpr
  constructor
  · by_contra! bad
    exact v ⟨w,hw,by rw [List.nil_append]; linarith only [bad],hx⟩
  · by_contra! bad
    exact u ⟨w,hw,bad,hx⟩

theorem small_rate (k : Attractor K) (h : Range p) (d : Tame p f) (q : Tight p f) :
    ∀ᵐ x ∂source k h, ∀ w, Reads K x w →
      Tendsto (fun n : ℕ => f (w n) / n) atTop (𝓝 0) := by
  have a := ae_all_iff.mpr fun j : ℕ =>
    small_level k h d q (by positivity : (0:ℝ) < 1/(j+1:ℝ))
  filter_upwards [a] with x hx
  intro w r
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨j,b⟩ := exists_nat_one_div_lt e
  filter_upwards [hx j,eventually_gt_atTop 0] with n h₀ pos
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pn]
  apply lt_trans _ b
  rw [div_lt_iff₀ pn,mul_comm]
  exact h₀ (w n) (r n).1 (r n).2

def tends (f : Cost) (w : ℕ → Path) (a : ℝ) :=
  Tendsto (fun n : ℕ => f (w n) / n) atTop (𝓝 a)

theorem rates (k : Attractor K) (c : Centered p) :
    ∀ᵐ x ∂source k c.1, ∀ w, Reads K x w →
      tends (fun v => log (mass p v)) w (-ent p) ∧
      tends (fun v => log (size v)) w (-ent p) := by
  filter_upwards [small_rate k c.1 c.balance_tame c.1.balance_tight,
    small_rate k c.1 c.score_tame c.score_tight] with x b d
  intro w r
  have l : tends (fun v => log (mass p v)) w (-ent p) := by
    have z := (b w r).sub (tendsto_const_nhds (x := ent p))
    rw [zero_sub] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n pos
    have ne : (n:ℝ) ≠ 0 := by positivity
    rw [balance,(r n).1,add_div,mul_div_cancel_left₀ _ ne,add_sub_cancel_right]
  refine ⟨l,?_⟩
  unfold tends at *
  have u := l.sub (d w r)
  rw [sub_zero] at u
  exact u.congr (fun n => by rw [excess,sub_div,sub_sub_cancel])

end Critical.Cantor.Walk
