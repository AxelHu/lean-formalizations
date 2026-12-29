import NearbyWindows

/-! A direct depletion argument on conditional events. At each
stage one bounded-depth subword misses the entire boundary band. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree MeasureTheory
variable {K : Set Point} {g : Point → ℝ} {N : ℕ} {p d R : ℝ}

theorem band_measurable (c : Continuous g) (R : ℝ) :
    MeasurableSet (band K g R) := by
  rcases (frontier (g '' K)).eq_empty_or_nonempty with a|a
  · simp [band,a]
  have e : band K g R = {x | infDist (g x) (frontier (g '' K)) ≤ R} := by
    ext x
    constructor
    · rintro ⟨y,hy,b⟩
      have d : infDist (g x) (frontier (g '' K)) ≤ dist (g x) y := infDist_le_dist_of_mem hy
      rw [dist_comm,Real.dist_eq] at d
      exact d.trans b
    intro b
    obtain ⟨y,hy,eq⟩ := isClosed_frontier.exists_infDist_eq_dist a (g x)
    rw [dist_comm,Real.dist_eq] at eq
    exact ⟨y,hy,eq.ge.trans b⟩
  rw [e]
  exact (isClosed_le ((continuous_infDist_pt _).comp c) continuous_const).measurableSet

theorem missing (k : Small z) (h : Family z k.limitSet g N d)
    (pd : 0 < d) (u : d < 1) (s : 0 < R) (b : Width k.limitSet g R) (w : Path)
    {T : ℕ} (late : w.length+1 < T) :
    ∃ v : Path, v.length ≤ N ∧
      ∀ x ∈ k.limitSet, act z (w++v) x ∉ band k.limitSet g (d^T * R) := by
  obtain ⟨v,len,_,thick⟩ := h w false _ (mul_pos (pow_pos pd _) s) (h.width k pd s b w)
  refine ⟨v,len,?_⟩
  rintro x hx ⟨y,hy,small⟩
  have inside : ∀ t, |t-g (act z (w++v) x)| ≤ d*(d^w.length*R) → t ∈ g '' k.limitSet := by
    intro t ht
    rw [act_app] at ht
    obtain ⟨_,⟨q,hq,rfl⟩,eq⟩ := thick x hx t ht
    exact ⟨_,k.maps w (k.step false hq),eq⟩
  have a := (Tree.interior _ hy inside).trans small
  rw [← mul_assoc,← pow_succ'] at a
  exact (not_le.mpr (mul_lt_mul_of_pos_right (pow_right_strictAnti₀ pd u late) s)) a

theorem deplete (k : Small z) (a : Range p) (lo : 1/8 ≤ p)
    {E : Set Point} (m : MeasurableSet E) {C : ℝ} (pos : 0 ≤ C)
    (u v : Path) (zero : event z (source k a) E (u++v) = 0)
    (all : ∀ t : Path, t.length ≤ v.length → event z (source k a) E (u++t) ≤ C) :
    event z (source k a) E u ≤ (1-(1/8)^v.length)*C := by
  induction v generalizing u with
  | nil => simpa using zero.le
  | cons i v ih =>
    have child (j : Bool) : event z (source k a) E (u++[j]) ≤ C :=
      all [j] (by simp)
    have good := ih (u++[i]) (by simpa using zero)
      (fun t ht => by simpa using all (i::t) (by simpa using ht))
    have s : 0 ≤ (1/8:ℝ)^v.length * C := by positivity
    rw [event_split k a m,List.length_cons,pow_succ]
    cases i
    · have hi : 1/8 ≤ 1-p := by linarith only [a.2]
      linarith only [mul_le_mul_of_nonneg_left good a.left.le,
        mul_le_mul_of_nonneg_left (child true) a.1.le,mul_le_mul_of_nonneg_right hi s]
    linarith only [mul_le_mul_of_nonneg_left good a.1.le,
      mul_le_mul_of_nonneg_left (child false) a.left.le,mul_le_mul_of_nonneg_right lo s]

theorem geometric (k : Small z) (h : Family z k.limitSet g N d) (c : Continuous g)
    (pd : 0 < d) (u : d < 1) (step : 0 < N) (s : 0 < R) (b : Width k.limitSet g R)
    (a : Range p) (lo : 1/8 ≤ p) (n : ℕ) :
    (source k a).real (band k.limitSet g ((d^(N+1))^n*R)) ≤ (1-(1/8)^N)^n := by
  have q : 0 ≤ 1-(1/8:ℝ)^N := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have aux (T m : ℕ) (w : Path) (sz : w.length + (N+1)*m ≤ T) :
      event z (source k a) (band k.limitSet g (d^T*R)) w ≤ (1-(1/8)^N)^m := by
    induction m generalizing w with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ m ih =>
      rw [Nat.mul_succ] at sz
      obtain ⟨v,l,skip⟩ := missing k h pd u s b w (T := T) (by omega)
      have cap := deplete k a lo (band_measurable c _) (pow_nonneg q m) w v (event_empty k a skip)
        (fun t ht => ih (w++t) (by rw [List.length_append]; omega))
      rw [pow_succ']
      exact cap.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) l) _) (pow_nonneg q m))
  rw [← pow_mul]
  exact aux ((N+1)*n) n [] (by simp)

end Critical.Cantor.Near
end
