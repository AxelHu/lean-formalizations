import ReadingLaw
import ReadingScales

/-! An affine comparison of conditional probabilities passes through
an entire stopping line. This avoids choosing disjoint images. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ENNReal NNReal
namespace Critical.Cantor.Fibre

open Tree Quad Walk Critical.Fine

def Stop (n : ℕ) (w : Path) := zoom n / 2 ≤ size w ∧ size w ≤ zoom n

theorem through (P : Path → Prop) (n : ℕ)
    (base : ∀ w, Stop n w → P w)
    (step : ∀ w, P (w ++ [false]) → P (w ++ [true]) → P w)
    (w : Path) (large : zoom n/2 ≤ size w) : P w := by
  have aux (d : ℕ) (v : Path) (a : zoom n/2 ≤ size v)
      (b : size v * (61/100)^d ≤ zoom n) : P v := by
    induction d generalizing v with
    | zero => exact base v ⟨a,by simpa using b⟩
    | succ d ih =>
      by_cases h : size v ≤ zoom n
      · exact base v ⟨a,h⟩
      have child (i : Bool) : P (v++[i]) := by
        obtain ⟨l,u⟩ := size_step v i
        apply ih _ (by linarith only [l,h,zoom_pos n])
        rw [pow_succ] at b
        exact (mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ (61/100)^d)).trans
          (by linarith only [b])
      exact step v (child false) (child true)
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (div_pos (zoom_pos n) (size_pos w))
    (show (61:ℝ)/100 < 1 by norm_num)
  exact aux d w large ((lt_div_iff₀' (size_pos w)).mp hd).le

variable {K : Set Point} {p : ℝ} {S T : Set Point}

theorem event_compare (k : Attractor K) (hp : Range p)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (w : Path)
    (n : ℕ) (large : zoom n/2 ≤ size w) (A B : ℝ)
    (local_bound : ∀ v, w <+: v → Stop n v →
      event (source k hp) S v ≤ A + B * event (source k hp) T v) :
    event (source k hp) S w ≤ A + B * event (source k hp) T w := by
  let P := fun v => w <+: v → event (source k hp) S v ≤ A + B * event (source k hp) T v
  have step (v : Path) (l : P (v++[false])) (r : P (v++[true])) : P v := by
    intro h
    have hl := l (h.trans (List.prefix_append _ _))
    have hr := r (h.trans (List.prefix_append _ _))
    rw [event_split k hp hs,event_split k hp ht]
    linarith only [mul_le_mul_of_nonneg_left hl hp.left.le,mul_le_mul_of_nonneg_left hr hp.1.le]
  exact through P n (fun v hv a => local_bound v a hv) step w large (List.prefix_refl _)

theorem start_stop (n : ℕ) (P : Path → Prop) (base : ∀ w, Stop n w → P w)
    (step : ∀ w, P (w ++ [false]) → P (w ++ [true]) → P w) : P [] :=
  through P n base step [] (by rw [size_nil]; linarith [zoom_one n])

/-- If every vertex has a descendant within N generations on which
the event has zero conditional probability, the event has probability
zero. This also applies when its images overlap elsewhere. -/
theorem event_zero (k : Attractor K) (hp : Range p) (hs : MeasurableSet S)
    {N : ℕ} (reach : ∀ w, ∃ v : Path, v.length ≤ N ∧ event (source k hp) S (w++v) = 0) :
    (source k hp).real S = 0 := by
  let F := event (source k hp) S
  let D := sSup (Set.range F)
  let a := min p (1-p)
  have pa : 0 < a := lt_min hp.1 hp.left
  have ca : a ≤ 1 := (min_le_left _ _).trans hp.lt.le
  have bd : BddAbove (Set.range F) := ⟨1,by rintro _ ⟨w,rfl⟩; exact measureReal_le_one⟩
  have cap (w) : F w ≤ D := le_csSup bd ⟨w,rfl⟩
  have nn : 0 ≤ D := (show 0 ≤ F [] from measureReal_nonneg).trans (cap [])
  have child (w : Path) (i : Bool) : a * (D-F (w++[i])) ≤ D-F w := by
    have eq : F w = (1-p)*F (w++[false]) + p*F (w++[true]) := event_split k hp hs w
    have l := sub_nonneg.mpr (cap (w++[false]))
    have r := sub_nonneg.mpr (cap (w++[true]))
    cases i
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) l).trans ?_
      linarith only [eq,mul_nonneg hp.1.le r]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) r).trans ?_
    linarith only [eq,mul_nonneg hp.left.le l]
  have path (w v : Path) : a^v.length * (D-F (w++v)) ≤ D-F w := by
    induction v generalizing w with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,pow_succ',mul_assoc,show w ++ i :: v = (w++[i])++v by simp]
      exact (mul_le_mul_of_nonneg_left (ih (w++[i])) pa.le).trans (child w i)
  have reduced : D ≤ D - a^N*D := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,len,hit⟩ := reach w
    change F (w++v) = 0 at hit
    have bound := path w v
    rw [hit,sub_zero] at bound
    exact le_sub_comm.mp ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one pa.le ca len) nn).trans bound)
  have z : D ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [reduced] : a^N*D ≤ 0) (pow_pos pa _)
  exact le_antisymm ((cap []).trans z) measureReal_nonneg

end Critical.Cantor.Fibre
end
