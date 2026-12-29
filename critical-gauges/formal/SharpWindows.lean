import SharpScales
import SharpExtension

/-!
## Triangular upper estimates on all subintervals

The finite-slope estimate is applied recursively at each invariant splitting.
There is no requirement that a flag split as a direct sum of representations.
-/

noncomputable section
open Filter Topology InnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp

/-- The slope on a selected prefix, including the fluctuation correction. -/
def slope (a d : ℝ) (n : ℕ) := a + d * (iteratedScale n / n)

theorem slope_limit (a d : ℝ) : Tendsto (slope a d) atTop (𝓝 a) := by
  have h := ((scale_sublinear.mono_right nhdsWithin_le_nhds).const_mul d).const_add a
  simpa [slope] using h

theorem slope_sum (a d : ℝ) {n : ℕ} (hn : 0 < n) :
    n * slope a d n = n * a + d * iteratedScale n := by
  unfold slope
  field_simp

variable {V X Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℕ → V →L[ℝ] V} {R : ℕ → X →L[ℝ] X} {Q : ℕ → Y →L[ℝ] Y}

/-- Product of steps i+1 through i+m. Letter indices start at zero. -/
def cost (T : ℕ → V →L[ℝ] V) (i m : ℕ) : ℝ :=
  height (prodOp T (List.range' i m))

/-- Largest one-step upper log norm is negligible. -/
def Envelope (T : ℕ → V →L[ℝ] V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i < n, height (T i) ≤ ε * iteratedScale n

/-- Uniform moving-slope bound for portions of the selected prefixes. -/
def Fits (T : ℕ → V →L[ℝ] V) (r : ℕ → ℕ) (a d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i m : ℕ, i+m ≤ r k →
    cost T i m ≤ m * slope a d (r k) + ε * iteratedScale (r k)

theorem split_range {i m} {u v : List ℕ} (h : List.range' i m = u ++ v) :
    u.length + v.length = m ∧
    u = List.range' i u.length ∧ v = List.range' (i + u.length) v.length := by
  have len : u.length + v.length = m := by
    simpa using congrArg List.length h.symm
  have e : u ++ v = List.range' i u.length ++ List.range' (i + u.length) v.length := by
    rw [List.range'_append_1, len, h]
  exact ⟨len, List.append_inj e (by simp)⟩

theorem slope_compare {a d b e : ℝ} (lo : a ≤ b) (tie : a = b → d ≤ e) :
    ∀ᶠ n in atTop, slope a d n ≤ slope b e n := by
  rcases lo.eq_or_lt with h | h
  · subst b
    filter_upwards [scale_pos] with n hn
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (tie rfl) (by positivity))
  exact ((slope_limit a d).eventually_lt (slope_limit b e) h).mono fun _ z => z.le

theorem Fits.relax {r : ℕ → ℕ} {a d b e : ℝ} (h : Fits T r a d)
    (hr : Tendsto r atTop atTop) (lo : a ≤ b) (tie : a = b → d ≤ e) :
    Fits T r b e := by
  intro ε he
  filter_upwards [h ε he, hr.eventually (slope_compare lo tie)] with n hn s
  intro i m hm
  exact (hn i m hm).trans
    (add_le_add (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg m)) le_rfl)

variable [Nontrivial V] [Nontrivial X] [Nontrivial Y]

/-- The product on the full interval has at most logarithmic overhead at
each split, plus the largest individual jump. -/
theorem Fits.join {r : ℕ → ℕ} {a d : ℝ}
    (e : Extension T R Q) (inj : ∀ i, Function.Injective (T i))
    (ri : ∀ i, Function.Injective (R i)) (qi : ∀ i, Function.Injective (Q i))
    (hr : Tendsto r atTop atTop) (env : Envelope T)
    (left : Fits R r a d) (right : Fits Q r a d) : Fits T r a d := by
  obtain ⟨D,_,bound⟩ := e.moving_slope inj ri qi
  intro ε he
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  have gap := log_small.add (((slope_limit a d).abs.const_add D).div_atTop scale_top)
  rw [add_zero] at gap
  filter_upwards [left δ hd, right δ hd, hr.eventually (env δ hd), hr.eventually scale_pos,
    hr.eventually (gap.eventually_lt_const hd)] with k l q j pos small
  intro i m hm
  let A := δ * iteratedScale (r k)
  have pa : 0 ≤ A := (mul_pos hd pos).le
  rcases m.eq_zero_or_pos with zero | pm
  · subst m
    simpa [cost, height, prodOp] using (mul_pos he pos).le
  have jump : ∀ x ∈ List.range' i m, height (T x) ≤ A := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_range'.mp hx
    apply j
    omega
  have tail : ∀ u v, List.range' i m = u ++ v →
      height (prodOp R v) ≤ v.length * slope a d (r k) + A := by
    intro u v h
    obtain ⟨sum,_,eq⟩ := split_range h
    have hs := l (i+u.length) v.length (by omega)
    unfold cost at hs
    rwa [← eq] at hs
  have front : ∀ u v, List.range' i m = u ++ v →
      height (prodOp Q u) ≤ u.length * slope a d (r k) + A := by
    intro u v h
    obtain ⟨sum,eq,_⟩ := split_range h
    have hs := q i u.length (by omega)
    unfold cost at hs
    rwa [← eq] at hs
  have b := bound _ (by simpa using pm) (slope a d (r k)) A A A pa pa pa jump tail front
  rw [List.length_range'] at b
  rw [← add_div] at small
  have z := (div_lt_iff₀ pos).mp small
  have ml := Real.log_le_log (by positivity : (0:ℝ) < m)
    (Nat.cast_le.mpr (by omega : m ≤ r k))
  unfold cost
  unfold A at b
  unfold δ at b z
  linarith only [ml, b, z]

end FlagRecovery.Barrier.Passage.Sharp
end
