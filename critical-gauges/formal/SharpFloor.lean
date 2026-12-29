import SharpKernel

/-!
## A sharp lower limit from a finite family of active vectors

The upper estimate is only needed on straight paths. In the degenerate case
the zero path is available as well, so no separate extraction in probability is
needed. All limits are stated using the extended order at the end.
-/

noncomputable section
open Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp

/-- Both inequalities for a prescribed finite lower limit. -/
structure Lower (x : ℕ → ℝ) (a : ℝ) : Prop where
  above : ∀ b < a, ∀ᶠ n in atTop, b ≤ x n
  near : ∀ b > a, ∃ᶠ n in atTop, x n ≤ b

theorem Lower.liminf {x : ℕ → ℝ} {a : ℝ} (h : Lower x a) :
    liminf (fun n => (x n : EReal)) atTop = (a : EReal) := by
  apply le_antisymm
  · by_contra! bad
    obtain ⟨t, left, right⟩ := EReal.lt_iff_exists_real_btwn.mp bad
    exact right.not_ge (liminf_le_of_frequently_le'
      ((h.near t (EReal.coe_lt_coe_iff.mp left)).mono fun _ e => EReal.coe_le_coe e))
  · by_contra! bad
    obtain ⟨t, left, right⟩ := EReal.lt_iff_exists_real_btwn.mp bad
    exact left.not_ge (le_liminf_of_le (h :=
      (h.above t (EReal.coe_lt_coe_iff.mp right)).mono fun _ e => EReal.coe_le_coe e))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Y : Set E} {x : ℕ → ℝ} {S : ℕ → E}

/-- Distance from zero to the convex hull, in the one-step Hilbert metric. -/
def radius (Y : Set E) : ℝ := Metric.infDist 0 (convexHull ℝ Y)

theorem radius_projection (fin : Y.Finite) (ne : Y.Nonempty) :
    ∃ z ∈ convexHull ℝ Y, ‖z‖ = radius Y ∧ ∃ v : E, ‖v‖ ≤ 1 ∧
      ∀ y ∈ Y, ⟪v,y⟫_ℝ ≤ -radius Y := by
  have eq {z : E} (hz : z ∈ convexHull ℝ Y)
      (least : ∀ y ∈ convexHull ℝ Y, ‖z‖ ≤ ‖y‖) : ‖z‖ = radius Y := by
    haveI : Nonempty (convexHull ℝ Y) := ⟨⟨z,hz⟩⟩
    apply le_antisymm
    · rw [radius, Metric.infDist_eq_iInf]
      apply le_ciInf
      intro y
      simpa using least y y.property
    · simpa [radius] using Metric.infDist_le_dist_of_mem (x := (0:E)) hz
  by_cases miss : (0:E) ∈ convexHull ℝ Y
  · have e := eq miss (fun _ _ => by simp)
    refine ⟨0, miss, e, 0, by simp, ?_⟩
    simp [← e]
  obtain ⟨z,hz,pos,least,close⟩ := Critical.Costs.minimize fin ne miss
  have e := eq hz least
  refine ⟨z, hz, e, (‖z‖)⁻¹ • (-z), ?_, ?_⟩
  · simp [norm_smul, pos.ne']
  intro y hy
  rw [real_inner_smul_left, inner_neg_left, ← e, inv_mul_le_iff₀ pos]
  nlinarith only [close y hy]

theorem radius_nonneg (Y : Set E) : 0 ≤ radius Y := Metric.infDist_nonneg

/-- All active vectors bound the endpoint cost from below. -/
def Dominates (S : ℕ → E) (Y : Set E) (x : ℕ → ℝ) : Prop :=
  ∀ y ∈ Y, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ⟪scaled S n n, y⟫_ℝ ≤ x n + ε

/-- On a straight limiting path one only needs upper tests strictly above
the values of the active vectors. -/
def LineUpper (S : ℕ → E) (Y : Set E) (x : ℕ → ℝ) : Prop :=
  ∀ (v : E) (r : ℕ → ℕ), ‖v‖ ≤ 1 → Tendsto r atTop atTop →
    Mesh S r (fun t => t • v) → ∀ b : ℝ, (∀ y ∈ Y, ⟪v,y⟫_ℝ < b) →
      ∀ᶠ k in atTop, x (r k) ≤ b

/-- The same projection argument proves the zero and positive cases. -/
theorem at_radius (fin : Y.Finite) (ne : Y.Nonempty) (walk : Strassen S)
    (lower : Dominates S Y x) (upper : LineUpper S Y x) :
    Lower x (-radius Y) := by
  obtain ⟨z,hz,eq,v,hv,close⟩ := radius_projection fin ne
  constructor
  · intro b hb
    let ε := (-radius Y - b) / (‖z‖ + 1)
    have he : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
    have id : ε * (‖z‖ + 1) = -radius Y - b := by
      exact div_mul_cancel₀ _ (by positivity)
    have all := fin.eventually_all.mpr fun y hy => lower y hy ε he
    filter_upwards [all, walk.bound ε he] with n hn bn
    have incl : Y ⊆ {w : E | (innerₗ E (scaled S n n)) w ≤ x n + ε} :=
      fun _ h => hn _ h
    have lo : ⟪scaled S n n, z⟫_ℝ ≤ x n + ε :=
      convexHull_min incl (convex_halfSpace_le (innerₗ E (scaled S n n)).isLinear _) hz
    have abs := (abs_real_inner_le_norm (scaled S n n) z).trans
      (mul_le_mul_of_nonneg_right bn (norm_nonneg z))
    linarith [neg_le_of_abs_le abs]
  · intro b hb
    obtain ⟨r,hr,lim⟩ := walk.line hv
    exact hr.frequently (upper v r hv hr lim b fun y hy =>
      (close y hy).trans_lt hb).frequently

end FlagRecovery.Barrier.Passage.Sharp
end
