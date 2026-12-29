import CriticalCosts
import FiniteCriterion

/-! The active-face argument for tied Lyapunov costs.
The scalar tests are made one at a time, each with its own null set.
All convergence statements refer to the actual sequence of observed costs. -/

noncomputable section
open MeasureTheory Filter Topology Set
open FlagRecovery.Barrier.Passage

namespace Critical.Ties

/-- Both halves of a finite limsup. The bounds rule out divergence to either infinity. -/
def Peak (u : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (∀ᶠ n in atTop, u n < b + ε) ∧
    (∃ᶠ n in atTop, b - ε < u n)

theorem Peak.limit {u : ℕ → ℝ} {b : ℝ} (h : Peak u b) :
    limsup u atTop = b := by
  have bd : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨b+1, eventually_map.mpr ((h 1 one_pos).1.mono fun _ => le_of_lt)⟩
  have co : IsCoboundedUnder (· ≤ ·) atTop u :=
    .of_frequently_ge ((h 1 one_pos).2.mono fun _ => le_of_lt)
  refine le_antisymm ((limsup_le_iff co bd).mpr ?_) ((le_limsup_iff co bd).mpr ?_)
  · intro y hy
    exact (h (y-b) (by linarith)).1.mono fun n hn => by linarith
  · intro y hy
    exact (h (b-y) (by linarith)).2.mono fun n hn => by linarith

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {A : Ω → ℕ → E →ₗ[ℝ] ℝ} {g : Ω → ℕ → ℝ}

/-- On one sample path, the observed normalized price is within o(1) of the
least value of the normalized scalar sums on the active face. -/
def Tracks (S : Set E) (A : ℕ → E →ₗ[ℝ] ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∀ z ∈ S, g n ≤ A n z + ε) ∧ ∃ z ∈ S, A n z ≤ g n + ε

/-- A pointwise scalar iterated logarithm law gives the exact almost sure
constant for the minimum. No pathwise assertion on uncountably many directions
is used. -/
theorem peak_of_scalar (fin : S.Finite) (ne : S.Nonempty)
    (miss : 0 ∉ convexHull ℝ S)
    (scalar : ∀ z : E, ∀ᵐ ω ∂μ, Peak (fun n => A ω n z) ‖z‖)
    (tracking : ∀ᵐ ω ∂μ, Tracks S (A ω) (g ω)) :
    ∃ v ∈ convexHull ℝ S, 0 < ‖v‖ ∧
      (∀ z ∈ convexHull ℝ S, ‖v‖ ≤ ‖z‖) ∧
      ∀ᵐ ω ∂μ, Peak (g ω) ‖v‖ ∧ limsup (g ω) atTop = ‖v‖ := by
  obtain ⟨v,hv,p,least,law⟩ := Costs.fluctuation fin ne miss
  refine ⟨v,hv,p,least,?_⟩
  have step (m : ℕ) : ∀ᵐ ω ∂μ,
      (∀ᶠ n in atTop, g ω n < ‖v‖ + 1/((m:ℝ)+1)) ∧
      (∃ᶠ n in atTop, ‖v‖ - 1/((m:ℝ)+1) < g ω n) := by
    let δ := 1/((m : ℝ)+1)/2
    have pos : 0 < δ := by unfold δ; positivity
    obtain ⟨T,ft,test⟩ := law δ pos
    have upper : ∀ᵐ ω ∂μ, ∀ z ∈ T, Peak (fun n => A ω n z) ‖z‖ :=
      ft.eventually_all.mpr fun z _ => scalar z
    filter_upwards [upper,scalar v,tracking] with ω hw hvw hg
    obtain ⟨small,large⟩ := test (A ω)
      (fun z hz d hd => ((hw z hz d hd).1).mono fun _ => le_of_lt)
      (fun d hd => ((hvw d hd).2).mono fun _ => le_of_lt)
    constructor
    · filter_upwards [small,hg δ pos] with n hn hn'
      obtain ⟨z,hz,h⟩ := hn
      have le := hn'.1 z hz
      dsimp [δ] at le h
      linarith
    · refine (large.and_eventually (hg δ pos)).mono ?_
      rintro n ⟨hn,_,z,hz,le⟩
      have h := hn z hz
      dsimp [δ] at le h
      linarith
  filter_upwards [ae_all_iff.mpr step] with ω hw
  have h : Peak (g ω) ‖v‖ := by
    intro ε he
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    exact ⟨(hw m).1.mono fun n hn => by linarith, (hw m).2.mono fun n hn => by linarith⟩
  exact ⟨h,h.limit⟩

end Critical.Ties

