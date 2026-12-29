import ActionGauge
import SharpValue

/-! Realize the actual scalar increments of Section 21 on a single
finite-dimensional Hilbert space, with the induced L² norm. -/
noncomputable section
open MeasureTheory Filter Topology Set InnerProductSpace
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected
variable {W U : Type*} [MeasurableSpace W] {ν : Measure W}
    {shift : W ≃ᵐ W} {past : Past W}
    [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ (Lp ℝ 2 ν)}

def modelSpace (L : U →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν) :=
  LinearMap.range L ⊔ Submodule.span ℝ {info}

theorem model_finite [FiniteDimensional ℝ U] (L : U →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν) :
    FiniteDimensional ℝ (modelSpace L info) := by
  unfold modelSpace
  infer_instance

def modelMap (L : U →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν) : U →ₗ[ℝ] modelSpace L info :=
  L.codRestrict _ (fun z => Submodule.mem_sup_left (LinearMap.mem_range_self L z))

def modelInfo (L : U →ₗ[ℝ] Lp ℝ 2 ν) (info : Lp ℝ 2 ν) : modelSpace L info :=
  ⟨info,Submodule.mem_sup_right (Submodule.subset_span (mem_singleton info))⟩

theorem model_ticks [IsProbabilityMeasure ν] {L : U →ₗ[ℝ] Lp ℝ 2 ν} {info : Lp ℝ 2 ν}
    (z : ∀ u, Tick past shift (L u)) (y : Tick past shift info)
    (v : modelSpace L info) : Tick past shift v.val := by
  obtain ⟨x,⟨u,rfl⟩,a,ha,e⟩ := Submodule.mem_sup.mp v.property
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [← e]
  exact (z u).add (y.smul c)

def addUp (shift : W ≃ᵐ W) (z : Lp ℝ 2 ν) (w : W) (n : ℕ) :=
  ∑ i ∈ Finset.range n, z (shift^[i] w)

theorem model_sum {d : W → F} (ev : Evaluates d)
    (pres : MeasurePreserving shift ν ν) (z : F) :
    ∀ᵐ w ∂ν, ∀ n, ⟪sums d shift w n,z⟫_ℝ = addUp shift z.val w n := by
  filter_upwards [ev.increments pres z] with w hw
  intro n
  induction n with
  | zero => simp [sums,partials,addUp]
  | succ n ih =>
    have h := hw n
    have step : ⟪sums d shift w (n+1),z⟫_ℝ - ⟪sums d shift w n,z⟫_ℝ =
        z.val (shift^[n] w) := (inner_sub_left (𝕜 := ℝ) (sums d shift w (n+1))
          (sums d shift w n) z).symm.trans h
    rw [ih] at step
    rw [sub_eq_iff_eq_add'.mp step,addUp,addUp,Finset.sum_range_succ]

end Critical.Selected
