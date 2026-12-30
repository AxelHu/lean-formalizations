import DensityLayers

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Layers
open Real
open scoped Classical

variable {α : Type} [MeasurableSpace α] {F : Set α} {μ : Measure α}
  {g : α → ℝ} {K C c b : ℝ} {n m : ℕ} {x : α}

/-- The zero set is null. This is needed independently of the real-valued
integral since in Lean real negative powers are assigned value 0 at 0. -/
theorem positive (hf : μ F ≠ ⊤) (hc : 0 < c)
    (ht : ∀ n : ℕ, μ.real (low F g K n) ≤ C * exp (-(n*c))) :
    ∀ᵐ x ∂μ, x ∈ F → 0 < g x := by
  let Z := {x ∈ F | g x ≤ 0}
  have he (n : ℕ) : μ.real Z ≤ C * exp (-(n*c)) := by
    have h₁ : Z ⊆ low F g K n := fun _ hx => ⟨hx.1,hx.2.trans_lt (exp_pos _)⟩
    have h₂ : low F g K n ⊆ F := fun _ hx => hx.1
    exact (measureReal_mono h₁ (measure_ne_top_of_subset h₂ hf)).trans (ht n)
  have hl : Tendsto (fun n : ℕ => (n:ℝ)*c) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_natCast_atTop_atTop
  have hi := (tendsto_exp_neg_atTop_nhds_zero.comp hl).const_mul C
  have hz : μ.real Z = 0 := by
    have hu := ge_of_tendsto' hi he
    rw [mul_zero] at hu
    exact le_antisymm hu measureReal_nonneg
  have hs : Z ⊆ F := fun _ hx => hx.1
  have hh := (measureReal_eq_zero_iff (measure_ne_top_of_subset hs hf)).mp hz
  rw [ae_iff]
  apply measure_mono_null _ hh
  intro x hx
  exact ⟨Classical.byContradiction fun h => hx (fun h' => (h h').elim),
    not_lt.mp (fun h => hx (fun _ => h))⟩

theorem ae_parts (hk : 0 < K) (hp : ∀ᵐ x ∂μ, x ∈ F → 0 < g x) :
    F =ᵐ[μ] ⋃ n, shell F g K n := by
  rw [parts hk]
  filter_upwards [hp] with x hx
  exact propext ⟨fun he => ⟨he,hx he⟩,fun h => h.1⟩

theorem volume (hf : μ F ≠ ⊤) (hv : μ.real F ≤ C)
    (ht : ∀ n : ℕ, μ.real (low F g K n) ≤ C * exp (-(n*c))) :
    μ.real (shell F g K n) ≤ C * exp (-(n*c)) := by
  by_cases hn : n = 0
  · have hs : shell F g K n ⊆ F := fun _ hx => hx.1
    simpa only [hn,Nat.cast_zero,zero_mul,neg_zero,exp_zero,mul_one] using
      (measureReal_mono hs hf).trans hv
  · have hs : shell F g K n ⊆ low F g K n :=
      fun _ hx => ⟨hx.1,hx.2.2.resolve_left hn⟩
    have he : low F g K n ⊆ F := fun _ hx => hx.1
    exact (measureReal_mono hs (measure_ne_top_of_subset he hf)).trans (ht n)

end Layers
end FlagRecovery.Density
