import GridIntegrals
import FineError

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


/-- A local test on a measurable grid. Approximants are constant on
descendants and have the correct mean on the original cell. -/
structure Witness (G : Grid α) (μ : Measure α) (E : Set α) (n : ℕ)
    (Q : Set α) (δ C β : ℝ) where
  u : α → ℝ
  approx : ℕ → α → ℝ
  integ : IntegrableOn u Q μ
  bounded : ∀ x ∈ Q, u x ∈ Set.Icc (0:ℝ) 1
  vanish : ∀ᵐ x ∂μ, x ∈ Q ∩ E → u x = 0
  mean : δ * μ.real Q ≤ ∫ x in Q, u x ∂μ
  current : ∀ m, G.flat (n+m) (approx m)
  approx_bound : ∀ m, ∀ x ∈ Q, approx m x ∈ Set.Icc (0:ℝ) 1
  integrable : ∀ m, IntegrableOn (approx m) Q μ
  same : ∀ m, ∫ x in Q, approx m x ∂μ = ∫ x in Q, u x ∂μ
  rate : ∀ m, (∫ x in Q, |approx m x - u x| ∂μ) ≤
    (C/2) * Real.exp (-(m*β)) * μ.real Q

namespace Witness

variable {δ C β : ℝ} (W : G.Witness μ E n Q δ C β)

def value (L i : ℕ) (A : Set α) : ℝ := W.approx i (G.pick L A)

theorem terminal (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hE : MeasurableSet E)
    (hn : n ≤ L) :
    ∑ A ∈ G.sub L Q, weight μ E A * W.value L (L-n) A ≤
      (C/2) * Real.exp (-(((L-n:ℕ):ℝ)*β)) * μ.real Q := by
  have hf := (W.current (L-n)).mono (show n+(L-n) ≤ L by omega)
  unfold value
  rw [event_integral h hQ hE hn hf]
  let d := fun x => |W.approx (L-n) x - W.u x|
  have hi : IntegrableOn d Q μ := ((W.integrable _).sub W.integ).abs
  have he : (∫ x in Q ∩ E, W.approx (L-n) x ∂μ) ≤ ∫ x in Q ∩ E, d x ∂μ := by
    apply setIntegral_mono_on_ae ((W.integrable _).mono_set inter_subset_left)
      (hi.mono_set inter_subset_left) ((G.meas n Q hQ).inter hE)
    filter_upwards [W.vanish] with x hx
    intro h'
    dsimp [d]
    rw [hx h',sub_zero]
    exact le_abs_self _
  refine he.trans (le_trans ?_ (W.rate _))
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))

theorem step (h : G.Valid μ) (hQ : Q ∈ G.levels n)
    (hc : 0 < C) (hb : 0 < β) (hm : n+(m+1) ≤ L) :
    (∑ A ∈ G.sub L Q, μ.real A * |W.value L (m+1) A - W.value L m A|) ≤
      C * Real.exp (-(m*β)) * μ.real Q := by
  have hf := ((W.current (m+1)).mono hm).error
    ((W.current m).mono (show n+m ≤ L by omega))
  let u := W.approx m
  let v := W.approx (m+1)
  have hu : IntegrableOn (fun x => |u x - W.u x|) Q μ := ((W.integrable m).sub W.integ).abs
  have hv : IntegrableOn (fun x => |v x - W.u x|) Q μ :=
    ((W.integrable (m+1)).sub W.integ).abs
  have hd : IntegrableOn (fun x => |v x - u x|) Q μ :=
    ((W.integrable (m+1)).sub (W.integrable m)).abs
  have hs := setIntegral_mono_on hd (hv.add hu) (G.meas n Q hQ)
    (fun x _ => by
      dsimp only [Pi.add_apply]
      rw [abs_sub_comm (u x)]
      exact abs_sub_le _ _ _)
  simp only [Pi.add_apply] at hs
  rw [integral_add hv hu] at hs
  unfold value
  rw [full_integral h hQ (by omega : n ≤ L) hf]
  refine hs.trans ?_
  have he : Real.exp (-(((m+1:ℕ):ℝ)*β)) ≤ Real.exp (-(m*β)) := by
    rw [Real.exp_le_exp, Nat.cast_succ]
    linarith
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ C/2 by positivity)) (h.pos n Q hQ).le
  dsimp only [u,v]
  linarith [W.rate m,W.rate (m+1)]

end Witness
end Grid
end FlagRecovery.Density
