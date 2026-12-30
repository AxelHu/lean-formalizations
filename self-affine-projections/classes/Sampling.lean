import CellAverage

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


def sample (G : Grid α) (L : ℕ) (f : α → ℝ) (x : α) :=
  ∑ A ∈ G.levels L, if x ∈ A then f (G.pick L A) else 0

theorem sample_on (f : α → ℝ) (ha : A ∈ G.levels L) {x : α} (hx : x ∈ A) :
    G.sample L f x = f (G.pick L A) := by
  unfold sample
  rw [Finset.sum_eq_single_of_mem A ha, if_pos hx]
  exact fun B hb hne => if_neg (fun hx' => hne (equal hb ha hx' hx))

theorem flat_sample (G : Grid α) (L : ℕ) (f : α → ℝ) :
    G.flat L (G.sample L f) := by
  intro R hr x hx y hy
  exact (sample_on f hr hx).trans (sample_on f hr hy).symm

theorem sample_estimate (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hn : n ≤ L)
    {f g : α → ℝ} (hf : IntegrableOn f Q μ) (hg : IntegrableOn g Q μ)
    {a : ℝ} (ho : ∀ A ∈ G.sub L Q, ∀ x ∈ A, ∀ y ∈ A, |g x - g y| ≤ a) :
    (∫ x in Q, |f x - G.sample L g x| ∂μ) ≤
      (∫ x in Q, |f x - g x| ∂μ) + μ.real Q * a := by
  have hs := (G.flat_sample L g).integrable h hQ hn
  have hd : IntegrableOn (fun x => |f x - G.sample L g x|) Q μ := (hf.sub hs).abs
  have hu : IntegrableOn (fun x => |f x - g x|) Q μ := (hf.sub hg).abs
  have ha := integrableOn_const (C:=a) (finite_cell h hQ)
  have he := setIntegral_mono_on hd (hu.add ha) (G.meas n Q hQ) (by
    intro x hx
    obtain ⟨A,hA,hx'⟩ := G.covers L x (G.inside n Q hQ hx)
    have ht := G.nested hn Q hQ A hA x hx' hx
    dsimp only [Pi.add_apply]
    rw [sample_on g hA hx']
    exact (abs_sub_le _ (g x) _).trans
      (add_le_add le_rfl (ho A (mem_sub.mpr ⟨hA,ht⟩) x hx' _ (picked hA))))
  simp only [Pi.add_apply] at he
  rwa [integral_add hu ha,setIntegral_const,smul_eq_mul] at he

end Grid
end FlagRecovery.Density
