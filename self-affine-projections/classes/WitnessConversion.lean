import GridWitness

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


namespace Witness
open Cells Real

variable {δ C β a : ℝ} {M : ℕ} (W : G.Witness μ E n Q δ C β)

def convert (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hE : MeasurableSet E)
    (hc : 0 < C) (hb : 0 < β) (ch : Choice δ C β a M) (hn : n+M ≤ L)
    (ht : (C/2) * exp (-(((L-n:ℕ):ℝ)*β)) * μ.real Q ≤ δ/8 * μ.real (Q ∩ E)) :
    Test (G.tree L) μ.real (weight μ E) a δ L n (G.sub L Q) where
  start := M
  room := hn
  u := W.value L
  atom i hi := (W.current i).finite (by have := Finset.mem_Icc.mp hi; omega)
  values i hi A ha := W.approx_bound i _ ((mem_sub.mp ha).2 (picked (mem_sub.mp ha).1))
  last := by
    rw [total_event h hE hQ (by omega : n ≤ L)]
    exact (W.terminal h hQ hE (by omega : n ≤ L)).trans ht
  mean := by
    have hv := full_integral h hQ (show n ≤ L by omega) ((W.current M).mono hn)
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, value, hv, W.same,
      total_mass h hQ (by omega : n ≤ L)]
    have hs := mul_le_mul_of_nonneg_left W.mean (exp_pos (M*a)).le
    linarith [mul_le_mul_of_nonneg_right ch.base (h.pos n Q hQ).le]
  fine := by
    have hh := total_mass h hQ (show n ≤ L by omega)
    refine fine_bound ch hc hb (by rw [hh]; exact (h.pos n Q hQ).le) (by omega) ?_
    intro m hm
    have hi := Finset.mem_Ico.mp hm
    rw [hh]
    exact W.step h hQ hc hb (by omega)

end Witness
end Grid
end FlagRecovery.Density
