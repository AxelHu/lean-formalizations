import TerminalDepth
import MarkedLevels

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


open Real Growth Cells

structure Marking (G : Grid α) (μ : Measure α) (E : Set α) (N : ℕ)
    (δ C β : ℝ) (b : ℕ → α → ℝ) : Prop where
  scale : ∀ i < N, G.flat i (b i)
  upper : ∀ i < N, ∀ x ∈ G.root, b i x ≤ 1
  integrable : ∀ i < N, IntegrableOn (b i) E μ
  local_test : ∀ i < N, ∀ B ∈ G.levels i, ∀ x ∈ B, 0 < b i x →
    0 < μ.real (B ∩ E) → Nonempty (G.Witness μ E i B δ C β)

theorem budget (h : G.Valid μ) (hE : MeasurableSet E) (he : E ⊆ G.root)
    {δ C β a : ℝ} {M N : ℕ} {b : ℕ → α → ℝ}
    (hd : 0 < δ) (hc : 0 < C) (hb : 0 < β) (ch : Choice δ C β a M)
    (marks : G.Marking μ E N δ C β b) :
    rate a * (δ/4) * (∑ i ∈ Finset.range N, ∫ x in E, b i x ∂μ) ≤
       μ.real E * (-log (μ.real E / μ.real G.root)) := by
  obtain ⟨L,hL,hs⟩ := terminal_room (G:=G) (E:=E) (μ:=μ) (N:=N) (M:=M) (C:=C) hb hd
  have hu (i : ℕ) (_ : i < L) (A : Set α) (ha : A ∈ (G.tree L).root) :
      G.paymentMark b N L i A ≤ 1 := by
    unfold paymentMark
    split
    next hi => exact marks.upper i hi _ (G.inside L A ha (picked ha))
    next => exact zero_le_one
  have hw (i : ℕ) (hi : i < L) (Q' : Finset (Set α)) (hq : Q' ∈ (G.tree L).levels i)
      (A : Set α) (ha : A ∈ Q') (hm : 0 < G.paymentMark b N L i A)
      (hz : 0 < weight μ E A) :
      Nonempty (Test (G.tree L) μ.real (weight μ E) a δ L i Q') := by
    rw [stages G hi.le] at hq
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha',haP⟩ := mem_sub.mp ha
    have hne : 0 < μ.real (P ∩ E) :=
      hz.trans_le (measureReal_mono (Set.inter_subset_inter_left E haP)
        (measure_ne_top_of_subset inter_subset_left (finite_cell h hP)))
    unfold paymentMark at hm
    split at hm
    next hi' =>
      obtain ⟨W⟩ := marks.local_test i hi' P hP _ (haP (picked ha')) hm hne
      exact ⟨W.convert h hP hE hc hb ch (by omega) (hs i (Finset.mem_range.mpr hi') P hP hne)⟩
    next => exact (lt_irrefl _ hm).elim
  have hv := (law h hE L).paid ch.positive hd hu hw
  rw [sum_marks h hE he (by omega : N ≤ L) marks.scale,
    total_root_event h hE he, total_root h] at hv
  exact hv

end Grid
end FlagRecovery.Density
