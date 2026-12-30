import FiniteCells
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

/-- No regularity or doubling of the subdivision is assumed. -/
structure Grid (α : Type) [MeasurableSpace α] where
  root : Set α
  levels : ℕ → Finset (Set α)
  inside : ∀ n, ∀ Q ∈ levels n, Q ⊆ root
  full : root ∈ levels 0
  meas : ∀ n, ∀ Q ∈ levels n, MeasurableSet Q
  inhabited : ∀ n, ∀ Q ∈ levels n, Q.Nonempty
  covers : ∀ n, ∀ x ∈ root, ∃ Q ∈ levels n, x ∈ Q
  nested : ∀ {n m}, n ≤ m → ∀ Q ∈ levels n, ∀ A ∈ levels m,
    ∀ x ∈ A, x ∈ Q → A ⊆ Q

namespace Grid
variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {x : α}

theorem equal (hQ : Q ∈ G.levels n) (hA : A ∈ G.levels n)
    (hx : x ∈ Q) (ha : x ∈ A) : Q = A :=
  Subset.antisymm (G.nested le_rfl A hA Q hQ x hx ha)
    (G.nested le_rfl Q hQ A hA x ha hx)

theorem disjoint (G : Grid α) (n : ℕ) :
    (↑(G.levels n) : Set (Set α)).PairwiseDisjoint id := by
  intro Q hQ A hA hne
  exact Set.disjoint_left.mpr (fun _ hx hy => hne (equal hQ hA hx hy))

def sub (G : Grid α) (L : ℕ) (Q : Set α) : Finset (Set α) :=
  (G.levels L).filter (fun A => A ⊆ Q)

theorem mem_sub : A ∈ G.sub L Q ↔ A ∈ G.levels L ∧ A ⊆ Q := Finset.mem_filter

theorem sub_root (G : Grid α) (L : ℕ) : G.sub L G.root = G.levels L := by
  ext A
  exact mem_sub.trans ⟨And.left, fun h => ⟨h, G.inside L A h⟩⟩

theorem cover (hQ : Q ∈ G.levels n) (hn : n ≤ L) :
    ⋃ A ∈ G.sub L Q, A = Q := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨A,ha,hx⟩
    exact (mem_sub.mp ha).2 hx
  · intro hx
    obtain ⟨A,ha,hx'⟩ := G.covers L x (G.inside n Q hQ hx)
    exact ⟨A,mem_sub.mpr ⟨ha,G.nested hn Q hQ A ha x hx' hx⟩,hx'⟩

theorem sub_nonempty (hQ : Q ∈ G.levels n) (hn : n ≤ L) : (G.sub L Q).Nonempty := by
  obtain ⟨x,hx⟩ := G.inhabited n Q hQ
  rw [← cover hQ hn] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨A,ha,_⟩ := hx
  exact ⟨A,ha⟩

/-- Cells at the terminal level inside Q, viewed as a block of a finite tree. -/
def level (G : Grid α) (L n : ℕ) := (G.levels (min n L)).image (G.sub L)

def tree (G : Grid α) (L : ℕ) : Cells.Tree (Set α) where
  root := G.levels L
  levels := G.level L
  subset := by
    intro n B hb A ha
    obtain ⟨Q,_,rfl⟩ := Finset.mem_image.mp hb
    exact (mem_sub.mp ha).1
  unique := by
    intro n A ha
    obtain ⟨x,hx⟩ := G.inhabited L A ha
    obtain ⟨Q,hQ,hxQ⟩ := G.covers (min n L) x (G.inside L A ha hx)
    have hs := G.nested (min_le_right n L) Q hQ A ha x hx hxQ
    refine ⟨G.sub L Q, ⟨Finset.mem_image.mpr ⟨Q,hQ,rfl⟩,mem_sub.mpr ⟨ha,hs⟩⟩, ?_⟩
    rintro B ⟨hb,haB⟩
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hb
    rw [equal hR hQ ((mem_sub.mp haB).2 hx) hxQ]
  nested := by
    intro n m hn B hb C hc A ha hA R hr
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨x,hx⟩ := G.inhabited L A (mem_sub.mp ha).1
    have ht := G.nested (min_le_min_right L hn) Q hQ P hP x
      ((mem_sub.mp ha).2 hx) ((mem_sub.mp hA).2 hx)
    exact mem_sub.mpr ⟨(mem_sub.mp hr).1,(mem_sub.mp hr).2.trans ht⟩
  initial := Finset.mem_image.mpr ⟨G.root,by simpa using G.full,G.sub_root L⟩

theorem stages (G : Grid α) (hn : n ≤ L) :
    (G.tree L).levels n = (G.levels n).image (G.sub L) := by
  simp [tree,level,min_eq_left hn]

end Grid
end FlagRecovery.Density
