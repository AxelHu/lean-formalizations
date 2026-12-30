import MeasurableGrid

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


structure Valid (G : Grid α) (μ : Measure α) : Prop where
  finite : μ G.root ≠ ⊤
  pos : ∀ n, ∀ Q ∈ G.levels n, 0 < μ.real Q

def weight (μ : Measure α) (E B : Set α) := μ.real (B ∩ E)

theorem sub_cover (hQ : Q ∈ G.levels n) (hn : n ≤ L) (E : Set α) :
    ⋃ B ∈ G.sub L Q, B ∩ E = Q ∩ E := by
  conv_rhs => rw [← cover hQ hn]
  ext x
  simp only [mem_iUnion, mem_inter_iff]
  aesop

theorem disjoint_sub (G : Grid α) (L : ℕ) (Q E : Set α) :
    (↑(G.sub L Q) : Set (Set α)).PairwiseDisjoint (fun B => B ∩ E) := by
  intro B hb A ha hne
  have h := G.disjoint L (mem_sub.mp hb).1 (mem_sub.mp ha).1 hne
  exact Disjoint.mono inter_subset_left inter_subset_left h

theorem finite_cell (h : G.Valid μ) (hQ : Q ∈ G.levels n) :
    μ Q ≠ ⊤ :=
  measure_ne_top_of_subset (G.inside n Q hQ) h.finite

theorem total_event (h : G.Valid μ) (hE : MeasurableSet E)
    (hQ : Q ∈ G.levels n) (hn : n ≤ L) :
    ∑ B ∈ G.sub L Q, weight μ E B = μ.real (Q ∩ E) := by
  have hs := (G.disjoint_sub L Q E)
  have ht (B : Set α) (hb : B ∈ G.sub L Q) :=
    (G.meas L B (mem_sub.mp hb).1).inter hE
  have hh (B : Set α) (hb : B ∈ G.sub L Q) : μ (B ∩ E) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (finite_cell h (mem_sub.mp hb).1)
  rw [← sub_cover hQ hn E, measureReal_biUnion_finset hs ht hh]
  rfl

theorem total_mass (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hn : n ≤ L) :
    ∑ B ∈ G.sub L Q, μ.real B = μ.real Q := by
  simpa [weight] using total_event h MeasurableSet.univ hQ hn

theorem total_root (h : G.Valid μ) (L : ℕ) :
    ∑ B ∈ (G.tree L).root, μ.real B = μ.real G.root := by
  have hv := total_mass h G.full (Nat.zero_le L)
  rwa [sub_root] at hv

theorem total_root_event (h : G.Valid μ) (hE : MeasurableSet E) (he : E ⊆ G.root)
    (L : ℕ) :
    ∑ B ∈ (G.tree L).root, weight μ E B = μ.real E := by
  have hv := total_event h hE G.full (Nat.zero_le L)
  rwa [sub_root, inter_eq_self_of_subset_right he] at hv

/-- The relative mass along the unique ancestor, extended constantly
past the terminal depth. -/
def parent (G : Grid α) (L : ℕ) (B : Set α) (n : ℕ) : Set α :=
  if h : ∃ Q ∈ G.levels (min n L), B ⊆ Q then h.choose else ∅

theorem parent_eq {B : Set α} (hQ : Q ∈ G.levels (min n L)) (hb : B ∈ G.sub L Q) :
    G.parent L B n = Q := by
  obtain ⟨ha,hs⟩ := mem_sub.mp hb
  have hh : ∃ P ∈ G.levels (min n L), B ⊆ P := ⟨Q,hQ,hs⟩
  obtain ⟨x,hx⟩ := G.inhabited L B ha
  rw [parent,dif_pos hh]
  exact equal hh.choose_spec.1 hQ (hh.choose_spec.2 hx) (hs hx)

def ratio (G : Grid α) (μ : Measure α) (E : Set α) (L : ℕ)
    (B : Set α) (n : ℕ) := weight μ E (G.parent L B n) / μ.real (G.parent L B n)

theorem law (h : G.Valid μ) (hE : MeasurableSet E) (L : ℕ) :
    Cells.Law (G.tree L) μ.real (weight μ E) (G.ratio μ E L) where
  ambient := h.pos L
  event _ _ := measureReal_nonneg
  dominated B hb := measureReal_mono inter_subset_left (finite_cell h (n:=L) hb)
  constant := by
    intro n R hr A ha B hb
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hr
    simp only [ratio, parent_eq hP ha, parent_eq hP hb]
  balance := by
    intro n R hr B hb
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hr
    rw [total_event h hE hP (min_le_right n L), total_mass h hP (min_le_right n L),
      ratio, parent_eq hP hb, mul_div_cancel₀ _ (h.pos _ P hP).ne']
    rfl

end Grid
end FlagRecovery.Density
