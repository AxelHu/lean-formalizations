import SurvivalPrice

/-! The look-ahead bound holds for every finite set of words,
including families with nested cylinders. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Tree MeasureTheory

def covered (K : Set Point) (s : Finset Path) := ⋃ w ∈ s, cyl K w
def price (s : Finset Path) := ∑ w ∈ s, size w

def Below (u : Path) (s : Finset Path) := ∀ w ∈ s, ∃ v : Path, w = u ++ v
def ByDepth (n : ℕ) (s : Finset Path) := ∀ w ∈ s, List.length w ≤ n

variable {p H : ℝ} {K : Set Point} {n m : ℕ} {s : Finset Path} {u : Path}

theorem covered_iff {x : Point} : x ∈ covered K s ↔ ∃ w ∈ s, x ∈ cyl K w := by
  simp only [covered,Set.mem_iUnion,exists_prop]

theorem charge_subset (p H : ℝ) (m : ℕ) (sub : Below u s) (time : ByDepth n s) :
    cyl K u \ hitSet K p H (n+m) u ⊆
      (cyl K u \ covered K s) ∪ ⋃ w ∈ s, cyl K w \ hitSet K p H m w := by
  rintro x ⟨hx,bad⟩
  by_cases h : x ∈ covered K s
  · obtain ⟨w,hw,hxw⟩ := covered_iff.mp h
    obtain ⟨v,rfl⟩ := sub w hw
    have len := time _ hw
    rw [List.length_append] at len
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨_,hw,hxw,?_⟩)
    rintro ⟨z,l,e,hz⟩
    apply bad
    refine ⟨v++z,?_,?_,?_⟩
    · rw [List.length_append]
      omega
    · rwa [← List.append_assoc]
    · rwa [← List.append_assoc]
  · exact Or.inl ⟨hx,h⟩

theorem Centered.look_ahead (k : Attractor K) (c : Centered p) (H : ℝ)
    (hm : 0 < m) (sub : Below u s) (time : ByDepth n s) :
    √(m:ℝ) * (mass p u * live p H (n+m) u -
      (source k c.1).real (cyl K u \ covered K s)) ≤ 3605*exp H*price s := by
  let event := fun w : Path => cyl K w \ hitSet K p H m w
  have a := measureReal_mono (μ := source k c.1)
    (charge_subset (K := K) p H m sub time)
  rw [live_measure] at a
  have b := measureReal_biUnion_finset_le (μ := source k c.1) s event
  have d := (a.trans (measureReal_union_le _ _)).trans (add_le_add le_rfl b)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr d) (sqrt_nonneg _))
  rw [Finset.mul_sum,price,Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ => c.payment k hm w H)

end Critical.Cantor.Walk
