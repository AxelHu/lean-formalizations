import CoverCharge

/-! Below the price of the starting word one can always pass
to a child where the relative budget decreases by a fixed factor. -/
noncomputable section
namespace Critical.Cantor.Walk
open Tree
open scoped Classical

variable {p a : ℝ} {K : Set Point} {u : Path} {s : Finset Path} {n : ℕ}

def onSide (s : Finset Path) (u : Path) (i : Bool) :=
  s.filter (fun w => ∃ v : Path, w = u ++ (i::v))

theorem onSide_spec (s : Finset Path) (u : Path) (i : Bool) :
    Below (u++[i]) (onSide s u i) ∧ onSide s u i ⊆ s := by
  refine ⟨?_,Finset.filter_subset _ _⟩
  intro w hw
  obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp hw).2
  exact ⟨v,by simp⟩

theorem prices_split (s : Finset Path) (u : Path) :
    price (onSide s u false) + price (onSide s u true) ≤ price s := by
  unfold price onSide
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  split
  · rename_i h
    obtain ⟨v,rfl⟩ := h
    simp
  · simp only [zero_add]
    split
    · exact le_rfl
    · exact (size_pos w).le

theorem side_not_lost (k : Attractor K) (b : Below u s) (less : price s < size u)
    (i : Bool) : cyl K (u++[i]) \ covered K (onSide s u i) ⊆ cyl K u \ covered K s := by
  rintro x ⟨hx,fail⟩
  refine ⟨child_subset k u i hx,?_⟩
  intro seen
  obtain ⟨w,hw,hxw⟩ := covered_iff.mp seen
  obtain ⟨v,rfl⟩ := b w hw
  cases v with
  | nil =>
    rw [List.append_nil] at hw
    exact (not_le.mpr less) (Finset.single_le_sum (f := size)
        (fun w _ => (size_pos w).le) hw)
  | cons j v =>
    have near : x ∈ cyl K (u++[j]) := by
      rw [show u++j::v = (u++[j])++v by simp,append_cyl] at hxw
      obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hxw
      exact ⟨_,k.in_word v hy,rfl⟩
    have e : i = j := by
      have eq := label_unique k (by simp) hx near
      simpa using eq
    subst j
    exact fail (covered_iff.mpr ⟨_,Finset.mem_filter.mpr ⟨hw,⟨v,rfl⟩⟩,hxw⟩)

theorem cheap_side (a0 : 0 ≤ a) (bound : price s ≤ a*size u) :
    ∃ i : Bool, price (onSide s u i) ≤ (a*(5/6))*size (u++[i]) := by
  by_contra! bad
  have l (i : Bool) := mul_le_mul_of_nonneg_left (size_step u i).1 a0
  linarith only [bad true,bad false,l true,l false,prices_split s u,bound]

end Critical.Cantor.Walk
