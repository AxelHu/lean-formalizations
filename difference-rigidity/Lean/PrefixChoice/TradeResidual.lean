module
public import PrefixChoice.TradeIsland

/-!
# Removing paired components while retaining all word counts
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {T D : Board U} {s t z : ℤ} {a b w : RouteWord U}

variable {P Q A B : Finset ℤ}

structure Closed (T : Board U) (P : Finset ℤ) : Prop where
  inside : P ⊆ T.places
  step : ∀ s ∈ P, ∀ w, can T s w → finish T s w ∈ P

theorem everything (T : Board U) : Closed T T.places := ⟨Subset.rfl,fun _ _ _ h => arrive h⟩

theorem Closed.component (h : Closed T P) (hs : s ∈ P) : island T s ⊆ P := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_island.mp hy
  exact h.step _ hs _ ha

theorem stays (T : Board U) (s : ℤ) : Closed T (island T s) :=
  ⟨fun _ hz => inside hz,fun _ hz _ hw => follow hz hw⟩

theorem Closed.diff (hp : Closed T P) (ha : Closed T A) : Closed T (P \ A) := by
  refine ⟨sdiff_subset.trans hp.inside,?_⟩
  intro y hy a hw
  obtain ⟨h,h'⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨hp.step _ h _ hw,fun he => h' ?_⟩
  have hrev := ha.step _ he _ (reverse_can hw)
  rwa [reverse_finish] at hrev

theorem diff_freq (h : A ⊆ P) (T : Board U) (w : RouteWord U) :
    freq T (P \ A) w = freq T P w - freq T A w := by
  unfold freq
  rw [← card_sdiff_of_subset (filter_subset_filter (fun z => can T z w) h)]
  have he : (P \ A).filter (fun z => can T z w) =
      P.filter (fun z => can T z w) \ A.filter (fun z => can T z w) := by
    ext
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [he]

theorem agrees.diff (h : agrees T D P Q) (h' : agrees T D A B)
    (ha : A ⊆ P) (hb : B ⊆ Q) : agrees T D (P \ A) (Q \ B) := by
  intro w
  rw [diff_freq ha,diff_freq hb,h,h']

/-- Both the language at every root and transport to the new root
are retained, with a left inverse on the entire component. -/
structure Copies (T D : Board U) (P Q : Finset ℤ) (f g : ℤ → ℤ) : Prop where
  maps : ∀ s ∈ P, f s ∈ Q
  undo : ∀ s ∈ P, g (f s) = s
  lang : ∀ s ∈ P, same T D s (f s)
  go : ∀ s ∈ P, ∀ w, can T s w → f (finish T s w) = finish D (f s) w

theorem same.copy (h : same T D s t) : Copies T D (island T s) (island D t)
    (transfer T D s t) (transfer D T t s) :=
  ⟨fun _ hz => h.here hz,fun _ hz => h.back_here hz,fun _ hz => h.next hz,
    fun _ hz _ hw => h.transports hz hw⟩

def mix (A : Finset ℤ) (f g : ℤ → ℤ) (i : ℤ) := if i ∈ A then f i else g i

theorem combine {f g u v : ℤ → ℤ}
    (hc : Closed T A) (h : Closed T P) (hb : B ⊆ Q)
    (h₁ : Copies T D A B f g) (h₂ : Copies T D (P \ A) (Q \ B) u v) :
    Copies T D P Q (mix A f u) (mix B g v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    by_cases ha : i ∈ A
    · rw [mix,ite_eq_left ha]
      exact hb (h₁.maps _ ha)
    rw [mix,ite_eq_right ha]
    exact (mem_sdiff.mp (h₂.maps _ (mem_sdiff.mpr ⟨hi,ha⟩))).1
  · intro i hi
    by_cases ha : i ∈ A
    · rw [mix,mix,ite_eq_left ha,ite_eq_left (h₁.maps _ ha),h₁.undo _ ha]
    have hd := mem_sdiff.mpr ⟨hi,ha⟩
    rw [mix,mix,ite_eq_right ha,ite_eq_right (mem_sdiff.mp (h₂.maps _ hd)).2,h₂.undo _ hd]
  · intro i hi
    by_cases ha : i ∈ A
    · rw [mix,ite_eq_left ha]
      exact h₁.lang _ ha
    rw [mix,ite_eq_right ha]
    exact h₂.lang _ (mem_sdiff.mpr ⟨hi,ha⟩)
  intro i hi a hw
  by_cases ha : i ∈ A
  · rw [mix,ite_eq_left (hc.step _ ha _ hw),mix,ite_eq_left ha,h₁.go _ ha _ hw]
  have hd := mem_sdiff.mpr ⟨hi,ha⟩
  have hx := (mem_sdiff.mp ((h.diff hc).step _ hd _ hw)).2
  rw [mix,ite_eq_right hx,mix,ite_eq_right ha,h₂.go _ hd _ hw]

end Route

end PrefixChoice.Trade
