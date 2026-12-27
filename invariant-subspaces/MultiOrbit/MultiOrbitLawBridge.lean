module
public import MultiOrbit.MultiOrbitActualGame
public import MultiOrbit.MultiOrbitMinimaxUncross
public import Mathlib.Data.Finsupp.Order

@[expose] public section

open scoped BigOperators
open Set
namespace DotExplore.MultiOrbit
variable {S T I : Type*}

/-- Push-forward of an actual finite law preserves all expectations,
including when several representatives coincide. -/
theorem expect_map (a : T→ℝ) (f : S→T) (p : S→₀ℝ) :
    lawExpect a (p.mapDomain f)=lawExpect (a∘f) p := by
  unfold lawExpect
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  exact Finsupp.sum_mapDomain_index (fun _=>zero_smul _ _) (fun _ _ _=>add_smul _ _ _)

theorem isLaw_map (f : S→T) (p : S→₀ℝ) (hp : IsLaw p) : IsLaw (p.mapDomain f) := by
  refine ⟨fun x=>?_,?_⟩
  · have h : 0≤p := hp.1
    exact Finsupp.mapDomain_nonneg h x
  · rw [expect_map]
    exact hp.2

theorem lawExpect_support (a : S→ℝ) (p : S→₀ℝ) :
    lawExpect a p=∑ x∈p.support,p x*a x := by
  rw [lawExpect,Finsupp.linearCombination_apply]
  rfl

theorem expect_eq_on_support (p : S→₀ℝ) {a b : S→ℝ}
    (h : ∀ x∈p.support,a x=b x) : lawExpect a p=lawExpect b p := by
  rw [lawExpect_support,lawExpect_support]
  exact Finset.sum_congr rfl fun x hx=>by rw [h x hx]

theorem expect_le_on_support (p : S→₀ℝ) (hp : ∀ x,0≤p x) {a b : S→ℝ}
    (h : ∀ x∈p.support,a x≤b x) : lawExpect a p≤lawExpect b p := by
  rw [lawExpect_support,lawExpect_support]
  exact Finset.sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (h x hx) (hp x)

theorem expect_const (p : S→₀ℝ) (hp : IsLaw p) (c : ℝ) :
    lawExpect (fun _=>c) p=c := by
  rw [lawExpect_support,←Finset.sum_mul]
  have hh : ∑ x∈p.support,p x=1 := by simpa [lawExpect_support] using hp.2
  rw [hh,one_mul]

theorem expect_strict_on_support (p : S→₀ℝ) (hp : IsLaw p) {a b : S→ℝ}
    (h : ∀ x∈p.support,a x≤b x) (x : S) (hx : 0<p x) (hs : a x<b x) :
    lawExpect a p<lawExpect b p := by
  rw [lawExpect_support,lawExpect_support]
  apply Finset.sum_lt_sum
  · exact fun x hx=>mul_le_mul_of_nonneg_left (h x hx) (hp.1 x)
  · exact ⟨x,Finsupp.mem_support_iff.mpr hx.ne',mul_lt_mul_of_pos_left hs hx⟩

theorem expect_comm (p : S→₀ℝ) (q : T→₀ℝ) (f : S→T→ℝ) :
    lawExpect (fun s=>lawExpect (f s) q) p=
      lawExpect (fun t=>lawExpect (fun s=>f s t) p) q := by
  simp only [lawExpect_support,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem expect_support_index (p : S→₀ℝ) (a : S→ℝ) :
    lawExpect a p=∑ x : p.support,p x*a x := by
  classical
  rw [lawExpect_support]
  exact (Finset.sum_attach p.support (fun x=>p x*a x)).symm

variable [Fintype I]

noncomputable def finLaw (p : I→ℝ) : I→₀ℝ := Finsupp.equivFunOnFinite.symm p

theorem finLaw_apply (p : I→ℝ) (i : I) : finLaw p i=p i := rfl

theorem expect_finLaw (a : I→ℝ) (p : I→ℝ) :
    lawExpect a (finLaw p)=∑ i,p i*a i := by
  rw [lawExpect,Finsupp.linearCombination_apply,Finsupp.sum_fintype]
  · rfl
  · intro
    simp

theorem isLaw_finLaw (p : I→ℝ) (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) : IsLaw (finLaw p) := by
  refine ⟨hp,?_⟩
  rw [expect_finLaw]
  simpa using hn

/-- Exact saddle implies every positive primal support point is an
actual loss minimizer, not merely a mean minimizer. -/
theorem saddle_support_exact
    (f : T→S→ℝ) (α : ℝ) (p : T→₀ℝ) (q : S→₀ℝ)
    (hp : IsLaw p) (hq : IsLaw q)
    (hlo : ∀ x,α≤lawExpect (fun t=>f t x) p)
    (hhi : ∀ t∈p.support,lawExpect (f t) q≤α)
    (x : S) (hx : 0<q x) : lawExpect (fun t=>f t x) p=α := by
  have hl : α≤lawExpect (fun t=>f t x) p := hlo x
  by_contra hn
  have hstrict := lt_of_le_of_ne hl (Ne.symm hn)
  have h1:=expect_strict_on_support q hq (fun y _=>hlo y) x hx hstrict
  rw [expect_const q hq,←expect_comm] at h1
  have h2:=expect_le_on_support p hp.1 hhi
  rw [expect_const p hp] at h2
  exact (not_lt_of_ge h2) h1

end DotExplore.MultiOrbit

end
