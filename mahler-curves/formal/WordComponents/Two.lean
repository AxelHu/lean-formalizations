import WordComponents.Combine
import WordComponents.PairRates

/-! Exactly two complete word equations suffice to preserve every
partition on a set with infinitely many first coordinates, provided some
nontrivial word equation already holds on the set. Repetition is allowed. -/

noncomputable section
namespace WordComponents
open Polynomial Filter
open scoped Polynomial Topology
variable {Z : Region} {n : ℕ}

def Two (R : Region) : Prop := ∃ U V : Region, Whole U ∧ Whole V ∧ R = U ∩ V

def badBase (e : Eqn) (Z : Region) : Set ℝ :=
  {x | x ∈ Set.Ioo 0 1 ∧ (∀ y, e.atPoint x y = 0) ∧
    ∃ y, ∃ f : Eqn, f.onSet Z ∧ f.atPoint x y ≠ 0}

theorem second_equation (e : Eqn) (hn : e.u ≠ e.v) (Z : Region) :
    ∃ f : Eqn, f.onSet Z ∧ ∀ x ∈ badBase e Z, ∃ y, f.atPoint x y ≠ 0 := by
  have ht : (badBase e Z).Finite :=
    (e.finite_exceptional hn).subset (fun _ hx => hx.2.1)
  choose y hy using fun x (hx : x ∈ badBase e Z) => hx.2.2
  let g : badBase e Z → ℝ × ℝ := fun x => (x.val,y x.val x.property)
  letI : Finite (badBase e Z) := ht
  have hT : (Set.range g).Finite := Set.finite_range g
  have hd : Domain (Set.range g) := by
    rintro _ ⟨x,rfl⟩
    exact x.property.1
  have hw : ∀ z ∈ Set.range g, ∃ f : Eqn, f.onSet Z ∧ f.atPoint z.1 z.2 ≠ 0 := by
    rintro _ ⟨x,rfl⟩
    exact hy x.val x.property
  obtain ⟨f,hf,hg⟩ := avoid_finite (Set.range g) hT hd hw
  exact ⟨f,hf,fun x hx => ⟨y x hx,hg _ (Set.mem_range_self (f := g) ⟨x,hx⟩)⟩⟩

def Eqn.sol (e : Eqn) : Region := fullSet e.u e.v

theorem Eqn.solve (e : Eqn) (z : ℝ × ℝ) :
    z ∈ e.sol ↔ z.1 ∈ Set.Ioo 0 1 ∧ e.atPoint z.1 z.2 = 0 := by
  simp [sol,fullSet,atPoint,sub_eq_zero]

theorem Eqn.contains (e : Eqn) (hd : Domain Z) (he : e.onSet Z) :
    Z ⊆ e.sol := fun z hz => (e.solve z).mpr ⟨hd _ hz,he _ hz⟩

theorem Eqn.two (e f : Eqn) (hn : e.u ≠ e.v) : Two (e.sol ∩ f.sol) := by
  have he : Whole e.sol := ⟨e.n,e.u,e.v,hn,rfl⟩
  by_cases h : f.u = f.v
  · refine ⟨e.sol,e.sol,he,he,?_⟩
    ext z
    simp [Eqn.sol,fullSet,h]
    tauto
  · exact ⟨e.sol,f.sol,he,⟨f.n,f.u,f.v,h,rfl⟩,rfl⟩

theorem two_equations (hZ : Broad Z) (hd : Domain Z) (e : Eqn)
    (hn : e.u ≠ e.v) (he : e.onSet Z) :
    ∃ R : Region, Two R ∧ Z ⊆ R ∧ ∀ a : Eqn, a.onSet Z → a.onSet R := by
  obtain ⟨f,hf,hw⟩ := second_equation e hn Z
  refine ⟨_,e.two f hn,Set.subset_inter (e.contains hd he) (f.contains hd hf),?_⟩
  intro a ha z hz
  obtain ⟨hx,h₁⟩ := (e.solve z).mp hz.1
  have h₂ := ((f.solve z).mp hz.2).2
  by_cases h : ∀ y, e.atPoint z.1 y = 0
  · by_contra h'
    obtain ⟨y,hy⟩ := hw z.1 ⟨hx,h,z.2,a,ha,h'⟩
    exact h' (at_other hZ hf ha hy h₂)
  · obtain ⟨y,hy⟩ := not_forall.mp h
    exact at_other hZ he ha hy h₁

theorem onSet_iff (u v : PairWord n) :
    (Eqn.mk n u v).onSet Z ↔ observe Z u = observe Z v := by
  constructor
  · intro h
    funext z
    exact sub_eq_zero.mp (h _ z.property)
  · intro h z hz
    exact sub_eq_zero.mpr (congrFun h ⟨z,hz⟩)

theorem two_partitions (hZ : Broad Z) (hd : Domain Z) {u v : PairWord n}
    (hn : u ≠ v) (he : observe Z u = observe Z v) :
    ∃ R : Region, Two R ∧ Z ⊆ R ∧
      (∀ m (a b : PairWord m), observe R a = observe R b ↔ observe Z a = observe Z b) ∧
      H R = H Z ∧ rate R = rate Z := by
  obtain ⟨R,hR,hsub,h⟩ := two_equations hZ hd ⟨n,u,v⟩ hn ((onSet_iff u v).mpr he)
  have hp (m) (a b : PairWord m) : observe R a = observe R b ↔ observe Z a = observe Z b := by
    rw [← onSet_iff,← onSet_iff]
    exact ⟨fun ha z hz => ha z (hsub hz),h _⟩
  have hh : H R = H Z := funext fun m => info_equal (hp m)
  exact ⟨R,hR,hsub,hp,hh,by simp [rate,hh]⟩

end WordComponents
