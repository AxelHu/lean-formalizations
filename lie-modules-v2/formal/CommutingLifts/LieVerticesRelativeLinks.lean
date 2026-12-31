module
public import CommutingLifts.LieVerticesRelativeReduction

/-!
# Clearing a minimal vertex by filling its strict upper link
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

namespace Simplicial

variable {P A : Type} [PartialOrder P] [AddCommGroup A] {S T W : Set P}
    {x y z : P} {a b : List P} {n : ℕ} {f g : List P → A}


variable [Fintype P] {B : Set P}

def Solves (A : Type) [AddCommGroup A] (n : ℕ) (S : Set P) :=
  ∀ ⦃f⦄, f ∈ Chains A S n → deletion f = 0 →
    ∃ g ∈ Chains A S (n+1), deletion g = f

theorem Solves.of_move (hs : S ⊆ B) (h : Moves A n B B S) (ht : Solves A n S) :
    Solves A n B := by
  intro f hf hd
  obtain ⟨g,hg,hw⟩ := h hf hd
  have hz : deletion (f - deletion g) = 0 := by
    rw [deletion_sub,hd,(ordered_flag B).square hg,sub_zero]
  obtain ⟨u,hu,he⟩ := ht hw hz
  refine ⟨u+g,Submodule.add_mem _ (chains_mono hs hu) hg,?_⟩
  rw [deletion_add,he,sub_add_cancel]

omit [PartialOrder P] in
theorem deletion_cons (x : P) (f : List P → A) (a : List P) :
    deletion f (x::a) = (∑ z : P, f (z::x::a)) - deletion (fun b => f (x::b)) a := by
  rw [deletion,sum_range_succ']
  simp [List.take_succ_cons,List.drop_succ_cons,pow_succ,deletion,sub_eq_add_neg,add_comm]

theorem upper_cycle (hf : f ∈ Chains A S (n+1)) (hd : deletion f = 0)
    (hx : ∀ z ∈ S, ¬ z < x) :
    (fun a => f (x::a)) ∈ Chains A (S ∩ Set.Ioi x) n ∧
      deletion (fun a => f (x::a)) = 0 := by
  constructor
  · intro a hn
    obtain ⟨ha,hl⟩ := hf hn
    obtain ⟨_,ht,hb⟩ := flag_cons.mp ha
    exact ⟨⟨hb.1,fun z h => ⟨hb.2 z h,ht z h⟩⟩,Nat.succ.inj hl⟩
  funext a
  have he := congrFun hd (x::a)
  have hz (z : P) : f (z::x::a) = 0 := by
    by_contra hn
    obtain ⟨hh,ht,_⟩ := flag_cons.mp (hf hn).1
    exact hx z hh (ht x (by simp))
  rw [deletion_cons] at he
  simpa [hz] using he

omit [Fintype P] in
theorem extend_head (hx : x ∈ S) (hg : g ∈ Chains A (S ∩ Set.Ioi x) n) :
    prepend x g ∈ Chains A S (n+1) := by
  intro a hn
  cases a with
  | nil => exact (hn rfl).elim
  | cons z a =>
    by_cases he : z = x
    · subst z
      have hh : g a ≠ 0 := by simpa [prepend] using hn
      obtain ⟨⟨ha,hw⟩,hl⟩ := hg hh
      exact ⟨flag_cons.mpr ⟨hx,fun v h => (hw v h).2,ha,fun v h => (hw v h).1⟩,
        congrArg Nat.succ hl⟩
    exact (hn (by simp [prepend,he])).elim

theorem remove_minimal (hb : S ⊆ B) (hm : x ∈ S) (hx : ∀ z ∈ S, ¬ z < x)
    (hc : Solves A n (S ∩ Set.Ioi x)) : Moves A (n+1) B S (S \ {x}) := by
  intro f hf hd
  obtain ⟨ht,hz⟩ := upper_cycle hf hd hx
  obtain ⟨g,hg,he⟩ := hc ht hz
  let w := -(prepend x g)
  have hw : w ∈ Chains A S (n+1+1) := Submodule.neg_mem _ (extend_head hm hg)
  refine ⟨w,chains_mono hb hw,?_⟩
  have hr := Submodule.sub_mem _ hf ((ordered_flag S).previous hw)
  intro a hn
  obtain ⟨ha,hl⟩ := hr hn
  refine ⟨⟨ha.1,fun z hz => ⟨ha.2 z hz,?_⟩⟩,hl⟩
  intro heq
  have hxa : x ∈ a := (show z=x from heq) ▸ hz
  cases a with
  | nil => contradiction
  | cons y b =>
    obtain ⟨hy,hy',_⟩ := flag_cons.mp ha
    rcases List.mem_cons.mp hxa with hh|hh
    · subst y
      have hz : g (x::b) = 0 := by
        by_contra h
        exact lt_irrefl x (((hg h).1.2 x (by simp)).2)
      have hneg : deletion w = -deletion (prepend x g) :=
        map_neg (boundary ℤ A P) _
      exact hn (by rw [hneg,deletion_prefix,he]; simp [prepend,hz])
    · exact hx y hy (hy' x hh)

end Simplicial

end
end CommutingLifts.LieVertices.Relative
