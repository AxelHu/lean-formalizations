module
public import CommutingLifts.LieVerticesRelativeClearing

/-!
# Finite sequences of vertex removals in a common ambient complex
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

def Moves (A : Type) [AddCommGroup A] (n : ℕ) (B S T : Set P) :=
  ∀ ⦃f⦄, f ∈ Chains A S n → deletion f = 0 →
    ∃ g ∈ Chains A B (n+1), f - deletion g ∈ Chains A T n

theorem Moves.include (h : S ⊆ T) : Moves A n B S T := by
  intro f hf _
  exact ⟨0,Submodule.zero_mem _,by rw [deletion_zero,sub_zero]; exact chains_mono h hf⟩

theorem Moves.trans {U : Set P} (h : Moves A n B S T) (k : Moves A n B T U) :
    Moves A n B S U := by
  intro f hf hd
  obtain ⟨g,hg,hw⟩ := h hf hd
  have hz : deletion (f - deletion g) = 0 := by
    rw [deletion_sub,hd,(ordered_flag B).square hg,sub_zero]
  obtain ⟨u,hu,he⟩ := k hw hz
  exact ⟨g+u,Submodule.add_mem _ hg hu,by rwa [deletion_add,← sub_sub]⟩

theorem dominated (hb : S ⊆ B) (hy : y ∈ S) (hne : x ≠ y)
    (hc : ∀ a, flag S a → x ∈ a → ∀ z ∈ a, z ≤ y ∨ y ≤ z) :
    Moves A n B S (S \ {x}) := by
  intro f hf hd
  refine ⟨star S y f,chains_mono hb (star_mem hf y),?_⟩
  have hz := clear_star hf hd hy (fun a => x ∈ a)
    (fun _ h => (List.mem_erase_of_ne hne).mpr h)
    (fun _ _ _ h => (insert_mem ..).mpr (Or.inr h)) hc
  have hr := Submodule.sub_mem _ hf ((ordered_flag S).previous (star_mem hf y))
  intro a hn
  obtain ⟨⟨ha,hw⟩,hl⟩ := hr hn
  refine ⟨⟨ha,fun z h => ⟨hw z h,?_⟩⟩,hl⟩
  exact fun he => hn (hz a ((show z = x from he) ▸ h))

theorem cone_fill (hf : f ∈ Chains A S n) (hd : deletion f = 0) (hy : y ∈ S)
    (hc : ∀ z ∈ S, z ≤ y ∨ y ≤ z) :
    ∃ g ∈ Chains A S (n+1), deletion g = f := by
  refine ⟨star S y f,star_mem hf y,?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  exact funext fun a => clear_star hf hd hy (fun _ => True) (by simp) (by simp)
    (fun _ h _ z hz => hc z (h.2 z hz)) a trivial

omit [PartialOrder P] in
theorem card_drop (h : W ⊂ S) :
    (univ.filter (fun x : P => x ∈ W)).card < (univ.filter (fun x => x ∈ S)).card := by
  apply card_lt_card
  constructor
  · exact fun _ hw => mem_filter.mpr ⟨mem_univ _,h.1 (mem_filter.mp hw).2⟩
  intro he
  exact h.2 fun x hx => (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ x,hx⟩))).2

theorem reduction (ht : T ⊆ S)
    (h : ∀ W, T ⊆ W → W ⊆ S → (W \ T).Nonempty →
      ∃ x ∈ W \ T, Moves A n B W (W \ {x})) : Moves A n B S T := by
  suffices ∀ k : ℕ, ∀ W : Set P, T ⊆ W → W ⊆ S →
      (univ.filter (fun x : P => x ∈ W)).card = k → Moves A n B W T from
    this _ _ ht Set.Subset.rfl rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hw hs hk
    by_cases hh : W ⊆ T
    · exact Moves.include hh
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hh
    obtain ⟨x,⟨hx,hx'⟩,hm⟩ := h W hw hs ⟨y,hy,hn⟩
    apply hm.trans
    refine ih _ ?_ (W \ {x}) (fun z hz => ⟨hw hz,fun e => hx' ((show z=x from e) ▸ hz)⟩)
      (fun _ hz => hs hz.1) rfl
    rw [← hk]
    exact card_drop ⟨fun _ h => h.1,fun e => (e hx).2 rfl⟩

end Simplicial

end
end CommutingLifts.LieVertices.Relative
