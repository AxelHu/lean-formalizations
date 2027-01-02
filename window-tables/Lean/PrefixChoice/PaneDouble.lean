module
public import PrefixChoice.PaneCode

/-!
# Doubling a code without reopening any earlier test
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


namespace Round
variable {D : Finset Token} {g : ℕ → ℕ → α} {l s : ℕ} (R : Round H K m l)

def attach (n : ℕ) (g : ℕ → ℕ → α) (x : Token) (i : ℕ) :=
  if i < n then g x.1 i else R.add x (i-n)

theorem firstPart (n : ℕ) (g : ℕ → ℕ → α) (x : Token) (hi : i < n) :
    R.attach n g x i = g x.1 i := ite_eq_left hi

theorem secondPart (n : ℕ) (g : ℕ → ℕ → α) (x : Token) (i : ℕ) :
    R.attach n g x (n+i) = R.add x i := by
  simp only [attach,not_lt.mpr (Nat.le_add_right n i),ite_false,Nat.add_sub_cancel_left]

theorem separated_twins (hs : Twins D s) (hu : s < m)
    (hp : Separated D (R.attach n g) j) : n + R.pos s < j := by
  by_contra! hh
  have he : (s,false) = (s,true) := by
    apply hp _ hs.1 _ hs.2
    intro i hi
    by_cases hl : i < n
    · rw [R.firstPart _ _ _ hl,R.firstPart _ _ _ hl]
    exact (ite_eq_right hl).trans
      ((R.early s hu (i-n) (by omega)).trans (ite_eq_right hl).symm)
  simp at he

theorem unique (hc : Code H (range m) g K n) (hm : inside D m) :
    Separated D (R.attach n g) (n+l) := by
  intro x hx y hy he
  have hh : x.1 = y.1 := by
    apply hc.unique _ (mem_range.mpr (hm _ hx)) _ (mem_range.mpr (hm _ hy))
    intro i hi
    have hi' := he i (by omega)
    rwa [R.firstPart _ _ _ hi,R.firstPart _ _ _ hi] at hi'
  have ht := he (n+R.pos x.1) (Nat.add_lt_add_left (R.bound _ (hm _ hx)) n)
  rw [R.secondPart,R.secondPart] at ht
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,u⟩
  change a = b at hh
  subst b
  have hne := R.split a (hm _ hx)
  cases c <;> cases u
  · rfl
  · exact absurd ht hne
  · exact absurd ht hne.symm
  rfl

theorem before_cap (hc : Code H (range m) g K n) (hm : inside D m)
    (hp : Separated D (R.attach n g) j) (hl : Lit H D (R.attach n g) j)
    (ha : Set.InjOn (Prod.fst : Token → ℕ) ↑D) : #D ≤ K := by
  have hh : D.image Prod.fst ⊆ range m := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hm _ hv)
  rw [← card_image_iff.mpr ha]
  apply hc.local_cap (min n j) (min_le_left _ _) _ hh
  · by_cases hj : j ≤ n
    · rw [min_eq_right hj]
      intro a h1 b h2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
      intro he
      apply congrArg Prod.fst (hp _ hx _ hy ?_)
      intro i hi
      rw [R.firstPart _ _ _ (hi.trans_le hj),R.firstPart _ _ _ (hi.trans_le hj)]
      exact he i hi
    rw [min_eq_left (le_of_not_ge hj)]
    intro a h1 b h2 he
    exact hc.unique a (hh h1) b (hh h2) he
  intro i hi
  have hin := hi.trans_le (min_le_left _ _)
  have h1 := hl i (hi.trans_le (min_le_right _ _))
  rw [image_image]
  have he : (fun x => R.attach n g x i) = fun x => g x.1 i :=
    funext fun x => R.firstPart _ _ _ hin
  rw [he] at h1
  exact h1

theorem extend (hc : Code H (range m) g K n) :
    Code H (range m ×ˢ (univ : Finset Bool)) (R.attach n g) K (n+l) := by
  let U := range m ×ˢ (univ : Finset Bool)
  have hm : inside U m := fun _ hx => mem_range.mp (mem_product.mp hx).1
  refine ⟨R.unique hc hm,?_⟩
  intro j _ D hd hp hl
  have hm' : inside D m := fun _ hx => hm _ (hd hx)
  rcases latest_or D with h|⟨s,hs⟩
  · exact R.before_cap hc hm' hp hl h
  apply R.cap D hm' _ hs
  have hj := R.separated_twins hs.1 (hm' _ hs.1.1) hp
  intro i hi
  have hr := hl (n+i) (by omega)
  simpa only [secondPart] using hr

include R in
theorem twice (hc : Code H (range m) g K n) (hm : 0 < m) :
    ∃ e, Code H (range (m*2)) e K (n+l) := by
  apply (R.extend hc).enumerate _ (by omega)
  rw [card_product,card_range,card_univ,Fintype.card_bool]

end Round

end PrefixChoice.Window.Game
