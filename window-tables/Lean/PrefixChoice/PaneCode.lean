module
public import PrefixChoice.PaneRound

/-!
# Labelled rows, arbitrary final padding and the ordinary prefix cap
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {V Z : Type} {S : Finset V} {f : V → ℕ → α}

def Separated (S : Finset V) (f : V → ℕ → α) (n : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i < n, f x i = f y i) → x = y

def Lit (H : α → X → Prop) (S : Finset V) (f : V → ℕ → α) (j : ℕ) :=
  ∀ i < j, Visible H (S.image fun x => f x i)

structure Code (H : α → X → Prop) (S : Finset V) (f : V → ℕ → α) (K n : ℕ) : Prop where
  unique : Separated S f n
  local_cap : ∀ j ≤ n, ∀ D ⊆ S, Separated D f j → Lit H D f j → #D ≤ K

theorem Code.later (hc : Code H S f K n) (hn : n ≤ m) : Code H S f K m := by
  have hu (D) (hs : D ⊆ S) (j) (hj : n ≤ j) : Separated D f j := by
    intro x hx y hy he
    exact hc.unique _ (hs hx) _ (hs hy) (fun i hi => he i (hi.trans_le hj))
  refine ⟨hu _ (Subset.refl _) m hn,?_⟩
  intro j _ D hs hp hl
  rcases le_total j n with h|h
  · exact hc.local_cap j h D hs hp hl
  exact hc.local_cap n le_rfl D hs (hu D hs n le_rfl) (fun i hi => hl i (hi.trans_le h))

theorem Code.reindex [DecidableEq V] (hc : Code H S f K n) (P : Finset Z) (g : Z → V)
    (hg : ∀ x ∈ P, g x ∈ S) (hi : Set.InjOn g ↑P) :
    Code H P (f ∘ g) K n := by
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    exact hi hx hy (hc.unique _ (hg x hx) _ (hg y hy) he)
  intro j hj D hd hp hl
  rw [← card_image_iff.mpr (hi.mono (coe_subset.mpr hd))]
  apply hc.local_cap j hj
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hg _ (hd hx)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    intro he
    exact congrArg g (hp _ ha _ hb he)
  intro i hi'
  rw [image_image]
  exact hl _ hi'

theorem Code.enumerate [DecidableEq V] (hc : Code H S f K n) (hm : #S = m) (hp : 0 < m) :
    ∃ e, Code H (range m) e K n := by
  obtain ⟨v,hv⟩ := card_pos.mp (hm.symm ▸ hp : 0 < #S)
  let g (i : ℕ) := if hi : i < #S then (S.equivFin.symm ⟨i,hi⟩).val else v
  refine ⟨f ∘ g,hc.reindex (range m) g ?_ ?_⟩
  · intro i _
    unfold g
    split
    · exact Subtype.property _
    exact hv
  intro i hi j hj he
  have hi' : i < #S := by rw [hm]; exact mem_range.mp hi
  have hj' : j < #S := by rw [hm]; exact mem_range.mp hj
  simp only [g,dite_eq_left hi',dite_eq_left hj'] at he
  exact congrArg Fin.val (S.equivFin.symm.injective (Subtype.ext he))

theorem Code.actual [DecidableEq V] (hc : Code H S f K n) :
    Capped H (S.image f) K n ∧ #(nodes (S.image f) n) = #S := by
  have hu : Set.InjOn (seg n ∘ f) ↑S := by
    intro x hx y hy he
    exact hc.unique _ hx _ hy (fun i hi => congrFun he ⟨i,hi⟩)
  refine ⟨?_,by rw [nodes,image_image,card_image_iff.mpr hu]⟩
  intro j hj b
  let W := read H (S.image f) b
  have he (x : W) : ∃ a ∈ S, seg j (f a) = x.val := by
    have hx := (mem_filter.mp x.property).1
    unfold nodes at hx
    rw [image_image] at hx
    exact mem_image.mp hx
  choose a ha heq using he
  let D := univ.image a
  have hd : D ⊆ S := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact ha _
  have hin : Function.Injective a := by
    intro x y hxy
    exact Subtype.ext ((heq x).symm.trans (by rw [hxy,heq]))
  have hx : #D = #W := by rw [show D = univ.image a from rfl,
    card_image_of_injective _ hin,card_univ,Fintype.card_coe]
  change #W ≤ K
  rw [← hx]
  apply hc.local_cap j hj D hd
  · intro x hx y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    intro he'
    have h1 : seg j (f (a v)) = seg j (f (a u)) := funext fun i => he' i.val i.isLt
    rw [heq,heq] at h1
    exact congrArg a (Subtype.ext h1)
  intro i hi
  refine ⟨b ⟨i,hi⟩,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have h1 := (mem_filter.mp v.property).2
  rw [← heq] at h1
  exact h1 ⟨i,hi⟩

theorem Code.realize [DecidableEq V] (hc : Code H S f K n) :
    ∃ T, Capped H T K n ∧ #(nodes T n) = #S := ⟨S.image f,hc.actual⟩

end PrefixChoice.Window.Game
