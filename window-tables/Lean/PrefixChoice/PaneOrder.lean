module
public import PrefixChoice.PaneLocal

/-!
# Time order with arbitrary tie breaking
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {V : Type} {S : Finset V} {τ : V → ℕ}

structure OrderBook (S : Finset V) (τ : V → ℕ) where
  pos : V → ℕ
  bound : ∀ x ∈ S, pos x < #S
  advance : ∀ x ∈ S, ∀ y ∈ S, τ x < τ y → pos x < pos y
  unique : Set.InjOn pos ↑S

noncomputable def tie (S : Finset V) (τ : V → ℕ) (x : V) :=
  τ x * #S + if h : x ∈ S then (S.equivFin ⟨x,h⟩).val else 0

theorem tie_lt {x y : V} (hx : x ∈ S) (he : τ x < τ y) : tie S τ x < tie S τ y := by
  have hh := Nat.mul_le_mul_right #S he
  rw [Nat.succ_mul] at hh
  have := (S.equivFin ⟨x,hx⟩).isLt
  unfold tie
  rw [dite_eq_left hx]
  omega

theorem tie_unique (S : Finset V) (τ : V → ℕ) : Set.InjOn (tie S τ) ↑S := by
  intro x hx y hy he
  rcases lt_trichotomy (τ x) (τ y) with h|h|h
  · exact absurd he (tie_lt hx h).ne
  · have he' : S.equivFin ⟨x,hx⟩ = S.equivFin ⟨y,hy⟩ := by
      apply Fin.ext
      unfold tie at he
      rw [h,dite_eq_left (show x ∈ S from hx),dite_eq_left (show y ∈ S from hy)] at he
      exact Nat.add_left_cancel he
    exact congrArg Subtype.val (S.equivFin.injective he')
  exact absurd he (tie_lt hy h).ne'

noncomputable def timetable (S : Finset V) (τ : V → ℕ) : OrderBook S τ := by
  let R (x : V) := S.filter fun y => tie S τ y < tie S τ x
  have hp (x) (hx : x ∈ S) : x ∉ R x := fun h => lt_irrefl _ (mem_filter.mp h).2
  have hs (x) (hx : x ∈ S) (y) (he : tie S τ x < tie S τ y) : #(R x) < #(R y) := by
    apply card_lt_card
    refine ⟨?_,fun h => hp x hx (h (mem_filter.mpr ⟨hx,he⟩))⟩
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1,h2.trans he⟩
  refine ⟨fun x => #(R x),?_,fun x hx y _ he => hs x hx y (tie_lt hx he),?_⟩
  · intro x hx
    exact card_lt_card ⟨filter_subset _ _,fun h => hp x hx (h hx)⟩
  intro x hx y hy he
  rcases lt_trichotomy (tie S τ x) (tie S τ y) with h|h|h
  · exact absurd he (hs x hx y h).ne
  · exact tie_unique S τ hx hy h
  exact absurd he (hs y hy x h).ne'

namespace OrderBook
variable (o : OrderBook S τ) (f : V → Y → α) (a : α)

noncomputable def write (j : ℕ) : Y → α :=
  if h : ∃ x ∈ S, o.pos x = j then f h.choose else fun _ => a

theorem at_col {x} (hx : x ∈ S) : o.write f a (o.pos x) = f x := by
  have he : ∃ y ∈ S, o.pos y = o.pos x := ⟨x,hx,rfl⟩
  rw [write,dite_eq_left he,o.unique he.choose_spec.1 hx he.choose_spec.2]

theorem at_earlier {x} (hx : x ∈ S) {u v : Y} (he : ∀ y ∈ S, τ y < τ x → f y u = f y v)
    (ht : ∀ y ∈ S, τ y = τ x → y = x) (hj : j < o.pos x) :
    o.write f a j u = o.write f a j v := by
  unfold write
  split
  · next h =>
    obtain ⟨hy,hp⟩ := h.choose_spec
    apply he _ hy
    rcases lt_trichotomy (τ h.choose) (τ x) with hlt|heq|hgt
    · exact hlt
    · have := congrArg o.pos (ht _ hy heq)
      omega
    have := o.advance _ hx _ hy hgt
    omega
  rfl

end OrderBook

end PrefixChoice.Window.Game
