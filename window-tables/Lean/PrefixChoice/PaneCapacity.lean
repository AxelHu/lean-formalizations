module
public import PrefixChoice.PaneSingle

/-!
# The capacity recurrence away from the transition
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- Sum of the first k maximal loads when each older pair of
symbols and the exterior marker are charged at their full price. -/
def capacity (p k : ℕ) := 2*k + (2^k-1)*(p-3)

theorem capacity_zero (p : ℕ) : capacity p 0 = 0 := by simp [capacity]

theorem capacity_min (p k : ℕ) : 2*k ≤ capacity p k := Nat.le_add_right _ _

theorem capacity_step (hp : 3 ≤ p) (k : ℕ) :
    capacity p (k+1) + 1 + 2*k = p + 2*capacity p k := by
  have hh : 2^(k+1)-1 = 2*(2^k-1)+1 := by
    rw [pow_succ]
    have : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  unfold capacity
  rw [hh,Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

theorem capacity_mono (hp : 3 ≤ p) : Monotone (capacity p) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have := capacity_step hp k
  have := capacity_min p k
  omega

/-- The number of occupied shells in the strict exterior. -/
def occupied (J : Finset Slot) (i : ℕ) := (old J i).image Prod.fst

theorem occupied_le (hb : ∀ x ∈ J, x.1 ≤ h) (i : ℕ) : #(occupied J i) ≤ h-i := by
  rw [← card_range (h-i)]
  apply card_le_card_of_injOn fun k => k-(i+1)
  · intro k hk
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hk
    obtain ⟨hm,hl⟩ := mem_filter.mp hv
    have := hb v hm
    exact mem_range.mpr (show k-(i+1) < h-i by omega)
  intro x hx y hy he
  have aux (a) (ha : a ∈ occupied J i) : i < a := by
    obtain ⟨_,hv,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hv).2
  have := aux x hx
  have := aux y hy
  change x-(i+1) = y-(i+1) at he
  omega

theorem price_occupied [DecidableEq Y] (f : Token → Y) (e : Token) (J : Finset Slot) (i : ℕ) :
    #((seen e J i).image f) ≤ 1 + 2 * #(occupied J i) := by
  refine card_image_le.trans ((card_insert_le _ _).trans ?_)
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm,Nat.add_comm]
  exact le_rfl

theorem Challenge.bounds (hc : Challenge H t r d h e J) (x) (hx : x ∈ J) : x.1 ≤ h := by
  have := (hc.slots _ hx).2.1
  have := hc.levels
  omega

/-- The lowest occupied shell above i. -/
theorem next_shell (hn : (occupied J i).Nonempty) :
    ∃ j, i < j ∧ (here J j).Nonempty ∧ #(old J i) = #(old J j) + #(here J j) ∧
      #(occupied J i) = #(occupied J j) + 1 := by
  let j := (occupied J i).min' hn
  have hj : j ∈ occupied J i := min'_mem _ _
  obtain ⟨v,hv,he⟩ := mem_image.mp hj
  obtain ⟨hv',hl⟩ := mem_filter.mp hv
  have hlt : i < j := he ▸ hl
  have hs : old J i = old J j ∪ here J j := by
    ext x
    simp only [old,here,mem_filter,mem_union]
    constructor
    · rintro ⟨hx,h1⟩
      have he' : j ≤ x.1 := min'_le _ _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hx,h1⟩))
      exact he'.eq_or_lt.elim (fun e => .inr ⟨hx,e⟩) (fun g => .inl ⟨hx,g⟩)
    grind
  have hd : Disjoint (old J j) (here J j) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hx).2.ne (mem_filter.mp hy).2
  have hne : (here J j).Nonempty := ⟨v,mem_filter.mpr ⟨hv',he.symm⟩⟩
  refine ⟨j,hlt,hne,by rw [hs,card_union_of_disjoint hd],?_⟩
  have hx : occupied J i = insert j (occupied J j) := by
    unfold occupied
    rw [hs,image_union]
    ext k
    simp only [mem_union,mem_insert]
    have hh : k ∈ (here J j).image Prod.fst ↔ k = j := by
      constructor
      · intro hk
        obtain ⟨x,hk',rfl⟩ := mem_image.mp hk
        exact (mem_filter.mp hk').2.symm
      rintro rfl
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv',he.symm⟩,he⟩
    rw [hh,or_comm]
  have hn' : j ∉ occupied J j := by
    intro hx'
    obtain ⟨x,hx'',he'⟩ := mem_image.mp hx'
    exact (mem_filter.mp hx'').2.ne he'.symm
  rw [hx,card_insert_of_notMem hn']

end PrefixChoice.Window.Game
