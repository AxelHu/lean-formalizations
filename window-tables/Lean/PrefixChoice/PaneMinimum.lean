module
public import PrefixChoice.PaneLinear

/-!
# The least price with a closed table
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {q g c : ℕ}

/-- The zero height is used if even the first positive level does not fit. -/
def FitsHeight (q n g h : ℕ) :=
  (h = 0 ∨ clock q g (h+1) ≤ n) ∧ n < clock q g (h+2)

def Admitted (H : α → X → Prop) (r d q n g : ℕ) :=
  1 ≤ g ∧ ∃ h, FitsHeight q n g h ∧ ∃ t : Chart α (clock q g), Closed H t r d h

theorem find_height (hq : 2 ≤ q) (hg : 1 ≤ g) (n : ℕ) : ∃ h, FitsHeight q n g h := by
  have he : ∃ k, n < clock q g (k+2) :=
    ⟨n,lt_of_lt_of_le (show n < n+2 by omega) ((clock_strict hq hg).id_le (n+2))⟩
  let h := Nat.find he
  refine ⟨h,?_,Nat.find_spec he⟩
  rcases Nat.eq_zero_or_pos h with hz|hp
  · exact .inl hz
  right
  have hu : clock q g (h-1+2) ≤ n := le_of_not_gt
    (Nat.find_min he (show h-1 < h by omega))
  rwa [show h-1+2 = h+1 by omega] at hu

theorem no_shell (hd : 2 ≤ d) (hx : t.last (0,false) ≠ t.last (0,true)) :
    Closed H t r d 0 := by
  refine ⟨hx,?_⟩
  intro e J hc
  have := hc.count
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #J by omega)
  have := hc.slots x hx
  have := hc.levels
  omega

theorem free_zero [Fintype α] (hq : 2 ≤ Fintype.card α) (hd : 2 ≤ d) (w : ℕ → ℕ) :
    ∃ t : Chart α w, Closed H t r d 0 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨x,y,hxy⟩ := exists_pair_ne α
  let t : Chart α w := ⟨fun e => if e.2 then y else x,fun _ _ _ => x⟩
  exact ⟨t,no_shell hd hxy⟩

theorem first_price [Fintype α] (he : Fintype.card α = q)
    (hq : 2 ≤ q) (hd : 2 ≤ d) (n : ℕ) : Admitted H r d q n (n+1) := by
  refine ⟨Nat.succ_pos _,0,⟨.inl rfl,?_⟩,free_zero (by omega) hd _⟩
  rw [clock]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

variable [Fintype α] {T : Finset (ℕ → α)}

theorem rejected (he : Fintype.card α = q) (hq : 2 ≤ q) (hg : 1 ≤ g)
    (hm : Mesh H (d+p)) (hd : 2 ≤ d) (hn : ¬Admitted H (d+p) d q n g)
    (hc : Capped H T (d+p+d-1) n) :
    g*#(nodes T n) ≤ 12*(d+p)*n := by
  obtain ⟨h,hh⟩ := find_height hq hg n
  have hu : clock q g (h+1) ≤ n := by
    rcases hh.1 with hz|hz
    · subst h
      exact False.elim (hn ⟨hg,0,hh,free_zero (by omega) hd _⟩)
    exact hz
  exact density he hq hg hd hm hu (fun ht => hn ⟨hg,h,hh,ht⟩) hc

end PrefixChoice.Window.Game
