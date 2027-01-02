module
public import PrefixChoice.PaneMerge

/-!
# One ordered profile through all inner cuts
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {a b L q : ℕ}

abbrev Profile (α : Type) (w : ℕ → ℕ) (i : ℕ) :=
  (Bool → α) × (∀ k : Fin i, Bool → Fin (w (k.val+1)) → α)

def profile (t : Chart α w) (i j : ℕ) : Profile α w i :=
  (fun u => t.last (j,u), fun k u => t.ink (k.val+1) (j,u))

def pool (q : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  q^(2+∑ a ∈ range i, w (a+1)*2)

theorem card_profile [Fintype α] (w : ℕ → ℕ) (i : ℕ) :
    Fintype.card (Profile α w i) = pool (Fintype.card α) w i := by
  unfold Profile
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_pi]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  rw [Fin.prod_univ_eq_prod_range (fun k => Fintype.card α ^ (w (k+1)*2)),
    prod_pow_eq_pow_sum,← pow_add,pool]

theorem pool_mono (hq : 1 ≤ q) (w : ℕ → ℕ) : Monotone (pool q w) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold pool
  rw [sum_range_succ]
  exact Nat.pow_le_pow_right hq (by omega)

theorem same_last (he : profile t j a = profile t j b) (u : Bool) :
    t.last (a,u) = t.last (b,u) := congrFun (congrArg Prod.fst he) u

theorem same_ink (he : profile t j a = profile t j b)
    (hi : 0 < i) (hu : i ≤ j) (u : Bool) : t.ink i (a,u) = t.ink i (b,u) := by
  cases i with
  | zero => omega
  | succ i => exact congrFun (congrFun (congrArg Prod.snd he) ⟨i,hu⟩) u

theorem Flight.pay (hs : Flight J b j L) (hi : 0 < i)
    (he : profile t j a = profile t j b)
    (hp : ∀ i, 0 < i → i ≤ L → ∀ u, t.ink i (j,u) = t.ink i (b,u)) :
    fee t (a,false) J i ≤ #J+1+2 := by
  rw [fee_iff]
  by_cases hl : i ≤ L
  · have hu := hl.trans hs.gap.le
    have hx := hs.absorb_pair (i := i) (e := (a,false)) (f := t.ink i)
      (same_ink he hi hu false) (hp i hi hl)
    have := hs.cash hi hl
    have := hs.localBound (i := i)
    omega
  have hh := hs.upperShells (lt_of_not_ge hl)
  by_cases hu : i ≤ j
  · have hx := hs.absorb_one (e := (a,false)) (f := t.ink i)
      (hu.trans_lt hs.outer) (same_ink he hi hu false)
    omega
  have := hh.2 (lt_of_not_ge hu)
  have := price_raw (t.ink i) (a,false) J i
  omega

theorem Flight.terminal (hs : Flight J b j L) (he : profile t j a = profile t j b)
    (hp : profile t L j = profile t L b) :
    #(finalLetters t.last (a,false) J) ≤ 2*L+4 := by
  have hx := hs.absorb_pair (i := 0) (e := (a,false)) (f := t.last)
    (same_last he false) (same_last hp)
  exact (card_union_le _ _).trans (by
    have h1 : #({t.last (0,false),t.last (0,true)} : Finset α) ≤ 2 := duo_le t.last 0
    omega)

end PrefixChoice.Window.Game
