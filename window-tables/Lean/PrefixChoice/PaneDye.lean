module
public import PrefixChoice.PaneInterior

/-!
# Explicit allocation of the colours in the block constructions
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {L : ℕ} {B k : ℕ → ℕ}

def twin (n : ℕ) (c : Bool) := 2*n+c.toNat

theorem twin_read (n : ℕ) (b : Bool) :
    (twin n b / 2,decide (twin n b % 2 = 1)) = (n,b) := by
  cases b
  · have : twin n false % 2 = 0 := by simp only [twin,Bool.toNat_false]; omega
    rw [this]
    exact Prod.ext (by change twin n false / 2 = n; simp only [twin,Bool.toNat_false]; omega) rfl
  have : twin n true % 2 = 1 := by simp only [twin,Bool.toNat_true]; omega
  rw [this]
  exact Prod.ext (by change twin n true / 2 = n; simp only [twin,Bool.toNat_true]; omega) rfl

/-- With m = 0 the other blocks share one colour with the star.
With m > 0 their block numbers lie in [0,m), and each gets two colours. -/
def dye (B k : ℕ → ℕ) (L h m i : ℕ) (x : Token) : ℕ :=
  if i < L then twin (min x.1 L - 1) x.2
  else if x.1 ≤ h ∧ B i = B x.1 then twin (x.1-i-1) x.2
  else if x.1 ≤ h ∧ 0 < m then twin (k i + B x.1) x.2
  else 2*(k i+m)

structure Room (q : ℕ) (w B k : ℕ → ℕ) (L h m : ℕ) : Prop where
  short : ∀ i j, L ≤ i → i < j → j ≤ h → B i = B j → j ≤ i + k i
  blocks : 0 < m → ∀ j, L ≤ j → j ≤ h → B j < m
  space : ∀ i, L ≤ i → i ≤ h → 2*(k i+m) < q ^ w i
  floor : ∀ i, 0 < i → i < L → 2*L ≤ q ^ w i

variable {q : ℕ}

theorem twin_range (n : ℕ) (c : Bool) : 2*n ≤ twin n c ∧ twin n c < 2*n+2 := by
  cases c <;> simp [twin]

theorem Room.upper (hf : Room q w B k L h m) (hi : L ≤ i) (hih : i ≤ h)
    (x : Token) (hx : i < x.1) : dye B k L h m i x < q ^ w i := by
  have hs := hf.space i hi hih
  unfold dye
  rw [ite_eq_right (not_lt.mpr hi)]
  split
  · next hc =>
    have := hf.short _ _ hi hx hc.1 hc.2
    have := twin_range (x.1-i-1) x.2
    omega
  split
  · next hc =>
    have := hf.blocks hc.2 _ (hi.trans hx.le) hc.1
    have := twin_range (k i+B x.1) x.2
    omega
  exact hs

theorem Room.own (hf : Room q w B k L h m) (hi : L ≤ i)
    (hl : i < j) (hj : j ≤ h) (hb : B i = B j)
    (x : Token) (hx : j < x.1) (c : Bool) :
    dye B k L h m i x ≠ dye B k L h m i (j,c) := by
  have := hf.short i j hi hl hj hb
  have := twin_range (j-i-1) c
  simp only [dye,not_lt.mpr hi,ite_false,hj,hb,and_self,ite_true]
  split
  · have := twin_range (x.1-i-1) x.2
    omega
  split
  · have := twin_range (k i+B x.1) x.2
    omega
  omega

theorem outerTag (B k : ℕ → ℕ) (hi : L ≤ i)
    (hj : j ≤ h) (hpos : 0 < m) (b : Bool) :
    dye B k L h m i (j,b) = twin (if B i = B j then j-i-1 else k i+B j) b := by
  simp only [dye,not_lt.mpr hi,ite_false,hj,hpos,and_self,ite_true,true_and]
  split <;> rfl

theorem Room.exclusive (hf : Room q w B k L h m) (hi : L ≤ i)
    {a b : ℕ} (hib : i < b) (hab : b < a) (ha : a ≤ h) (hne : B b ≠ B a)
    (hpos : 0 < m) (u v : Bool) :
    dye B k L h m i (a,u) ≠ dye B k L h m i (b,v) := by
  rw [outerTag B k hi ha hpos,outerTag B k hi (hab.le.trans ha) hpos]
  have aux (x y) (hne : x ≠ y) : twin x u ≠ twin y v := by
    have := twin_range x u
    have := twin_range y v
    omega
  apply aux
  split
  · next h1 =>
    have := hf.short _ _ hi (hib.trans hab) ha h1
    split <;> omega
  split
  · next h1 =>
    have := hf.short _ _ hi hib (hab.le.trans ha) h1
    omega
  omega

end PrefixChoice.Window.Game
