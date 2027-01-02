module
public import PrefixChoice.PaneDye

/-!
# Realizing both critical lower constructions in the prescribed palettes
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {L : ℕ} {B k : ℕ → ℕ} [Fintype α]

noncomputable def paint (w : ℕ → ℕ) (f : Token → α) (z : ℕ → Token → ℕ) :
    Chart α w where
  last := f
  ink := fun i x =>
    if hp : z i x < Fintype.card (Fin (w i) → α) then (Fintype.equivFin _).symm ⟨_,hp⟩
    else fun _ => f (0,false)

noncomputable def readInk (a : Fin n → α) := (Fintype.equivFin _ a).val

theorem read_paint {f : Token → α} {z : ℕ → Token → ℕ} {x : Token}
    (ho : z i x < Fintype.card α ^ w i) :
    readInk ((paint w f z).ink i x) = z i x := by
  have hu : z i x < Fintype.card (Fin (w i) → α) := by
    rwa [Fintype.card_fun,Fintype.card_fin]
  simp only [paint,dite_eq_left hu,readInk,Equiv.apply_symm_apply]

variable {f : Token → α} (hf : Room (Fintype.card α) w B k L h m)
include hf

theorem Room.recover (hi : L ≤ i) (hh : i ≤ h) {x : Token} (hx : i < x.1) :
    readInk ((paint w f (dye B k L h m)).ink i x) = dye B k L h m i x :=
  read_paint (hf.upper hi hh x hx)

theorem Room.sealedAt (f : Token → α) : Sealed (paint w f (dye B k L h m)) L h B := by
  intro i j hi hl hh hb
  have hr (x : Token) (hx : i < x.1) := hf.recover (f := f) hi (hl.le.trans hh) hx
  constructor
  · intro he
    have hxy := congrArg readInk he
    rw [hr (j,false) hl,hr (j,true) hl] at hxy
    simp [dye,not_lt.mpr hi,hh,hb,twin] at hxy
  intro x hx _ _
  have hex (c : Bool) : (paint w f (dye B k L h m)).ink i x ≠
      (paint w f (dye B k L h m)).ink i (j,c) := by
    intro he
    have hxy := congrArg readInk he
    rw [hr x (hl.trans hx),hr (j,c) hl] at hxy
    exact (hf.own hi hl hh hb _ hx c) hxy
  simp only [duo,mem_insert,mem_singleton]
  exact not_or.mpr ⟨hex false,hex true⟩

theorem Room.exterior (f : Token → α) (hp : 0 < m) :
    Exterior (paint w f (dye B k L h m)) L h B := by
  refine ⟨hf.sealedAt f,?_,?_⟩
  · intro i a hi ha hh he
    have hx := congrArg readInk he
    have hr := ha.le.trans hh
    rw [hf.recover hi hr ha,hf.recover hi hr ha,
      outerTag B k hi hh hp,outerTag B k hi hh hp] at hx
    simp [twin] at hx
  intro i a b hi hb hl hh hne
  have hex (u v : Bool) : (paint w f (dye B k L h m)).ink i (a,u) ≠
      (paint w f (dye B k L h m)).ink i (b,v) := by
    intro he
    have hx := congrArg readInk he
    have hr := (hb.trans hl).le.trans hh
    rw [hf.recover hi hr (hb.trans hl),hf.recover hi hr hb] at hx
    exact hf.exclusive hi hb hl hh hne hp u v hx
  apply disjoint_left.mpr
  intro x hx hy
  simp only [duo,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> exact not_or.mpr ⟨hex _ false,hex _ true⟩ hy

theorem Room.interior (f : Token → α) : Interior (paint w f (dye B k L h m)) L h := by
  intro i hi hiL
  refine ⟨fun s => (readInk s/2+1,decide (readInk s%2 = 1)),?_⟩
  intro j hj _ b
  have hp : dye B k L h m i (j,b) < Fintype.card α ^ w i := by
    rw [dye,ite_eq_left hiL]
    have := hf.floor i hi hiL
    have := twin_range (min j L - 1) b
    change twin (min j L-1) b < _
    omega
  dsimp only
  rw [read_paint hp,dye,ite_eq_left hiL]
  apply Prod.ext
  · change twin (min j L-1) b / 2 + 1 = min j L
    have hx := congrArg Prod.fst (twin_read (min j L-1) b)
    change twin (min j L-1) b / 2 = min j L-1 at hx
    omega
  have hx := congrArg Prod.snd (twin_read (min j L-1) b)
  exact hx

end PrefixChoice.Window.Game
