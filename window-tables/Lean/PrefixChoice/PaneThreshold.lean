module
public import PrefixChoice.PaneFill

/-!
# The finite threshold and its consequences for prefix trees
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


theorem Closed.capacity_limit (ht : Closed H t (d+p) d h)
    (hm : Mesh H (d+p)) (hp : 3 ≤ p) (hd : 2 ≤ d) : capacity p h + 1 < d := by
  by_contra! hle
  have hex : ∃ v, d-1 ≤ capacity p v := ⟨h,by omega⟩
  let v := Nat.find hex
  have hv : d-1 ≤ capacity p v := Nat.find_spec hex
  have hh : v ≤ h := Nat.find_min' hex (by omega)
  have h0 : 0 < v := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,capacity_zero] at hv
    omega
  have hmin : capacity p (v-1) < d-1 :=
    lt_of_not_ge (Nat.find_min hex (show v-1 < v by omega))
  let e : Token := (h+1,false)
  let J := fill p v (d-1)
  have hn : #J = d-1 := fill_total hp hv
  refine ht.unbounded_slots (J := J) (e := e) le_rfl (fun _ => rfl) (by omega) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2,_⟩ := mem_fill.mp hx
    exact ⟨h1,show x.1 < h+1 by omega⟩
  · intro i hi _
    have hx := fill_pays t e hp hv hmin hi
    rwa [Nat.sub_add_cancel (show 1 ≤ d by omega)] at hx
  have hl := occupied_le (J := J) (h := v) (fun _ hx => (mem_fill.mp hx).2.1) 0
  have hx := price_occupied t.last e J 0
  have ha := capacity_min p (v-1)
  apply hm
  refine le_trans (card_union_le _ _) ?_
  have ht : #({t.last (0,false),t.last (0,true)} : Finset α) ≤ 2 := duo_le t.last 0
  omega

variable [Fintype α] {g q b L : ℕ} {T : Finset (ℕ → α)}

theorem density_seven (hq : Fintype.card α = q) (hq' : 2 ≤ q) (hg : 1 ≤ g)
    (hm : Mesh H 5) (hlen : clock q g (h+1) ≤ n)
    (hno : ∀ f S, #S = b+1 → ¬Fan H f S)
    (hr : walk 1 (tax (pool q (clock q g))) b ≤ h) (hc : Capped H T 7 n) :
    g * #(nodes T n) ≤ 60*n := by
  apply density (d := 3) (p := 2) hq hq' hg (by decide) hm hlen _ hc
  rintro ⟨t,ht⟩
  obtain ⟨S,hS,hf⟩ := ht.fan (by omega) (b := b) (by rwa [hq])
  exact hno _ _ hS hf

theorem density_inner (hq : Fintype.card α = q) (hq' : 2 ≤ q) (hg : 1 ≤ g)
    (hm : Mesh H (d+2)) (hlen : clock q g (h+1) ≤ n)
    (h1 : 2*L+2 ≤ d) (h2 : d ≤ 2*L+3) (hd : 4 ≤ d)
    (hr : walk (L+1) (tax (pool q (clock q g))) (pool q (clock q g) L) ≤ h)
    (hc : Capped H T (d+2+d-1) n) : g * #(nodes T n) ≤ 12*(d+2)*n := by
  apply density hq hq' hg (by omega) hm hlen _ hc
  rintro ⟨t,ht⟩
  have hx := ht.height (by omega) hm h1 h2 (by omega)
  rw [hq] at hx
  exact hr.not_gt hx

theorem density_capacity (hq : Fintype.card α = q) (hq' : 2 ≤ q) (hg : 1 ≤ g)
    (hm : Mesh H (d+p)) (hlen : clock q g (h+1) ≤ n) (hp : 3 ≤ p) (hd : 2 ≤ d)
    (hr : d ≤ capacity p h + 1) (hc : Capped H T (d+p+d-1) n) :
    g * #(nodes T n) ≤ 12*(d+p)*n := by
  apply density hq hq' hg hd hm hlen _ hc
  rintro ⟨t,ht⟩
  exact hr.not_gt (ht.capacity_limit hm hp hd)

end PrefixChoice.Window.Game
