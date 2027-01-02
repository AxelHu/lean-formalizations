module
public import PrefixChoice.PaneProfile

/-!
# A repeated profile forces adjacency or forbids a further repeat
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {a b L : ℕ}

/-- For seven lists the aligned triples must already fail at the last column. -/
theorem Closed.force (ht : Closed H t (3+2) 3 h) (hj : 0 < j)
    (hb : j < b) (ha : b < a) (hh : a ≤ h) (he : profile t j a = profile t j b) :
    ¬Visible H (duo t.last 0 ∪ (duo t.last j ∪ duo t.last b)) := by
  intro hv
  obtain ⟨hs,hc⟩ := stair_flight (n := 0) hj hb (by omega) (by omega)
  refine ht.unbounded_slots (J := stair b j 0 0) (e := (a,false))
    (hh.trans (Nat.le_succ h)) (fun _ => rfl) (by omega) ?_ ?_ ?_
  · intro x hx
    exact ⟨(hs.level _ hx).1,(hs.level _ hx).2.trans_lt ha⟩
  · intro i hi _
    simpa only [hc] using hs.pay hi he (fun _ hi hl => by omega)
  apply hv.mono
  apply union_subset_union (Subset.refl _)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rcases mem_seen.mp hy with hy'|⟨v,hv',_,he'⟩
  · rw [hy',same_last he]
    exact mem_union_right _ (mem_duo _ _ _)
  have hy' : y = (v.1,y.2) := Prod.ext he'.symm rfl
  rw [hy']
  rcases hs.all _ hv' with rfl|rfl|hz
  · exact mem_union_right _ (mem_duo _ _ _)
  · exact mem_union_left _ (mem_duo _ _ _)
  omega

/-- In a fixed low profile the profile at each further cut must
separate all subsequent levels in that class. -/
theorem Closed.no_repeat (ht : Closed H t (d+2) d h) (hm : Mesh H (d+2))
    (h1 : 2*L+2 ≤ d) (h2 : d ≤ 2*L+3) (hd : 3 ≤ d)
    (hj : L < j) (hb : j < b) (ha : b < a) (hh : a ≤ h)
    (hp : profile t L j = profile t L b) (he : profile t j a = profile t j b) : False := by
  obtain ⟨hs,hc⟩ := stair_flight (n := d-3) hj hb (by omega) (by omega)
  have hk : #(stair b j L (d-3))+1 = d := by omega
  refine ht.unbounded_slots (J := stair b j L (d-3)) (e := (a,false))
    (hh.trans (Nat.le_succ h)) (fun _ => rfl) hk ?_ ?_ ?_
  · intro x hx
    exact ⟨(hs.level _ hx).1,(hs.level _ hx).2.trans_lt ha⟩
  · intro i hi _
    have hx := hs.pay hi he (fun k hk hu => same_ink hp hk hu)
    rwa [hk] at hx
  exact hm _ ((hs.terminal he hp).trans (by omega))

end PrefixChoice.Window.Game
