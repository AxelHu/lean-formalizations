module
public import PrefixChoice.PaneAddress

/-!
# What one guard knows before its entire child group is split
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


namespace Grid
variable (G : Grid) {s a b v : ℕ} {x y : Token}

abbrev Label (α : Type) (w : ℕ → ℕ) (i : ℕ) :=
  (Fin (w (i+1)) → α) ⊕ (Fin (G.size (i+1)) × Bool)

def before (v : ℕ) (x : Token) := if x.1 < v then x.2 else false

noncomputable def label (t : Chart α w) (h i v : ℕ) (x : Token) : G.Label α w i :=
  if i+1 < G.level v x.1 then Sum.inl (t.ink (i+1) (mark (G.view h v x)))
  else Sum.inr (⟨x.1 % G.size (i+1),Nat.mod_lt _ (G.pos _)⟩,before v x)

theorem early_view (h : ℕ) (hv : v < s) : G.view h v (s,false) = G.view h v (s,true) := by
  simp only [view,address,bitAt,not_le.mpr hv,ite_false]

theorem early_label (t : Chart α w) (h i : ℕ) (hv : v ≤ s) :
    G.label t h i v (s,false) = G.label t h i v (s,true) := by
  rcases hv.eq_or_lt with rfl|hl
  · simp [label,G.zero.mpr (rfl : v = v),before]
  simp only [label,G.early_view h hl,before,not_lt.mpr hv,ite_false]

theorem earlier_bit (hl : i < G.level s x.1) :
    before (G.start i s) x = bitAt s x := by
  have hn : s ≠ x.1 := fun h => hl.not_ge ((G.zero.mpr h).le.trans (Nat.zero_le _))
  simp only [before,bitAt,G.earlier hl,le_iff_lt_or_eq,hn.symm,or_false]

theorem label_outer (t : Chart α w) (h : ℕ) (hl : i+1 < G.level s x.1) :
    G.label t h i (G.start i s) x =
      Sum.inl (t.ink (i+1) (mark (G.view h s x))) := by
  have hu := Nat.lt_of_succ_lt hl
  have hv : G.start i s ≠ x.1 := by
    intro he
    exact hu.not_ge (by rw [← he]; exact G.start_same _ _)
  have he : bitAt (G.start i s) x = bitAt s x := by
    rw [← G.earlier_bit hu]
    simp only [bitAt,before,le_iff_lt_or_eq,hv.symm,or_false]
  simp only [label,G.start_outer hu,hl,ite_true,view,address,he]

theorem label_inner (t : Chart α w) (h : ℕ) (hl : G.level s x.1 ≤ i+1) :
    G.label t h i (G.start i s) x =
      Sum.inr (⟨x.1 % G.size (i+1),Nat.mod_lt _ (G.pos _)⟩,before (G.start i s) x) := by
  have hu := (G.same_test (G.start_same i s) (Nat.le_succ i) x.1).mp hl
  exact ite_eq_right (not_lt.mpr hu)

theorem inner_ticket (t : Chart α w) (h : ℕ) (hi : i ≤ h)
    (hl : G.level s x.1 ≤ i+1) (he : x.1 = y.1)
    (hb : before (G.start i s) x = before (G.start i s) y) :
    ticket t (i+1) (G.view h s x) = ticket t (i+1) (G.view h s y) := by
  by_cases hh : i < G.level s x.1
  · have hh' : i < G.level s y.1 := by rwa [← he]
    rw [G.earlier_bit hh,G.earlier_bit hh'] at hb
    have hv : G.view h s x = G.view h s y := by
      simp only [view,address,he,hb]
    rw [hv]
  have h1 : G.level s x.1 < i+1 := by omega
  have h2 : G.level s x.1 ≠ h+1 := by omega
  simp only [ticket,view_level,not_lt.mpr hl,ite_false,← he,h1,ite_true]
  simp only [view,address,← he,h2,ite_false]

theorem label_refines (hi : i ≤ h)
    (he : G.label t h i (G.start i s) x = G.label t h i (G.start i s) y) :
    ticket t (i+1) (G.view h s x) = ticket t (i+1) (G.view h s y) := by
  rcases lt_or_ge (i+1) (G.level s x.1) with hx|hx <;>
    rcases lt_or_ge (i+1) (G.level s y.1) with hy|hy
  · rw [G.label_outer _ _ hx,G.label_outer _ _ hy] at he
    simp only [ticket,view_level,hx,hy,ite_true,Sum.inl.inj he]
  · rw [G.label_outer _ _ hx,G.label_inner _ _ hy] at he
    contradiction
  · rw [G.label_inner _ _ hx,G.label_outer _ _ hy] at he
    contradiction
  rw [G.label_inner _ _ hx,G.label_inner _ _ hy] at he
  obtain ⟨hm,hb⟩ := Prod.mk.inj (Sum.inr.inj he)
  exact G.inner_ticket _ _ hi hx (G.same_mod hx hy (congrArg Fin.val hm)) hb

end Grid

end PrefixChoice.Window.Game
