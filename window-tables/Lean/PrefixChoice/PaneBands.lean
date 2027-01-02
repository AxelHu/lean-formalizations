module
public import PrefixChoice.PaneTint

/-!
# Consecutive blocks of prescribed lengths
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {L q b : ℕ} {Y : ℕ → ℕ}

/-- Starting at L, move in blocks whose length depends only on the left endpoint. -/
def walk (L : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 => walk L s n + s (walk L s n)

theorem walk_le (L : ℕ) (s : ℕ → ℕ) (n : ℕ) : L ≤ walk L s n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [walk]; exact ih.trans (Nat.le_add_right _ _)

theorem band_exists (hY : Y 0 = L) (hr : h < Y b) :
    ∃ B : ℕ → ℕ, ∀ j, L ≤ j → j ≤ h → B j < b ∧ Y (B j) ≤ j ∧ j < Y (B j + 1) := by
  have aux (j : ℕ) : ∃ u : ℕ, L ≤ j → j ≤ h → u < b ∧ Y u ≤ j ∧ j < Y (u+1) := by
    by_cases hs : L ≤ j ∧ j ≤ h
    · have hex : ∃ u, j < Y u := ⟨b,hs.2.trans_lt hr⟩
      let a := Nat.find hex
      have ha : j < Y a := Nat.find_spec hex
      have h0 : a ≠ 0 := fun he => hs.1.not_gt (by rwa [he,hY] at ha)
      have h1 : a ≤ b := Nat.find_min' hex (hs.2.trans_lt hr)
      have h2 : Y (a-1) ≤ j := le_of_not_gt (Nat.find_min hex (show a-1 < a by omega))
      exact ⟨a-1,fun _ _ => ⟨by omega,h2,by rwa [Nat.sub_add_cancel (by omega)]⟩⟩
    exact ⟨0,fun hl hu => absurd ⟨hl,hu⟩ hs⟩
  exact Classical.axiomOfChoice aux

theorem room_from_walk {s k : ℕ → ℕ}
    (hr : h < walk L s b)
    (hs : ∀ a i, L ≤ a → a ≤ i → i ≤ h → s a ≤ k i+1)
    (hm : m = 0 ∨ m = b)
    (hc : ∀ i, L ≤ i → i ≤ h → 2 * (k i+m) < q ^ w i)
    (hf : ∀ i, 0 < i → i < L → 2*L ≤ q ^ w i) :
    ∃ B : ℕ → ℕ, Room q w B k L h m ∧ ∀ j, L ≤ j → j ≤ h → B j < b := by
  obtain ⟨B,hB⟩ := band_exists (Y := walk L s) (L := L) rfl hr
  refine ⟨B,⟨?_,?_,hc,hf⟩,fun j hl hu => (hB _ hl hu).1⟩
  · intro i j hi hl hj he
    have h1 := hl.le.trans hj
    have hb := (hB _ hi h1).2.1
    have hu := (hB _ (hi.trans hl.le) hj).2.2
    rw [← he,walk] at hu
    have := hs _ _ (walk_le _ _ _) hb h1
    omega
  intro hp j hl hu
  have := (hB j hl hu).1
  omega

def shortStep (q : ℕ) (w : ℕ → ℕ) (i : ℕ) := (q ^ w i + 1)/2
def wideStep (q : ℕ) (w : ℕ → ℕ) (i : ℕ) := q ^ w i / 5

theorem seven_room (hw : Monotone w) (hq : 1 ≤ q)
    (hy : h < walk 1 (shortStep q w) b) :
    ∃ B : ℕ → ℕ, Room q w B (fun i => shortStep q w i - 1) 1 h 0 ∧
      ∀ j, 1 ≤ j → j ≤ h → B j < b := by
  apply room_from_walk hy _ (.inl rfl)
  · intro i _ _
    have := Nat.pow_pos (n := w i) (show 0 < q from hq)
    unfold shortStep
    omega
  · intro i hi hl
    omega
  intro a i _ hai _
  have := Nat.pow_le_pow_right hq (hw hai)
  unfold shortStep
  omega

theorem wide_room (hw : Monotone w) (hq : 1 ≤ q)
    (hb : b = wideStep q w L)
    (hf : ∀ i, 0 < i → i < L → 2*L ≤ q ^ w i)
    (hy : h < walk L (wideStep q w) b) :
    ∃ B : ℕ → ℕ, Room q w B (wideStep q w) L h b := by
  suffices ∃ B : ℕ → ℕ, Room q w B (wideStep q w) L h b ∧
      ∀ j, L ≤ j → j ≤ h → B j < b by
    obtain ⟨B,hB,_⟩ := this
    exact ⟨B,hB⟩
  apply room_from_walk hy _ (.inr rfl) _ hf
  · intro a i _ hai _
    have := Nat.pow_le_pow_right hq (hw hai)
    unfold wideStep
    omega
  intro i hi _
  have := Nat.pow_le_pow_right hq (hw hi)
  have := Nat.pow_pos (n := w i) (show 0 < q from hq)
  unfold wideStep at hb ⊢
  omega

end PrefixChoice.Window.Game
