module
public import PrefixChoice.PaneCost

/-!
# Supplying all guard words and one short doubling round
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {q b g : ℕ}

theorem label_price (hq : 2 ≤ q) (hb : q ≤ 2^b) (hu : 1 ≤ m) :
    q^m + (q^(2*m))^2 * 2 ≤ 2^(6*b*m) := by
  have h2 : 4 ≤ q^(2*m) :=
    (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : q^m ≤ (q^(2*m))^2 := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ (q^(2*m))^2 * 3 := by omega
    _ ≤ (q^(2*m))^2 * q^(2*m) := Nat.mul_le_mul_left _ (by omega)
    _ = q^(6*m) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ (2^b)^(6*m) := Nat.pow_le_pow_left hb _
    _ = _ := by rw [← pow_mul,Nat.mul_left_comm, Nat.mul_assoc]

variable [Fintype α] {A : Finset α}

theorem support_size (he : Fintype.card α = q) (hq : 2 ≤ q) (hg : 1 ≤ g)
    (hb : q ≤ 2^b) (i : ℕ) :
    Fintype.card ((cylinderGrid hq hg).Label α (clock q g) i) ≤
      2^(6*b*clock q g (i+1)) := by
  unfold Grid.Label
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,he,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
  exact label_price hq hb (Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) (clock_strict hq hg (show 0 < i+1 by omega))))

theorem buy_round (he : Fintype.card α = q) (hq : 2 ≤ q) (hg : 1 ≤ g)
    (hb : q ≤ 2^b) (ht : ∃ t : Chart α (clock q g), Closed H t r d h)
    (hr : 1 ≤ r) (hd : 2 ≤ d) (ha : #A = r+1) (hf : ¬Visible H A)
    (hm : m ≤ clock q g (h+2)) :
    ∃ l ≤ credit q (lengthFactor r b) * g * m, Nonempty (Round H (r+d-1) m l) := by
  obtain ⟨t,ht⟩ := ht
  have hs (i : ℕ) : 0 < clock q g (i+1) :=
    lt_of_le_of_lt (Nat.zero_le _) (clock_strict hq hg (show 0 < i+1 by omega))
  choose f hf' using fun i => guard_word (hs i) hf ha (support_size he hq hg hb i)
  exact ⟨_,round_cost hq hg _ m h,⟨(cylinderGrid hq hg).round ht hr hd
    (hm.trans (root_size hq hg h)) f hf'⟩⟩

end PrefixChoice.Window.Game
