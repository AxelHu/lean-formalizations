module
public import PrefixChoice.PaneGuardWord

/-!
# Integer blocks and the first common ancestor
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- Group membership at level i is equality of quotients by size i.
The sizes are defined at every level, even above the finite root. -/
structure Grid where
  size : ℕ → ℕ
  one : size 0 = 1
  inc : StrictMono size
  nested : ∀ i j, i ≤ j → size i ∣ size j

namespace Grid
variable (G : Grid) {a b c s v : ℕ}

theorem pos (i : ℕ) : 0 < G.size i := by
  have := G.inc.monotone (Nat.zero_le i)
  rw [G.one] at this
  exact this

theorem join {i j : ℕ} (hij : i ≤ j)
    (he : a / G.size i = b / G.size i) : a / G.size j = b / G.size j := by
  obtain ⟨u,hu⟩ := G.nested _ _ hij
  rw [hu,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,he]

theorem eventually (s a : ℕ) : ∃ i, s / G.size i = a / G.size i := by
  let i := s+a+1
  have hi : s+a+1 ≤ G.size i := G.inc.id_le _
  exact ⟨i,(Nat.div_eq_of_lt (show s < G.size i by omega)).trans
    (Nat.div_eq_of_lt (show a < G.size i by omega)).symm⟩

noncomputable def level (s a : ℕ) := Nat.find (G.eventually s a)

theorem level_le : G.level s a ≤ i ↔ s / G.size i = a / G.size i :=
  ⟨fun he => G.join he (Nat.find_spec (G.eventually s a)),fun he => Nat.find_min' _ he⟩

theorem level_root (hs : s < m) (ha : a < m) (hm : m ≤ G.size (h+1)) :
    G.level s a ≤ h+1 := by
  rw [G.level_le,Nat.div_eq_of_lt (hs.trans_le hm),Nat.div_eq_of_lt (ha.trans_le hm)]

theorem zero : G.level s a = 0 ↔ s = a := by
  rw [← Nat.le_zero,G.level_le,G.one,Nat.div_one,Nat.div_one]

theorem same_mod (ha : G.level s a ≤ i) (hb : G.level s b ≤ i)
    (he : a % G.size i = b % G.size i) : a = b := by
  have hx := (G.level_le.mp ha).symm.trans (G.level_le.mp hb)
  calc
    _ = G.size i * (a / G.size i) + a % G.size i := (Nat.div_add_mod _ _).symm
    _ = b := by rw [hx,he,Nat.div_add_mod]

def start (i s : ℕ) := s / G.size i * G.size i

theorem start_le (i s : ℕ) : G.start i s ≤ s := Nat.div_mul_le_self _ _

theorem start_same (i s : ℕ) : G.level s (G.start i s) ≤ i := by
  rw [G.level_le,start,Nat.mul_comm,Nat.mul_div_cancel_left _ (G.pos i)]

theorem same_test (hs : G.level s v ≤ j) (hj : j ≤ i) (a : ℕ) :
    G.level s a ≤ i ↔ G.level v a ≤ i := by
  rw [G.level_le,G.level_le,G.level_le.mp (hs.trans hj)]

theorem start_outer (hl : j < G.level s a) :
    G.level (G.start j s) a = G.level s a := by
  have he := G.start_same j s
  have ht : j < G.level (G.start j s) a :=
    lt_of_not_ge fun hn => hl.not_ge ((G.same_test he le_rfl a).mpr hn)
  exact le_antisymm ((G.same_test he hl.le a).mp le_rfl)
    ((G.same_test he ht.le a).mpr le_rfl)

theorem earlier (hl : j < G.level s a) : a < G.start j s ↔ a < s := by
  refine ⟨fun h => h.trans_le (G.start_le _ _),fun h => ?_⟩
  have hne : a / G.size j ≠ s / G.size j := fun he => hl.not_ge (G.level_le.mpr he.symm)
  have hlt := lt_of_le_of_ne (Nat.div_le_div_right h.le) hne
  exact (Nat.div_lt_iff_lt_mul (G.pos j)).mp hlt

theorem active (hs : s < m) (ha : a < m) (hl : j < G.level s a) : G.size j < m := by
  by_contra! hm
  apply hl.not_ge
  rw [G.level_le,Nat.div_eq_of_lt (hs.trans_le hm),Nat.div_eq_of_lt (ha.trans_le hm)]

end Grid

end PrefixChoice.Window.Game
