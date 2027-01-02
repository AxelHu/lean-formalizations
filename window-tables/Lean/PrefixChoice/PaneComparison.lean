module
public import PrefixChoice.PaneMinimum

/-!
# The finite table comparison with explicit constants
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable [Fintype α] {T : Finset (ℕ → α)} {q g b : ℕ} {A : Finset α}

def Least (H : α → X → Prop) (r d q n g : ℕ) :=
  Admitted H r d q n g ∧ ∀ u, Admitted H r d q n u → g ≤ u

def upperFactor (r q : ℕ) := max (1 + 2*(r*q^2)) (24*r)

theorem exists_least (he : Fintype.card α = q)
    (hq : 2 ≤ q) (hd : 2 ≤ d) (n : ℕ) : ∃ g, Least H r d q n g := by
  have hh : ∃ g, Admitted H r d q n g := ⟨_,first_price he hq hd n⟩
  exact ⟨_,Nat.find_spec hh,fun _ ht => Nat.find_min' hh ht⟩

theorem Least.upper (hl : Least H (d+p) d q n g) (he : Fintype.card α = q)
    (hq : 2 ≤ q) (hm : Mesh H (d+p)) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hc : Capped H T (d+p+d-1) n) :
    g*#(nodes T n) ≤ upperFactor (d+p) q*n := by
  have hg := hl.1.1
  by_cases hh : g = 1
  · have ht := all_linear hm (by omega) (by omega) hc
    rw [he] at ht
    rw [hh,one_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right n (le_max_left _ (24*(d+p))))
    rw [add_mul,one_mul]
    exact ht.trans (Nat.add_le_add_right hn _)
  have hx : ¬Admitted H (d+p) d q n (g-1) := by
    intro h1
    have := hl.2 _ h1
    omega
  have hy := rejected he hq (by omega) hm hd hx hc
  calc
    _ ≤ 2*(g-1)*#(nodes T n) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((g-1)*#(nodes T n)) := Nat.mul_assoc _ _ _
    _ ≤ 2*(12*(d+p)*n) := Nat.mul_le_mul_left 2 hy
    _ = 24*(d+p)*n := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right n (le_max_right _ _)

/-- There is a single least table price g, with matching bounds
for the number of leaves on all prefix trees at the given depth.
The sets of readable letters are indexed by an arbitrary type X. -/
theorem finite_tables (he : Fintype.card α = q) (hq : 2 ≤ q) (hb : q ≤ 2^b)
    (hd : 2 ≤ d) (hm : Mesh H (d+p)) (ha : #A = d+p+1)
    (hf : ¬Visible H A) (hn : 1 ≤ n) :
    ∃ g, Least H (d+p) d q n g ∧
    (∀ T, Capped H T (d+p+d-1) n → g*#(nodes T n) ≤ upperFactor (d+p) q*n) ∧
    ∃ T, Capped H T (d+p+d-1) n ∧
      n < 2*(credit q (lengthFactor (d+p) b)*g)*#(nodes T n) := by
  obtain ⟨g,hl⟩ := exists_least (H := H) (r := d+p) he hq hd n
  refine ⟨g,hl,fun _ hc => hl.upper he hq hm hd hn hc,?_⟩
  obtain ⟨hg,h,hh,ht⟩ := hl.1
  exact from_table he hq hg hb (by omega) hd ha hf hh.2.le ht

end PrefixChoice.Window.Game
