module
public import PrefixChoice.PaneAcquire

/-!
# Obtaining a closed finite table directly from a capped prefix tree
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

/-- Pay for all previous stock before choosing pairs in this shell. -/
def allowance (q m : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  2 * (m * q ^ (2 * w i)) + 2 * ((i+1)*m)

def reserve (q m : ℕ) (w : ℕ → ℕ) (h : ℕ) :=
  m * q ^ (w h) + 2 * ((h+1)*m)

variable [Fintype α] {T : Finset (ℕ → α)}

theorem node_batch (hw : w 0 = 1) (hm : 0 < m)
    (hnew : #(nodes T n) < #(nodes T (n+1)))
    (hg : ∀ i < h, #(nodes T (n+1-w (i+1))) + allowance (Fintype.card α) m w i <
      #(nodes T (n+1))) :
    ∃ R, Batch (nodes T (n+1)) (col n) w n m h R := by
  induction h with
  | zero =>
    refine initial hw ?_ ?_ m
    · intro a _ b _ hc
      funext k
      have hl : k.val ≤ n := by omega
      simpa only [col,min_eq_left hl] using hc k.val hl
    rw [head_nodes T (Nat.le_succ n)]
    exact hnew
  | succ k ih =>
    obtain ⟨R,hb⟩ := ih (fun i hi => hg _ (by omega))
    refine hb.successor hm ?_
    rw [head_nodes T (Nat.sub_le _ _),Nat.add_assoc]
    exact hg k (Nat.lt_succ_self _)

theorem extract (mesh : Mesh H (d+p)) (hd : 2 ≤ d) (hw : w 0 = 1)
    (hinc : Monotone w) (h1 : d ≤ m) (h2 : p ≤ m)
    (hc : Capped H T (d+p+d-1) (n+1))
    (hnew : #(nodes T n) < #(nodes T (n+1)))
    (hhigh : reserve (Fintype.card α) m w h < #(nodes T (n+1)))
    (hg : ∀ i < h, #(nodes T (n+1-w (i+1))) + allowance (Fintype.card α) m w i <
      #(nodes T (n+1))) :
    ∃ t : Chart α w, Closed H t (d+p) d h := by
  have hm : 0 < m := by omega
  obtain ⟨R,hb⟩ := node_batch hw hm hnew hg
  obtain ⟨R',hs⟩ := hb.finish hm hhigh
  exact ⟨_,hs.closed mesh hw hinc hd h1 h2 hc.screen⟩

/-- A finite upper bound, with a user-specified denominator and all
constants explicit. -/
theorem denied {B c g : ℕ} (mesh : Mesh H (d+p)) (hd : 2 ≤ d)
    (hw : w 0 = 1) (hinc : Monotone w) (h1 : d ≤ m) (h2 : p ≤ m)
    (h0 : 1 ≤ B) (hr : reserve (Fintype.card α) m w h ≤ B)
    (ha : ∀ i < h, allowance (Fintype.card α) m w i ≤ B)
    (hpay : ∀ i < h, g * allowance (Fintype.card α) m w i ≤ c * w (i+1))
    (hn : ¬∃ t : Chart α w, Closed H t (d+p) d h)
    (hc : Capped H T (d+p+d-1) n) :
    g * #(nodes T n) ≤ g * (B+B) + c*n := by
  apply pay_windows (f := fun j => #(nodes T j)) (w := fun i => w (i+1))
    _ (fun i _ => show 0 < w (i+1) by have := hinc (Nat.zero_le (i+1)); omega) ha hpay
  · intro j hj hbig hnew
    by_contra! hf
    apply hn
    exact extract mesh hd hw hinc h1 h2 (hc.shorten hj) hnew (hr.trans_lt hbig) hf
  have hx := card_words T 0
  rw [pow_zero] at hx
  exact hx.trans h0

end PrefixChoice.Window.Game
