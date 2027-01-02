module
public import PrefixChoice.PaneSupply

/-!
# Iterating the rounds up to an arbitrary requested depth
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {b u g q k : ℕ}

theorem single_code (a : α) (hk : 1 ≤ K) : Code H (range 1) (fun _ _ => a) K 0 := by
  refine ⟨?_,?_⟩
  · intro x hx y hy _
    have := mem_range.mp hx
    have := mem_range.mp hy
    omega
  intro _ _ D hd _ _
  exact (card_le_card hd).trans ((card_range _).le.trans hk)

theorem iterate (a : α) (hk : 1 ≤ K)
    (step : ∀ m ≤ n, ∃ l ≤ u*m, Nonempty (Round H K m l))
    (hr : 2^k-1 ≤ n) :
    ∃ f, Code H (range (2^k)) f K (u*(2^k-1)) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.sub_self,mul_zero]
    exact ⟨_,single_code a hk⟩
  | succ k ih =>
    have h2 : 0 < 2^k := Nat.pow_pos (by decide)
    rw [pow_succ] at hr ⊢
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨l,hl,⟨R⟩⟩ := step (2^k) (by omega)
    obtain ⟨e,he⟩ := R.twice hf h2
    refine ⟨e,he.later ?_⟩
    rw [show 2^k*2-1 = (2^k-1)+2^k by omega,mul_add]
    exact Nat.add_le_add_left hl _

theorem stopping (hu : 1 ≤ u) (n : ℕ) :
    ∃ k : ℕ, u*(2^k-1) ≤ n ∧ n < 2*u*2^k := by
  have hex : ∃ j : ℕ, n < u*(2^j-1) := by
    have h2 : n+1 < 2^(n+1) := Nat.lt_pow_self (by decide)
    exact ⟨n+1,lt_of_lt_of_le (by omega : n < 2^(n+1)-1) (Nat.le_mul_of_pos_left _ hu)⟩
  let j := Nat.find hex
  have hj : n < u*(2^j-1) := Nat.find_spec hex
  have hp : 0 < j := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero,Nat.sub_self,mul_zero] at hj
    omega
  refine ⟨j-1,le_of_not_gt (Nat.find_min hex (show j-1 < j by omega)),?_⟩
  refine lt_of_lt_of_le hj ((Nat.mul_le_mul_left u (Nat.sub_le _ _)).trans ?_)
  have he : 2^j = 2^(j-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [he,Nat.mul_comm 2 u,Nat.mul_assoc,Nat.mul_comm 2]

theorem by_rounds (a : α) (hk : 1 ≤ K) (hu : 1 ≤ u)
    (step : ∀ m ≤ n, ∃ l ≤ u*m, Nonempty (Round H K m l)) :
    ∃ T, Capped H T K n ∧ n < 2*u*#(nodes T n) := by
  obtain ⟨k,h1,h2⟩ := stopping hu n
  obtain ⟨f,hf⟩ := iterate a hk step ((Nat.le_mul_of_pos_left _ hu).trans h1)
  obtain ⟨T,ht,hc⟩ := (hf.later h1).realize
  exact ⟨T,ht,by rwa [hc,card_range]⟩

theorem from_table [Fintype α] {A : Finset α} (he : Fintype.card α = q)
    (hq : 2 ≤ q) (hg : 1 ≤ g) (hb : q ≤ 2^b)
    (hr : 1 ≤ r) (hd : 2 ≤ d) (ha : #A = r+1) (hf : ¬Visible H A)
    (hn : n ≤ clock q g (h+2)) (ht : ∃ t : Chart α (clock q g), Closed H t r d h) :
    ∃ T, Capped H T (r+d-1) n ∧
      n < 2*(credit q (lengthFactor r b)*g)*#(nodes T n) := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < #A by omega)
  apply by_rounds a (by omega) (Nat.mul_pos (by unfold credit; omega) hg)
  exact fun _ hm => buy_round he hq hg hb ht hr hd ha hf (hm.trans hn)

end PrefixChoice.Window.Game
