module
public import PrefixChoice.PaneComparison

/-!
# Doubling with a fixed binary ancestry for all future depths
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


def child (m a : ℕ) : Token := (a%m,decide (m ≤ a))

theorem residue {a : ℕ} (hi : a < m*2) :
    (a < m ∧ a%m = a) ∨ (m ≤ a ∧ a%m = a-m) := by
  rcases lt_or_ge a m with h|h
  · exact .inl ⟨h,Nat.mod_eq_of_lt h⟩
  exact .inr ⟨h,(Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega))⟩

theorem child_inj (m : ℕ) : Set.InjOn (child m) ↑(range (m*2)) := by
  intro x hx y hy he
  obtain ⟨hm,hb⟩ := Prod.mk.inj he
  have h1 : m ≤ x ↔ m ≤ y := by
    change decide (m ≤ x) = decide (m ≤ y) at hb
    exact ⟨fun h => of_decide_eq_true (hb.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (hb.trans (decide_eq_true h))⟩
  rcases residue (mem_range.mp hx) with h|h <;>
    rcases residue (mem_range.mp hy) with k|k <;> omega

variable {g : ℕ → ℕ → α} {l u : ℕ}

theorem Round.padded (R : Round H K m l) (hc : Code H (range m) g K n)
    (hp : 0 < m) (hl : l ≤ u) :
    Code H (range (m*2)) (R.attach n g ∘ child m) K (n+u) := by
  apply Code.later _ (Nat.add_le_add_left hl _)
  apply (R.extend hc).reindex _ _ _ (child_inj m)
  exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hp),mem_univ _⟩

/-- A price for depth j may pay for any round with at most j parents.
It need not vary monotonically with j. -/
structure Offers (H : α → X → Prop) (K : ℕ) (P : ℕ → ℕ → Prop) : Prop where
  exists_cost : ∀ j, ∃ u, P j u
  positive : ∀ j u, P j u → 1 ≤ u
  buys : ∀ j u, P j u → ∀ m ≤ j, ∃ l ≤ u*m, Nonempty (Round H K m l)

variable {P : ℕ → ℕ → Prop}

theorem Offers.fixed (ho : Offers H K P) (m : ℕ) :
    ∃ l, Nonempty (Round H K m l) ∧ ∀ j, m ≤ j → ∀ u, P j u → max m l ≤ u*m := by
  obtain ⟨u,hu⟩ := ho.exists_cost m
  obtain ⟨l,_,hl⟩ := ho.buys _ _ hu m le_rfl
  have he : ∃ a, Nonempty (Round H K m a) := ⟨l,hl⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  intro j hj v hv
  obtain ⟨k,hk,hr⟩ := ho.buys _ _ hv m hj
  exact max_le (Nat.le_mul_of_pos_left _ (ho.positive _ _ hv)) ((Nat.find_min' he hr).trans hk)

/-- The k-th completed round has 2^k distinct identities. No upper
bound depending on a future stopping time enters the chosen history. -/
structure History (H : α → X → Prop) (K : ℕ) (P : ℕ → ℕ → Prop) where
  time : ℕ → ℕ
  rows : ℕ → ℕ → ℕ → α
  law : ∀ k, Code H (range (2^k)) (rows k) K (time k)
  zero : time 0 = 0
  wait : ∀ k, time k + 2^k ≤ time (k+1)
  step : ∀ k j, 2^k ≤ j → ∀ u, P j u → time (k+1) ≤ time k + u*2^k
  same : ∀ k a i, i < time k → rows (k+1) a i = rows k (a%2^k) i

theorem Offers.history (ho : Offers H K P) (a : α) (hk : 1 ≤ K) :
    Nonempty (History H K P) := by
  choose l hl hprice using fun k : ℕ => ho.fixed (2^k)
  let R (k : ℕ) := Classical.choice (hl k)
  let t (k : ℕ) := ∑ i ∈ range k, max (2^i) (l i)
  have ht (k : ℕ) : t (k+1) = t k + max (2^k) (l k) := sum_range_succ _ _
  let F (k : ℕ) : ℕ → ℕ → α := Nat.rec (fun _ _ => a)
    (fun k g => (R k).attach (t k) g ∘ child (2^k)) k
  refine ⟨t,F,?_,by simp [t],?_,?_,?_⟩
  · intro k
    induction k with
    | zero =>
      rw [pow_zero,show t 0 = 0 by simp [t]]
      exact single_code a hk
    | succ k ih =>
      rw [ht,pow_succ]
      exact (R k).padded ih (Nat.pow_pos (by decide)) (le_max_right _ _)
  · intro k
    rw [ht]
    exact Nat.add_le_add_left (le_max_left _ _) _
  · intro k j hj u hu
    rw [ht]
    exact Nat.add_le_add_left (hprice k j hj u hu) _
  intro k b i hi
  exact (R k).firstPart (t k) (F k) (child (2^k) b) hi

end PrefixChoice.Window.Game
