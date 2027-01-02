module
public import PrefixChoice.WindowPairs

/-!
# Selecting an ordered forbidden pattern from nested time windows
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y : Type} {S A : Finset Y} {f : ℕ → Y → α} [Fintype α]
  {u v : ℕ} {p : ℕ → ℕ} {E : Finset α}

/-- A backward window includes every other pair (even simultaneous pairs)
whose length bound is at most u. We only need a disjoint subfamily. -/
def Rich (S : Finset Y) (f : ℕ → Y → α) (n : ℕ) (A : Finset Y) (u v : ℕ) :=
  ∃ B : Finset (Finset Y), (↑B : Set (Finset Y)).PairwiseDisjoint id ∧
    (∀ b ∈ B, Disjoint A b ∧ ∃ s, PairAt S f s b ∧ Fintype.card α ^ (n-s) + 4 ≤ u) ∧
    Fintype.card α * v < #B

theorem Screen.take_pair (hs : Screen H S f 5 n) (hm : Mesh H 4)
    (ha : PairAt S f n A) (hr : Rich S f n A u v)
    (hn : E.Nonempty) (he : ∀ e ∈ E, u < countAt S (f n) e) :
    ∃ b : Finset α, #b = 2 ∧
      (∀ e ∈ E, ¬Visible H (insert e (A.image (f n) ∪ b))) ∧
      (∀ e ∈ b, v < countAt S (f n) e) := by
  obtain ⟨B,hd,hk,hc⟩ := hr
  have hb (b) (h : b ∈ B) : b ⊆ S := by
    obtain ⟨_,_,hp,_⟩ := hk b h
    exact hp.sub
  obtain ⟨b,hB,hb'⟩ := all_heavy (g := f n) hd hb hc
  obtain ⟨hd',s,hp,hu⟩ := hk b hB
  have hban (e) (hej : e ∈ E) :=
    hs.fifth hm ha hp hd' (lt_of_le_of_lt hu (he e hej))
  obtain ⟨z,hz⟩ := hn
  have hA : #(A.image (f n)) ≤ 2 := card_image_le.trans ha.two.le
  have hB' : #(b.image (f n)) ≤ 2 := card_image_le.trans hp.two.le
  exact ⟨_,(five_distinct hm hA hB' (hban z hz)).2.1,hban,hb'⟩

theorem Screen.extract (hs : Screen H S f 5 n) (hm : Mesh H 4)
    (ha : PairAt S f n A) (hn : E.Nonempty)
    (he : ∀ e ∈ E, p 0 < countAt S (f n) e) (d : ℕ)
    (hp : ∀ i < d, p (i+1) ≤ p i)
    (hr : ∀ i < d, Rich S f n A (p i) (p (i+1))) :
    Ladder H (A.image (f n)) E d := by
  induction d generalizing E p with
  | zero => exact .zero E
  | succ d ih =>
    obtain ⟨b,ht,hb,hv⟩ := hs.take_pair hm ha (hr 0 (by omega)) hn he
    refine .add ht hb (ih (p := fun i => p (i+1)) (hn.mono subset_union_left)
      ?_ (fun i hi => hp _ (by omega)) (fun i hi => hr _ (by omega)))
    intro e hx
    rcases mem_union.mp hx with hh|hh
    · exact lt_of_le_of_lt (hp 0 (by omega)) (he e hh)
    · exact hv e hh

theorem Ladder.alphabet {a : Finset α} {z : α} {d : ℕ} (hl : Ladder H a {z} (d+1))
    (hm : Mesh H 4) (ha : #a ≤ 2) : 3+2*(d+1) ≤ Fintype.card α := by
  have hh : #(a ∪ {z}) = 3 := by
    cases hl with
    | @add _ b _ ht hb _ =>
      have hu := five_distinct hm ha ht.le (hb z (mem_singleton_self z))
      have hn : z ∉ a := fun hz => hu.2.2.2 (mem_union_left _ hz)
      rw [union_comm,singleton_union,card_insert_of_notMem hn,hu.1]
  have hx := hl.fits hm ha (singleton_nonempty _)
  rwa [hh] at hx

/-- In more than q·p(0) rows at least one backward window is sparse. -/
theorem Screen.sparse (hs : Screen H S f 5 n) (hm : Mesh H 4)
    (ha : PairAt S f n A) (hd : Fintype.card α < 3+2*(j+1))
    (hS : Fintype.card α * p 0 < #S) (hp : ∀ i < j+1, p (i+1) ≤ p i) :
    ∃ i < j+1, ¬Rich S f n A (p i) (p (i+1)) := by
  by_contra! hr
  have he : ∃ z, p 0 < countAt S (f n) z := by
    by_contra! h
    have ht := count_light S (f n) (p 0)
    rw [filter_true_of_mem (fun _ _ => h _)] at ht
    exact hS.not_ge ht
  obtain ⟨z,hz⟩ := he
  have hE : ∀ e ∈ ({z} : Finset α), p 0 < countAt S (f n) e := by simpa
  have hl := hs.extract hm ha (singleton_nonempty _) hE _ hp hr
  exact hd.not_ge (hl.alphabet hm (card_image_le.trans ha.two.le))

end PrefixChoice.Window
