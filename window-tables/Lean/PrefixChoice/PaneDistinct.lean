module
public import PrefixChoice.PaneCapacity

/-!
# A distinct label for each exterior token
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


def Distinguishes (t : Chart α w) (h : ℕ) :=
  ∀ i, 0 < i → i ≤ h → Set.InjOn (t.ink i) {x | x.1 ≤ h+1}

theorem Challenge.full_charge (hc : Challenge H t r d h e J)
    (hs : Distinguishes t h) (hi : 0 < i) (hu : i ≤ h) :
    #((seen e J i).image (t.ink i)) = 1 + 2 * #(occupied J i) := by
  have hb : Set.InjOn (t.ink i) ↑(seen e J i) := by
    apply (hs _ hi hu).mono
    intro x hx
    change x.1 ≤ h+1
    rcases mem_seen.mp hx with rfl|⟨v,hv,_,he⟩
    · exact hc.levels
    rw [← he]
    exact (hc.bounds _ hv).trans (Nat.le_succ h)
  have hne : e ∉ occupied J i ×ˢ (univ : Finset Bool) := by
    intro hmem
    obtain ⟨v,hv,he⟩ := mem_image.mp (mem_product.mp hmem).1
    exact (hc.slots _ (mem_filter.mp hv).1).2.1.ne he
  rw [card_image_iff.mpr hb]
  change #(insert e (occupied J i ×ˢ (univ : Finset Bool))) = _
  rw [card_insert_of_notMem hne,card_product,card_univ,Fintype.card_bool,Nat.mul_comm,
    Nat.add_comm]

theorem Challenge.load (hc : Challenge H t (d+p) d h e J) (hp : 3 ≤ p)
    (hs : Distinguishes t h) (k : ℕ) (hk : #(occupied J i) = k) :
    #(old J i) ≤ capacity p k := by
  induction k generalizing i with
  | zero =>
    have he : old J i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have : 0 < #(occupied J i) := card_pos.mpr ⟨x.1,mem_image_of_mem Prod.fst hx⟩
      omega
    rw [he,card_empty]
    exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨j,hij,hn,h₁,h₂⟩ := next_shell
      (card_pos.mp (show 0 < #(occupied J i) by omega))
    have hx := ih (i := j) (by omega)
    have he := hc.pay hn
    rw [hc.full_charge hs (Nat.zero_lt_of_lt hij) (hc.limits hn).2.2] at he
    have := capacity_step hp k
    omega

theorem distinct_closed (hp : 3 ≤ p)
    (ht : t.last (0,false) ≠ t.last (0,true)) (hs : Distinguishes t h)
    (hh : capacity p h + 1 < d) : Closed H t (d+p) d h := by
  refine ⟨ht,?_⟩
  intro e J hc
  have hm := hc.load hp hs _ (rfl : #(occupied J 0) = _)
  have hx := occupied_le hc.bounds 0
  have hy := hm.trans (capacity_mono hp (hx.trans (Nat.sub_le _ _)))
  have hz : old J 0 = J := filter_true_of_mem (fun x hx => (hc.slots x hx).1)
  rw [hz] at hy
  have := hc.count
  omega

theorem build_distinct [Fintype α] {f : Token → α}
    (hp : 3 ≤ p) (hf : f (0,false) ≠ f (0,true))
    (hh : capacity p h + 1 < d)
    (hw : ∀ i, 0 < i → i ≤ h → 2*(h+2) ≤ Fintype.card α ^ w i) :
    ∃ t : Chart α w, Closed H t (d+p) d h := by
  let z (_ : ℕ) (x : Token) := twin x.1 x.2
  refine ⟨paint w f z,distinct_closed hp hf ?_ hh⟩
  intro i hi hu x hx y hy he
  have ht (x : Token) (h1 : x.1 ≤ h+1) : z i x < Fintype.card α ^ w i := by
    have := twin_range x.1 x.2
    have := hw i hi hu
    unfold z
    omega
  have he' := congrArg readInk he
  rw [read_paint (ht _ hx),read_paint (ht _ hy)] at he'
  unfold z at he'
  have hh' := twin_read x.1 x.2
  rw [he',twin_read] at hh'
  exact hh'.symm

end PrefixChoice.Window.Game
