module
public import PrefixChoice.PaneResidues

/-!
# One infinite tree competes with all finite trees at once
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


def offered (H : α → X → Prop) (r d q b : ℕ) (j u : ℕ) :=
  ∃ g, Admitted H r d q j g ∧ u = credit q (lengthFactor r b)*g

variable [Fintype α] {T : Finset (ℕ → α)} {q g b : ℕ} {A : Finset α}

theorem offer_all (he : Fintype.card α = q) (hq : 2 ≤ q) (hb : q ≤ 2^b)
    (hr : 1 ≤ r) (hd : 2 ≤ d) (ha : #A = r+1) (hf : ¬Visible H A) :
    Offers H (r+d-1) (offered H r d q b) := by
  refine ⟨fun j => ⟨_,_,first_price he hq hd j,rfl⟩,?_,?_⟩
  · rintro j u ⟨g,hg,rfl⟩
    exact Nat.mul_pos (by unfold credit; omega) hg.1
  rintro j u ⟨g,⟨hg,h,hh,ht⟩,rfl⟩ m hm
  exact buy_round he hq hg hb ht hr hd ha hf (hm.trans hh.2.le)

theorem uniform_bound (F : History H (d+p+d-1) (offered H (d+p) d q b))
    (he : Fintype.card α = q) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm : Mesh H (d+p)) (hj : 1 ≤ j) (hc : Capped H T (d+p+d-1) j) :
    #(nodes T j) ≤ upperFactor (d+p) q * (2*credit q (lengthFactor (d+p) b)) *
      #(F.layer j) := by
  obtain ⟨g,hg⟩ := exists_least (H := H) (r := d+p) he hq hd j
  have hx := F.efficient hj ⟨g,hg.1,rfl⟩
  have h1 := hg.upper he hq hm hd hj hc
  apply Nat.le_of_mul_le_mul_left _ hg.1.1
  refine le_trans h1 (le_trans (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hx)) ?_)
  exact le_of_eq (by ac_rfl)

/-- The infinite path set may be replaced by its closure without
altering any finite prefix. For all j it realizes, within a fixed
factor, the maximum over all finite trees for that particular j.
History.interval locates every prefix between adjacent binary cylinders. -/
theorem universal (he : Fintype.card α = q) (hq : 2 ≤ q) (hb : q ≤ 2^b)
    (hd : 2 ≤ d) (hm : Mesh H (d+p)) (ha : #A = d+p+1) (hf : ¬Visible H A) :
    ∃ (W : ℕ → ℕ → α) (U : ∀ j, Finset (Fin j → α)),
    (∀ j x, x ∈ U j ↔ ∃ a, seg j (W a) = x) ∧
    (∀ j, ∀ y : Fin j → X, #((U j).filter fun x => hits H x y) ≤ d+p+d-1) ∧
    (∀ j, 1 ≤ j → ∀ T, Capped H T (d+p+d-1) j →
      #(nodes T j) ≤ upperFactor (d+p) q * (2*credit q (lengthFactor (d+p) b)) * #(U j)) ∧
    (∀ j, 1 ≤ j → ∃ k, 2^k ≤ #(U j) ∧ #(U j) ≤ 2^(k+1) ∧
      (∀ g, Admitted H (d+p) d q j g → j < credit q (lengthFactor (d+p) b)*g*2^(k+1)) ∧
      ∀ a b, (a%2^(k+1) = b%2^(k+1) → seg j (W a) = seg j (W b)) ∧
        (seg j (W a) = seg j (W b) → a%2^k = b%2^k)) := by
  have ho := offer_all he hq hb (by omega : 1 ≤ d+p) hd ha hf
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨F⟩ := ho.history a (by omega)
  refine ⟨F.path,F.layer,fun j => F.layer_iff (j := j),F.layer_lit,
    fun _ hj _ hc => uniform_bound F he hq hd hm hj hc,?_⟩
  intro j hj
  obtain ⟨k,hk,hu,hw,hc⟩ := F.interval hj
  refine ⟨k,hk,hu,?_,hc⟩
  intro g hg
  have hp : offered H (d+p) d q b j (credit q (lengthFactor (d+p) b)*g) :=
    ⟨g,hg,rfl⟩
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (ho.positive _ _ hp)) (hw _ hp)

end PrefixChoice.Window.Game
