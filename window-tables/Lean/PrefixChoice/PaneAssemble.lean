module
public import PrefixChoice.PanePacket

/-!
# Assembling disjoint stocks one shell at a time
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

def upTo (m h : ℕ) (x : Row) :=
  x.1.1 ≤ h ∧ x.1.2 < m ∧ (x.1.1 = 0 → x.1.2 = 0)

noncomputable def spent (m h : ℕ) (R : Row → Y) :=
  (both (range (h+1) ×ˢ range m)).image R

theorem mem_spent {x : Row} (hx : upTo m h x) (R : Row → Y) : R x ∈ spent m h R :=
  mem_image_of_mem _ (mem_both.mpr (mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hx.1),mem_range.mpr hx.2.1⟩))

theorem spent_le (m h : ℕ) (R : Row → Y) : #(spent m h R) ≤ 2*((h+1)*m) := by
  refine card_image_le.trans ?_
  rw [size_both,card_product,card_range,card_range]

def Fits (S : Finset Y) (f : ℕ → Y → α) (w : ℕ → ℕ)
    (n : ℕ) (R : Row → Y) (x : Row) : Prop :=
  R x ∈ S ∧
  (∀ k, k+w x.1.1 ≤ n → f k (R x) = f k (R (x.1,false))) ∧
  (∀ k, k < w (x.1.1-1) → f (n-k) (R x) = f (n-k) (R (sample (mark x))))

structure Batch (S : Finset Y) (f : ℕ → Y → α) (w : ℕ → ℕ)
    (n m h : ℕ) (R : Row → Y) : Prop where
  fits : ∀ x, upTo m h x → Fits S f w n R x
  inj : Set.InjOn R {x | upTo m h x}
  fresh : f n (R (sample (0,false))) ≠ f n (R (sample (0,true)))

variable {S : Finset Y} {f : ℕ → Y → α} {R U : Row → Y}

def addLayer (h : ℕ) (R U : Row → Y) (x : Row) := if x.1.1 ≤ h then R x else U x

theorem fits_add_old {x : Row} (h1 : x.1.1 ≤ h) (h2 : Fits S f w n R x) :
    Fits S f w n (addLayer h R U) x := by
  simpa only [Fits,addLayer,mark,sample,h1,ite_true] using h2

theorem fits_add_new {x : Row} (h1 : h < x.1.1)
    (h2 : Fits (S \ spent m h R) f w n U x) :
    Fits S f w n (addLayer h R U) x := by
  have hh : Fits S f w n U x := ⟨(mem_sdiff.mp h2.1).1,h2.2⟩
  simpa only [Fits,addLayer,mark,sample,not_le.mpr h1,ite_false] using hh

theorem Batch.add (B : Batch S f w n m h R) {P : Row → Prop}
    (ha : ∀ x, P x → x.1.1 ≤ h → upTo m h x)
    (hb : ∀ x, P x → h < x.1.1 → Fits (S \ spent m h R) f w n U x)
    (hi : ∀ x, P x → h < x.1.1 → ∀ y, P y → h < y.1.1 → U x = U y → x = y) :
    (∀ x, P x → Fits S f w n (addLayer h R U) x) ∧
    Set.InjOn (addLayer h R U) {x | P x} ∧
    f n (addLayer h R U (sample (0,false))) ≠ f n (addLayer h R U (sample (0,true))) := by
  refine ⟨fun x hx => ?_,?_,?_⟩
  · rcases le_or_gt x.1.1 h with hl|hl
    · exact fits_add_old hl (B.fits x (ha x hx hl))
    exact fits_add_new hl (hb x hx hl)
  · intro x hx y hy he
    unfold addLayer at he
    split at he <;> rename_i ht
    · split at he <;> rename_i hu
      · exact B.inj (ha x hx ht) (ha y hy hu) he
      have hd := (mem_sdiff.mp (hb y hy (not_le.mp hu)).1).2
      exact False.elim (hd (he ▸ mem_spent (ha x hx ht) R))
    split at he <;> rename_i hu
    · have hd := (mem_sdiff.mp (hb x hx (not_le.mp ht)).1).2
      exact False.elim (hd (he.symm ▸ mem_spent (ha y hy hu) R))
    exact hi x hx (not_le.mp ht) y hy (not_le.mp hu) he
  · simpa only [addLayer,sample,Nat.zero_le,ite_true] using B.fresh

end PrefixChoice.Window.Game
