module
public import PrefixChoice.PaneAssemble

/-!
# Constructing a stock from genuine growth at each backward cut
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

variable {S : Finset Y} {f : ℕ → Y → α} {R : Row → Y}

theorem initial (hw : w 0 = 1)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, (∀ j ≤ n, f j a = f j b) → a = b)
    (hs : #(S.image (headPart f n)) < #S) (m : ℕ) :
    ∃ R, Batch S f w n m 0 R := by
  obtain ⟨A,ha⟩ := current_pair hs
  obtain ⟨a,hi,hm⟩ := order_pair ha.two
  have he (b c : Bool) (j : ℕ) (hj : j < n) : f j (a b) = f j (a c) :=
    card_le_one.mp (ha.earlier j hj) _ (mem_image_of_mem _ (hm b))
      _ (mem_image_of_mem _ (hm c))
  refine ⟨fun x => a x.2,?_,?_,?_⟩
  · intro x hx
    refine ⟨ha.sub (hm _),?_,fun _ _ => rfl⟩
    intro k hk
    rw [Nat.eq_zero_of_le_zero hx.1,hw] at hk
    exact he _ _ _ hk
  · intro x hx y hy heq
    change upTo _ _ _ at hx hy
    have h₀ := Nat.eq_zero_of_le_zero hx.1
    have h₁ := Nat.eq_zero_of_le_zero hy.1
    exact Prod.ext (Prod.ext (h₀.trans h₁.symm) ((hx.2.2 h₀).trans (hy.2.2 h₁).symm)) (hi heq)
  intro heq
  have he' : a false = a true := by
    apply hsep _ (ha.sub (hm false)) _ (ha.sub (hm true))
    intro j hj
    rcases lt_or_eq_of_le hj with hlt|rfl
    · exact he _ _ _ hlt
    exact heq
  exact Bool.false_ne_true (hi he')

theorem Batch.successor [Fintype α] (B : Batch S f w n m h R) (hm : 0 < m)
    (hg : #(S.image (headPart f (n+1-w (h+1)))) +
      2*(m*Fintype.card α^(2*w h)) + 2*((h+1)*m) < #S) :
    ∃ R', Batch S f w n m (h+1) R' := by
  let D := S \ spent m h R
  have hsub : #(D.image (headPart f (n+1-w (h+1)))) ≤
      #(S.image (headPart f (n+1-w (h+1)))) :=
    card_le_card (image_mono _ sdiff_subset)
  obtain ⟨P,hP⟩ := packet D f n (w (h+1)) (w h) hm (by
    have hb := spent_le m h R
    have hc : #S - #(spent m h R) ≤ #D := le_card_sdiff _ _
    omega)
  let U (x : Row) := P x.1.2 x.2
  have ga (x : Row) (hx : upTo m (h+1) x) (hh : h < x.1.1) :
      Fits D f w n U x := by
    have ht : x.1.1 = h+1 := by have := hx.1; omega
    refine ⟨hP.mem _ hx.2.1 _,?_,?_⟩
    · intro k hk
      rw [ht] at hk
      exact hP.early _ hx.2.1 _ k hk
    intro k hk
    rw [ht,Nat.add_sub_cancel] at hk
    exact hP.late _ hx.2.1 _ k hk
  have gb (x : Row) (hx : upTo m (h+1) x) (tx : h < x.1.1)
      (y : Row) (hy : upTo m (h+1) y) (ty : h < y.1.1) (eq : U x = U y) : x = y := by
    obtain ⟨he,hb⟩ := hP.inj _ hx.2.1 _ hy.2.1 _ _ eq
    have := hx.1
    have := hy.1
    exact Prod.ext (Prod.ext (by omega) he) hb
  obtain ⟨h1,h2,h3⟩ := B.add (P := upTo m (h+1)) (U := U)
    (fun _ hx hx' => ⟨hx',hx.2⟩) ga gb
  exact ⟨_,h1,h2,h3⟩

theorem Batch.finish [Fintype α] (B : Batch S f w n m h R) (hm : 0 < m)
    (hg : m*Fintype.card α^(w h) + 2*((h+1)*m) < #S) :
    ∃ R', Stock S f w n m h R' := by
  let D := S \ spent m h R
  let code (x : Y) (k : Fin (w h)) := f (n-k.val) x
  obtain ⟨P,hP,hi,ht⟩ := identical D code hm (by
    rw [Fintype.card_fun,Fintype.card_fin]
    have hb := spent_le m h R
    have hc : #S - #(spent m h R) ≤ #D := le_card_sdiff _ _
    omega)
  let U (x : Row) := P x.1.2
  have ga (x : Row) (hx : Available m h x) (hh : h < x.1.1) :
      Fits D f w n U x := by
    have hl : x.1.1 = h+1 := by have := hx.1; omega
    refine ⟨hP _ hx.2.1,fun _ _ => rfl,?_⟩
    intro k hk
    rw [hl,Nat.add_sub_cancel] at hk
    exact congrFun (ht _ hx.2.1) ⟨k,hk⟩
  have gb (x : Row) (hx : Available m h x) (tx : h < x.1.1)
      (y : Row) (hy : Available m h y) (ty : h < y.1.1) (eq : U x = U y) : x = y := by
    have hx' : x.1.1 = h+1 := by have := hx.1; omega
    have hy' : y.1.1 = h+1 := by have := hy.1; omega
    exact Prod.ext (Prod.ext (hx'.trans hy'.symm) (hi _ hx.2.1 _ hy.2.1 eq))
      ((hx.2.2.2 hx').trans (hy.2.2.2 hy').symm)
  obtain ⟨h1,h2,h3⟩ := B.add (P := Available m h) (U := U)
    (fun _ hx hx' => ⟨hx',hx.2.1,hx.2.2.1⟩) ga gb
  exact ⟨_,fun x hx => (h1 x hx).1,h2,h3,fun x hx _ => (h1 x hx).2.1,
    fun x hx _ => (h1 x hx).2.2⟩

end PrefixChoice.Window.Game
