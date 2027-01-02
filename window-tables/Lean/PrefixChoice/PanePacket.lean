module
public import PrefixChoice.PaneStock

/-!
# Extracting a whole packet of disjoint pairs with identical tails
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

theorem identical [Fintype X] (S : Finset Y) (f : Y → X) (hm : 0 < m)
    (hs : m * Fintype.card X < #S) :
    ∃ R : ℕ → Y, (∀ j < m, R j ∈ S) ∧
      (∀ a < m, ∀ b < m, R a = R b → a = b) ∧
      ∀ a < m, f (R a) = f (R 0) := by
  obtain ⟨v,hv⟩ := common_value f m hs
  let D := S.filter fun y => f y = v
  change m ≤ #D at hv
  let g := D.equivFin.symm
  let a (i : ℕ) : Fin #D := if hi : i < m then ⟨i,hi.trans_le hv⟩ else ⟨0,hm.trans_le hv⟩
  refine ⟨fun i => (g (a i)).val,fun i _ => (mem_filter.mp (g (a i)).property).1,?_,?_⟩
  · intro i hi j hj h
    have he := congrArg Fin.val (g.injective (Subtype.ext h))
    simpa [a,hi,hj] using he
  intro i _
  exact (mem_filter.mp (g (a i)).property).2.trans (mem_filter.mp (g (a 0)).property).2.symm

/-- A group of ordered pairs at one scale. -/
structure Packet (S : Finset Y) (f : ℕ → Y → α) (n m u v : ℕ) (R : ℕ → Bool → Y) : Prop where
  mem : ∀ a < m, ∀ b, R a b ∈ S
  inj : ∀ a < m, ∀ c < m, ∀ b e, R a b = R c e → a = c ∧ b = e
  early : ∀ a < m, ∀ b k, k+u ≤ n → f k (R a b) = f k (R a false)
  late : ∀ a < m, ∀ b k, k < v → f (n-k) (R a b) = f (n-k) (R 0 b)

theorem order_pair {D : Finset Y} (hd : #D = 2) :
    ∃ g : Bool → Y, Function.Injective g ∧ ∀ b, g b ∈ D := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hd
  refine ⟨fun b => if b then y else x,?_,?_⟩
  · rintro ⟨⟩ ⟨⟩ <;> simp [hxy,hxy.symm]
  intro b
  cases b <;> simp

theorem packet [Fintype α] (S : Finset Y) (f : ℕ → Y → α) (n u v : ℕ)
    (hm : 0 < m)
    (hs : #(S.image (headPart f (n+1-u))) + 2*(m*Fintype.card α^(2*v)) < #S) :
    ∃ R, Packet S f n m u v R := by
  obtain ⟨D,hd,hb,hc⟩ := pack_pairs S (headPart f (n+1-u))
  have hD : m*Fintype.card (Bool → Fin v → α) < #D := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
    rw [Nat.mul_comm v]
    omega
  have hn := card_pos.mp (show 0 < #S by omega)
  have : Nonempty Y := ⟨hn.choose⟩
  have g' (b) (h : b ∈ D) := order_pair (hb b h).2.1
  choose! g hg hmem using g'
  let code (b : Finset Y) (a : Bool) (k : Fin v) := f (n-k.val) (g b a)
  obtain ⟨R,hr,hi,ht⟩ := identical D code hm hD
  refine ⟨fun i => g (R i), fun i h a => (hb _ (hr i h)).1 (hmem _ (hr i h) a),?_,?_,?_⟩
  · intro i h j hj a c he
    have he' : R i = R j := by
      by_contra hne
      exact disjoint_left.mp (hd (hr i h) (hr j hj) hne)
        (hmem _ (hr i h) a) (he.symm ▸ hmem _ (hr j hj) c)
    have hij := hi i h j hj he'
    subst j
    exact ⟨rfl,hg _ (hr i h) he⟩
  · intro i h a k hk
    obtain ⟨hs',h2,hk'⟩ := hb _ (hr i h)
    have pair := pair_from_head hs' h2 hk'
    exact card_le_one.mp (pair.earlier k (by omega)) _
      (mem_image_of_mem _ (hmem _ (hr i h) a)) _ (mem_image_of_mem _ (hmem _ (hr i h) false))
  intro i h a k hk
  exact congrFun (congrFun (ht i h) a) ⟨k,hk⟩

end PrefixChoice.Window.Game
