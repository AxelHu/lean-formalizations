module
public import TriplePrice.Triangular

/-!
# Triangular couplings of balanced linear maps

Use the same diagonal map on each associated grade of the column
filtration. The off-diagonal maps are unrestricted. The numerical
hypothesis is required only for strict inversions of the two orders.
-/

@[expose] public section
noncomputable section

namespace TriplePrice
open Finset

variable {K I J L M A B C D S T R Y Z : Type*} [Field K]

variable [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]
  [LinearOrder S] [LinearOrder T]

theorem grades_balanced
    {r : Y → Op K I J} {s : Z → Op K L M} {F : Y → Op K (I × L) (J × L)}
    {p : I → R} {q : J → R} {u : L → R} {v : M → R}
    {a : I → A} {b : J → B} {c : L → C} {d : M → D}
    (hr : Balanced r p q a b) (hs : Balanced s u v c d) (hg : ColumnTriangular c r F)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hu : ∀ l, 0 ≤ u l) (hv : ∀ m, 0 ≤ v m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hsw : ∀ i j l m, b i < b j → c l < c m → q i * u m ≤ q j * u l)
    {e : I × L → S} {f : J × M → T} (he : Function.Injective e) (hf : Function.Injective f)
    (hpe : ∀ x y, e x ≤ e y → prodWeight p u y ≤ prodWeight p u x)
    (hvf : ∀ x y, f x ≤ f y → prodWeight q v x ≤ prodWeight q v y) :
    Balanced (afterColumns F s) (prodWeight p u) (prodWeight q v) e f := by
  refine balanced_triangular hg hr hs hp hq hu hv ha hb hc hd ?_ he hf hpe hvf
  rintro ⟨i,m⟩ ⟨j,l⟩ hcol hrow
  change toLex (c l,b j) ≤ toLex (c m,b i) at hcol
  change toLex (b i,c m) ≤ toLex (b j,c l) at hrow
  simp only [Prod.Lex.le_iff] at hcol hrow
  rcases hcol with h₁|⟨h₁,h₂⟩ <;> rcases hrow with h₃|⟨h₃,h₄⟩
  · exact hsw i j l m h₃ h₁
  · exact (not_lt_of_ge h₄ h₁).elim
  · exact (not_lt_of_ge h₂ h₃).elim
  · rw [hc h₁,hb h₃]

end TriplePrice
