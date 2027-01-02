module
public import TriplePrice.Triangular

/-!
# The resonant two-bit channel

An arbitrary error may enter the channel 0 → 1. Both orders end at the
high-probability bit. Their sole inversion compares (1,0) with (0,1).
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Binary
open Finset

variable {K I M A D S T R Y Z : Type*} [Field K]

def bit : Bool → ℕ
  | false => 1
  | true => 0

theorem bit_injective : Function.Injective bit := by
  rintro (_|_) (_|_) <;> simp [bit]

/-- A leading column acts through the prescribed map. An error on the
other column is unconstrained except for linearity. -/
theorem triangular_of_blocks
    {r : Y → Op K I Bool} {g : Y → Op K (I × Bool) (Bool × Bool)}
    (hzero : ∀ y x i, g y x (i,false) = r y (fun j => x (j,false)) i)
    (hone : ∀ y x, (∀ j, x (j,false) = 0) →
      ∀ i, g y x (i,true) = r y (fun j => x (j,true)) i) :
    ColumnTriangular bit r g := by
  intro y x t hx i
  cases t
  · exact hzero y x i
  · exact hone y x (fun j => hx j false (by decide)) i

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem bit_inversion {q u : Bool → R} (h : q true * u false ≤ q false * u true)
    (x y : Bool × Bool) (hc : cols bit bit y ≤ cols bit bit x)
    (hr : rows bit bit x ≤ rows bit bit y) :
    prodWeight q u x ≤ prodWeight q u y := by
  rcases x with ⟨_|_, _|_⟩ <;> rcases y with ⟨_|_, _|_⟩ <;>
    first | exact le_rfl | exact h | exfalso; revert hc; decide | exfalso; revert hr; decide

variable [Fintype I] [Fintype M] [LinearOrder A] [LinearOrder D]
  [LinearOrder S] [LinearOrder T]

theorem mixed_balance
    {r : Y → Op K I Bool} {s : Z → Op K Bool M}
    {g : Y → Op K (I × Bool) (Bool × Bool)}
    {p : I → R} {q u : Bool → R} {v : M → R} {a : I → A} {d : M → D}
    (hzero : ∀ y x i, g y x (i,false) = r y (fun j => x (j,false)) i)
    (hone : ∀ y x, (∀ j, x (j,false) = 0) →
      ∀ i, g y x (i,true) = r y (fun j => x (j,true)) i)
    (hr : Balanced r p q a bit) (hs : Balanced s u v bit d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hu : ∀ l, 0 ≤ u l) (hv : ∀ m, 0 ≤ v m)
    (ha : Function.Injective a) (hd : Function.Injective d)
    (h : q true * u false ≤ q false * u true)
    {e : I × Bool → S} {f : Bool × M → T} (he : Function.Injective e) (hf : Function.Injective f)
    (hpe : ∀ x y, e x ≤ e y → prodWeight p u y ≤ prodWeight p u x)
    (hvf : ∀ x y, f x ≤ f y → prodWeight q v x ≤ prodWeight q v y) :
    Balanced (afterColumns g s) (prodWeight p u) (prodWeight q v) e f :=
  balanced_triangular (triangular_of_blocks hzero hone) hr hs hp hq hu hv
    ha bit_injective bit_injective hd (bit_inversion h) he hf hpe hvf

end TriplePrice.Binary
