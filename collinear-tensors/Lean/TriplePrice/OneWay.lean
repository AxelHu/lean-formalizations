module
public import TriplePrice.BinaryMix

@[expose] public section
noncomputable section
namespace TriplePrice.OneWay

variable {K I M Y Z R A D S T : Type*} [Field K]

open Binary

def col (l : Bool) (x : I × Bool → K) : I → K := fun i => x (i,l)

def arrow (r h : Op K I Bool) : Op K (I × Bool) (Bool × Bool) where
  toFun x t := r (col t.2 x) t.1 + if t.2 then h (col false x) t.1 else 0
  map_add' := by
    intro x y
    have he (l : Bool) : col l (x+y) = col l x + col l y := rfl
    funext t
    simp only [he,map_add,Pi.add_apply]
    split <;> ring
  map_smul' := by
    intro c x
    have he (l : Bool) : col l (c • x) = c • col l x := rfl
    funext t
    simp only [he,map_smul,Pi.smul_apply,smul_add,RingHom.id_apply]
    split <;> simp

variable [Fintype I] [Fintype M] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [LinearOrder A] [LinearOrder D] [LinearOrder S] [LinearOrder T]

theorem balanced {r : Y → Op K I Bool} {s : Z → Op K Bool M} (h : Y → Op K I Bool)
    {p : I → R} {q u : Bool → R} {v : M → R}
    {a : I → A} {d : M → D}
    (hr : Balanced r p q a bit) (hs : Balanced s u v bit d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hu : ∀ l, 0 ≤ u l) (hv : ∀ m, 0 ≤ v m)
    (ha : Function.Injective a) (hd : Function.Injective d)
    (hsw : q true * u false ≤ q false * u true)
    {e : I × Bool → S} {f : Bool × M → T} (he : Function.Injective e) (hf : Function.Injective f)
    (hpe : ∀ x y, e x ≤ e y → prodWeight p u y ≤ prodWeight p u x)
    (hvf : ∀ x y, f x ≤ f y → prodWeight q v x ≤ prodWeight q v y) :
    Balanced (afterColumns (fun y => arrow (r y) (h y)) s) (prodWeight p u) (prodWeight q v) e f := by
  refine mixed_balance ?_ ?_ hr hs hp hq hu hv ha hd hsw he hf hpe hvf
  · intro y x i
    change r y (col false x) i + (if false then h y (col false x) i else 0) = r y (col false x) i
    simp
  intro y x hz i
  have heq : col false x = 0 := funext hz
  change r y (col true x) i + (if true then h y (col false x) i else 0) = r y (col true x) i
  simp [heq]

end TriplePrice.OneWay
