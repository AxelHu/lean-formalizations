module
public import TriplePrice.Tensor

/-!
# A triangular channel may replace a tensor product

A left family preserves the leading-column filtration and induces the
same map on every column. Lower terms may be arbitrary. A right family
acts independently on the rows. The middle inequality only needs to hold
for pairs whose order changes when the two flags are interchanged.

In the binary specialization both middle orders end at the high-weight
bit. This is different from the flags used in the ordinary tensor lemma.
-/

@[expose] public section
noncomputable section
namespace TriplePrice
open Finset

variable {K I J L M A B C D S T R Y Z : Type*} [Field K]

def ColumnTriangular [LinearOrder C] (c : L → C)
    (r : Y → Op K I J) (f : Y → Op K (I × L) (J × L)) : Prop :=
  ∀ y x l, (∀ i t, c l < c t → x (i,t) = 0) →
    ∀ j, f y x (j,l) = r y (fun i => x (i,l)) j

theorem carries_triangular_face [LinearOrder C] {c : L → C}
    {r : Y → Op K I J} {f : Y → Op K (I × L) (J × L)}
    (hf : ColumnTriangular c r f)
    {U : Submodule K (I × L → K)} {W : Submodule K (J × L → K)}
    (h : Carries f U W) (l : L) :
    Carries r (face (Equiv.prodComm I L) c l U) (face (Equiv.prodComm J L) c l W) := by
  rintro y v ⟨x, hx, hzero, rfl⟩
  have hz : ∀ i t, c l < c t → x (i,t) = 0 := fun i t ht => hzero (i,t) ht
  refine ⟨f y x, h y x hx, ?_, ?_⟩
  · rintro ⟨j,t⟩ ht
    change c l < c t at ht
    rw [hf y x t (fun i s hs => hz i s (ht.trans hs)) j]
    have he : (fun i => x (i,t)) = 0 := funext fun i => hz i t ht
    rw [he, map_zero]
    rfl
  · exact funext (hf y x l hz)

def afterColumns (f : Y → Op K (I × L) (J × L)) (s : Z → Op K L M)
    (t : Y × Z) : Op K (I × L) (J × M) :=
  (right J (s t.2)).comp (f t.1)

theorem triangular_split {f : Y → Op K (I × L) (J × L)} {s : Z → Op K L M}
    {U : Submodule K (I × L → K)} {V : Submodule K (J × M → K)}
    (h : Carries (afterColumns f s) U V) :
    ∃ W : Submodule K (J × L → K),
      Carries f U W ∧ Carries (fun z => right J (s z)) W V := by
  let W : Submodule K (J × L → K) := ⨅ z, V.comap (right J (s z))
  refine ⟨W, ?_, ?_⟩
  · intro y x hx
    exact (Submodule.mem_iInf (fun z => V.comap (right J (s z)))).mpr (fun z => h (y,z) x hx)
  · intro z x hx
    exact (Submodule.mem_iInf (fun z => V.comap (right J (s z)))).mp hx z


variable [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]
  [LinearOrder S] [LinearOrder T]

theorem balanced_triangular
    {r : Y → Op K I J} {s : Z → Op K L M}
    {p : I → R} {q : J → R} {u : L → R} {v : M → R}
    {a : I → A} {b : J → B} {c : L → C} {d : M → D}
    {g : Y → Op K (I × L) (J × L)} (hg : ColumnTriangular c r g)
    (hr : Balanced r p q a b) (hs : Balanced s u v c d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hu : ∀ l, 0 ≤ u l) (hv : ∀ m, 0 ≤ v m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hmid : ∀ x y : J × L, cols b c y ≤ cols b c x → rows b c x ≤ rows b c y →
      prodWeight q u x ≤ prodWeight q u y)
    {e : I × L → S} {f : J × M → T} (he : Function.Injective e) (hf : Function.Injective f)
    (hpe : ∀ x y, e x ≤ e y → prodWeight p u y ≤ prodWeight p u x)
    (hvf : ∀ x y, f x ≤ f y → prodWeight q v x ≤ prodWeight q v y) :
    Balanced (afterColumns g s) (prodWeight p u) (prodWeight q v) e f := by
  intro U V h
  obtain ⟨W, hL, hR⟩ := triangular_split h
  calc
    mass (prodWeight p u) e U ≤ mass (prodWeight p u) (cols a c) U :=
      mass_le_of_inversions (prodWeight p u) (fun x => mul_nonneg (hp x.1) (hu x.2)) he
        (outerKey_injective _ hc ha) (fun i j hji _ => hpe j i hji) U
    _ ≤ mass (prodWeight q u) (cols b c) W := by
      rw [mass_cols _ hc, mass_cols _ hc]
      exact sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hr _ _ (carries_triangular_face hg hL l)) (hu l)
    _ ≤ mass (prodWeight q u) (rows b c) W :=
      mass_le_of_inversions (prodWeight q u) (fun x => mul_nonneg (hq x.1) (hu x.2))
        (outerKey_injective _ hc hb) (outerKey_injective _ hb hc) hmid W
    _ ≤ mass (prodWeight q v) (rows b d) V := by
      rw [mass_rows hb, mass_rows hb]
      exact sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hs _ _ (carries_right_face hR b j)) (hq j)
    _ ≤ mass (prodWeight q v) f V :=
      mass_le_of_inversions (prodWeight q v) (fun x => mul_nonneg (hq x.1) (hv x.2))
        (outerKey_injective _ hb hd) hf (fun i j _ hij => hvf i j hij) V


end TriplePrice
