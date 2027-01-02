module
public import TriplePrice.Slices

/-!
# Tensor stability of weighted subspace inequalities

The input flag lists indices by decreasing mass, the output flag by
increasing mass. A family acts on every vector in the input subspace.
Product families contain all independently chosen pairs of maps.
-/

@[expose] public section
noncomputable section

namespace TriplePrice
open Finset

variable {K I J L M A B C D S T R Y Z : Type*} [Field K]

abbrev Op (K I J : Type*) [Field K] := (I → K) →ₗ[K] (J → K)

def Carries (r : Y → Op K I J) (U : Submodule K (I → K)) (V : Submodule K (J → K)) : Prop :=
  ∀ y, ∀ x ∈ U, r y x ∈ V

def left (L : Type*) (f : Op K I J) : Op K (I × L) (J × L) where
  toFun x q := f (fun i => x (i,q.2)) q.1
  map_add' := by
    intro x z
    funext q
    exact congrFun (f.map_add (fun i => x (i,q.2)) (fun i => z (i,q.2))) q.1
  map_smul' := by
    intro c x
    funext q
    exact congrFun (f.map_smul c (fun i => x (i,q.2))) q.1

def right (J : Type*) (g : Op K L M) : Op K (J × L) (J × M) where
  toFun x q := g (fun l => x (q.1,l)) q.2
  map_add' := by
    intro x z
    funext q
    exact congrFun (g.map_add (fun l => x (q.1,l)) (fun l => z (q.1,l))) q.2
  map_smul' := by
    intro c x
    funext q
    exact congrFun (g.map_smul c (fun l => x (q.1,l))) q.2

def tensor (r : Y → Op K I J) (s : Z → Op K L M) (t : Y × Z) : Op K (I × L) (J × M) :=
  (right J (s t.2)).comp (left L (r t.1))

theorem tensor_apply (r : Y → Op K I J) (s : Z → Op K L M) (y : Y) (z : Z)
    (x : I × L → K) (j : J) (m : M) :
    tensor r s (y,z) x (j,m) = s z (fun l => r y (fun i => x (i,l)) j) m := rfl

theorem carries_split {r : Y → Op K I J} {s : Z → Op K L M}
    {U : Submodule K (I × L → K)} {V : Submodule K (J × M → K)}
    (h : Carries (tensor r s) U V) :
    ∃ W : Submodule K (J × L → K),
      Carries (fun y => left L (r y)) U W ∧ Carries (fun z => right J (s z)) W V := by
  let W : Submodule K (J × L → K) := ⨅ z, V.comap (right J (s z))
  refine ⟨W, ?_, ?_⟩
  · intro y x hx
    exact (Submodule.mem_iInf (fun z => V.comap (right J (s z)))).mpr (fun z => h (y,z) x hx)
  · intro z x hx
    exact (Submodule.mem_iInf (fun z => V.comap (right J (s z)))).mp hx z

theorem carries_left_face [LinearOrder C] {r : Y → Op K I J}
    {U : Submodule K (I × L → K)} {W : Submodule K (J × L → K)}
    (h : Carries (fun y => left L (r y)) U W) (c : L → C) (l : L) :
    Carries r (face (Equiv.prodComm I L) c l U) (face (Equiv.prodComm J L) c l W) := by
  rintro y v ⟨x, hx, hzero, rfl⟩
  refine ⟨left L (r y) x, h y x hx, ?_, rfl⟩
  intro q hq
  change r y (fun i => x (i,q.2)) q.1 = 0
  have h0 : (fun i => x (i,q.2)) = 0 := funext fun i => hzero (i,q.2) hq
  rw [h0, map_zero]
  rfl

theorem carries_right_face [LinearOrder B] {s : Z → Op K L M}
    {W : Submodule K (J × L → K)} {V : Submodule K (J × M → K)}
    (h : Carries (fun z => right J (s z)) W V) (b : J → B) (j : J) :
    Carries s (face (Equiv.refl (J × L)) b j W) (face (Equiv.refl (J × M)) b j V) := by
  rintro z v ⟨x, hx, hzero, rfl⟩
  refine ⟨right J (s z) x, h z x hx, ?_, rfl⟩
  intro q hq
  change s z (fun l => x (q.1,l)) q.2 = 0
  have h0 : (fun l => x (q.1,l)) = 0 := funext fun l => hzero (q.1,l) hq
  rw [h0, map_zero]
  rfl

variable [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [LinearOrder A] [LinearOrder B] [LinearOrder C] [LinearOrder D]
  [LinearOrder S] [LinearOrder T]

/-- Input pivots minimize the weight of a coordinate basis.
Output pivots maximize it. Only the two indicated flags are used. -/
def Balanced (r : Y → Op K I J) (p : I → R) (q : J → R) (a : I → A) (b : J → B) : Prop :=
  ∀ U V, Carries r U V → mass p a U ≤ mass q b V

theorem balanced_tensor
    {r : Y → Op K I J} {s : Z → Op K L M}
    {p : I → R} {q : J → R} {u : L → R} {v : M → R}
    {a : I → A} {b : J → B} {c : L → C} {d : M → D}
    (hr : Balanced r p q a b) (hs : Balanced s u v c d)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hu : ∀ l, 0 ≤ u l) (hv : ∀ m, 0 ≤ v m)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hd : Function.Injective d)
    (hqb : ∀ j j', b j ≤ b j' → q j ≤ q j')
    (huc : ∀ l l', c l ≤ c l' → u l' ≤ u l)
    {e : I × L → S} {f : J × M → T} (he : Function.Injective e) (hf : Function.Injective f)
    (hpe : ∀ x y, e x ≤ e y → prodWeight p u y ≤ prodWeight p u x)
    (hvf : ∀ x y, f x ≤ f y → prodWeight q v x ≤ prodWeight q v y) :
    Balanced (tensor r s) (prodWeight p u) (prodWeight q v) e f := by
  intro U V h
  obtain ⟨W, hL, hR⟩ := carries_split h
  calc
    mass (prodWeight p u) e U ≤ mass (prodWeight p u) (cols a c) U :=
      mass_le_of_inversions (prodWeight p u) (fun x => mul_nonneg (hp x.1) (hu x.2)) he
        (outerKey_injective _ hc ha) (fun i j hji _ => hpe j i hji) U
    _ ≤ mass (prodWeight q u) (cols b c) W := by
      rw [mass_cols _ hc, mass_cols _ hc]
      exact sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hr _ _ (carries_left_face hL c l)) (hu l)
    _ ≤ mass (prodWeight q u) (rows b c) W :=
      columns_le_rows hb hc q u hq hu hqb huc W
    _ ≤ mass (prodWeight q v) (rows b d) V := by
      rw [mass_rows hb, mass_rows hb]
      exact sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hs _ _ (carries_right_face hR b j)) (hq j)
    _ ≤ mass (prodWeight q v) f V :=
      mass_le_of_inversions (prodWeight q v) (fun x => mul_nonneg (hq x.1) (hv x.2))
        (outerKey_injective _ hb hd) hf (fun i j _ hij => hvf i j hij) V

end TriplePrice
