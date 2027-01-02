module
public import TriplePrice.Pivots

/-!
# Slices and lexicographic flags

The coordinates can be presented in two ways, for example as rows of
columns or columns of rows. A pivot for a lexicographic order is exactly
a pivot of the corresponding subspace of leading slices.
-/

@[expose] public section
noncomputable section

namespace TriplePrice
open Finset
open scoped Classical

variable {K C I J A B R : Type*} [Field K] [LinearOrder A] [LinearOrder B]

def outerKey (e : C ≃ I × J) (a : I → A) (b : J → B) (x : C) : A ×ₗ B :=
  toLex (a (e x).1, b (e x).2)

omit [LinearOrder A] [LinearOrder B] in
theorem outerKey_injective (e : C ≃ I × J) {a : I → A} {b : J → B}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (outerKey e a b) := by
  intro x y h
  have h' := toLex.injective h
  exact e.injective (Prod.ext (ha (congrArg Prod.fst h')) (hb (congrArg Prod.snd h')))

def face (e : C ≃ I × J) (a : I → A) (i : I)
    (U : Submodule K (C → K)) : Submodule K (J → K) where
  carrier := {v | ∃ x ∈ U, (∀ p, a i < a (e p).1 → x p = 0) ∧
    (fun j => x (e.symm (i,j))) = v}
  zero_mem' := ⟨0, U.zero_mem, fun _ _ => rfl, rfl⟩
  add_mem' := by
    rintro v w ⟨x, hx, hix, rfl⟩ ⟨y, hy, hiy, rfl⟩
    refine ⟨x+y, U.add_mem hx hy, ?_, rfl⟩
    intro p hp
    simp [hix p hp, hiy p hp]
  smul_mem' := by
    rintro c v ⟨x, hx, hix, rfl⟩
    refine ⟨c • x, U.smul_mem c hx, ?_, rfl⟩
    intro p hp
    simp [hix p hp]

theorem pivot_outerKey (e : C ≃ I × J) {a : I → A} (ha : Function.Injective a)
    (b : J → B) (U : Submodule K (C → K)) (i : I) (j : J) :
    Pivot (outerKey e a b) U (e.symm (i,j)) ↔ Pivot b (face e a i U) j := by
  constructor
  · rintro ⟨x, hx, hne, hp⟩
    refine ⟨fun t => x (e.symm (i,t)), ⟨x, hx, ?_, rfl⟩, hne, ?_⟩
    · intro p h
      exact hp p (by simp [outerKey, Prod.Lex.lt_iff, h])
    · intro t h
      exact hp _ (by simp [outerKey, Prod.Lex.lt_iff, h])
  · rintro ⟨v, ⟨x, hx, hix, rfl⟩, hne, hp⟩
    refine ⟨x, hx, hne, ?_⟩
    intro p h
    simp only [outerKey, Prod.Lex.lt_iff, ofLex_toLex, Equiv.apply_symm_apply] at h
    rcases h with hlt | ⟨heq, hlt⟩
    · exact hix p hlt
    · have hi := ha heq
      have hh := hp (e p).2 hlt
      simpa only [hi, Prod.mk.eta, Equiv.symm_apply_apply] using hh

variable [Fintype C] [Fintype I] [Fintype J]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def prodWeight (p : I → R) (q : J → R) (x : I × J) := p x.1 * q x.2

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_outerKey (e : C ≃ I × J) {a : I → A} (ha : Function.Injective a)
    (b : J → B) (p : I → R) (q : J → R) (w : C → R)
    (hw : ∀ x, w x = p (e x).1 * q (e x).2) (U : Submodule K (C → K)) :
    mass w (outerKey e a b) U = ∑ i, p i * mass q b (face e a i U) := by
  simp only [mass, pivots, sum_filter]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pivot_outerKey e ha b U i j, hw, Equiv.apply_symm_apply]
  split <;> simp

abbrev rows (a : I → A) (b : J → B) :=
  outerKey (Equiv.refl (I × J)) a b

abbrev cols (a : I → A) (b : J → B) :=
  outerKey (Equiv.prodComm I J) b a

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_rows {a : I → A} (ha : Function.Injective a) (b : J → B)
    (p : I → R) (q : J → R) (U : Submodule K (I × J → K)) :
    mass (prodWeight p q) (rows a b) U =
      ∑ i, p i * mass q b (face (Equiv.refl (I × J)) a i U) :=
  mass_outerKey _ ha b p q _ (fun _ => rfl) U

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_cols (a : I → A) {b : J → B} (hb : Function.Injective b)
    (p : I → R) (q : J → R) (U : Submodule K (I × J → K)) :
    mass (prodWeight p q) (cols a b) U =
      ∑ j, q j * mass p a (face (Equiv.prodComm I J) b j U) :=
  mass_outerKey _ hb a q p _ (fun x => mul_comm (p x.1) (q x.2)) U

/-- When output weights increase with the row key and input weights decrease
with the column key, leading columns cost at most leading rows. -/
theorem columns_le_rows {a : I → A} {b : J → B}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (p : I → R) (q : J → R) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpa : ∀ i i', a i ≤ a i' → p i ≤ p i')
    (hqb : ∀ j j', b j ≤ b j' → q j' ≤ q j)
    (Z : Submodule K (I × J → K)) :
    mass (prodWeight p q) (cols a b) Z ≤ mass (prodWeight p q) (rows a b) Z := by
  refine mass_le_of_inversions _ (fun x => mul_nonneg (hp x.1) (hq x.2))
    (outerKey_injective _ hb ha) (outerKey_injective _ ha hb) ?_ Z
  intro x y hcol hrow
  have hj : b y.2 ≤ b x.2 := (Prod.Lex.le_iff'.mp hcol).1
  have hi : a x.1 ≤ a y.1 := (Prod.Lex.le_iff'.mp hrow).1
  exact mul_le_mul (hpa _ _ hi) (hqb _ _ hj) (hq _) (hp _)

end TriplePrice
