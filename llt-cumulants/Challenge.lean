module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Schur positivity of shifted LLT and higher Macdonald cumulants

This statement file uses Mathlib alone. The color set has s+1 elements.
For each set partition, multiply the polynomials on its blocks. Give the
product for k blocks weight (-1)^(k-1) (k-1)! and divide the sum by (q-1)^s.
Both the exact division and Schur positivity are conclusions.

The coefficient of a Schur polynomial indexed by a weakly decreasing
vector a is extracted at a + (n-1,...,0) after multiplication by the
descending Vandermonde. The alphabet size n is arbitrary.
-/

@[expose] public section
noncomputable section
namespace CommutingLifts.Cumulants
open Finset
open scoped Classical

namespace Restrictions

/-- The s + 1 colors, with one distinguished color. -/
abbrev Clr (s : ℕ) := Option (Fin s)
/-- A set partition of the colors, encoded by its equivalence relation. -/
abbrev Part (s : ℕ) := Setoid (Clr s)

theorem partitions_finite (s : ℕ) : Finite (Part s) := by
  let f := fun p : Part s => p.r
  exact Finite.of_injective f fun _ _ h =>
    Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b)

variable {s : ℕ}

/-- The number of blocks of the partition. -/
def blocks (p : Part s) : ℕ := by
  classical
  exact Fintype.card (Quotient p)

end Restrictions
open Restrictions

namespace ChainWeight

/-- The finite enumeration of set partitions used in the cumulant sum. -/
@[instance_reducible] def partType (s : ℕ) : Fintype (Part s) := by
  have := partitions_finite s
  exact Fintype.ofFinite _

end ChainWeight

namespace Series
variable {s : ℕ}

/-- The Möbius coefficient from this partition to the one-block partition. -/
def mu (π : Part s) := (-1 : ℤ)^(blocks π - 1) * (blocks π - 1).factorial

end Series

namespace ColorTable
universe u_4

/-- Pairs of distinct indices written in increasing order. -/
abbrev Pairs (V : Type u_4) [LinearOrder V] := {p : V × V // p.1 < p.2}

end ColorTable
open ColorTable

namespace Blocks
variable {T : Type*} [LinearOrder T] {s : ℕ}

/-- Forget the restriction to a subset, retaining the order of the pair. -/
def forget {p : T → Prop} (z : Pairs (Subtype p)) : Pairs T :=
  ⟨(z.val.1.val,z.val.2.val),z.property⟩

/-- The block containing the color of component t. -/
def block (c : T → Clr s) (π : Part s) (t : T) : Quotient π := Quotient.mk π (c t)

end Blocks

namespace Alternant
open Equiv MvPolynomial
variable {n : ℕ} {V I : Type*} [Fintype V] {R : Type*} [CommRing R]

/-- The multiplicity of each letter in a filling. -/
def freq (w : V → I) (i : I) := ∑ x, if w x = i then 1 else 0

/-- Convert a finite exponent vector to the monomial index type. -/
def expVec (b : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm b

/-- The descending sequence n-1, n-2, ..., 0. -/
def deltaVec (i : Fin n) := n-1-i.val
/-- The exponent vector after adding the descending staircase. -/
def shifted (a : Fin n → ℕ) := expVec fun i => a i + deltaVec i

/-- Determinant with descending exponents. Rows are indexed by powers
and columns by variables, so no reversal sign is needed. -/
def alternant (R : Type*) [CommRing R] (b : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  Matrix.det (Matrix.of fun i j => (X j : MvPolynomial (Fin n) R) ^ (b i))

/-- The Vandermonde determinant with descending powers. -/
def vandermonde (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R :=
  alternant R deltaVec

/-- The ordinary bialternant coefficient [x^(a+δ)] Δ F. -/
def schurCoeff (a : Fin n → ℕ) (F : MvPolynomial (Fin n) R) : R :=
  (vandermonde R n * F).coeff (shifted a)

/-- Sum the monomials of all fillings with the indicated weights. -/
def enumerate (w : (V → Fin n) → R) : MvPolynomial (Fin n) R :=
  ∑ u, monomial (expVec (freq u)) (w u)

/-- Symmetry under permutation of variables. -/
def Symmetric (F : MvPolynomial (Fin n) R) := ∀ σ : Perm (Fin n), rename σ F = F

end Alternant

/-- Columns of each component are ordered right to left. Rows increase upwards.
The fields give skew intervals, all their cells, and the order by adjusted content.
The original attacks below use diagram order for ties. -/

structure Grid (V C T : Type*) [LinearOrder V] [LinearOrder C] [LinearOrder T] where
  col : V → C
  row : V → ℤ
  diag : C → T
  x : C → ℤ
  lo : C → ℤ
  hi : C → ℤ
  sorted : Monotone diag
  bounds : ∀ a b, a < b → diag a = diag b → x b < x a ∧ lo a ≤ lo b ∧ hi a ≤ hi b
  low : ∀ u, lo (col u) ≤ row u
  high : ∀ u, row u ≤ hi (col u)
  full : ∀ a y, lo a ≤ y → y ≤ hi a → ∃ v, col v = a ∧ row v = y
  between : ∀ a b, a < b → diag a = diag b → lo b ≤ hi a → x b + 1 < x a →
    ∃ c, a < c ∧ c < b ∧ x c = x b + 1
  order : ∀ u v, u < v ↔
    x (col u) - row u < x (col v) - row v ∨
    x (col u) - row u = x (col v) - row v ∧ col u < col v

namespace Grid
variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

/-- The content of a box, column coordinate minus row coordinate. -/
def ct (u : V) := g.x (g.col u) - g.row u

/-- The diagram component containing a cell. -/
def tag (u : V) := g.diag (g.col u)

/-- The cell u lies immediately above v in its column. -/
def Vert (u v : V) : Prop :=
  g.col u = g.col v ∧ g.row u = g.row v + 1

/-- The cell v lies immediately to the right of u in the same diagram. -/
def Horiz (u v : V) : Prop :=
  g.tag u = g.tag v ∧ g.x (g.col v) = g.x (g.col u) + 1 ∧ g.row u = g.row v

variable {L : Type*} [LinearOrder L]

/-- A filling weakly increasing to the right and strictly increasing upwards. -/
structure Valid (w : V → L) : Prop where
  vert : ∀ u v, g.Vert u v → w v < w u
  horiz : ∀ u v, g.Horiz u v → w u ≤ w v

end Grid
namespace Grid

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)
variable {L : Type*} [Fintype V] [Fintype C] [LinearOrder L]

/-- The original attacks. This definition makes no reference to the
offset order of individual columns or to the auxiliary internal graph. -/
def original (t : Pairs T) (u v : V) :=
  (g.tag u = t.val.1 ∧ g.tag v = t.val.2 ∧ g.ct u = g.ct v) ∨
  (g.tag v = t.val.1 ∧ g.tag u = t.val.2 ∧ g.ct v = g.ct u + 1)

/-- The number of inverted attacking pairs between the indicated components. -/
def attacks (w : V → L) (t : Pairs T) :=
  #{e : V × V | g.original t e.1 e.2 ∧ w e.2 < w e.1}

end Grid
namespace Grid

variable {T V C L : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype V] [Fintype C] [Fintype T] (g : Grid V C T) {s n : ℕ}

/-- All cells belonging to components selected by p. -/
abbrev Region (p : T → Prop) := {x : V // p (g.tag x)}

/-- The semistandard conditions restricted to a union of components. -/
def legal {p : T → Prop} (u : g.Region p → L) :=
  (∀ i j, g.Vert i.val j.val → u j < u i) ∧ (∀ i j, g.Horiz i.val j.val → u i ≤ u j)


/-- The inverted attacking pairs of a component pair in a restricted filling. -/
def localInv {p : T → Prop} (w : g.Region p → L) (z : Pairs (Subtype p)) :=
  Fintype.card {a : g.Region p × g.Region p //
    g.original (Blocks.forget z) a.1.val a.2.val ∧ w a.2 < w a.1}

end Grid

namespace Ribbon
open Alternant Polynomial
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

/-- Cells specified by column and zero-based height from the bottom. -/
abbrev Box (h : T → ℕ) := (t : T) × Fin (h t)

/-- The bit at j encodes the step from zero-based height j to j+1. -/
structure Mask (h : T → ℕ) where
  up : T → ℕ → Prop
  bound : ∀ t j, up t j → j+1 < h t

/-- The lower of two vertically consecutive cells. -/
def lo (t : T) (j : ℕ) (e : j+1 < h t) : Box h := ⟨t,⟨j,Nat.lt_of_succ_lt e⟩⟩
/-- The higher of two vertically consecutive cells. -/
def hi (t : T) (j : ℕ) (e : j+1 < h t) : Box h := ⟨t,⟨j+1,e⟩⟩

/-- Mark each step where the entry above is strictly larger. -/
def desc (w : Box h → L) : Mask h where
  up t j := ∃ e : j+1 < h t, w (lo t j e) < w (hi t j e)
  bound _ _ e := e.choose

variable [LinearOrder T]

/-- Left to right in one row, or from the right column one row higher. -/
def attack (t : Pairs T) (a b : Box h) : Prop :=
  (a.1 = t.val.1 ∧ b.1 = t.val.2 ∧ a.2.val = b.2.val) ∨
  (b.1 = t.val.1 ∧ a.1 = t.val.2 ∧ a.2.val = b.2.val + 1)

/-- Inverted attacking pairs between two specified columns. -/
abbrev Invs (w : Box h → L) (t : Pairs T) :=
  {p : Box h × Box h // attack t p.1 p.2 ∧ w p.2 < w p.1}

namespace Mask
variable (m : Mask h)

/-- Arm cells directly to the right of a descent, by later column. -/
abbrev Tests (t : Pairs T) :=
  {j : Fin (h t.val.1) // m.up t.val.1 j.val ∧ j.val+1 < h t.val.2}

/-- The number of marked descents with a cell in the specified column to their right. -/
def arm (t : Pairs T) : ℕ := Fintype.card (m.Tests t)

end Mask
variable [Fintype T]

/-- Ordinary HHL inversion statistic of a single list of columns. -/
def inv (w : Box h → L) :=
  ∑ z : Pairs T, (Fintype.card (Invs w z) - (desc w).arm z)

/-- Each descent contributes leg + 1. The bottom cell has index 0,
so a step starting at j ends in row j+2 in the one-based convention. -/
def major (m : Mask h) : ℕ :=
  ∑ t, ∑ j : Fin (h t), if m.up t j.val then h t - (j.val+1) else 0

/-- Inner variable q, outer variable t. -/
abbrev QT := Polynomial ℤ[X]

/-- The monomial in q and t with the given exponents. -/
def mon (q t : ℕ) : QT := C ((X : ℤ[X]) ^ q) * X^t

/-- Modified Macdonald polynomial defined by the HHL filling formula
on the supplied ordered list of column heights. -/
def modified (h : T → ℕ) (n : ℕ) : MvPolynomial (Fin n) QT :=
  enumerate (fun w : Box h → Fin n => mon (inv w) (major (desc w)))

/-- Map both polynomial variables from natural to integer coefficients. -/
def liftQT (Q : Polynomial ℕ[X]) : QT :=
  Q.map (Polynomial.mapRingHom (Nat.castRingHom ℤ))

end Ribbon

namespace Input
open Ribbon
variable {s H : ℕ}

/-- One ordinary partition per color in row notation, with trailing
zeros allowed. H may be zero, and any colors can be empty. -/
structure Rows (s H : ℕ) where
  len : Clr s → Fin H → ℕ
  decreasing : ∀ c, Antitone (len c)

/-- The conjugate partition, counting the rows extending into each column. -/
def conjugate (r : Fin H → ℕ) (i : Fin (univ.sup r)) :=
  #{j | i.val < r j}

/-- HHL definition on one partition, with the columns in the
canonical order computed solely from that partition. -/
def HHL (r : Fin H → ℕ) (n : ℕ) :=
  modified (conjugate r) n

namespace Rows
variable (A : Rows s H)

/-- The rowwise sum of the partitions selected by p. -/
def partialRow (p : Clr s → Prop) (i : Fin H) :=
  ∑ c : Clr s, if p c then A.len c i else 0

variable (π : Part s) (j : Quotient π)

/-- The partition obtained by rowwise addition within block j. -/
def blockRow : Fin H → ℕ := A.partialRow (fun c => Quotient.mk π c = j)

attribute [local instance] ChainWeight.partType

/-- The Möbius sum of products of modified Macdonald polynomials on the blocks. -/
def raw (n : ℕ) : MvPolynomial (Fin n) QT :=
  ∑ ρ : Part s, Series.mu ρ • ∏ b : Quotient ρ, HHL (A.blockRow ρ b) n

end Rows
end Input
end CommutingLifts.Cumulants
end
end

@[expose] public section
noncomputable section
namespace CumulantTheorems
open CommutingLifts.Cumulants ColorTable Alternant Restrictions Polynomial Finset
open scoped Classical
attribute [local instance] ChainWeight.partType

section LLT
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
  [Fintype V] [Fintype C] [Fintype T] {s n : ℕ}
  (g : Grid V C T) (color : T → Clr s) (b : Pairs T → ℕ)

/-- Count attacks in strict decrease on the block, subtracting one shift per pair. -/
def shiftedBlock {p : T → Prop} (w : g.Region p → Fin n) : ℤ[X] :=
  if g.legal w then
    X ^ (∑ t : Pairs (Subtype p), (g.localInv w t - b (Blocks.forget t)))
  else 0

/-- The LLT polynomial of the components selected by p. -/
def lltBlock (p : T → Prop) (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  Alternant.enumerate (fun w : g.Region p → Fin n => shiftedBlock g b w)

/-- The Möbius sum of products of the shifted LLT polynomials on the blocks. -/
def lltNumerator (n : ℕ) : MvPolynomial (Fin n) ℤ[X] :=
  ∑ π : Part s, Series.mu π • ∏ j : Quotient π,
    lltBlock g b (fun t => Blocks.block color π t = j) n

/-- Every pair shift is bounded by the corresponding inversion count for
every legal filling. This allows both zero and minimum-inversion shifts. -/
theorem shifted_llt
    (legal : ∀ t, ∀ w : V → ℕ, g.Valid w → b t ≤ g.attacks w t)
    (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) ℤ[X],
      lltNumerator g color b n = MvPolynomial.C ((X - 1)^s : ℤ[X]) * F ∧
      Symmetric F ∧
      ∀ a : Fin n → ℕ, Antitone a →
        ∃ p : ℕ[X], schurCoeff a F = p.map (Nat.castRingHom ℤ) := by
  sorry

end LLT

/-- The inputs are weakly decreasing row lengths. Each block uses their
componentwise sum. The modified Macdonald polynomial uses the ordinary
Haglund–Haiman–Loehr filling formula, with q inside and t outside. -/
theorem hhl_macdonald {s H : ℕ} (A : Input.Rows s H) (n : ℕ) :
    ∃ F : MvPolynomial (Fin n) Ribbon.QT,
      A.raw n = MvPolynomial.C (C ((X - 1)^s : ℤ[X])) * F ∧
      Symmetric F ∧
      ∀ a : Fin n → ℕ, Antitone a →
        ∃ p : Polynomial ℕ[X], schurCoeff a F = Ribbon.liftQT p := by
  sorry

end CumulantTheorems
end
end
