module
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

section

variable {R S : Type*} [CommRing R] [CommRing S]

def word (D : A → Matrix I I R) (u : List A) :=
  (u.map D).prod

theorem append (D : A → Matrix I I R) (u v : List A) :
    word D (u++v) = word D u * word D v := by
  simp [word]

theorem map (φ : R →+* S) (D : A → Matrix I I R) (u : List A) :
    (word D u).map φ = word (fun a => (D a).map φ) u := by
  induction u with
  | nil => simp [word,Matrix.map_one]
  | cons a u ih =>
    change (D a * word D u).map φ = (D a).map φ * word _ u
    rw [Matrix.map_mul,ih]

end

/-- A finite subset of a generating family, allowing an infinite index set. -/
theorem finite_indices {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (v : L → M) (z : L) :
    ∃ W : Finset L, z ∈ W ∧ ∀ u, ∃ c : W → R, ∑ i, c i • v i.val = v u := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range v)).mp
    (IsNoetherian.noetherian _)
  have h (x : s) : ∃ i, v i = x.val := hs x.property
  choose g hg using h
  let W := insert z (univ.image g)
  refine ⟨W,mem_insert_self ..,fun u => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun R (v := fun i : W => v i.val)).mp
  have hl : (↑s : Set M) ⊆ Set.range (fun i : W => v i.val) := by
    intro x hx
    let y : s := ⟨x,hx⟩
    exact ⟨⟨g y,mem_insert_of_mem (mem_image.mpr ⟨y,mem_univ _,rfl⟩)⟩,hg y⟩
  apply Submodule.span_mono hl
  rw [← he]
  exact Submodule.subset_span ⟨u,rfl⟩

abbrev Poly (A I : Type*) := MvPolynomial (A × I × I) ℤ

def generic (A I : Type*) (a : A) : Matrix I I (Poly A I) :=
  Matrix.of fun i j => MvPolynomial.X (a,i,j)

variable (A I) [Finite A]

/-- The same words suffice over every commutative ring, before the
entries or any valuation on them are chosen. -/
theorem universal :
    ∃ W : Finset (List A), [] ∈ W ∧
      ∀ {R : Type*} [CommRing R] (D : A → Matrix I I R) (u : List A),
        ∃ c : W → R, ∑ i, c i • word D i.val = word D u := by
  let v (u : List A) : I → I → Poly A I := fun i j => word (generic A I) u i j
  obtain ⟨W,hW,h⟩ := finite_indices (R := Poly A I) v []
  refine ⟨W,hW,?_⟩
  intro R _ D u
  obtain ⟨c,hc⟩ := h u
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun a : A × I × I => D a.1 a.2.1 a.2.2)
  have he : (fun a => (generic A I a).map φ) = D := by
    funext a
    ext i j
    exact MvPolynomial.eval₂Hom_X' _ _ (a,i,j)
  have hw (w : List A) (i j : I) : φ (v w i j) = word D w i j := by
    change ((word (generic A I) w).map φ) i j = _
    rw [map,he]
  refine ⟨fun i => φ (c i),?_⟩
  ext i j
  have h₁ := congrArg (fun b : I → I → Poly A I => φ (b i j)) hc
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hw,Matrix.sum_apply,
    Matrix.smul_apply] using h₁

end TriplePrice.Profile.Orbit
