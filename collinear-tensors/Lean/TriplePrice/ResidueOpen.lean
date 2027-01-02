module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Data.Nat.Log
public import TriplePrice.CommutingLift

/-!
# One integral matrix substitution meeting a residue open condition

Over an infinite residue field the block width is one. Over a finite field of
order Q it suffices to take any positive f with Q^f greater than the degree.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open MvPolynomial IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

def width (k : Type*) (N : ℕ) : ℕ := Nat.log (Nat.card k) N + 1

theorem width_pos (k : Type*) (N : ℕ) : 0 < width k N := Nat.succ_pos _

theorem width_infinite (k : Type*) [Infinite k] (N : ℕ) : width k N = 1 := by
  simp [width, Nat.card_eq_zero_of_infinite]

theorem map_degree_le {A B σ : Type*} [CommRing A] [CommRing B] (h : A →+* B)
    (p : MvPolynomial σ A) : (MvPolynomial.map h p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset h p)

variable {σ : Type} [Finite σ]

theorem avoid_finite {k : Type*} [Field k] (L : Type) [Field L] [Finite L]
    [Algebra k L] (p : MvPolynomial σ k) (hp : p ≠ 0) (hd : p.totalDegree < Nat.card L) :
    ∃ y : σ → L, aeval y p ≠ 0 := by
  let := Fintype.ofFinite L
  let t := MvPolynomial.map (algebraMap k L) p
  have ht : t ≠ 0 := by
    intro eq
    exact hp (MvPolynomial.map_injective _ (algebraMap k L).injective (eq.trans (map_zero _).symm))
  rw [Nat.card_eq_fintype_card] at hd
  by_contra! h
  apply ht
  apply MvPolynomial.eq_zero_of_eval_eq_zero σ L
  · intro y
    unfold t
    rw [eval_map]
    exact h y
  · apply restrictTotalDegree_le_restrictDegree
    rw [mem_restrictTotalDegree]
    exact (map_degree_le _ p).trans (Nat.le_sub_one_of_lt hd)

theorem unit_open (p : MvPolynomial σ R) (hp : MvPolynomial.map (residue R) p ≠ 0)
    (f : ℕ) (hf : 0 < f)
    (hfin : Finite (ResidueField R) → p.totalDegree < Nat.card (ResidueField R) ^ f)
    (hinf : Infinite (ResidueField R) → f = 1) :
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R, IsUnit (ρ p).det := by
  let k := ResidueField R
  let q := MvPolynomial.map (residue R) p
  rcases finite_or_infinite (ResidueField R) with h | h
  · obtain ⟨r, hr⟩ := CharP.exists k
    have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
    have : NeZero f := ⟨hf.ne'⟩
    let L := FiniteField.Extension k r f
    have hd : q.totalDegree < Nat.card L := by
      rw [FiniteField.natCard_extension]
      exact lt_of_le_of_lt (map_degree_le _ p) (hfin h)
    obtain ⟨y, hy⟩ := avoid_finite L q hp hd
    let b := Field.powerBasisOfFiniteOfSeparable k L
    have e : f = b.dim := (FiniteField.finrank_extension k r f).symm.trans b.finrank
    obtain ⟨ρ, hρ⟩ := lift_det_units b y
    rw [e]
    exact ⟨ρ, hρ p hy⟩
  · have he : ∃ y : σ → k, aeval y q ≠ 0 := by
      by_contra! hall
      exact hp (MvPolynomial.funext fun y => (hall y).trans (map_zero (eval y)).symm)
    obtain ⟨y, hy⟩ := he
    let b := Field.powerBasisOfFiniteOfSeparable k k
    have e : f = b.dim := by rw [hinf h, ← b.finrank, Module.finrank_self]
    obtain ⟨ρ, hρ⟩ := lift_det_units b y
    rw [e]
    exact ⟨ρ, hρ p hy⟩

/-- The same blocks make all the specified determinants units. -/
theorem simultaneous_units {ι : Type*} [Fintype ι] (p : ι → MvPolynomial σ R)
    (hp : ∀ i, MvPolynomial.map (residue R) (p i) ≠ 0) (N : ℕ)
    (hN : (∑ i, (p i).totalDegree) ≤ N) :
    let f := width (ResidueField R) N
    ∃ ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R, ∀ i, IsUnit (ρ (p i)).det := by
  classical
  let P := ∏ i, p i
  have hP : MvPolynomial.map (residue R) P ≠ 0 := by
    unfold P
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  obtain ⟨ρ, hρ⟩ := unit_open P hP _ (width_pos (ResidueField R) N)
    (fun _ => lt_of_le_of_lt ((totalDegree_finsetProd _ p).trans hN)
      (Nat.lt_pow_succ_log_self Finite.one_lt_card N)) (fun _ => width_infinite _ _)
  refine ⟨ρ, fun i => ?_⟩
  obtain ⟨u, hu⟩ : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  rw [hu, map_mul, Matrix.det_mul] at hρ
  exact isUnit_of_mul_isUnit_left hρ

end TriplePrice.Descent
