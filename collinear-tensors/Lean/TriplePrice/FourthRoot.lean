module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Two integral bases for the fourth-root path and its weak long-edge twist

The proof takes place in an arbitrary domain containing a fourth root
i with i² = -1 and i ≠ 1. No division by two or Fourier inversion occurs.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Four

open Matrix
abbrev Idx := Fin 4
abbrev Vec (A : Type*) := Idx → A
abbrev Mat (A : Type*) := Matrix Idx Idx A

variable {A : Type*} [CommRing A]

def root (i : A) : Vec A := ![1, i, -1, -i]

def fourier (i : A) (y : Idx) : Vec A :=
  let z := root i y
  ![1,z,z^2,z^3]

def oddPart (i : A) (y : Idx) : Vec A :=
  let z := root i y
  ![0,z,0,z^3]

def path (i : A) (y : Idx) := vecMulVec (fourier i y) (fourier i y)
def twist (i : A) (y : Idx) :=
  path i y - (2 : A) • vecMulVec (oddPart i y) (oddPart i y)

theorem fourier_apply (i : A) (y x : Idx) : fourier i y x = (root i y)^x.val := by
  fin_cases x <;> simp [fourier]

theorem oddPart_apply (i : A) (y x : Idx) :
    oddPart i y x = if x.val % 2 = 1 then fourier i y x else 0 := by
  fin_cases x <;> simp [oddPart, fourier]

theorem path_apply (i : A) (y x z : Idx) :
    path i y x z = root i y ^ (x.val + z.val) := by
  simp [path, vecMulVec_apply, fourier_apply, pow_add]

theorem twist_apply (i : A) (y x z : Idx) :
    twist i y x z = root i y ^ (x.val + z.val) *
      (if x.val % 2 = 1 ∧ z.val % 2 = 1 then -1 else 1) := by
  change path i y x z - 2 * (oddPart i y x * oddPart i y z) = _
  simp only [path_apply, oddPart_apply, fourier_apply, pow_add]
  by_cases hx : x.val % 2 = 1 <;> by_cases hz : z.val % 2 = 1 <;> simp [hx, hz]
  ring

/-- Newton differences with the nodes 1, i, 1. -/
def newton (i : A) : Mat A :=
  !![1,0,0,0; -1,1,0,0; i,-(i+1),1,0; -i,1+2*i,-(2+i),1]

/-- Ordinary forward differences. -/
def delta : Mat A :=
  !![1,0,0,0; -1,1,0,0; 1,-2,1,0; -1,3,-3,1]

def pathDiag (i : A) : Vec A := ![1,i-1,(i-1)^3,(i-1)^4]
def twistDiag (i : A) : Vec A := ![1,i-1,(i-1)^2,(i-1)^3]

def tval (i : A) : Vec A := ![0,1,1+i,i]

def low (i : A) (y : Idx) : Vec A :=
  ![1,tval i y, ![0,0,1,i] y, ![0,0,1+i,-1] y]

def plain (i : A) (y : Idx) : Vec A :=
  let t := tval i y
  ![1,t,t^2,t^3]

def extra (i : A) (y : Idx) : Vec A :=
  ![0,root i y,(1+i)*root i y, ![2*i,-1,-2*i,1] y]

def scale (d v : Vec A) : Vec A := fun j => d j * v j

private theorem powers (i : A) (hi : i^2 = -1) :
    i^3 = -i ∧ i^4 = 1 ∧ i^5 = i ∧ i^6 = -1 := by
  have h3 : i^3 = -i := by linear_combination i * hi
  have h4 : i^4 = 1 := by linear_combination (i^2 - 1) * hi
  refine ⟨h3,h4,?_,?_⟩
  · linear_combination i * h4
  · linear_combination i^2 * h4 + hi

theorem newton_fourier (i : A) (hi : i^2 = -1) (y : Idx) :
    newton i *ᵥ fourier i y = scale (pathDiag i) (low i y) := by
  obtain ⟨h3,h4,h5,_⟩ := powers i hi
  ext k
  fin_cases k <;> fin_cases y <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, newton, fourier, scale, pathDiag,
      low, root, tval] <;> ring_nf <;> simp [hi,h3,h4,h5] <;> ring

theorem delta_fourier (i : A) (hi : i^2 = -1) (y : Idx) :
    delta *ᵥ fourier i y = scale (twistDiag i) (plain i y) := by
  obtain ⟨h3,h4,h5,h6⟩ := powers i hi
  ext k
  fin_cases k <;> fin_cases y <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, delta, fourier, scale, twistDiag,
      plain, root, tval] <;> ring_nf <;> simp [hi,h3,h4,h5,h6] <;> ring

theorem delta_odd (i : A) (hi : i^2 = -1) (y : Idx) :
    (i-1) • (delta *ᵥ oddPart i y) = scale (twistDiag i) (extra i y) := by
  obtain ⟨h3,h4,_⟩ := powers i hi
  ext k
  fin_cases k <;> fin_cases y <;>
    simp [delta, oddPart, scale, twistDiag,
      extra, root] <;> ring_nf <;> simp [hi,h3,h4] <;> ring

end TriplePrice.Four
