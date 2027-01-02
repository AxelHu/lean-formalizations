module
public import TriplePrice.JointMinors

/-!
# One legal contraction, with varying dimensions along the path

The variables are entries of the auxiliary matrices, not endomorphisms
of the (inaccessible) bond spaces.  Repeated labels are allowed.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open MvPolynomial

universe u
variable {R : Type u} {σ U A V B W D Y : Type} {d f : ℕ}

/-- A path from U with auxiliary labels A to V with auxiliary labels B. -/
inductive Chain (R : Type u) (σ U A : Type) : Type → Type → ℕ → Type (max 1 u) where
  | start : Chain R σ U A U A 0
  | step {V B W D Y : Type} {d : ℕ} [Fintype V] [Fintype B] [Fintype Y]
      (p : Chain R σ U A V B d) (F : Y → Matrix W V R) (z : Y → D → B → σ) :
      Chain R σ U A W D (d + 1)

variable [CommRing R] [DecidableEq U] [DecidableEq A]

/-- A scalar substitution, over any comparison ring. -/
def Chain.contract {S : Type*} [CommRing S] (h : R →+* S) (x : σ → S) :
    {V B : Type} → {d : ℕ} → Chain R σ U A V B d → Matrix (V × B) (U × A) S
  | _, _, _, .start => 1
  | _, _, _, @Chain.step _ _ _ _ V B W D Y _ _ _ _ p F z =>
    Matrix.of (fun (i : W × D) (j : V × B) => ∑ y : Y, h (F y i.1 j.1) * x (z y i.2 j.2)) * p.contract h x

/-- Multiplying *every* auxiliary size by f. The bond coordinates are untouched. -/
def Chain.amplify (x : σ → Matrix (Fin f) (Fin f) R) :
    {V B : Type} → {d : ℕ} → Chain R σ U A V B d →
      Matrix ((V × B) × Fin f) ((U × A) × Fin f) R
  | _, _, _, .start => 1
  | _, _, _, @Chain.step _ _ _ _ V B W D Y _ _ _ _ p F z =>
    Matrix.of (fun (i : (W × D) × Fin f) (j : (V × B) × Fin f) =>
      ∑ y : Y, F y i.1.1 j.1.1 * x (z y i.1.2 j.1.2) i.2 j.2) *
      p.amplify x

def Chain.generic (p : Chain R σ U A V B d) : Matrix (V × B) (U × A) (MvPolynomial σ R) :=
  p.contract C X

theorem Chain.specialize {S : Type*} [CommRing S] (p : Chain R σ U A V B d)
    (h : R →+* S) (x : σ → S) :
    p.generic.map (eval₂Hom h x) = p.contract h x := by
  induction p with
  | start =>
    unfold generic
    rw [contract, contract, Matrix.map_one (eval₂Hom h x) (map_zero _) (map_one (eval₂Hom h x))]
  | step p F z ih =>
    unfold generic at *
    rw [contract, contract, Matrix.map_mul, ih]
    congr 1
    ext i j
    simp

theorem block_mul {m n l : Type*} [Fintype n]
    (ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R)
    (H : Matrix m n (MvPolynomial σ R)) (G : Matrix n l (MvPolynomial σ R)) :
    block ρ (H * G) = block ρ H * block ρ G := by
  ext i j
  simp only [block, Matrix.comp_apply, Matrix.map_apply, Matrix.mul_apply, map_sum,
    map_mul, Matrix.sum_apply, Fintype.sum_prod_type]

theorem Chain.realize (p : Chain R σ U A V B d)
    (ρ : MvPolynomial σ R →ₐ[R] Matrix (Fin f) (Fin f) R) :
    block ρ p.generic = p.amplify (fun i => ρ (X i)) := by
  induction p with
  | start =>
    unfold generic block
    rw [contract, amplify, Matrix.map_one ρ (map_zero ρ) (map_one ρ), Matrix.comp_one]
  | step p F z ih =>
    unfold generic at *
    rw [contract, amplify, block_mul, ih]
    congr 1
    ext i j
    simp only [block, Matrix.comp_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
      Matrix.sum_apply, C_mul', map_smul, Matrix.smul_apply, smul_eq_mul]

theorem Chain.degree [Nontrivial R] (p : Chain R σ U A V B d) :
    ∀ i j, (p.generic i j).totalDegree ≤ d := by
  induction p with
  | start =>
    intro i j
    simp [generic, contract, Matrix.one_apply]
    split <;> simp
  | @step V B W D Y d _ _ _ p F z ih =>
    intro i j
    unfold generic at *
    rw [contract, Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro k _
    refine (totalDegree_mul _ _).trans ?_
    rw [Nat.add_comm d 1]
    refine Nat.add_le_add ?_ (ih k j)
    rw [Matrix.of_apply]
    apply totalDegree_finsetSum_le
    intro y _
    exact (totalDegree_mul _ _).trans (by simp)

end TriplePrice.Descent
