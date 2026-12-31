module
public import CommutingLifts.LieVerticesColumnDepth
public import CommutingLifts.LieVerticesCertificateWords

/-!
# Reading the alternating operator from a column depth list
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Adjacent

abbrev Profile := List ℕ
def depth (e : Profile) (j : ℕ) := e[j]?.getD 0

def valid (n : ℕ) (e : Profile) :=
  (List.range n).all fun j =>
    decide (depth e j = 0 ∨ 0 < j ∧ depth e j = depth e (j-1) + 1)

theorem good {n : ℕ} {e : Profile} (h : valid n e = true) : Depth (depth e) n :=
  fun j hj => of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def alternatingElt (K : Type) [Field K] (n : ℕ) (e : Profile) : GroupRing K n :=
  sweep (fun i => monomial K (Adjacent.simple n i)) (depth e) n

variable {α K : Type} [Field K] {d n : ℕ} {o : Ops α} {g : ℕ → α}

def place (o : Ops α) (d : ℕ) (g : ℕ → α) (j : ℕ) : ℕ → α
  | 0 => o.one d
  | k+1 => o.plus (o.one d) (o.neg (o.mul d (g j) (place o d g (j-1) k)))

def columns (o : Ops α) (d : ℕ) (g : ℕ → α) (e : Profile) : ℕ → α
  | 0 => o.one d
  | j+1 => o.mul d (columns o d g e j) (place o d g j (depth e j))

variable [DecidableEq α] (r : Realizes K o d) (h : coxeter o d n g = true)

theorem read_place {j k : ℕ} (hk : k ≤ j) (hj : j < n) :
    r.read (place o d g j k) = algebra r h
      (Adjacent.insert (fun t => monomial K (Adjacent.simple n t)) j k) := by
  induction k generalizing j with
  | zero => rw [place,r.one,Adjacent.insert,map_one]
  | succ k ih =>
    rw [place,r.plus,r.one,r.neg,r.mul,ih (by omega) (by omega),Adjacent.insert,
      map_sub,map_one,map_mul,generator r h (by omega) hj,sub_eq_add_neg]

theorem read_columns {e : Profile} (he : Depth (depth e) n) :
    r.read (columns o d g e n) = algebra r h (alternatingElt K n e) := by
  suffices ∀ i, i ≤ n → r.read (columns o d g e i) = algebra r h
      (sweep (fun t => monomial K (Adjacent.simple n t)) (depth e) i) from this n le_rfl
  intro i
  induction i with
  | zero => intro _; rw [columns,r.one,sweep,map_one]
  | succ j ih =>
    intro hj
    rw [columns,r.mul,ih (by omega),read_place r h (he.le hj) hj,sweep,map_mul]

end Packed

end LieVertices

end
end CommutingLifts
