module

public import CommutingLifts.LieVerticesHigherSimultaneous

/-!
# The composite is literally the cardinality times row-zero summation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B I A : Type} [CommRing R] [Group G] [CommGroup B] [AddCommGroup A] [Module R A]

namespace Line

variable (χ : Option I → G →* B) (ρ : Rep R G A)

open Tensor

variable [Fintype B] [Fintype I] (C : Model R G) (s : B) (hs : Generates s)

theorem arrow_ext {R : Type} [CommRing R] {X Y : Window R} {f g : Arrow X Y}
    (hl : f.l = g.l) (hm : f.m = g.m) : f = g := by
  cases f
  cases g
  congr

def replacement (n : ℕ) :
    Replacement (Arrow.copies I (C.adjacent ρ n).high) (source χ ρ C s hs n) where
  l := simultaneous χ ρ C s hs n
  m := simultaneous χ ρ C s hs (n+1)
  comm x := (simultaneous_d χ ρ C s hs n x).symm
  cycle x hx := (simultaneous_d χ ρ C s hs (n+1) x).trans
    ((congrArg (simultaneous χ ρ C s hs (n+2)) hx).trans (map_zero _))
  onto x hx := simultaneous_onto χ ρ C s hs (n+1) x hx
  reflect x _ t ht := simultaneous_reflect χ ρ C s hs n x t ht

theorem earlier (n : ℕ) :
    (projection χ ρ C s hs n).Earlier (replacement χ ρ C s hs n) := by
  intro x hx
  obtain ⟨v,t,hv,ht⟩ := simultaneous_onto χ ρ C s hs n x hx
  let z := cut C n (send C n t)
  refine ⟨v,(z.1,-z.2),hv,?_⟩
  rw [← ht]
  exact (map_add (out C n) (simultaneous χ ρ C s hs n v)
      (diff C (cyclic (middle χ ρ) s) n false t)).trans
    (congrArg ((out C n (simultaneous χ ρ C s hs n v)) + ·) (earlier_image χ ρ C s hs n t))

theorem simultaneous_send (n : ℕ) (x : Block C I (n+1) A) :
    send C (n+1) (simultaneous χ ρ C s hs n x) =
      head ((Fintype.card B : R) • (x.1 + ∑ i, x.2 i)) := by
  unfold send
  rw [same_map,post_head,stack_total]

theorem pull_row (n : ℕ) :
    (projection χ ρ C s hs n).pull (replacement χ ρ C s hs n) =
      ((C.adjacent ρ n).scalar (Fintype.card B : R)).row I
        (prior C (scalar ρ (Fintype.card B : R)) n true) := by
  have hl : (projection χ ρ C s hs n).l.comp (replacement χ ρ C s hs n).l =
      (((C.adjacent ρ n).scalar (Fintype.card B : R)).row I
        (prior C (scalar ρ (Fintype.card B : R)) n true)).l := by
    apply LinearMap.ext
    intro x
    change Block C I (n+1) A at x
    exact congrArg (cut C (n+1)) (simultaneous_send χ ρ C s hs n x)
  have hm : (projection χ ρ C s hs n).m.comp (replacement χ ρ C s hs n).m =
      (((C.adjacent ρ n).scalar (Fintype.card B : R)).row I
        (prior C (scalar ρ (Fintype.card B : R)) n true)).m := by
    apply LinearMap.ext
    intro x
    change Block C I (n+2) A at x
    let y := send C (n+2) (simultaneous χ ρ C s hs (n+1) x)
    change (front y,-back y) = ((Fintype.card B : R) • (x.1 + ∑ i, x.2 i),0)
    unfold y
    rw [simultaneous_send,front_head,back_head,neg_zero]
  exact arrow_ext (f := (projection χ ρ C s hs n).pull (replacement χ ρ C s hs n)) hl hm

end Line

end
end CommutingLifts.LieVertices.Higher
