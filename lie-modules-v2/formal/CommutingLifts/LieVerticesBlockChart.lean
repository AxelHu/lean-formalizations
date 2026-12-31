module
public import CommutingLifts.LieVerticesTransversal

/-!
# Invariant partitions above an orbit transversal and subgroups above a point stabilizer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags
namespace Partition

variable {G X : Type} [Group G] [MulAction G X]

open scoped Symmetry

variable {P : Subgroup G}

variable (a : X)


def block (s : Inv P X) : Subgroup P where
  carrier := {g | s.val a (g • a)}
  one_mem' := by change s.val a ((1 : P) • a); simp
  mul_mem' := by
    intro g h hg hh
    change s.val a ((g*h) • a)
    rw [mul_smul]
    exact s.val.trans hg (move s g hh)
  inv_mem' := by
    intro g h
    change s.val a (g⁻¹ • a)
    exact s.val.symm (by simpa using move s g⁻¹ h)

theorem block_move (s : Inv P X) (g h : P) :
    g⁻¹*h ∈ block a s ↔ s.val (g • a) (h • a) := by
  change s.val a ((g⁻¹*h) • a) ↔ _
  rw [mul_smul]
  exact ⟨fun he => by simpa using move s g he,fun he => by simpa using move s g⁻¹ he⟩

variable (y : Sections P X)

theorem stabilizer_block : block a y.val = stabilizer P a := by
  ext g
  rw [mem_stabilizer_iff,← fixed y g a]
  exact ⟨fun h => y.val.val.symm h,fun h => y.val.val.symm h⟩

theorem reflect {s t : Inv P X} (hs : y.val ≤ s) (ht : y.val ≤ t)
    (h : block a s ≤ block a t) : s ≤ t := by
  intro i j he
  obtain ⟨g,hg⟩ := transitive y a i
  obtain ⟨u,hu⟩ := transitive y a j
  have e := s.val.trans (hs hg) (s.val.trans he (s.val.symm (hs hu)))
  have eq := (block_move a t g u).mp (h ((block_move a s g u).mpr e))
  exact t.val.trans (t.val.symm (ht hg)) (t.val.trans eq (ht hu))

variable (K : Subgroup P) (hk : block a y.val ≤ K)

include hk in
theorem realizes : ∃ s : Inv P X, y.val ≤ s ∧ block a s = K := by
  let R := fun i j => ∃ g h : P,
    y.val.val (g • a) i ∧ y.val.val (h • a) j ∧ g⁻¹*h ∈ K
  have eq : Equivalence R := by
    constructor
    · intro i
      obtain ⟨g,hg⟩ := transitive y a i
      exact ⟨g,g,hg,hg,by simp⟩
    · rintro i j ⟨g,h,hi,hj,e⟩
      exact ⟨h,g,hj,hi,by simpa using K.inv_mem e⟩
    · rintro i j k ⟨g,h,hi,hj,e⟩ ⟨u,v,hj',hk',e'⟩
      have mid := y.val.val.trans hj (y.val.val.symm hj')
      have hm := hk ((block_move a y.val h u).mpr mid)
      exact ⟨g,v,hi,hk',by simpa [mul_assoc] using K.mul_mem e (K.mul_mem hm e')⟩
  have mv : ∀ (w : P) i j, R i j → R (w • i) (w • j) := by
    rintro w i j ⟨g,h,hi,hj,e⟩
    exact ⟨w*g,w*h,by simpa [mul_smul] using move y.val w hi,
      by simpa [mul_smul] using move y.val w hj,by simpa [mul_assoc] using e⟩
  refine ⟨pack ⟨R,eq⟩ mv,?_,?_⟩
  · intro i j he
    obtain ⟨g,hg⟩ := transitive y a i
    exact ⟨g,g,hg,y.val.val.trans hg he,by simp⟩
  · ext u
    change R a (u • a) ↔ u ∈ K
    constructor
    · rintro ⟨g,h,hi,hj,e⟩
      have h₁ : g ∈ K := hk (y.val.val.symm hi)
      have h₂ := hk ((block_move a y.val h u).mpr hj)
      simpa [mul_assoc] using K.mul_mem h₁ (K.mul_mem e h₂)
    · intro h
      exact ⟨1,u,by simp,by simp,by simpa using h⟩

def chart : Chart P y.val where
  sub := block a
  top := top_unique (fun _ _ => True.intro)
  meet _ _ := rfl
  reflect := reflect a y
  realizes := realizes a y

end Partition
end Flags

end LieVertices

end
end CommutingLifts
