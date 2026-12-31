module
public import CommutingLifts.LieVerticesLevels

/-!
# A local row identity for arbitrary tests of a partition by ordered pairs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

variable (K : Type) [Field K]

def read (s : Setoid X) (a b : X) : K := if s a b then 1 else 0

abbrev Insertions (x : Full (Setoid X)) := {s // Room x s}

theorem row_relation (g : Hole x u v) (hn : Near x) (a b : X) :
    ∑ s : Insertions x, read K s.val a b =
      ((Fintype.card (Insertions x) : K) - 1) * read K u a b + read K v a b := by
  by_cases hu : u a b
  · have hv : v a b := by
      obtain ⟨i,h,k⟩ := g.middle
      exact (h.le.trans k.le) hu
    have ht (s : Insertions x) : s.val a b := (g.between hn s.property).1.le hu
    simp [read,hu,hv,ht]
  by_cases hv : v a b
  · obtain ⟨t,ht,he⟩ := g.single hn hu hv
    rw [sum_eq_single t]
    · simp [read,hu,hv,ht]
    · exact fun s _ hs => ite_eq_right (fun h => hs (he s h))
    · simp
  have ht (s : Insertions x) : ¬s.val a b := fun h => hv ((g.between hn s.property).2.le h)
  simp [read,hu,hv,ht]

/-- The left incidence of each column can be chosen independently. -/
def row (e : X → X) (s : Setoid X) (i : X) := read K s (e i) i

def table (e : X → X) (x : Full (Setoid X)) : Matrix X X K :=
  of fun i j => ∑ s ∈ x.val, if line s = i then row K e s j else 0

theorem reads (e : X → X) (h : s ∈ x.val) : table K e x (line s) = row K e s := by
  ext j
  change (∑ t ∈ x.val, if line t = line s then _ else _) = _
  rw [sum_eq_single_of_mem s h]
  · simp
  · exact fun t ht he => ite_eq_right (fun heq => he (injects x ht h heq))

theorem update (e : X → X) (s : Insertions x) :
    table K e (fill x s) = (table K e x).updateRow (line s.val) (row K e s.val) := by
  ext i j
  by_cases h : i = line s.val
  · subst i
    exact congrFun ((reads K e (x := fill x s) (mem_insert_self s.val x.val)).trans
      (by simp)) j
  · simp [table,Matrix.updateRow_ne,h,fill,sum_insert s.property.1,Ne.symm h]

def edit (M : Matrix X X K) (i : X) : (X → K) →ₗ[K] K where
  toFun := fun b => (M.updateRow i b).det
  map_add' := det_updateRow_add _ _
  map_smul' := det_updateRow_smul _ _

theorem cancels (hn : Near x) (e : X → X) :
    ∑ s : Insertions x, (table K e (fill x s)).det = 0 := by
  cases isEmpty_or_nonempty (Insertions x)
  · exact sum_of_isEmpty _
  obtain ⟨t⟩ := ‹Nonempty (Insertions x)›
  obtain ⟨l,r,g⟩ := find t.property
  let M := table K e x
  let i := line t.val
  let c : K := (Fintype.card (Insertions x) : K) - 1
  have rel : ∑ s : Insertions x, row K e s.val = c • M (line l) + M (line r) := by
    unfold M
    rw [reads K e g.below,reads K e g.above]
    ext j
    rw [Finset.sum_apply,Pi.add_apply,Pi.smul_apply]
    exact row_relation K g hn (e j) j
  calc
    _ = ∑ s : Insertions x, edit K M i (row K e s.val) := by
      apply sum_congr rfl
      intro s _
      rw [update,same hn s.property t.property]
      rfl
    _ = 0 := by
      rw [← map_sum,rel,map_add,map_smul]
      have hl : edit K M i (M (line l)) = 0 :=
        det_updateRow_eq_zero (line_gap t.property g.below).symm
      have hr : edit K M i (M (line r)) = 0 :=
        det_updateRow_eq_zero (line_gap t.property g.above).symm
      rw [hl,hr,smul_zero,add_zero]

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
