module
public import CommutingLifts.LieVerticesIntegralComponents

/-!
# Explicit affine induction coordinates on the Lie ideal over the defining field.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin Smith Norms Counting Flags.Partition
namespace LieLattice

variable {n p : ℕ} [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {T : Subgroup (Sn n)} (gp : IsPGroup p T)

omit [Fact p.Prime] [CharP K p] in
def realized (T : Subgroup (Sn n)) :
    Restriction K T (lie K n) (sub (lieRep K n) T).asModule where
  iso := (sub (lieRep K n) T).asModuleEquiv.trans (TraceRank.lieIso K n)
  equivariant g v := by
    rw [LinearEquiv.trans_apply, Source.equiv_apply, LinearEquiv.trans_apply]
    exact TraceRank.lieIso_move K n g.val _

include gp in
theorem field_parts (hn : 1 ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (Q : I → Subgroup T)
      (s : ∀ i, Supported (Q i) (Letter n) p),
      Counting.Copies p (Letter n) Q (localSize p n) ∧
      Nonempty (Higher.Components (N := fun i => ↥(Norms.induced ((elementary (s i)).rep K)))
        (sub (lieRep K n) T)
        (fun i => Norms.act ((elementary (s i)).rep K))) := by
  let ρ := sub (lieRep K n) T
  obtain ⟨I,_,⟨d⟩⟩ := exists_parts (G := T) (K := K) (M := ρ.asModule)
  obtain ⟨Q,h⟩ := Marks.table gp (realized K T) d hn
  refine ⟨I,inferInstance,Q,h.free,h.copies,⟨onRep _ ρ d ?_⟩⟩
  intro i
  obtain ⟨_,w⟩ := h.induction i
  exact w

end LieLattice

end LieVertices

end
end CommutingLifts
