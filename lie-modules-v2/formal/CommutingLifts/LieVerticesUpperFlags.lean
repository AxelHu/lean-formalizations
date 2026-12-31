module
public import CommutingLifts.LieVerticesLieFlags
public import CommutingLifts.LieVerticesSeamNatural

/-!
# A full embedding of the subgroup lattice at a free section
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential
namespace Flags
namespace Chart
variable {D P : Type} [Lattice D] [OrderTop D] [Group P]
    {l : D} (c : Chart P l) (free : c.sub l = ⊥)

theorem exists_inverse (free : c.sub l = ⊥) (V : Subgroup P) :
    ∃ z, l ≤ z ∧ c.sub z = V :=
  c.realizes V (free.le.trans bot_le)

def upper (free : c.sub l = ⊥) : Subgroup P ↪o D :=
  let φ := fun V => (c.exists_inverse free V).choose
  let h := fun V => (c.exists_inverse free V).choose_spec
  let e := fun V => (h V).2
  let mono : ∀ V W, φ V ≤ φ W ↔ V ≤ W := fun V W => by
    constructor
    · intro a
      exact (e V).ge.trans ((c.mono a).trans (e W).le)
    · intro a
      exact c.reflect (h V).1 (h W).1 ((e V).le.trans (a.trans (e W).ge))
  { toFun := φ
    inj' := fun _ _ he => le_antisymm ((mono _ _).mp he.le) ((mono _ _).mp he.ge)
    map_rel_iff' := mono _ _ }

theorem under (V : Subgroup P) : l ≤ c.upper free V :=
  (c.exists_inverse free V).choose_spec.1

@[simp] theorem sub_upper (V : Subgroup P) : c.sub (c.upper free V) = V :=
  (c.exists_inverse free V).choose_spec.2

theorem unique {y : D} (hy : l ≤ y) (V : Subgroup P) (h : c.sub y = V) :
    c.upper free V = y := by
  apply le_antisymm
  · exact c.reflect (c.under free V) hy ((c.sub_upper free V).trans h.symm).le
  · exact c.reflect hy (c.under free V) ((c.sub_upper free V).trans h.symm).ge

theorem full (y : D) (hy : l ≤ y) (_ : y ≤ ⊤) : ∃ v, c.upper free v = y :=
  ⟨c.sub y,c.unique free hy _ rfl⟩

theorem minimum : c.upper free ⊥ = l := c.unique free le_rfl _ free
theorem maximum : c.upper free ⊤ = ⊤ := c.unique free le_top _ c.top

end Chart

namespace Partition

open MulAction
open scoped Symmetry TensorProduct

variable {G X : Type} [Group G] [MulAction G X] {P : Subgroup G} {p : ℕ}
    (a : X) (support : Supported P X p)

theorem free_block (support : Supported P X p) (y : Sections P X) :
    (chart a y).sub y.val = ⊥ := by
  change block a y.val = ⊥
  rw [stabilizer_block]
  exact bot_unique (fun g hg => support.2.2 g a hg)

abbrev upper (support : Supported P X p) (y : Sections P X) :=
  (chart a y).upper (free_block a support y)

theorem independent (y : Sections P X) (s : Inv P X) (hs : y.val ≤ s)
    (ab : ∀ g h : P, g*h = h*g) (b : X) : block a s = block b s := by
  obtain ⟨h,hh⟩ := transitive y a b
  ext g
  change s.val a (g • a) ↔ s.val b (g • b)
  have hm : s.val (h • g • a) (g • b) := by
    rw [← mul_smul,ab,mul_smul]
    exact move s g (hs hh)
  constructor
  · intro e
    exact s.val.trans (s.val.symm (hs hh)) (s.val.trans (move s h e) hm)
  · intro e
    have hs' := s.val.trans (hs hh) (s.val.trans e (s.val.symm hm))
    simpa using move s h⁻¹ hs'

end Partition
end Flags

end LieVertices

end
end CommutingLifts
