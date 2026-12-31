module
public import CommutingLifts.LieVerticesProjectiveNorm
public import CommutingLifts.LieVerticesOrbitTrace

/-!
# From stabilizer norms to the norm of an entire equivariant family
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Beyond
variable {G W X A B : Type} [Group G] [Group W] [Ring A] [MulSemiringAction G A]
    [Ring B] [MulSemiringAction W B]

variable [Fintype W] (U : Subgroup W)

def NormImage (U : Subgroup W) (b : B) := ∃ y : B, ∑ g : U, g.val • y = b

theorem vanishing : NormImage U (0 : B) := ⟨0,by simp⟩

variable [Fintype X] [MulAction W X] {w : X → B}

/-- Transfer from a stabilizer applied to a stabilizer norm is a norm. -/
theorem orbit_norm (hw : Family U w) (x : X)
    (hx : NormImage ((stabilizer U x).map U.subtype) (w x)) :
    NormImage U (∑ z : orbit U x, w z.val) := by
  obtain ⟨y,hy,ht⟩ := hw.orbit_transfer x
  obtain ⟨a,ha⟩ := hx
  rw [← ((stabilizer U x).equivMapOfInjective U.subtype U.subtype_injective).toEquiv.sum_comp
    (fun g => g.val • a)] at ha
  have he : ∑ u : stabilizer U x, u.val • a = y.val := ha.trans hy.symm
  refine ⟨a,?_⟩
  rw [← ht]
  change (∑ g : U, g • a) = ∑ q : U ⧸ stabilizer U x, rep q • y.val
  rw [Norms.sum_cosets (stabilizer U x),← he]
  simp only [Finset.smul_sum,mul_smul]
  rfl

theorem sum_norm (hw : Family U w) (hz : ∀ x ∈ fixedPoints U X, w x = 0)
    (hx : ∀ x, (stabilizer U x).map U.subtype < U →
      NormImage ((stabilizer U x).map U.subtype) (w x)) :
    NormImage U (∑ x, w x) := by
  let Ω := orbitRel.Quotient U X
  let : Fintype Ω := Fintype.ofFinite _
  have aux (o : Ω) : NormImage U (∑ x : o.orbit, w x.val) := by
    have eq := orbitRel.Quotient.orbit_eq_orbit_out o Quotient.out_eq'
    rw [← (Set.equivOfEq eq.symm).sum_comp (fun z => w z.val)]
    apply orbit_norm U hw o.out
    rcases (Subgroup.map_subtype_le (stabilizer U o.out)).eq_or_lt with he|ht
    · have hf : o.out ∈ fixedPoints U X := by
        intro g
        have mem : g.val ∈ (stabilizer U o.out).map U.subtype := by rw [he]; exact g.property
        obtain ⟨r,hr,er⟩ := mem
        have : r = g := Subtype.ext er
        exact this ▸ mem_stabilizer_iff.mp hr
      rw [hz _ hf]
      exact vanishing _
    · exact hx _ ht
  choose v hv using aux
  refine ⟨∑ o, v o,?_⟩
  rw [← (selfEquivSigmaOrbits' U X).symm.sum_comp w,Fintype.sum_sigma]
  simp only [Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun o _ => hv o

end Beyond

end LieVertices

end
end CommutingLifts
