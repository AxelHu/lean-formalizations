module
public import CommutingLifts.LieVerticesIntegralEach

/-!
# An integral restriction realizing the chosen modular coordinates pointwise.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms MapLift Dynkin Counting Flags.Partition
open scoped Source.Elementary
namespace LieLattice

variable {n p : ℕ} [Fact p.Prime] {T : Subgroup (Sn n)} {P : Subgroup T}
    (s : Supported P (Letter n) p) (hn : 1 ≤ n)

variable {I : Type} [Fintype I] {Q : I → Subgroup T} (f : ∀ i, Supported (Q i) (Letter n) p)

def lieResidue (p n : ℕ) [Fact p.Prime] :
    ideal (element (Zp p) n) →ₗ[ℤ] ideal (element (ZMod p) n) :=
  letI := local_lie p n
  MapInduce.residue (p := p) (localLie p n) (lieMap (ZMod p) n)

def affineResidue {G : Type} [Group G] [Fintype G] (h : Source.Elementary G p) :
    h.lattice (Zp p) →ₗ[ℤ] h.lattice (ZMod p) :=
  letI := h.localized
  MapInduce.residue (p := p) (h.reduceMap (Zp p)) (h.reduceMap (ZMod p))

include hn in
theorem lift_form (D : Form f (ZMod p)) :
    ∃ U : Form f (Zp p), ∀ y i t, (D.e (lieResidue p n y) i).val t =
      affineResidue (elementary (f i)) ((U.e y i).val t) := by
  let := local_lie p n
  let h (i : I) := elementary (f i)
  let inst (i : I) : IsLocalizedModule (primeIdeal p).primeCompl
      ((h i).reduceMap (Zp p)) := (h i).localized
  exact MapInduce.components_residue (P := Q) (ρ := sub (lieRep ℤ n) T)
    (ρp := sub (lieRep (ZMod p) n) T) (ρl := sub (lieRep (Zp p) n) T)
    (σ := fun i => (h i).translation ℤ)
    (σp := fun i => (h i).translation (ZMod p))
    (σl := fun i => (h i).translation (Zp p))
    (comp (ZMod p) (cast_change (ZMod p) hn) T.subtype)
    (fun i => (h i).reduction (ZMod p)) D
    (fun i => lift_each (f i) hn) (localLie p n) (fun i => (h i).reduceMap (Zp p))
    (fun t => localLie_move p n t.val) (fun i => (h i).local_move (Zp p))

end LieLattice

end LieVertices

end
end CommutingLifts
