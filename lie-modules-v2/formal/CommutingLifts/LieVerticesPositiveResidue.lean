module
public import CommutingLifts.LieVerticesPositiveLocal

/-!
# Integral residues before and after localization at p
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open Cohomology

variable {A L : Type} [AddCommGroup A] [AddCommGroup L] [Module (Zp p) L]
    (f : A →ₗ[ℤ] L) [IsLocalizedModule (primeIdeal p).primeCompl f]

def identify_residues : Reduction (p : ℤ) A ≃ₗ[ℤ] Reduction (p : Zp p) L := by
  let := Residue.quotientModule p A
  let : Module (ZMod p) (Reduction (p : Zp p) L) := AddCommGroup.zmodModule fun x => by
    rw [← Nat.cast_smul_eq_nsmul (Zp p)]
    exact killed_reduction _ x
  let q : L →ₗ[ℤ] Reduction (p : Zp p) L :=
    (quotientMap (A := L) (p : Zp p)).toAddMonoidHom.toIntLinearMap
  let v := quotientMap (A := A) (p : ℤ)
  let j := (Adjacent.multiples (p : ℤ) (box ℤ A)).liftQ (q.comp f) (by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (q.comp f) ((p : ℤ) • x) = 0
    rw [map_smul,Nat.cast_smul_eq_nsmul,← Nat.cast_smul_eq_nsmul (Zp p)]
    exact killed_reduction _ _)
  let t := MapInduce.residue (p := p) f v
  have ht (x : A) : t (f x) = v x := MapInduce.residue_apply _ _ _
  have hj (x : A) : j (v x) = q (f x) := rfl
  have he : j.comp t = q :=
    MapInduce.residue_ext (p := p) f (fun x => (congrArg j (ht x)).trans (hj x))
  apply LinearEquiv.ofBijective j
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := quotient_onto (p : ℤ) x
    rw [show j (quotientMap (A := A) (p : ℤ) a) = _ from hj a] at hx
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    change (p : Zp p) • y = f a at hy
    change v a = 0
    rw [← ht,← hy,Nat.cast_smul_eq_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℤ]
    exact killed_reduction _ _
  intro y
  obtain ⟨x,rfl⟩ := quotient_onto (p : Zp p) y
  exact ⟨t x,LinearMap.congr_fun he x⟩

def local_residue (p : ℕ) [Fact p.Prime] :
    Reduction (p : Zp p) (Zp p) ≃ₗ[ℤ] ZMod p :=
  by
    let f := (algebraMap ℤ (Zp p)).toAddMonoidHom.toIntLinearMap
    have h : IsLocalizedModule (primeIdeal p).primeCompl f := by
      refine at_prime p f (IsLocalization.injective (Zp p)
        (primeIdeal p).primeCompl_le_nonZeroDivisors) ?_
      apply top_unique
      intro x _
      have he : (1 : Zp p) ∈ Set.range f := ⟨1,map_one (algebraMap ℤ (Zp p))⟩
      simpa only [smul_eq_mul,mul_one] using
        (Submodule.span (Zp p) (Set.range f)).smul_mem x (Submodule.subset_span he)
    exact (identify_residues (p := p) f).symm.trans (Residue.integer p)

end LieLattice

end LieVertices

end
end CommutingLifts
