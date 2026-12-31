module
public import CommutingLifts.LieVerticesNormChangeField
public import CommutingLifts.LieVerticesNormChangeExtend
public import CommutingLifts.LieVerticesOrbitRankLift

/-!
# A stable integral form inside any finite free representation over the local integers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith MapLift
namespace Descent

attribute [local instance] MapLift.tower zp_charZero

variable {G A : Type} [Group G] {p : ℕ} [Fact p.Prime] [AddCommGroup A]
    [Module (Zp p) A] [Free (Zp p) A] [Module.Finite (Zp p) A]
    (ρ : Representation (Zp p) G A)

def seed (x : G × Free.ChooseBasisIndex (Zp p) A) : A :=
  ρ x.1 (Free.chooseBasis (Zp p) A x.2)

def lattice : Submodule ℤ A := Submodule.span ℤ (Set.range (seed ρ))

instance finite [Fintype G] : Module.Finite ℤ (lattice ρ) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

instance free [Fintype G] : Free ℤ (lattice ρ) := by
  let _ : IsTorsionFree ℤ A := IsTorsionFree.trans (Zp p)
  exact Module.free_of_finite_type_torsion_free'

omit [Module.Finite (Zp p) A] in
theorem stable (g : G) {x : A} (hx : x ∈ lattice ρ) : ρ g x ∈ lattice ρ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨u,i⟩,rfl⟩ := hz
    exact Submodule.subset_span ⟨(g*u,i),by simp [seed,mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c v _ h => rw [map_zsmul]; exact (lattice ρ).smul_mem c h

def integral : Representation ℤ G (lattice ρ) where
  toFun g := (((ρ g).restrictScalars ℤ).comp (lattice ρ).subtype).codRestrict _
    (fun x => stable ρ g x.property)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one,one_apply_eq_self]
  map_mul' g t := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (g*t) x.val = ρ g (ρ t x.val)
    rw [map_mul,mul_apply_eq_comp]

omit [Module.Finite (Zp p) A] in
theorem integral_at (g : G) (x : lattice ρ) : (integral ρ g x).val = ρ g x.val := rfl

omit [Module.Finite (Zp p) A] in
theorem clear (y : A) : ∃ u : (primeIdeal p).primeCompl, u.val • y ∈ lattice ρ := by
  have hy : y ∈ Submodule.span (Zp p) (Set.range (Free.chooseBasis (Zp p) A)) := by
    rw [Basis.span_eq]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    refine ⟨1,?_⟩
    rw [Submonoid.coe_one,one_smul]
    exact Submodule.subset_span ⟨(1,i),by simp [seed]⟩
  | zero => exact ⟨1,by rw [smul_zero]; exact Submodule.zero_mem _⟩
  | add v w _ _ h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨t,ht⟩ := k
    refine ⟨u*t,?_⟩
    rw [Submonoid.coe_mul,smul_add,mul_smul,smul_comm u.val t.val v,mul_smul u.val t.val w]
    exact Submodule.add_mem _ ((lattice ρ).smul_mem _ hu) ((lattice ρ).smul_mem _ ht)
  | smul c v _ h =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj (primeIdeal p).primeCompl c
    change c * algebraMap ℤ (Zp p) t.val = algebraMap ℤ (Zp p) a at ht
    refine ⟨t*u,?_⟩
    rw [Submonoid.coe_mul,mul_smul,smul_comm u.val c,smul_comm t.val c,
      ← IsScalarTower.algebraMap_smul (Zp p) t.val,
      ← mul_smul,ht,IsScalarTower.algebraMap_smul]
    exact (lattice ρ).smul_mem _ hu

end Descent

end LieVertices

end
end CommutingLifts
