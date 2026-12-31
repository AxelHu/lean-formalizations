module
public import CommutingLifts.LieVerticesIntegralFieldParts

/-!
# The concrete prime-local Lie lattice and a denominator criterion.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Norms Dynkin
namespace LieLattice

variable (p : ℕ) [Fact p.Prime]

theorem local_int (i : ℤ) : algebraMap ℤ (Zp p) i = (i : Zp p) := by
  simpa only [Int.cast_id] using map_intCast (algebraMap ℤ (Zp p)) i

theorem units {V : Type} [AddCommGroup V] [Module (Zp p) V] (d : (primeIdeal p).primeCompl) :
    IsUnit (algebraMap ℤ (End ℤ V) d.val) := by
  rw [Module.End.isUnit_iff]
  have h : Function.Bijective (fun x : V => (algebraMap ℤ (Zp p) d.val) • x) :=
    (IsLocalization.map_units (Zp p) d).smul_bijective
  have he : ⇑(algebraMap ℤ (End ℤ V) d.val) =
      (fun x : V => (algebraMap ℤ (Zp p) d.val) • x) := by
    funext x
    rw [Module.algebraMap_end_apply, local_int, Int.cast_smul_eq_zsmul]
  rwa [he]

theorem at_prime {A V : Type} [AddCommGroup A] [AddCommGroup V] [Module (Zp p) V]
    (f : A →ₗ[ℤ] V) (hi : Function.Injective f)
    (hs : Submodule.span (Zp p) (Set.range f) = ⊤) :
    IsLocalizedModule (primeIdeal p).primeCompl f := by
  refine ⟨units p,?_,fun h => ⟨1,congrArg (fun x => (1 : (primeIdeal p).primeCompl) • x)
    (hi h)⟩⟩
  intro v
  have h : v ∈ Submodule.span (Zp p) (Set.range f) := by rw [hs]; exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact ⟨⟨y,1⟩,one_smul _ _⟩
  | zero => exact ⟨⟨0,1⟩,(one_smul _ _).trans (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨a,d⟩,ha⟩ := hx
    obtain ⟨⟨b,e⟩,hb⟩ := hy
    refine ⟨⟨e.val • a + d.val • b,d*e⟩,?_⟩
    change d.val • x = f a at ha
    change e.val • y = f b at hb
    change (d.val * e.val) • (x+y) = _
    rw [smul_add,mul_smul,mul_smul,smul_comm d.val e.val x,ha,hb,map_add,map_smul,map_smul]
  | smul r x _ hx =>
    obtain ⟨⟨a,d⟩,ha⟩ := hx
    obtain ⟨⟨b,e⟩,hb⟩ := IsLocalization.surj (primeIdeal p).primeCompl r
    refine ⟨⟨b • a,e*d⟩,?_⟩
    change d.val • x = f a at ha
    change r * algebraMap ℤ (Zp p) e.val = algebraMap ℤ (Zp p) b at hb
    change (e.val * d.val) • (r • x) = f (b • a)
    rw [local_int, local_int] at hb
    rw [mul_smul,smul_comm d.val r,ha,smul_comm e.val r,
      ← Int.cast_smul_eq_zsmul (Zp p) e.val,← mul_smul,hb,Int.cast_smul_eq_zsmul,map_smul]

theorem local_lie (n : ℕ) :
    IsLocalizedModule (primeIdeal p).primeCompl (localLie p n) := by
  refine ⟨units p,?_,fun h => ⟨1,congrArg (fun x => (1 : (primeIdeal p).primeCompl) • x)
    (localLie_injective p n h)⟩⟩
  intro v
  obtain ⟨d,hd,y,he⟩ := clear_lie p v
  have hm : d ∈ (primeIdeal p).primeCompl :=
    Ideal.mem_primeCompl_iff.mpr (mt Ideal.mem_span_singleton.mp hd)
  exact ⟨⟨y,⟨d,hm⟩⟩,(Int.cast_smul_eq_zsmul (Zp p) d v).symm.trans he.symm⟩

end LieLattice

end LieVertices

end
end CommutingLifts
