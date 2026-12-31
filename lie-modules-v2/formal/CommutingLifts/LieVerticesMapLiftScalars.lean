module

public import CommutingLifts.LieVerticesMapLiftBasis

/-!
# Consequences over the rational and prime fields
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

open Submodule

variable {A V : Type} [AddCommGroup A] [AddCommGroup V] {f : A →ₗ[ℤ] V}

theorem injective [Module ℚ V] [Free ℤ A] [Module.Finite ℤ A]
    (hf : Extension ℚ f) : Function.Injective f := by
  let b := Free.chooseBasis ℤ A
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  have he := (independent hf b).restrict_scalars
    (R := ℤ) (fun r s h => Int.cast_injective (by
      simpa only [← Int.cast_smul_eq_zsmul ℚ,smul_eq_mul,mul_one] using h))
  have hz : ∑ i, b.repr x i • f (b i) = 0 := by
    simpa only [map_sum,map_zsmul] using (congrArg f (b.sum_repr x)).trans hx
  rw [← b.sum_repr x]
  exact sum_eq_zero fun i _ => by rw [Fintype.linearIndependent_iff.mp he _ hz i,zero_smul]

theorem clear [Module ℚ V] (hf : Extension ℚ f) (y : V) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ x, f x = k • y := by
  have hy := hf.spans (show y ∈ (⊤ : Submodule ℚ V) from mem_top)
  induction hy using span_induction with
  | mem z hz =>
    obtain ⟨w,rfl⟩ := hz
    exact ⟨1,one_ne_zero,w,(one_smul ℤ _).symm⟩
  | zero => exact ⟨1,one_ne_zero,0,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨k,hk,x,hx⟩ := hu
    obtain ⟨l,hl,w,hw⟩ := hv
    refine ⟨k*l,mul_ne_zero hk hl,l • x + k • w,?_⟩
    rw [map_add,map_smul,map_smul,hx,hw,smul_add,smul_smul,smul_smul,mul_comm l k]
  | smul q v _ hv =>
    obtain ⟨k,hk,x,hx⟩ := hv
    refine ⟨q.den * k,mul_ne_zero (Int.natCast_ne_zero.mpr q.den_nz) hk,q.num • x,?_⟩
    rw [map_smul,hx,mul_smul,smul_comm k q,← Int.cast_smul_eq_zsmul ℚ q.num,
      ← Int.cast_smul_eq_zsmul ℚ (q.den : ℤ),Int.cast_natCast,smul_smul,Rat.den_mul_eq_num]

theorem surjective {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hf : Extension (ZMod p) f) : Function.Surjective f := by
  intro y
  have hy := hf.spans (show y ∈ (⊤ : Submodule (ZMod p) V) from mem_top)
  induction hy using span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0,map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,rfl⟩ := hu
    obtain ⟨w,rfl⟩ := hv
    exact ⟨x+w,map_add _ _ _⟩
  | smul c y h hy =>
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨m,rfl⟩ := ZMod.intCast_surjective c
    exact ⟨m • x,(map_smul f _ _).trans (Int.cast_smul_eq_zsmul (ZMod p) m _).symm⟩

end
end CommutingLifts.LieVertices.MapLift
