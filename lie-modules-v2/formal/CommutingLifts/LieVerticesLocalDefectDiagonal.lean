module
public import CommutingLifts.LieVerticesLocalDefectSplit
public import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Completing the Smith basis of the range to a square diagonal presentation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A]
    (F : Module.End R A)

theorem complete {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] (f : α ↪ ι)
    (h : Fintype.card (β ⊕ α) = Fintype.card ι) :
    ∃ e : (β ⊕ α) ≃ ι, ∀ i, e (Sum.inr i) = f i := by
  let p := fun x : ι => x ∈ Set.range f
  let u : α ≃ {x // p x} := Equiv.ofInjective f f.injective
  have h₁ := Fintype.card_congr (Equiv.sumCompl p)
  have h₂ := Fintype.card_congr u
  rw [Fintype.card_sum] at h h₁
  have hb : Fintype.card β = Fintype.card {x // ¬p x} := by omega
  let v := Fintype.equivOfCardEq hb
  exact ⟨(Equiv.sumComm β α).trans ((Equiv.sumCongr u v).trans (Equiv.sumCompl p)),fun _ => rfl⟩

theorem split_range :
    ∃ e : A ≃ₗ[R] F.ker × F.range, ∀ x : F.ker × F.range, F (e.symm x) = x.2.val := by
  have hex : Function.Exact F.ker.subtype F.rangeRestrict := by
    rw [LinearMap.exact_iff,Submodule.range_subtype,LinearMap.ker_rangeRestrict]
  obtain ⟨l,hl⟩ := F.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr F.surjective_rangeRestrict)
  obtain ⟨e,_,he⟩ := hex.splitSurjectiveEquiv F.ker.subtype_injective ⟨l,hl⟩
  refine ⟨e,fun x => ?_⟩
  have ht := LinearMap.congr_fun he (e.symm x)
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.apply_symm_apply] at ht
  exact congrArg Subtype.val ht

/-- The bases on the two sides can be different. Kernel coordinates give the zero entries. -/
theorem diagonal :
    ∃ (ι : Type) (_ : Fintype ι) (u v : Basis ι R A) (a : ι → R),
      ∀ i, F (u i) = a i • v i := by
  obtain ⟨n,s⟩ := F.range.smithNormalForm (Free.chooseBasis R A)
  obtain ⟨e,he⟩ := split_range F
  let k := Free.chooseBasis R F.ker
  let u := (k.prod s.bN).map e.symm
  have h := (Module.finrank_eq_card_basis u).symm.trans (Module.finrank_eq_card_basis s.bM)
  obtain ⟨w,hw⟩ := complete s.f h
  let v := s.bM.reindex w.symm
  refine ⟨_,inferInstance,u,v,Sum.elim (fun _ => 0) s.a,?_⟩
  rintro (j | i)
  · simp only [u,Basis.map_apply,he,Basis.prod_apply_inl_snd,Submodule.coe_zero,
      Sum.elim_inl,zero_smul]
  · simp only [u,v,Basis.map_apply,he,Basis.prod_apply_inr_snd,s.snf,Basis.reindex_apply,
      Equiv.symm_symm,hw,Sum.elim_inr]

end
end CommutingLifts.LieVertices.LocalDefect
