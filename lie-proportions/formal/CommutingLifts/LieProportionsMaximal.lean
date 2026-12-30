module
public import CommutingLifts.LieProportionsProjective
public import CommutingLifts.LieProportionsExtension
public import CommutingLifts.LieProportionsSubstitution

/-!
# Projective-free complements and simultaneous domination on weight spaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Split

open Module MonoidAlgebra

variable {K G : Type} [Field K] [Group G] [Fintype G]
    {a e : MonoidAlgebra K G}

abbrev principal {R : Type} [Ring R] (x : R) : Ideal R := Submodule.span R {x}

def rest {R : Type} [Ring R] (x u : R) : Ideal R :=
  principal x ⊓ (LinearMap.mulRight R u).ker

omit [Fintype G] in
theorem Cover.decomposition (h : Cover a e) :
    Module.Projective (MonoidAlgebra K G) (principal e) ∧
    Disjoint (principal e) (rest a e) ∧ principal e ⊔ rest a e = principal a := by
  have hle : principal e ≤ principal a := (Ideal.span_singleton_le_iff_mem _).mpr h.mem
  refine ⟨principal_projective h.idem, Submodule.disjoint_def.mpr ?_,
    le_antisymm (sup_le hle inf_le_left) ?_⟩
  · intro x hx hx'
    exact ((mem_principal h.idem).mp hx).symm.trans hx'.2
  · intro x hx
    have hx' : x*e ∈ principal e := Submodule.mem_span_singleton.mpr ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨x*e, hx', x - x*e,
      ⟨(principal a).sub_mem hx (hle hx'), ?_⟩, add_sub_cancel _ _⟩
    change (x - x*e)*e = 0
    rw [sub_mul, mul_assoc, h.idem.eq, sub_self]

theorem Cover.projective_free (h : Cover a e) (I : Ideal (MonoidAlgebra K G))
    (hle : I ≤ rest a e) (hp : Module.Projective (MonoidAlgebra K G) I) : I = ⊥ := by
  obtain ⟨f, hf, rfl⟩ := projective_ideal I hp
  have hm := hle (Submodule.subset_span (Set.mem_singleton f))
  have he : f*e = 0 := hm.2
  have hn := h.nil hm.1
  rw [he, sub_zero] at hn
  rw [hf.eq_zero_of_isNilpotent hn, Submodule.span_singleton_eq_bot.mpr rfl]

theorem Cover.projective_rank (h : Cover a e) (I : Ideal (MonoidAlgebra K G))
    (hle : I ≤ principal a) (hp : Module.Projective (MonoidAlgebra K G) I) :
    finrank K I ≤ finrank K (principal e) := by
  obtain ⟨f, hf, rfl⟩ := projective_ideal I hp
  obtain ⟨b, hb⟩ := h.recover (hle (Submodule.subset_span (Set.mem_singleton f))) hf
  let j := ((LinearMap.mulRight K e).comp ((principal f).subtype.restrictScalars K)).codRestrict
    ((principal e).restrictScalars K) (fun x => Submodule.mem_span_singleton.mpr ⟨x.val, rfl⟩)
  have hj (x : principal f) : (j x).val * b = x.val := by
    change x.val * e * b = x.val
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp x.property
    change y*f = x.val at hy
    rw [← hy, mul_assoc y, mul_assoc y, hb]
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective j from ?_)
  intro x y hxy
  exact Subtype.ext (by rw [← hj x, ← hj y, hxy])

end Split

namespace Place

open Module Split

variable {K A : Type} [Field K] {n : ℕ} {a e f : Regular K n}

theorem labelled_principal (a : Regular K n) : labelledRank a = finrank K (principal a) := by
  have h : (LinearMap.mulRight K a).range = (principal a).restrictScalars K := by
    ext x
    exact Submodule.mem_span_singleton.symm
  unfold labelledRank
  rw [h]
  rfl

theorem fixed_range (A : Type) (hf : IsIdempotentElem f) {x : Tensors K A n} :
    x ∈ (place A f).range ↔ place A f x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (place_idem A hf).eq y
  · intro h
    exact ⟨x,h⟩

theorem return_on_image (A : Type) (h : Cover a e) (hm : f ∈ principal a)
    (hf : IsIdempotentElem f) :
    ∃ b : Regular K n, ∀ x ∈ (place A f).range, place A b (place A e x) = x := by
  obtain ⟨b, hb⟩ := h.recover hm hf
  refine ⟨b, ?_⟩
  rintro _ ⟨v, rfl⟩
  have eh := congrArg (place A) hb
  rw [place_mul, place_mul] at eh
  exact DFunLike.congr_fun eh v

theorem dominates_sector [Fintype A] (h : Cover a e) (hm : f ∈ principal a)
    (hf : IsIdempotentElem f) (S : Submodule K (Tensors K A n))
    (hS : ∀ x ∈ S, place A e x ∈ S) :
    finrank K ((place A f).range ⊓ S : Submodule K _) ≤
      finrank K ((place A e).range ⊓ S : Submodule K _) := by
  obtain ⟨b,hb⟩ := return_on_image A h hm hf
  let j := ((place A e).comp ((place A f).range ⊓ S : Submodule K _).subtype).codRestrict
    ((place A e).range ⊓ S) (fun x => ⟨LinearMap.mem_range_self _ _,hS x.val x.property.2⟩)
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective j from ?_)
  intro x y hxy
  have he : place A e x.val = place A e y.val := congrArg Subtype.val hxy
  exact Subtype.ext (by rw [← hb x.val x.property.1, ← hb y.val y.property.1, he])

theorem dominates (A : Type) [Fintype A] (h : Cover a e) (hm : f ∈ principal a)
    (hf : IsIdempotentElem f) : tensorRank A f ≤ tensorRank A e := by
  have ht := dominates_sector h hm hf (⊤ : Submodule K (Tensors K A n))
    (fun _ _ => Submodule.mem_top)
  rw [inf_top_eq, inf_top_eq] at ht
  exact ht

theorem dominates_weight [Fintype A] (h : Cover a e) (hm : f ∈ principal a)
    (hf : IsIdempotentElem f) (α : A → ℕ) :
    finrank K ((place A f).range ⊓ weight K n α : Submodule K _) ≤
      finrank K ((place A e).range ⊓ weight K n α : Submodule K _) :=
  dominates_sector h hm hf _ (fun _ hx => on_weight e α hx)

end Place

end LieProportions

end
end CommutingLifts
