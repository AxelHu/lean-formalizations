module

public import CommutingLifts.LieVerticesHigherUniversal

/-!
# An explicit decomposition of scalar-fibre classes over a PID
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R : Type} [CommRing R]

namespace UCT

variable (D : Adjacent R) (p : R)

variable (e : Projection D)

theorem given (a : Reduction p D.low.H) (b : Torsion D p) :
    ∃ z, read D p e z = (a,b) := by
  obtain ⟨y,rfl⟩ := quotient_onto p a
  obtain ⟨w,rfl⟩ := D.low.rep y
  obtain ⟨v,hv⟩ := D.high.rep b.val
  have ht : D.high.proj (p • v) = 0 := by rw [map_smul,hv]; exact b.property
  obtain ⟨u,hu⟩ := (D.high.exact_iff _).mp ht
  let t := w - e.f u
  let z : (Fibre D p).cycles :=
    ⟨(v.val,u+t.val),(D.scalar_cycle p _ _).mpr ⟨v.property,by
      rw [map_add,show D.b t.val = 0 from t.property,add_zero]
      exact hu.symm⟩⟩
  refine ⟨z,Prod.ext ?_ (Subtype.ext hv)⟩
  change quotientMap p (A := D.low.H) (D.low.proj (e.f (u + t.val))) = _
  rw [map_add,e.fixed,show e.f u + t = w by unfold t; abel]

theorem upper_zero (x : (Fibre D p).cycles) :
    upper D p x = 0 ↔ ∃ t, D.b t = x.val.1 :=
  ⟨fun h => (D.high.exact_iff (high D p x)).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((D.high.exact_iff _).mpr h)⟩

theorem lower_zero (x : (Fibre D p).cycles) :
    lower D p e x = 0 ↔ ∃ w : D.low.cycles, ∃ t, D.a t = (p • w - e.f x.val.2).val := by
  change (Adjacent.multiples p (box R D.low.H)).mkQ (D.low.proj (e.f x.val.2)) = 0 ↔ _
  rw [Adjacent.red_zero]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := D.low.rep v
    exact ⟨w,(D.low.exact_iff _).mp (by rw [map_sub,map_smul,sub_eq_zero]; exact hv)⟩
  rintro ⟨w,t,ht⟩
  have h := (D.low.exact_iff (p • w - e.f x.val.2)).mpr ⟨t,ht⟩
  rw [map_sub,map_smul,sub_eq_zero] at h
  exact ⟨D.low.proj w,h⟩

theorem boundary (x : (Fibre D p).cycles) :
    read D p e x = 0 ↔ ∃ y, (Fibre D p).u y = x.val := by
  change (lower D p e x,upper D p x) = (0,0) ↔ _
  rw [Prod.mk.injEq,lower_zero,upper_zero]
  constructor
  · rintro ⟨⟨w,t,ht⟩,⟨u,hu⟩⟩
    have hc := ((D.scalar_cycle p _ _).mp x.property).2
    have hy : p • u - x.val.2 ∈ D.low.cycles := by
      change D.b (p • u - x.val.2) = 0
      rw [map_sub,map_smul,hu,hc,sub_self]
    have he : (p • e.f u - e.f x.val.2).val = p • u - x.val.2 := by
      rw [← map_smul,← map_sub]
      exact congrArg Subtype.val (e.fixed ⟨_,hy⟩)
    refine ⟨(u + (w - e.f u).val,t),Prod.ext ?_ ?_⟩
    · change D.b (u + (w - e.f u).val) = x.val.1
      rw [map_add,hu,show D.b (w - e.f u).val = 0 from (w - e.f u).property,add_zero]
    change p • (u + (w - e.f u).val) - D.a t = x.val.2
    simp only [ht,Submodule.coe_sub,Submodule.coe_smul_of_tower,smul_add,smul_sub] at he ⊢
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    abel
  rintro ⟨⟨u,t⟩,he⟩
  have hy : p • u - D.a t = x.val.2 := congrArg Prod.snd he
  refine ⟨⟨e.f u,t,?_⟩,u,congrArg Prod.fst he⟩
  rw [← hy,map_sub,map_smul,sub_sub_cancel]
  exact (congrArg Subtype.val (e.fixed ⟨D.a t,D.ba t⟩)).symm

def decompose [Projective R D.b.range] :
    (Fibre D p).H ≃ₗ[R] Reduction p D.low.H × Torsion D p :=
  (Fibre D p).compare (read D p (project D)) (fun x => given D p _ x.1 x.2)
    (boundary D p (project D))

end UCT

end
end CommutingLifts.LieVertices.Higher
