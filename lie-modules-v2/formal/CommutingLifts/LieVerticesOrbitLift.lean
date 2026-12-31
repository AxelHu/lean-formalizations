module
public import CommutingLifts.LieVerticesLocalHomology

/-!
# Orbitwise choice and lifting through all proper traces, without a permutation hypothesis on the source
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction

namespace Cancellation

variable {G A : Type} [Group G] [Ring A] [MulSemiringAction G A]

/-- A lift on a permuted set only has to exist at point stabilizers. -/
theorem orbit_choice {X : Type} [MulAction G X] (p : X → A → Prop)
    (h : ∀ (g : G) i v, p i v → p (g • i) (g • v))
    (hp : ∀ i, ∃ v, p i v ∧ ∀ g : G, g • i = i → g • v = v) :
    ∃ u : X → A, Family G u ∧ ∀ i, p i (u i) := by
  choose v hv hf using hp
  let root (i : X) := (Quotient.mk (orbitRel G X) i).out
  have inorb (i : X) : ∃ g : G, g • root i = i := by
    apply mem_orbit_iff.mp
    apply orbitRel_apply.mp
    exact Quotient.exact (Quotient.out_eq _).symm
  choose a ha using inorb
  refine ⟨fun i => a i • v (root i),?_,?_⟩
  · intro g i
    have hr : root (g • i) = root i :=
      congrArg Quotient.out (Quotient.sound (orbitRel_apply.mpr ⟨g,rfl⟩))
    have he : a (g • i) • root i = (g * a i) • root i := by
      rw [mul_smul,ha]
      exact (congrArg (a (g • i) • ·) hr.symm).trans (ha _)
    have hz := hf (root i) ((a (g • i))⁻¹ * (g * a i)) (by
      rw [mul_smul,← he,inv_smul_smul])
    rw [mul_smul,mul_smul,inv_smul_eq_iff] at hz
    dsimp only
    rw [hr,hz]
  · intro i
    have he := h (a i) (root i) _ (hv (root i))
    rwa [ha] at he

variable {P Q : Subgroup G} {d e : A →+ A}

def Commutes (P : Subgroup G) (d : A →+ A) :=
  ∀ (g : P) x, d (g • x) = g • d x

theorem Commutes.restrict (hd : Commutes P d) (h : Q ≤ P) : Commutes Q d :=
  fun g => hd ⟨g,h g.property⟩

def OnFixed (P : Subgroup G) (d e : A →+ A) :=
  ∀ x : invariantRing P A, ∃ y : invariantRing P A, d y.val = e x.val

theorem lift_small (hd : Commutes P d) (he : Commutes P e)
    (ih : ∀ Q < P, OnFixed Q d e) {x : A} (hx : Small P x) :
    ∃ y : invariantRing P A, d y.val = e x := by
  obtain ⟨X,fx,ax,w,hw,hz,rfl⟩ := hx
  have hs (i : X) : ∃ v : A, d v = e (w i) ∧ ∀ g : P, g • i = i → g • v = v := by
    by_cases h : i ∈ fixedPoints P X
    · exact ⟨0,by rw [hz i h,map_zero,map_zero],fun g _ => smul_zero g⟩
    let H := P ⊓ stabilizer G i
    have hlt : H < P := by
      refine lt_of_le_of_ne inf_le_left fun eq => h ?_
      intro g
      have hm : g.val ∈ H := eq.symm ▸ g.property
      exact mem_stabilizer_iff.mp hm.2
    have fixed : w i ∈ invariantRing H A := by
      intro g
      let a : P := ⟨g,g.property.1⟩
      have ha : a • i = i := mem_stabilizer_iff.mp g.property.2
      exact (hw a i).symm.trans (congrArg w ha)
    obtain ⟨v,hv⟩ := ih H hlt ⟨w i,fixed⟩
    exact ⟨v,hv,fun g hg => v.property ⟨g,g.property,mem_stabilizer_iff.mpr hg⟩⟩
  obtain ⟨u,hu,hl⟩ := orbit_choice (G := P) (fun i v => d v = e (w i)) (by
    intro g i v hv
    rw [hd,hv,hw,he]) hs
  refine ⟨⟨_,hu.sum_mem⟩,?_⟩
  change d (∑ i, u i) = _
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => hl i

theorem fixed_lift [Finite G] (hd : Commutes P d) (he : Commutes P e)
    (ee : ∀ x, e (e x) = e x) (ed : ∀ x, e (d x) = d x)
    (loc : ∀ Q ≤ P, ∀ x : invariantRing Q A, ∃ y : invariantRing Q A,
      Small Q (e x.val - d y.val)) :
    OnFixed P d e := by
  suffices ∀ Q ≤ P, OnFixed Q d e from this P le_rfl
  intro Q
  induction Q using WellFoundedLT.induction with
  | ind Q ih =>
    intro hQ x
    obtain ⟨y,hy⟩ := loc Q hQ x
    obtain ⟨z,hz⟩ := lift_small (hd.restrict hQ) (he.restrict hQ)
      (fun R hR => ih R hR (hR.le.trans hQ)) hy
    rw [map_sub,ee,ed] at hz
    exact ⟨z+y,by rw [Subring.coe_add,map_add,hz,sub_add_cancel]⟩

end Cancellation

end LieVertices

end
end CommutingLifts
