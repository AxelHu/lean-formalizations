module
public import CommutingLifts.LieVerticesOrbitLift

/-!
# An equivariant partial inverse on a matrix module from local solvability
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module

namespace Cancellation

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X] [MulSemiringAction G (Matrix X X K)]
    (h : FixedMatrix.Permutes P X K)

local notation "M" => Matrix X X K

def unitAt (K : Type) [Field K] {X : Type} [DecidableEq X] (a : X × X) :=
  Matrix.single a.1 a.2 (1 : K)

include h in
theorem units : Family P (unitAt (X := X) K) := by
  intro g a
  ext i j
  obtain ⟨u,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 i
  obtain ⟨v,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 j
  rw [h]
  change Matrix.single (g • a.1) (g • a.2) (1 : K) _ _ = _
  have hi (b c : X) : g • b = g • c ↔ b = c :=
    (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).1.eq_iff
  simp only [unitAt,Matrix.single_apply,hi]

def byColumns (u : X × X → M) : End K M where
  toFun x := ∑ a : X × X, x a.1 a.2 • u a
  map_add' x y := by simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by
    simp only [Matrix.smul_apply,smul_eq_mul,smul_sum,mul_smul,RingHom.id_apply]

theorem byColumns_unit (u : X × X → M) (a : X × X) :
    byColumns u (unitAt K a) = u a := by
  change ∑ b : X × X, unitAt K a b.1 b.2 • u b = u a
  rw [sum_eq_single a]
  · simp [unitAt]
  · intro b _ hb
    have he : ¬(a.1 = b.1 ∧ a.2 = b.2) := fun hh => hb (Prod.ext hh.1 hh.2).symm
    simp [unitAt,he]
  · simp

theorem expand (x : M) : byColumns (unitAt K) x = x := by
  change ∑ b : X × X, x b.1 b.2 • unitAt K b = x
  rw [Fintype.sum_prod_type]
  simpa only [unitAt,Matrix.smul_single,smul_eq_mul,mul_one] using
    (Matrix.matrix_eq_sum_single x).symm

theorem on_units {D E : End K M} (he : ∀ i : X × X, D (unitAt K i) = E (unitAt K i)) :
    D = E := by
  apply LinearMap.ext
  intro x
  rw [← expand x]
  change D (∑ a : X × X, x a.1 a.2 • unitAt K a) =
    E (∑ a : X × X, x a.1 a.2 • unitAt K a)
  simp only [map_sum,map_smul,he]

include h in
theorem smul_compat (g : P) (c : K) (x : M) : g • (c • x) = c • (g • x) := by
  ext i j
  obtain ⟨u,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 i
  obtain ⟨v,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : X => g • z)).2 j
  rw [h,Matrix.smul_apply,Matrix.smul_apply,h]

include h in
theorem byColumns_commutes {u : X × X → M} (hu : Family P u) :
    Commutes P (byColumns u).toAddMonoidHom := by
  intro g x
  change ∑ a : X × X, (g • x : M) a.1 a.2 • u a =
    g • (∑ a : X × X, x a.1 a.2 • u a)
  rw [← Equiv.sum_comp (toPerm (β := X × X) g)
      (fun a => (g • x : M) a.1 a.2 • u a),Finset.smul_sum]
  apply sum_congr rfl
  intro a _
  change (g • x : M) (g • a.1) (g • a.2) • u (g • a) = _
  rw [h,hu,smul_compat h]

include h in
theorem lift_columns {d e : End K M}
    (hd : Commutes P d.toAddMonoidHom) (he : Commutes P e.toAddMonoidHom)
    (hh : ∀ Q ≤ P, OnFixed Q d.toAddMonoidHom e.toAddMonoidHom) :
    ∃ t : End K M, Commutes P t.toAddMonoidHom ∧ d*t = e := by
  let f := unitAt (X := X) K
  have hs (a : X × X) : ∃ y, d y = e (f a) ∧ ∀ g : P, g • a = a → g • y = y := by
    let Q := (stabilizer P a).map P.subtype
    have le : Q ≤ P := by
      rintro _ ⟨g,_,rfl⟩
      exact g.property
    have hf : f a ∈ invariantRing Q M := by
      rintro ⟨_,g,hg,rfl⟩
      exact ((units h) g a).symm.trans (congrArg f (mem_stabilizer_iff.mp hg))
    obtain ⟨v,hv⟩ := hh Q le ⟨_,hf⟩
    exact ⟨v,hv,fun g hg => v.property ⟨g,g,mem_stabilizer_iff.mpr hg,rfl⟩⟩
  obtain ⟨u,hu,heq⟩ := orbit_choice (G := P) (fun a y => d y = e (f a)) (by
    intro g a y hy
    have hdg : d (g • y) = g • d y := hd g y
    have heg : e (g • f a) = g • e (f a) := he g _
    rw [hdg,hy,show f (g • a) = g • f a from units h g a,heg]) hs
  refine ⟨_,byColumns_commutes h hu,on_units ?_⟩
  intro a
  rw [mul_apply_eq_comp,byColumns_unit]
  exact heq a

include h in
theorem solve [Finite G] {d e : End K M}
    (hd : Commutes P d.toAddMonoidHom) (he : Commutes P e.toAddMonoidHom)
    (ee : ∀ x, e (e x) = e x) (ed : ∀ x, e (d x) = d x)
    (loc : ∀ Q ≤ P, ∀ x : invariantRing Q M, ∃ y : invariantRing Q M,
      Small Q (e x.val - d y.val)) :
    ∃ t : End K M, Commutes P t.toAddMonoidHom ∧ d*t = e :=
  lift_columns h hd he (fun _ hQ => fixed_lift (hd.restrict hQ) (he.restrict hQ) ee ed
    (fun R hR => loc R (hR.trans hQ)))

end Cancellation

end LieVertices

end
end CommutingLifts
