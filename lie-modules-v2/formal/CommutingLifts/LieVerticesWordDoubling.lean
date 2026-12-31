module
public import CommutingLifts.LieVerticesProjectiveEmbed
public import CommutingLifts.LieVerticesSixteenDirect

/-!
# Doubling any degree with a proper nonzero projective submodule in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word.Frame

open Dynkin Actual MonoidAlgebra Equiv Submodule

variable {n m : ℕ} {P : Subgroup (Sn n)} {z : Sn n}
    (F : Frame P z m) {K : Type} [Field K]

theorem faithful_blocks : Function.Injective F.includeBlocks := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have h : F.blocks g ∈ P :=
    Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hg)
  apply Equiv.ext
  intro i
  have h' := F.on_blocks g i false
  rcases (F.pair.mem _).mp h with e | e
  · rw [e, Perm.one_apply] at h'
    exact (congrArg Prod.fst (F.e.injective h')).symm
  · rw [e, F.flip] at h'
    exact (congrArg Prod.fst (F.e.injective h')).symm

variable [CharP K 2] (T : Submodule (GroupRing K m) (lie K m))

include F in
theorem induced_norm (hne : T ≠ ⊥) (hproper : T ≠ ⊤)
    (hp : Module.Projective (GroupRing K m) T) :
    ∃ a : localRing P (Module.End K (lie K n)),
      InNorm a ∧ IsIdempotentElem a ∧ a ≠ 0 ∧ a ≠ 1 := by
  let f : GroupRing K m →ₐ[K] MonoidAlgebra K (Weyl P) := F.push
  have hf : Function.Injective f := mapDomain_injective F.faithful_blocks
  obtain ⟨e,he,hi,hn,ht⟩ := proper_idempotent (K := K) (G := Sn m)
    (I := lie K m) (x := omegaElement K m) rfl T hne hproper hp
  have mem : f e ∈ F.target K := by
    obtain ⟨a,ha⟩ := mem_span_singleton.mp he
    change a * omegaElement K m = e at ha
    apply mem_span_singleton.mpr
    exact ⟨f a, (map_mul f a _).symm.trans (congrArg f ha)⟩
  let b : F.target K := ⟨f e,mem⟩
  let : Fintype (Weyl P) := Fintype.ofFinite _
  obtain ⟨hid,hzero,hone⟩ := right_proper b (hi.map f)
    (fun h => hn (hf (h.trans (map_zero f).symm)))
    (mem_span_singleton_self (f (omegaElement K m)))
    (fun h => ht (hf ((map_mul f _ _).trans h)))
  exact pull_norm (P := P) (B := Module.End K (F.target K)) (F.algebra K)
    F.equivariant (right_fixed b) (right_norm b) hid hzero hone

include F in
/-- The hypothesis can be tested in half the degree. No choice of decomposition
    and no maximality assumption on either submodule is used. -/
theorem doubles (hne : T ≠ ⊥) (hproper : T ≠ ⊤)
    (hp : Module.Projective (GroupRing K m) T)
    {U V : Submodule (GroupRing K n) (lie K n)}
    (h : IsCompl U V) (hv : Module.Projective (GroupRing K n) V) :
    Decomposable (GroupRing K n) U := by
  let u := Retract.ofCompl h
  let v := Retract.ofCompl h.symm
  have he : u.projector + v.projector = 1 := by
    change invariantEquiv K (Sn n) (lie K n) u.proj + invariantEquiv K (Sn n) (lie K n) v.proj = 1
    rw [← map_add, show u.proj + v.proj = 1 from Submodule.projection_add_projection_eq_id h, map_one]
  have hn : P ≠ ⊥ := by
    intro hh
    have hz := (F.pair.mem z).mpr (Or.inr rfl)
    rw [hh] at hz
    exact F.pair.ne (Subgroup.mem_bot.mp hz)
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : StablePowers (Module.End K (lie K n)) := StablePowers.finite_dimension K _
  obtain ⟨a,hN,hi,h0,h1⟩ := F.induced_norm T hne hproper hp
  obtain ⟨hu, hnp⟩ := obstruction_pf hn hN hi h0 h1 he (v.projector_projective.mpr hv)
  exact by_contra fun hc => hnp (u.projector_primitive.mpr ⟨u.projector_nonzero.mp hu, hc⟩)

end Word.Frame

end LieVertices

end
end CommutingLifts
