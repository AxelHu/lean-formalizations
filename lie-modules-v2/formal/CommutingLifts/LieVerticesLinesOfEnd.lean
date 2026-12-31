module
public import CommutingLifts.LieVerticesClassification
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Primitive matrix units and the count of full-vertex summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual

variable {K Y : Type} [Field K] [AddCommGroup Y] [Module K Y]

theorem rank_one {e : Module.End K Y} (h : Primitive e) :
    ∃ (v : Y) (f : Y →ₗ[K] K), f v = 1 ∧ ∀ x, e x = f x • v := by
  obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
    by_contra! hn
    exact h.nonzero (LinearMap.ext hn)
  obtain ⟨w, hw⟩ := Module.Projective.exists_dual_eq_one K hx
  let v := e x
  let f := w.comp e
  have he (z : Y) : e (e z) = e z := LinearMap.congr_fun h.idem.eq z
  have hf : f v = 1 := (congrArg w (he x)).trans hw
  let p := f.smulRight v
  have hp (z : Y) : p z = f z • v := rfl
  have hz : p v = v := by rw [hp, hf, one_smul]
  have hinside : Inside e p := by
    constructor
    · apply LinearMap.ext
      intro z
      rw [mul_apply_eq_comp, hp, map_smul, show e v = v from he x]
    · apply LinearMap.ext
      intro z
      rw [mul_apply_eq_comp, hp, hp, show f (e z) = f z from congrArg w (he z)]
  have hi : IsIdempotentElem p := by
    apply LinearMap.ext
    intro z
    rw [mul_apply_eq_comp, hp z, map_smul, hz]
  have hn : p ≠ 0 := fun h0 => hx (hz.symm.trans (LinearMap.congr_fun h0 v))
  exact ⟨v, f, hf, fun z => (LinearMap.congr_fun (h.minimal p hinside hi hn).symm z).trans (hp z)⟩

theorem matrix_same {e f : Module.End K Y} (he : Primitive e) (hf : Primitive f) : Same e f := by
  obtain ⟨x, u, hu, hx⟩ := rank_one he
  obtain ⟨y, v, hv, hy⟩ := rank_one hf
  refine ⟨v.smulRight x, u.smulRight y, ?_, ?_⟩
  · apply LinearMap.ext
    intro z
    rw [mul_apply_eq_comp, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      map_smul, hv, smul_eq_mul, mul_one, hx]
  · apply LinearMap.ext
    intro z
    rw [mul_apply_eq_comp, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      map_smul, hu, smul_eq_mul, mul_one, hy]

theorem matrix_count {ι : Type} [Fintype ι] (d : Decomposition (1 : Module.End K Y) ι) :
    Module.finrank K Y = Fintype.card ι := by
  choose v f hd he using fun i => rank_one (d.prim i)
  have hn (i : ι) : v i ≠ 0 := by
    intro hz
    exact one_ne_zero ((hd i).symm.trans ((congrArg (f i) hz).trans (map_zero (f i))))
  have hoff (i j : ι) (h : j ≠ i) : f i (v j) = 0 := by
    have hh := LinearMap.congr_fun (d.orthogonal i j h.symm) (v j)
    rw [mul_apply_eq_comp, he j, hd, one_smul, he i, LinearMap.zero_apply] at hh
    exact (smul_eq_zero.mp hh).resolve_right (hn i)
  let a := LinearMap.pi f
  let b : (ι → K) →ₗ[K] Y := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hb (x : ι → K) : b x = ∑ i, x i • v i := LinearMap.sum_apply _ _ _
  have hab : a.comp b = LinearMap.id := by
    apply LinearMap.ext
    intro x
    funext i
    change f i (b x) = x i
    rw [hb, map_sum, sum_eq_single_of_mem i (mem_univ _)]
    · rw [map_smul, hd, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, hoff i j hj, smul_zero]
  have hba : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have h := LinearMap.congr_fun d.total y
    rw [LinearMap.sum_apply] at h
    simp only [he] at h
    exact (hb (a y)).trans h
  exact (LinearEquiv.ofLinearMap a b hab hba).finrank_eq.trans (Module.finrank_pi K)

variable {G A : Type} [Group G] [Fintype G] [Ring A] [MulSemiringAction G A]

/-- At the full group there is no residual invariance condition. -/
def forgetTop (G A : Type) [Group G] [Fintype G] [Ring A] [MulSemiringAction G A] :
    localRing (⊤ : Subgroup G) A ≃+* Brauer (⊤ : Subgroup G) A :=
  RingEquiv.ofBijective (localRing (⊤ : Subgroup G) A).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, fun g => normalAct_trivial g (Subgroup.mem_top _) x⟩, rfl⟩⟩

theorem relative_top (e : invariantRing G A) : Traced (⊤ : Subgroup G) e := by
  let P := (⊤ : Subgroup G)
  refine ⟨restrict P e, Subtype.ext ?_⟩
  have hc (q : G ⧸ P) : translates (restrict P e) q = e.val := invariant (rep q)
  change ∑ q : G ⧸ P, translates (restrict P e) q = e.val
  rw [sum_eq_single_of_mem ((1 : G) : G ⧸ P) (mem_univ _)]
  · exact hc _
  · intro q _ hn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hn (QuotientGroup.eq.mpr (Subgroup.mem_top _))).elim

variable [StablePowers A]

theorem same_at_top (θ : Brauer (⊤ : Subgroup G) A ≃+* Module.End K Y)
    {e f : invariantRing G A} (he : Primitive e) (hf : Primitive f)
    (hv : AtVertex ⊤ e) (hw : AtVertex ⊤ f) : Same e f := by
  let b := (forgetTop G A).trans θ
  have ht := matrix_same (primitive_map b (local_primitive he hv))
    (primitive_map b (local_primitive hf hw))
  have hu := ht.map b.symm.toRingHom
  apply (local_same_iff he hf hv hw).mp
  change Same (b.symm (b _)) (b.symm (b _)) at hu
  rwa [b.symm_apply_apply, b.symm_apply_apply] at hu

theorem count_at_top (θ : Brauer (⊤ : Subgroup G) A ≃+* Module.End K Y)
    {ι : Type} [Fintype ι] (d : Decomposition (1 : invariantRing G A) ι) :
    Module.finrank K Y = Fintype.card {i // AtVertex ⊤ (d.p i)} := by
  let b := (forgetTop G A).trans θ
  let T := {i // AtVertex ⊤ (d.p i)}
  let a (i : ι) := b (localize ⊤ (d.p i))
  have he : ∑ i : T, a i.val = 1 := by
    rw [Fintype.sum_of_injective (fun i : T => i.val) Subtype.val_injective _ a _ (fun i => rfl)]
    · unfold a
      rw [← map_sum, ← map_sum, d.total, map_one, map_one]
    · intro i hi
      have ho : localize ⊤ (d.p i) = 0 := by
        by_contra hn
        exact hi ⟨⟨i, (vertex_iff (d.prim i).idem).mpr ⟨relative_top _, hn⟩⟩, rfl⟩
      exact (congrArg b ho).trans (map_zero b)
  refine matrix_count (ι := T)
    ⟨fun i => a i.val, fun i => primitive_map b (local_primitive (d.prim i.val) i.property), ?_, he⟩
  intro i j hij
  unfold a
  rw [← map_mul, ← map_mul, d.orthogonal _ _ (mt Subtype.ext hij), map_zero, map_zero]

end Actual

end LieVertices

end
end CommutingLifts
