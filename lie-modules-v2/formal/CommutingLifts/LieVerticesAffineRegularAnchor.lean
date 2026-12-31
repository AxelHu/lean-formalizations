module

public import CommutingLifts.LieVerticesAffineRegularChart

/-!
# Complementary pairs are exactly pointed linear splittings
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart

variable [FiniteDimensional K W] (s : Chart K W V)
    (r : Row s.E s.H s.Y)

/-- Directions of the chosen affine hyperplane. -/
def direction : Submodule K V :=
  (ofDual r.val ⊓ LinearMap.ker s.time).map s.space

theorem dir_mem (x : W) :
    s.space x ∈ s.direction r ↔ x ∈ ofDual (next s.H s.Y r.val) := by
  change s.space x ∈ s.direction r ↔
    x ∈ (ofDual r.val ⊓ LinearMap.ker s.time) ⊔ LinearMap.ker s.space
  exact SetLike.ext_iff.mp (Submodule.comap_map_eq
    s.space (ofDual r.val ⊓ LinearMap.ker s.time)) x

theorem lift_space (v : V) : ∃ x ∈ ofDual r.val, s.space x = v := by
  obtain ⟨x,hx⟩ := s.space_onto v
  have h : ofDual r.val ⊔ LinearMap.ker s.space = ⊤ := r.property.1.rise.2
  obtain ⟨a,ha,b,hb,h'⟩ := Submodule.mem_sup.mp
    (show x ∈ ofDual r.val ⊔ LinearMap.ker s.space by rw [h]; exact mem_top)
  exact ⟨a,ha,by rw [← hx,← h',map_add,LinearMap.mem_ker.mp hb,add_zero]⟩

/-- Normalize the intersection of the row with the complementary line. -/
theorem anchor (c : Col s.H (next s.H s.Y r.val)) :
    ∃ a ∈ ofDual r.val, a ∈ ofDual c.val ∧ s.time a = 1 ∧ s.space a ∉ s.direction r := by
  have hn : ¬ofDual c.val ≤ ofDual (next s.H s.Y r.val) := c.property.2
  obtain ⟨x,hx,hz⟩ := Set.not_subset.mp
    (show ¬ ((ofDual c.val : Submodule K W) : Set W) ⊆ (ofDual (next s.H s.Y r.val) : Submodule K W) from hn)
  obtain ⟨b,hb,hs⟩ := s.lift_space r (s.space x)
  have hc : b ∈ ofDual c.val := by
    have hle : LinearMap.ker s.space ≤ ofDual c.val := c.property.1.le
    have hd : b - x ∈ LinearMap.ker s.space :=
      LinearMap.mem_ker.mpr (by rw [map_sub,hs,sub_self])
    exact (sub_add_cancel b x) ▸ (ofDual c.val).add_mem (hle hd) hx
  have hy : s.space b ∉ s.direction r := by rw [hs,s.dir_mem]; exact hz
  have ht : s.time b ≠ 0 := fun he =>
    hy (Submodule.mem_map.mpr ⟨b,⟨hb,LinearMap.mem_ker.mpr he⟩,rfl⟩)
  refine ⟨(s.time b)⁻¹ • b,(ofDual r.val).smul_mem _ hb,(ofDual c.val).smul_mem _ hc,?_,?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  · rw [map_smul]
    intro hm
    have hu := (s.direction r).smul_mem (s.time b) hm
    rw [smul_smul,mul_inv_cancel₀ ht,one_smul] at hu
    exact hy hu

theorem remainders {a : W} (ha : a ∈ ofDual r.val) (ht : s.time a = 1)
    {x : W} (hx : x ∈ ofDual r.val) :
    s.space x - s.time x • s.space a ∈ s.direction r := by
  refine Submodule.mem_map.mpr ⟨x - s.time x • a,
    ⟨(ofDual r.val).sub_mem hx ((ofDual r.val).smul_mem _ ha),LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · rw [map_sub,map_smul,ht,smul_eq_mul,mul_one,sub_self]
  · rw [map_sub,map_smul]

omit [FiniteDimensional K W] in
theorem split_equiv (D : Submodule K V) (u : V) (hu : u ∉ D)
    (hs : ∀ v : V, ∃ t : K, v - t • u ∈ D) :
    ∃ e : V ≃ₗ[K] K × D,
      (∀ v t, v - t • u ∈ D → (e v).1 = t) ∧
      (∀ v, (e v).2 = 0 → v = (e v).1 • u) := by
  let f : (K × D) →ₗ[K] V :=
    { toFun x := x.1 • u + x.2.val
      map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]; abel
      map_smul' t x := by simp [smul_add,smul_smul] }
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    change x.1 • u + x.2.val = 0 at hx
    have hz : x.1 = 0 := by
      by_contra he
      have hm : x.1 • u ∈ D := (eq_neg_of_add_eq_zero_left hx).symm ▸ D.neg_mem x.2.property
      have hm' := D.smul_mem x.1⁻¹ hm
      rw [smul_smul,inv_mul_cancel₀ he,one_smul] at hm'
      exact hu hm'
    rw [hz,zero_smul,zero_add] at hx
    exact Prod.ext hz (Subtype.ext hx)
  have ho : Function.Surjective f := by
    intro v
    obtain ⟨t,ht⟩ := hs v
    exact ⟨(t,⟨_,ht⟩),add_sub_cancel _ _⟩
  let e := LinearEquiv.ofBijective f ⟨hi,ho⟩
  refine ⟨e.symm,?_,?_⟩
  · intro v t ht
    have he : e (t,⟨_,ht⟩) = v := add_sub_cancel _ _
    exact congrArg Prod.fst (e.symm_apply_eq.mpr he.symm)
  · intro v hv
    have he := e.apply_symm_apply v
    change (e.symm v).1 • u + (e.symm v).2.val = v at he
    rw [hv,Submodule.coe_zero,add_zero] at he
    exact he.symm

end Chart

end
end CommutingLifts.LieVertices.AffineRegular
