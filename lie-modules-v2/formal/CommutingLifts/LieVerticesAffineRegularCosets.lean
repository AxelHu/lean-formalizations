module

public import CommutingLifts.LieVerticesAffineRegularAtlas

/-!
# The cosets are indexed by pairs of complementary choices
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

def bridge (e f : V ≃ₗ[K] K × U) (d : U ≃ₗ[K] U) : V ≃ₗ[K] V :=
  (e.trans (diag d)).trans f.symm

theorem bridge_at (e f : V ≃ₗ[K] K × U) (d : U ≃ₗ[K] U) (v : V) :
    f (bridge e f d v) = ((e v).1,d (e v).2) :=
  f.apply_symm_apply _

def stabilizer (e : V ≃ₗ[K] K × U) : (U ≃ₗ[K] U) →* (V ≃ₗ[K] V) where
  toFun d := bridge e e d
  map_one' := LinearEquiv.ext fun x => e.injective ((bridge_at _ _ _ _).trans rfl)
  map_mul' a b := by
    apply LinearEquiv.ext
    intro v
    apply e.injective
    rw [mul_apply_eq_comp,bridge_at,bridge_at,bridge_at]
    rfl

theorem bridge_mul (e f : V ≃ₗ[K] K × U) (d : U ≃ₗ[K] U) :
    bridge e f d = bridge e f 1 * stabilizer e d := by
  apply LinearEquiv.ext
  intro v
  apply f.injective
  rw [mul_apply_eq_comp,bridge_at,bridge_at]
  change _ = ((e (bridge e e d v)).1,(e (bridge e e d v)).2)
  rw [bridge_at]

namespace Chart

variable [FiniteDimensional K W] [FiniteDimensional K U]
    (s : Chart K W V) (e : V ≃ₗ[K] K × U)

theorem eq_pair (f : V ≃ₗ[K] K × U)
    (h : ∀ v, (e v).1 = (f v).1 ∧ ((e v).2 = 0 ↔ (f v).2 = 0)) :
    s.pair e = s.pair f := by
  apply pair_eq
  · apply congrArg toDual
    ext x
    exact (s.mem_plane e x).trans ((congrArg (s.time x = ·) (h _).1).to_iff.trans
      (s.mem_plane f x).symm)
  · apply congrArg toDual
    ext x
    exact (s.mem_axis e x).trans ((h _).2.trans (s.mem_axis f x).symm)

theorem fibre (g : V ≃ₗ[K] V) (f : V ≃ₗ[K] K × U) :
    s.pair (g.symm.trans e) = s.pair f ↔ ∃ d, g = bridge e f d := by
  constructor
  · intro h
    let a := (e.symm.trans g).trans f
    have hh (x : K × U) : (a x).1 = x.1 ∧ ((a x).2 = 0 ↔ x.2 = 0) := by
      have hw := s.pair_coordinates _ _ h (g (e.symm x))
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply] at hw
      exact ⟨hw.1.symm,hw.2.symm⟩
    obtain ⟨d,hd⟩ := diagonal a (fun x => (hh x).1) (fun x => (hh x).2)
    refine ⟨d,LinearEquiv.ext fun v => f.injective ?_⟩
    have hm := DFunLike.congr_fun hd (e v)
    change f (g (e.symm (e v))) = _ at hm
    rw [LinearEquiv.symm_apply_apply] at hm
    exact hm.trans (bridge_at e f d v).symm
  · rintro ⟨d,rfl⟩
    apply s.eq_pair
    intro v
    obtain ⟨w,rfl⟩ := (bridge e f d).surjective v
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,bridge_at]
    exact ⟨rfl,(map_eq_zero_iff d d.injective).symm⟩

variable [FiniteDimensional K V]

/-- Choose a chart over each pair. Composition with the pointed stabilizer
then runs over the general linear group exactly once. -/
theorem atlas :
    ∃ f : Pair s.E s.H s.Y → (V ≃ₗ[K] K × U),
      (∀ i, s.pair (f i) = i) ∧
      Function.Bijective (fun t : Pair s.E s.H s.Y × (U ≃ₗ[K] U) =>
        bridge e (f t.1) t.2) := by
  choose f hf using s.pair_surjective e
  refine ⟨f,hf,?_,?_⟩
  · rintro ⟨i,d⟩ ⟨j,c⟩ h
    change bridge e (f i) d = bridge e (f j) c at h
    have hi := ((s.fibre e (bridge e (f i) d) (f i)).mpr ⟨d,rfl⟩).trans (hf i)
    have hj := ((s.fibre e (bridge e (f i) d) (f j)).mpr ⟨c,h⟩).trans (hf j)
    have hij := hi.symm.trans hj
    clear hi hj
    subst j
    have hc : d = c := by
      apply LinearEquiv.ext
      intro u
      have hh := congrArg (fun g : V ≃ₗ[K] V => (f i) (g (e.symm (0,u)))) h
      rw [bridge_at,bridge_at,e.apply_symm_apply] at hh
      exact congrArg Prod.snd hh
    rw [hc]
  · intro g
    let i := s.pair (g.symm.trans e)
    obtain ⟨d,hd⟩ := (s.fibre e g (f i)).mp (hf i).symm
    exact ⟨(i,d),hd.symm⟩

end Chart

end
end CommutingLifts.LieVertices.AffineRegular
