module
public import CommutingLifts.LieVerticesHomology

/-!
# The algebra of homotopy classes is the endomorphism algebra of homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Differential

open Module LinearMap

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {d : End K V}

namespace Retraction

variable (s : Retraction d)

theorem commutes (x : cycles d) (v : V) :
    d (x.val v) = x.val (d v) := LinearMap.congr_fun (cycle x) v

theorem residual (x : cycles d) (v : V) :
    s.π (x.val (s.ι (s.π v))) + s.π (x.val (s.h (d v))) = s.π (x.val v) := by
  have he := congrArg (fun z => s.π (x.val z)) (s.homotopy v)
  simpa only [map_add, ← commutes x, s.kills, zero_add] using he

def evaluate : cycles d →+* End K (Homology d) where
  toFun x := s.π.comp (x.val.comp s.ι)
  map_one' := LinearMap.ext s.retract
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' x y := by
    apply LinearMap.ext
    intro a
    have h := s.residual x (y.val (s.ι a))
    simp only [commutes y, s.closed, map_zero, add_zero] at h
    exact h.symm

theorem on_cycles (x : cycles d) (v : LinearMap.ker d) :
    s.evaluate x ((boundaries d).mkQ v) =
      (boundaries d).mkQ ⟨x.val v.val, by
        change d (x.val v.val) = 0
        rw [commutes x, show d v.val = 0 from v.property, map_zero]⟩ := by
  rw [← s.descends v, ← s.descends]
  have h := s.residual x v.val
  rw [show d v.val = 0 from v.property, map_zero, map_zero, map_zero, add_zero] at h
  exact h

theorem onto_eval : Function.Surjective s.evaluate := by
  intro f
  let u := s.ι.comp (f.comp s.π)
  have hu : u ∈ cycles d := by
    change d * u = u * d
    apply LinearMap.ext
    intro z
    change d (s.ι (f (s.π z))) = s.ι (f (s.π (d z)))
    rw [s.closed, s.kills, map_zero, map_zero]
  refine ⟨⟨u, hu⟩, ?_⟩
  apply LinearMap.ext
  intro a
  change s.π (s.ι (f (s.π (s.ι a)))) = f a
  rw [s.retract, s.retract]

theorem ker_eval : nulls d = s.evaluate.ker := by
  ext x
  constructor
  · rintro ⟨g, hg⟩
    change s.π.comp (x.val.comp s.ι) = 0
    apply LinearMap.ext
    intro a
    rw [← hg]
    change s.π (d (g (s.ι a)) + g (d (s.ι a))) = 0
    rw [s.closed, map_zero, add_zero, s.kills]
  · intro hx
    change s.evaluate x = 0 at hx
    let g := s.h.comp x.val + s.ι.comp (s.π.comp (x.val.comp s.h))
    refine ⟨g, ?_⟩
    apply LinearMap.ext
    intro v
    have h := s.residual x v
    have hx' : s.π (x.val (s.ι (s.π v))) = 0 := LinearMap.congr_fun hx (s.π v)
    rw [hx', zero_add] at h
    change d (s.h (x.val v) + s.ι (s.π (x.val (s.h v)))) +
      (s.h (x.val (d v)) + s.ι (s.π (x.val (s.h (d v))))) = x.val v
    rw [map_add, s.closed, add_zero, h, ← commutes x, ← add_assoc, add_comm]
    exact s.homotopy _

def evaluation : Homotopy d ≃+* End K (Homology d) :=
  (Ideal.quotEquivOfEq s.ker_eval).trans (RingHom.quotientKerEquivOfSurjective s.onto_eval)

theorem canonical (x : cycles d) (t : Retraction d) :
    s.evaluate x = t.evaluate x := by
  apply LinearMap.ext
  intro a
  obtain ⟨v, rfl⟩ := (boundaries d).mkQ_surjective a
  rw [s.on_cycles, t.on_cycles]

end Retraction

def onHomotopyEquiv {R S : Type} [Ring R] [Ring S] {r : R} {s : S}
    (f : R ≃+* S) (hf : f r = s) : Homotopy r ≃+* Homotopy s :=
  RingEquiv.ofRingHom (onHomotopy f.toRingHom hf)
    (onHomotopy f.symm.toRingHom ((f.symm_apply_eq).mpr hf.symm)) (by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (Ideal.Quotient.mk _) (show onCycles f.toRingHom hf
        (onCycles f.symm.toRingHom ((f.symm_apply_eq).mpr hf.symm) x) = x from
          Subtype.ext (f.apply_symm_apply x.val))) (by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (Ideal.Quotient.mk _) (show onCycles f.symm.toRingHom
        ((f.symm_apply_eq).mpr hf.symm) (onCycles f.toRingHom hf x) = x from
          Subtype.ext (f.symm_apply_apply x.val)))

end Differential

end LieVertices

end
end CommutingLifts
