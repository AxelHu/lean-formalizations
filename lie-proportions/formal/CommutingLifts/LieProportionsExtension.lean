module
public import CommutingLifts.LieProportionsRadical

/-!
# One and the same cover after every extension of coefficients
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Split

open MonoidAlgebra

variable {K L G : Type} [Field K] [Field L] [Group G]

theorem change_coeff_nil (φ : K →+* L) {I : Ideal (MonoidAlgebra K G)}
    [I.IsTwoSided] (hnil : IsNilpotent I)
    {x : MonoidAlgebra K G} (hx : x ∈ I) (y : MonoidAlgebra L G) :
    IsNilpotent (y * mapRingHom G φ x) := by
  obtain ⟨N, hN⟩ := hnil
  let f := mapRingHom G φ
  let b := y * f x
  have step (k i : ℕ) (h : k+i = N) (z : MonoidAlgebra K G) (hz : z ∈ I^i) :
      b^k * f z = 0 := by
    induction k generalizing i z with
    | zero =>
      rw [Nat.zero_add] at h
      rw [h, hN] at hz
      rw [show z = 0 from hz, map_zero, mul_zero]
    | succ k ih =>
      have hz' : x*z ∈ I^(i+1) := by
        rw [Ideal.IsTwoSided.pow_succ]
        exact Ideal.mul_mem_mul hx hz
      have each (v : MonoidAlgebra L G) : b^k * (v * f (x*z)) = 0 := by
        induction v using MonoidAlgebra.induction_on with
        | of g =>
          have hfg : f (of K G g) = of L G g := by
            rw [of_apply, of_apply, mapRingHom_single, map_one]
          rw [← hfg, ← map_mul]
          exact ih (i+1) (by omega) _ ((I^(i+1)).mul_mem_left _ hz')
        | add u v hu hv => rw [add_mul, mul_add, hu, hv, add_zero]
        | smul r u hu => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu, smul_zero]
      rw [pow_succ, mul_assoc, show b = y * f x from rfl, mul_assoc y, ← map_mul]
      exact each y
  refine ⟨N, ?_⟩
  have h := step N 0 rfl 1 (by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  rwa [map_one, mul_one] at h

variable [Fintype G]

theorem cover_exists [Finite K] (a : MonoidAlgebra K G) :
    ∃ e, Cover a e := by
  let : Finite (MonoidAlgebra K G) :=
    Finite.of_injective (fun x : MonoidAlgebra K G => (⇑x.coeff : G → K))
      (fun _ _ h => coeff_injective (Finsupp.ext (congrFun h)))
  exact choose_cover a

theorem Cover.change {a e : MonoidAlgebra K G} (h : Cover a e) (φ : K →+* L) :
    Cover (mapRingHom G φ a) (mapRingHom G φ e) := by
  let : IsArtinianRing (MonoidAlgebra K G) := IsArtinianRing.of_finite K _
  constructor
  · obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h.mem
    exact Submodule.mem_span_singleton.mpr ⟨mapRingHom G φ b,
      (map_mul (mapRingHom G φ) b a).symm.trans (congrArg (mapRingHom G φ) hb)⟩
  · exact (map_mul (mapRingHom G φ) e e).symm.trans (congrArg (mapRingHom G φ) h.idem.eq)
  · rw [← map_mul, ← map_sub]
    exact radical_of_left_nil (change_coeff_nil φ
      (IsArtinianRing.isNilpotent_jacobson _) h.defect)

theorem Cover.nil {a e : MonoidAlgebra K G} (h : Cover a e)
    {f : MonoidAlgebra K G} (hf : f ∈ Submodule.span (MonoidAlgebra K G) {a}) :
    IsNilpotent (f - f*e) := by
  let : IsArtinianRing (MonoidAlgebra K G) := IsArtinianRing.of_finite K _
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hf
  change b*a = f at hb
  rw [← hb, mul_assoc, ← mul_sub]
  obtain ⟨N,hN⟩ := IsArtinianRing.isNilpotent_jacobson (MonoidAlgebra K G)
  have ht := Ideal.pow_mem_pow ((Ring.jacobson _).mul_mem_left b h.defect) N
  rw [hN] at ht
  exact ⟨N, ht⟩

/-- Uniform retraction. On vectors fixed by f, multiply first by e and then by b. -/
theorem Cover.recover {a e f : MonoidAlgebra K G} (h : Cover a e)
    (hm : f ∈ Submodule.span (MonoidAlgebra K G) {a}) (hf : IsIdempotentElem f) :
    ∃ b : MonoidAlgebra K G, f*e*b = f := by
  obtain ⟨b, hb⟩ := (h.nil hm).isUnit_one_sub.exists_right_inv
  have he : f * (1 - (f - f*e)) = f*e := by
    rw [mul_sub, mul_one, mul_sub, ← mul_assoc, hf.eq, sub_sub_cancel]
  exact ⟨b, by rw [← he, mul_assoc, hb, mul_one]⟩

end Split

end LieProportions

end
end CommutingLifts
