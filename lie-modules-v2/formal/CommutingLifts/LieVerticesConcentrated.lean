module
public import CommutingLifts.LieVerticesTraceDual

/-!
# Concentrated filtered homology implies exactness of the negative part of both endomorphism complexes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Cancellation

section

variable {V K : Type} [Field K] [AddCommGroup V] [Module K V]
    {D F : End K V} {s : K} (hs : s*s = 1)
    (hc : ∀ v, D (F v) + s • F (D v) = 0)

include hs hc in
theorem switched (v : V) : F (D v) = (-s) • D (F v) := by
  have he := hc v
  rw [eq_neg_of_add_eq_zero_left he,neg_smul,smul_neg,neg_neg,smul_smul,hs,one_smul]

include hs hc in
theorem contract (a : Retraction D) (zero : ∀ v, D v = 0 → F v ∈ LinearMap.range D) :
    ∃ H : End K V, D*H + (-s) • (H*D) = F := by
  let H := a.h.comp F - s • (a.ι.comp (a.π.comp (F.comp a.h)))
  refine ⟨H,LinearMap.ext fun v => ?_⟩
  have hh : a.π (F (a.h (D v))) = a.π (F v) := by
    have hv := congrArg (fun z => a.π (F z)) (a.homotopy v)
    obtain ⟨u,hu⟩ := zero _ (a.closed (a.π v))
    simpa only [map_add,← hu,a.kills,switched hs hc,map_smul,smul_zero,zero_add] using hv
  change D (a.h (F v) - s • a.ι (a.π (F (a.h v)))) +
    (-s) • (a.h (F (D v)) - s • a.ι (a.π (F (a.h (D v))))) = F v
  rw [hh,map_sub,map_smul,a.closed,smul_zero,sub_zero,switched hs hc,map_smul,
    smul_sub,smul_smul,neg_mul_neg,hs,one_smul,smul_smul,neg_mul,hs,neg_smul,one_smul,
    sub_neg_eq_add,← add_assoc,add_comm]
  exact a.homotopy _

end

variable {X K : Type} [Fintype X] [DecidableEq X] [Field K]

local notation "M" => Matrix X X K
local notation "V" => X → K

def Below (w : X → ℤ) (k : ℤ) (v : X → K) := ∀ i, k < w i → v i = 0

/-- Each homology class has a representative through degree n, and
    cycles supported strictly below degree n are boundaries. -/
def Concentrated (w : X → ℤ) (d : M) (n : ℤ) :=
  (∀ v : V, Matrix.toLin' d v = 0 → ∃ u : V, Matrix.toLin' d u = 0 ∧ Below w n u ∧
    v-u ∈ LinearMap.range (Matrix.toLin' d)) ∧
  (∀ v : V, Matrix.toLin' d v = 0 → Below w (n-1) v → v ∈ LinearMap.range (Matrix.toLin' d))

theorem drops {w : X → ℤ} {n : ℤ} {x : M} {u : V} (hb : Bounded w (-1) x)
    (hu : Below w n u) : Below w (n-1) (Matrix.toLin' x u) := by
  intro i hi
  change ∑ j, x i j * u j = 0
  apply sum_eq_zero
  intro j _
  by_cases h : n < w j
  · rw [hu j h,mul_zero]
  · rw [hb i j (by omega),zero_mul]

theorem Concentrated.exact {w : X → ℤ} {n : ℤ} {d : M} (hc : Concentrated w d n)
    (sq : d*d = 0) : ExactBelow w d := by
  intro s hs x hb hx
  let E : M ≃ₐ[K] End K (X → K) := Matrix.toLinAlgEquiv'
  let D := E d
  let F := E x
  have hs' : D*D = 0 := by rw [show D = E d from rfl,← map_mul,sq,map_zero]
  have hF (v : V) : D (F v) + s • F (D v) = 0 := by
    have e := congrArg E hx
    rw [diff_eq,map_add,map_smul,map_mul,map_mul,map_zero] at e
    exact LinearMap.congr_fun e v
  have zero (v : V) (hv : D v = 0) : F v ∈ LinearMap.range D := by
    obtain ⟨u,hu,hle,z,hz⟩ := hc.1 v hv
    have hfu : D (F u) = 0 := by
      have he := hF u
      rw [show D u = 0 from hu,map_zero,smul_zero,add_zero] at he
      exact he
    have mf : F u ∈ LinearMap.range D := hc.2 _ hfu (drops hb hle)
    have md : F (v-u) ∈ LinearMap.range D := by
      rw [← show D z = v-u from hz,switched hs hF]
      exact Submodule.smul_mem _ _ ⟨_,rfl⟩
    rw [map_sub] at md
    exact (sub_add_cancel (F v) (F u)) ▸ (LinearMap.range D).add_mem md mf
  obtain ⟨a⟩ := Retraction.exists_retraction hs'
  obtain ⟨H,hH⟩ := contract hs hF a zero
  refine ⟨E.symm H,E.injective ?_⟩
  rw [diff_eq,map_add,map_smul,map_mul,map_mul,E.apply_symm_apply]
  exact hH

end Cancellation

end LieVertices

end
end CommutingLifts
