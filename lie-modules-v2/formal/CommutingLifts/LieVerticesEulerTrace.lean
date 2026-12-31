module
public import CommutingLifts.LieVerticesMarksRows
public import Mathlib.LinearAlgebra.Trace

/-!
# The supertrace computation on a contracted total complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

variable {A : Type} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    {d : End K A} (r : Retraction d)

theorem contract (f : End K A) (h : d*f + f*d = 0) :
    LinearMap.trace K A f = LinearMap.trace K (Homology d) (r.π.comp (f.comp r.ι)) := by
  have hs : r.ι.comp r.π + (d*r.h + r.h*d) = (1 : End K A) := by
    apply LinearMap.ext
    exact r.homotopy
  have hz : LinearMap.trace K A (f*(d*r.h + r.h*d)) = 0 := by
    have hf := eq_neg_of_add_eq_zero_right h
    rw [mul_add,← mul_assoc,← mul_assoc,hf,neg_mul,map_add,map_neg,
      LinearMap.trace_mul_comm K (f*r.h) d,← mul_assoc,neg_add_cancel]
  calc
    _ = LinearMap.trace K A (f*(r.ι.comp r.π + (d*r.h + r.h*d))) := by rw [hs,mul_one]
    _ = LinearMap.trace K A ((f.comp r.ι).comp r.π) := by rw [mul_add,map_add,hz,add_zero]; rfl
    _ = _ := LinearMap.trace_comp_comm' r.π (f.comp r.ι)

end Euler

end LieVertices

end
end CommutingLifts
