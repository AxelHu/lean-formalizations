module
public import CommutingLifts.LieVerticesEulerFixed
public import CommutingLifts.LieVerticesMarksLaw
public import CommutingLifts.LieVerticesSmithReduced

/-!
# The rational Lie trace as a signed sum on actual fixed partition flags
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

open Flags Flags.Partition Flags.Symmetry Dynkin
open scoped Flags.Partition

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (g : Sn n)

def character (g : Sn n) :=
  LinearMap.trace ℚ (lie ℚ n) (act ℚ (Sn n) (lie ℚ n) g)

def alt (P : Subgroup (Sn n)) :=
  ∑ i : fixedPoints P (Full (Setoid (Letter n))), (-1 : ℚ) ^ (-rank i.val)

omit [Fact p.Prime] in
theorem character_formula (hn : 1 ≤ n) :
    (-1 : ℚ)^(-((n : ℤ)-1)) * (Path.twist ℚ g * character g) =
      alt (Subgroup.zpowers g) := by
  let := Counting.letter_nonempty hn
  let a := up (Sn n) (Setoid (Letter n)) ℚ
  obtain ⟨u,hu,_⟩ := rooted_basis (Classical.arbitrary (Letter n))
  rw [Small.letter_card] at hu
  have hh : Concentrated a.w a.d (-((n : ℤ)-1)) :=
    (u.matching ℚ hu).concentrated (homogeneous ℚ) (square ℚ _ _)
  refine Eq.trans ?_ (euler_trace a hh g)
  have he : (Path.dynkin ℚ hn).conj (a.rep g) = Path.twist ℚ g •
      act ℚ (Sn n) (lie ℚ n) g := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (Path.dynkin ℚ hn).surjective v
    change Path.dynkin ℚ hn (a.rep g ((Path.dynkin ℚ hn).symm _)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact Path.twist_action ℚ hn g x
  have ht := LinearMap.trace_conj' (a.rep g) (Path.dynkin ℚ hn)
  have hx := (congrArg (LinearMap.trace ℚ (lie ℚ n)) he.symm).trans ht
  rw [map_smul,smul_eq_mul] at hx
  exact congrArg (fun z : ℚ => (-1 : ℚ)^(-((n : ℤ)-1)) * z) hx

end Euler

end LieVertices

end
end CommutingLifts
