module
public import CommutingLifts.LieVerticesPositiveAffine

/-!
# Positive integral cohomology in coordinates on the source summands
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting Flags.Partition
variable {T : Subgroup (Sn n)} {I : Type} [Fintype I]
    {Q : I → Subgroup T} (h : ∀ i, Supported (Q i) (Letter n) p)

def by_source (hn : 1 ≤ n) (ht : IsPGroup p T) (D : Form h (Zp p)) (s : ℕ) :
    GroupH (Norms.sub (lieRep ℤ n) T) (s+1) ≃ₗ[ℤ]
      (Fin (∑ i, copies p (height p (Q i)) s) → ZMod p) := by
  let e := (positive_local hn ht s).trans ((Higher.Components.iso D (s+1)).restrictScalars ℤ)
  let d (i : I) := ((Higher.Shapiro.iso (s+1)
    ((Counting.elementary (h i)).translation (Zp p))).restrictScalars ℤ).trans
      (local_iso (Counting.elementary (h i)) s)
  exact e.trans ((LinearEquiv.piCongrRight d).trans
    (Higher.Powers.family ℤ (ZMod p) (fun i => copies p (height p (Q i)) s)))

omit [Fact p.Prime] in
include h in
theorem combine (u : ℕ → ℕ) :
    ∑ i, u (height p (Q i)) =
    ∑ V ∈ classes p T (Letter n), multiplicity Q V * u (height p V) := by
  have step (V : Subgroup T) :
      multiplicity Q V * u (height p V) =
      ∑ i, if Conjugate (Q i) V then u (height p V) else 0 := by
    rw [Counting.multiplicity,Fintype.card_subtype,← sum_filter,sum_const,smul_eq_mul]
  rw [sum_congr rfl (fun V _ => step V), sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨V,⟨hv,hc⟩,unique⟩ := class_unique (h i)
  rw [sum_eq_single_of_mem V hv,ite_eq_left hc,hc.level]
  exact fun U hu hne => ite_eq_right (fun c => hne (unique U ⟨hu,c⟩))

def tally (p n : ℕ) [Fact p.Prime] (T : Subgroup (Sn n)) (u : ℕ → ℕ) : ℕ :=
  ∑ V ∈ classes p T (Letter n), frequency p n V * u (height p V)

include h in
theorem aggregate (hc : Copies p (Letter n) Q (localSize p n)) (u : ℕ → ℕ) :
    ∑ i, u (height p (Q i)) = tally p n T u := by
  rw [combine h,tally]
  exact sum_congr rfl fun V hv => by rw [hc.quotient h (class_supported hv),frequency]

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
