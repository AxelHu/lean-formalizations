module
public import CommutingLifts.LieVerticesLadderFirst

/-!
# The full modular series with explicit one-step mark multiplicities, one term per conjugacy class.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Higher Higher.PrimeLine Dynkin Counting Flags.Partition Flags.Flat.Shift
namespace LieLattice

variable {n p : ℕ} [Fact p.Prime] {T : Subgroup (Sn n)} {I : Type} [Fintype I]
    {Q : I → Subgroup T} (h : ∀ i, Supported (Q i) (Letter n) p)

theorem field_series (K : Type) [Field K] [CharP K p] (D : Form h K) :
    Series.gen (Series.dim (Norms.sub (lieRep K n) T)) =
      ∑ i, Series.P p (height p (Q i)) := by
  have e := Series.restriction
    (Higher.Components.once (σ := fun i => (elementary (h i)).translation K) D)
    (a := fun i => height p (Q i))
    (fun i => (elementary (h i)).listed K) (s p) (generates p)
    (by rw [PrimeLine.card,CharP.cast_eq_zero K p])
  simpa only [PrimeLine.card,Nat.cast_one,one_mul] using e

omit [Fact p.Prime] in
include h in
theorem collect_series :
    ∑ i, Series.P p (height p (Q i)) =
    ∑ V ∈ classes p T (Letter n), (multiplicity Q V : Series.PS) * Series.P p (height p V) := by
  have step (V : Subgroup T) :
      (multiplicity Q V : Series.PS) * Series.P p (height p V) =
      ∑ i, if Conjugate (Q i) V then Series.P p (height p V) else 0 := by
    rw [Counting.multiplicity,Fintype.card_subtype,← sum_filter,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (fun V _ => step V), sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨V,⟨hv,hc⟩,unique⟩ := class_unique (h i)
  rw [sum_eq_single_of_mem V hv,ite_eq_left hc,hc.level]
  exact fun U hu hne => ite_eq_right (fun c => hne (unique U ⟨hu,c⟩))

def frequency (p n : ℕ) [Fact p.Prime] {T : Subgroup (Sn n)} (V : Subgroup T) :=
  (localSize p n (height p V) - (p-1) * (nextLevel p (Letter n) V).card *
    localSize p n (height p V + 1)) / Nat.card (Actual.Weyl V)

theorem modular (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) (ht : IsPGroup p T) :
    Series.gen (Series.dim (Norms.sub (lieRep K n) T)) =
      ∑ V ∈ classes p T (Letter n), (frequency p n V : Series.PS) * Series.P p (height p V) := by
  obtain ⟨J,fi,V,h,hc,⟨d⟩⟩ := field_parts K ht hn
  rw [field_series h K (fromPartition h K d),collect_series h]
  exact sum_congr rfl fun U hu => by rw [hc.quotient h (class_supported hu),frequency]

end LieLattice

end LieVertices

end
end CommutingLifts
