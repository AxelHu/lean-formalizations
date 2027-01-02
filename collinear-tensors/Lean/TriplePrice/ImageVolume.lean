module
public import TriplePrice.SlopeLabels
public import TriplePrice.PivotRank

@[expose] public section
noncomputable section
namespace TriplePrice.Flags

open Module Submodule Finset
variable {K X W Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K W] [FiniteDimensional K Y]


/- Rank-nullity for the restriction of a map to a subspace, in the real
normalization used in the slope calculation. -/
omit [FiniteDimensional K W] in
theorem size_map_ker (p : X →ₗ[K] W) (A : Submodule K X) :
    size (A.map p) + size (A ⊓ LinearMap.ker p) = size A := by
  unfold size
  exact_mod_cast TriplePrice.rank_split A p

omit [FiniteDimensional K W] in
theorem size_preimage (p : X →ₗ[K] W) (hp : Function.Surjective p) (A : Submodule K W) :
    size (A.comap p) = size A + size (LinearMap.ker p) := by
  have h := size_map_ker p (A.comap p)
  have hle : LinearMap.ker p ≤ A.comap p := by
    intro x hx
    rw [mem_comap, LinearMap.mem_ker.mp hx]
    exact A.zero_mem
  rw [map_comap_eq_of_surjective hp, inf_eq_right.mpr hle] at h
  exact h.symm

omit [FiniteDimensional K Y] [FiniteDimensional K W] in
theorem size_embedding (i : W →ₗ[K] Y) (hi : Function.Injective i) (A : Submodule K W) :
    size (A.map i) = size A := by
  have h := LinearMap.finrank_range_of_inj (f := i.comp A.subtype)
    (hi.comp A.subtype_injective)
  rw [LinearMap.range_comp, range_subtype] at h
  unfold size
  exact congrArg Nat.cast h

namespace Degree

/-- Quotient metric. On a subspace of the quotient take the difference
between the degrees of its full preimage and of the common kernel. -/
def quotient (D : Degree K X) (p : X →ₗ[K] W) (A : Submodule K W) :=
  D.value (A.comap p) - D.value (LinearMap.ker p)

def induced (D : Degree K Y) (i : W →ₗ[K] Y) (A : Submodule K W) :=
  D.value (A.map i)

/- A stronger source test. Every subspace of the image step is allowed
as the part to discard, with no condition involving the other flag. -/
omit [FiniteDimensional K W] in
theorem quotient_cut (D : Degree K X) (p : X →ₗ[K] W) (hp : Function.Surjective p)
    (u : ℝ) (A : Submodule K W) (ha : A ≤ (D.step u).map p) :
    u * (size ((D.step u).map p) - size A) ≤
      D.quotient p ((D.step u).map p) - D.quotient p A := by
  let P := D.step u
  let Q := A.comap p
  have hj : P ⊔ Q = (P.map p).comap p := by
    apply le_antisymm
    · refine sup_le ?_ (comap_mono ha)
      rw [comap_map_eq]
      exact le_sup_left
    rw [comap_map_eq]
    exact sup_le_sup_left (by
      intro x hx
      change p x ∈ A
      rw [LinearMap.mem_ker.mp hx]
      exact A.zero_mem) _
  have hs := D.supermod u P Q
  rw [hj] at hs
  have ho : D.score u (P ⊓ Q) ≤ D.score u P := D.optimal u _
  have h : D.score u Q ≤ D.score u ((P.map p).comap p) := by linarith only [hs, ho]
  unfold score Q at h
  rw [size_preimage p hp, size_preimage p hp] at h
  unfold quotient
  change u * (size (P.map p) - size A) ≤ _ - _
  unfold P at h ⊢
  linarith only [h]

omit [FiniteDimensional K W] in
/-- A dual target test. The subspace retained can be any enlargement of
the strict intersection step. -/
theorem induced_cut (D : Degree K Y) (i : W →ₗ[K] Y) (hi : Function.Injective i)
    (u : ℝ) (A : Submodule K W) (ha : (D.above u).comap i ≤ A) :
    D.induced i A - D.induced i ((D.above u).comap i) ≤
      u * (size A - size ((D.above u).comap i)) := by
  let P := D.above u
  let Q := A.map i
  have hj : P ⊓ Q = (P.comap i).map i := by
    rw [map_comap_eq, inf_comm (LinearMap.range i)]
    exact le_antisymm (inf_le_inf_left _ (show Q ≤ LinearMap.range i from by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩))
      (le_inf inf_le_left (by
        rw [inf_comm, ← map_comap_eq]
        exact map_mono ha))
  have hs := D.supermod u P Q
  rw [hj] at hs
  have ho : D.score u (P ⊔ Q) ≤ D.score u P := D.above_wins u _
  have h : D.score u Q ≤ D.score u ((P.comap i).map i) := by linarith only [hs, ho]
  unfold score Q at h
  rw [size_embedding i hi, size_embedding i hi] at h
  unfold induced
  unfold P at h
  linarith only [h]

end Degree
end TriplePrice.Flags
