module
public import CommutingLifts.LieVerticesRelativeCoboundary
public import CommutingLifts.LieVerticesAffineSource

/-!
# Embedding the top cycles into the author's actual chain homology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D] [Nontrivial D]

open Flags


open FlagAction Differential Matrix

namespace FlagView

variable (d : FlagView E Y D) [Fintype P] [Fintype D] {K : Type} [Field K]

abbrev differential (D K : Type) [Lattice D] [BoundedOrder D] [Fintype D] [Field K] :=
  lin (Symmetry.mat D K)ᵀ

omit [Nontrivial D] in
theorem closed (f : St K E Y) : differential D K (d.write K f) = 0 := by
  funext t
  exact d.boundary f t

def cycleMap (K : Type) [Field K] : St K E Y →ₗ[K] LinearMap.ker (differential D K) :=
  (d.write K).codRestrict _ d.closed

def toClass (K : Type) [Field K] : St K E Y →ₗ[K] Homology (differential D K) :=
  (boundaries _).mkQ.comp (d.cycleMap K)

omit [Nontrivial D] [Fintype P] in
theorem no_predecessor {r : D → ℕ} (hr : StrictMono r) {t : Full D}
    (ht : t.val.card = r ⊤ + 1) (w : Full D → K) : differential D K w t = 0 := by
  change (∑ s : Full D, Flags.incidence K s.val t.val * w s) = 0
  apply sum_eq_zero
  intro s _
  have he : Flags.incidence K s.val t.val = 0 := by
    by_contra hn
    have := ((incidence_ne K).mp hn).card
    have := Ranked.length_bound hr s
    omega
  rw [he,zero_mul]

theorem class_injective (K : Type) [Field K] {r : D → ℕ} (hr : StrictMono r)
    (he : dim Y + r ⊤ = dim E + 1) : Function.Injective (d.toClass K) := by
  rw [← LinearMap.ker_eq_bot,eq_bot_iff]
  intro f hf
  change (boundaries _).mkQ (d.cycleMap K f) = 0 at hf
  obtain ⟨w,hw⟩ := (Retraction.kernel_mk _).mp hf
  change differential D K w = d.write K f at hw
  apply d.write_injective K
  rw [map_zero]
  funext t
  by_contra hn
  obtain ⟨a,ha,ht⟩ := d.write_support hn
  have hl : t.val.card = r ⊤ + 1 := by
    rw [← ht,d.pack_card ha]
    have := ha.length
    omega
  exact hn ((congrFun hw.symm t).trans (no_predecessor hr hl w))

end FlagView

end
end CommutingLifts.LieVertices.Relative
