module

public import CommutingLifts.LieVerticesPolytabloidAlternator

/-!
# Orbit columns in the Specht submodule
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

def specht : Submodule (GroupRing K n) (t.Space K) :=
  Submodule.span (GroupRing K n) {t.poly K}

def seed : t.specht K :=
  ⟨t.poly K, Submodule.subset_span (Set.mem_singleton _)⟩

def orbit (g : Sn n) : t.specht K := monomial K g • t.seed K

/-- Relabelling the filling by `g` sends each column permutation `c`
to `g c g⁻¹` and its tabloid to the coset `g c R`. -/
theorem orbit_eq (g : Sn n) :
    (t.orbit K g).val =
      ∑ c : t.colGroup, eps K c.val • t.delta K (t.tab (g * c.val)) := by
  change monomial K g • t.poly K = _
  rw [t.poly_eq, smul_sum]
  exact sum_congr rfl fun c _ => by rw [smul_comm, t.smul_delta, t.smul_tab]

theorem orbit_entry (g : Sn n) (a : t.Tabloid) :
    t.coords K (t.orbit K g).val a =
      ∑ c : t.colGroup, if a = t.tab (g * c.val) then eps K c.val else 0 := by
  rw [t.orbit_eq, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [map_smul, Pi.smul_apply, t.coords_delta, Pi.single_apply]
  simp [mul_ite]

/-- Use every filling, or any subfamily spanning the same space. -/
def Full {I : Type} (f : I → Sn n) : Prop :=
  Submodule.span K (Set.range (fun i => t.orbit K (f i))) = ⊤

theorem full_all : t.Full K id := by
  let A := Submodule.span K (Set.range (t.orbit K))
  change A = ⊤
  apply top_unique
  intro x _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  have he : a • t.seed K = x := Subtype.ext ha
  rw [← he]
  clear he ha
  induction a using MonoidAlgebra.induction_on with
  | of g => exact Submodule.subset_span (Set.mem_range_self (f := t.orbit K) g)
  | add a b ha hb =>
    rw [add_smul]
    exact A.add_mem ha hb
  | smul r a ha =>
    rw [smul_assoc]
    exact A.smul_mem r ha

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
