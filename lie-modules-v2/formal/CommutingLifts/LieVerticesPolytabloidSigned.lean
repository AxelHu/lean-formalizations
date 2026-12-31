module

public import CommutingLifts.LieVerticesPolytabloidSpace

/-!
# The signed column sum in the group algebra
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]

def eps (g : Sn n) : K := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

theorem eps_one : eps K (1 : Sn n) = 1 := by simp [eps]

theorem eps_mul (g h : Sn n) : eps K (g * h) = eps K g * eps K h := by
  simp [eps]

theorem eps_inv (g : Sn n) : eps K g⁻¹ = eps K g := by
  simp only [eps, Equiv.Perm.sign_inv]

theorem eps_sq (g : Sn n) : eps K g * eps K g = 1 := by
  calc
    _ = eps K g * eps K g⁻¹ := by rw [eps_inv]
    _ = 1 := by rw [← eps_mul, mul_inv_cancel, eps_one]

def alt : GroupRing K n := ∑ c : t.colGroup, eps K c.val • monomial K c.val

/-- The polytabloid of the given filling. -/
def poly : t.Space K := t.alt K • t.delta K (t.tab 1)

theorem alt_delta (a : t.Tabloid) :
    t.alt K • t.delta K a = ∑ c : t.colGroup, eps K c.val • t.delta K (c.val • a) := by
  unfold alt
  rw [sum_smul]
  exact sum_congr rfl fun c _ => by rw [smul_assoc, t.smul_delta]

theorem poly_eq :
    t.poly K = ∑ c : t.colGroup, eps K c.val • t.delta K (t.tab c.val) := by
  simp only [poly, t.alt_delta, t.smul_tab, mul_one]

theorem poly_base : t.coords K (t.poly K) (t.tab 1) = 1 := by
  rw [t.poly_eq, map_sum, Finset.sum_apply, sum_eq_single (1 : t.colGroup)]
  · simp only [Subgroup.coe_one, eps_one, one_smul, t.coords_delta, Pi.single_eq_same]
  · intro c _ hc
    have h : t.tab 1 ≠ t.tab c.val := fun he => hc (t.col_free he.symm)
    rw [map_smul, Pi.smul_apply, t.coords_delta, Pi.single_eq_of_ne h, smul_zero]
  · exact fun h => False.elim (h (mem_univ _))

theorem poly_ne_zero : t.poly K ≠ 0 := by
  intro h
  have e := t.poly_base K
  rw [h, map_zero, Pi.zero_apply] at e
  exact zero_ne_one e

variable {K}

/-- The coefficient of the base tabloid detects pairing with the polytabloid. -/
theorem alt_base (u : t.Space K) :
    t.coords K (t.alt K • u) (t.tab 1) = t.pair (t.poly K) u := by
  rw [pair, t.poly_eq, alt, sum_smul, map_sum, Finset.sum_apply, map_sum, sum_dotProduct]
  apply Fintype.sum_equiv (Equiv.inv t.colGroup)
  intro c
  simp only [smul_assoc, map_smul, Pi.smul_apply, t.coords_smul, t.smul_tab, mul_one,
    Equiv.inv_apply, Subgroup.coe_inv, eps_inv, smul_dotProduct, t.coords_delta,
    single_dotProduct, one_mul]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
