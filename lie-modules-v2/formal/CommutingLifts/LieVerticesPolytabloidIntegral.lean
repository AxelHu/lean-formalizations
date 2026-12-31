module

public import CommutingLifts.LieVerticesPolytabloidRelabel

/-!
# Integral signed columns and the ordered Dynkin product
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Matrix
open scoped Classical

namespace Tableau

variable {n : ℕ} (t : Tableau n) {I : Type}

/-- Integer coefficients before specializing to the desired characteristic. -/
def integralB (f : I → Sn n) : Matrix t.Tabloid I ℤ :=
  Matrix.of fun a i => ∑ c : t.colGroup,
    if a = t.tab (f i * c.val) then (Equiv.Perm.sign c.val : ℤ) else 0

def permMatrix (g : Sn n) : Matrix t.Tabloid t.Tabloid ℤ :=
  Matrix.of fun a b => if a = g • b then 1 else 0

/-- Append each successive factor on the right, starting at the two-cycle. -/
def integralAux : ℕ → Matrix t.Tabloid t.Tabloid ℤ
  | 0 => 1
  | m + 1 => integralAux m * (1 - t.permMatrix (cycle n (m+2)))

def integralW := t.integralAux (n-1)

variable (K : Type) [Field K]

theorem reduce_B (f : I → Sn n) :
    (t.integralB f).map (Int.castRingHom K) = t.B K f := by
  ext a i
  simp only [Matrix.map_apply, integralB, Matrix.of_apply, t.B_apply, eps,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem reduce_perm (g : Sn n) :
    (Int.castRingHom K).mapMatrix (t.permMatrix g) =
      actionMatrix (t.coords K) (GroupRing K n) (monomial K g) := by
  ext a b
  change ((if a = g • b then 1 else 0 : ℤ) : K) =
    t.coords K (monomial K g • t.delta K b) a
  rw [t.smul_delta, t.coords_delta, Pi.single_apply, Int.cast_ite, Int.cast_zero, Int.cast_one]

theorem reduce_aux (m : ℕ) :
    (Int.castRingHom K).mapMatrix (t.integralAux m) =
      actionMatrix (t.coords K) (GroupRing K n) (omegaAux K n m) := by
  induction m with
  | zero => rw [integralAux, omegaAux, map_one, map_one]
  | succ m ih =>
    rw [integralAux, omegaAux, map_mul, map_sub, map_one, ih, t.reduce_perm,
      map_mul, map_sub, map_one]

theorem reduce_W : (t.integralW).map (Int.castRingHom K) = t.W K :=
  t.reduce_aux K (n-1)

theorem reduce_gram (f : I → Sn n) :
    ((t.integralB f)ᵀ * t.integralB f).map (Int.castRingHom K) =
      (t.B K f)ᵀ * t.B K f := by
  rw [Matrix.map_mul, Matrix.transpose_map, t.reduce_B]

theorem reduce_paired (f : I → Sn n) :
    ((t.integralB f)ᵀ * t.integralW * t.integralB f).map (Int.castRingHom K) =
      (t.B K f)ᵀ * t.W K * t.B K f := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, t.reduce_B, t.reduce_W]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
