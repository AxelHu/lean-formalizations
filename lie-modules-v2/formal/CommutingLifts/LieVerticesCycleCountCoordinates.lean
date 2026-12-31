module

public import CommutingLifts.LieVerticesCycleCountVector

/-!
# Reading primitive eigenvectors at orbit representatives
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset Dynkin Higher MulAction
open scoped Classical

variable {n : ℕ} {X : Type} [MulAction (Sn n) X]
local notation "Cyc" => cycle n n
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {τ : Representation R (Sn n) M} (b : Monomial τ X)
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]
    {ρ : Representation K (Sn n) N} (bK : Monomial ρ X) {ξ : K}
variable [Fintype X]

theorem eigen_power {v : N} (hv : v ∈ End.eigenspace (ρ Cyc) ξ) (i : ℕ) :
    ρ (Cyc^i) v = ξ^i • v := by
  induction i with
  | zero => rw [pow_zero,pow_zero,map_one,one_apply_eq_self,one_smul]
  | succ i ih =>
    rw [pow_succ,map_mul,mul_apply_eq_comp,End.mem_eigenspace_iff.mp hv,map_smul,ih,
      pow_succ',mul_smul]

theorem transport {v : N} (hv : v ∈ End.eigenspace (ρ Cyc) ξ) (x : X) (i : ℕ) :
    ξ^i * bK.basis.equivFun v (Cyc^i • x) =
      (bK.c (Cyc^i) x : K) * bK.basis.equivFun v x := by
  rw [← bK.coordinate,eigen_power hv,map_smul,Pi.smul_apply,smul_eq_mul]

theorem vanishes {v : N} (hv : v ∈ End.eigenspace (ρ Cyc) ξ) (o : Orbit n X)
    (h : (weight bK o : K) ≠ ξ^len o) : bK.basis.equivFun v o.out = 0 := by
  have he := transport bK hv o.out (len o)
  rw [returns] at he
  by_contra hn
  exact h (mul_right_cancel₀ hn he.symm)

variable [Algebra R K]

def read (b : Monomial τ X) (bK : Monomial ρ X) (ξ : K) :
    End.eigenspace (ρ Cyc) ξ →ₗ[K] (Good b ξ → K) where
  toFun y o := bK.basis.equivFun y.val o.val.out
  map_add' u v := by ext o; simp
  map_smul' a u := by ext o; simp

theorem read_injective (hξ : ξ ≠ 0)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    Function.Injective (read b bK ξ) := by
  intro y z h
  apply Subtype.ext
  apply bK.basis.equivFun.injective
  funext x
  have he (o : Orbit n X) : bK.basis.equivFun y.val o.out = bK.basis.equivFun z.val o.out := by
    by_cases ha : Admissible b ξ o
    · exact congrFun h ⟨o,ha⟩
    have hn := mt (admissible_change b bK hc o).mpr ha
    rw [vanishes bK y.property o hn,vanishes bK z.property o hn]
  obtain ⟨i,hi⟩ := from_out (n := n) x
  have hy := transport bK y.property (orbitOf n x).out i
  have hz := transport bK z.property (orbitOf n x).out i
  rw [hi,he] at hy
  rw [hi] at hz
  exact mul_left_cancel₀ (pow_ne_zero _ hξ) (hy.trans hz.symm)

end
end CommutingLifts.LieVertices.CycleCount
