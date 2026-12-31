module

public import CommutingLifts.LieVerticesCycleCountCoordinates
public import CommutingLifts.LieVerticesKlyRank

/-!
# The Dynkin rank is the number of admissible orbits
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
variable [Fintype X] [Algebra R K]

theorem read_surjective (hn : 1 ≤ n) (hξ : ξ ≠ 0)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    Function.Surjective (read b bK ξ) := by
  let v (o : Good b ξ) : End.eigenspace (ρ Cyc) ξ :=
    ⟨vector bK ξ o.val,vector_eigen bK hξ o.val ((admissible_change b bK hc o.val).mp o.property)⟩
  intro f
  refine ⟨∑ o, f o • v o,?_⟩
  funext o
  rw [map_sum,Finset.sum_apply,sum_eq_single_of_mem o (mem_univ _)]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change f o * bK.basis.equivFun (vector bK ξ o.val) o.val.out = f o
    rw [vector_own bK hn,mul_one]
  intro t _ h
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  change f t * bK.basis.equivFun (vector bK ξ t.val) o.val.out = 0
  rw [vector_other bK ξ _ (by rw [orbit_out]; exact fun e => h (Subtype.ext e.symm)),mul_zero]

/-- Evaluation at one coordinate per orbit is invertible. Its inverse
is constructed using one geometric sum for each admissible orbit. -/
def eigencoords (hn : 1 ≤ n) (hξ : ξ ≠ 0)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    End.eigenspace (ρ Cyc) ξ ≃ₗ[K] (Good b ξ → K) :=
  LinearEquiv.ofBijective (read b bK ξ)
    ⟨read_injective b bK hξ hc,read_surjective b bK hn hξ hc⟩

theorem eigenspace_count (hn : 1 ≤ n) (hξ : ξ ≠ 0)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    finrank K (End.eigenspace (ρ Cyc) ξ) = count b ξ :=
  (eigencoords b bK hn hξ hc).finrank_eq.trans (Module.finrank_pi K)

variable [CharZero K]

def imageEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    (ρ.asAlgebraHom (omegaElement K n)).range ≃ₗ[K] (Good b ξ → K) :=
  (Kly.cyclicEquiv ρ hn hξ).trans (eigencoords b bK hn (hξ.ne_zero (by omega)) hc)

theorem rank_formula (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (hc : ∀ g x, algebraMap R K (b.c g x : R) = (bK.c g x : K)) :
    finrank K (ρ.asAlgebraHom (Smith.element K n)).range = count b ξ := by
  rw [Kly.smith_rank ρ hn hξ,eigenspace_count b bK hn (hξ.ne_zero (by omega)) hc]

theorem field_rank (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    finrank K (ρ.asAlgebraHom (Smith.element K n)).range = count bK ξ :=
  rank_formula bK bK hn hξ (fun _ _ => rfl)

end
end CommutingLifts.LieVertices.CycleCount
