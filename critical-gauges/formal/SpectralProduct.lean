import SpectralDetect
import AffineSetup

/-! The chronological cocycle on alternating forms is exactly
the pullback by the forward product in the point and flag costs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : I → E →L[ℝ] E} {k d : ℕ}

def prefixMap (T : I → E →L[ℝ] E) (s : ℕ → I) (n : ℕ) := slopes T n (fun i => s i)

def exterior (T : I → E →L[ℝ] E) (k : ℕ) (i : I) := pull k (T i)

omit [FiniteDimensional ℝ E] in
theorem prefix_injective (inj : ∀ i, Function.Injective (T i)) (s : ℕ → I) (n : ℕ) :
    Function.Injective (prefixMap T s n) := slopes_inj T inj _ _

omit [FiniteDimensional ℝ E] in
theorem prefix_zero (T : I → E →L[ℝ] E) (s : ℕ → I) : prefixMap T s 0 = 1 := by
  simp [prefixMap,slopes,FlagRecovery.Barrier.Passage.cylinder]

omit [FiniteDimensional ℝ E] in
theorem prefix_succ (T : I → E →L[ℝ] E) (s : ℕ → I) (n : ℕ) :
    prefixMap T s (n+1) = prefixMap T s n * T (s n) := by
  simp only [prefixMap,slopes,List.ofFn_succ',List.concat_eq_append,Fin.val_castSucc,Fin.val_last]
  exact cylinder_snoc _ _ _

omit [FiniteDimensional ℝ E] in
theorem prefix_pull (T : I → E →L[ℝ] E) (k : ℕ) (s : ℕ → I) (n : ℕ) :
    prefixOp (exterior T k) s n = pull k (prefixMap T s n) := by
  induction n with
  | zero => rw [prefix_zero,pull_one,prefixOp,block_zero]
  | succ n ih =>
    rw [prefix_succ,pull_mul,← ih,prefixOp,block_succ,zero_add]
    rfl

theorem positive_volume {B : E →L[ℝ] E} (inj : Function.Injective B) (hk : k ≤ finrank ℝ E) :
    0 < ‖pull k B‖ := by
  rw [euclidean_volume inj hk]
  have pos := B.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp inj
  exact Finset.prod_pos fun _ hj => pos _ ((Finset.mem_range.mp hj).trans_le hk)

theorem scalar_pull (rank : finrank ℝ E = d) (B : E →L[ℝ] E) :
    pull d B = B.det • (1 : Form E d →L[ℝ] Form E d) := by
  let e := finBasisOfFinrankEq ℝ E rank
  ext ω v
  change ω.toAlternatingMap (B.toLinearMap ∘ v) =
    LinearMap.det B.toLinearMap * ω.toAlternatingMap v
  rw [ω.toAlternatingMap.eq_smul_basis_det e, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
    e.det_comp,smul_eq_mul,smul_eq_mul]
  ring

theorem scalar_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    (t : ℝ) : ‖t • (1 : X →L[ℝ] X)‖ = |t| := by
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs]

theorem determinant_volume (rank : finrank ℝ E = d) (B : E →L[ℝ] E) :
    ‖pull d B‖ = |B.det| := by
  haveI : Nontrivial (Form E d) := form_nontrivial rank.ge
  rw [scalar_pull rank]
  exact scalar_norm _

theorem determinant_positive {B : E →L[ℝ] E} (inj : Function.Injective B) : 0 < |B.det| := by
  rw [← determinant_volume rfl]
  exact positive_volume inj le_rfl

end Critical.Selected.Spectral
end
