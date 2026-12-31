module

public import CommutingLifts.LieVerticesHigherRestriction

/-!
# The modular cohomology formula with the actual restriction multiplicities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries

variable {k G I A : Type} [Field k] [Group G] [AddCommGroup A] [Module k A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    {P : I → Subgroup G} {ρ : Rep k G A} {σ : ∀ i, Rep k (P i) (N i)}
    {m : I → ℕ} [Fintype I]
    (D : InducedCopies ρ σ m)

include D in
theorem sum_dims [∀ i, Finite (P i)] [∀ i, Module.Finite k (N i)] (n : ℕ) :
    dim ρ n = ∑ i, m i * dim (σ i) n := by
  let H := fun j : (i : I) × Fin (m i) => GroupH (σ j.1) n
  let (j : (i : I) × Fin (m i)) : Module.Finite k (H j) := finite (σ j.1) n
  rw [dim,(InducedCopies.iso D n).finrank_eq,Module.finrank_pi_fintype,
    Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change (∑ _ : Fin (m i), dim (σ i) n) = _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem read_sum (f : I → PS) (m : I → ℕ) (n : ℕ) :
    coeff n (∑ i, (m i : PS) * f i) = ∑ i, (m i : ℚ) * coeff n (f i) := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => coeff_natCast_mul

include D in
theorem allcohom {E : Type} [Group E] [Subsingleton E] {τ : Rep k E k}
    {p : ℕ} {a : I → ℕ} (t : ∀ i, Tower p 0 τ (σ i) (a i)) (hp : (p : k) = 0) :
    gen (dim ρ) = ∑ i, (m i : PS) * Series.P p (a i) := by
  let (i : I) : Finite (P i) := (t i).groupFinite
  let (i : I) : Module.Finite k (N i) := (t i).coeffFinite
  apply PowerSeries.ext
  intro n
  rw [read,sum_dims D,read_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← (t i).modular hp,read,Nat.cast_mul]

end Series

end
end CommutingLifts.LieVertices.Higher
