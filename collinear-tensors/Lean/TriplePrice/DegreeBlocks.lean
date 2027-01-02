module
public import TriplePrice.ContentRoof
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


/-- Nonempty blocks indexed by length and total degree *before* applying
a real degree map. Different multiplicity laws giving the same total do
not label distinct blocks. The group may have arbitrary torsion. -/
structure Block (γ : A → Γ) where
  n : ℕ
  pos : 0 < n
  total : Γ
  supported : ∃ m : A → ℕ, ∑ a, m a = n ∧ ∑ a, m a • γ a = total

def empirical (n : ℕ) (m : A → ℕ) (a : A) := (n : ℝ)⁻¹ * m a

theorem empirical_law {n : ℕ} {m : A → ℕ} (hn : 0 < n) (h : ∑ a, m a = n) :
    empirical n m ∈ laws A := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl (a : A) : 0 ≤ empirical n m a :=
    mul_nonneg (inv_nonneg.mpr hp.le) (Nat.cast_nonneg _)
  have hs : ∑ a, empirical n m a = 1 := by
    simp only [empirical, ← mul_sum, ← Nat.cast_sum, h, inv_mul_cancel₀ hp.ne']
  refine ⟨⟨hl, fun a => ?_⟩,hs⟩
  exact (single_le_sum (f := empirical n m) (fun a _ => hl a) (mem_univ a)).trans_eq hs

variable {γ : A → Γ}

def average (δ : Γ →+ (J → ℝ)) (b : Block γ) (j : J) :=
  (b.n : ℝ)⁻¹ * δ b.total j

omit [Fintype J] in
theorem center_total (δ : Γ →+ (J → ℝ)) (b : Block γ) {m : A → ℕ}
    (hc : ∑ a, m a • γ a = b.total) :
    center (fun a => δ (γ a)) (empirical b.n m) = average δ b := by
  funext j
  unfold average center
  rw [← hc, map_sum, Finset.sum_apply, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, empirical, mul_assoc]

def from_counts (γ : A → Γ) (m : A → ℕ) (hm : 0 < ∑ a, m a) : Block γ :=
  ⟨∑ a, m a, hm, ∑ a, m a • γ a, m, rfl, rfl⟩

omit [Fintype J] in
theorem has_law (δ : Γ →+ (J → ℝ)) (b : Block γ) :
    (fibre (fun a => δ (γ a)) (average δ b)).Nonempty := by
  obtain ⟨m,hm,hc⟩ := b.supported
  exact ⟨_,empirical_law b.pos hm,center_total δ b hc⟩

/-- A local content witness respects the actual total, including torsion.
It need not be the witness used at another place. -/
def Witness (m : A → ℝ) (b : Block γ) (x : ℝ) :=
  ∃ r : A → ℕ, ∑ a, r a = b.n ∧ ∑ a, r a • γ a = b.total ∧
    x ≤ content m (empirical b.n r)

theorem content_upper (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hq : (fibre (fun a => δ (γ a)) μ).Nonempty) (m : A → ℝ)
    {ℓ : Block γ → ℝ} (h : ∀ b, Witness m b (ℓ b)) :
    Above (fun b => error (average δ b) μ) ℓ (roof (fun a => δ (γ a)) μ m) := by
  apply above_roof hq m (average δ)
  intro b
  obtain ⟨r,hr,he,hle⟩ := h b
  exact ⟨_,empirical_law b.pos hr,center_total δ b he,hle⟩

end TriplePrice.Mean
