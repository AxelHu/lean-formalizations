import TSOrientation

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ThinSums

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Finset Function
variable {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ} {u : E}

def normalDual (D : V [⋀^Option ι]→ₗ[ℝ] ℝ) (b : ι → V) : V →ₗ[ℝ] ℝ where
  toFun v := D (update (appendCol b 0) none v)
  map_add' v w := D.map_update_add _ _ v w
  map_smul' a v := D.map_update_smul _ _ a v

omit [Fintype ι] in
lemma normalDual_eq (D : V [⋀^Option ι]→ₗ[ℝ] ℝ) (b : ι → V) (v : V) :
    normalDual D b v = D (appendCol b v) := by
  change D (update (appendCol b 0) none v) = _
  congr 1
  funext i
  cases i <;> simp [appendCol, Option.casesOn']

variable [FiniteDimensional ℝ V]

/-- Starting with independent normalized choices alone, construct an
    orientation and the corresponding normals. The infimum is given by
    one common orthogonal direction. No attainment hypothesis is used. -/
theorem calibrated_normal (h : FullColumns A σ) (hu : σ u = 1)
    (hd : Module.finrank ℝ V = Fintype.card ι + 1) :
    ∃ (D : V [⋀^Option ι]→ₗ[ℝ] ℝ) (w : V) (N : (ι → E) → V) (z : V),
      D ≠ 0 ∧
      (∀ p v, ⟪N p,v⟫ = D (appendCol (fun j => A j (p j)) v)) ∧
      (∀ p, (∀ i, σ (p i) = 1) → ⟪N p,w⟫ = 1) ∧
      z ≠ 0 ∧ z ∈ closure (N '' {p | ∀ i, σ (p i) = 1}) ∧
      (∀ p, (∀ i, σ (p i) = 1) → ⟪z,N p⟫ = ‖z‖^2) ∧
      IsGLB (norm '' (N '' {p | ∀ i, σ (p i) = 1})) ‖z‖ := by
  obtain ⟨w, D, hD⟩ := normalized_form h hu hd
  have hne : D ≠ 0 := by
    intro h0
    have hz := hD (fun _ => u) (fun _ => hu)
    rw [h0] at hz
    exact zero_ne_one hz
  have hex (p : ι → E) : ∃ n : V, ∀ v, ⟪n,v⟫ = D (appendCol (fun j => A j (p j)) v) := by
    obtain ⟨n, hn⟩ := represent (normalDual D (fun j => A j (p j)))
    exact ⟨n, fun v => (hn v).trans (normalDual_eq D _ v)⟩
  choose N hN using hex
  have hw (p : ι → E) (hp : ∀ i, σ (p i) = 1) : ⟪N p,w⟫ = 1 :=
    (hN p w).trans (hD p hp)
  have hn (p : ι → E) (_hp : ∀ i, σ (p i) = 1) (i : ι) : ⟪N p,A i (p i)⟫ = 0 := by
    rw [hN]
    apply D.map_eq_zero_of_eq _ (i := none) (j := some i) rfl (by simp)
  have hL (p : ι → E) (hp : ∀ i, σ (p i) = 1) : innerₗ V w (N p) = 1 := by
    change ⟪w,N p⟫ = 1
    rw [real_inner_comm, hw p hp]
  obtain ⟨z, hz, hc, hdot, hinf⟩ := codimension_one hu h hd (innerₗ V w) N hL hn
  exact ⟨D, w, N, z, hne, hN, hw, hz, hc, fun p hp => hdot _ ⟨p,hp,rfl⟩, hinf⟩

end ThinSums
