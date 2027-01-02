import TSNormalFoot

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ThinSums

variable {ι E V : Type*} [Fintype ι]
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [FiniteDimensional ℝ V]

lemma normalized_normal_unique {b : ι → V} (hb : LinearIndependent ℝ b)
    (hd : Module.finrank ℝ V = Fintype.card ι + 1)
    (L : V →ₗ[ℝ] ℝ) {m n : V} (hm : L m = 1) (hn : L n = 1)
    (hm0 : ∀ i, ⟪m,b i⟫ = 0) (hn0 : ∀ i, ⟪n,b i⟫ = 0) : m = n := by
  obtain ⟨y, hy⟩ := represent L
  have hey (z : V) : ⟪z,y⟫ = L z := by rw [real_inner_comm, hy]
  have hspan : Submodule.span ℝ (Set.range b) ≤ (innerₗ V m).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hm0 i)
  have hnot : y ∉ Submodule.span ℝ (Set.range b) := by
    intro h
    have hzero : ⟪m,y⟫ = 0 := LinearMap.mem_ker.mp (hspan h)
    rw [hey, hm] at hzero
    exact one_ne_zero hzero
  have ht := (hb.option hnot).span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_option, hd])
  have hk : ⊤ ≤ (innerₗ V (m-n)).ker := by
    rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪m-n,i.casesOn' y b⟫ = 0
    rw [inner_sub_left]
    cases i with
    | none => exact sub_eq_zero.mpr ((hey m).trans (hm.trans (hn.symm.trans (hey n).symm)))
    | some i => exact sub_eq_zero.mpr ((hm0 i).trans (hn0 i).symm)
  have hh : ⟪m-n,m-n⟫ = 0 :=
    LinearMap.mem_ker.mp (hk (Submodule.mem_top (x := m-n)))
  rw [real_inner_self_eq_norm_sq] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

/-- The actual list of normals is parametrized by all normalized choices.
    Their orthogonality and common oriented normalization are the input
    from the determinant identity. The nearest normal need not be attained. -/
theorem codimension_one {A : ι → E →ₗ[ℝ] V} {σ : E →ₗ[ℝ] ℝ}
    {u : E} (hu : σ u = 1) (h : FullColumns A σ)
    (hd : Module.finrank ℝ V = Fintype.card ι + 1) (L : V →ₗ[ℝ] ℝ)
    (N : (ι → E) → V) (hL : ∀ p, (∀ i, σ (p i) = 1) → L (N p) = 1)
    (hN : ∀ p, (∀ i, σ (p i) = 1) → ∀ i, ⟪N p, A i (p i)⟫ = 0) :
    let S := N '' {p | ∀ i, σ (p i) = 1}
    ∃ z : V, z ≠ 0 ∧ z ∈ closure S ∧
      (∀ m ∈ S, ⟪z,m⟫ = ‖z‖^2) ∧ IsGLB (norm '' S) ‖z‖ := by
  classical
  let F (i : ι) : V →ₗ[ℝ] E →ₗ[ℝ] ℝ := (A i).dualMap.comp (innerₗ V)
  have he : N '' {p | ∀ i, σ (p i) = 1} = normals F σ L := by
    ext m
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hL p hp, fun i => ⟨p i, hp i, hN p hp i⟩⟩
    · rintro ⟨hm, hall⟩
      choose p hp ha using hall
      exact ⟨p, hp, normalized_normal_unique (h p hp) hd L (hL p hp) hm (hN p hp) ha⟩
  dsimp only
  rw [he]
  apply normal_calibration F hu L
  rw [← he]
  exact ⟨N (fun _ => u), fun _ => u, fun _ => hu, rfl⟩

end ThinSums
