import NearbyDepletion

/-! The open-set estimates use a common lower probability 1/8.
No parameters from a projection theorem enter these bounds. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree MeasureTheory
variable {P : Set Params} {g : Point → ℝ} {N : ℕ} {C p d R : ℝ}

theorem inside_ae (k : Small z) (a : Range p) {q b : ℝ}
    (s : 0 < R) (q₀ : 0 < q) (q₁ : q < 1) (b₀ : 0 < b)
    (geo : ∀ n : ℕ, (source k a).real (band k.limitSet g (b^n*R)) ≤ q^n) :
    ∀ᵐ x ∂source k a, g x ∈ _root_.interior (g '' k.limitSet) := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one q₀.le q₁) (Eventually.of_forall ?_)
  intro n
  refine le_trans (Critical.Fine.real_mono ?_) (geo n)
  filter_upwards [source_full k a] with x hx
  intro v
  exact ⟨g x,⟨subset_closure ⟨x,hx,rfl⟩,v⟩,by rw [sub_self,abs_zero]; positivity⟩

def UniformLaw (K : Set Point) (μ : Measure Point) (c M β : ℝ) (g : Point → ℝ) :=
  (μ.map g).support = g '' K ∧
  (∀ᵐ y ∂μ.map g, y ∈ _root_.interior (μ.map g).support) ∧
  Intervals (g '' K) c ∧ Estimate K μ g M β

theorem boundary (step : 0 < N) (pd : 0 < d) (du : d < 1) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ∀ z : Params, ∀ k : Small z, ∀ p : ℝ, ∀ a : Range p, 1/8 ≤ p →
      ∀ g : Point → ℝ, Continuous g → 0 < diam (g '' k.limitSet) →
      (∃ L : ℝ, 0 < L ∧ ∀ x ∈ k.limitSet, ∀ y ∈ k.limitSet, dist (g x) (g y) ≤ L * dist x y) →
      Family z k.limitSet g N d → UniformLaw k.limitSet (source k a) c M β g := by
  have q₀ := sub_pos.mpr (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) step.ne')
  have q₁ : 1 - (1/8:ℝ)^N < 1 := sub_lt_self _ (by positivity)
  have b₀ := pow_pos pd (N+1)
  have b₁ := pow_lt_one₀ pd.le du (Nat.succ_ne_zero N)
  obtain ⟨β,pβ,m⟩ := Tree.exponent q₀ q₁ b₀ b₁
  refine ⟨2*d,(1-(1/8)^N)⁻¹,β,by positivity,by positivity,pβ,?_⟩
  rintro z k p a lo f cf large ⟨L,pl,lip⟩ fam
  have geo := geometric k fam cf pd du step large (width_of_diam k cf le_rfl) a lo
  have inside := inside_ae k a large q₀ q₁ b₀ geo
  have supp := exact_support k a cf
  refine ⟨supp,?_,intervals k fam L pl lip cf pd,Tree.power large geo m,inside⟩
  rw [supp]
  exact (ae_map_iff cf.measurable.aemeasurable isOpen_interior.measurableSet).mpr inside

theorem Patch.wide (h : Patch P) (hz : z ∈ P) (k : Small z) (pN : 0 < N)
    (pc : 0 ≤ C) (smooth : ContDiff ℝ ∞ g) (ctrl : Controlled z N C g) :
    0 < Metric.diam (g '' k.limitSet) := by
  obtain ⟨_,e,pe,hit⟩ := h.marked pN pc
  obtain ⟨c,w,q,_,_,s,_,r⟩ := hit z hz _ ctrl []
  have f := k.forward_of_gap k.start k.finish
    (by rw [Pi.zero_apply]; linarith only [k.tip_lower])
  have a := r _ zero_Q _ (k.sub k.finish).1.1 f
  have gap := sub_pos.mpr f.1
  have ne : g (act z w k.tip) ≠ g (act z w 0) := by
    intro eq
    simp only [List.nil_append,Function.comp_apply,eq,sub_self] at a
    exact not_le.mpr (mul_pos (div_pos pe q) gap) a
  exact Metric.diam_pos ⟨_,⟨_,k.maps w k.finish,rfl⟩,_,⟨_,k.maps w k.start,rfl⟩,ne⟩
    (k.compact.image smooth.continuous).isBounded

theorem Patch.uniform_law (h : Patch P) (pN : 0 < N) (pc : 0 ≤ C) :
    ∃ c M β : ℝ, 0 < c ∧ 0 < M ∧ 0 < β ∧
      ∀ z ∈ P, ∀ k : Small z, ∀ p : ℝ, ∀ a : Range p, 1/8 ≤ p →
      ∀ g : Point → ℝ, ContDiff ℝ ∞ g → Controlled z N C g →
        UniformLaw k.limitSet (source k a) c M β g := by
  obtain ⟨J,d,pj,pd,du,test⟩ := h.families pN pc
  obtain ⟨c,M,β,p₁,p₂,p₃,b⟩ := boundary pj pd du
  refine ⟨c,M,β,p₁,p₂,p₃,?_⟩
  intro z hz k p a lo f smooth ctrl
  exact b z k p a lo f smooth.continuous (h.wide hz k pN pc smooth ctrl)
    (smooth_lip k smooth) (test z hz k _ smooth ctrl)

end Critical.Cantor.Near
end
