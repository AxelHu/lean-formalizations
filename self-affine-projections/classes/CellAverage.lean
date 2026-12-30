import GridIntegrals

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


/-- Average on the member of the partition containing x. Outside
the root the sum is empty after taking indicators. -/
def project (G : Grid α) (μ : Measure α) (m : ℕ) (f : α → ℝ) (x : α) :=
  ∑ A ∈ G.levels m, if x ∈ A then (∫ y in A, f y ∂μ) / μ.real A else 0

theorem project_on (f : α → ℝ) (ha : A ∈ G.levels m) {x : α} (hx : x ∈ A) :
    G.project μ m f x = (∫ y in A, f y ∂μ) / μ.real A := by
  unfold project
  rw [Finset.sum_eq_single_of_mem A ha, if_pos hx]
  exact fun B hb hne => if_neg (fun hx' => hne (equal hb ha hx' hx))

theorem flat_project (G : Grid α) (μ : Measure α) (m : ℕ) (f : α → ℝ) :
    G.flat m (G.project μ m f) := by
  intro R hr x hx y hy
  exact (project_on f hr hx).trans (project_on f hr hy).symm

theorem flat.integrable {f : α → ℝ} (hf : G.flat L f) (h : G.Valid μ)
    (hQ : Q ∈ G.levels n) (hn : n ≤ L) :
    IntegrableOn f Q μ := by
  rw [← cover hQ hn, integrableOn_finset_iUnion]
  intro A ha
  have hi := (mem_sub.mp ha).1
  exact (integrableOn_const (C:=f (G.pick L A)) (finite_cell h hi)).congr_fun
    (fun x hx => hf A hi _ (picked hi) x hx) (G.meas L A hi)

theorem project_unit (h : G.Valid μ) {f : α → ℝ} (hf : IntegrableOn f Q μ)
    (hu : ∀ x ∈ Q, f x ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ G.levels n)
    (hn : n ≤ L) {x : α} (hx : x ∈ Q) : G.project μ L f x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨A,ha,hx'⟩ := G.covers L x (G.inside n Q hQ hx)
  have hs := G.nested hn Q hQ A ha x hx' hx
  have hP := h.pos L A ha
  have hm := G.meas L A ha
  rw [project_on f ha hx']
  constructor
  · exact div_nonneg (setIntegral_nonneg hm (fun y hy => (hu y (hs hy)).1)) hP.le
  · have he := setIntegral_mono_on (hf.mono_set hs)
      (integrableOn_const (C:=(1:ℝ)) (finite_cell h ha)) hm (fun y hy => (hu y (hs hy)).2)
    rw [setIntegral_const,smul_eq_mul,mul_one] at he
    exact (div_le_one hP).mpr he

theorem split_integral (hQ : Q ∈ G.levels n) (hn : n ≤ L) {f : α → ℝ}
    (hf : IntegrableOn f Q μ) :
    ∫ x in Q, f x ∂μ = ∑ A ∈ G.sub L Q, ∫ x in A, f x ∂μ := by
  have hd : (↑(G.sub L Q) : Set (Set α)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => G.disjoint L (mem_sub.mp ha).1 (mem_sub.mp hb).1 hne
  have hs := integral_biUnion_finset (s:=id) (G.sub L Q)
    (fun A ha => G.meas L A (mem_sub.mp ha).1) hd
    (fun _ ha => hf.mono_set (mem_sub.mp ha).2)
  simpa only [id_eq,cover hQ hn] using hs

theorem project_integral (h : G.Valid μ) (hQ : Q ∈ G.levels n)
    (hn : n ≤ L) {f : α → ℝ} (hf : IntegrableOn f Q μ) :
    ∫ x in Q, G.project μ L f x ∂μ = ∫ x in Q, f x ∂μ := by
  rw [← full_integral h hQ hn (G.flat_project μ L f), split_integral hQ hn hf]
  apply Finset.sum_congr rfl
  intro A ha
  have hm := (mem_sub.mp ha).1
  rw [project_on f hm (picked hm), mul_div_cancel₀ _ (h.pos L A hm).ne']

end Grid
end FlagRecovery.Density
