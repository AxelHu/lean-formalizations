import GridWeights

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

open scoped Classical

namespace Grid

variable {α : Type} [MeasurableSpace α] {G : Grid α}
    {n m L : ℕ} {Q A : Set α} {E : Set α} {μ : Measure α}


def flat (G : Grid α) (n : ℕ) (f : α → ℝ) : Prop :=
  ∀ R ∈ G.levels n, ∀ x ∈ R, ∀ y ∈ R, f x = f y

def pick (G : Grid α) (L : ℕ) (R : Set α) : α :=
  if h : R ∈ G.levels L then (G.inhabited L R h).choose
  else (G.inhabited 0 G.root G.full).choose

theorem picked (hA : A ∈ G.levels L) : G.pick L A ∈ A := by
  rw [pick,dif_pos hA]
  exact (G.inhabited L A hA).choose_spec

theorem flat.mono {f : α → ℝ} (hf : G.flat n f) (hn : n ≤ m) :
    G.flat m f := by
  intro A ha x hx y hy
  obtain ⟨Q,hQ,hx'⟩ := G.covers n x (G.inside m A ha hx)
  exact hf Q hQ x hx' y (G.nested hn Q hQ A ha x hx hx' hy)

theorem flat.finite {f : α → ℝ} (hf : G.flat n f) (hn : n ≤ L) :
    (G.tree L).At n (fun R => f (G.pick L R)) := by
  intro B hb R hr S hs
  rw [stages G hn] at hb
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hb
  exact hf Q hQ _ ((mem_sub.mp hr).2 (picked (mem_sub.mp hr).1)) _
    ((mem_sub.mp hs).2 (picked (mem_sub.mp hs).1))

theorem flat.error {f g : α → ℝ} (hf : G.flat n f) (hg : G.flat n g) :
    G.flat n (fun x => |f x - g x|) := by
  intro Q hQ x hx y hy
  simp only [hf Q hQ x hx y hy, hg Q hQ x hx y hy]

theorem event_integral (h : G.Valid μ) (hQ : Q ∈ G.levels n)
    (hE : MeasurableSet E) (hn : n ≤ L) {f : α → ℝ} (hf : G.flat L f) :
    ∑ A ∈ G.sub L Q, weight μ E A * f (G.pick L A) = ∫ x in Q ∩ E, f x ∂μ := by
  have ht (A : Set α) (ha : A ∈ G.sub L Q) :=
    (G.meas L A (mem_sub.mp ha).1).inter hE
  have he (A : Set α) (ha : A ∈ G.sub L Q) :
      EqOn (fun _ => f (G.pick L A)) f (A ∩ E) :=
    fun x hx => hf A (mem_sub.mp ha).1 _ (picked (mem_sub.mp ha).1) x hx.1
  have hi (A : Set α) (ha : A ∈ G.sub L Q) : IntegrableOn f (A ∩ E) μ :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      (finite_cell h (mem_sub.mp ha).1))).congr_fun (he A ha) (ht A ha)
  have hsum := integral_biUnion_finset (G.sub L Q) ht (G.disjoint_sub L Q E) hi
  rw [sub_cover hQ hn E] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro A ha
  rw [← setIntegral_congr_fun (ht A ha) (he A ha), setIntegral_const, smul_eq_mul]
  rfl

theorem full_integral (h : G.Valid μ) (hQ : Q ∈ G.levels n) (hn : n ≤ L)
    {f : α → ℝ} (hf : G.flat L f) :
    ∑ A ∈ G.sub L Q, μ.real A * f (G.pick L A) = ∫ x in Q, f x ∂μ := by
  simpa only [weight, inter_univ] using event_integral h hQ MeasurableSet.univ hn hf

end Grid
end FlagRecovery.Density
