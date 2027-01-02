import FWDepth

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {X : Type*} [MetricSpace X] {S : Finset X} {A : Set X}
  {t u B : ℝ} {a : X}

/-- A finite configuration controls its potential at all points. -/
theorem row_envelope (hne : S.Nonempty)
    (rows : ∀ b ∈ S, ∑ x ∈ S, depth u x b ≤ B) (y : X) :
    ∑ x ∈ S, depth u x y ≤ B + S.card := by
  obtain ⟨b,hb,hnear⟩ := S.exists_min_image (fun b => dist b y) hne
  calc
    _ ≤ ∑ x ∈ S, (depth u x b + 1) :=
      sum_le_sum fun x hx => depth_nearer u (hnear x hx)
    _ ≤ _ := by
      rw [sum_add_distrib]
      simpa using add_le_add (rows b hb) (le_refl (∑ _x ∈ S, (1:ℝ)))

lemma depth_product {b y : X} (h : 0 ≤ depth t a b) (h' : 0 ≤ depth u b y)
    (h₁ : 1 ≤ depth t a y) :
    depth t a b * depth u b y ≤
      2 * depth t a y * (depth t a b + depth u b y) := by
  have hmin := depth_three t u a b y
  rcases le_total (depth t a b) (depth u b y) with hl | hl
  · rw [min_eq_left hl] at hmin
    nlinarith [mul_nonneg (show 0 ≤ 2 * depth t a y - depth t a b by linarith) h',
      mul_nonneg (show 0 ≤ 2 * depth t a y by linarith) h]
  · rw [min_eq_right hl] at hmin
    nlinarith [mul_nonneg (show 0 ≤ 2 * depth t a y - depth u b y by linarith) h,
      mul_nonneg (show 0 ≤ 2 * depth t a y by linarith) h']

/-- Both cutoffs and the cluster can vary. The final comparison factor
depends only on the relative row budget B. -/
structure Cluster (A : Set X) (a : X) (t u B : ℝ) (S : Finset X) : Prop where
  unit : 1 ≤ t
  deeper : t ≤ u
  budget : 0 ≤ B
  diam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ Real.exp (-1)
  center : a ∈ A
  nodes : ∀ x ∈ S, x ∈ A
  mass : u ≤ ∑ x ∈ S, depth t a x
  rows : ∀ b ∈ S, ∑ x ∈ S, depth u x b ≤ B * u

namespace Cluster

theorem has_point (h : Cluster A a t u B S) : S.Nonempty := by
  by_contra! he
  have hz := h.mass
  rw [he, sum_empty] at hz
  linarith [h.unit, h.deeper]

theorem transfer (h : Cluster A a t u B S) {y : X} (hy : y ∈ A) :
    ∑ b ∈ S, depth t a b * depth u b y ≤
      (∑ b ∈ S, depth t a b) * ((2 * (B+2)) * depth t a y) := by
  have ha (b) (hb : b ∈ S) : 1 ≤ depth t a b :=
    depth_min h.unit (h.diam a h.center b (h.nodes b hb))
  have ht := depth_min h.unit (h.diam a h.center y hy)
  have hu (b) (hb : b ∈ S) : 1 ≤ depth u b y :=
    depth_min (h.unit.trans h.deeper) (h.diam b (h.nodes b hb) y hy)
  have hc : (S.card : ℝ) ≤ ∑ b ∈ S, depth t a b := by
    simpa using sum_le_sum ha
  have hb := (row_envelope h.has_point h.rows y).trans
    (add_le_add (mul_le_mul_of_nonneg_left h.mass h.budget) hc)
  calc
    _ ≤ ∑ b ∈ S, 2 * depth t a y * (depth t a b + depth u b y) :=
      sum_le_sum fun b hmem => depth_product (zero_le_one.trans (ha b hmem))
        (zero_le_one.trans (hu b hmem)) ht
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb)
        (show 0 ≤ 2 * depth t a y by linarith)).trans
      exact le_of_eq (by ring)

/-- One step works for any finite list of poles, including repetitions. -/
theorem step (h : Cluster A a t u B S) {ι : Type*} [Fintype ι]
    (z : ι → X) (hz : ∀ i, z i ∈ A) :
    ∃ b ∈ S, (∑ i, depth u b (z i)) ≤ 2 * (B+2) * ∑ i, depth t a (z i) := by
  have hs := sum_le_sum (s := univ) (fun i _ => h.transfer (hz i))
  rw [sum_comm] at hs
  simp_rw [← mul_sum] at hs
  rw [sum_mul] at hs
  obtain ⟨b,hb,hv⟩ := exists_le_of_sum_le h.has_point hs
  refine ⟨b, hb, ?_⟩
  exact le_of_mul_le_mul_left hv (zero_lt_one.trans_le
    (depth_min h.unit (h.diam a h.center b (h.nodes b hb))))

end Cluster

end FiniteWhitney
