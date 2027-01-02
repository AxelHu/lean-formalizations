module
public import CantorModuli.Concave

/-!
# Local cost of rounding and rejecting a child

The error of splitting an actual pair is charged quadratically. Only
the two exact identities for the sums of lengths are used.
-/

@[expose] public section
namespace CantorModuli.Pairing
open Finset
open scoped Classical
noncomputable section
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

def cost (x y : 𝕜) := (y-x)^2 / x

theorem cost_nn {x : 𝕜} (h : 0 < x) (y : 𝕜) : 0 ≤ cost x y :=
  div_nonneg (sq_nonneg _) h.le

omit [IsStrictOrderedRing 𝕜] in
theorem expansion {x : 𝕜} (h : 0 < x) (y s : 𝕜) :
    cost x y = x * (s-1)^2 + 2*(s-1)*(y-s*x) + (y-s*x)^2/x := by
  unfold cost
  field_simp
  ring

theorem rejection {x y : 𝕜} (hx : 0 < x)
    (h : y ≤ x/2 ∨ 3*x/2 ≤ y) : x+y ≤ 10*cost x y := by
  unfold cost
  rw [← mul_div_assoc,le_div_iff₀ hx]
  rcases h with h | h
  · have ht := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 16*x-10*y by linarith only [h,hx])
    nlinarith only [ht,sq_nonneg x]
  have ht := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 10*y-6*x by linarith only [h,hx])
  nlinarith only [ht]

theorem scaled {x y a : 𝕜} (hx : 0 < x) (h : |y| ≤ a*x) :
    y^2/x ≤ a^2*x := by
  rw [div_le_iff₀ hx,mul_assoc (a^2),← sq,← mul_pow]
  obtain ⟨hh,hl⟩ := abs_le.mp h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]

variable {I : Type*} (s : Finset I) (x y : I → 𝕜)

def safe := s.filter fun i => x i / 2 < y i ∧ y i < 3*x i / 2

theorem reject_total (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s \ safe s x y, (x i+y i) ≤
      10 * ∑ i ∈ s \ safe s x y, cost (x i) (y i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => rejection (hx i (mem_sdiff.mp hi).1) ?_
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  unfold safe at hb
  by_contra! he
  exact hb (mem_filter.mpr ⟨ha,he⟩)

theorem partition {X Y a : 𝕜} (hp : 0 < X)
    (hx : ∀ i ∈ s, 0 < x i)
    (hs : ∑ i ∈ s, x i = X) (ht : ∑ i ∈ s, y i = Y)
    (hr : ∀ i ∈ s, |y i - Y/X * x i| ≤ a*x i) :
    ∑ i ∈ s, cost (x i) (y i) ≤ cost X Y + a^2*X := by
  let m := Y/X
  have hm : Y-m*X = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hp.ne').symm
  have h₀ : ∑ i ∈ s, cost (x i) (y i) ≤
      ∑ i ∈ s, (x i*(m-1)^2 + 2*(m-1)*(y i-m*x i) + a^2*x i) := by
    apply sum_le_sum
    intro i hi
    rw [expansion (hx _ hi) _ m]
    exact add_le_add_right (scaled (hx _ hi) (hr _ hi)) _
  apply h₀.trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,
    sum_sub_distrib,← mul_sum,hs,ht,expansion hp Y m,hm]
  simp

theorem split_budget {X Y a : 𝕜} (hp : 0 < X)
    (hx : ∀ i ∈ s, 0 < x i)
    (hs : ∑ i ∈ s, x i = X) (ht : ∑ i ∈ s, y i = Y)
    (hr : ∀ i ∈ s, |y i - Y/X * x i| ≤ a*x i) :
    10 * (∑ i ∈ safe s x y, cost (x i) (y i)) +
        (∑ i ∈ s \ safe s x y, (x i+y i)) ≤
      10 * (cost X Y + a^2*X) := by
  have hh := partition s x y hp hx hs ht hr
  rw [← sum_sdiff (show safe s x y ⊆ s from filter_subset _ _)] at hh
  linarith only [hh,reject_total s x y hx]

end
end CantorModuli.Pairing
