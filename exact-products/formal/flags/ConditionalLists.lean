import DiagonalDimension.Chain

/-!
Variable list sizes on a finite probability space. All logarithms
are natural. Neither the alphabet of the observation nor that of
the side information needs to be supplied with a counting measure.
-/

noncomputable section
namespace FlagRecovery.Block
open Finset PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open scoped Classical
variable {Ω K A : Type*} [Fintype Ω] (μ : Law Ω) (key : Ω → K) (f : Ω → A)

/-- A list need cover only outcomes of positive probability. -/
theorem positive_list (S : Finset A) (cover : ∀ x, 0 < μ.p x → f x ∈ S)
    {a : ℝ} (pos : 0 < a) (cap : (S.card : ℝ) ≤ a) :
    μ.H f ≤ Real.log a := by
  let p (y : A) := if y ∈ S then a⁻¹ else 0
  have nn (y : A) : 0 ≤ p y := by
    unfold p
    split <;> positivity
  have live (x : Ω) (hx : 0 < μ.p x) : 0 < p (f x) := by
    rw [show p (f x) = a⁻¹ from if_pos (cover x hx)]
    exact inv_pos.mpr pos
  have sum : (∑ y ∈ univ.image f, p y) ≤ 1 := by
    unfold p
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
    exact le_trans (Nat.cast_le.mpr (card_le_card
      (fun _ h => (mem_filter.mp h).2))) cap
  refine (kraft μ f p nn live sum).trans_eq ?_
  refine (mean_eq μ (g := fun _ => Real.log a) ?_).trans (mean_const _ _)
  intro x hx
  simp [p,cover x hx]

theorem fibre_lists (S : Ω → Finset A)
    (cover : ∀ x y, 0 < μ.p x → 0 < μ.p y → key y = key x → f y ∈ S x)
    (a : Ω → ℝ) (pos : ∀ x, 0 < μ.p x → 0 < a x)
    (cap : ∀ x, 0 < μ.p x → ((S x).card : ℝ) ≤ a x) :
    CE μ key f ≤ mean μ fun x => Real.log (a x) := by
  rw [CE_eq]
  refine mean_le μ fun x hx => positive_list (post μ key x) f (S x) ?_ (pos x hx) (cap x hx)
  intro y hy
  exact cover x y hx ((post_pos μ key hx).mp hy).1 ((post_pos μ key hx).mp hy).2

def candidates (k : Ω → K) (f : Ω → A) (x : Ω) : Finset A :=
  ((univ.filter fun y => k y = k x).image f)

theorem listed {a : Ω → ℝ}
    (bound : ∀ x, ((candidates key f x).card : ℝ) ≤ Real.exp (a x)) :
    CE μ key f ≤ mean μ a := by
  have cover (x y) (_ : 0 < μ.p x) (_ : 0 < μ.p y) (h : key y = key x) :
      f y ∈ candidates key f x := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  simpa only [Real.log_exp] using fibre_lists μ key f (candidates key f)
    cover (fun x => Real.exp (a x)) (fun _ _ => Real.exp_pos _) (fun x _ => bound x)

/-- A flag indicating failure can depend on future blocks and the
whole product. Its price is paid before applying the two list bounds. -/
theorem fallback (bad : Ω → Bool) {a b : ℝ}
    (good : ∀ x, bad x = false →
      ((candidates (finer key bad) f x).card : ℝ) ≤ Real.exp a)
    (all : ∀ x, ((candidates (finer key bad) f x).card : ℝ) ≤ Real.exp (a+b)) :
    CE μ key f ≤ Real.log 2 + a + b * mean μ (fun x => if bad x then 1 else 0) := by
  have lo := CE_mono μ key f (finer bad f) (fun _ _ _ h => (Prod.mk.inj h).2)
  rw [CE_chain] at lo
  have flag : CE μ key bad ≤ Real.log 2 :=
    (CE_le _ _ _).trans (by simpa using μ.H_bound bad)
  let mark (x : Ω) : ℝ := if bad x then 1 else 0
  have bound : CE μ (finer key bad) f ≤ mean μ (fun x => a + b * mark x) := by
    apply listed
    intro x
    cases h : bad x
    · simpa only [mark,h,Bool.false_eq_true,if_false,mul_zero,add_zero] using good x h
    · simpa only [mark,h,if_true,mul_one] using all x
  rw [mean_add,mean_const,mean_left] at bound
  change CE μ key f ≤ Real.log 2 + a + b * mean μ mark
  linarith only [bound,lo,flag]

end FlagRecovery.Block
