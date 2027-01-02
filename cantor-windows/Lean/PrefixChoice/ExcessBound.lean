module
public import PrefixChoice.CutPower

/-!
# Excess over an integer threshold controls the terminal count
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {U : Type} {p D δ : ℝ}

/-- Every subcollection of the observed leaves may be examined. -/
def Contracts (T : Finset (ℕ → α)) (n r : ℕ) (δ : ℝ) :=
  ∀ S ⊆ T, (work S n r : ℝ) ≤ δ * work S n 1

theorem strict_branch [DecidableEq U] {h : (ℕ → α) → U}
    (hc : 1 < #(T.image h)) (b : U) : branchAt T h b ⊂ T := by
  refine ⟨filter_subset _ _,fun he => ?_⟩
  apply hc.not_ge
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (he hu)).2.trans (mem_filter.mp (he hv)).2.symm

theorem Contracts.terminal (h : Contracts T n r δ)
    (hr : 2 ≤ r) (hp : 1 ≤ p) (hl : 0 < δ) (hu : δ < 1)
    (hc : δ * (r:ℝ)^p = (r:ℝ))
    (D : ℝ) (hd : 0 ≤ D) (hD : ∀ x : ℝ, 1 < x → (1-δ)*x < 2*(r:ℝ) → x^p+x ≤ D) :
    (#(nodes T n) : ℝ)^p + #(nodes T n) ≤ D * work T n 1 + 2 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    let L : ℝ := #(nodes T n)
    have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    have hn : 0 ≤ L := by unfold L; positivity
    by_cases hs : L ≤ 1
    · have h1 := Real.rpow_le_rpow hn hs (by linarith : 0 ≤ p)
      rw [Real.one_rpow] at h1
      change L^p + L ≤ _
      linarith [show 0 ≤ D * (work T n 1 : ℝ) by positivity]
    by_cases hsmall : (1-δ)*L < 2*(r:ℝ)
    · have hD' := hD L (lt_of_not_ge hs) hsmall
      have hx : (1:ℝ) ≤ work T n 1 := by
        have hm : 1 < #(nodes T n) := by unfold L at hs; exact_mod_cast (lt_of_not_ge hs)
        have hw := leaf_work T n
        exact_mod_cast (show 1 ≤ work T n 1 by omega)
      change L^p + L ≤ _
      linarith only [hD',mul_le_mul_of_nonneg_left hx hd]
    have ht : r ≤ #(nodes T n) := by
      have : (r:ℝ) ≤ L := by nlinarith
      unfold L at this
      exact_mod_cast this
    obtain ⟨j,hg,hg',hsum,hw⟩ := partition_work hr ht
    let s b : ℝ := #(nodes (branchAt T hg b) n)
    let w b : ℝ := work (branchAt T hg b) n 1
    have hsum' : ∑ b ∈ T.image hg, s b = L := by unfold s L; exact_mod_cast hsum
    have hw' : ∑ b ∈ T.image hg, w b ≤ δ * work T n 1 := by
      have he : ∑ b ∈ T.image hg, w b = work T n r := by unfold w; exact_mod_cast hw
      rw [he]
      exact h T (Subset.refl _)
    change L^p + L ≤ _
    rw [← hsum']
    apply pay_cut _ hg' (by omega) s w (fun b _ => by unfold s; positivity)
      hp hl hc hd _ hw'
    · rw [hsum']
      exact le_of_not_gt hsmall
    · intro b _
      have he := strict_branch (h := hg) (T := T) (by omega) b
      exact ih _ he (fun S hS => h S (hS.trans he.1))

theorem Contracts.with_constant (h : Contracts T n r δ)
    (hr : 2 ≤ r) (hp : 1 ≤ p) (hl : 0 < δ) (hu : δ < 1)
    (hc : δ * (r:ℝ)^p = (r:ℝ)) :
    let V := 2*(r:ℝ)/(1-δ)
    (#(nodes T n) : ℝ)^p ≤ (V^p+V) * work T n 1 + 2 := by
  intro V
  have hv : 0 ≤ V := div_nonneg (by positivity) (by linarith)
  refine le_trans (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ #(nodes T n)))
    (h.terminal hr hp hl hu hc _ (by positivity) ?_)
  intro x hx hy
  have hb : x ≤ V := (le_div_iff₀ (by linarith : 0 < 1-δ)).mpr
    (by rw [mul_comm]; exact hy.le)
  exact add_le_add (Real.rpow_le_rpow (by linarith) hb (by linarith)) hb

end PrefixChoice.Window
