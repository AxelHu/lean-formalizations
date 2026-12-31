import WordComponents.Fair
import WordComponents.Evaluation
import Mathlib.Analysis.Subadditive

/-! Actual limits of normalized Shannon entropies under the four equally
likely symbols, including on singletons and on entire solution sets. -/

noncomputable section
namespace WordComponents
open Real Filter
open scoped Topology Polynomial
variable {m n : ℕ} {x : ℝ} {Z : Region}

def catEquiv (m n : ℕ) : PairWord m × PairWord n ≃ PairWord (m+n) :=
  (Equiv.prodProdProdComm (Bits m) (Bits m) (Bits n) (Bits n)).trans
    ((Fin.appendEquiv m n).prodCongr (Fin.appendEquiv m n))

theorem cat_map (a : PairWord m × PairWord n) :
    catEquiv m n a = cat a.1 a.2 := rfl

def H (Z : Region) (n : ℕ) := info (observe (n := n) Z)

def rate (Z : Region) := sInf ((fun n : ℕ => H Z n / (n:ℝ)) '' Set.Ici 1)

def G (n : ℕ) := info (onQ (n := n))
def g := sInf ((fun n : ℕ => G n / (n:ℝ)) '' Set.Ici 1)

theorem rate_sub (Z : Region) : Subadditive (H Z) := by
  intro m n
  unfold H
  rw [← info_pull (catEquiv m n),← info_both]
  apply info_mono
  intro a b he
  have h₁ := (Prod.mk.inj he).1
  have h₂ := (Prod.mk.inj he).2
  funext z
  have ha := congrFun h₁ z
  have hb := congrFun h₂ z
  simp only [Function.comp_apply,cat_map,observe,cat_read] at ha hb ⊢
  rw [ha,hb]

theorem g_sub : Subadditive G := by
  intro m n
  unfold G
  rw [← info_pull (catEquiv m n),← info_both]
  apply info_mono
  intro a b he
  simp only [Function.comp_apply,cat_map,cat_Q,(Prod.mk.inj he).1,(Prod.mk.inj he).2]

theorem rate_limit (Z : Region) :
    Tendsto (fun n => H Z n / (n:ℝ)) atTop (𝓝 (rate Z)) := by
  have hh : BddBelow (Set.range fun n => H Z n / (n:ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (info_nonneg _) (Nat.cast_nonneg _)
  have he := (rate_sub Z).tendsto_lim hh
  rw [Subadditive.lim] at he
  exact he

theorem g_limit : Tendsto (fun n => G n / (n:ℝ)) atTop (𝓝 g) := by
  have hh : BddBelow (Set.range fun n => G n / (n:ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (info_nonneg _) (Nat.cast_nonneg _)
  have he := g_sub.tendsto_lim hh
  rw [Subadditive.lim] at he
  exact he

theorem point_rate (hx : Faithful x) : rate {(x,val Q x)} = g := by
  have hh : H {(x,val Q x)} = G := by
    funext n
    apply info_equal
    intro u v
    rw [← faithful_iff hx]
    constructor
    · intro he
      exact congrFun he ⟨(x,val Q x),Set.mem_singleton _⟩
    · intro he
      funext z
      obtain ⟨z,hz⟩ := z
      obtain rfl : z = (x,val Q x) := hz
      exact he
  unfold rate
  rw [hh]
  rfl

end WordComponents
