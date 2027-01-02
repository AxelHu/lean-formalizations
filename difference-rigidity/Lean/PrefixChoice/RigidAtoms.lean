module
public import PrefixChoice.RigidIndependence

/-!
# From simultaneous successes to the complete distribution of root languages
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Trial


variable {A : Type}

def containsAll (b t : Finset A) : ℚ := if t ⊆ b then 1 else 0

def atom (b t : Finset A) : ℚ := if b = t then 1 else 0

def up (b : Finset A) (j : A) : ℚ := if j ∈ b then 1 else 0
def sign (t : Finset A) (j : A) : ℚ := if j ∈ t then 1 else -1
def away (t : Finset A) (j : A) : ℚ := if j ∈ t then 0 else 1

theorem recover_bit (b t : Finset A) (j : A) :
    up b j * sign t j + away t j =
      if (j ∈ b ↔ j ∈ t) then 1 else 0 := by
  by_cases hb : j ∈ b <;> by_cases ht : j ∈ t <;> simp [up,sign,away,hb,ht]

theorem all_up (b t : Finset A) : ∏ j ∈ t, up b j = containsAll b t := by
  simp only [up,prod_boole,containsAll]
  rfl

variable [Fintype A]

def atomWeight (t s : Finset A) : ℚ :=
  (∏ j ∈ s, sign t j) * ∏ j ∈ univ \ s, away t j

theorem expand_match (b t : Finset A) :
    ∑ s, containsAll b s * atomWeight t s = atom b t := by
  have he : (∀ i ∈ univ, (i ∈ b ↔ i ∈ t)) ↔ b = t := by
    exact ⟨fun h => Finset.ext fun i => h i (mem_univ _),fun h _ _ => by rw [h]⟩
  have all : (univ : Finset A).powerset = univ := by ext; simp
  calc
    _ = ∏ j, (up b j * sign t j + away t j) := by
      rw [prod_add (fun j => up b j * sign t j) (away t),all]
      exact sum_congr rfl fun s _ => by
        rw [prod_mul_distrib,all_up,atomWeight,mul_assoc]
    _ = _ := by
      simp_rw [recover_bit,prod_boole,he]
      rfl

variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem complete_law (p : Ω → ℚ) (b : I → Ω → Finset A)
    (h : productLaw p (fun i x s => containsAll (b i x) s)) :
    productLaw p (fun i x t => atom (b i x) t) := by
  intro r
  simpa only [expand_match] using integrate_products p
    (fun i x s => containsAll (b i x) s) h (fun i => atomWeight (r i))

end Trial

end PrefixChoice.Rigid
