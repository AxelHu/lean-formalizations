module
public import TriplePrice.ApproximateMeans
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


variable {γ : A → Γ}

def Admissible (b : Block γ) (r : A → ℕ) :=
  ∑ a, r a = b.n ∧ ∑ a, r a • γ a = b.total

/-- The log of the largest absolute coordinate, normalized by length.
The maximum is taken at fixed total, not at a nearby real mean. -/
def blockContent (m : A → ℝ) (b : Block γ) :=
  sSup ((fun r => content m (empirical b.n r)) '' {r | Admissible b r})

theorem block_max (m : A → ℝ) (b : Block γ) :
    (∃ r, Admissible b r ∧ content m (empirical b.n r) = blockContent m b) ∧
    ∀ r, Admissible b r → content m (empirical b.n r) ≤ blockContent m b := by
  classical
  let C := fun r => content m (empirical b.n r)
  let v (r : A → Fin (b.n+1)) (i : A) := (r i).val
  let S := univ.filter fun r => Admissible b (v r)
  have lifts (r) (h : Admissible b r) : ∃ t ∈ S, v t = r := by
    have hle (a : A) : r a ≤ b.n :=
      (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq h.1
    let t := fun a => (⟨r a,Nat.lt_succ_of_le (hle a)⟩ : Fin (b.n+1))
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  obtain ⟨r,hr⟩ := b.supported
  obtain ⟨t,ht,_⟩ := lifts r hr
  obtain ⟨p,hp,hmax⟩ := exists_max_image S (C ∘ v) ⟨t,ht⟩
  have ha : Admissible b (v p) := (mem_filter.mp hp).2
  have hu : C (v p) ∈ upperBounds (C '' {r | Admissible b r}) := by
    rintro _ ⟨u,h,rfl⟩
    obtain ⟨q,hq,rfl⟩ := lifts u h
    exact hmax q hq
  have hl (q) (hq : Admissible b q) : C q ≤ blockContent m b :=
    le_csSup (show BddAbove (C '' {r | Admissible b r}) from ⟨_,hu⟩) ⟨q,hq,rfl⟩
  exact ⟨⟨v p, ha, le_antisymm (hl _ ha) (csSup_le ⟨_,v p,ha,rfl⟩ hu)⟩,hl⟩

theorem costs_bounded (m : A → ℝ) : Bounded (blockContent (γ := γ) m) := by
  let M := ∑ a, |m a|
  refine ⟨-M,M,?_⟩
  intro b
  obtain ⟨r,hr,he⟩ := (block_max m b).1
  rw [← he]
  apply abs_le.mp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  have h := empirical_law b.pos hr.1
  rw [abs_mul, abs_of_nonneg (show 0 ≤ empirical b.n r a from h.1.1 a)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.1.2 a)

theorem empty_content (m : A → ℝ) (hm : ∀ a, m a = 0) (b : Block γ) :
    blockContent m b = 0 := by
  obtain ⟨r, _, he⟩ := (block_max m b).1
  simp [← he, content, hm]

theorem block_upper (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hq : (fibre (fun a => δ (γ a)) μ).Nonempty) (m : A → ℝ) :
    Above (fun b : Block γ => error (average δ b) μ) (blockContent m)
      (roof (fun a => δ (γ a)) μ m) := by
  apply content_upper δ μ hq
  intro b
  obtain ⟨r, hr, he⟩ := (block_max m b).1
  exact ⟨r,hr.1,hr.2,he.ge⟩

end TriplePrice.Mean
