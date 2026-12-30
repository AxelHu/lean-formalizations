import PriceCut

/-!
The finite rectangle argument from the direction inequalities.
The block map can have an arbitrary finite image and the weights are real.
In particular the outside weights may have ties.
-/

noncomputable section
namespace FlagRecovery.Price
open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {P R : Finset ι} {w : ι → ℝ} {s : ℝ}

def slow (P : Finset ι) (w θ : ι → ℝ) := P.filter fun i => w i < θ i

def reached (P : Finset ι) (w θ : ι → ℝ) := P.filter fun i => w i ≤ θ i

def hull (P : Finset ι) (g : ι → κ) (A : Finset ι) :=
  P.filter fun i => ∃ j ∈ A, g j = g i

def core (P : Finset ι) (g : ι → κ) (A : Finset ι) :=
  P.filter fun i => ∀ j ∈ P, g j = g i → j ∈ A

/-- The three direction estimates are the geometric input. -/
structure Bounds (P : Finset ι) (g : ι → κ) (w θ : ι → ℝ) (s : ℝ) : Prop where
  project : hull P g (slow P w θ) ⊆ reached P w θ
  span : cost θ (hull P g (slow P w θ)) ≤
    cost θ (slow P w θ) + s - cost w (slow P w θ)
  inter : cost θ (slow P w θ) + s - cost w (slow P w θ) ≤
    cost θ (core P g (reached P w θ))

def rate (R : Finset ι) (x t : ℝ) (i : ι) : ℝ := t * (if i ∈ R then x else 1)

theorem normalize (R : Finset ι) (nonempty : P.Nonempty)
    (pos : ∀ i ∈ P, 0 < w i) (sp : 0 < s) (loss : s < cost w P)
    {x : ℝ} (xp : 0 < x) :
    ∃ t : ℝ, 0 < t ∧ cost w (slow P w (rate R x t)) ≤ s ∧
      s ≤ cost w (reached P w (rate R x t)) := by
  let d (i : ι) := if i ∈ R then x else 1
  let r (i : ι) := w i / d i
  have dp (i : ι) : 0 < d i := by unfold d; split <;> positivity
  obtain ⟨j, hj, through, below⟩ := select_level (P := P) r
    (fun A => s ≤ cost w A) nonempty loss.le
  have eq : slow P w (rate R x (r j)) = P.filter (fun i => r i < r j) := by
    ext i
    unfold slow
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (div_lt_iff₀ (dp i)).symm
  have eq' : reached P w (rate R x (r j)) = P.filter (fun i => r i ≤ r j) := by
    ext i
    unfold reached
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (div_le_iff₀ (dp i)).symm
  refine ⟨r j, div_pos (pos j hj) (dp j), ?_, by rw [eq']; exact through⟩
  rw [eq]
  rcases below with h | h
  · simpa [h, cost] using sp.le
  · exact (lt_of_not_ge h).le

variable {x t : ℝ} {g : ι → κ} {b : κ}

theorem only_inside_ties (pos : ∀ i ∈ P, 0 < w i)
    (generic : ∀ i ∈ R, ∀ j ∈ P \ R, x ≠ w i / w j)
    {i : ι} (ir : i ∈ R) (ie : i ∈ reached P w (rate R x t))
    (il : i ∉ slow P w (rate R x t)) :
    reached P w (rate R x t) ⊆ R ∪ slow P w (rate R x t) := by
  obtain ⟨ip, iw⟩ := mem_filter.mp ie
  have eqi : w i = rate R x t i :=
    le_antisymm iw (le_of_not_gt fun h => il (mem_filter.mpr ⟨ip, h⟩))
  intro j hj
  obtain ⟨jp, jw⟩ := mem_filter.mp hj
  by_cases jr : j ∈ R
  · exact mem_union_left _ jr
  refine mem_union_right _ (mem_filter.mpr ⟨jp, lt_of_le_of_ne jw ?_⟩)
  intro eqj
  apply generic i ir j (mem_sdiff.mpr ⟨jp, jr⟩)
  apply (eq_div_iff (pos j jp).ne').mpr
  simp only [rate, if_pos ir] at eqi
  simp only [rate, if_neg jr, mul_one] at eqj
  rw [eqi, eqj, mul_comm]

theorem add_critical {θ : ι → ℝ} :
    cost θ (reached P w θ) = cost θ (slow P w θ) +
      cost w (reached P w θ) - cost w (slow P w θ) := by
  have inc : slow P w θ ⊆ reached P w θ := by
    intro i hi
    obtain ⟨ip, lt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ip, lt.le⟩
  have eq : cost θ (reached P w θ \ slow P w θ) =
      cost w (reached P w θ \ slow P w θ) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ie, il⟩ := mem_sdiff.mp hi
    obtain ⟨ip, iw⟩ := mem_filter.mp ie
    exact le_antisymm (le_of_not_gt fun h => il (mem_filter.mpr ⟨ip,h⟩)) iw
  unfold cost at *
  linarith only [sum_sdiff (f := θ) inc, sum_sdiff (f := w) inc, eq]

end FlagRecovery.Price
