import ProjectionConcrete

/-! An explicit exponential separation proof via the translation
coordinates alone, for every positive word length. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Projection
open Walk Jets Fibre

def affineWord (L : System) (t : Bool → Point) : Path → Point → Point
  | [] => id
  | i :: w => fun x => L i (affineWord L t w x) + t i

def ExponentialSeparation (L : System) (t : Bool → Point) :=
  ∃ r : ℝ, 0 < r ∧ ∀ u v : Path, u.length = v.length → u ≠ v →
    r^u.length ≤ dist (affineWord L t u 0) (affineWord L t v 0)

theorem affine_word (w : Path) : affineWord matrices offset w = word w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    ext x : 1
    rw [affineWord,ih]
    exact (affine [i] (word w x)).symm

theorem inverse_dist (i : Bool) (x y : Point) :
    dist x y ≤ inverseCost * dist (branch i x) (branch i y) := by
  have h : ‖undo [i]‖ ≤ inverseCost := by simpa using undo_bound [i]
  have e : partLin [i] (x-y) = branch i x - branch i y := by
    rw [map_sub,partLin_apply,partLin_apply,sub_sub_sub_cancel_right]
    rfl
  have d := (undo [i]).le_of_opNorm_le h (partLin [i] (x-y))
  rw [left_inverse,e,← dist_eq_norm,← dist_eq_norm] at d
  exact d

variable {K : Set Point}

theorem letter_gap (k : Attractor K) {x y : Point} (hx : x ∈ K) (hy : y ∈ K) :
    1/10 ≤ dist (left x) (right y) := by
  have h := (coord (right y) (left x) 2).2
  simp only [right,left,third] at h ⊢
  rw [dist_comm] at h
  linarith only [h,(k.height x hx).2,(k.height y hy).1,(k.offset y hy).1]

theorem branch_gap (k : Attractor K) {i j : Bool} (ij : i ≠ j)
    {x y : Point} (hx : x ∈ K) (hy : y ∈ K) :
    1/10 ≤ dist (branch i x) (branch j y) := by
  cases i <;> cases j
  · exact (ij rfl).elim
  · exact letter_gap k hx hy
  · rw [dist_comm]
    exact letter_gap k hy hx
  exact (ij rfl).elim

theorem separated (k : Attractor K) : ExponentialSeparation matrices offset := by
  have cp : 0 < inverseCost := zero_lt_one.trans_le cost_large
  let r := min (1/10) (inverseCost⁻¹)
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ 1/10 := min_le_left _ _
  refine ⟨r,rp,?_⟩
  intro u v e ne
  rw [affine_word,affine_word]
  induction u generalizing v with
  | nil =>
    cases v
    · exact (ne rfl).elim
    simp at e
  | cons i u ih =>
    cases v with
    | nil => simp at e
    | cons j v =>
      rw [List.length_cons,pow_succ']
      change r*r^u.length ≤ dist (branch i (word u 0)) (branch j (word v 0))
      by_cases eq : i = j
      · subst j
        have d := (ih v (by simpa using e) (by exact fun a => ne (by rw [a]))).trans
          (inverse_dist i (word u 0) (word v 0))
        refine (mul_le_mul_of_nonneg_right (min_le_right (1/10) (inverseCost⁻¹))
          (pow_pos rp u.length).le).trans ?_
        exact (inv_mul_le_iff₀ cp).mpr d
      have b := pow_le_one₀ rp.le (show r ≤ 1 by linarith only [ru]) (n := u.length)
      exact ((mul_le_of_le_one_right rp.le b).trans ru).trans
        (branch_gap k eq (k.in_word u k.start) (k.in_word v k.start))

end Critical.Cantor.Projection
end
