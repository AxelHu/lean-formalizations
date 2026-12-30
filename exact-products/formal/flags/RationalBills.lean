import JointDual

/-!
The covering argument permits only strictly increasing, positive
lengths. Even rational lengths suffice at a zero or repeated optimum.
-/

noncomputable section
namespace FlagRecovery.Joint
variable {l : List Item} {A B C D j b : ℝ}

theorem lower_fee (l : List Item) (inc : A ≤ C) (more : B ≤ D) :
    remainder l C D ≤ remainder l A B := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have h : price x A B ≤ price x C D := by
      unfold price
      split
      · exact more
      exact inc
    rw [remainder,remainder]
    exact add_le_add (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h x.pos.le) 1)
      le_rfl) ih

def strictBills (l : List Item) (j b : ℝ) :=
  {z | ∃ c d : ℚ, 0 < c ∧ c < d ∧ z = bill l j b c d}

theorem approach (l : List Item) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : A ≤ B) {ε : ℝ} (pos : 0 < ε) :
    ∃ z ∈ strictBills l j b, z < bill l j b A B + ε := by
  let t := ε / (1+j+2*b)
  have tp : 0 < t := div_pos pos (by positivity)
  have cost : t * (1+j+2*b) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c,ca,ac⟩ := exists_rat_btwn (lt_add_of_pos_right A tp)
  obtain ⟨d,db,bd⟩ := exists_rat_btwn (show B+t < B+2*t by linarith)
  have lo : 0 < c := by exact_mod_cast hA.trans_lt ca
  have hi : c < d := by exact_mod_cast (show (c:ℝ) < d by linarith)
  refine ⟨bill l j b c d, ⟨c,d,lo,hi,rfl⟩, ?_⟩
  have fee := lower_fee l ca.le (show B ≤ d by linarith)
  have first := mul_le_mul_of_nonneg_right ac.le hj
  have second := mul_le_mul_of_nonneg_right
    (show (d:ℝ)-c ≤ B-A+2*t by linarith) hb
  unfold bill
  linarith

/-- The endpoint may only be a limit, for example for two full lists. -/
theorem rational_joint (o : Ordered l) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    let v := ∫ t, information l j b t
    IsGreatest {s | Allocation l j b s} v ∧ IsGLB (strictBills l j b) v := by
  obtain ⟨high,⟨A,B,hA,hB,eq⟩,low⟩ := exact_joint o hj hb
  refine ⟨high,?_,?_⟩
  · rintro _ ⟨c,d,hc,hd,rfl⟩
    exact low ⟨c,d,by exact_mod_cast hc.le,by exact_mod_cast hd.le,rfl⟩
  · intro w lower
    rw [eq]
    by_contra! e
    obtain ⟨z,hz,small⟩ := approach l hj hb hA hB (sub_pos.mpr e)
    exact (not_lt_of_ge (lower hz)) (by linarith)

end FlagRecovery.Joint
