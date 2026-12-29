import NearbyCone

/-! A direct interval margin. Every point of 01(slab) is
separated by at least 1/2 in the first coordinate from each
extremal point, so an upper trapping argument is unnecessary. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

def Small.tip (s : Small z) := s.read (fun _ => true)

theorem Small.finish (s : Small z) : s.tip ∈ s.limitSet := ⟨_,rfl⟩

theorem Small.bounded (s : Small z) {x : Point} (hx : x ∈ s.limitSet) : ‖x‖ ≤ 3 := by
  simpa only [dist_zero_right] using mem_closedBall.mp (s.sub hx).1.1

theorem Small.coord (s : Small z) {x : Point} (hx : x ∈ s.limitSet) (j : Fin 3) :
    0 ≤ x j ∧ x j ≤ 3 :=
  ⟨(s.sub hx).1.2 j,(le_abs_self _).trans ((norm_le_pi_norm x j).trans (s.bounded hx))⟩

theorem tip_fixed (s : Small z) : act z [true] s.tip = s.tip := by
  let x : Tree.Stream := fun _ => true
  have b : FlagRecovery.Barrier.Address.prepend true x = x := by funext n; cases n <;> rfl
  exact (s.prepend true x).symm.trans (congrArg _ b)

theorem origin (z : Params) : act z [false] 0 = 0 := by simp [act_cons,shift]

theorem right_origin (z : Params) : act z [true] 0 = z.2.2 := by simp [act_cons,shift]

theorem left_coord (z : Params) (x : Point) (j : Fin 3) :
    act z [false] x j = z.1 j * x j := by simp [act_cons,shift,system,diagonal_apply]

theorem Small.right_bound (s : Small z) {x : Point} (hx : x ∈ s.limitSet) :
    999/1000 + 59/100*x 0 ≤ act z [true] x 0 := by
  have b := s.below true (s.sub hx).1.2 0
  have c := mul_le_mul_of_nonneg_right s.first.1.le (s.coord hx 0).1
  rw [act_cons,act_nil,Pi.add_apply,shift]
  linarith only [b,c,s.bias 0]

theorem Small.tip_lower (s : Small z) : 12/5 ≤ s.tip 0 := by
  have a := s.right_bound s.finish
  rw [tip_fixed] at a
  linarith only [a]

theorem Small.forward_of_gap (s : Small z) {x y : Point}
    (hx : x ∈ s.limitSet) (hy : y ∈ s.limitSet) (a : 3/10 ≤ y 0-x 0) : Forward x y := by
  refine ⟨by linarith only [a],abs_le.mpr ?_,abs_le.mpr ?_⟩
  all_goals constructor <;> linarith only [a,s.coord hx 1,s.coord hy 1,s.coord hx 2,s.coord hy 2]

theorem Small.overlap (s : Small z) :
    Forward (act z [true] 0) (act z [false] s.tip) := by
  apply s.forward_of_gap (s.step true s.start) (s.step false s.finish)
  rw [left_coord,right_origin]
  have b := mul_le_mul s.first.1.le s.tip_lower (by norm_num) (le_trans (by norm_num) (s.bounds 0).1)
  linarith only [b,s.bias 0]

theorem Small.margin (s : Small z) {x : Point} (hx : x ∈ s.limitSet) :
    1/2 ≤ act z [false,true] x 0 - (0:Point) 0 ∧
    1/2 ≤ s.tip 0 - act z [false,true] x 0 := by
  change 1/2 ≤ act z [false] (act z [true] x) 0 - (0:Point) 0 ∧
    1/2 ≤ s.tip 0 - act z [false] (act z [true] x) 0
  have b : 999/1000 ≤ act z [true] x 0 := by
    linarith only [s.right_bound hx,(s.coord hx 0).1]
  have low := mul_le_mul s.first.1.le b (by norm_num) (le_trans (by norm_num) (s.bounds 0).1)
  have d := s.coord (s.step true hx) 0
  have hi := mul_le_mul s.first.2.le d.2 d.1 (by norm_num)
  rw [left_coord,Pi.zero_apply]
  constructor <;> linarith only [low,hi,s.tip_lower]

theorem Small.forward (s : Small z) (i : Bool) {x y : Point} (a : Forward x y) :
    Forward (act z [i] x) (act z [i] y) := by
  have e : ‖y-x‖ ≤ 10*(y 0-x 0) := by rw [← dist_eq_norm,dist_comm]; exact cone_dist a
  have low : (56/100)*(y 0-x 0) ≤ system z i (y-x) 0 := by
    have b := (abs_le.mp (s.error i (y-x) 0)).1
    rw [Pi.sub_apply] at b
    linarith only [e,b,mul_le_mul_of_nonneg_right s.first.1.le (sub_nonneg.mpr a.1.le)]
  have d (j : Fin 3) : act z [i] y j - act z [i] x j = system z i (y-x) j := by
    rw [← Pi.sub_apply,diff]; rfl
  have p := sub_pos.mpr a.1
  have b := (s.rows i (y-x)).2
  refine ⟨sub_pos.mp ?_,?_,?_⟩
  · rw [d]; exact lt_of_lt_of_le (by positivity) low
  · rw [d,d]
    linarith only [b.1,e,low,p]
  rw [d,d]
  linarith only [b.2,e,low,p]

end Critical.Cantor.Near
end
