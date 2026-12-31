import WordComponents.Forced
import WordComponents.Evaluation

/-! Every admissible full equation through the point contains a whole
vertical line at a strictly contracting parameter below 4/5. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

variable {n : ℕ} {x : ℝ} {Z : Region}

theorem row_identity (u v : PairWord n) (he : onQ u = onQ v) :
    bitsPoly u.1 - bitsPoly v.1 = -(Q*(bitsPoly u.2 - bitsPoly v.2)) := by
  unfold onQ at he
  rw [← sub_eq_zero,add_sub_add_comm,← mul_sub] at he
  exact eq_neg_of_add_eq_zero_left he

theorem extra_line (hx : Faithful x) (hz : Whole Z) (he : (x,val Q x) ∈ Z) :
    ∃ a ∈ Set.Ioo (0:ℝ) (4/5), ∀ y, (a,y) ∈ Z := by
  obtain ⟨m,u,v,huv,rfl⟩ := hz
  have hh : onQ u = onQ v := (faithful_iff hx).mp he.2
  let B := bitsPoly u.2 - bitsPoly v.2
  let A := bitsPoly u.1 - bitsPoly v.1
  have hrow : A = -(Q*B) := row_identity u v hh
  have hn : B ≠ 0 := by
    intro h
    rw [h,mul_zero,neg_zero] at hrow
    exact huv (Prod.ext (bits_injective (sub_eq_zero.mp hrow))
      (bits_injective (sub_eq_zero.mp h)))
  have hq : Small (Q*B) := by rw [← neg_neg (Q*B),← hrow]; exact small_neg (small_bits _ _)
  obtain ⟨a,ha,hB⟩ := forced_root hn (small_bits _ _) hq
  have hA : val A a = 0 := by
    rw [hrow,val,map_neg,map_mul,show aeval a B = 0 from hB,mul_zero,neg_zero]
  refine ⟨a,ha,fun y => ⟨⟨ha.1,ha.2.trans (by norm_num : (4:ℝ)/5 < 1)⟩,?_⟩⟩
  unfold A at hA
  unfold B at hB
  rw [val,map_sub,sub_eq_zero] at hA
  rw [val,map_sub,sub_eq_zero] at hB
  change readAt a y u = readAt a y v
  simp only [readAt,val,hA,hB]

theorem observe_refines_Q (hx : Faithful x) (he : (x,val Q x) ∈ Z)
    (u v : PairWord n) (h : observe Z u = observe Z v) : onQ u = onQ v :=
  (faithful_iff hx).mp (congrFun h ⟨_,he⟩)

theorem observe_vertical {a : ℝ} (hZ : ∀ y, (a,y) ∈ Z)
    (u v : PairWord n) (h : observe Z u = observe Z v) :
    val (bitsPoly u.2) a = val (bitsPoly v.2) a := by
  have h₀ : readAt a 0 u = readAt a 0 v := congrFun h ⟨_,hZ 0⟩
  have h₁ : readAt a 1 u = readAt a 1 v := congrFun h ⟨_,hZ 1⟩
  unfold readAt at *
  linarith

end WordComponents
