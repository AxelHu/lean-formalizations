import MahlerCurves.Words

/-! A rational graph uses all points of regularity, including removable
zeros of the particular denominator supplied by a word relation. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

def graph (F G : ℝ[X]) : Region :=
  {z | z.1 ∈ Set.Ioo 0 1 ∧ ∃ P Q : ℝ[X], F * Q = G * P ∧
    Q.eval z.1 ≠ 0 ∧ P.eval z.1 + Q.eval z.1 * z.2 = 0}

/-- A subclass of the parameter sets in Rapaport and Varjú, Question 1.5.
The graph data can be required to come from a pair of finite words. -/
def Admissible (s : Region) : Prop :=
  (∃ a : ℝ, a ∈ Set.Ioo 0 1 ∧ s = {z | z.1 = a}) ∨
  ∃ (n : ℕ) (u v : Word n), Bcol n (code u - code v) ≠ 0 ∧
    s = graph (Acol n (code u - code v)) (Bcol n (code u - code v))

theorem cross {F G P Q A B : ℝ[X]} (hg : G ≠ 0)
    (hp : F * Q = G * P) (ha : A * G = B * F) : A * Q = B * P := by
  apply mul_right_cancel₀ hg
  calc
    _ = (A * G) * Q := by ring
    _ = B * (F * Q) := by rw [ha,mul_assoc]
    _ = _ := by rw [hp]; ring

theorem vanishes {a t : ℝ} {F G A B : ℝ[X]}
    (hg : G ≠ 0) (ha : A * G = B * F) (hz : (a,t) ∈ graph F G) :
    A.eval a + B.eval a * t = 0 := by
  obtain ⟨_,P,Q,hp,hq,he⟩ := hz
  change eval a P + eval a Q * t = 0 at he
  have hh := congrArg (eval a) (cross hg hp ha)
  rw [eval_mul,eval_mul] at hh
  apply mul_right_cancel₀ (show eval a Q ≠ 0 from hq)
  rw [zero_mul]
  calc
    _ = A.eval a * Q.eval a + B.eval a * (Q.eval a * t) := by ring
    _ = _ := by rw [hh,← mul_add,he,mul_zero]

theorem graph_eq {u v : Word n} {F G : ℝ[X]} (hg : G ≠ 0)
    (ha : Acol n (code u - code v) * G = Bcol n (code u - code v) * F) :
    reading (graph F G) u = reading (graph F G) v := by
  funext z
  apply readAt_eq.mpr
  exact ⟨Submodule.sub_mem _ (code_integral u) (code_integral v),vanishes hg ha z.property⟩

theorem minor_closed {L : Submodule ℤ (Plane n)} (w : Plane m)
    (h : ∀ u ∈ L, minor u w = 0) {v : Plane n} (hv : v ∈ hull L) : minor v w = 0 := by
  refine Submodule.span_induction h ?_ ?_ ?_ hv
  · simp [minor]
  · intro x y _ _ hx hy
    unfold minor at *
    rw [map_add,map_add,add_mul,add_mul]
    linear_combination hx + hy
  · intro c x _ hx
    unfold minor at *
    rw [map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,← smul_sub,hx,smul_zero]

theorem denominator {r : Plane n} {w : Plane m}
    (hr : r ≠ 0) (hw : Bcol m w ≠ 0) (hc : minor r w = 0) :
    Bcol n r ≠ 0 := by
  intro h
  have ha := sub_eq_zero.mp hc
  rw [h,zero_mul] at ha
  exact hr (AB_zero ((mul_eq_zero.mp ha).resolve_right hw) h)

end MahlerCurves
