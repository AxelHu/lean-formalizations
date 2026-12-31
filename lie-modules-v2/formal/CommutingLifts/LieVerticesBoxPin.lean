module
public import CommutingLifts.LieVerticesBoxLift

/-!
# A two-sided homotopy projector detects the degree of homology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix
namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : X → ℤ} {u : Y → ℤ} {n m : ℤ} {d : Matrix X X K} {e : Matrix Y Y K}

/-- A homotopy projection carried by one layer. -/
structure Pin (w : X → ℤ) (d : Matrix X X K) (n : ℤ) (b : Matrix X X K) : Prop where
  closed : d*b = 0
  kills : b*d = 0
  homotopy : ∃ h, b + (d*h + h*d) = 1
  layer : ∀ i j, b i j ≠ 0 → w i = n ∧ w j = n

section
variable {b : Matrix X X K}

theorem Pin.concentrated (c : Pin w d n b) : Concentrated w d n := by
  obtain ⟨h,hh⟩ := c.homotopy
  have diff (v : X → K) (h' : d *ᵥ v = 0) :
      v - b *ᵥ v ∈ LinearMap.range (toLin' d) := by
    refine ⟨h *ᵥ v,?_⟩
    have he := congrArg (fun t => t *ᵥ v) hh
    rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,h',mulVec_zero,add_zero,
        one_mulVec] at he
    exact eq_sub_of_add_eq' he
  constructor
  · intro v hv
    refine ⟨b *ᵥ v,?_,?_,diff v hv⟩
    · exact (mulVec_mulVec _ _ _).trans (by rw [c.closed,zero_mulVec])
    · intro i hi
      change ∑ j, b i j * v j = 0
      exact sum_eq_zero fun j _ => mul_eq_zero.mpr (Or.inl
        (Classical.byContradiction fun hn => hi.ne ((c.layer i j hn).1.symm)))
  · intro v hv h'
    have he : b *ᵥ v = 0 := by
      funext i
      change ∑ j, b i j * v j = 0
      apply sum_eq_zero
      intro j _
      by_cases hj : b i j = 0
      · rw [hj,zero_mul]
      · rw [h' j (by rw [(c.layer i j hj).2]; omega),mul_zero]
    simpa only [he,sub_zero] using diff v hv

end

namespace Lift
variable (a : Lift w d)

def r := a.q * a.q

theorem qr (sq : d*d = 0) : a.q * a.r = a.r := by
  change a.q * (a.q * a.q) = a.q * a.q
  conv => lhs; rhs; lhs; rw [q]
  rw [sub_mul,one_mul,add_mul,mul_assoc d,mul_assoc a.h,a.dq sq,mul_zero,add_zero,
    mul_sub,← mul_assoc a.q d,a.qd sq,zero_mul,sub_zero]

theorem fixed (sq : d*d = 0) (j : X) :
    d *ᵥ (a.r.col j) = 0 ∧ a.q *ᵥ (a.r.col j) = a.r.col j := by
  constructor
  · have he : d * a.r = 0 := by rw [r,← mul_assoc,a.dq sq,zero_mul]
    exact congrArg (fun m : Matrix X X K => m.col j) he
  · exact congrArg (fun m : Matrix X X K => m.col j) (a.qr sq)

theorem r_same (hd : Step w d) (i j) (hne : w i ≠ w j) : a.r i j = 0 := by
  rw [r,Matrix.mul_apply]
  apply sum_eq_zero
  intro b _
  by_cases hb : w i = w b
  · rw [a.q_same hd b j (by omega),mul_zero]
  · rw [a.q_same hd i b hb,zero_mul]

theorem homotopy (sq : d*d = 0) :
    a.r + (d*(a.h + a.h*a.q) + (a.h + a.h*a.q)*d) = 1 := by
  have he : a.r = a.q - d * (a.h * a.q) := by
    unfold r
    conv => lhs; lhs; rw [q]
    rw [sub_mul,one_mul,add_mul,mul_assoc d,mul_assoc a.h,a.dq sq,mul_zero,add_zero]
  rw [he,add_mul,mul_assoc a.h a.q,a.qd sq,mul_zero,add_zero,mul_add,add_comm (d*a.h),
    add_assoc,← add_assoc (a.q - _),sub_add_cancel,q,sub_add_cancel]

theorem pin (hd : Step w d) (sq : d*d = 0) (hc : Concentrated w d n) :
    Pin w d n a.r := by
  refine ⟨by rw [r,← mul_assoc,a.dq sq,zero_mul],by rw [r,mul_assoc,a.qd sq,mul_zero],
    ⟨a.h + a.h*a.q,?_⟩,?_⟩
  · exact a.homotopy sq
  intro i j hij
  have eq : w i = w j := Classical.byContradiction fun he => hij (a.r_same hd i j he)
  obtain ⟨h1,h2⟩ := a.fixed sq j
  have nz : a.q *ᵥ a.r.col j ≠ 0 := fun hz =>
    hij (congrFun (h2.symm.trans hz) i)
  have kill (v : X → K) (hv : v ∈ LinearMap.range (toLin' d)) :
      a.q *ᵥ v = 0 := by
    obtain ⟨u,rfl⟩ := hv
    exact (mulVec_mulVec u a.q d).trans (by rw [a.qd sq,zero_mulVec])
  have le : n ≤ w j := by
    by_contra hn
    apply nz
    apply kill
    refine hc.2 _ h1 ?_
    intro b hb
    exact a.r_same hd b j (by omega)
  have ge : w i ≤ n := by
    by_contra hn
    obtain ⟨u,_,hu,he⟩ := hc.1 _ h1
    have hz := kill _ he
    rw [mulVec_sub,h2,sub_eq_zero] at hz
    apply hij
    change a.r.col j i = 0
    rw [hz]
    change ∑ b, a.q i b * u b = 0
    apply sum_eq_zero
    intro b _
    by_cases hb : w i = w b
    · rw [hu b (by omega),mul_zero]
    · rw [a.q_same hd i b hb,zero_mul]
  omega

end Lift
end Box

end LieVertices

end
end CommutingLifts
