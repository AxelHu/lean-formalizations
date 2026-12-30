import ObservationTest

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

/-- The left part includes the entire crossing piece. -/
def leading (z : R) (I : Stream C d → R) (w : Stream C d → ℕ → ℕ → R)
    (N u v : ℕ) (x : Stream C d) :=
  z ^ v * I x * product (w x) 0 u * piece (w x) N u (v-u-1)

def ending (z : R) (F : Stream C d → R) (w : Stream C d → ℕ → ℕ → R)
    (v j : ℕ) (x : Stream C d) :=
  z ^ (j-v) * product (w x) v (j-v) * F x

def bridge (z : R) (I F : Stream C d → R) (w : Stream C d → ℕ → ℕ → R)
    (N m j u v : ℕ) : Stream C d → R :=
  if u ≤ m ∧ m < v ∧ v ≤ j then
    fun x => leading z I w N u v x * ending z F w v j x
  else 0

omit [Fintype C] in
theorem cut_expansion (z : R) (I F : Stream C d → R) (w : Stream C d → ℕ → ℕ → R)
    (hm : m < j) (hj : j ≤ N) :
    observed z I F w j =
      ∑ i : Fin (N+1), ∑ k : Fin (N+1), bridge z I F w N m j i.val k.val := by
  funext x
  let p : Fin (N+1) := ⟨m,by omega⟩
  let q : Fin (N+1) := ⟨j,by omega⟩
  have eq := at_cut (w x) N 0 p q (Fin.zero_le _) (by dsimp [p,q]; omega)
  change whole (w x) 0 j = _ at eq
  rw [whole, if_pos (Nat.zero_le _), Nat.sub_zero] at eq
  rw [observed, eq, mul_sum, sum_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_apply]
  apply sum_congr rfl
  intro k _
  change ends z I F j x * (if i ≤ p ∧ p < k then
    whole (w x) 0 i.val * part (w x) N i.val k.val * whole (w x) k.val j else 0) = _
  have cross : (i ≤ p ∧ p < k) ↔ (i.val ≤ m ∧ m < k.val) := Iff.rfl
  by_cases h : i.val ≤ m ∧ m < k.val
  · rw [if_pos (cross.mpr h), whole, if_pos (Nat.zero_le _), Nat.sub_zero, part,
        if_pos (by omega), whole]
    by_cases he : k.val ≤ j
    · rw [if_pos he, bridge, if_pos ⟨h.1,h.2,he⟩, leading, ending, ends]
      conv_lhs => rw [show z^j = z^k.val * z^(j-k.val) by
        rw [← pow_add, Nat.add_sub_of_le he]]
      ring
    rw [if_neg he, mul_zero, mul_zero, bridge, if_neg (by tauto)]
    rfl
  rw [if_neg (mt cross.mp h), mul_zero, bridge, if_neg (by tauto)]
  rfl

theorem past_leading (hw : WindowLaw row L w c N) (huv : u < v) (hv : v ≤ N)
    (hI : inside 0 l I) (hl : l ≤ v) (z : R) :
    past v (leading z I w N u v) := by
  have h0 := inside_past hI hl
  have h1 := inside_past (product_inside (n := u) (l := 0) hw (by omega))
    (show 0+u ≤ v by omega)
  have h2 := inside_past (piece_inside (n := v-u-1) (l := u) hw (by omega))
    (show u+(v-u-1+1) ≤ v by omega)
  intro x y
  have e1 := h1 x y
  have e2 := h2 x y
  dsimp only at e1 e2
  rw [leading, leading, h0 x y, e1, e2]

theorem future_ending (hw : WindowLaw row L w c N) (hj : j ≤ N)
    (hF : inside (j-l) (j+l) F) (hl : v ≤ j-l) (z : R) :
    future v (ending z F w v j) := by
  have h0 := inside_future hF hl
  have h1 := inside_future (product_inside (n := j-v) (l := v) hw (by omega)) le_rfl
  intro x y
  have e := h1 x y
  dsimp only at e
  rw [ending, ending, e, h0 x y]

end Scan

end FlagRecovery.Pressure
