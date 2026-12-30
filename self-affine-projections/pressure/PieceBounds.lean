import BlockCoordinates

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

def Rates.speed (L : Rates) := L.ratio * L.total
def Rates.prefactor (L : Rates) := L.ratio * L.first

theorem Rates.speed_pos (L : Rates) : 0 < L.speed := mul_pos L.ratio_pos L.total_pos
theorem Rates.prefactor_nn (L : Rates) : 0 ≤ L.prefactor :=
  mul_nonneg L.ratio_pos.le L.first_nn

theorem big_piece (hw : WindowLaw row L w c N) (h : L.speed ≤ 1)
    (hN : v ≤ N) (ht : 0 < t) (hbig : t < v-u) :
    l1 (productLaw row) (fun x => piece (w x) N u (v-u-1)) ≤
      L.prefactor * L.speed ^ t := by
  have hx := hw u (v-u-1+1) (by omega)
  refine (piece_mean hx (symbols_independent row _ c) N (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one L.speed_pos.le h (by omega : t ≤ v-u-1)) L.prefactor_nn

theorem any_piece (hw : WindowLaw row L w c N) (h : L.speed ≤ 1)
    (hN : v ≤ N) (hpos : u < v) :
    l1 (productLaw row) (fun x => piece (w x) N u (v-u-1)) ≤ 1 + L.prefactor := by
  have hx := hw u (v-u-1+1) (by omega)
  have ha := active_piece hx (symbols_independent row _ c) N
  have hn : L.ratio ^ (v-u-1+1) * (L.first * L.total ^ (v-u-1)) ≤ L.prefactor := by
    calc
      _ = L.prefactor * L.speed ^ (v-u-1) := by
        rw [Rates.prefactor, Rates.speed, pow_succ, mul_pow]
        ring
      _ ≤ _ := mul_le_of_le_one_right L.prefactor_nn
        (pow_le_one₀ L.speed_pos.le h)
  let f := fun x => piece (w x) N u (v-u-1)
  let a : R := if v-u-1 = 0 then 1 else 0
  have h1 : l1 (productLaw row) (fun _ => a) ≤ 1 := by
    apply l1_le
    intro _
    unfold a
    split <;> simp
  have h2 := (l1_add (productLaw row) (fun _ => a) (fun x => f x-a)).trans
    (add_le_add h1 (ha.trans hn))
  simpa only [add_sub_cancel] using h2

end Scan

end FlagRecovery.Pressure
