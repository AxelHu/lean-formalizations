import StationaryWindows
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample
variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d n m k j b l s : ℕ} {c : C} {p : Law C}

def iid (p : Law C) (d : ℕ) := productLaw (homogeneous p d)

def grab (c : C) (y : Stream C d) (s b : ℕ) : Stream C b :=
  fun i => if h : s+i.val < d then y ⟨_,h⟩ else c

omit [Fintype C] in
theorem grab_append (c : C) (u : Stream C m) (v : Stream C n) :
    grab c (Fin.append u v) 0 m = u := by
  funext i
  rw [grab, dif_pos (by omega)]
  simpa only [Nat.zero_add] using Fin.append_left u v i

theorem iid_append (p : Law C) (u : Stream C m) (v : Stream C n) :
    (iid p (m+n)).p (Fin.append u v) = (iid p m).p u * (iid p n).p v := by
  change (∏ i, p.p (Fin.append u v i)) = (∏ i, p.p (u i)) * ∏ i, p.p (v i)
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem prefix_mean (p : Law C) (c : C) (f : Stream C b → R) (hb : b ≤ d) :
    mean (iid p d) (fun y => f (grab c y 0 b)) = mean (iid p b) f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hb
  unfold mean
  rw [← Equiv.sum_comp (Fin.appendEquiv b n), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  change (∑ v, (iid p (b+n)).p (Fin.append u v) •
    f (grab c (Fin.append u v) 0 b)) = _
  simp only [grab_append, iid_append, ← sum_smul, ← mul_sum, Law.total, mul_one]

def roll (d s : ℕ) : Equiv.Perm (Fin d) :=
  if h : s < d then
    haveI : NeZero d := ⟨by omega⟩
    Equiv.addRight (⟨s,h⟩ : Fin d)
  else Equiv.refl _

theorem roll_index (i : Fin d) (h : s+i.val < d) : (roll d s i).val = s+i.val := by
  haveI : NeZero d := ⟨by omega⟩
  rw [roll,dif_pos (by omega)]
  change (i + (⟨s,by omega⟩ : Fin d)).val = _
  rw [Fin.val_add]
  simp only [Nat.add_comm i.val, Nat.mod_eq_of_lt h]

omit [Fintype C] in
theorem grab_roll (c : C) (y : Stream C d) (h : s+b ≤ d) :
    grab c y s b = grab c (y ∘ roll d s) 0 b := by
  funext i
  rw [grab, grab, dif_pos (by omega), dif_pos (by omega), Function.comp_apply]
  apply congrArg y
  apply Fin.ext
  rw [roll_index _ (by dsimp; omega)]
  simp

theorem window_mean (p : Law C) (c : C) (f : Stream C b → R) (h : s+b ≤ d) :
    mean (iid p d) (fun y => f (grab c y s b)) = mean (iid p b) f := by
  simp only [grab_roll c _ h]
  exact (reindex_mean p (roll d s) (fun y => f (grab c y 0 b))).trans
    (prefix_mean p c f (by omega))

end Scan

end FlagRecovery.Pressure
