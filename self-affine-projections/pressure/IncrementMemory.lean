import OrdinaryIncrements

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample
variable {C : Type*} [Fintype C] {p : Law C} {c : C}
  {x r a G β σ κ η D A δ : ℝ} {d j i s k b n l : ℕ} {f : Sequence C}

omit [Fintype C] in
theorem inputs_read (c : C) (f : Sequence C) (hi : i < n) (hb : i+b ≤ n)
    (hd : l+n ≤ d) :
    Reads (symbols d (l+n) c) (Ico i (i+b))
      (fun y => inputs f c y (l+(n-1-i)) b) := by
  intro y z h
  apply congrArg (f b)
  funext a
  rw [grab, grab, dif_pos (by omega), dif_pos (by omega)]
  let j := l+(n-1-i)+1-b+a.val
  let j' : Fin d := ⟨j,by dsimp [j]; omega⟩
  have he : reverseAt (l+n) j'.val ∈ Ico i (i+b) := by
    rw [mem_Ico, reverseAt]
    dsimp [j',j]
    split <;> omega
  have he' := h (reverseAt (l+n) j'.val) he
  rw [symbol_at, symbol_at] at he'
  exact he'

theorem inputs_change (mem : Increments p x r f) (c : C) (hj : j < d) (hb : b ≤ j) :
    l1 (iid p d) (fun y => inputs f c y j (b+1) - inputs f c y j b)
      ≤ 2*x*r^(3*(b+1)) := by
  let g := fun y : Sample.Stream C (b+1) => ‖f (b+1) y - f b (eraseHead y)‖
  have eq := window_mean p c g (show j+1-(b+1)+(b+1) ≤ d by omega)
  simp only [g,grab_more,show j+1-(b+1)+1 = j+1-b by omega] at eq
  exact eq.le.trans (mem.decay b)

theorem block_memory (mem : Increments p x r f) (c : C) (hd : l+n ≤ d) :
    Memory (iid p d) (symbols d (l+n) c) x r (inputs f c) l n := by
  constructor
  · exact fun _ _ _ => mem.zero _
  · exact fun _ _ hi hb => inputs_read c f hi hb hd
  · exact fun _ _ _ _ _ => mem.sup _ _
  · intro i b hi
    exact inputs_change mem c (by omega) (by omega)

theorem increment_family (mem : Increments p x r f) (c : C) :
    Family p c x r (arrange f c) cycle := by
  constructor
  · intro n l j h
    exact block_memory mem c (by unfold sampleSize; omega)
  · intro n y i hi k hk
    exact roll_inputs f c y (by unfold sampleSize; omega) hk
  exact fun n k hk => ordinary_same f c p hk

end Scan

end FlagRecovery.Pressure
