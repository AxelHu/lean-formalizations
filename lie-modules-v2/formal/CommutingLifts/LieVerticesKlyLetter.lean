module

public import CommutingLifts.LieVerticesDynkin

/-!
# Adjacent letters and the inverse Dynkin cycles
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {n i j k : ℕ}

/-- The value at a position, extending the permutation by the identity. -/
def atPos (g : Sn n) (i : ℕ) : ℕ := Perm.ofSubtype g i

theorem one_pos (i : ℕ) : atPos (1 : Sn n) i = i := by
  rw [atPos,map_one,Perm.one_apply]

theorem mul_pos (g h : Sn n) (i : ℕ) : atPos (g*h) i = atPos g (atPos h i) := by
  rw [atPos,map_mul,Perm.mul_apply]; rfl

theorem injective_pos (g : Sn n) : Function.Injective (atPos g) :=
  (Perm.ofSubtype g).injective

theorem pos_mem (g : Sn n) (hi : i ∈ Icc 1 n) : atPos g i ∈ Icc 1 n := by
  rw [atPos,Perm.ofSubtype_apply_of_mem g hi]
  exact (g ⟨i,hi⟩).property

theorem neighbours (g : Sn n) (hi : i ∈ Ico 1 n) :
    (1 ≤ atPos g i ∧ atPos g i ≤ n) ∧
    (1 ≤ atPos g (i+1) ∧ atPos g (i+1) ≤ n) ∧ atPos g i ≠ atPos g (i+1) := by
  rw [mem_Ico] at hi
  exact ⟨mem_Icc.mp (pos_mem g (mem_Icc.mpr (by omega))),
    mem_Icc.mp (pos_mem g (mem_Icc.mpr (by omega))),
    fun he => Nat.ne_of_lt (Nat.lt_succ_self _) (injective_pos g he)⟩

def peak (g : Sn n) (i : ℕ) : ℕ := max (atPos g i) (atPos g (i+1))

theorem peak_mem (g : Sn n) (hi : i ∈ Ico 1 n) : peak g i ∈ Ioc 1 n := by
  obtain ⟨ha,hb,hab⟩ := neighbours g hi
  rw [mem_Ioc,peak]
  omega

def raiseAt (j a : ℕ) : ℕ :=
  if a = j then 1 else if a < j then a+1 else a

theorem rotate_inverse (h : 1 ≤ j ∧ j ≤ n) (ha : 1 ≤ i) :
    atPos (cycle n j)⁻¹ i = raiseAt j i := by
  apply injective_pos (cycle n j)
  rw [← mul_pos,mul_inv_cancel,one_pos,atPos,cycle_apply h,raiseAt,turn]
  split_ifs <;> omega

theorem rotate_left (h : 1 ≤ j ∧ j ≤ n) (g : Sn n) (hi : 1 ≤ atPos g i) :
    atPos ((cycle n j)⁻¹ * g) i = raiseAt j (atPos g i) := by
  rw [mul_pos,rotate_inverse h hi]

end
end CommutingLifts.LieVertices.Kly
