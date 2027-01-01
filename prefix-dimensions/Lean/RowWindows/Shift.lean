module
public import RowWindows.Bands

/-!
# Translated observations on triangular runs

A selected time lies in a shrunken test interval. A small displacement
of either sign still reads inside the test. A large positive displacement
forces the entire shrunken interval inside one run, unless the first
boundary spoils the batch. Large negative displacements stay in the exterior.
-/

@[expose] public section
namespace RowWindows.Bands
open Finset

variable {R m : ℕ}

def tri (h : ℕ) : ℕ := h * (h+1) / 2

theorem tri_succ (h : ℕ) : tri (h+1) = tri h + (h+1) := by
  unfold tri
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul h 1 (h+1), Nat.one_mul]
  omega

/-- If the origin lies in run j+1, its first boundary is tri (j+1)-x. -/
structure Start (x j : ℕ) : Prop where
  le : tri j ≤ x
  lt : x < tri (j+1)

theorem long_run {x j T : ℕ} (hs : Start x j) (hx : T*T < x) : T < j+1 := by
  by_contra h
  have he := Nat.mul_self_le_mul_self (Nat.le_of_not_gt h)
  have lt := hs.lt
  unfold tri at lt
  rw [Nat.mul_add (j+1),Nat.mul_one] at lt
  have hj := Nat.mul_le_mul_left (j+1) (show 1 ≤ j+1 by omega)
  rw [Nat.mul_one] at hj
  omega

/-- Two signs are checked on the entire testing interval. In the far
case the same run index works at every time in that interval. -/
theorem translated_band (c : Clocks R) (x j : Fin m → ℕ)
    (hx : ∀ u, Start (x u) (j u)) (i : Fin R) (u : Fin m)
    (ok : u ∉ danger c x (fun z => tri (j z + 1) - x z) i)
    {a b : ℕ} (hb : b*b < c.hi i) :
    (x u ≤ c.lo i ∧ ∀ t, a + c.lo i ≤ t → t + c.lo i < b →
      a ≤ t-x u ∧ t-x u < b ∧ a ≤ t+x u ∧ t+x u < b) ∨
    (b ≤ x u ∧ ∃ h, ∀ t, a + c.lo i ≤ t → t + c.lo i < b →
      t < x u ∧ Start (x u + t) h) := by
  simp only [danger, mem_filter, mem_univ, true_and] at ok
  by_cases h : x u ≤ c.lo i
  · left
    exact ⟨h,by intro t ha ht; omega⟩
  right
  have hhi : c.hi i ≤ x u := by omega
  have ble : b ≤ b*b := by
    by_cases hzero : b = 0
    · simp [hzero]
    · simpa using Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  have hb' : b ≤ x u := by omega
  have ht := long_run (hx u) (hb.trans_le hhi)
  obtain ⟨hs,hf⟩ := hx u
  refine ⟨hb',?_⟩
  by_cases hw : tri (j u+1) - x u ≤ c.lo i
  · refine ⟨j u+1,?_⟩
    intro t ha he
    refine ⟨by omega,by omega,?_⟩
    rw [tri_succ (j u+1)]
    omega
  · have hfar : b ≤ tri (j u+1) - x u := by
      omega
    exact ⟨j u, by intro t ha he; exact ⟨by omega,by omega,by omega⟩⟩

end RowWindows.Bands
