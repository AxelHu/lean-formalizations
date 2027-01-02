module
public import TriplePrice.LeadingFour
public import TriplePrice.MinorBound

/-!
# From the fourth-root tensors to their two ordered profiles

A common residue parameter works for both contractions. The output
contains the actual minor divisibilities, including the sharp witness
at each order. The price rule for pairs is a separate input.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Four

open Matrix

def d0 : Vec ℕ := ![0,1,3,4]
def d2 : Vec ℕ := ![0,1,2,3]

theorem d0_mono : Monotone d0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (not_le_of_gt (by decide) h)

theorem d2_mono : Monotone d2 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (not_le_of_gt (by decide) h)

variable {A K : Type*} [CommRing A] [Field K]

theorem corners (M : Mat K) (h : ∀ j, minors M j ≠ 0) (k : ℕ) (hk : k ≤ 4)
    (hpos : 0 < k) :
    (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
  have he : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · rw [det_fin_one]
    exact h 0
  · have hm : Fin.castLE hk = ![0,1] := by funext j; fin_cases j <;> rfl
    rw [hm]
    exact h 1
  · have hm : Fin.castLE hk = ![0,1,2] := by funext j; fin_cases j <;> rfl
    rw [hm]
    exact h 2
  · have hm : Fin.castLE hk = id := by funext j; rfl
    rw [hm]
    exact h 3

theorem path_surrounded (i t : A) (hi : i^2 = -1) :
    mix t (fun y => newton i * path i y * (newton i)ᵀ) =
      weighted (i-1) d0 (mix t (residual0 i)) := by
  rw [mix_surround _ _ _ _ (path_normal i hi)]
  have hd : pathDiag i = (fun j => (i-1)^d0 j) := by
    funext j
    fin_cases j <;> simp [pathDiag, d0]
  rw [hd]
  rfl

theorem twist_surrounded (i t : A) (hi : i^2 = -1) :
    mix t (fun y => delta * twist i y * deltaᵀ) =
      weighted (i-1) d2 (mix t (residual2 i)) := by
  rw [mix_surround _ _ _ _ (twist_normal i hi)]
  have hd : twistDiag i = (fun j => (i-1)^d2 j) := by
    funext j
    fin_cases j <;> simp [twistDiag, d2]
  rw [hd]
  rfl

theorem profiles [CharP K 2] (f : A →+* K) (i t : A) (hi : i^2 = -1)
    (hroot : f i = 1) (ht : f t ≠ 0) (ht1 : f t + 1 ≠ 0)
    (ht2 : f t ^ 2 + f t + 1 ≠ 0) :
    SharpMinors f (i-1) d0 (mix t (fun y => newton i * path i y * (newton i)ᵀ)) ∧
    SharpMinors f (i-1) d2 (mix t (fun y => delta * twist i y * deltaᵀ)) := by
  rw [path_surrounded i t hi, twist_surrounded i t hi]
  have h := both_pencils f i t hroot ht ht1 ht2
  exact ⟨leading_certificate _ _ _ _ d0_mono (corners _ fun j => (h j).1),
    leading_certificate _ _ _ _ d2_mono (corners _ fun j => (h j).2)⟩

end TriplePrice.Four
