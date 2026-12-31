module

public import CommutingLifts.LieVerticesYoungCounit
public import CommutingLifts.LieVerticesWordSupport

/-!
# The coefficient-level unshuffle recursion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A B K : Type} [Field K]

theorem entry_prefix (a b c : A) (u v : List A) (t : Square K A) :
    entry (a::u) (b::v) (delta (X K c) * t) =
      (if c = a then entry u (b::v) t else 0) +
      (if c = b then entry (a::u) v t else 0) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hf hg =>
    rw [mul_add,map_add,hf,hg,map_add,map_add]
    split_ifs <;> abel
  | tmul y z =>
    rw [delta_X,add_mul,map_add,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul,one_mul,entry_pair,entry_pair,
      coeff_prefix,coeff_prefix b,entry_pair,entry_pair]
    split_ifs <;> simp

theorem entry_rec (a b : A) (u v : List A) (z : W K A) :
    entry (a::u) (b::v) (delta z) = entry u (b::v) (delta (tailAt a z)) +
      entry (a::u) v (delta (tailAt b z)) := by
  induction z using on_cons with
  | one =>
    rw [tail_one,tail_one,map_zero,map_zero,map_zero,add_zero,
      map_one (delta (K := K) (A := A)),Algebra.TensorProduct.one_def,
      entry_pair,coeff_one,ite_eq_right (by simp),zero_mul]
  | cons c z _ =>
    rw [map_mul delta,entry_prefix,tail_prefix,tail_prefix]
    split_ifs <;> simp
  | add _ _ hu hv => simp only [map_add,hu,hv]; abel
  | smul _ _ ih => simp only [map_smul,ih,smul_add]

/-- The two letters may have equal images. Both choices of side are counted. -/
theorem unshuffle (f : A → B) (u v : List A) (z : W K A) (t : W K B)
    (h : ∀ w, w.Perm (u ++ v) → atWord w z = atWord (w.map f) t) :
    entry u v (delta z) = entry (u.map f) (v.map f) (delta t) := by
  induction u generalizing v z t with
  | nil =>
    rw [List.map_nil,left_empty,left_empty]
    exact h v (List.Perm.refl _)
  | cons a u ihu =>
    induction v generalizing z t with
    | nil =>
      rw [List.map_nil,right_empty,right_empty]
      exact h _ (by rw [List.append_nil])
    | cons b v ihv =>
      rw [List.map_cons,List.map_cons,entry_rec,entry_rec]
      congr 1
      · apply ihu
        intro w hw
        rw [tail_coeff,tail_coeff]
        exact h (a::w) (hw.cons a)
      apply ihv
      intro w hw
      rw [tail_coeff,tail_coeff]
      exact h (b::w) ((hw.cons b).trans List.perm_middle.symm)

theorem shuffle_support {s : List A} {z : W K A} (hz : z ∈ rearrangements K s)
    (u v : List A) (h : ¬ (u ++ v).Perm s) : entry u v (delta z) = 0 := by
  have he := unshuffle id u v z (0 : W K A) (by
    intro w hw
    rw [map_zero]
    by_contra hn
    exact h (hw.symm.trans (perm_of_at hz hn)))
  rwa [map_zero,map_zero] at he

end
end CommutingLifts.LieVertices.Young
