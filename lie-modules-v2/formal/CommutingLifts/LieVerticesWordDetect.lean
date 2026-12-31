module
public import CommutingLifts.LieVerticesWordMirror

/-!
# The reflected cut detects exactly the Tate quotient on an actual Lie ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Word

open MonoidAlgebra Dynkin Actual

variable {n : ℕ} {a b : Letter n} {z : Sn n}
    {K : Type} [Field K] [CharP K 2]


open Involution
def observe (z : Sn n) : lie K n →ₗ[K] (List (Letter n) → K) :=
  (diagonal z).comp (readLie K n)

namespace Exchange

variable (h : Exchange z a b)

omit [CharP K 2] in
theorem paired_vec {i : Fork a b} (hi : h.turn i = i) :
    i.vec K = paired K z (a :: i.x) := by
  change bracket _ (comb K (b :: i.y)) = bracket _ (comb K ((a :: i.x).map z))
  rw [List.map_cons,h.first,← (h.fixed i).mp hi]

theorem diag_fixed {i : Fork a b} (hi : h.turn i = i) :
    diagonal z (i.vec K) = value (comb K (a :: i.x) + comb K (b :: i.y)) := by
  rw [h.paired_vec hi,diagonal_pair h.square,List.map_cons,h.first,← (h.fixed i).mp hi]

theorem read_fixed (i j : Fork a b) (hi : h.turn i = i) (hj : h.turn j = j) :
    diagonal z (j.vec K) (a :: i.x) = if j = i then 1 else 0 := by
  rw [h.diag_fixed hj]
  have hd := j.all.symm.nodup (distinct n)
  have hne : a ∉ b :: j.y := by
    exact fun hc => (List.nodup_append.mp hd).2.2 a (by simp) a hc rfl
  have hz : atWord (a :: i.x) (comb K (b :: j.y)) = 0 := by
    by_contra he
    exact hne ((perm_of_at (comb_mem _) he).mem_iff.mp (List.mem_cons_self ..))
  change atWord (a :: i.x) (comb K (a :: j.x) + comb K (b :: j.y)) = _
  have he : j.x = i.x ↔ j = i := by
    refine ⟨fun e => Cut.ext e ?_,fun e => congrArg Cut.x e⟩
    rw [(h.fixed j).mp hj,(h.fixed i).mp hi,e]
  rw [map_add,hz,add_zero,comb_first a _ _ hd.of_append_left.notMem]
  simp only [he]

include h in
theorem kernel_exact (hn : 1 ≤ n) (u : lie K n) (hu : act K _ _ z u = u) :
    observe z u = 0 ↔ u ∈ LinearMap.range (delta K _ z) := by
  constructor
  · intro hu0
    obtain ⟨f,v,e⟩ := h.fixed_sum hn hu
    have hf (i : Fork a b) (hi : h.turn i = i) : f i = 0 := by
      have he : diagonal z (readLie K n u) = 0 := hu0
      rw [e,map_add,kills hn h.square,add_zero,map_sum] at he
      have hc := congrFun he (a :: i.x)
      rw [Finset.sum_apply, sum_eq_single_of_mem (s := univ.filter (fun j => h.turn j = j)) i (mem_filter.mpr ⟨mem_univ _,hi⟩)] at hc
      · rw [map_smul,Pi.smul_apply,h.read_fixed _ _ hi hi,ite_eq_left rfl,smul_eq_mul,mul_one] at hc
        exact hc
      · intro j hj hij
        rw [map_smul,Pi.smul_apply,h.read_fixed i j hi (mem_filter.mp hj).2,
          ite_eq_right hij,smul_zero]
    refine ⟨v,faithful ?_⟩
    rw [e,sum_eq_zero (fun i hi => by rw [hf i (mem_filter.mp hi).2,zero_smul]),zero_add]
  · rintro ⟨v,rfl⟩
    exact kills hn h.square v

end Exchange

end Word

end LieVertices

end
end CommutingLifts
