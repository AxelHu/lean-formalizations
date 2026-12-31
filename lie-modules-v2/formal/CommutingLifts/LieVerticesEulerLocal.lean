module
public import CommutingLifts.LieVerticesEulerPartition

/-!
# Reading rational traces from modular fixed complexes without lifting any projector
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction Matrix Differential Cancellation
namespace Euler

variable {K : Type} [Field K]

open Flags Flags.Partition Flags.Symmetry Dynkin
open scoped Flags.Partition

variable {n p : ℕ} [Fact p.Prime] {P : Subgroup (Sn n)} (g : Sn n)

variable (hp : IsPGroup p P)

include hp in
theorem paired (x : Letter n) :
    alt P = (-1 : ℚ)^(-degree p P x) * finrank (ZMod p) (localRep (ZMod p) hp).asModule := by
  obtain ⟨a,ha,_⟩ := fixed_rule hp x
  let m := restricted_matching (ZMod p) a ha
  rw [(localRep (ZMod p) hp).asModuleEquiv.finrank_eq]
  exact count m (fun i j => homogeneous (ZMod p) i.val j.val)
    (restricted_square hp (matrix (G := Sn n) (ZMod p)) (square _ _ _))

include hp in
theorem zero_if (hn : 1 ≤ n) (h : ¬ Supported P (Letter n) p) : alt P = 0 := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  rw [paired hp x,(localRep (ZMod p) hp).asModuleEquiv.finrank_eq]
  let := vanishes hp x (ZMod p) h
  rw [Module.finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]

include hp in
theorem prime_value (hn : 1 ≤ n) (h : Supported P (Letter n) p) (ha : Nat.card P = p) :
    alt P = (-1 : ℚ)^(-((n/p : ℕ) : ℤ)) * Counting.localSize p n 1 := by
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  have hz : stabilizer P x = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact h.2.2 g x hg
  have hn' := Marks.letters h
  rw [ha] at hn'
  have hp' := (Fact.out : Nat.Prime p)
  have he := Nat.div_eq_of_eq_mul_right hp'.pos hn'
  have hd : p ∣ n := ⟨_,hn'⟩
  have hs := Marks.sharp hp h (ZMod p) hn (a := 1) (by rw [pow_one,ha])
  have hdg : degree p P x = ((n/p : ℕ) : ℤ) := by
    rw [degree,hz,Chart.rank,Subgroup.index_bot,ha,show Nat.log p p = 1 by simpa using Nat.log_pow hp'.one_lt 1,he,
      Nat.card_eq_fintype_card]
    simp
  rw [paired hp x,hdg,hs,ha,Marks.stair_eq,Counting.localSize,Counting.orbitFactor,
    pow_one,ite_eq_left hd,he]
  simp

end Euler

end LieVertices

end
end CommutingLifts
