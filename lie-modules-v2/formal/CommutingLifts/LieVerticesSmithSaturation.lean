module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Integral saturation and the nonzero Smith factors

The parameter k kills the saturation quotient. For k = 1 this
says the image is saturated. The definitions do not require a
choice of rational ambient space or an ordering on the factors.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Submodule

variable {M ι : Type} [AddCommGroup M] {N : Submodule ℤ M} {r : ℕ}

def Bound (k : ℤ) (N : Submodule ℤ M) : Prop :=
  ∀ (x : M) (d : ℤ), d ≠ 0 → d • x ∈ N → k • x ∈ N

abbrev Saturated (N : Submodule ℤ M) := Bound 1 N

theorem saturated_iff :
    Saturated N ↔ ∀ (x : M) (d : ℤ), d ≠ 0 → d • x ∈ N → x ∈ N := by
  simp only [Saturated,Bound,one_smul]

variable (s : Basis.SmithNormalForm N ι r)

theorem nonzero (i : Fin r) : s.a i ≠ 0 := by
  intro h
  have he := s.snf i
  rw [h,zero_smul] at he
  exact s.bN.ne_zero i (Subtype.ext he)

theorem diagonal_dvd {k : ℤ} (hk : Bound k N) (i : Fin r) : s.a i ∣ k := by
  have he : s.a i • s.bM (s.f i) ∈ N := (s.snf i) ▸ (s.bN i).property
  let u : N := ⟨_,hk _ _ (nonzero s i) he⟩
  have hv := s.repr_apply_embedding_eq_repr_smul u (i := i)
  change s.bM.repr (k • s.bM (s.f i)) _ = _ at hv
  rw [map_smul,s.bM.repr_self,smul_apply,Finsupp.single_eq_same,
    smul_eq_mul,mul_one,map_smul,smul_apply,smul_eq_mul] at hv
  exact ⟨_,hv⟩

variable [Fintype ι]

theorem bound_of_diagonal {k : ℤ} (hk : ∀ i, s.a i ∣ k) : Bound k N := by
  intro x d hd hx
  have he : k • x = ∑ j, s.bM.repr x j • (k • s.bM j) := by
    conv_lhs => rw [← s.bM.sum_repr x,smul_sum]
    exact sum_congr rfl fun j _ => smul_comm k _ _
  rw [he]
  apply N.sum_mem
  intro j _
  by_cases hj : j ∈ Set.range s.f
  · obtain ⟨i,rfl⟩ := hj
    obtain ⟨m,hm⟩ := hk i
    rw [hm,mul_comm,mul_smul,← s.snf]
    exact N.smul_mem _ (N.smul_mem _ (s.bN i).property)
  · have hz := s.repr_eq_zero_of_notMem_range ⟨_,hx⟩ hj
    change s.bM.repr (d • x) j = 0 at hz
    rw [map_smul,smul_apply,smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_left hd,zero_smul]
    exact N.zero_mem

theorem bound_iff (k : ℤ) : Bound k N ↔ ∀ i, s.a i ∣ k :=
  ⟨diagonal_dvd s,bound_of_diagonal s⟩

theorem one_iff : Saturated N ↔ ∀ i, (s.a i).natAbs = 1 := by
  rw [Saturated,bound_iff s]
  exact forall_congr' fun i => by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_one,Nat.dvd_one]

theorem two_iff : Bound 2 N ↔ ∀ i, (s.a i).natAbs = 1 ∨ (s.a i).natAbs = 2 := by
  rw [bound_iff s]
  exact forall_congr' fun i => by
    rw [← Int.natAbs_dvd_natAbs]
    exact Nat.dvd_prime Nat.prime_two

end
end CommutingLifts.LieVertices.Smith
