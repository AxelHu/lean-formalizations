module

public import CommutingLifts.LieVerticesSmallWever
public import CommutingLifts.LieVerticesSmallSylow
public import CommutingLifts.LieVerticesCoflagDynkin

/-!
# Projectivity of the actual Lie module

The normalized Dynkin element splits the inclusion in the regular
module when the degree is invertible. In the other direction, the
regular orbit bound and the dimension of the labelled Lie ideal
exclude projectivity of the whole ideal.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Module Submodule

variable {n : ℕ}

theorem dimension (K : Type) [Field K] (hn : 1 ≤ n) :
    finrank K (lie K n) = (n-1).factorial := by
  let : Nonempty (Letter n) := ⟨⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩⟩
  exact Flags.Partition.Path.lie_dimension K hn

theorem nontrivial_lie (K : Type) [Field K] (hn : 1 ≤ n) : Nontrivial (lie K n) := by
  apply Module.nontrivial_of_finrank_pos (R := K)
  rw [dimension K hn]
  exact Nat.factorial_pos _

theorem group_card (n : ℕ) : Nat.card (Sn n) = n.factorial := by
  rw [Sn,Nat.card_perm]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  simp

variable (K : Type) [Field K]

/-- Invertible degree gives an explicit retraction by right multiplication. -/
theorem normalized_projective (hn : 1 ≤ n) (hk : (n : K) ≠ 0) :
    Module.Projective (GroupRing K n) (lie K n) := by
  let w := omegaElement K n
  let e := (n : K)⁻¹ • w
  have hw : w ∈ lie K n := mem_span_singleton_self w
  have he : e ∈ lie K n := (lie K n).smul_of_tower_mem _ hw
  have hs : w * e = w := by
    change omegaElement K n * ((n : K)⁻¹ • omegaElement K n) = _
    rw [Algebra.mul_smul_comm, dynkin_square K hn, inv_smul_smul₀ hk]
  let π := (LinearMap.mulRight (GroupRing K n) e).codRestrict (lie K n)
    (fun a => (lie K n).smul_mem a he)
  have hr : π.comp (lie K n).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨a,ha⟩ := mem_span_singleton.mp x.property
    apply Subtype.ext
    change a * w = x.val at ha
    change x.val * e = x.val
    rw [← ha,mul_assoc,hs]
  exact Module.Projective.of_split _ _ hr

theorem lie_sylow_divides (p : ℕ) [Fact p.Prime] [CharP K p]
    (J : Submodule (GroupRing K n) (GroupRing K n))
    (hJ : Module.Projective (GroupRing K n) J) :
    p ^ n.factorial.factorization p ∣ finrank K J := by
  rw [← group_card]
  exact sylow_divides p J hJ

theorem projective_iff (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) :
    Module.Projective (GroupRing K n) (lie K n) ↔ ¬ p ∣ n := by
  constructor
  · intro hj hd
    have pp : Nat.Prime p := Fact.out
    have h := lie_sylow_divides K p (lie K n) hj
    rw [dimension K hn,pp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at h
    have h₁ := (pp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp hd
    have he : n.factorial = n * (n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => exact Nat.factorial_succ n
    rw [he,Nat.factorization_mul (Nat.ne_of_gt hn) (Nat.factorial_ne_zero _), add_apply] at h
    omega
  · intro h
    exact normalized_projective K hn (mt (CharP.cast_eq_zero_iff K p n).mp h)

end
end CommutingLifts.LieVertices.Small
