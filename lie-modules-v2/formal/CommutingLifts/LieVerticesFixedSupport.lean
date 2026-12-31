module
public import CommutingLifts.LieVerticesBlockChart

/-!
# The support of a critical invariant flag forces a free elementary abelian action
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags
namespace Partition

variable {G X : Type} [Group G] [MulAction G X]

open Subgroup

variable {P : Subgroup G}

theorem fixes_all (y : Sections P X) (a : X) {g : P}
    (h : ∀ u : P, u⁻¹*g*u ∈ block a y.val) (i : X) : g • i = i := by
  obtain ⟨u,hu⟩ := transitive y a i
  have k := (block_move a y.val u (g*u)).mp (by rw [← mul_assoc]; exact h u)
  rw [mul_smul] at k
  apply (fixed y g i).mp
  exact y.val.val.trans (y.val.val.symm (move y.val g hu)) (y.val.val.trans
    (y.val.val.symm k) hu)

variable [Finite P] {p : ℕ} [hp : Fact p.Prime] (grp : IsPGroup p P)

include grp in
theorem translates_radical {g : P} (hg : Radical g) (u : P) : Radical (u⁻¹*g*u) := by
  intro K hK
  have := grp.isNilpotent
  have hn : K.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ hK
  simpa using hn.conj_mem g (hg _ hK) u⁻¹

include grp in
theorem radical_pow (g : P) : Radical (g ^ p) := by
  intro K hK
  have := grp.isNilpotent
  have : K.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ hK
  have eq : Nat.card (P ⧸ K) = p := (grp.isCoatom_iff_index_eq_prime).mp hK
  rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_pow,← eq]
  exact pow_card_eq_one'

include grp in
theorem radical_comm (g h : P) : Radical ((g*h)*(h*g)⁻¹) := by
  intro K hK
  have := grp.isNilpotent
  have : K.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ hK
  have eq : Nat.card (P ⧸ K) = p := (grp.isCoatom_iff_index_eq_prime).mp hK
  have := isCyclic_of_prime_card eq
  have he : (g : P ⧸ K) * (h : P ⧸ K) = (h : P ⧸ K) * (g : P ⧸ K) := by
    let _ : CommGroup (P ⧸ K) := IsCyclic.commGroup
    exact mul_comm _ _
  rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
    QuotientGroup.mk_mul,QuotientGroup.mk_mul,he,mul_inv_cancel]

def Supported (P : Subgroup G) (X : Type) [MulAction G X] (p : ℕ) :=
  (∀ g h : P, g*h = h*g) ∧ (∀ g : P, g ^ p = 1) ∧
  ∀ (g : P) (x : X), g • x = x → g = 1

variable [FaithfulSMul G X]

include grp in
theorem supported (y : Sections P X) (a : X) (hr : ∀ g, Radical g → g ∈ block a y.val) :
    Supported P X p := by
  have id (g : P) (h : ∀ u : P, u⁻¹*g*u ∈ block a y.val) : g = 1 := by
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    exact fun x => (fixes_all y a h x).trans (one_smul G x).symm
  have he (g : P) (hg : Radical g) : g = 1 :=
    id g fun u => hr _ (translates_radical grp hg u)
  have comm (g h : P) : g*h = h*g := mul_inv_eq_one.mp (he _ (radical_comm grp g h))
  refine ⟨comm,fun g => he _ (radical_pow grp g),?_⟩
  intro g x hx
  obtain ⟨v,hv⟩ := transitive y a x
  have ht : y.val.val ((g*v) • a) x := by
    rw [mul_smul]
    simpa only [hx] using move y.val g hv
  have hg := (block_move a y.val v (g*v)).mpr
    (y.val.val.trans hv (y.val.val.symm ht))
  apply id g
  intro u
  rw [mul_assoc,comm g u,inv_mul_cancel_left]
  rwa [comm g v,inv_mul_cancel_left] at hg

end Partition
end Flags

end LieVertices

end
end CommutingLifts
