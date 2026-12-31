module
public import CommutingLifts.LieVerticesDynkinAction
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Field.ZMod

/-!
# An actual nonzero projective retract in the Lie left ideal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Submodule

variable {A K : Type*} [Ring A] [Field K]

def HasProjective (I : Submodule A A) : Prop :=
  ∃ J : Submodule A A, Nontrivial J ∧ Module.Projective A J ∧
    ∃ h : J ≤ I, ∃ s : I →ₗ[A] J, s.comp (inclusion h) = LinearMap.id

theorem retract_idempotent {I : Submodule A A} {e : A} (he : e ∈ I)
    (hi : IsIdempotentElem e) (hn : e ≠ 0) : HasProjective I := by
  let J := span A {e}
  have h : J ≤ I := (span_singleton_le_iff_mem ..).mpr he
  let π : A →ₗ[A] J := (LinearMap.mulRight A e).codRestrict J fun a =>
    mem_span_singleton.mpr ⟨a, rfl⟩
  have hs : π.comp J.subtype = LinearMap.id := by
    ext x
    obtain ⟨a, ha⟩ := mem_span_singleton.mp x.property
    change x.val * e = x.val
    change a * e = x.val at ha
    rw [← ha, mul_assoc, hi.eq]
  refine ⟨J, ?_, Module.Projective.of_split _ _ hs, h, π.comp I.subtype, ?_⟩
  · exact ⟨⟨⟨e, mem_span_singleton_self e⟩, 0, fun h0 => hn (congrArg Subtype.val h0)⟩⟩
  · exact hs

variable [Algebra K A] {V : Type*} [AddCommGroup V] [Module K V]

/-- No radical test or simple-module classification is needed here. -/
theorem idempotent_of_entry [StablePowers A] (ρ : A →ₐ[K] Module.End K V)
    {w g : A} {x : V} {c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (he : ρ (g * w) x = c • x) : ∃ e ∈ span A {w}, IsIdempotentElem e ∧ e ≠ 0 := by
  let u := g * w
  have hp (m : ℕ) : ρ (u^m) x = c^m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, show ρ u x = _ from he,
        smul_smul, pow_succ]
  obtain ⟨n, y, hy⟩ := StablePowers.obtain_inverse u
  refine ⟨_, ?_, hy.projector, ?_⟩
  swap
  · intro hz
    have hz' : u^(n+1) = 0 := by simpa only [hz, zero_mul] using hy.left.symm
    have hpow := hp (n+1)
    rw [hz', map_zero, LinearMap.zero_apply] at hpow
    exact smul_ne_zero (pow_ne_zero _ hc) hx hpow.symm
  · apply mem_span_singleton.mpr
    refine ⟨y * u^n * g, ?_⟩
    change _ * w = y * u^(n+1)
    rw [mul_assoc, mul_assoc, pow_succ]

theorem projective_of_entry [StablePowers A] (ρ : A →ₐ[K] Module.End K V)
    {w g : A} {x : V} {c : K} (hx : x ≠ 0) (hc : c ≠ 0)
    (he : ρ (g * w) x = c • x) : HasProjective (span A {w}) := by
  obtain ⟨e, he, hi, hn⟩ := idempotent_of_entry ρ hx hc he
  exact retract_idempotent he hi hn

namespace Dynkin

def lie (K : Type*) [Field K] (n : ℕ) : Submodule (GroupRing K n) (GroupRing K n) :=
  span _ {omegaElement K n}

variable {n b : ℕ}

theorem pair_projective (hn : 5 ≤ n) (hb : b ≤ n) (ht : b = 4 ∨ b = 8)
    (hc : entry K n b ≠ 0) : HasProjective (lie K n) := by
  let : StablePowers (GroupRing K n) := group_ring_regular K n
  exact projective_of_entry (pairRep K n) (pair_nonzero K ht) hc (pair_operator K hn hb ht)

theorem hook_projective (hn : 4 ≤ n) (hc : hookEntry K n ≠ 0) :
    HasProjective (lie K n) := by
  let : StablePowers (GroupRing K n) := group_ring_regular K n
  exact projective_of_entry (pointRep K n) (hook_nonzero K) hc (hook_operator K hn)

theorem from_eight (K : Type*) [Field K] (hn : 8 ≤ n) :
    HasProjective (lie K n) :=
  pair_projective (by omega) hn (Or.inr rfl) (by rw [tabloid_unit _ _ hn]; exact one_ne_zero)

theorem eight : HasProjective (lie (ZMod 2) 8) := from_eight _ le_rfl

theorem projective_at_prime (p : ℕ) [Fact p.Prime] (hn : 5 ≤ n) (hd : p ∣ n)
    (K : Type*) [Field K] [CharP K p] : HasProjective (lie K n) := by
  by_cases h₂ : p = 2
  · subst p
    by_cases h₈ : 8 ≤ n
    · exact from_eight _ h₈
    have h₆ : n = 6 := by omega
    subst n
    apply hook_projective (by decide)
    rw [hook_six, neg_ne_zero]
    have hne : ¬2 ∣ 9 := by decide
    simpa using mt (CharP.cast_eq_zero_iff K 2 9).mp hne
  · apply pair_projective hn (b := 4) (by omega) (Or.inl rfl)
    rw [tabloid_linear _ n hn, (CharP.cast_eq_zero_iff K p n).mpr hd]
    have hne : ¬ p ∣ 2 := fun h' =>
      h₂ (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two |>.mp h')
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp hne

end Dynkin

end LieVertices

end
end CommutingLifts
