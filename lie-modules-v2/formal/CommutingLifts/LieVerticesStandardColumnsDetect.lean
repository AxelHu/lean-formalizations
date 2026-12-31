module

public import CommutingLifts.LieVerticesStandardColumnsObstruction
public import CommutingLifts.LieVerticesPolytabloidRegular

/-!
# A nonzero column action on the regular simple quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset Dynkin
open scoped Classical

namespace Tableau

private theorem descends {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (L : Submodule R S) (a : R) (x : S) (h : a • x ∉ L) :
    ∃ y : S ⧸ L, a • y ≠ 0 := by
  refine ⟨L.mkQ x, ?_⟩
  rw [← map_smul]
  exact fun he => h ((Submodule.Quotient.mk_eq_zero L).mp he)

private theorem descends_zero {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (L : Submodule R S) (a : R) (h : ∀ x : M, a • x = 0)
    (y : S ⧸ L) : a • y = 0 := by
  obtain ⟨x, rfl⟩ := L.mkQ_surjective y
  rw [← map_smul, show a • x = 0 from Subtype.ext (h x.val), map_zero]

variable {n : ℕ} (t : Tableau n) (K : Type) [Field K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

/-- On the reverse filling the alternator produces a nonzero multiple of
the seed, which itself pairs nontrivially with that filling. -/
theorem alt_detects (h : t.Regular p) : ∃ x : t.SimpleQuot K, t.alt K • x ≠ 0 := by
  let u := t.orbit K t.reverse
  let b := t.pair (t.poly K) u.val
  have hb : b ≠ 0 := by
    unfold b u
    rw [t.reverse_pair, Ne, CharP.cast_eq_zero_iff K p]
    exact t.prime_not_dvd h
  have hs : t.seed K ∉ t.radical K := by
    intro he
    have hz := (t.mem_radical _).mp he u
    apply hb
    exact (dotProduct_comm _ _).trans hz
  have ha : t.alt K • u = b • t.seed K := Subtype.ext (t.alt_smul u.val)
  apply descends (t.specht K) (t.radical K) (t.alt K) u
  rw [ha]
  exact mt ((t.radical K).smul_mem_iff hb).mp hs

variable (u : Tableau n)

theorem alt_zero_quotient (hw : Antitone t.width) (hd : ¬t.Dominates u)
    (y : u.SimpleQuot K) : t.alt K • y = 0 :=
  descends_zero (u.specht K) (u.radical K) _ (t.alt_zero_of_not_dominates K u hw hd) y

theorem dominates_of_embedding (hw : Antitone t.width) (h : t.Regular p)
    (f : t.SimpleQuot K →ₗ[GroupRing K n] u.SimpleQuot K) (hf : Function.Injective f) :
    t.Dominates u := by
  by_contra hd
  obtain ⟨x, hx⟩ := t.alt_detects K p h
  apply hx
  apply hf
  rw [map_smul, map_zero, t.alt_zero_quotient K u hw hd]

end Tableau

end
end CommutingLifts.LieVertices.Polytabloid
