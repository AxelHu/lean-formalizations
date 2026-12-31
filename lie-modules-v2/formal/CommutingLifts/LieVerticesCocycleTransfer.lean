module
public import CommutingLifts.LieVerticesCocycles

/-!
# Integral cocycle bounds on induced lattices, Sylow transfer and localization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cocycles

variable {G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
    (ρ : Representation ℤ G M) {P : Subgroup G}
    (σ : Representation ℤ P N) {r : ℤ}

/-- Shapiro on coboundary witnesses. -/
theorem induced (h : Bound σ r) : Bound (Norms.act σ) r := by
  intro c hc
  let d := fun t : P => (c t.val).val 1
  have hd : Cocycle σ d := by
    intro a b
    have he := congrArg (Norms.atOne σ) (hc a.val b.val)
    change (c (a.val*b.val)).val 1 = (c a.val).val 1 + (c b.val).val (1*a.val) at he
    rw [one_mul, ← mul_one a.val, (c b.val).property] at he
    simpa [d] using he
  obtain ⟨v,hv⟩ := h d hd
  let w := fun g : G => r • (c g).val 1 + v
  have hw : w ∈ Norms.induced σ := by
    intro a g
    have he : (c (a.val*g)).val 1 = (c a.val).val 1 + (c g).val (1*a.val) :=
      congrArg (Norms.atOne σ) (hc a.val g)
    have h0 : (c g).val (1*a.val) = σ a ((c g).val 1) := by
      rw [one_mul, ← (c g).property, mul_one]
    rw [h0] at he
    unfold w
    have ha : r • (c a.val).val 1 = σ a v - v := (hv a).symm
    rw [he, smul_add, map_add, map_zsmul, ha]
    abel
  refine ⟨⟨w,hw⟩, ?_⟩
  intro g
  apply Subtype.ext
  funext t
  have he : (c (t*g)).val 1 = (c t).val 1 + (c g).val (1*t) :=
    congrArg (Norms.atOne σ) (hc t g)
  rw [one_mul] at he
  change w (t*g) - w t = r • (c g).val t
  unfold w
  rw [he, smul_add]
  abel

variable [Fintype G]

/-- Transfer needs only a solution on the subgroup. -/
theorem transfer {c : G → M} (hc : Cocycle ρ c) (v : M)
    (hv : ∀ a : P, ρ a.val v - v = r • c a.val) :
    ∃ y : M, ∀ g, ρ g y - y = ((P.index : ℤ) * r) • c g := by
  let f := fun g => ρ g v - r • c g
  have he (g t : G) : ρ g (f t) = f (g*t) + r • c g := by
    unfold f
    rw [map_sub, map_zsmul, hc, smul_add, map_mul, mul_apply_eq_comp]
    abel
  have hf (g : G) (a : P) : f (g*a.val) = f g := by
    have h : f a.val = v := by
      unfold f
      rw [← hv, sub_sub_cancel]
    have e := he g a.val
    rw [h] at e
    exact (eq_sub_iff_add_eq.mpr e.symm)
  have hq (g : G) : f (rep (g : G ⧸ P)) = f g := by
    simpa using hf g (⟨_, difference g⟩ : P)
  refine ⟨∑ q : G ⧸ P, f (rep q), ?_⟩
  intro g
  have hperm : (∑ q : G ⧸ P, f (g * rep q)) = ∑ q : G ⧸ P, f (rep q) := by
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro q
    change f (g * rep q) = f (rep (g • q))
    conv => rhs; rw [← rep_mk q]
    exact (hq (g * rep q)).symm
  rw [map_sum]
  simp only [he g, sum_add_distrib, hperm, sum_const, card_univ,
    P.index_eq_card, Nat.card_eq_fintype_card, mul_smul, Nat.cast_smul_eq_nsmul]
  abel

omit [Fintype G] in
/-- Clear one denominator on a p-local witness in an injected lattice. -/
theorem clear {p : ℕ} (S : Submonoid ℤ) (hS : ∀ s : S, ¬(p : ℤ) ∣ s.val)
    (f : M →ₗ[ℤ] N) [IsLocalizedModule S f] (hi : Function.Injective f)
    (he : ∀ (a : P) (x : M), f (ρ a.val x) = σ a (f x))
    (hb : Bound σ r) {c : G → M} (hc : Cocycle ρ c) :
    ∃ s : ℤ, ¬(p : ℤ) ∣ s ∧ ∃ x, ∀ a : P, ρ a.val x - x = (s*r) • c a.val := by
  let d := fun a : P => f (c a.val)
  have hd : Cocycle σ d := by
    intro a b
    simp only [d, Subgroup.coe_mul, hc a.val b.val, map_add, he]
  obtain ⟨y,hy⟩ := hb d hd
  obtain ⟨⟨x,s⟩,hs⟩ := IsLocalizedModule.surj S f y
  change s.val • y = f x at hs
  refine ⟨s.val,hS s,x,?_⟩
  intro a
  apply hi
  rw [map_sub, he, ← hs, map_zsmul, map_zsmul, mul_smul]
  exact (smul_sub s.val (σ a y) y).symm.trans (congrArg (fun z => s.val • z) (hy a))

/-- A p-primary class dies upon multiplication by p if the localized
Sylow calculation has this bound. -/
theorem primary {p : ℕ} (hp : p.Prime)
    (hind : ¬p ∣ P.index) (S : Submonoid ℤ) (hS : ∀ s : S, ¬(p : ℤ) ∣ s.val)
    (f : M →ₗ[ℤ] N) [IsLocalizedModule S f] (hi : Function.Injective f)
    (he : ∀ (a : P) (x : M), f (ρ a.val x) = σ a (f x))
    (hb : Bound σ p) {c : G → M} (hc : Cocycle ρ c)
    (j : ℕ) (y : M) (hy : ∀ g, ρ g y - y = (p : ℤ)^j • c g) :
    ∃ z : M, ∀ g, ρ g z - z = (p : ℤ) • c g := by
  obtain ⟨s,hs,x,hx⟩ := clear ρ σ S hS f hi he hb hc
  obtain ⟨v,hv⟩ := transfer ρ hc x hx
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hco : IsCoprime ((p : ℤ)^j) ((P.index : ℤ)*s) :=
    (hpr.coprime_iff_not_dvd.mpr
      (hpr.not_dvd_mul (mt Int.natCast_dvd_natCast.mp hind) hs)).pow_left
  obtain ⟨a,b,hab⟩ := hco
  refine ⟨(a*(p : ℤ)) • y + b • v, ?_⟩
  intro g
  have h1 : a*(p : ℤ)*(p:ℤ)^j + b*((P.index : ℤ)*(s*(p:ℤ))) = p := by
    calc
      _ = (a*(p:ℤ)^j+b*((P.index : ℤ)*s))*p := by ring
      _ = _ := by rw [hab, one_mul]
  rw [map_add, map_zsmul, map_zsmul, add_sub_add_comm, ← smul_sub, ← smul_sub,
    hy, hv, smul_smul, smul_smul, ← add_smul, h1]

end Cocycles

end LieVertices

end
end CommutingLifts
