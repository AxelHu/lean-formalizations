module
public import TriplePrice.TailOrder

/-!
# Branching before reduction

The parameter module M may be a direct sum of arbitrarily many lattice
histories. Their sum f is formed over the valued field. Reducing the
summands first would generally lose directions. A class imposes a list
of scalar linear equations on M before applying the same diagonal.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module
open scoped Classical
variable {R k F M I H J A B S : Type*}
  [CommRing R] [Field k] [Field F] [Algebra R F] [PreValuationRing R]
  [AddCommGroup M] [Module R M] [Fintype I]
  (σ : R →+* k) [RingHomSurjective σ]

/-- Losing r linear conditions on the parameters costs at most r
dimensions in the reduction of their image, at every threshold. -/
theorem range_window_loss [Fintype J]
    (f : M →ₗ[R] (I → F)) (g : M →ₗ[R] (J → R)) (t : F) :
    finrank k (window σ f.range t) ≤
      finrank k ↥(window σ f.range t ⊓ window σ (g.ker.map f) t) + Fintype.card J := by
  let a := LinearMap.fst R M (I → R)
  let b := LinearMap.snd R M (I → R)
  let L := LinearMap.ker (f.comp a - (scaledLift R I t).comp b)
  let π := (reduceVec σ I).comp b
  have he : L.map π = window σ f.range t := by
    ext x
    constructor
    · rintro ⟨⟨m,z⟩, hm, rfl⟩
      change f m - scaledLift R I t z = 0 at hm
      exact ⟨z, ⟨m, sub_eq_zero.mp hm⟩, rfl⟩
    · rintro ⟨z, ⟨m, hm⟩, rfl⟩
      refine ⟨(m,z), ?_, rfl⟩
      change f m - scaledLift R I t z = 0
      exact sub_eq_zero.mpr hm
  rw [← he]
  apply loss_le_equations π L _ (g.comp a)
  rintro ⟨m,z⟩ hm h0
  change f m - scaledLift R I t z = 0 at hm
  exact ⟨z, ⟨m, h0, sub_eq_zero.mp hm⟩, rfl⟩

variable [Fintype H] [LinearOrder A] [LinearOrder B]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S]

/-- Simultaneous weighted transfer. There is a single source f and
one kernel per class, even if that class controls several prefixes.
The bound pays each equation once at its class cap. -/
theorem branching_window
    (f : M →ₗ[R] (I → F)) (d : I → F) (c : H → F)
    (E : H → Type*) [∀ j, Fintype (E j)] (g : ∀ j, M →ₗ[R] (E j → R))
    (W : Submodule k (I → k))
    (hw : ∀ j, window σ (((g j).ker.map f).map (actDiag R d)) (c j) ≤ W)
    (p : I → S) (hp : ∀ i, 0 ≤ p i)
    {a : I → A} {b : I → B} (ha : Function.Injective a) (hb : Function.Injective b)
    (hpa : ∀ x y, a x ≤ a y → p x ≤ p y)
    (hpb : ∀ x y, b x ≤ b y → p y ≤ p x)
    (keep : Finset I) (cap : H → S) (hc : ∀ j, 0 ≤ cap j)
    (hcover : ∀ i ∈ keep, ∃ j, p i ≤ cap j ∧ ∃ r : I → R, ∃ u : R,
      c j = d i * algebraMap R F u ∧
      (∀ l ∈ heavier p i, d l * algebraMap R F (r l) = d i) ∧
      (∀ l ∉ heavier p i, d l = d i * algebraMap R F (r l) ∧ σ (r l) = 0)) :
    mass p a (window σ f.range 1) ≤ mass p b W +
      (∑ j, (Fintype.card (E j) : S) * cap j) + ∑ i ∈ keepᶜ, p i := by
  apply mass_le_prefix p hp ha hb hpa hpb _ W keep cap hc (fun j => Fintype.card (E j))
  intro i hi
  obtain ⟨j,hj,r,u,hu,h₁,h₂⟩ := hcover i hi
  have h0 := range_window_loss σ f (g j) 1
  have h3 := rank_loss_map _ _ (prefixMap k (heavier p i)) _ h0
  refine ⟨j, hj, h3.trans (Nat.add_le_add ?_ le_rfl)⟩
  apply window_cross_le σ _ 1 (d i) d _ r h₁ h₂ u
  rw [one_mul, ← hu]
  exact hw j

end TriplePrice
