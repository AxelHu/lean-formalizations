module
public import CommutingLifts.LieVerticesComparison

/-!
# An integral cochain pair gives cohomology modulo the scalar
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

variable {R : Type} [CommRing R]

/-- Consecutive windows, centred in degrees i-1 (low) and i (high). -/
structure Adjacent (R : Type) [CommRing R] where
  L : Space R
  M : Space R
  N : Space R
  P : Space R
  a : L →ₗ[R] M
  b : M →ₗ[R] N
  c : N →ₗ[R] P
  ba : ∀ x, b (a x) = 0
  cb : ∀ x, c (b x) = 0

namespace Adjacent

variable (D : Adjacent R) (p : R)

abbrev low : Window R := ⟨D.L,D.M,D.N,D.a,D.b,D.ba⟩
abbrev high : Window R := ⟨D.M,D.N,D.P,D.b,D.c,D.cb⟩

def scalar : Arrow D.high D.low where
  l := p • (LinearMap.id : D.M →ₗ[R] D.M)
  m := p • (LinearMap.id : D.N →ₗ[R] D.N)
  comm x := (map_smul D.b p x).symm

abbrev multiples (X : Space R) : Submodule R X :=
  LinearMap.range (p • (LinearMap.id : X →ₗ[R] X))

abbrev red (X : Space R) := X ⧸ multiples p X

def reduce {X Y : Space R} (f : X →ₗ[R] Y) : red p X →ₗ[R] red p Y :=
  (multiples p X).mapQ (multiples p Y) f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_smul f p x).symm⟩)

theorem reduce_proj {X Y : Space R} (f : X →ₗ[R] Y) (x : X) :
    reduce p f ((multiples p X).mkQ x) = (multiples p Y).mkQ (f x) := rfl

theorem red_zero (X : Space R) (x : X) :
    (multiples p X).mkQ x = 0 ↔ ∃ y, p • y = x :=
  Submodule.Quotient.mk_eq_zero _

/-- The lower window after termwise reduction modulo p. -/
def modWindow : Window R where
  left := box R (red p D.L)
  mid := box R (red p D.M)
  right := box R (red p D.N)
  u := reduce p D.a
  d := reduce p D.b
  dd x := by
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (multiples p D.L) x
    change (multiples p D.N).mkQ (D.b (D.a v)) = 0
    rw [D.ba, map_zero]

theorem mod_kernel (x : D.M) :
    (∃ z, (D.modWindow p).u z = (multiples p D.M).mkQ x) ↔
      ∃ u v, p • u - D.a v = x := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (multiples p D.L) z
    have h : (multiples p D.M).mkQ (x - D.a v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hz.symm
    obtain ⟨u,hu⟩ := (red_zero p _ _).mp h
    exact ⟨u,-v,by rw [hu,map_neg,sub_neg_eq_add,sub_add_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    refine ⟨(multiples p D.L).mkQ (-v), ?_⟩
    change (multiples p D.M).mkQ (D.a (-v)) = _
    rw [map_neg, map_neg, map_sub, (red_zero p D.M _).mpr ⟨u,rfl⟩, zero_sub]

theorem scalar_cycle (x : D.N) (y : D.M) :
    (D.scalar p).fibre.d (x,y) = 0 ↔ D.c x = 0 ∧ p • x = D.b y :=
  (D.scalar p).fibre_cycles _ _

/-- No extension between the two rows is left: the cohomology module
itself is the cohomology of the reduced window. -/
def pairIso (hn : IsSMulRegular D.N p) (hp : IsSMulRegular D.P p) :
    (D.scalar p).fibre.H ≃ₗ[R] (D.modWindow p).H :=
  (D.scalar p).fibre.byMap (D.modWindow p)
    ((multiples p D.M).mkQ.comp (LinearMap.snd R D.N D.M)) (by
      rintro ⟨x,y⟩ h
      have hxy := ((D.scalar_cycle p) _ _).mp h
      exact (red_zero p D.N (D.b y)).mpr ⟨x,hxy.2⟩) (by
      intro v hv
      obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective (multiples p D.M) v
      obtain ⟨x,hx⟩ := (red_zero p D.N (D.b y)).mp hv
      have hc : D.c x = 0 := by
        apply hp
        change p • D.c x = p • (0 : D.P)
        rw [← map_smul, hx, D.cb, smul_zero]
      exact ⟨(x,y),0,(D.scalar_cycle p _ _).mpr ⟨hc,hx⟩, by rw [map_zero,add_zero]; rfl⟩)
    (by
      rintro ⟨x,y⟩ h
      have hxy := ((D.scalar_cycle p) _ _).mp h
      change (∃ z, (D.modWindow p).u z = (multiples p D.M).mkQ y) ↔ _
      rw [D.mod_kernel]
      constructor
      · rintro ⟨u,v,hu⟩
        refine ⟨(u,v),Prod.ext ?_ hu⟩
        change D.b u = x
        apply hn
        change p • D.b u = p • x
        rw [hxy.2, ← hu, map_sub, D.ba, sub_zero, map_smul]
      · rintro ⟨⟨u,v⟩,hu⟩
        exact ⟨u,v,congrArg Prod.snd hu⟩)

end Adjacent
end Cohomology

end LieVertices

end
end CommutingLifts
