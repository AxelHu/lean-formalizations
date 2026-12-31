module
public import CommutingLifts.LieVerticesLocalNatural

/-!
# The endomorphism comparison for complexes of p-permutation modules, including the zero case
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Module Differential FlagAction

namespace LocalBasis

variable {G X K : Type} [Group G] [Fintype X] [DecidableEq X] [Field K]
    {P : Subgroup G} [MulAction P X]

local notation "M" => Matrix X X K
local notation "F" => fixedPoints P X

open Actual
variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
variable {d : Matrix X X K} (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0)
variable [MulSemiringAction G (Matrix X X K)] (h : FixedMatrix.Permutes P X K)
    (hc : ∀ (g : G) (x : Matrix X X K), (g • x) * ρ g = ρ g * x)
variable {A Y : Type} [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A] [AddCommGroup Y] [Module K Y]
    [Module (MonoidAlgebra K (Weyl P)) Y] [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]
    (b : Homology (lin d) ≃ₗ[K] A)
    (u : Homology (lin (cut P d)) ≃ₗ[K] Y)

open Cancellation
variable [Fintype G]
    (he : ∀ g : G, read sq b (lift hd g) = act K G A g)
    (hu : ∀ a : Weyl P, read (cut_square hp (fixed_cycle hb hd) sq) u
      (lift (commutes hb hp hd) a) = act K (Weyl P) Y a)

def Tracks (c : Model K P A Y) : Prop :=
  ∀ x : cycles d, (∀ (a : P) i j, x.val (a • i) (a • j) = x.val i j) →
    ∀ y : invariantRing P (End K A), y.val = read sq b x →
    ∀ z : cycles (cut P d), z.val = cut P x.val →
      c.iso (br P y) = read (cut_square hp (fixed_cycle hb hd) sq) u z

include he hu h hc in
theorem compare {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    EndoPermutation K P A ∧ ∃ c : Model K P A Y, Tracks hb hp hd sq b u c := by
  obtain ⟨t,ht,l,htx⟩ := LocalBasis.splitting h hp (fixed hd hc) sq hw step loc b
    (natural hd sq hc b he)
  refine ⟨permuted h hp ht l,⟨_,equivariant hb hp hd sq h hc u ht hu⟩,?_⟩
  intro x hx y hy z hz
  have hf : x.val ∈ invariantRing P (Matrix X X K) := by
    intro a
    ext i j
    obtain ⟨s,rfl⟩ := (toPerm (β := X) a).surjective i
    obtain ⟨j,rfl⟩ := (toPerm (β := X) a).surjective j
    exact (h a x.val s j).trans (hx a s j).symm
  let v : invariantRing P (Matrix X X K) := ⟨x.val,hf⟩
  let D : invariantRing P (Matrix X X K) := ⟨d,ht.fixedBy⟩
  have hD : D * v = v * D := Subtype.ext x.property
  let a : cycles ht.delta := ⟨br P v,by
    change br P D * br P v = br P v * br P D
    rw [← map_mul,← map_mul,hD]⟩
  have eq : ht.descend.comparison (Ideal.Quotient.mk _ a) = br P y := by
    rw [Split.comparison_mk]
    exact congrArg (br P) (Subtype.ext ((htx x).trans hy.symm))
  change iso hb hp hd sq h u ht (br P y) = _
  rw [← eq,iso]
  simp only [RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  let e := FixedMatrix.comparison hp h
  let f := onCycles e.toRingHom (show e ht.delta = cut P d from rfl)
  have h : f a = z := Subtype.ext hz.symm
  exact congrArg (read (cut_square hp (fixed_cycle hb hd) sq) u) h


omit [MulSemiringAction G (Matrix X X K)] in
include he hu in
theorem tracked {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    EndoPermutation K P A ∧ ∃ c : Model K P A Y, Tracks hb hp hd sq b u c := by
  let _ := conjugation ρ
  have ht : ∀ (g : G) (x : M), (g • x) * ρ g = ρ g * x := by
    intro g x
    change ρ g * x * ρ g⁻¹ * ρ g = _
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  exact compare hb hp hd sq (conjugates hb) ht b u he hu hw step loc

omit [MulSemiringAction G (Matrix X X K)] in
theorem result {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    EndoPermutation K P (hom hd sq).asModule ∧
    ∃ c : Model K P (hom hd sq).asModule (localHom hb hp hd sq).asModule,
      Tracks hb hp hd sq (hom hd sq).asModuleEquiv.symm
        (localHom hb hp hd sq).asModuleEquiv.symm c :=
  tracked hb hp hd sq _ _ (on_homology hd sq)
    (on_homology (commutes hb hp hd) (cut_square hp (fixed_cycle hb hd) sq)) hw step loc

end LocalBasis

end LieVertices

end
end CommutingLifts
