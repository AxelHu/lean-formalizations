module
public import CommutingLifts.LieVerticesLocalModel

/-!
# Canonicity on the entire Brauer quotient and the scalar algebra structure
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

include hb he hp in
theorem lifting {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) (y : invariantRing P (End K A)) :
    ∃ x : cycles d, (∀ (a : P) i j, x.val (a • i) (a • j) = x.val i j) ∧
      y.val = read sq b x := by
  let _ := conjugation ρ
  have hc : ∀ (g : G) (x : M), (g • x) * ρ g = ρ g * x := by
    intro g x
    change ρ g * x * ρ g⁻¹ * ρ g = _
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have h := conjugates hb
  obtain ⟨t,ht,_,htx⟩ := LocalBasis.splitting h hp (fixed hd hc) sq hw step loc b
    (natural hd sq hc b he)
  let x : cycles d := ⟨t.sectionMap y.val,t.closed y.val⟩
  have hf : x.val ∈ invariantRing P (Matrix X X K) := by
    intro a
    change a • t.sectionMap y.val = t.sectionMap y.val
    rw [← ht.sectionMap,invariant]
  exact ⟨x,FixedMatrix.perm_entry h ⟨x.val,hf⟩,(t.retract y.val).symm.trans (htx x)⟩

include he in
theorem unique {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) {c c' : Model K P A Y}
    (h : Tracks hb hp hd sq b u c) (h' : Tracks hb hp hd sq b u c') : c.iso = c'.iso := by
  apply RingEquiv.ext
  intro v
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨x,hx,hxy⟩ := lifting hb hp hd sq b he hw step loc y
  let z : cycles (cut P d) := ⟨cut P x.val,by
    change cut P d * cut P x.val = cut P x.val * cut P d
    rw [← cut_mul hp (fixed_cycle hb hd) (stable hx),
      ← cut_mul hp (stable hx) (fixed_cycle hb hd),cycle]⟩
  exact (h x hx y hxy z rfl).trans (h' x hx y hxy z rfl).symm

def scalar (K : Type) [Field K] (P : Subgroup G)
    (A : Type) [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K G) A]
    [IsScalarTower K (MonoidAlgebra K G) A] (a : K) : invariantRing P (End K A) :=
  ⟨a • 1,by
    intro g
    change act K G A g.val * (a • 1) * act K G A g.val⁻¹ = a • 1
    rw [mul_smul_comm,mul_one,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]⟩

theorem Tracks.scalar_map {c : Model K P A Y} (h : Tracks hb hp hd sq b u c) (a : K) :
    c.iso (br P (scalar K P A a)) = a • 1 := by
  have hs (g : P) (i j : X) : (scale a (1 : cycles d)).val (g • i) (g • j) =
      (scale a (1 : cycles d)).val i j := by
    change (a • (1 : M)) (g • i) (g • j) = (a • (1 : M)) i j
    simp [Matrix.one_apply]
  have he : (scalar K P A a).val = read sq b (scale a (1 : cycles d)) := by
    rw [read_scale,map_one]; rfl
  have hz : (scale a (1 : cycles (cut P d))).val = cut P (scale a (1 : cycles d)).val := by
    change a • 1 = cut P (a • (1 : M))
    rw [show cut P (a • (1 : M)) = a • cut P (1 : M) from rfl,cut_one]
  exact (h _ hs _ he _ hz).trans (by rw [read_scale,map_one])

theorem Tracks.linear {c : Model K P A Y} (h : Tracks hb hp hd sq b u c) (a : K)
    (x : Brauer P (End K A)) : c.iso (br P (scalar K P A a) * x) = a • c.iso x := by
  rw [map_mul,h.scalar_map,smul_mul_assoc,one_mul]

end LocalBasis

end LieVertices

end
end CommutingLifts
