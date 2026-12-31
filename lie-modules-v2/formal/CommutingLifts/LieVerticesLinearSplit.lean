module
public import CommutingLifts.LieVerticesLieFlags

/-!
# Linearity of a simultaneous equivariant splitting of the endomorphism complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace FlagAction

variable {G X K : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] [Field K]
    {d : Matrix X X K} {A : Type} [AddCommGroup A] [Module K A]

attribute [local instance] action

def scale (a : K) (x : cycles d) : cycles d :=
  ⟨a • x.val, by
    change d * (a • x.val) = (a • x.val)*d
    rw [mul_smul_comm,smul_mul_assoc,cycle]⟩

theorem read_scale (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A) (a : K) (x : cycles d) :
    read sq b (scale a x) = a • read sq b x := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := b.surjective v
  obtain ⟨u,rfl⟩ := (boundaries (lin d)).mkQ_surjective y
  rw [LinearMap.smul_apply,read_mk,read_mk,← map_smul,← map_smul]
  congr 2
  apply Subtype.ext
  change Matrix.toLinAlgEquiv' (a • x.val) u.val =
    a • (Matrix.toLinAlgEquiv' x.val u.val)
  rw [map_smul,LinearMap.smul_apply]

variable (r : Inverses d) (sq : d*d = 0) (b : Homology (lin d) ≃ₗ[K] A)

def LinearSplit (t : Split d (End K A)) :=
  (∀ (a : K) x, t.proj (a • x) = a • t.proj x) ∧
  (∀ (a : K) v, t.sectionMap (a • v) = a • t.sectionMap v)

theorem of_linear (hu : ∀ (a : K) x, r.upper (a • x) = a • r.upper x)
    (hl : ∀ (a : K) x, r.lower (a • x) = a • r.lower x) :
    LinearSplit (r.splitting (actHom sq b)) := by
  constructor
  · intro a x
    have e : r.clean (a • x) = scale a (r.clean x) := by
      apply Subtype.ext
      change a • x - r.lower (comm d (a • x)) = a • (x - r.lower (comm d x))
      rw [comm_eq,comm_eq,smul_mul_assoc,mul_smul_comm,← smul_sub,hl,smul_sub]
    exact (congrArg (read sq b) e).trans (read_scale sq b a (r.clean x))
  intro a v
  obtain ⟨x,rfl⟩ := Inverses.name_onto (actHom sq b) v
  have he := read_scale sq b a x
  unfold read at he
  change r.sectionOf (actHom sq b) _ = a • r.sectionOf (actHom sq b) _
  rw [← he,r.section_name,r.section_name]
  change r.correct (a • x.val) = a • r.correct x.val
  rw [r.correct_eq,r.correct_eq,hu,border_eq,border_eq,mul_smul_comm,smul_mul_assoc,
    smul_sub,smul_add]

open Cancellation Actual

variable {P : Subgroup G} [Fintype G] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
    (hd : ∀ (g : G) i j, d (g • i) (g • j) = d i j)
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]

include hp hd in
theorem has_linear {w : X → ℤ} (hw : ∀ (g : P) i, w (g • i) = w i)
    (step : Step w d) (loc : ∀ Q ≤ P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n)
    (he : ∀ g : G, ∃ c : K, c ≠ 0 ∧
      read sq b (cyclePerm (toPerm g) (hd g)) = c • act K G A g) :
    ∃ t : Split d (End K A), t.Equivariant P ∧ LinearSplit t ∧
      ∀ x : cycles d, t.proj x.val = read sq b x := by
  have fix : ∀ g : P, g • d = d := fun g => fixes hd g.val
  have h := permutes (X := X) (K := K) P
  have hx := fixed_exact h fix hp sq loc
  obtain ⟨u,hu,eu⟩ := inverse h hw fix hp sq step hx (s := 1) (one_mul _)
  obtain ⟨v,hv,ev⟩ := inverse h hw fix hp sq step hx (s := -1) (by simp)
  simp only [plus] at eu
  simp only [minus] at ev
  let r : Inverses d := ⟨sq,u.toAddMonoidHom,v.toAddMonoidHom,eu,ev⟩
  exact ⟨_,r.equivar _ (fixes hd) (global_natural hd sq b he) hu hv,
    of_linear r sq b (map_smul u) (map_smul v),r.proj_on _⟩
end FlagAction

end LieVertices

end
end CommutingLifts
