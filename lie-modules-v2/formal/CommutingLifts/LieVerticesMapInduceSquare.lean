module

public import CommutingLifts.LieVerticesMapInduceResidue

/-!
# Naturality of residue maps, including group actions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapInduce
noncomputable section

open Finset Module Norms
open scoped Classical

open Smith

variable {p : ℕ} [Fact p.Prime] {A B Al Bl Ap Bp : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup Al] [AddCommGroup Bl]
    [AddCommGroup Ap] [AddCommGroup Bp] [Module (ZMod p) Ap] [Module (ZMod p) Bp]
    (a : A →ₗ[ℤ] Al) (b : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl a]
    [IsLocalizedModule (primeIdeal p).primeCompl b]
    (f : A →ₗ[ℤ] Ap) (g : B →ₗ[ℤ] Bp)

/-- Checking the two squares on integral vectors suffices to relate every localized vector. -/
theorem residue_square (w : B →ₗ[ℤ] A) (v : Bl →ₗ[ℤ] Al) (u : Bp →ₗ[ℤ] Ap)
    (hv : ∀ x, v (b x) = a (w x)) (hu : ∀ x, u (g x) = f (w x)) (y : Bl) :
    u (residue (p := p) b g y) = residue (p := p) a f (v y) := by
  have he : u.comp (residue (p := p) b g) = (residue (p := p) a f).comp v := by
    apply residue_ext (p := p) b
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,residue_apply,hu,hv,residue_apply]
  exact LinearMap.congr_fun he y

variable {G : Type} [Group G] [Module (Zp p) Al]
    {ρ : Representation ℤ G A} {ρp : Representation (ZMod p) G Ap}
    {ρl : Representation (Zp p) G Al}

theorem residue_move (hf : ∀ t x, f (ρ t x) = ρp t (f x))
    (ha : ∀ t x, a (ρ t x) = ρl t (a x)) (t : G) (y : Al) :
    residue (p := p) a f (ρl t y) = ρp t (residue (p := p) a f y) :=
  (residue_square (p := p) a a f f (ρ t) ((ρl t).restrictScalars ℤ)
      ((ρp t).restrictScalars ℤ) (fun x => (ha t x).symm) (fun x => (hf t x).symm) y).symm

end
end CommutingLifts.LieVertices.MapInduce
