module
public import CommutingLifts.LieVerticesLocalTermwise

/-!
# The endosplit theorem with the literal termwise trace quotient as its local argument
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


open Actual ChainPass
variable {ρ : G →* Matrix X X K} (hb : Based P ρ)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p P)
variable {d : Matrix X X K} (hd : ∀ g : G, d * ρ g = ρ g * d) (sq : d*d = 0)

variable [Fintype G]

local notation "V" => Term.Quot P X K
local notation "τ" => Term.fixedIso (X := X) (K := K) hp

omit [Fintype G] [Fact p.Prime] [CharP K p] in
theorem hom_apply (g : G) (v : Homology (lin d)) :
    hom hd sq g v = push (on_vectors hd g) v := by
  obtain ⟨x,rfl⟩ := (boundaries (lin d)).mkQ_surjective v
  exact read_mk sq (LinearEquiv.refl K _) (lift hd g) x

theorem after_move (g : Weyl P) (v : Homology (delta hb hp hd)) :
    localHom hb hp hd sq g (after hb hp hd v) =
      after hb hp hd (termwise hb hp hd g v) := by
  have ht : Chain (delta hb hp hd) (lin (cut P d)) (τ).toLinearMap :=
    fun x => (delta_at hb hp hd x).symm
  unfold localHom
  rw [hom_apply]
  exact ChainPass.square ht (on_vectors (commutes hb hp hd) g)
    (delta_commutes hb hp hd g) ht (fun x => (residual_at hb hp g x).symm) v

def name (hb : Based P ρ) (hp : IsPGroup p P) (hd : ∀ g : G, d * ρ g = ρ g * d) :
    Homology (lin (cut P d)) ≃ₗ[K] (termwise hb hp hd).asModule :=
  (after hb hp hd).symm.trans (termwise hb hp hd).asModuleEquiv.symm

theorem actual_action (g : Weyl P) :
    read (cut_square hp (fixed_cycle hb hd) sq) (name hb hp hd)
      (lift (commutes hb hp hd) g) = act K (Weyl P) (termwise hb hp hd).asModule g := by
  rw [read_conjugate]
  let r := termwise hb hp hd
  let t := after hb hp hd
  apply LinearMap.ext
  intro a
  change r.asModuleEquiv.symm (t.symm (localHom hb hp hd sq g (t (r.asModuleEquiv a)))) =
    MonoidAlgebra.of K (Weyl P) g • a
  rw [show localHom hb hp hd sq g (t (r.asModuleEquiv a)) = t (r g (r.asModuleEquiv a))
      from after_move hb hp hd sq g _,t.symm_apply_apply,
    r.asModuleEquiv_symm_map_rho,r.asModuleEquiv.symm_apply_apply]

open Cancellation

theorem termwise_result {w : X → ℤ} (hw : ∀ (a : P) i, w (a • i) = w i)
    (step : Step w d) (loc : ∀ Q : Subgroup P, ∃ n : ℤ, Concentrated
      (fun i : fixedPoints Q X => w i.val) (restriction Q d) n) :
    EndoPermutation K P (hom hd sq).asModule ∧
    ∃ c : Model K P (hom hd sq).asModule (termwise hb hp hd).asModule,
      Tracks hb hp hd sq (hom hd sq).asModuleEquiv.symm (name hb hp hd) c :=
  tracked hb hp hd sq _ _ (on_homology hd sq) (actual_action hb hp hd sq) hw step loc

end LocalBasis

end LieVertices

end
end CommutingLifts
