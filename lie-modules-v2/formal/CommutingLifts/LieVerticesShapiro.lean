module
public import CommutingLifts.LieVerticesDescent

/-!
# The weighted norm quotient of an induced representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Norms

variable {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    {P : Subgroup G} (σ : Representation R P M) (χ : G →* Rˣ)

/-- The function model of induction (the group is finite below). -/
def induced : Submodule R (G → M) where
  carrier := {f | ∀ (h : P) (g : G), f (h.val * g) = σ h (f g)}
  add_mem' := by
    intro f g hf hg h a
    simp only [Pi.add_apply, hf h a, hg h a, map_add]
  zero_mem' := by intro h g; simp
  smul_mem' := by
    intro r f hf h a
    simp only [Pi.smul_apply, hf h a, map_smul]

def act : Representation R G (induced σ) where
  toFun g := {
    toFun := fun x => ⟨fun u => x.val (u*g), by
      intro h v
      dsimp only
      rw [mul_assoc]
      exact x.property h (v*g)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f t
    change f.val (t * 1) = f.val t
    rw [mul_one]
  map_mul' g h := by
    ext f t
    exact congrArg f.val (mul_assoc t g h).symm

abbrev localTwist : Representation R P M := twist σ (χ.comp P.subtype)
abbrev globalTwist : Representation R G (induced σ) := twist (act σ) χ

def atOne : induced σ →ₗ[R] M where
  toFun x := x.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixed_eval {x : induced σ} (hx : x ∈ fixed (globalTwist σ χ)) (g : G) :
    x.val g = (χ g : R) • atOne σ x := by
  have h := (fixed_twist (act σ) χ x).mp hx g
  have e : x.val (1*g) = (χ g : R) • atOne σ x := congrArg (atOne σ) h
  rwa [one_mul] at e

def atOneFixed : fixed (globalTwist σ χ) ≃ₗ[R] fixed (localTwist σ χ) where
  toFun x := ⟨atOne σ x.val, by
    apply (fixed_twist σ _ _).mpr
    intro h
    change σ h (x.val.val 1) = (χ h.val : R) • atOne σ x.val
    rw [← x.val.property h 1, mul_one]
    exact fixed_eval σ χ x.property _⟩
  invFun y := ⟨⟨fun g => (χ g : R) • y.val, by
    intro h g
    dsimp only
    have e : σ h y.val = (χ h.val : R) • y.val :=
      (fixed_twist σ _ y.val).mp y.property h
    rw [map_smul, e, map_mul, Units.val_mul, mul_smul, smul_comm]⟩, by
    apply (fixed_twist (act σ) χ _).mpr
    intro g
    apply Subtype.ext
    funext t
    change (χ (t*g) : R) • y.val = (χ g : R) • (χ t : R) • y.val
    rw [map_mul, Units.val_mul, mul_smul, smul_comm]⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact (fixed_eval σ χ x.property g).symm
  right_inv y := by
    apply Subtype.ext
    change (χ 1 : R) • y.val = y.val
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A function supported on the identity coset. -/
def supported (y : M) : induced σ :=
  ⟨fun g => if h : g ∈ P then σ ⟨g,h⟩ y else 0, by
    intro h g
    dsimp only
    by_cases hg : g ∈ P
    · rw [dite_eq_left hg, dite_eq_left (P.mul_mem h.property hg)]
      exact congrArg (fun f : Module.End R M => f y) (map_mul σ h (⟨g,hg⟩ : P))
    · have hh : h.val * g ∉ P := by
        intro hmem
        apply hg
        simpa using P.mul_mem (P.inv_mem h.property) hmem
      rw [dite_eq_right hg, dite_eq_right hh, map_zero]⟩

variable [Fintype G]

theorem eval_norm (x : induced σ) : atOne σ ((globalTwist σ χ).norm x) =
    ∑ g, (↑((χ g)⁻¹) : R) • x.val g := by
  rw [norm_apply, map_sum]
  apply sum_congr rfl
  intro g _
  change (↑((χ g)⁻¹) : R) • x.val (1*g) = _
  rw [one_mul]

theorem supported_norm (y : M) : atOne σ ((globalTwist σ χ).norm (supported σ y)) =
    (localTwist σ χ).norm y := by
  rw [eval_norm, ← Fintype.sum_subtype_add_sum_subtype (fun g : G => g ∈ P), norm_apply]
  have hz : (∑ g : {t : G // t ∉ P}, (↑((χ g.val)⁻¹) : R) •
      (supported σ y).val g.val) = 0 := by
    apply sum_eq_zero
    intro g _
    simp [supported, g.property]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro p _
  simp [supported, p.property, localTwist, twist]

theorem eval_in_image (x : induced σ) :
    atOne σ ((globalTwist σ χ).norm x) ∈ LinearMap.range (localTwist σ χ).norm := by
  let f := fun g : G => (↑((χ g)⁻¹) : R) • x.val g
  have cov (h : P) (g : G) : f (h.val*g) = localTwist σ χ h (f g) := by
    change (↑((χ (h.val*g))⁻¹) : R) • x.val (h.val*g) =
        (↑((χ h.val)⁻¹) : R) • σ h ((↑((χ g)⁻¹) : R) • x.val g)
    rw [x.property h g, map_mul, mul_inv_rev, Units.val_mul, mul_smul, map_smul, smul_comm]
  have e : (∑ g : G, f g⁻¹) = ∑ g, f g := Equiv.sum_comp (Equiv.inv G) f
  rw [eval_norm]
  change ∑ g, f g ∈ _
  rw [← e, sum_cosets P (fun g => f g⁻¹)]
  apply Submodule.sum_mem
  intro q _
  refine ⟨f (rep q)⁻¹, ?_⟩
  rw [norm_apply]
  symm
  apply Fintype.sum_equiv (Equiv.inv P)
  intro h
  rw [mul_inv_rev]
  exact cov h⁻¹ _

theorem map_image :
    (image (globalTwist σ χ)).map (atOneFixed σ χ).toLinearMap =
      image (localTwist σ χ) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, (globalTwist σ χ).norm y = x.val := hx
    change atOne σ x.val ∈ LinearMap.range (localTwist σ χ).norm
    rw [← hy]
    exact eval_in_image σ χ _
  · intro x hx
    obtain ⟨v,hv⟩ : ∃ v, (localTwist σ χ).norm v = x.val := hx
    let y := supported σ v
    refine ⟨⟨(globalTwist σ χ).norm y, fun g => Representation.self_norm_apply _ g _⟩,
      ⟨y,rfl⟩, ?_⟩
    apply Subtype.ext
    exact (supported_norm σ χ v).trans hv

/-- Shapiro at degree zero, allowing arbitrary ramification of the
coefficient character. -/
def shapiro : Tate (globalTwist σ χ) ≃ₗ[R] Tate (localTwist σ χ) :=
  Submodule.Quotient.equiv _ _ (atOneFixed σ χ) (map_image σ χ)

omit [Fintype G] in
theorem untwisted (ρ : Representation R G M) :
    twist ρ 1 = ρ := by
  ext g x
  simp [twist]

theorem surj_iff (ρ : Representation R G M) :
    fixed ρ ≤ LinearMap.range ρ.norm ↔ ∀ y : Tate ρ, y = 0 := by
  constructor
  · intro h y
    induction y using Submodule.Quotient.induction_on with
    | _ x => exact (Submodule.Quotient.mk_eq_zero _).mpr (h x.property)
  · intro h x hx
    let v : fixed ρ := ⟨x,hx⟩
    have hv : v ∈ image ρ :=
      (Submodule.Quotient.mk_eq_zero (image ρ)).mp (h (Submodule.Quotient.mk v))
    exact hv

theorem norm_equiv (χ : G →* Rˣ)
    (h : fixed (localTwist σ χ) ≤ LinearMap.range (localTwist σ χ).norm) :
    fixed (globalTwist σ χ) ≤ LinearMap.range (globalTwist σ χ).norm := by
  apply (surj_iff _).mpr
  intro x
  apply (shapiro σ χ).injective
  rw [map_zero]
  exact (surj_iff _).mp h _

theorem induced_norm (h : fixed σ ≤ LinearMap.range σ.norm) :
    fixed (act σ) ≤ LinearMap.range (act σ).norm := by
  have h1 : localTwist σ (1 : G →* Rˣ) = σ := untwisted σ
  have h2 : globalTwist σ (1 : G →* Rˣ) = act σ := untwisted _
  rw [← h2]
  exact norm_equiv σ 1 (by rw [h1]; exact h)

end Norms

end LieVertices

end
end CommutingLifts
