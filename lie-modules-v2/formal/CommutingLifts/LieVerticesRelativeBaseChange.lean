module
public import CommutingLifts.LieVerticesRelativeInflate
public import CommutingLifts.LieVerticesRelativeTensor

/-!
# Every top-cycle identity extends from integer rows by a tensor argument
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : P} {G : Type} [AddCommGroup G]

namespace Translations

variable [Fintype G] {p : ℕ} {m : Translations G E D}
    {A : Type} [AddCommGroup A] {f : List P → A}

open scoped TensorProduct

variable [Fintype P]

/-- This uses that the same independent chamber coordinates work integrally
and after any change of coefficients. In particular, it does not assume
that reducing a kernel always commutes with the boundary map. -/
theorem by_integral_cycles (hd : D ≤ E) (hf : Cycle E D f) (Φ : (List P → A) → Prop)
    (pure : ∀ (v : A) (g : St ℤ E D), Φ (fun a => g.val a • v))
    (plus : ∀ g k, Φ g → Φ k → Φ (g + k)) : Φ f := by
  obtain ⟨z,hz⟩ := (tensor ℤ A hd).surjective (⟨f,hf⟩ : top ℤ A E D)
  suffices ∀ z, Φ (tensor ℤ A hd z).val by
    have ht := this z
    rw [hz] at ht
    exact ht
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul v g =>
    have he : (tensor ℤ A hd (v ⊗ₜ[ℤ] g)).val = fun a => g.val a • v :=
      funext fun a => tensor_pure hd v g a
    rw [he]
    exact pure v g
  | add u v hu hv =>
    rw [map_add]
    exact plus _ _ hu hv

def rawNorm (m : Translations G E D) (f : List P → A) (a : List P) := ∑ u, f (m.send u a)

omit [Fintype P] in
theorem raw_constant (m : Translations G E D) (f : List P → A) :
    m.Constant (m.rawNorm f) := by
  intro u a
  simp only [rawNorm,← m.send_add]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => f (m.send v a))

theorem raw_cycle (m : Translations G E D) (hf : Cycle E D f) :
    Cycle E D (m.rawNorm f) := by
  let g : top ℤ A E D := ⟨f,hf⟩
  have he : m.rawNorm f = (m.norm ℤ A g).val := funext fun a => (m.norm_apply g a).symm
  rw [he]
  exact mem_top.mp (m.norm ℤ A g).property

theorem Fibres.norm_cycle (L : m.Fibres H p) (h : Cut E H) (hd : Side E H D)
    (hp : 0 < p) (hf : Cycle E D f) :
    Cycle H (D ⊓ H) (portion H (m.rawNorm f)) := by
  apply by_integral_cycles hd.1 hf (fun g => Cycle H (D ⊓ H) (portion H (m.rawNorm g)))
  · intro v g
    have hreg (z : ℤ) (hz : p • z = 0) : z = 0 := by
      rw [nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hp.ne')
    have he := L.fixed_cycle h hd (m.raw_cycle (mem_top.mp g.property))
      (m.raw_constant _) hreg
    let w : top ℤ ℤ H (D ⊓ H) := ⟨_,he⟩
    let t : ℤ →ₗ[ℤ] A := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v
    have hwt : portion H (m.rawNorm (fun a => g.val a • v)) = (coeffMap H (D ⊓ H) t w).val := by
      funext a
      change _ = (portion H (m.rawNorm g.val) a) • v
      simp only [portion,rawNorm,ite_smul,zero_smul,sum_smul]
    rw [hwt]
    exact mem_top.mp (coeffMap H (D ⊓ H) t w).property
  · intro g k hg hk
    have he : portion H (m.rawNorm (g+k)) =
        portion H (m.rawNorm g) + portion H (m.rawNorm k) := by
      funext a
      simp only [portion,rawNorm,Pi.add_apply,sum_add_distrib]
      split <;> simp
    rw [he]
    exact (top ℤ A H (D ⊓ H)).add_mem hg hk

end Translations

end
end CommutingLifts.LieVertices.Relative
