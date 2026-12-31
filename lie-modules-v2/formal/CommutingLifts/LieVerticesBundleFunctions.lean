module
public import CommutingLifts.LieVerticesBundleRead

/-!
# Identify coset coordinates with the usual functions defining induction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G} [Field K]
    {W : Type} [AddCommGroup W] [Module K W]
    [Module (MonoidAlgebra K P) W] [IsScalarTower K (MonoidAlgebra K P) W]

open MonoidAlgebra

def extract : indSpace K P W →ₗ[K] (G ⧸ P → W) :=
  LinearMap.pi fun i => (LinearMap.proj (rep i)).comp (indSpace K P W).subtype

theorem extract_formula (f : indSpace K P W) (g : G) (i : G ⧸ P) :
    extract (shift g f) (g • i) = of K P (twist g i) • extract f i := by
  have he : g⁻¹ * rep (g • i) = rep i * ((twist g i)⁻¹).val := by
    rw [Subgroup.coe_inv]
    simp only [twist]
    group
  change f.val (g⁻¹ * rep (g • i)) = _ • f.val (rep i)
  rw [he,f.property,inv_inv]

def offset (P : Subgroup G) (g : G) : P := ⟨_,difference g⟩

theorem offset_mul (g : G) (p : P) : offset P (g*p.val) = p⁻¹ * offset P g := by
  have he : ((g * p.val : G) : G ⧸ P) = (g : G ⧸ P) :=
    (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact p.property)).symm
  apply Subtype.ext
  simp only [offset,he,_root_.mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]

theorem extract_bijective :
    Function.Bijective (extract : indSpace K P W →ₗ[K] (G ⧸ P → W)) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    have h : f.val (rep (x : G ⧸ P)) = g.val (rep (x : G ⧸ P)) := congrFun he _
    have heq : rep (x : G ⧸ P) = x * (offset P x).val := by simp [offset]
    rw [heq,f.property,g.property] at h
    have eq := congrArg (of K P (offset P x) • ·) h
    simpa only [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul] using eq
  · intro u
    let v : G → W := fun g => of K P (offset P g) • u (g : G ⧸ P)
    have hv : v ∈ indSpace K P W := by
      intro g p
      have h : ((g * p.val : G) : G ⧸ P) = (g : G ⧸ P) :=
        (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact p.property)).symm
      unfold v
      rw [offset_mul,h,map_mul,mul_smul]
    refine ⟨⟨v,hv⟩,?_⟩
    funext i
    have h : offset P (rep i) = 1 := Subtype.ext (by simp [offset])
    change of K P (offset P (rep i)) • u ((rep i : G) : G ⧸ P) = _
    rw [h,map_one,one_smul,rep_mk]

def evaluate : indSpace K P W ≃ₗ[K] (G ⧸ P → W) :=
  LinearEquiv.ofBijective _ extract_bijective

variable [Fintype G] [Fintype X] [MulAction P X] (a : Box.System P K X) [DecidableEq X]

theorem realize : ∃ e : (induced a).space ≃ₗ[K] indSpace K P a.space,
    ∀ (g : G) x, e (of K G g • x) = Actual.shift g (e x) := by
  obtain ⟨h,hh⟩ := read_module a
  let e := h.trans evaluate.symm
  have he (x) : extract (e x) = h x := evaluate.apply_symm_apply _
  refine ⟨e,?_⟩
  intro g x
  apply extract_bijective.injective
  funext j
  obtain ⟨i,rfl⟩ := (toPerm g : Equiv.Perm (G ⧸ P)).surjective j
  change extract (e _) (g • i) = extract (Actual.shift g (e x)) (g • i)
  rw [extract_formula,he,he,hh]

theorem induced_retract {U : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K G) U] [IsScalarTower K (MonoidAlgebra K G) U]
    (h : InInduction K P U a.space) :
    Nonempty (Retract (MonoidAlgebra K G) (induced a).space U) := by
  obtain ⟨e,he⟩ := realize a
  obtain ⟨i,r,hi,hr,hle⟩ := h
  let j := e.symm.toLinearMap.comp i
  let t := r.comp e.toLinearMap
  refine ⟨{ j.toAddMonoidHom with map_smul' := linear_of_generators j ?_ },
    { t.toAddMonoidHom with map_smul' := linear_of_generators t ?_ }, ?_⟩
  · intro g x
    apply e.injective
    change e (e.symm (i _)) = e (of K G g • e.symm (i x))
    rw [he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hi]
  · intro g x
    change r (e (of K G g • x)) = of K G g • r (e x)
    rw [he,hr]
  · intro x
    change r (e (e.symm (i x))) = x
    rw [LinearEquiv.apply_symm_apply,hle]

end Bundle

end LieVertices

end
end CommutingLifts
