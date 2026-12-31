module
public import CommutingLifts.LieVerticesMarksCaps

/-!
# Source multiplicities, including the trivial subgroup and every proper restriction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual FlagAction MulAction
open Flags Flags.Symmetry Flags.Flat Flags.Flat.Shift
namespace Source.Elementary

variable {G : Type} [Group G] [Fintype G] (T : Subgroup G)
    {p : ℕ} [Fact p.Prime] (e : Elementary G p) (K : Type) [Field K] [CharP K p]

theorem copies {ι : Type} [Fintype ι] (d : Parts K T (e.sectionSpace T K) ι)
    (lt : T < ⊤) :
    ∃ Q : ι → Subgroup T, (∀ i, Vertex K (Q i) (d.summand i)) ∧
      (∀ i, ∃ h : Elementary (Q i) p, Marks.Whole K (Q i) (d.summand i) (h.affine K)) ∧
      ∀ V : Subgroup T, Fintype.card {i // Q i = V} =
        (p ^ (height p G - height p T) - 1) * size p (height p G - height p V - 1) := by
  obtain ⟨Q,hv,hi,h⟩ := e.profile T K d
  have ht := Counting.supported_regular e
  have ha := Counting.height_lt ht lt
  rw [Counting.top_level] at ha
  exact ⟨Q,hv,hi,Counting.affine_regular
    (Counting.elementary (Counting.supported_down ht le_top)) ha h⟩

theorem top {ι : Type} [Fintype ι] (d : Parts K T (e.sectionSpace T K) ι) :
    Fintype.card (d.Occurs ⊤) = size p (height p G - height p T) ∧
    ∃ f : Elementary T p, ∀ i : d.Occurs ⊤,
      Nonempty (d.summand i.val ≃ₗ[MonoidAlgebra K T] (f.affine K)) := by
  let := e.abelian
  let := e.vector
  let := e.action.symmetry (ZMod p)
  have sl : (e.system K).Slope p (height p G) :=
    fun V => chains_at K (e.pgroup.to_subgroup V) e.action e.regular
  let f := Counting.elementary
    (Counting.supported_down (Counting.supported_regular e) (le_top : T ≤ ⊤))
  let : FiniteDimensional K (e.sectionSpace T K) := (e.slice T K).space_finite
  obtain ⟨Q,hv,_,hc⟩ := e.profile T K d
  refine ⟨Marks.caps d (Counting.supported_regular f) hv hc,f,fun i => ?_⟩
  exact (e.slice T K).affine_top f (Box.System.Slope.cut _ sl T)
    (d.summandRet i.val) (d.indecomp i.val) i.property

end Source.Elementary

open Module Actual FlagAction MulAction Dynkin
open Flags Flags.Symmetry Flags.Partition Flags.Partition.Normal Small.Bounds
open scoped Flags.Partition

namespace Marks
open Flags.Flat Flags.Flat.Shift
variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p] {T : Subgroup (Sn n)}
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K T) M]
    [IsScalarTower K (MonoidAlgebra K T) M] {ι : Type} [Fintype ι]
    (gp : IsPGroup p T) (r : Restriction K T (lie K n) M) (d : Parts K T M ι)
open Counting

include r in
theorem lie_caps (hn : 1 ≤ n) (s : Supported (⊤ : Subgroup T) (Letter n) p) :
    Fintype.card (d.Occurs ⊤) = localSize p n (height p T) ∧
    ∃ f : Source.Elementary T p, ∀ i : d.Occurs ⊤,
      Nonempty (d.summand i.val ≃ₗ[MonoidAlgebra K T] (f.affine K)) := by
  let : FiniteDimensional K (lie K n) := lie_finite K n
  let : FiniteDimensional K M := Module.Finite.of_injective r.iso.toLinearMap r.iso.injective
  let f : Source.Elementary T p := ⟨fun g j => (supported_iff.mp s).abelian g (Subgroup.mem_top _) j
    (Subgroup.mem_top _),fun g => (supported_iff.mp s).exponent g (Subgroup.mem_top _)⟩
  obtain ⟨Q,a⟩ := table f.pgroup r d hn
  refine ⟨caps d s a.vertex a.copies,f,fun i => ?_⟩
  let e := matchRestriction r (Source.realized K f.pgroup hn).some
  let x : Letter n := ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  exact f.identify K x (fun g y => (supported_iff.mp s).free g (Subgroup.mem_top _) y)
    ((Source.usingIso e).comp (d.summandRet i.val)) (d.indecomp i.val) i.property

end Marks

end LieVertices

end
end CommutingLifts
