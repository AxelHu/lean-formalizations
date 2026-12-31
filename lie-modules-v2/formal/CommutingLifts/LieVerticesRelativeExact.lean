module
public import CommutingLifts.LieVerticesRelativeModules

/-!
# The short exact sequence for a hyperplane cut
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem extendRows_apply (g : Sections E H → top R A H Y) (l : Sections E H) :
    extendRows g l.val = (g l).val := by
  rw [extendRows,dite_eq_left l.property]

theorem augment_eval (g : Sections E H → top R A H Y) (s : List P) :
    (augment R A Y E H g).val s = ∑ x : P, extendRows g x s := by
  change (∑ l, g l).val s = _
  rw [Submodule.coe_sum]
  change (∑ l : Sections E H, (g l).val : List P → A) s = _
  rw [Finset.sum_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (Point E H) (fun x => extendRows g x s)]
  have hz (x : {x // ¬Point E H x}) : extendRows g x.val s = 0 := by
    rw [extendRows,dite_eq_right x.property]; rfl
  simp_rw [hz,extendRows_apply]
  simp

theorem restrict_injective (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (hy : Y ≤ H) : Function.Injective (restrictLine R A h hy) := by
  intro f g he
  apply Subtype.ext
  have hh := congrArg extendRows he
  rw [extend_restrict,extend_restrict] at hh
  rw [← h.extend_read hy (mem_top.mp f.property),hh,h.extend_read hy (mem_top.mp g.property)]

theorem augment_restrict (h : Cut E H) (hy : Y ≤ H) (f : top R A E Y) :
    augment R A Y E H (restrictLine R A h hy f) = 0 := by
  apply Subtype.ext
  funext s
  rw [augment_eval,extend_restrict]
  exact (h.read_kernel hy (mem_top.mp f.property)).sum s

theorem extendRows_kernel {g : Sections E H → top R A H Y}
    (hg : augment R A Y E H g = 0) : KernelRows E H Y (extendRows g) := by
  have hc (x : P) : Cycle H Y (extendRows g x) := by
    rw [extendRows]
    split
    next h => exact mem_top.mp (g ⟨x,h⟩).property
    next => exact ⟨fun _ hn => (hn rfl).elim,fun _ _ => by simp⟩
  refine ⟨?_,hc,?_⟩
  · intro x b hn
    refine ⟨?_,(hc x).support hn⟩
    by_contra he
    rw [extendRows,dite_eq_right he] at hn
    exact hn rfl
  · intro s
    rw [← augment_eval,hg]
    rfl

theorem recursion (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (hy : Y ≤ H) :
    Function.Exact (restrictLine R A h hy) (augment R A Y E H) := by
  intro g
  constructor
  · intro hg
    have hk := extendRows_kernel hg
    let f : top R A E Y := ⟨extend E H Y (extendRows g),h.extend_cycle hy hk⟩
    refine ⟨f,?_⟩
    funext l
    apply Subtype.ext
    change read E H Y (extend E H Y (extendRows g)) l.val = (g l).val
    rw [h.read_extend hk,extendRows_apply]
  · rintro ⟨f,rfl⟩
    exact augment_restrict h hy f

theorem augment_surjective (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (Y : P) : Function.Surjective (augment R A Y E H) := by
  obtain ⟨l⟩ := h.has_point
  intro f
  exact ⟨fun t => if t = l then f else 0, show (∑ t, if t = l then f else 0) = f by simp⟩

def lineEquiv (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (h : Cut E H) (hy : Y ≤ H) :
    top R A E Y ≃ₗ[R] LinearMap.ker (augment R A Y E H) :=
  LinearEquiv.ofBijective
    ((restrictLine R A h hy).codRestrict _ (fun f => augment_restrict h hy f))
    ⟨fun _ _ he => restrict_injective R A h hy (congrArg Subtype.val he),
      fun g => by
        obtain ⟨f,hf⟩ := (recursion R A h hy g.val).mp g.property
        exact ⟨f,Subtype.ext hf⟩⟩

end
end CommutingLifts.LieVertices.Relative
