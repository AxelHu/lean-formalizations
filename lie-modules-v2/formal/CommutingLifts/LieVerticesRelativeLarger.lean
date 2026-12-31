module
public import CommutingLifts.LieVerticesRelativeInvariants

/-!
# All ambient translations act trivially on the invariant direction factor
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem sub_tau (h : U ≤ m.plane) (u : U) :
    m.tau (le_rfl : m.plane ≤ m.plane) ⟨u.val,h u.property⟩ = m.tau h u := rfl

theorem replace_shift (h : U ≤ m.plane) (t : m.plane)
    {a : List (Space K V)} (ha : Chamber ⊤ (toDual U) a) :
    ∃ u : U, (m.action le_rfl h).send t a = (m.action h h).send u a := by
  let X := ofDual (finish ⊥ a)
  have he : X ⊔ U = ⊤ := ha.walk.end_good (by simp)
  have hv : t.val ∈ X ⊔ U := by rw [he]; exact Submodule.mem_top
  obtain ⟨x,hx,u,hu,hxu⟩ := Submodule.mem_sup.mp hv
  let v : U := ⟨u,hu⟩
  let v' : m.plane := ⟨u,h hu⟩
  let w := t - v'
  have hw : w.val ∈ X := by
    change t.val - u ∈ X
    rwa [← hxu,add_sub_cancel_right]
  refine ⟨v,?_⟩
  have hh : (m.action le_rfl h).send w a = a := by
    apply map_fixed
    intro z hz
    have ht : X ≤ ofDual z := (ha.walk.bounds hz).2
    exact congrArg toDual (m.uniform le_rfl w (ht hw))
  have htv : t = w + v' := (sub_add_cancel t v').symm
  rw [htv,Translations.send_add,hh]
  rfl

theorem constant_plane (h : U ≤ m.plane) {A : Type} [AddCommGroup A]
    {f : List (Space K V) → A} (hs : OnFlags ⊤ (toDual U) f)
    (hf : (m.action h h).Constant f) : (m.action le_rfl h).Constant f := by
  intro t a
  by_cases ha : Chamber ⊤ (toDual U) a
  · obtain ⟨u,he⟩ := m.replace_shift h t ha
    rw [he,hf]
  · have h₁ : f a = 0 := Classical.byContradiction fun hn => ha (hs hn)
    rw [h₁]
    by_contra hn
    exact ha (((m.action le_rfl h).send_chamber t a).mp (hs hn))

variable [Fintype (Space K V)] [Fintype U]

theorem split_constant (R : Type) [CommRing R] (h : U ≤ m.plane) (f : m.image R h) :
    (m.action le_rfl h).Constant (m.split R h f.val).val := by
  apply m.constant_plane h (mem_top.mp (m.split R h f.val).property).support
  obtain ⟨z,hz⟩ := (m.split_image R h f.val).mp f.property
  rw [← hz]
  exact (m.action h h).norm_constant z

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
