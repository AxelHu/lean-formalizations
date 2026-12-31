module
public import CommutingLifts.LieVerticesRelativeFilling

/-!
# When the forbidden subspace is zero, the full complex is a cone
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Translations


omit [Fintype P] in
theorem Chamber.cone_end (ha : Chamber E ⊥ (a ++ [x])) : x = E := by
  have hw := ha.walk
  have he := hw.end_le bot_le
  rw [finish_snoc] at he
  apply dim_eq he
  have hl := hw.level
  rw [finish_snoc] at hl
  exact (ha.length.symm.trans hl.symm).le

theorem Cycle.cone_zero (h : 0 < dim E) (hf : Cycle E ⊥ f) : f = 0 := by
  funext a
  by_contra hn
  have hc := hf.support hn
  cases a using List.reverseRecOn with
  | nil =>
    have he := hc.length
    rw [List.length_nil,Geometry.zero] at he
    omega
  | append_singleton a x =>
    have he := hf.panel a []
    rw [sum_eq_single x] at he
    · exact hn he
    · intro y _ hy
      exact Classical.byContradiction fun hm =>
        hy ((hf.support hm).cone_end.trans hc.cone_end.symm)
    · simp

theorem cone_vanish {R : Type} [CommRing R] [Module R A] (h : 0 < dim E)
    (f : top R A E ⊥) : f = 0 :=
  Subtype.ext ((mem_top.mp f.property).cone_zero h)

def coneBoundary (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (h : 0 < dim E) :
    partialTop R A E ⊥ ≃ₗ[R] truncated R A E ⊥ :=
  LinearEquiv.ofBijective (terminal R A E ⊥) (by
    refine ⟨?_,terminal_surjective R A bot_le⟩
    intro f g he
    have hz : terminal R A E ⊥ (f-g) = 0 := by rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp (Subtype.ext (((terminal_zero _).mp hz).cone_zero h)))

def reduceShort (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (E Y : P)
    (e : A ≃ₗ[R] R) : truncated R A E Y ≃ₗ[R] truncated R R E Y := by
  let map {B C : Type} [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
      (d : B ≃ₗ[R] C) (f : truncated R B E Y) : truncated R C E Y :=
    ⟨d ∘ f.val,by
      have hf : ShortCycle E Y f.val := f.property
      exact ⟨fun _ hn => hf.support (fun he => hn (by simp [he])),
        fun a b => by simp only [Function.comp_apply,← map_sum,hf.panel,map_zero]⟩⟩
  exact
    { toFun := map e
      invFun := map e.symm
      left_inv f := Subtype.ext (funext fun _ => e.symm_apply_apply _)
      right_inv f := Subtype.ext (funext fun _ => e.apply_symm_apply _)
      map_add' f g := Subtype.ext (funext fun _ => e.map_add _ _)
      map_smul' r f := Subtype.ext (funext fun _ => e.map_smul _ _) }

end
end CommutingLifts.LieVertices.Relative
