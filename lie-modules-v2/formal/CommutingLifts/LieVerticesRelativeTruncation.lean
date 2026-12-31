module
public import CommutingLifts.LieVerticesRelativeModular

/-!
# Deleting the last rank, including the augmented degree minus one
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


/-- Top chambers of the truncation with one fewer rank. -/
structure Short (E Y : P) (a : List P) : Prop where
  walk : Walk E Y ⊥ a
  length : dim Y + a.length + 1 = dim E

structure ShortCycle (E Y : P) (f : List P → A) : Prop where
  support : ∀ ⦃s⦄, f s ≠ 0 → Short E Y s
  panel (a b : List P) : ∑ t, f (a ++ t :: b) = 0

omit [Fintype P] in
theorem Short.inside (ha : Short E Y a) : Inside E a :=
  fun _ hz => (ha.walk.bounds hz).2.trans (ha.walk.end_le bot_le)

theorem ShortCycle.sub (hf : ShortCycle E Y f) (hg : ShortCycle E Y g) :
    ShortCycle E Y (f-g) where
  support := by
    intro a hn
    by_cases hz : f a = 0
    · exact hg.support (fun he => hn (by simp [hz,he]))
    · exact hf.support hz
  panel a b := by
    simp only [Pi.sub_apply,sum_sub_distrib,hf.panel,hg.panel,sub_self]

theorem Interior.last (hf : Interior E Y f) : ShortCycle E Y (lastFace f) := by
  constructor
  · intro a hn
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hn
    have he := hf.support hz
    refine ⟨(walk_insert.mp he.walk).1,?_⟩
    have := he.length
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    omega
  · intro a b
    unfold lastFace
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [List.append_assoc,List.cons_append]
    cases b with
    | nil => exact hf.panel a x []
    | cons y b => exact hf.panel a y (b ++ [x])

theorem Interior.closed (hf : Interior E Y f) : lastFace f = 0 ↔ Cycle E Y f :=
  ⟨fun hz => cycle_of_interior hf (congrFun hz),fun hc => funext fun a => hc.panel a []⟩

def truncated (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (E Y : P) :
    Submodule R (List P → A) where
  carrier := {f | ShortCycle E Y f}
  zero_mem' := ⟨fun _ hn => (hn rfl).elim,fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    change ShortCycle E Y f at hf
    change ShortCycle E Y g at hg
    constructor
    · intro a hn
      by_cases hz : f a = 0
      · exact hg.support (fun he => hn (by simp [hz,he]))
      · exact hf.support hz
    · intro a b
      simp only [Pi.add_apply,sum_add_distrib,hf.panel,hg.panel,add_zero]
  smul_mem' := by
    intro r f hf
    change ShortCycle E Y f at hf
    constructor
    · exact fun _ hn => hf.support (fun he => hn (by simp [he]))
    · intro a b
      simp only [Pi.smul_apply,← smul_sum,hf.panel,smul_zero]

def terminal (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (E Y : P) :
    partialTop R A E Y →ₗ[R] truncated R A E Y where
  toFun f := ⟨lastFace f.val,(show Interior E Y f.val from f.property).last⟩
  map_add' f g := by
    apply Subtype.ext
    funext a
    change (∑ x, (f.val + g.val) (a ++ [x])) = lastFace f.val a + lastFace g.val a
    simp only [Pi.add_apply,lastFace,sum_add_distrib]
  map_smul' r f := by
    apply Subtype.ext
    funext a
    change (∑ x, (r • f.val) (a ++ [x])) = r • lastFace f.val a
    simp only [Pi.smul_apply,lastFace,smul_sum]

theorem terminal_zero {R : Type} [CommRing R] [Module R A] (f : partialTop R A E Y) :
    terminal R A E Y f = 0 ↔ Cycle E Y f.val := by
  rw [← (show Interior E Y f.val from f.property).closed]
  exact Subtype.ext_iff

end
end CommutingLifts.LieVertices.Relative
