module
public import CommutingLifts.LieVerticesRelativeCharts

/-!
# Integral and field-valued top coefficients and the chart transform
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {A : Type} [AddCommGroup A] {f : List P → A} {F : List P → P → List P → A}

def OnFlags (E Y : P) (f : List P → A) := ∀ ⦃s⦄, f s ≠ 0 → Chamber E Y s

/-- The signed boundary in any given panel has a common sign.
The empty word is allowed as a face of the one-step building. -/
structure Cycle [Fintype P] (E Y : P) (f : List P → A) : Prop where
  support : OnFlags E Y f
  panel (a b : List P) : ∑ x : P, f (a ++ x :: b) = 0

def load (E H Y : P) (f : List P → A) (a : List P) (x : P) (b : List P) :=
  if Chart E H Y a x b then f (splice a x b) else 0

def Sound (E H Y : P) (F : List P → P → List P → A) :=
  ∀ ⦃a x b⦄, F a x b ≠ 0 → Chart E H Y a x b

theorem load_sound (E H Y : P) (f : List P → A) : Sound E H Y (load E H Y f) := by
  intro a x b hn
  by_contra he
  exact hn (ite_eq_right he)

def assemble (E H Y : P) (F : List P → P → List P → A) (s : List P) : A :=
  if h : ∃ z : List P × P × List P,
      Chart E H Y z.1 z.2.1 z.2.2 ∧ s = splice z.1 z.2.1 z.2.2 then
    F h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

theorem Cut.assemble_on (h : Cut E H) (hy : Y ≤ H) (F : List P → P → List P → A) :
    OnFlags E Y (assemble E H Y F) := by
  intro s hs
  rw [assemble] at hs
  split at hs
  next he =>
    obtain ⟨hg,hs'⟩ := he.choose_spec
    rw [hs']
    exact h.lift_chamber hy hg.rise hg.small
  next => contradiction

theorem Cut.load_assemble (h : Cut E H) (hf : Sound E H Y F) :
    load E H Y (assemble E H Y F) = F := by
  funext a x b
  rw [load]
  split
  next hg =>
    rw [assemble]
    split
    next he =>
      obtain ⟨ha,hx,hb⟩ := h.split_unique hg he.choose_spec.1 he.choose_spec.2
      rw [← ha,← hx,← hb]
    next he => exact (he ⟨⟨a,x,b⟩,hg,rfl⟩).elim
  next hg => exact (Classical.byContradiction fun hn => hg (hf (Ne.symm hn)))

theorem Cut.load_ext (h : Cut E H) (hy : Y ≤ H) {g : List P → A}
    (hf : OnFlags E Y f) (hg : OnFlags E Y g)
    (he : load E H Y f = load E H Y g) : f = g := by
  funext s
  by_cases hu : Chamber E Y s
  · obtain ⟨a,x,b,hc,rfl⟩ := h.exists_chart hy hu
    exact (ite_eq_left hc).symm.trans
      ((congrFun (congrFun (congrFun he a) x) b).trans (ite_eq_left hc))
  · have h₁ : f s = 0 := Classical.byContradiction fun ne => hu (hf ne)
    have h₂ : g s = 0 := Classical.byContradiction fun ne => hu (hg ne)
    rw [h₁,h₂]

theorem Cut.read_actual (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hx : ¬x ≤ H) (he : raiseBy x (project H b) = b) :
    f (a ++ x :: b) = load E H Y f a x (project H b) := by
  rw [load,splice,he]
  split
  · rfl
  next hc =>
    by_contra hn
    obtain ⟨hr,hs,_⟩ := h.split hy (ha.bound bot_le) hx (hf hn)
    exact hc ⟨hr,hs⟩

theorem Cut.read_splice (h : Cut E H) (hy : Y ≤ H) (hf : OnFlags E Y f)
    (ha : Inside H a) (hx : Side E H x) (hb : ∀ z ∈ b, x ⊓ H ≤ z ∧ z ≤ H) :
    f (splice a x b) = load E H Y f a x b := by
  have he : project H (raiseBy x b) = b := by
    rw [project,raiseBy,List.map_map]
    exact map_fixed fun z hz => (h.lift hx (hb z hz).1 (hb z hz).2).2
  rw [splice,h.read_actual hy hf ha hx.2 (by rw [he]),he]

end
end CommutingLifts.LieVertices.Relative
