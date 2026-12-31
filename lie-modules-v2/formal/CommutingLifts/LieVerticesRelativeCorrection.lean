module
public import CommutingLifts.LieVerticesRelativeResidual

/-!
# A single transverse row fills the hyperplane residual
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


def correction (x : P) (f : List P → A) (l : P) (a : List P) :=
  if l = x then (-1 : ℤ)^a.length • f a else 0

theorem correction_cycle (hf : Cycle H Y f) (x l : P) :
    Cycle H Y (correction x f l) := by
  constructor
  · exact fun a hn => hf.support (fun he => hn (by simp [correction,he]))
  · intro a b
    by_cases hx : l = x
    · simp only [correction,ite_eq_left hx,List.length_append,List.length_cons,
        ← smul_sum,hf.panel,smul_zero]
    · simp [correction,hx]

theorem correction_rows (hf : Cycle H Y f) (hx : Point E H x) :
    OpenRows E H Y (correction x f) where
  rows := by
    intro l s hn
    have he : l = x := Classical.byContradiction (fun h => hn (by simp [correction,h]))
    exact ⟨he.symm ▸ hx,(correction_cycle hf x l).support hn⟩
  interiors l := (correction_cycle hf x l).interior

theorem Cut.open_boundary (h : Cut E H) (hy : Y ≤ H) {w : P → List P → A}
    (hw : OpenRows E H Y w) (ha : Inside H a) :
    lastFace (extend E H Y w) a = (-1 : ℤ)^a.length • ∑ l, w l a := by
  rw [lastFace,← h.end_sum hy (h.open_extension hy hw).support ha,
    extend,h.load_assemble (across_sound hw.rows),h.terminal_sum hw.rows ha]

theorem Cut.fill_residual (h : Cut E H) (hy : Y ≤ H)
    (hf : ShortCycle E Y f) (hz : VanishFront E H f) :
    ∃ g, Interior E Y g ∧ lastFace g = f := by
  have hc := h.short_residual hf hz
  obtain ⟨x,hx⟩ : ∃ x, Point E H x := by
    obtain ⟨x⟩ := h.has_point
    exact ⟨x.val,x.property⟩
  have hw := correction_rows hc hx
  have hi := h.open_extension hy hw
  refine ⟨_,hi,h.residual_eq hi.last hf ?_ hz ?_⟩
  · intro l a hl ha
    rw [h.short_raise hy hw hl ha]
    exact (correction_cycle hc x l).panel a []
  · intro a ha
    rw [h.open_boundary hy hw ha]
    simp only [correction,sum_ite_eq',ite_eq_left (mem_univ _),smul_smul,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

end
end CommutingLifts.LieVertices.Relative
