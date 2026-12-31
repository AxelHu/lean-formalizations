module
public import CommutingLifts.LieVerticesRelativeNatural

/-!
# Interior relations determine all coefficients from a first transverse step
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable [Fintype P] {A : Type} [AddCommGroup A] {f : List P → A}
    {F : List P → P → List P → A}

structure Interior (E Y : P) (f : List P → A) : Prop where
  support : OnFlags E Y f
  panel (a : List P) (v : P) (b : List P) : ∑ t, f (a ++ t :: v :: b) = 0

theorem Cycle.interior (hf : Cycle E Y f) : Interior E Y f :=
  ⟨hf.support,fun a v b => hf.panel a (v::b)⟩

theorem Cut.interior_ext (h : Cut E H) (hy : Y ≤ H) {g : List P → A}
    (hf : Interior E Y f) (hg : Interior E Y g)
    (he : ∀ l, Point E H l → ∀ s, Chamber H Y s →
      f (l :: raiseBy l s) = g (l :: raiseBy l s)) : f = g := by
  apply h.load_ext hy hf.support hg.support
  funext a
  induction a using List.reverseRecOn with
  | nil =>
    funext x b
    by_cases hc : Chart E H Y [] x b
    · have hl : Point E H x := ⟨hc.rise.1,by rw [h.rise_dim hc.rise,finish_nil,Geometry.zero]⟩
      rw [load,load,ite_eq_left hc,ite_eq_left hc]
      exact he x hl b hc.small
    · simp [load,hc]
  | append_singleton a v ih =>
    funext x b
    by_cases hc : Chart E H Y (a ++ [v]) x b
    · have hv := hc.rise.2
      rw [finish_snoc] at hv
      subst v
      have ha := (inside_append.mp hc.inside).1
      have hx := hc.rise.1
      have hb : Window H x b := fun _ h' => hc.interval h'
      have h₁ := (h.mixed_sum hy hf.support ha hx hb).trans (hf.panel _ _ _)
      have h₂ := (h.mixed_sum hy hg.support ha hx hb).trans (hg.panel _ _ _)
      rw [ih] at h₁
      exact add_right_cancel (h₁.trans h₂.symm)
    · simp [load,hc]

omit [Fintype P] in
theorem cut_above (hy : Y < E) : ∃ H, Cut E H ∧ Y ≤ H := by
  generalize hd : dim E - dim Y = d
  induction d generalizing Y with
  | zero =>
    have := Geometry.mono hy
    omega
  | succ d ih =>
    by_cases h : dim E = dim Y + 1
    · exact ⟨Y,⟨hy.le,h⟩,le_rfl⟩
    obtain ⟨l,hl,hr,hn⟩ := Geometry.atom hy.not_ge
    have he : dim (l ⊔ Y) = dim Y + 1 := by
      have := Geometry.modular l Y
      rw [atom_inf hr hn,Geometry.zero,hr] at this
      omega
    have hu : l ⊔ Y < E := lt_of_le_of_ne (sup_le hl hy.le) (by rintro he'; rw [he'] at he; exact h he)
    obtain ⟨H,hH,hm⟩ := ih hu (by omega)
    exact ⟨H,hH,le_sup_right.trans hm⟩

end
end CommutingLifts.LieVertices.Relative
