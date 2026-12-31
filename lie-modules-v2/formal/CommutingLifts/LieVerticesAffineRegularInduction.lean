module

public import CommutingLifts.LieVerticesAffineRegularStep

/-!
# The empty building, finite freeness, and the rank induction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

variable (R : Type) [CommRing R]

def emptyB (h : dim H = 0) : B R H ≃ₗ[R] R :=
  LinearEquiv.ofBijective
    { toFun f := f.val []
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } (by
    have he {f : B R H} {a : List P} (hn : f.val a ≠ 0) : a = [] := by
      have hh : Interior H ⊥ f.val := f.property
      have hl := (hh.support hn).length
      exact List.length_eq_zero_iff.mp (by omega)
    constructor
    · intro f g hfg
      apply Subtype.ext
      funext a
      by_cases ha : a = []
      · subst a
        exact hfg
      have hf : f.val a = 0 := Classical.byContradiction fun hn => ha (he hn)
      have hg : g.val a = 0 := Classical.byContradiction fun hn => ha (he hn)
      exact hf.trans hg.symm
    · intro r
      let f (a : List P) := if a = [] then r else 0
      have hf : Interior H ⊥ f := by
        constructor
        · intro a hn
          have ha : a = [] := Classical.byContradiction fun hg => hn (ite_eq_right hg)
          subst a
          exact ⟨trivial,by rw [Geometry.zero,h]; rfl⟩
        · intro a v b
          simp [f]
      exact ⟨⟨f,hf⟩,by change f [] = r; simp [f]⟩)

theorem ordinary_free (H : P) : Module.Free R (B R H) ∧ Module.Finite R (B R H) := by
  generalize hd : dim H = n
  induction n generalizing H with
  | zero =>
    exact ⟨Module.Free.of_equiv (emptyB R hd).symm,Module.Finite.equiv (emptyB R hd).symm⟩
  | succ n ih =>
    have hn : ¬H ≤ ⊥ := fun he => Nat.succ_ne_zero n (hd.symm.trans
      (dim_bot.mpr (le_bot_iff.mp he)))
    obtain ⟨z,he,hz,_⟩ := Geometry.atom hn
    have aux (c : Col H z) := ih c.val (Nat.succ.inj (c.property.1.gap.symm.trans hd))
    let : ∀ c : Col H z, Module.Free R (B R c.val) := fun c => (aux c).1
    let : ∀ c : Col H z, Module.Finite R (B R c.val) := fun c => (aux c).2
    exact ⟨Module.Free.of_equiv (cols R hz he).symm,Module.Finite.equiv (cols R hz he).symm⟩

def emptyPair (h : Cut E H) (hy : Point E H Y) (hd : dim H = 0) :
    Hom R E H Y ≃ₗ[R] R := by
  have he : Y = E := dim_eq hy.1.1 (by rw [hy.2,h.gap,hd])
  subst Y
  exact (LinearEquiv.arrowCongr (emptyB R hd) (emptyEquiv R R E).symm).trans
    (LinearMap.ringLmapEquivSelf R R R)

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart.Action

variable [FiniteDimensional K W] [Fintype (Space K W)]

theorem start [FiniteDimensional K V] {s : Chart K W V} (A : s.Action)
    (hd : finrank K V = 0) : Reads (A.op R) := by
  let : Subsingleton V := (Module.finrank_eq_zero_iff_of_free K V).mp hd
  have h (g : V ≃ₗ[K] V) : g = 1 := LinearEquiv.ext fun _ => Subsingleton.elim _ _
  let e := emptyPair R s.cut s.point (s.height.trans hd)
  refine ⟨e.toLinearMap,?_,?_⟩
  · intro x y he
    have ht : e (A.op R 1 x) = e (A.op R 1 y) := congrFun he 1
    rw [A.op_one,A.op_one] at ht
    exact e.injective ht
  · intro f
    refine ⟨e.symm (f 1),funext fun g => ?_⟩
    change e (A.op R g _) = f g
    rw [h g,A.op_one,LinearEquiv.apply_symm_apply]

/-- The regularity induction keeps the original flags and coefficient ring
throughout. At rank zero the empty word in each factor is the last coordinate. -/
theorem reads [FiniteDimensional K V] {s : Chart K W V} (A : s.Action) :
    Reads (A.op R) := by
  generalize hd : finrank K V = n
  induction n generalizing V with
  | zero => exact A.start R hd
  | succ n ih =>
    let U := Fin n → K
    have hu : finrank K U = n := (Module.finrank_pi K).trans (Fintype.card_fin n)
    have he : finrank K V = finrank K (K × U) := by
      rw [Module.finrank_prod,Module.finrank_self,hu,hd,add_comm]
    let e := LinearEquiv.ofFinrankEq _ _ he
    exact A.step R e (by rw [s.height,hd]; omega) (ih (A.shrink e) hu)

end Chart.Action

end
end CommutingLifts.LieVertices.AffineRegular
