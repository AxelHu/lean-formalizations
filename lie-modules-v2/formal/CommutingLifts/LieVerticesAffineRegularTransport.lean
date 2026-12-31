module

public import CommutingLifts.LieVerticesAffineRegularPairing

/-!
# Naturality of ordinary flag duality
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module OrderDual
namespace View

variable {P D : Type} [Lattice P] [BoundedOrder P] [Geometry P]
    [Lattice D] [BoundedOrder D] (d : P ≃o Dᵒᵈ)
    (m : Move P)

theorem pack_relabel (σ : D ≃o D) (h : ∀ x, tag d (m.e x) = σ (tag d x)) (a : List P) :
    pack d (a.map m.e) = (pack d a).map σ.toOrderEmbedding.toEmbedding := by
  have he : (a.map m.e).map (tag d) = (a.map (tag d)).map σ := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => h x
  rw [pack,pack,he,Finset.map_insert]
  change insert ⊤ _ = insert (σ ⊤) _
  rw [map_top,List.toFinset_map,Finset.map_eq_image]
  rfl

variable [Fintype P] {K : Type} [Field K]

theorem write_relabel (σ : D ≃o D) (h : ∀ x, tag d (m.e x) = σ (tag d x))
    {f g : B K (⊤ : P)} (he : ∀ a, g.val (a.map m.e) = f.val a)
    {s t : Flags.Full D} (ht : t.val = s.val.map σ.toOrderEmbedding.toEmbedding) :
    write d K g t = write d K f s := by
  by_cases hn : write d K f s ≠ 0
  · obtain ⟨a,ha,ha'⟩ := support d hn
    have ht' := (pack_relabel d m σ h a).trans ((congrArg
      (Finset.map σ.toOrderEmbedding.toEmbedding) ha').trans ht.symm)
    have hu := (m.chamber m.e.map_top m.e.map_bot a).mpr ha
    rw [write_at d f ha s ha',write_at d g hu t ht',he]
  rw [not_not.mp hn]
  by_contra hv
  obtain ⟨b,hb,hb'⟩ := support d hv
  let a := b.map m.e.symm
  have ha : a.map m.e = b := by simp [a,Function.comp_def]
  have hc : Complete a := (m.chamber m.e.map_top m.e.map_bot a).mp (ha.symm ▸ hb)
  have hs : pack d a = s.val := by
    apply Finset.map_injective σ.toOrderEmbedding.toEmbedding
    rw [← pack_relabel d m σ h,ha,hb',ht]
  apply hn
  rw [write_at d g hb t hb',← ha,he] at hv
  rw [write_at d f hc s hs]
  exact hv

variable [Fintype D]

theorem dual_ext (f g : Dual K (Coh K D))
    (h : ∀ (x : Flags.Full D) (hx : x.val.card = height d ⊤ + 1),
      f (Flags.Cut.q K (Flags.Ranked.unitCycle K (increasing d) x hx)) =
        g (Flags.Cut.q K (Flags.Ranked.unitCycle K (increasing d) x hx))) : f = g := by
  have ht := counted d K ⊤
  rw [tag_top,← whole d] at ht
  obtain ⟨a,ha,_⟩ := ht
  let e := a.coordinates K ha
  have he (i : a.cells) : f (e.symm (Pi.single i 1)) = g (e.symm (Pi.single i 1)) := by
    rw [← Flags.Ranked.coord (increasing d) K a ha i]
    change f (e.symm (e _)) = g (e.symm (e _))
    rw [e.symm_apply_apply]
    apply h
  apply LinearMap.ext
  intro y
  let w := e y
  have hw : ∑ i : a.cells, w i • (Pi.single i 1 : a.cells → K) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e.symm_apply_apply y]
  change f (e.symm w) = g (e.symm w)
  rw [← hw]
  simp only [map_sum,map_smul,he]

variable {G : Type} [Group G] [Flags.Symmetry G D]
open scoped Flags.Symmetry

abbrev outer (K G D : Type) [Field K] [Group G] [Lattice D] [BoundedOrder D]
    [Fintype D] [Flags.Symmetry G D] : Representation K G (Coh K D) :=
  FlagAction.outer (d := Flags.Symmetry.mat D K) (Flags.Symmetry.matrix K) (Flags.square K _ _)

theorem cohomology_move (γ : G)
    (h : ∀ x, tag d (m.e x) = Flags.Symmetry.relabel γ (tag d x))
    {f g : B K (⊤ : P)} (he : ∀ a, g.val (a.map m.e) = f.val a) (x : Coh K D) :
    cohomology d K (outer K G D γ x) g = cohomology d K x f := by
  have hh : (pair d K g).comp (outer K G D γ) = pair d K f := by
    apply dual_ext d
    intro y hy
    rw [LinearMap.comp_apply,outer,Flags.Ranked.act,unit_at,unit_at]
    exact write_relabel d m _ h he (Flags.Symmetry.data γ y)
  exact DFunLike.congr_fun hh x

end View

end
end CommutingLifts.LieVertices.AffineRegular
