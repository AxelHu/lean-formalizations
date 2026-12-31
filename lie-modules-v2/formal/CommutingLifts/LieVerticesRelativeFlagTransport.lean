module
public import CommutingLifts.LieVerticesRelativeFlagClass
public import CommutingLifts.LieVerticesRelativeActionOnClass

/-!
# Transport of the represented cycle and of its homology class
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}

variable {D : Type} [Lattice D] [BoundedOrder D]

open Flags

open Flags.Symmetry FlagAction Differential Matrix

namespace FlagView

variable (d : FlagView E Y D) (m : Motion E Y)

theorem pack_move (σ : D ≃o D) (h : ∀ x, d.tag (m.perm x) = σ (d.tag x)) (a : List P) :
    d.pack (a.map m.perm) = (d.pack a).map σ.toOrderEmbedding.toEmbedding := by
  have he : (a.map m.perm).map d.tag = (a.map d.tag).map σ := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => h x
  rw [pack,pack,he,Finset.map_insert,Finset.map_insert]
  change insert ⊥ (insert ⊤ _) = insert (σ ⊥) (insert (σ ⊤) _)
  rw [map_bot,map_top,List.toFinset_map,Finset.map_eq_image]
  rfl

variable [Fintype P] [Fintype D] {K : Type} [Field K]

omit [Fintype D] in
theorem write_move (σ : D ≃o D) (h : ∀ x, d.tag (m.perm x) = σ (d.tag x))
    {f g : St K E Y} (he : ∀ a, g.val (a.map m.perm) = f.val a)
    {s t : Full D} (ht : t.val = s.val.map σ.toOrderEmbedding.toEmbedding) :
    d.write K g t = d.write K f s := by
  by_cases hn : d.write K f s ≠ 0
  · obtain ⟨a,ha,ha'⟩ := d.write_support hn
    have ht' := (d.pack_move m σ h a).trans ((congrArg
      (Finset.map σ.toOrderEmbedding.toEmbedding) ha').trans ht.symm)
    rw [d.write_at f ha s ha',d.write_at g ((m.chamber a).mpr ha) t ht',he]
  rw [not_not.mp hn]
  by_contra hv
  obtain ⟨b,hb,hb'⟩ := d.write_support hv
  let a := b.map m.perm.symm
  have ha : a.map m.perm = b := by
    rw [show a = b.map m.perm.symm from rfl,List.map_map]
    exact map_fixed fun _ _ => m.perm.apply_symm_apply _
  have hc : Chamber E Y a := (m.chamber a).mp (ha.symm ▸ hb)
  have hs : d.pack a = s.val := by
    apply Finset.map_injective σ.toOrderEmbedding.toEmbedding
    rw [← d.pack_move m σ h,ha,hb',ht]
  apply hn
  rw [d.write_at g hb t hb',← ha,he] at hv
  rw [d.write_at f hc s hs]
  exact hv

variable {G : Type} [Group G] [Symmetry G D]

theorem class_move (γ : G) (h : ∀ x, d.tag (m.perm x) = relabel γ (d.tag x))
    {f g : St K E Y} (he : ∀ a, g.val (a.map m.perm) = f.val a) :
    chains K D G γ (d.toClass K f) = d.toClass K g := by
  have hh (s : Full D) : (d.cycleMap K g).val (γ • s) = (d.cycleMap K f).val s :=
    d.write_move m (relabel γ) h he (data γ s)
  exact outer_class (d := (mat D K)ᵀ) (X := Full D) (boundaries_fixed (G := G) K)
    (Morse.Matching.transpose_sq (square K _ _)) γ (d.cycleMap K f) (d.cycleMap K g) hh

end FlagView

end
end CommutingLifts.LieVertices.Relative
