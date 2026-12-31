module

public import CommutingLifts.LieVerticesAffineRegularColumns

/-!
# Suspension and integral reconstruction of the ordinary building
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P]
    {E H Y x y z u v : P} {a b c s t : List P}
variable [Fintype P] {A : Type} [AddCommGroup A] {f g : List P → A}

open Relative.Translations

omit [Fintype P] in
theorem last_cut (h : Cut H u) (hs : Short H ⊥ a) (ha : Relative.Inside u a) :
    finish ⊥ a = u := by
  apply dim_eq (ha.bound bot_le)
  rw [hs.walk.level]
  have := h.gap
  have := hs.length
  omega

variable (R : Type) [CommRing R]

/-- Suspend a chamber cycle in one hyperplane along the distinguished point.
The result vanishes on every other hyperplane avoiding that point. -/
theorem suspension (hz : dim z = 1) (he : z ≤ H) (c : Col H z) (v : B R c.val) :
    ∃ w : B R H, col R c w = v ∧ ∀ d : Col H z, d ≠ c → col R d w = 0 := by
  let h := c.property.1
  have hp : Point H c.val z := ⟨⟨he,c.property.2⟩,hz⟩
  let W (x : P) : List P → R :=
    if x = z then ((-1 : ℤ)^dim c.val) • v.val else 0
  have hv : Interior c.val ⊥ v.val := v.property
  have hw : OpenRows H c.val ⊥ W := by
    have hs (x : P) : Interior c.val ⊥ (W x) := by
      by_cases hx : x = z
      · rw [show W x = _ from ite_eq_left hx]
        refine ⟨fun _ hn => hv.support (fun h' => hn (by simp [h'])),?_⟩
        intro a y b
        simp only [Pi.smul_apply,← smul_sum,hv.panel,smul_zero]
      · rw [show W x = _ from ite_eq_right hx]
        exact ⟨fun _ hn => (hn rfl).elim,fun _ _ _ => by simp⟩
    refine ⟨?_,hs⟩
    intro x a hn
    have hx : x = z := Classical.byContradiction fun hn' => hn (by simp [W,hn'])
    exact ⟨hx.symm ▸ hp,(hs x).support hn⟩
  let w : B R H := ⟨extend H c.val ⊥ W,h.open_extension bot_le hw⟩
  have hw' : Interior H ⊥ w.val := w.property
  refine ⟨w,Subtype.ext (funext fun a => ?_),fun d hdc => Subtype.ext (funext fun a => ?_)⟩
  · by_cases ha : Relative.Inside c.val a
    · rw [col_at R c w ha,← last_at hw']
      change lastFace (extend H c.val ⊥ W) a = _
      rw [h.open_boundary bot_le hw ha]
      simp only [W,ite_apply,Pi.smul_apply,Pi.zero_apply,sum_ite_eq',mem_univ,ite_true]
      by_cases hv' : v.val a = 0
      · simp [hv']
      have hl := (hv.support hv').length
      rw [Geometry.zero,zero_add] at hl
      rw [hl,← mul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
    · have hz' : v.val a = 0 := Classical.byContradiction fun hn => ha ((hv.support hn).inside)
      change rear c.val (fun t => w.val (t ++ [H])) a = _
      simp [rear,ha,hz']
  · by_cases ha : Relative.Inside d.val a
    · rw [col_at R d w ha,← last_at hw']
      change lastFace w.val a = 0
      by_contra hn
      have hs := hw'.last.support hn
      have hd := last_cut d.property.1 hs ha
      have hn' : ¬ Relative.Inside c.val a := fun hi =>
        hdc (Subtype.ext (hd.symm.trans (last_cut h hs hi)))
      have hm : ¬z ≤ finish ⊥ a := by rw [hd]; exact d.property.2
      obtain ⟨b,x,s,rfl,hi,hx⟩ := first_outside hn'
      rw [finish_append,finish_cons] at hm
      refine hn (through (fun e => ¬z ≤ e) h hw'.last ?_ hi hx hm)
      intro l u hl hu hl' hp'
      change lastFace (extend H c.val ⊥ W) _ ≠ 0 at hl'
      rw [h.short_raise bot_le hw hl hu] at hl'
      have hne : l ≠ z := by
        intro ht
        apply hp'
        rw [finish_raise,ht]
        exact le_sup_left
      simp [lastFace,W,hne] at hl'
    · change rear d.val (fun t => w.val (t ++ [H])) a = 0
      simp [rear,ha]

theorem col_surj (hz : dim z = 1) (he : z ≤ H) (v : ∀ c : Col H z, B R c.val) :
    ∃ w : B R H, ∀ c : Col H z, col R c w = v c := by
  choose u hu hu' using fun c => suspension R hz he c (v c)
  refine ⟨∑ c, u c,fun c => ?_⟩
  rw [map_sum,sum_eq_single c]
  · exact hu c
  · exact fun d _ hd => hu' d c (Ne.symm hd)
  · simp

def cols (hz : dim z = 1) (he : z ≤ H) :
    B R H ≃ₗ[R] ∀ c : Col H z, B R c.val :=
  LinearEquiv.ofBijective (LinearMap.pi (col R)) (by
    constructor
    · exact (injective_iff_map_eq_zero _).mpr fun _ hu =>
        col_ext R hz he (congrFun hu)
    · exact fun v => (col_surj R hz he v).imp fun _ hu => funext hu)

end
end CommutingLifts.LieVertices.AffineRegular
