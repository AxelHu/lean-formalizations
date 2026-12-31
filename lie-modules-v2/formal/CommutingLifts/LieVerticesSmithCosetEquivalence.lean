module

public import CommutingLifts.LieVerticesSmithCosets

/-!
# Norm coverage is equivalent to saturation, one orbit at a time

This also proves the converse direction of the unsigned assertion.
For the Lie lattice the base saturation hypothesis is already a
theorem.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms Signs Dynkin

variable {G : Type} [Group G] [Fintype G] (H : Subgroup G) (w : A ℤ G)

theorem norm_product (z : A ℤ G) (u : ideal w) (hu : z*w = u.val) :
    ((sub (regular ℤ G) H).norm z) * w = ((sub (action w) H).norm u).val := by
  rw [norm_apply,norm_apply]
  change right w _ = (ideal w).subtype _
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro h _
  change right w (regular ℤ G h.val z) = regular ℤ G h.val u.val
  rw [right_commutes]
  exact congrArg (regular ℤ G h.val) hu

theorem orbit_image (v : G ⧸ H → ℤ) :
    v ∈ ((plain G (G ⧸ H)).pull ℤ w).range ↔
      ∃ z : ideal w, ((sub (action w) H).norm z).val = orbitRead H v := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨z,hz⟩ := orbit_norm H v
    refine ⟨⟨z*w,z,rfl⟩,?_⟩
    rw [← norm_product H w z _ rfl,hz]
    exact (read_pull G _ _ _).symm
  · rintro ⟨z,hz⟩
    obtain ⟨a,ha⟩ := z.property
    obtain ⟨v',hv'⟩ := orbit_onto H (norm_fixed (sub (regular ℤ G) H) a)
    refine ⟨v',orbit_injective H ?_⟩
    exact (read_pull G _ _ _).trans
      ((congrArg (fun y => y*w) hv').trans ((norm_product H w a z ha).trans hz))

theorem coset_iff (hs : Saturated (ideal w)) :
    Saturated ((plain G (G ⧸ H)).pull ℤ w).range ↔
      fixed (sub (action w) H) ≤ LinearMap.range (sub (action w) H).norm := by
  rw [saturated_iff]
  constructor
  · intro hv x hx
    have hf : x.val ∈ fixed (sub (regular ℤ G) H) :=
      fun h => congrArg Subtype.val (hx h)
    obtain ⟨v,he⟩ := orbit_onto H hf
    have hc : (Fintype.card H : ℤ) • v ∈ ((plain G (G ⧸ H)).pull ℤ w).range := by
      refine (orbit_image H w _).mpr ⟨x,?_⟩
      rw [map_smul,he,norm_apply]
      simp only [show ∀ h, sub (action w) H h x = x from hx,sum_const,card_univ,
        Nat.cast_smul_eq_nsmul]
      rfl
    obtain ⟨y,hy⟩ := (orbit_image H w v).mp
      (hv v _ (Int.natCast_ne_zero.mpr Fintype.card_ne_zero) hc)
    exact ⟨y,Subtype.ext (hy.trans he)⟩
  · intro h v d hd hv
    obtain ⟨z,hz⟩ := (orbit_image H w _).mp hv
    have hm : orbitRead H v ∈ ideal w := by
      apply saturated_iff.mp hs _ d hd
      rw [← map_smul,← hz]
      exact ((sub (action w) H).norm z).property
    obtain ⟨y,hy⟩ := orbit_norm H v
    have he : (⟨_,hm⟩ : ideal w) ∈ fixed (sub (action w) H) := by
      intro g
      apply Subtype.ext
      change sub (regular ℤ G) H g (orbitRead H v) = orbitRead H v
      rw [← hy]
      exact norm_fixed _ _ g
    obtain ⟨a,ha⟩ := h he
    exact (orbit_image H w _).mpr ⟨a,congrArg Subtype.val ha⟩

theorem integral_iff_coset {n : ℕ} (hn : 1 ≤ n) (P : Subgroup (Sn n)) :
    fixed (sub (lieRep ℤ n) P) = LinearMap.range (sub (lieRep ℤ n) P).norm ↔
      Saturated ((plain (Sn n) (Sn n ⧸ P)).pull ℤ (element ℤ n)).range := by
  rw [coset_iff P _ (lattice_saturated hn)]
  exact ⟨fun h => h.le,fun h => le_antisymm h (by
    rintro _ ⟨x,rfl⟩
    exact norm_fixed _ x)⟩

end
end CommutingLifts.LieVertices.Smith
