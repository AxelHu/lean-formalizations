module
public import CommutingLifts.LieVerticesAffineCycles

/-!
# Annihilators of integral one-cocycles from affine line equations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cocycles

variable {G M : Type} [Group G] [AddCommGroup M] (ρ : Representation ℤ G M)

/-- The usual inhomogeneous one-cocycle equation. -/
def Cocycle (c : G → M) : Prop := ∀ g h, c (g*h) = c g + ρ g (c h)

def Bound (r : ℤ) : Prop :=
  ∀ c : G → M, Cocycle ρ c → ∃ x : M, ∀ g, ρ g x - x = r • c g

variable [Fintype G]

theorem group_order : Bound ρ (Fintype.card G) := by
  intro c hc
  refine ⟨-∑ g, c g, ?_⟩
  intro g
  have h : ∑ h, c (g*h) = ∑ h, c h := Equiv.sum_comp (Equiv.mulLeft g) c
  simp only [hc g, sum_add_distrib, sum_const, card_univ, ← map_sum] at h
  rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, sub_eq_iff_eq_add,
      Nat.cast_smul_eq_nsmul]
  exact h.symm

end Cocycles

namespace AffineCycles

open Cocycles

variable {G I J : Type} [Group G] [Fintype G]
    (B : I → Subgroup G) (δ : (I → ℤ) →ₗ[ℤ] (J → ℤ))

/-- A coordinatewise division stays in the cycle lattice. -/
theorem saturated {m : ℤ} (hm : m ≠ 0) (x : cycles B δ)
    (h : ∀ t i, m ∣ x.val t i) : ∃ y : cycles B δ, x = m • y := by
  choose w hw using h
  have hw' (t : G) : x.val t = m • w t := by
    funext i
    exact hw t i
  have hh : w ∈ cycles B δ := by
    constructor
    · intro t
      have hx := x.property.1 t
      rw [hw', map_zsmul] at hx
      apply smul_right_injective (J → ℤ) hm
      exact hx.trans (smul_zero _).symm
    · intro t i
      have hx := x.property.2 t i
      simp only [hw, ← mul_sum] at hx
      exact (mul_eq_zero.mp hx).resolve_left hm
  refine ⟨⟨w,hh⟩, ?_⟩
  apply Subtype.ext
  funext t
  exact hw' t

theorem affine_bound {p : ℕ} (hB : ∀ i, Fintype.card (B i) = p) :
    Bound (act B δ) p := by
  intro c hc
  let m : ℤ := Fintype.card G
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨v,hv⟩ := group_order (act B δ) c hc
  have hd (x : G) (i : I) : m ∣ ((p : ℤ) • v : cycles B δ).val x i := by
    let diff := fun h : B i => v.val x i - v.val (x*h.val) i
    have he : ((p : ℤ) • v : cycles B δ).val x i = ∑ h, diff h := by
      unfold diff
      rw [sum_sub_distrib, sum_const, card_univ, hB, v.property.2, sub_zero]
      exact Nat.cast_smul_eq_nsmul ℤ p (v.val x i)
    rw [he]
    apply dvd_sum
    intro h _
    let g := (x*h.val)*x⁻¹
    have hg : g⁻¹*(x*h.val) = x := by simp [g, mul_assoc]
    have hh := congrArg (coord B δ (x*h.val) i) (hv g)
    rw [map_sub, map_zsmul] at hh
    change v.val (g⁻¹*(x*h.val)) i - v.val (x*h.val) i =
      m * (c g).val (x*h.val) i at hh
    rw [hg] at hh
    exact ⟨_,hh⟩
  obtain ⟨w, hw⟩ := saturated B δ hm ((p : ℤ) • v) hd
  refine ⟨w, ?_⟩
  intro g
  apply smul_right_injective (cycles B δ) hm
  dsimp only
  rw [smul_sub, ← map_smul, ← hw, map_smul]
  exact (smul_sub (p : ℤ) ((act B δ) g v) v).symm.trans
    ((congrArg (fun z => (p : ℤ) • z) (hv g)).trans (smul_comm (p : ℤ) m (c g)))

end AffineCycles

end LieVertices

end
end CommutingLifts
