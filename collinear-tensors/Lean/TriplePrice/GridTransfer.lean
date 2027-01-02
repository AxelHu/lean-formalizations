module
public import TriplePrice.GridEvaluation
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace TriplePrice.Charged
open Finset
variable {K I : Type*} [Field K] {p : ℕ}

variable {v : Level K} {X Y : I → Fin p} {r s h t : ℝ} {f g : I → K}

/-- A positively filtered perturbation of the tests controls the original
tests. Choose a nonzero moment with the worst adjusted value. A fixed
positive gap at this moment alone already rules out a negative minimum. -/
theorem restore (w : Profile.Value K) (L : (I → K) →ₗ[K] K)
    (T : ℕ → ℕ → I → K)
    (he : ∀ i j : ℕ, i < p → j < p → ∃ ε : ℝ, 0 < ε ∧
      Expansion (scalarLevel w) X Y r s (ε-(i*r+j*s)) (T i j - fall X i * fall Y j))
    (hL : ∀ i j : ℕ, i < p → j < p → (scalarLevel w).ok (L (T i j)) (-(i*r+j*s))) :
    ∀ i j : ℕ, i < p → j < p →
      (scalarLevel w).ok (L (fall X i * fall Y j)) (-(i*r+j*s)) := by
  classical
  intro i j hi hj hn
  let E := fun a : Fin p × Fin p => L (fall X a.1.val * fall Y a.2.val)
  let ω := fun a : Fin p × Fin p => a.1.val * r + a.2.val * s
  let f := fun a => w.v (E a) + ω a
  let S := univ.filter fun a => E a ≠ 0
  have hm : (⟨i,hi⟩,⟨j,hj⟩) ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image S f ⟨_,hm⟩
  suffices hh : 0 ≤ f a by
    have hb := hh.trans (hmin _ hm)
    exact neg_le_iff_add_nonneg.mpr hb
  by_contra! hneg
  have bound (m n : ℕ) (hm' : m < p) (hn' : n < p) :
      (scalarLevel w).ok (L (fall X m*fall Y n)) (f a-(m*r+n*s)) := by
    intro hz
    have ht := hmin (⟨m,hm'⟩,⟨n,hn'⟩) (mem_filter.mpr ⟨mem_univ _,hz⟩)
    exact sub_le_iff_le_add.mpr ht
  obtain ⟨ε,hε,hpert⟩ := he _ _ a.1.isLt a.2.isLt
  have hδ := hpert.test L bound
  rw [map_sub] at hδ
  let q := min (-(ω a)) (ε-ω a + f a)
  have hq : (scalarLevel w).ok (E a) q := by
    have h₁ := (scalarLevel w).mono (hL _ _ a.1.isLt a.2.isLt)
      (min_le_left (-(ω a)) (ε-ω a + f a))
    have h₂ := (scalarLevel w).mono hδ (min_le_right (-(ω a)) (ε-ω a + f a))
    have h₃ := (scalarLevel w).sub h₁ h₂
    rw [sub_sub_cancel] at h₃
    exact h₃
  have h₁ : q ≤ w.v (E a) := hq (mem_filter.mp ha).2
  have hh : f a-ω a < q := lt_min (by linarith) (by linarith)
  unfold f at hh
  linarith only [hh,h₁]

theorem test_transfer (w : Profile.Value K) (L : (I → K) →ₗ[K] K)
    (T : ℕ → ℕ → I → K)
    (he : ∀ i j : ℕ, i < p → j < p → ∃ ε : ℝ, 0 < ε ∧
      Expansion (scalarLevel w) X Y r s (ε-(i*r+j*s)) (T i j - fall X i * fall Y j))
    (hL : ∀ i j : ℕ, i < p → j < p → (scalarLevel w).ok (L (T i j)) (-(i*r+j*s)))
    (hf : Expansion (scalarLevel w) X Y r s h f) : (scalarLevel w).ok (L f) h := by
  have ht := restore w L T he hL
  have hh := hf.test L (t := 0) (by simpa only [zero_sub] using ht)
  rwa [add_zero] at hh

end TriplePrice.Charged
