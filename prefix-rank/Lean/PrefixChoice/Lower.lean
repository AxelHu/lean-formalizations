module
public import PrefixChoice.Pay

/-!
# Using a hyperplane to pay a unique target or save a large row
-/

@[expose] public section
namespace PrefixChoice

open scoped Classical
open Finset Module LinearMap
open RowWindows.Compare

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

variable {s a : Finset I} {t : Finset J} {b : I → ℕ} {d : J → ℕ}
variable {f : I → V →ₗ[K] K} {g : J → V →ₗ[K] K} {i : I} {j : J}

abbrev restrictTo (f : I → V →ₗ[K] K) (l : V →ₗ[K] K) :=
  fun i => (f i).domRestrict (ker l)

theorem Stock.single (h : Stock s a t b d f g) (hi : i ∈ a) (hj : j ∈ t)
    (hp : ker (f i) = ker (g j))
    (ha : ∀ k ∈ t.erase j, ker (g k) ≠ ker (g j)) :
    Stock (s.erase i) (a.erase i) (t.erase j) b d
      (restrictTo f (g j)) (restrictTo g (g j)) := by
  refine ⟨erase_inside h.live _,?_,?_,fun k hk => h.pos k (mem_of_mem_erase hk),
    ?_,?_,?_⟩
  · have := h.funds
    have := codimension (h.nz j hj)
    have := card_pos.mpr ⟨i,hi⟩
    have := card_pos.mpr ⟨j,hj⟩
    rw [card_erase_of_mem hi,card_erase_of_mem hj,card_erase_of_mem (h.live hi)]
    omega
  · intro u hu v hv hnv
    exact h.large u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
      (fun hm => hnv (mem_erase.mpr ⟨(mem_erase.mp hv).1,hm⟩))
  · intro k hk
    exact (survives_iff (h.nz j hj)).mpr ⟨h.nz k (mem_of_mem_erase hk),ha k hk⟩
  · intro x hx
    apply Subtype.ext
    apply h.detect
    intro u hu
    by_cases e : u = j
    · subst u
      exact mem_ker.mp x.property
    exact hx u (mem_erase.mpr ⟨e,hu⟩)
  intro x
  have hx := h.pay x.val
  rw [remove hi,remove hj] at hx
  have e : f i x.val = 0 := mem_ker.mp (hp.symm ▸ x.property)
  rw [narrow,narrow]
  simpa only [mem_ker.mp x.property,e,↓reduceIte,zero_add] using hx

theorem Stock.bank (h : Stock s a t b d f g) (hi : i ∈ a)
    (hm : ∀ u ∈ a, b u ≤ b i)
    (ha : ∀ j ∈ t, ker (g j) ≠ ker (f i)) :
    Stock s (a.erase i) t b d (restrictTo f (f i)) (restrictTo g (f i)) := by
  refine ⟨(erase_subset _ _).trans h.live,?_,?_,h.pos,?_,?_,?_⟩
  · have le : finrank K V ≤ finrank K (ker (f i)) + 1 := by
      by_cases he : f i = 0
      · rw [he,ker_zero,finrank_top]
        omega
      exact (codimension he).symm.le
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    have := h.funds
    omega
  · intro u hu v hv hnv
    by_cases e : v = i
    · subst v
      exact hm u (mem_of_mem_erase hu)
    exact h.large u (mem_of_mem_erase hu) v hv
      (fun hv' => hnv (mem_erase.mpr ⟨e,hv'⟩))
  · intro k hk
    by_cases he : f i = 0
    · intro he'
      apply h.nz k hk
      apply LinearMap.ext
      intro x
      have hx : x ∈ ker (f i) := by simp [he]
      exact DFunLike.congr_fun he' ⟨x,hx⟩
    exact (survives_iff he).mpr ⟨h.nz k hk,ha k hk⟩
  · intro x hx
    exact Subtype.ext (h.detect x.val fun k hk => hx k hk)
  intro x
  have hx := h.pay x.val
  rw [remove hi] at hx
  rw [narrow,narrow]
  simpa only [mem_ker.mp x.property,↓reduceIte,zero_add] using hx

end PrefixChoice
