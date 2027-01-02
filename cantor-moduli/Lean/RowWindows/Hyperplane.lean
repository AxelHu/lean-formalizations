module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# An integral surplus for strict pointwise comparison of supports

Every direction of strict comparison costs at least one unit. We group
forms by their kernels, choose an entire positive class, and restrict
to the corresponding hyperplane. No generic point or infinite field
is required.
-/

@[expose] public section
namespace RowWindows.Compare

open scoped Classical
open Finset LinearMap Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem codimension {f : V →ₗ[K] K} (hf : f ≠ 0) :
    finrank K (ker f) + 1 = finrank K V := by
  have htop : range f = ⊤ := by
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hf
    change f x ≠ 0 at hx
    refine range_eq_top.mpr fun y => ⟨(y / f x) • x,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  have he := f.finrank_range_add_finrank_ker
  rw [htop, finrank_top, finrank_self] at he
  omega

theorem survives_iff {f g : V →ₗ[K] K} (hf : f ≠ 0) :
    g.domRestrict (ker f) ≠ 0 ↔ g ≠ 0 ∧ ker g ≠ ker f := by
  have vanish : g.domRestrict (ker f) = 0 ↔ ker f ≤ ker g := by
    constructor
    · intro h x hx
      exact mem_ker.mpr (DFunLike.congr_fun h (⟨x,hx⟩ : ker f))
    · intro h
      exact LinearMap.ext fun x => mem_ker.mp (h x.property)
  rw [ne_eq,vanish]
  constructor
  · intro h
    constructor
    · intro hg
      exact h (by rw [ker_eq_top.mpr hg]; exact le_top)
    · intro he
      exact h he.ge
  · rintro ⟨hg,he⟩ h
    apply he
    symm
    refine Submodule.eq_of_le_of_finrank_le h ?_
    have := codimension hf
    have := codimension hg
    omega

variable [Fintype ι]

omit [FiniteDimensional K V] in
theorem winning_kernel (f : ι → V →ₗ[K] K) (w : ι → ℤ) {x : V}
    (hx : 0 < ∑ i : ι with f i x ≠ 0, w i) :
    ∃ j, f j ≠ 0 ∧ 0 < ∑ i ∈ univ.filter (fun i => f i ≠ 0) with
        ker (f i) = ker (f j), w i := by
  let s := univ.filter (fun i => f i x ≠ 0)
  let p := fun i => ker (f i)
  have hsplit := sum_fiberwise_of_maps_to
    (show ∀ i ∈ s, p i ∈ s.image p from fun i hi => mem_image_of_mem _ hi) w
  have hp : ∃ H ∈ s.image p, 0 < ∑ i ∈ s with p i = H, w i := by
    by_contra! h
    have hle := sum_nonpos h
    rw [hsplit] at hle
    exact hx.not_ge hle
  obtain ⟨H,hm,hH⟩ := hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have hjx := (mem_filter.mp hj).2
  have eq : ((univ.filter (fun i => f i ≠ 0)).filter
      (fun i => ker (f i) = ker (f j))) = s.filter (fun i => p i = p j) := by
    ext i
    simp only [s,p,mem_filter,mem_univ,true_and]
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    · intro hx'
      apply hjx
      apply mem_ker.mp
      rw [← h.2]
      exact mem_ker.mpr hx'
    · intro he
      exact h.1 (by rw [he]; rfl)
  refine ⟨j,fun h => hjx (by rw [h]; rfl),?_⟩
  rw [eq]
  exact hH

theorem support_surplus (f : ι → V →ₗ[K] K) (w : ι → ℤ)
    (hp : ∀ x : V, x ≠ 0 → 0 < ∑ i : ι with f i x ≠ 0, w i) :
    (finrank K V : ℤ) ≤ ∑ i : ι with f i ≠ 0, w i := by
  generalize he : finrank K V = n
  induction n generalizing V with
  | zero =>
    let : Subsingleton V := finrank_zero_iff.mp he
    have all : ∀ i, f i = 0 := by
      intro i
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero]; rfl
    simp [all]
  | succ n ih =>
    let : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨j,hj,hpos⟩ := winning_kernel f w (hp x hx)
    let g := fun i => (f i).domRestrict (ker (f j))
    have hnew : ∀ y : ker (f j), y ≠ 0 → 0 < ∑ i : ι with g i y ≠ 0, w i := by
      intro y hy
      exact hp (↑y) (fun eq => hy (Subtype.ext eq))
    have rank := codimension hj
    have lower := ih g hnew (by omega : finrank K (ker (f j)) = n)
    have eq : univ.filter (fun i => g i ≠ 0) =
        (univ.filter (fun i => f i ≠ 0)).filter (fun i => ¬ker (f i) = ker (f j)) := by
      ext i
      simp only [g, mem_filter,mem_univ,true_and,survives_iff hj]
    rw [eq] at lower
    have split := sum_filter_add_sum_filter_not
      (univ.filter (fun i => f i ≠ 0)) (fun i => ker (f i) = ker (f j)) w
    omega


variable {κ : Type*} [Fintype κ]

/-- At some nonzero test the expansion of support is bounded by the
*integer part* of the ratio of the two alphabet sizes. -/
theorem floor_test [Nonempty κ] (f : ι → (κ → K) →ₗ[K] K) :
    ∃ x : κ → K, x ≠ 0 ∧
      #{i | f i x ≠ 0} ≤ (Fintype.card ι / Fintype.card κ) * #{j | x j ≠ 0} := by
  let k := Fintype.card ι / Fintype.card κ
  let F : ι ⊕ κ → (κ → K) →ₗ[K] K := Sum.elim f LinearMap.proj
  let w : ι ⊕ κ → ℤ := Sum.elim (fun _ => 1) (fun _ => -(k : ℤ))
  by_contra! h
  have more : ∀ x : κ → K, x ≠ 0 → 0 < ∑ i : ι ⊕ κ with F i x ≠ 0, w i := by
    intro x hx
    have hc := h x hx
    change k * _ < _ at hc
    rw [sum_filter,Fintype.sum_sum_type]
    change 0 < (∑ i, if f i x ≠ 0 then (1:ℤ) else 0) +
      (∑ j, if x j ≠ 0 then -(k:ℤ) else 0)
    rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
         mul_one,mul_neg, mul_comm _ (k:ℤ)]
    have hi : (↑(k * #{j | x j ≠ 0}) : ℤ) < ↑(#{i | f i x ≠ 0}) :=
      Int.ofNat_lt.mpr hc
    rw [Nat.cast_mul] at hi
    omega
  have htop := support_surplus F w more
  have hp : ∀ j : κ, (LinearMap.proj j : (κ → K) →ₗ[K] K) ≠ 0 := by
    intro j hz
    exact one_ne_zero (DFunLike.congr_fun hz (fun _ => (1 : K)))
  rw [finrank_pi,sum_filter,Fintype.sum_sum_type] at htop
  change (Fintype.card κ : ℤ) ≤ (∑ i, if f i ≠ 0 then (1:ℤ) else 0) +
    (∑ j, if (LinearMap.proj j : (κ → K) →ₗ[K] K) ≠ 0 then -(k:ℤ) else 0) at htop
  have eqp : (∑ j, if (LinearMap.proj j : (κ → K) →ₗ[K] K) ≠ 0 then
      -(k : ℤ) else 0) = ∑ _ : κ, -(k : ℤ) := by
    apply sum_congr rfl
    intro j _
    exact ite_eq_left (hp j)
  rw [eqp, sum_const,card_univ,nsmul_eq_mul,mul_neg] at htop
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_comm _ (k:ℤ)] at htop
  have hm : Fintype.card ι < (k+1) * Fintype.card κ :=
    (Nat.div_lt_iff_lt_mul (Fintype.card_pos (α := κ))).mp (Nat.lt_succ_self k)
  have hmi := Int.ofNat_lt.mpr hm
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_mul,one_mul] at hmi
  have hc := card_filter_le (s := univ) (fun i => f i ≠ 0)
  rw [card_univ] at hc
  omega

end RowWindows.Compare
