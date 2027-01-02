module
public import PrefixChoice.Packing

/-!
# The reserve for coincident target directions

Each missing dimension in the target table is covered by one row
no smaller than any live row. Restricting the tests to a hyperplane
costs at most one such row.
-/

@[expose] public section
namespace PrefixChoice

open scoped Classical
open Finset Module LinearMap
open RowWindows.Compare

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

noncomputable def bill (s : Finset I) (b : I → ℕ) (f : I → V →ₗ[K] K) (x : V) : ℕ :=
  ∑ i ∈ s, if f i x = 0 then 0 else b i

def Detect (t : Finset J) (g : J → V →ₗ[K] K) : Prop :=
  ∀ x, (∀ j ∈ t, g j x = 0) → x = 0

structure Stock (s a : Finset I) (t : Finset J) (b : I → ℕ) (d : J → ℕ)
    (f : I → V →ₗ[K] K) (g : J → V →ₗ[K] K) : Prop where
  live : a ⊆ s
  funds : t.card + a.card ≤ finrank K V + s.card
  large : ∀ i ∈ a, ∀ u ∈ s, u ∉ a → b i ≤ b u
  pos : ∀ j ∈ t, 0 < d j
  nz : ∀ j ∈ t, g j ≠ 0
  detect : Detect t g
  pay : ∀ x, bill t d g x ≤ bill a b f x

variable {s a : Finset I} {t : Finset J} {b : I → ℕ} {d : J → ℕ}
variable {f : I → V →ₗ[K] K} {g : J → V →ₗ[K] K} {i : I} {j : J}

omit [FiniteDimensional K V] in
theorem remove (hi : i ∈ a) (x : V) :
    bill a b f x = (if f i x = 0 then 0 else b i) + bill (a.erase i) b f x :=
  (add_sum_erase a (fun l => if f l x = 0 then 0 else b l) hi).symm

omit [FiniteDimensional K V] in
theorem narrow (l : V →ₗ[K] K) (x : ker l) :
    bill a b (fun j => (f j).domRestrict (ker l)) x = bill a b f x.val := rfl

omit [FiniteDimensional K V] in
theorem Detect.duplicate (h : Detect t g) {k : J} (hk : k ∈ t.erase j)
    (hjk : ker (g j) = ker (g k)) : Detect (t.erase j) g := by
  intro x hx
  apply h
  intro u hu
  by_cases he : u = j
  · subst u
    rw [← mem_ker, hjk]
    exact mem_ker.mpr (hx k hk)
  exact hx u (mem_erase.mpr ⟨he,hu⟩)

omit [FiniteDimensional K V] in
theorem Detect.count (h : Detect t g) : finrank K V ≤ t.card := by
  let L : V →ₗ[K] (↥t → K) :=
    { toFun := fun x j => g j.val x
      map_add' := fun x y => funext fun _ => map_add _ x y
      map_smul' := fun r x => funext fun _ => map_smul _ r x }
  have hi : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    intro k hk
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun he ⟨k,hk⟩)
  simpa only [finrank_pi,Fintype.card_coe] using finrank_le_finrank_of_injective hi

omit [FiniteDimensional K V] in
theorem Stock.spare (h : Stock s a t b d f g) (hj : j ∈ t)
    (hd : Detect (t.erase j) g) : ∃ k ∈ s, k ∉ a := by
  by_contra! hn
  have he := Finset.Subset.antisymm h.live hn
  have := hd.count
  have := card_erase_lt_of_mem hj
  have hf := h.funds
  rw [he] at hf
  omega

omit [FiniteDimensional K V] in
theorem Stock.nonempty (h : Stock s a t b d f g) (ht : t.Nonempty) : a.Nonempty := by
  obtain ⟨j,hj⟩ := ht
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (h.nz j hj)
  change g j x ≠ 0 at hx
  by_contra! hn
  have hm := h.pay x
  rw [remove hj] at hm
  have hp := h.pos j hj
  simp [hx,hn,bill] at hm
  omega

end PrefixChoice
