module
public import CommutingLifts.LieProportionsMaximal

/-!
# Lifting all rectangular matrices on sums of the labelled copy
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Place

open Module

variable {K A : Type} [Field K] {n : ℕ} {ι κ τ : Type}

abbrev Rect (K : Type) [Field K] (n : ℕ) (ι κ : Type) :=
  (ι → Regular K n) →ₗ[Regular K n] (κ → Regular K n)

def entry (u : Rect K n ι κ) (i : ι) (j : κ) := u (Pi.single i 1) j

variable [Fintype ι]

theorem by_entries (u : Rect K n ι κ) (r : ι → Regular K n) (j : κ) :
    u r j = ∑ i, r i * entry u i j := by
  calc
    u r j = u (∑ i, Pi.single i (r i)) j := by rw [univ_sum_single]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      have h : Pi.single i (r i) = (r i) • (Pi.single i 1 : ι → Regular K n) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [h, map_smul, Pi.smul_apply]
      rfl

def liftMatrix (A : Type) (u : Rect K n ι κ) :
    (ι → Tensors K A n) →ₗ[K] (κ → Tensors K A n) :=
  LinearMap.pi fun j => ∑ i, (place A (entry u i j)).comp (LinearMap.proj i)

theorem lift_apply (u : Rect K n ι κ) (v : ι → Tensors K A n) (j : κ) :
    liftMatrix A u v j = ∑ i, place A (entry u i j) (v i) := by
  rw [liftMatrix, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem lift_sub (u : Rect K n ι κ) (r : ι → Regular K n) (w : Fin n → A) :
    liftMatrix A u (fun i => substitute w (r i)) = fun j => substitute w (u r j) := by
  funext j
  rw [lift_apply, by_entries, map_sum]
  exact sum_congr rfl (fun i _ => sub_place w (r i) _)

theorem array_ext {M : Type} [AddCommGroup M] [Module K M]
    {f g : (ι → Tensors K A n) →ₗ[K] M}
    (h : ∀ (r : ι → Regular K n) (w : Fin n → A),
      f (fun i => substitute w (r i)) = g (fun i => substitute w (r i))) : f = g := by
  apply LinearMap.pi_ext
  intro i x
  let l := LinearMap.single K (fun _ : ι => Tensors K A n) i
  suffices e : f.comp l = g.comp l from LinearMap.congr_fun e x
  apply tensor_ext
  intro w
  have hs : (fun j => substitute w ((Pi.single i 1 : ι → Regular K n) j)) =
      l (basisWord K w) := by
    funext j
    unfold l
    rw [LinearMap.single_apply]
    by_cases ht : j = i
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, ← on_word, place_one]
      rfl
    · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, map_zero]
  have he := h (Pi.single i 1) w
  rw [hs] at he
  exact he

theorem lift_id (K A : Type) [Field K] (n : ℕ) :
    liftMatrix A (LinearMap.id : Rect K n ι ι) = LinearMap.id := by
  apply array_ext
  intro r w
  rw [lift_sub]
  rfl

theorem lift_comp [Fintype κ] (A : Type) (u : Rect K n ι κ) (v : Rect K n κ τ) :
    liftMatrix A (v.comp u) = (liftMatrix A v).comp (liftMatrix A u) := by
  apply array_ext
  intro r w
  rw [LinearMap.comp_apply, lift_sub, lift_sub, lift_sub]
  rfl

theorem lift_idem (A : Type) {u : Rect K n ι ι} (hu : u.comp u = u) :
    (liftMatrix A u).comp (liftMatrix A u) = liftMatrix A u := by rw [← lift_comp, hu]

theorem lift_split [Fintype κ] (A : Type) {u : Rect K n ι κ} {v : Rect K n κ ι}
    {e : Rect K n ι ι} (h : v.comp u = e) :
    (liftMatrix A v).comp (liftMatrix A u) = liftMatrix A e := by rw [← lift_comp, h]

theorem lift_weight (u : Rect K n ι κ) (α : A → ℕ) {x : ι → Tensors K A n}
    (hx : ∀ i, x i ∈ weight K n α) (j : κ) :
    liftMatrix A u x j ∈ weight K n α := by
  rw [lift_apply]
  exact Submodule.sum_mem _ fun i _ => on_weight _ _ (hx i)

theorem labelled_inverse (e : Rect K n ι ι) (u : Rect K n ι κ)
    (hu : Set.InjOn u (e.range : Set (ι → Regular K n))) :
    ∃ v : Rect K n κ ι, v.comp (u.comp e) = e := by
  let i := u.comp e.range.subtype
  have hi : Function.Injective i := fun x y he => Subtype.ext
    (hu x.property y.property he)
  obtain ⟨v,hv⟩ := Split.extend i hi e.range.subtype (by infer_instance)
  exact ⟨v, LinearMap.ext fun x => hv ⟨e x, LinearMap.mem_range_self e x⟩⟩

theorem tensor_inverse [Fintype κ] (e : Rect K n ι ι) (u : Rect K n ι κ)
    (hu : Set.InjOn u (e.range : Set (ι → Regular K n))) :
    ∃ v : Rect K n κ ι, ∀ (A : Type), ∀ x ∈ (liftMatrix A e).range,
      liftMatrix A v (liftMatrix A u x) = x := by
  obtain ⟨v,hv⟩ := labelled_inverse e u hu
  refine ⟨v, ?_⟩
  rintro A _ ⟨x, rfl⟩
  have he := lift_split A hv
  rw [lift_comp] at he
  exact LinearMap.congr_fun he x

theorem order_lifts [Fintype κ] (A : Type) [Fintype A]
    (e : Rect K n ι ι) (u : Rect K n ι κ) (d : Rect K n κ κ)
    (hu : Set.InjOn u (e.range : Set (ι → Regular K n)))
    (hd : d.comp (u.comp e) = u.comp e) :
    finrank K (liftMatrix A e).range ≤ finrank K (liftMatrix A d).range := by
  obtain ⟨v,hv⟩ := tensor_inverse e u hu
  have hmain := congrArg (liftMatrix A) hd
  rw [lift_comp, lift_comp] at hmain
  have hs (x : (liftMatrix A e).range) : liftMatrix A u x.val ∈ (liftMatrix A d).range := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact ⟨_,LinearMap.congr_fun hmain y⟩
  let j := ((liftMatrix A u).comp (liftMatrix A e).range.subtype).codRestrict _ hs
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective j from ?_)
  intro x y he
  have hxy : liftMatrix A u x.val = liftMatrix A u y.val := congrArg Subtype.val he
  exact Subtype.ext (by rw [← hv A x.val x.property, ← hv A y.val y.property, hxy])

end Place

end LieProportions

end
end CommutingLifts
