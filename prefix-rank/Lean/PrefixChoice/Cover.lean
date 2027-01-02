module
public import PrefixChoice.Lower

/-!
# Every weighted support comparison with independent demands packs integrally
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

theorem Stock.pack {n : ℕ} (h : Stock s a t b d f g)
    (hn : a.card + t.card ≤ n) : Packs s t b d := by
  induction n generalizing V s a t d with
  | zero =>
      have he : t = ∅ := card_eq_zero.mp (by omega)
      rw [he]
      exact packs_empty
  | succ n ih =>
      by_cases ht : t.Nonempty
      · by_cases hm : ∃ u ∈ a, ∃ v ∈ t, ker (f u) = ker (g v)
        · obtain ⟨u,hu,v,hv,hp⟩ := hm
          have hcu := card_erase_lt_of_mem hu
          have hcv := card_erase_lt_of_mem hv
          by_cases he : b u < d v
          · exact Packs.part (h.live hu) (ih (h.less hu hv hp he) (by omega))
          have hd := Nat.le_of_not_gt he
          by_cases hk : ∃ w ∈ t.erase v, ker (g v) = ker (g w)
          · obtain ⟨w,hw,hw'⟩ := hk
            have red := h.detect.duplicate hw hw'
            obtain ⟨z,hz,hz'⟩ := h.spare hv red
            have paid := hd.trans (h.large u hu z hz hz')
            exact Packs.whole hz paid (ih (h.spend hv red hz hz') (by omega))
          have ha : ∀ w ∈ t.erase v, ker (g w) ≠ ker (g v) :=
            fun w hw e => hk ⟨w,hw,e.symm⟩
          exact Packs.whole (h.live hu) hd (ih (h.single hu hv hp ha) (by omega))
        obtain ⟨u,hu,hu'⟩ := a.exists_max_image b (h.nonempty ht)
        have ha : ∀ v ∈ t, ker (g v) ≠ ker (f u) :=
          fun v hv e => hm ⟨u,hu,v,hv,e.symm⟩
        have := card_erase_lt_of_mem hu
        exact ih (h.bank hu hu' ha) (by omega)
      rw [not_nonempty_iff_eq_empty.mp ht]
      exact packs_empty

variable [Fintype I] [Fintype J]

theorem weighted_packing (F : I → (J → K) →ₗ[K] K) (hd : ∀ j, 0 < d j)
    (pay : ∀ x, (∑ j : J with x j ≠ 0, d j) ≤ ∑ i : I with F i x ≠ 0, b i) :
    Packs univ univ b d := by
  let g : J → (J → K) →ₗ[K] K := fun j => LinearMap.proj j
  have h : Stock univ univ univ b d F g := by
    refine ⟨Subset.rfl,by simp,by simp,fun j _ => hd j,?_,?_,?_⟩
    · intro j _ he
      have h1 : (1 : K) = 0 := DFunLike.congr_fun he (fun _ => 1)
      exact one_ne_zero h1
    · intro x hx
      exact funext fun j => hx j (mem_univ _)
    · intro x
      simpa only [bill,g,LinearMap.proj_apply,sum_filter,ite_not] using! pay x
  exact h.pack le_rfl

end PrefixChoice
