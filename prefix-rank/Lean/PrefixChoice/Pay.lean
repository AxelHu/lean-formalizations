module
public import PrefixChoice.Reserve

/-!
# Paying from the live rows and from the reserve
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

omit [FiniteDimensional K V]

theorem erase_inside (h : a ⊆ s) (i : I) : a.erase i ⊆ s.erase i := by
  intro u hu
  obtain ⟨hne,hm⟩ := mem_erase.mp hu
  exact mem_erase.mpr ⟨hne,h hm⟩

theorem Stock.less (h : Stock s a t b d f g) (hi : i ∈ a) (hj : j ∈ t)
    (hp : ker (f i) = ker (g j)) (hd : b i < d j) :
    Stock (s.erase i) (a.erase i) t b (unpaid d j (b i)) f g := by
  refine ⟨erase_inside h.live _,?_,?_,?_,h.nz,h.detect,?_⟩
  · have := h.funds
    rw [card_erase_of_mem hi, card_erase_of_mem (h.live hi)]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · intro u hu v hv hnv
    exact h.large u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
      (fun hm => hnv (mem_erase.mpr ⟨(mem_erase.mp hv).1,hm⟩))
  · intro k hk
    by_cases e : k = j
    · subst k
      simp [unpaid,hd]
    simpa [unpaid,e] using h.pos k hk
  intro x
  have hx := h.pay x
  have eq : f i x = 0 ↔ g j x = 0 := by rw [← mem_ker,hp,mem_ker]
  have hs : bill (t.erase j) (unpaid d j (b i)) g x = bill (t.erase j) d g x := by
    apply sum_congr rfl
    intro k hk
    simp [unpaid,(mem_erase.mp hk).1]
  rw [remove hi,remove hj] at hx
  rw [remove hj,hs]
  simp only [eq,unpaid,↓reduceIte] at hx ⊢
  by_cases hz : g j x = 0 <;> simp only [hz,↓reduceIte] at hx ⊢ <;> omega

theorem Stock.spend (h : Stock s a t b d f g) (hj : j ∈ t)
    (hd : Detect (t.erase j) g) (hi : i ∈ s) (hn : i ∉ a) :
    Stock (s.erase i) a (t.erase j) b d f g := by
  refine ⟨?_,?_,?_,fun k hk => h.pos k (mem_of_mem_erase hk),
    fun k hk => h.nz k (mem_of_mem_erase hk),hd,?_⟩
  · intro u hu
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,h.live hu⟩
  · have := h.funds
    rw [card_erase_of_mem hi,card_erase_of_mem hj]
    have := card_pos.mpr ⟨i,hi⟩
    have := card_pos.mpr ⟨j,hj⟩
    omega
  · exact fun u hu v hv => h.large u hu v (mem_of_mem_erase hv)
  intro x
  have := h.pay x
  rw [remove hj] at this
  omega

end PrefixChoice
