module
public import CantorModuli.Horizon

/-!
# A numerical time change for the complete finite profile

The two endpoint states need no division by zero. At the upper
endpoint no finite hitting cost is used.
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

structure FirstCross (t k : ℕ) : Prop where
  pos : 0 < k
  cap : k ≤ d.dst
  paid : d.clockSum (k-1) ≤ t
  stop : k < d.dst → (t:ℚ) < d.clockSum k

theorem crossing (t : ℕ) : ∃ k, d.FirstCross t k := by
  let s := (range (d.dst+1)).filter fun k => k = d.dst ∨ t < d.clockSum k
  have ne : s.Nonempty := ⟨d.dst,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
  obtain ⟨k,hk,hm⟩ := s.exists_min_image (fun i => i) ne
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  have hu := mem_range.mp h₁
  have hp : 0 < k := by
    by_contra! hn
    have he : k = 0 := by omega
    have h := d.hdst
    simp [he,clockSum] at h₂
    exact (h₂.resolve_left h.ne).not_ge (Nat.cast_nonneg _)
  refine ⟨k,hp,by omega,?_,fun h => h₂.resolve_left h.ne⟩
  by_contra! hn
  have hh : k ≤ k-1 := hm _ (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr hn⟩)
  omega

variable {d} {t k : ℕ}

theorem FirstCross.high (h : d.FirstCross t k) (hd : d.dst < d.src)
    (cop : d.dst.Coprime d.src) :
    1 ≤ 2 * d.profile t (min (4*k) d.dst) := by
  have hk := h.pos
  rcases Nat.lt_or_ge (4*k) d.dst with hr | hr
  · rw [min_eq_left hr.le]
    have hp := h.stop (by omega)
    have he := d.clock_multi cop (k := 2) hk (by omega : 2*(2*k) ≤ 4*k) hr
    have hh := d.clock_bound hd cop t hr
    have hc : 2*(t:ℚ) < d.clockSum (4*k) := by norm_num at he; linarith
    have hq : 0 < d.clockSum (4*k) := d.clock_pos cop (by omega) hr
    apply le_of_mul_le_mul_right _ hq
    linarith only [hc,hh]
  rw [min_eq_right hr,d.end_value]
  norm_num

theorem FirstCross.lower (h : d.FirstCross t k) (hd : d.dst < d.src)
    (cop : d.dst.Coprime d.src) (L : ℕ) :
    ((min L k:ℕ):ℚ) ≤ 8*k*d.profile t L := by
  let M := min (4*k) d.dst
  have hm : min L k ≤ M := le_min
    ((min_le_right _ _).trans (by omega)) ((min_le_right _ _).trans h.cap)
  have hs := d.chord t hm
  have hl := mul_le_mul_of_nonneg_left (h.high hd cop) (Nat.cast_nonneg (min L k))
  have ht := mul_le_mul_of_nonneg_left (d.profile_mono t (min_le_left L k))
    (Nat.cast_nonneg M)
  have he : (M:ℚ) ≤ 4*k := by exact_mod_cast (min_le_left (4*k) d.dst)
  have hb := mul_le_mul_of_nonneg_right he (d.profile_nn t L)
  change ((min L k:ℕ):ℚ)*1 ≤ _ * (2 * d.profile t M) at hl
  linarith only [hs,hl,ht,hb]

theorem FirstCross.upper (h : d.FirstCross t k) (hd : d.dst < d.src)
    (cop : d.dst.Coprime d.src) (L : ℕ) :
    (k:ℚ)*d.profile t L ≤ 512*((min L k:ℕ):ℚ) := by
  have hk := h.pos
  have hv := h.cap
  rcases Nat.lt_or_ge L k with he | he
  · rw [min_eq_left he.le]
    rcases Nat.eq_zero_or_pos L with hz | hz
    · simp [hz]
    have hw := d.time_upper hd cop (k-1) (by omega) (by omega) t h.paid L
    have hp : (0:ℚ) < ((k-1:ℕ):ℚ) := by exact_mod_cast (show 0 < k-1 by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hw
    have hh : (k:ℚ) ≤ 2*((k-1:ℕ):ℚ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
    linarith only [hw,mul_le_mul_of_nonneg_right hh (d.profile_nn t L)]
  rw [min_eq_right he]
  linarith only [mul_le_mul_of_nonneg_left (d.profile_le t L) (Nat.cast_nonneg k),
    Nat.cast_nonneg (α := ℚ) k]

theorem inverse_clock (d : Rule) (hd : d.dst < d.src)
    (cop : d.dst.Coprime d.src) (t : ℕ) :
    ∃ k, d.FirstCross t k ∧ ∀ L, ((min L k:ℕ):ℚ) ≤ 8*k*d.profile t L ∧
        (k:ℚ)*d.profile t L ≤ 512*((min L k:ℕ):ℚ) := by
  obtain ⟨k,hk⟩ := d.crossing t
  exact ⟨k,hk,fun L => ⟨hk.lower hd cop L,hk.upper hd cop L⟩⟩

end CantorModuli.Rule
