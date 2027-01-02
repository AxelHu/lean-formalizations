import LSGrowth

/-! Arithmetic progressions and uniform bounds for all their monomial boxes. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def progression (M : ℕ) : Finset ℝ :=
  (Icc (-(M:ℤ)) (M:ℤ)).image (fun i : ℤ => (i:ℝ))

theorem mem_progression {M : ℕ} {u : ℝ} (h : u ∈ progression M) :
    ∃ i : ℤ, -(M:ℤ) ≤ i ∧ i ≤ M ∧ (i:ℝ) = u := by
  obtain ⟨i,hi,h'⟩ := mem_image.mp h
  exact ⟨i,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,h'⟩

theorem progression_small (M : ℕ) : Small (progression M) 1 := by
  have hz : (0:ℝ) ∈ progression M :=
    mem_image.mpr ⟨0,mem_Icc.mpr ⟨by simp,by simp⟩,by simp⟩
  refine ⟨hz, {-(M:ℝ), (M:ℝ)}, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨i,hi,hi',rfl⟩ := mem_progression hx
    obtain ⟨j,hj,hj',rfl⟩ := mem_progression hy
    by_cases h : i+j ≤ 0
    · refine mem_add.mpr ⟨((i+j+M:ℤ):ℝ),mem_image.mpr
        ⟨i+j+M,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,-(M:ℝ),by simp,?_⟩
      push_cast
      ring
    · refine mem_add.mpr ⟨((i+j-M:ℤ):ℝ),mem_image.mpr
        ⟨i+j-M,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,(M:ℝ),by simp,?_⟩
      push_cast
      ring

def initial (p N : ℕ) := dil ((2:ℝ)^(p+N))⁻¹ (progression (2^N))

theorem initial_small (p N : ℕ) : Small (initial p N) 1 :=
  (progression_small _).dilate _

theorem axis_contains {X : Finset ℝ} {n L : ℕ} (hx : Small X n) (a : ℝ) (hl : 0 < L) :
    X ⊆ axis a X L := by
  cases L with
  | zero => omega
  | succ l =>
    intro x hx'
    exact mem_add.mpr ⟨x,hx',0,((hx.axis_bound a l).dilate a).zero,add_zero _⟩

theorem box_contains {X : Finset ℝ} {n L : ℕ} (hx : Small X n)
    (as : List ℝ) (hl : 0 < L) : X ⊆ box L X as := by
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih => exact Subset.trans ih (axis_contains (hx.box_bound _ as) a hl)

theorem initial_count (p N t : ℕ) (ht : t ≤ p+N) :
    2^(t-p) ≤ count (2^t) (initial p N) := by
  let q := 2^(p+N-t)
  have hmap : Set.MapsTo (fun k : ℕ => (k:ℤ)) ↑(range (2^(t-p)))
      ↑(grid (2^t) (initial p N)) := by
    intro k hk
    have hk' : k < 2^(t-p) := mem_range.mp hk
    have hprod : k*q ≤ 2^N := by
      by_cases hp : p ≤ t
      · have hm := Nat.mul_le_mul_right q hk'.le
        dsimp [q] at hm
        rw [← pow_add,show t-p+(p+N-t)=N by omega] at hm
        exact hm
      · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ p),pow_zero] at hk'
        have hkz : k = 0 := by omega
        simp [hkz]
    have hm : ((k*q:ℕ):ℝ) ∈ progression (2^N) := by
      refine mem_image.mpr ⟨(k*q:ℕ),mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      push_cast
      rfl
    refine mem_image.mpr ⟨_,mem_image_of_mem _ hm,?_⟩
    have he : (2:ℝ)^t * (((2:ℝ)^(p+N))⁻¹ * ((k*q:ℕ):ℝ)) = (k:ℝ) := by
      dsimp [q]
      push_cast
      have hs : (2:ℝ)^t * 2^(p+N-t) = 2^(p+N) := by
        rw [← pow_add, Nat.add_sub_of_le ht]
      field_simp
      linarith [congrArg (fun v : ℝ => v*k) hs]
    rw [he,Int.floor_natCast]
  have hcard := card_le_card_of_injOn _ hmap
    (fun i _ j _ h => by exact_mod_cast h)
  rw [card_range] at hcard
  exact hcard

def radius (as : List ℝ) (L : ℕ) : ℝ :=
  (as.map (fun a => (1+|a|)^L)).prod

theorem axis_radius {X : Finset ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ x ∈ X, |x| ≤ R) (a : ℝ) (l : ℕ) :
    ∀ x ∈ axis a X l, |x| ≤ R * (1+|a|)^l := by
  induction l with
  | zero =>
    intro x hx
    have he : x = 0 := mem_singleton.mp hx
    simp [he,hR]
  | succ l ih =>
    intro x hx'
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have h1 : 1 ≤ (1+|a|)^l := one_le_pow₀ (by linarith [abs_nonneg a])
    have hr := mul_le_mul_of_nonneg_left h1 hR
    have ha := mul_le_mul_of_nonneg_left (ih w hw) (abs_nonneg a)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,pow_succ]
    linarith [hx y hy]

theorem radius_nonneg (as : List ℝ) (L : ℕ) : 0 ≤ radius as L := by
  induction as with
  | nil => simp [radius]
  | cons a as ih =>
    change 0 ≤ (1+|a|)^L * radius as L
    exact mul_nonneg (by positivity) ih

theorem box_radius {X : Finset ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ x ∈ X, |x| ≤ R) (as : List ℝ) (L : ℕ) :
    ∀ x ∈ box L X as, |x| ≤ R * radius as L := by
  induction as with
  | nil => simpa [box, radius] using hx
  | cons a as ih =>
    intro x h
    have hb := axis_radius (mul_nonneg hR (radius_nonneg as L)) ih a L x h
    change |x| ≤ R * ((1+|a|)^L * radius as L)
    exact hb.trans_eq (by ring)

end LinearSums
