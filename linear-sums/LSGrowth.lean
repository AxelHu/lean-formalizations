import LSFaces

/-! All sides at once. Repetitions of a weight are permitted. -/
open Finset
open scoped Pointwise
noncomputable section
namespace LinearSums

def boxCost (L : ℕ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, a::as =>
      slope L * boxCost L (n*L) as + axisCost a (n*(L+1)^as.length) L

/-- The bound is independent of the input digits and the frequency T. -/
theorem grow_box {L : ℕ} (hL : 0 < L) (as : List ℝ) (ha : ∀ a ∈ as, a ≠ 0)
    {n : ℕ} {X : Finset ℝ} (hx : Small X n) (T : ℝ) :
    logCount T (box (L+1) X as) ≤
      slope L ^ as.length * logCount T (box L X as) + boxCost L n as := by
  induction as generalizing X n with
  | nil => simp [box, boxCost]
  | cons a as ih =>
    have side := grow_side (ha a (by simp)) (hx.box_bound (L+1) as) hL T
    have ht := ih (fun b hb => ha b (by simp [hb])) (hx.axis_bound a L)
    rw [← axis_box, ← axis_box] at ht
    have hp : 0 ≤ slope L := by unfold slope; positivity
    simp only [box, boxCost, List.length_cons, pow_succ']
    refine side.trans ?_
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ht hp) _).trans ?_
    apply le_of_eq
    ring

theorem axis_mono {X Y : Finset ℝ} (a : ℝ) (l : ℕ) (h : X ⊆ Y) :
    axis a X l ⊆ axis a Y l := by
  induction l with
  | zero => exact fun _ ht => ht
  | succ l ih =>
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨x,h hx,y,dil_mono a ih hy,rfl⟩

theorem axis_inc {X : Finset ℝ} (hx : 0 ∈ X) (a : ℝ) (l : ℕ) :
    axis a X l ⊆ axis a X (l+1) := by
  rw [axis_tail]
  intro t ht
  exact mem_add.mpr ⟨t,ht,0,mem_image.mpr ⟨0,hx,mul_zero _⟩,add_zero _⟩

theorem box_inc {X : Finset ℝ} {n : ℕ} (hx : Small X n) (L : ℕ) (as : List ℝ) :
    box L X as ⊆ box (L+1) X as := by
  induction as with
  | nil => exact fun _ ht => ht
  | cons a as ih =>
    exact Subset.trans (axis_mono a L ih) (axis_inc (hx.box_bound (L+1) as).zero a L)

theorem box_contains_dilate {a : ℝ} {as : List ℝ} (ha : a ∈ as)
    {X : Finset ℝ} {n : ℕ} (hx : Small X n) (L : ℕ) :
    dil a (box L X as) ⊆ box (L+1) X as := by
  induction as with
  | nil => simp at ha
  | cons b as ih =>
    simp only [box]
    rcases List.mem_cons.mp ha with rfl | hm
    · intro z hz
      exact mem_add.mpr ⟨0,(hx.box_bound _ _).zero,z,
        dil_mono _ (axis_mono _ _ (box_inc hx L as)) hz,zero_add _⟩
    · rw [dil_axis]
      exact Subset.trans (axis_mono b L (ih hm))
        (axis_inc (hx.box_bound _ as).zero b L)

def lin (X : Finset ℝ) : List ℝ → Finset ℝ
  | [] => 0
  | a::as => dil a X + lin X as

/-- Cover a sum of arbitrary many versions of X inside Y by translates of Y. -/
theorem lin_cover {X Y : Finset ℝ} {n : ℕ} (hy : Small Y n) (ws : List ℝ)
    (hw : ∀ w ∈ ws, dil w X ⊆ Y) :
    ∃ S : Finset ℝ, S.card ≤ (2^n)^ws.length ∧ lin X ws ⊆ Y + S := by
  induction ws with
  | nil =>
    refine ⟨0, ?_, ?_⟩
    · change #({0} : Finset ℝ) ≤ _
      simp
    · rw [add_zero]
      exact singleton_subset_iff.mpr hy.zero
  | cons w ws ih =>
    obtain ⟨S,hS,hs⟩ := ih (fun a ha => hw a (by simp [ha]))
    obtain ⟨D,hD,hd⟩ := hy.cover
    refine ⟨D+S,?_,?_⟩
    · rw [List.length_cons, pow_succ']
      exact card_add_le.trans (Nat.mul_le_mul hD hS)
    · rw [← add_assoc]
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨y,hy',s,hs',rfl⟩ := mem_add.mp (hs hb)
      exact mem_add.mpr ⟨a+y,hd (mem_add.mpr ⟨a,hw w (by simp) ha,y,hy',rfl⟩),
        s,hs',add_assoc _ _ _⟩

theorem lin_count {X : Finset ℝ} {n : ℕ} (hx : Small X n) (L : ℕ) (T : ℝ)
    (as ws : List ℝ) (hw : ∀ w ∈ ws, w ∈ as) :
    count T (lin (box L X as) ws) ≤
      2 * count T (box (L+1) X as) * (2^(n*(L+1)^as.length))^ws.length := by
  obtain ⟨S,hS,hs⟩ := lin_cover (hx.box_bound (L+1) as) ws
    (fun w hm => box_contains_dilate (hw w hm) hx L)
  exact (count_mono T hs).trans ((shift_cover _ _ _).trans (Nat.mul_le_mul_left _ hS))

end LinearSums
