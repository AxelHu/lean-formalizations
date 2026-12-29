import CantorBranches
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Closed intervals in analytic images. This part only needs a Lipschitz
bound and strict increase in the specified cone on the invariant set.
-/
noncomputable section
namespace Critical.Cantor

structure Attractor (K : Set Point) : Prop where
  compact : IsCompact K
  ne : K.Nonempty
  split : K = left '' K ∪ right '' K

structure Reading (K : Set Point) (g : Point → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  bound : ∀ x ∈ K, ∀ y ∈ K, dist (g x) (g y) ≤ L * dist x y
  inc : ∀ x ∈ K, ∀ y ∈ K, Forward x y → g x < g y

variable {K : Set Point} {L : ℝ} {g : Point → ℝ}

namespace Attractor
variable (k : Attractor K)
include k

theorem in_left : Set.MapsTo left K K := by
  intro x hx
  exact k.split.symm ▸ (show left x ∈ left '' K ∪ right '' K from Or.inl ⟨x,hx,rfl⟩)

theorem in_right : Set.MapsTo right K K := by
  intro x hx
  exact k.split.symm ▸ (show right x ∈ left '' K ∪ right '' K from Or.inr ⟨x,hx,rfl⟩)

theorem anchor (f : Point → Point) (h : Set.MapsTo f K K) (a : Point) (ha : f a = a)
    (d : ∀ x y, dist (f x) (f y) ≤ (61/100)*dist x y) : a ∈ K := by
  obtain ⟨x,hx,small⟩ := k.compact.exists_isMinOn k.ne
    (show ContinuousOn (fun x => dist x a) K from (continuous_id.dist continuous_const).continuousOn)
  have p : dist x a ≤ dist (f x) a := small (h hx)
  have u := d x a
  rw [ha] at u
  have z : dist x a = 0 := by linarith [dist_nonneg (x := x) (y := a)]
  exact dist_eq_zero.mp z ▸ hx

theorem start : 0 ∈ K := k.anchor left k.in_left 0 left_zero left_dist

theorem finish : endPoint ∈ K := k.anchor right k.in_right endPoint right_end right_dist


theorem bounded (x : Point) (hx : x ∈ K) : dist x 0 ≤ 3 := by
  obtain ⟨a,ha,m⟩ := k.compact.exists_isMaxOn k.ne
    (show ContinuousOn (fun y => dist y 0) K from (continuous_id.dist continuous_const).continuousOn)
  have t : ∀ y ∈ K, dist y 0 ≤ dist a 0 := fun y hy => m hy
  refine (t x hx).trans ?_
  rw [k.split] at ha
  rcases ha with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · have u := left_dist y 0
    rw [left_zero] at u
    linarith [t y hy]
  · have u : dist (right 0) 0 ≤ 1 := by
      rw [dist_pi_le_iff']
      intro i
      fin_cases i <;> norm_num [right,drift,Real.dist_eq]
    linarith [t y hy, right_dist y 0, dist_triangle (right y) (right 0) 0]

theorem offset (x : Point) (hx : x ∈ K) : -1/1000 ≤ drift x ∧ drift x ≤ 1/1000 := by
  have a := coord x 0 0
  have b := coord x 0 1
  have c := coord x 0 2
  simp only [Pi.zero_apply,sub_zero] at a b c
  unfold drift
  constructor <;> linarith [k.bounded x hx]

theorem height (x : Point) (hx : x ∈ K) : 0 ≤ x 2 ∧ x 2 ≤ 181/100 := by
  have cont : ContinuousOn (fun a : Point => a 2) K := (continuous_apply _).continuousOn
  constructor
  · obtain ⟨a,ha,m⟩ := k.compact.exists_isMinOn k.ne cont
    have t : ∀ y ∈ K, a 2 ≤ y 2 := fun y hy => m hy
    refine le_trans ?_ (t x hx)
    rw [k.split] at ha
    rcases ha with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · have u := t y hy
      simp only [left,third] at u ⊢
      linarith
    · have u := t y hy
      simp only [right,third] at u ⊢
      linarith [(k.offset y hy).1]
  · obtain ⟨a,ha,m⟩ := k.compact.exists_isMaxOn k.ne cont
    have t : ∀ y ∈ K, y 2 ≤ a 2 := fun y hy => m hy
    refine (t x hx).trans ?_
    rw [k.split] at ha
    rcases ha with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · have u := t y hy
      simp only [left,third] at u ⊢
      linarith
    · have u := t y hy
      simp only [right,third] at u ⊢
      linarith [(k.offset y hy).2]

theorem separation : Disjoint (left '' K) (right '' K) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  have u := congrFun eq 2
  simp only [right,left,third] at u
  linarith [(k.height x hx).2,(k.height y hy).1,(k.offset y hy).1]

end Attractor

namespace Reading
variable (h : Reading K g L)
include h

theorem continuous : ContinuousOn g K := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε/L,div_pos hε h.pos,?_⟩
  intro y hy d
  exact (h.bound y hy x hx).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ h.pos).mp d))

theorem comp (f : Point → Point) (m : Set.MapsTo f K K)
    (d : ∀ x y, dist (f x) (f y) ≤ (61/100)*dist x y)
    (p : ∀ {x y}, Forward x y → Forward (f x) (f y)) :
    Reading K (g ∘ f) ((61/100)*L) where
  pos := mul_pos (by norm_num) h.pos
  bound x hx y hy := by
    refine (h.bound _ (m hx) _ (m hy)).trans ?_
    exact (mul_le_mul_of_nonneg_left (d x y) h.pos.le).trans_eq (by ring)
  inc x hx y hy a := h.inc _ (m hx) _ (m hy) (p a)

variable (k : Attractor K)
include k

theorem child₀ : Reading K (g ∘ left) ((61/100)*L) :=
  h.comp _ k.in_left left_dist left_forward

theorem child₁ : Reading K (g ∘ right) ((61/100)*L) :=
  h.comp _ k.in_right right_dist right_forward

theorem order :
    g 0 < g (right 0) ∧ g (right 0) < g (left endPoint) ∧ g (left endPoint) < g endPoint :=
  ⟨h.inc _ k.start _ (k.in_right k.start) overlaps.1,
   h.inc _ (k.in_right k.start) _ (k.in_left k.finish) overlaps.2.1,
   h.inc _ (k.in_left k.finish) _ k.finish overlaps.2.2⟩

theorem cover (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (g 0) (g endPoint)) :
    ∃ x ∈ K, dist t (g x) ≤ (61/100)^n * (L * dist 0 endPoint) := by
  induction n generalizing g L with
  | zero =>
    refine ⟨0,k.start,?_⟩
    have b := h.bound 0 k.start endPoint k.finish
    rw [Real.dist_eq, abs_le] at b
    rw [Real.dist_eq, abs_le, pow_zero, one_mul]
    rcases ht with ⟨a,c⟩
    constructor <;> linarith
  | succ n ih =>
    rcases h.order k with ⟨_,bc,_⟩
    by_cases u : t ≤ g (left endPoint)
    · have j : t ∈ Set.Icc ((g ∘ left) 0) ((g ∘ left) endPoint) := by
        simpa only [Function.comp_apply, left_zero, Set.mem_Icc] using And.intro ht.1 u
      obtain ⟨x,hx,d⟩ := ih (h.child₀ k) j
      refine ⟨left x,k.in_left hx,d.trans_eq ?_⟩
      rw [pow_succ]
      ring
    · have j : t ∈ Set.Icc ((g ∘ right) 0) ((g ∘ right) endPoint) := by
        have a := bc.le.trans (le_of_not_ge u)
        simpa only [Function.comp_apply, right_end, Set.mem_Icc] using And.intro a ht.2
      obtain ⟨x,hx,d⟩ := ih (h.child₁ k) j
      refine ⟨right x,k.in_right hx,d.trans_eq ?_⟩
      rw [pow_succ]
      ring

theorem trap (n : ℕ) (R : ℝ) (bounded : ∀ x ∈ K, dist x 0 ≤ R)
    (x : Point) (hx : x ∈ K) :
    g 0 ≤ g x + (61/100)^n * (L*R) ∧ g x ≤ g endPoint + (61/100)^n * (L*R) := by
  induction n generalizing g L x with
  | zero =>
    have b := (h.bound x hx 0 k.start).trans (mul_le_mul_of_nonneg_left (bounded x hx) h.pos.le)
    rw [Real.dist_eq,abs_le] at b
    rcases h.order k with ⟨a,c,d⟩
    rw [pow_zero, one_mul]
    constructor <;> linarith
  | succ n ih =>
    have e : (61/100 : ℝ)^n * ((61/100 * L)*R) = (61/100)^(n+1) * (L*R) := by
      rw [pow_succ]
      ring
    rcases h.order k with ⟨a,_,c⟩
    rw [k.split] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · have d := ih (h.child₀ k) y hy
      simp only [Function.comp_apply,left_zero,e] at d
      exact ⟨d.1,d.2.trans (add_le_add_left c.le _)⟩
    · have d := ih (h.child₁ k) y hy
      simp only [Function.comp_apply,right_end,e] at d
      exact ⟨a.le.trans d.1,d.2⟩

omit h k in
private theorem small (s ε : ℝ) (he : 0 < ε) : ∃ n : ℕ, (61/100)^n * s < ε := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)).mul_const s
  rw [zero_mul] at t
  exact (t.eventually (gt_mem_nhds he)).exists

theorem interval : g '' K = Set.Icc (g 0) (g endPoint) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨R,b⟩ := Metric.isBounded_iff.mp k.compact.isBounded
    have d : ∀ n, g 0 ≤ g x + (61/100)^n * (L*R) ∧
        g x ≤ g endPoint + (61/100)^n * (L*R) :=
      fun n => h.trap k n R (fun _ u => b u k.start) x hx
    constructor
    · by_contra! u
      obtain ⟨n,a⟩ := small (L*R) _ (sub_pos.mpr u)
      linarith [(d n).1]
    · by_contra! u
      obtain ⟨n,a⟩ := small (L*R) _ (sub_pos.mpr u)
      linarith [(d n).2]
  · intro t ht
    rw [← (k.compact.image_of_continuousOn h.continuous).isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨n,d⟩ := small (L * dist 0 endPoint) ε he
    obtain ⟨x,hx,b⟩ := h.cover k n t ht
    exact ⟨g x,⟨x,hx,rfl⟩,b.trans_lt d⟩

/-- The whole subcylinder 01 stays strictly inside the interval. -/
theorem interior_piece :
    g '' K = Set.Icc (g 0) (g endPoint) ∧
    ∃ a b, g 0 < a ∧ a < b ∧ b < g endPoint ∧
      (g ∘ left ∘ right) '' K = Set.Icc a b := by
  have u := h.child₀ k
  have v := u.child₁ k
  rcases u.order k with ⟨a,b,c⟩
  have m : g 0 < g (left (right 0)) := by simpa only [Function.comp_apply,left_zero] using a
  have p : g (left (right 0)) < g (left endPoint) := b.trans c
  refine ⟨h.interval k,_,_,m,p,(h.order k).2.2,?_⟩
  simpa only [Function.comp_apply,right_end] using v.interval k

end Reading
end Critical.Cantor
