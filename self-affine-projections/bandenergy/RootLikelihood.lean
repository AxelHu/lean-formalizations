import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! ### BandClip -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! A clipped square-root likelihood. All masses are allowed to vanish. -/

def loss (p b : ℝ) : ℝ := (Real.sqrt p - Real.sqrt b)^2

lemma loss_nonneg (p b : ℝ) : 0 ≤ loss p b := sq_nonneg _

lemma expand {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    loss p b = p + b - 2 * (Real.sqrt p * Real.sqrt b) := by
  unfold loss
  rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hb]
  ring

/-- Deleting mass in a comparison is paid for only once. -/
lemma restore {g p b : ℝ} (hg : 0 ≤ g) (hgp : g ≤ p) (hb : 0 ≤ b) :
    loss p b ≤ loss g b + (p - g) := by
  rw [expand (hg.trans hgp) hb, expand hg hb]
  linarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hgp) (Real.sqrt_nonneg b)]

def clip (z p r : ℝ) : ℝ :=
  min 1 (z * Real.sqrt r / Real.sqrt p)

lemma clip_bounds {z : ℝ} (hz : 0 ≤ z) (p r : ℝ) :
    0 ≤ clip z p r ∧ clip z p r ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

lemma domination {z p r : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * clip z p r ^ 2 ≤ z^2 * r := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  have aux : clip z p r * Real.sqrt p ≤ z * Real.sqrt r :=
    (le_div_iff₀ (Real.sqrt_pos.mpr h)).mp (min_le_right _ _)
  have hsq := (sq_le_sq₀
    (mul_nonneg (clip_bounds hz p r).1 (Real.sqrt_nonneg p))
    (mul_nonneg hz (Real.sqrt_nonneg r))).mpr aux
  rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hr, mul_comm] at hsq
  exact hsq

lemma cost {z p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    p * (1 - clip z p r)^2 ≤
    p * (1 - z)^2 + z * loss p r + (z^2 - z) * (r - p) := by
  have aux : p * (1 - clip z p r)^2 ≤
      (Real.sqrt p - z * Real.sqrt r)^2 := by
    rcases hp.eq_or_lt with h | h
    · rw [← h, zero_mul]; exact sq_nonneg _
    have hs := Real.sqrt_pos.mpr h
    unfold clip
    rcases le_total 1 (z * Real.sqrt r / Real.sqrt p) with hl | hl
    · rw [min_eq_left hl, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]
      exact sq_nonneg _
    · rw [min_eq_right hl]
      have he : Real.sqrt p * (1 - z * Real.sqrt r / Real.sqrt p) =
          Real.sqrt p - z * Real.sqrt r := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hs.ne']
      rw [← he, mul_pow, Real.sq_sqrt hp]
  refine aux.trans (le_of_eq ?_)
  rw [expand hp hr, sub_sq, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hr]
  ring

variable {ι : Type*} [Fintype ι]

def distance (p b : ι → ℝ) : ℝ := ∑ i, loss (p i) (b i)

lemma expand_distance {p u : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1)
    (ht : 0 ≤ t) :
    distance p (fun i => t * u i) =
    (∑ i, p i) + t - 2 * Real.sqrt t * ∑ i, Real.sqrt (p i) * Real.sqrt (u i) := by
  unfold distance
  calc
    _ = ∑ i, (p i + t * u i - 2 * Real.sqrt t * (Real.sqrt (p i) * Real.sqrt (u i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expand (hp i) (mul_nonneg ht (hu i)), Real.sqrt_mul ht]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hu1, mul_one]

/-- Normalizing the comparator to the true parent mass costs at most two. -/
lemma normalize {p u : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1)
    (ht : 0 ≤ t) :
    distance p (fun i => (∑ l, p l) * u i) ≤ 2 * distance p (fun i => t * u i) := by
  let a := ∑ i, Real.sqrt (p i) * Real.sqrt (u i)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => by positivity
  have bound : a ≤ Real.sqrt (∑ i, p i) := by
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp hu
    rw [hu1, Real.sqrt_one, mul_one] at h
    exact h
  rw [expand_distance hp hu hu1 (Finset.sum_nonneg fun i _ => hp i),
    expand_distance hp hu hu1 ht]
  have good := mul_nonneg ha (sub_nonneg.mpr bound)
  have sq := sq_nonneg (Real.sqrt t - a)
  dsimp [a] at good sq
  rw [sub_sq, Real.sq_sqrt ht] at sq
  linarith only [good, sq]

/-- A one-step estimate with an arbitrary unnormalized good part. -/
theorem update {p g u : ι → ℝ} {t z : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hgp : ∀ i, g i ≤ p i)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) (ht : 0 ≤ t)
    (hz' : z ≤ 1) :
    (∑ i, p i * (1 - clip z (p i) ((∑ l, p l) * u i))^2) ≤
    (∑ i, p i) * (1 - z)^2 +
    2 * (distance g (fun i => t * u i) + ∑ i, (p i - g i)) := by
  have hp := fun i => (hg i).trans (hgp i)
  let r := fun i => (∑ l, p l) * u i
  have hr : ∀ i, 0 ≤ r i := fun i =>
    mul_nonneg (Finset.sum_nonneg fun l _ => hp l) (hu i)
  have total : ∑ i, (r i - p i) = 0 := by
    unfold r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu1, mul_one, sub_self]
  have hdist : distance p (fun i => t * u i) ≤
      distance g (fun i => t * u i) + ∑ i, (p i - g i) := by
    unfold distance
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => restore (hg i) (hgp i) (mul_nonneg ht (hu i))
  have h := normalize hp hu hu1 ht
  calc
    _ ≤ ∑ i, (p i * (1 - z)^2 + z * loss (p i) (r i) + (z^2-z) * (r i - p i)) :=
      Finset.sum_le_sum fun i _ => cost (hp i) (hr i)
    _ = (∑ i, p i) * (1 - z)^2 + z * distance p r := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, total, mul_zero, add_zero]
      rfl
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      have hz0 : z * distance p r ≤ distance p r :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => loss_nonneg _ _) hz'
      exact hz0.trans (h.trans (mul_le_mul_of_nonneg_left hdist (by norm_num)))

end BandEnergy
end

/-! ### BandColumns -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! A finite level, observed by a label and a child. -/

variable {Ω X Y : Type*}

section
variable [Fintype Ω]

def avg (w f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω

lemma avg_mono {w f g : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h : ∀ ω, f ω ≤ g ω) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)

def table (w : Ω → ℝ) (a : Ω → X) (b : Ω → Y) (x : X) (y : Y) : ℝ :=
  ∑ ω, if a ω = x ∧ b ω = y then w ω else 0

lemma table_mono {w v : Ω → ℝ} (h : ∀ ω, w ω ≤ v ω)
    (a : Ω → X) (b : Ω → Y) (x : X) (y : Y) :
    table w a b x y ≤ table v a b x y := by
  unfold table
  refine Finset.sum_le_sum fun ω _ => ?_
  split
  · apply h
  · exact le_rfl

lemma table_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (a : Ω → X) (b : Ω → Y) (x : X) (y : Y) : 0 ≤ table w a b x y := by
  unfold table
  refine Finset.sum_nonneg fun ω _ => ?_
  split
  · apply hw
  · exact le_rfl

variable [Fintype X] [Fintype Y]

lemma regroup (w : Ω → ℝ) (a : Ω → X) (b : Ω → Y) (f : X → Y → ℝ) :
    avg w (fun ω => f (a ω) (b ω)) =
    ∑ x, ∑ y, table w a b x y * f x y := by
  unfold avg table
  simp_rw [Finset.sum_mul]
  conv_rhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset Ω))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (a ω)]
  · simp [ite_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

end

def keep (w : Ω → ℝ) (e : Ω → Prop) (ω : Ω) : ℝ :=
  if e ω then 0 else w ω

def mark (e : Ω → Prop) (ω : Ω) : ℝ := if e ω then 1 else 0

lemma keep_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (e : Ω → Prop) (ω : Ω) :
    0 ≤ keep w e ω := by
  unfold keep
  split
  · exact le_rfl
  · exact hw ω

lemma keep_le {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (e : Ω → Prop) (ω : Ω) :
    keep w e ω ≤ w ω := by
  unfold keep
  split
  · exact hw ω
  · exact le_rfl

lemma mark_pos (e : Ω → Prop) (ω : Ω) : 0 ≤ mark e ω := by
  unfold mark
  split <;> norm_num

lemma mark_le (e : Ω → Prop) (ω : Ω) : mark e ω ≤ 1 := by
  unfold mark
  split <;> norm_num

structure View (Ω X Y : Type*) [Fintype Y] where
  label : Ω → X
  child : Ω → Y
  u : X → Y → ℝ
  target : X → ℝ
  hu : ∀ x y, 0 ≤ u x y
  total : ∀ x, ∑ y, u x y = 1
  ht : ∀ x, 0 ≤ target x

namespace View

variable [Fintype Ω] [Fintype Y] (v : View Ω X Y)

def mass (w : Ω → ℝ) : X → Y → ℝ := table w v.label v.child

def parent (w : Ω → ℝ) (x : X) : ℝ := ∑ y, v.mass w x y

variable [Fintype X] in
def compare (w : Ω → ℝ) (e : Ω → Prop) : ℝ :=
  ∑ x, distance (v.mass (keep w e) x) (fun y => v.target x * v.u x y)

def next (w : Ω → ℝ) (z : X → ℝ) (x : X) (y : Y) : ℝ :=
  clip (z x) (v.mass w x y) (v.parent w x * v.u x y)

lemma next_bounds {z : X → ℝ} (hz : ∀ x, 0 ≤ z x) (w : Ω → ℝ) (x : X) (y : Y) :
    0 ≤ v.next w z x y ∧ v.next w z x y ≤ 1 :=
  clip_bounds (hz x) _ _

lemma parent_pos {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (x : X) : 0 ≤ v.parent w x :=
  Finset.sum_nonneg fun y _ => table_pos hw _ _ x y

variable [Fintype X]

lemma labels (w : Ω → ℝ) (f : X → ℝ) :
    avg w (fun ω => f (v.label ω)) = ∑ x, v.parent w x * f x := by
  rw [regroup w v.label v.child (fun x _ => f x)]
  simp only [parent, mass, Finset.sum_mul]

lemma failures (w : Ω → ℝ) (e : Ω → Prop) (a : X → ℝ) :
    avg w (fun ω => a (v.label ω) * mark e ω) =
      ∑ x, a x * ∑ y, (v.mass w x y - v.mass (keep w e) x y) := by
  calc
    _ = avg w (fun ω => a (v.label ω)) - avg (keep w e) (fun ω => a (v.label ω)) := by
      unfold avg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : e ω <;> simp [h, keep, mark]
    _ = _ := by
      rw [labels, labels, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_sub_distrib]
      unfold parent
      ring

end View

end BandEnergy
end

/-! ### BandLevel -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Estimates on all atoms of a single layer. -/

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

namespace View

variable (v : View Ω X Y)

theorem layer_loss {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (e : Ω → Prop)
    {z a : X → ℝ} (hz : ∀ x, z x ≤ 1)
    (ha : ∀ x, 0 ≤ a x) (ha' : ∀ x, a x ≤ 1) :
    avg w (fun ω => a (v.label ω) * (1 - v.next w z (v.label ω) (v.child ω))^2) ≤
      avg w (fun ω => a (v.label ω) * (1 - z (v.label ω))^2) +
      2 * (v.compare w e + avg w (fun ω => a (v.label ω) * mark e ω)) := by
  rw [regroup w v.label v.child (fun x y => a x * (1 - v.next w z x y)^2),
    v.labels w (fun x => a x * (1 - z x)^2), v.failures]
  unfold compare
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  let g := v.mass (keep w e) x
  let p := v.mass w x
  let b := fun y => v.target x * v.u x y
  have hg : ∀ y, 0 ≤ g y := fun y => table_pos (keep_pos hw e) _ _ _ y
  have hgp : ∀ y, g y ≤ p y := fun y => table_mono (keep_le hw e) _ _ _ y
  have t := update hg hgp (v.hu x) (v.total x) (v.ht x) (hz x)
  have hd : a x * distance g b ≤ distance g b :=
    mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => loss_nonneg _ _) (ha' x)
  calc
    _ = a x * ∑ y, p y * (1 - v.next w z x y)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ a x * (v.parent w x * (1 - z x)^2 + 2 * (distance g b + ∑ y, (p y - g y))) :=
      mul_le_mul_of_nonneg_left t (ha x)
    _ ≤ _ := by
      change _ ≤ v.parent w x * (a x * (1 - z x)^2) +
        2 * (distance g b + a x * ∑ y, (p y - g y))
      linarith only [hd]

theorem layer_test {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {z : X → ℝ} (hz : ∀ x, 0 ≤ z x) {f : X → Y → ℝ} (hf : ∀ x y, 0 ≤ f x y) :
    avg w (fun ω => v.next w z (v.label ω) (v.child ω)^2 *
        f (v.label ω) (v.child ω)) ≤
    avg w (fun ω => z (v.label ω)^2 * ∑ y, v.u (v.label ω) y * f (v.label ω) y) := by
  rw [regroup w v.label v.child (fun x y => v.next w z x y ^ 2 * f x y),
    v.labels w (fun x => z x^2 * ∑ y, v.u x y * f x y)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := domination (hz x) (table_pos hw v.label v.child x y)
    (mul_nonneg (v.parent_pos hw x) (v.hu x y))
  calc
    _ = v.mass w x y * v.next w z x y ^ 2 * f x y := (mul_assoc _ _ _).symm
    _ ≤ z x ^ 2 * (v.parent w x * v.u x y) * f x y :=
      mul_le_mul_of_nonneg_right h (hf x y)
    _ = _ := by ring

end View

end BandEnergy
end
