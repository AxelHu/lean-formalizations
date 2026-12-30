import JumpDirection
import HingeChord

/-! Chord comparison by induction on the size of the support. -/

noncomputable section
namespace FlagRecovery.Hinge
open Finset

variable {S : Finset ℝ} {p : ℝ → ℝ} {y : ℝ}

theorem omit_avg (hy : y ∈ S) (zero : p y = 0) (f : ℝ → ℝ) :
    avg (S.erase y) p f = avg S p f := by
  unfold avg
  have eq := Finset.add_sum_erase S (fun x => p x*f x) hy
  simpa only [zero,zero_mul,zero_add] using eq

theorem omit_law (law : Law S p) (hy : y ∈ S) (zero : p y = 0) :
    Law (S.erase y) p := by
  refine ⟨fun x hx => law.pos x (mem_erase.mp hx).2,?_⟩
  simpa only [zero,zero_add,law.total] using Finset.add_sum_erase S p hy

theorem omit_spread (hy : y ∈ S) (zero : p y = 0) :
    spread (S.erase y) p = spread S p := by
  rw [spread,omit_avg hy zero,omit_avg hy zero,spread]

variable {g : ℝ → ℝ} {V m c l r : ℝ}

theorem displacement {x b : ℝ} (law : Law S p) {d : ℝ → ℝ}
    (hm : m ≤ 0) (low : l ≤ x) (high : x ≤ r) (bdir : b = payoff S d g-2*m*x) :
    ∃ t : ℝ, (∀ y ∈ S, 0 ≤ p y + t*d y) ∧
      l ≤ x+t ∧ x+t ≤ r ∧ (x+t = l ∨ x+t = r ∨ ∃ y ∈ S, p y + t*d y = 0) ∧
      m*((x+t)^2-x^2) ≤ t*payoff S d g := by
  have gain : ∀ t : ℝ, 0 ≤ t*b → m*((x+t)^2-x^2) ≤ t*payoff S d g := by
    intro t ht
    rw [bdir] at ht
    linarith only [ht,mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg t)]
  rcases le_total 0 b with pos|neg
  · obtain ⟨t,ht,h,ok,last⟩ := until_boundary law d (sub_nonneg.mpr high)
    refine ⟨t,ok,by linarith only [low,ht],by linarith only [h],?_,
      gain _ (mul_nonneg ht pos)⟩
    exact Or.inr (last.imp_left (by intro e; linarith only [e]))
  obtain ⟨t,ht,h,ok,last⟩ := until_boundary law (fun y => -d y) (sub_nonneg.mpr low)
  simp only [mul_neg,← neg_mul] at ok last
  refine ⟨-t,ok,by linarith only [h],by linarith only [high,ht],?_,
    gain _ (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) neg)⟩
  rcases last with hit|vanish
  · exact Or.inl (by linarith only [hit])
  exact Or.inr (Or.inr vanish)

/-- Compare every finite jump with a nonincreasing affine function of
the squared mean, testing the latter only at the two endpoints. -/
theorem chord (hl : 0 ≤ l) (hm : m ≤ 0) (left : Endpoint g V m c l)
    (right : Endpoint g V m c r) (reg : Supported g) (S : Finset ℝ) (p : ℝ → ℝ)
    (law : Law S p) (low : l ≤ avg S p id) (high : avg S p id ≤ r)
    (small : spread S p ≤ V) :
    payoff S p g ≤ m*(avg S p id)^2+c := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases alternative (avg S p id) S with pair|move
    · obtain ⟨a,b,all⟩ := pair
      exact two_chord hl left right reg law low high small
        ⟨a,b,fun t ht _ => all t ht⟩
    obtain ⟨d,step⟩ := move
    obtain ⟨t,ok,lo,hi,last,gain⟩ := displacement (g := g) (x := avg S p id) (d := d) law hm low high rfl
    let q := fun y => p y + t*d y
    obtain ⟨lq,eq,sp⟩ : Law S q ∧ avg S q id = avg S p id+t ∧
      spread S q = spread S p - t^2 := line law step t ok
    have cap : spread S q ≤ V := by linarith only [sp,small,sq_nonneg t]
    have endvalue : payoff S q g ≤ m*(avg S p id+t)^2+c := by
      rcases last with a|b|⟨y,hy,vanish⟩
      · rw [a]
        exact left S q lq (eq.trans a) cap
      · rw [b]
        exact right S q lq (eq.trans b) cap
      have z : q y = 0 := vanish
      have m0 := (omit_avg hy z id).trans eq
      have h := ih (S.erase y) (erase_ssubset hy) q (omit_law lq hy z)
        (lo.trans_eq m0.symm) (m0.le.trans hi) ((omit_spread hy z).le.trans cap)
      rw [m0,payoff,omit_avg hy z] at h
      exact h
    unfold q payoff at endvalue
    rw [avg_shift] at endvalue
    unfold payoff at gain ⊢
    linarith only [endvalue,gain]

end FlagRecovery.Hinge
