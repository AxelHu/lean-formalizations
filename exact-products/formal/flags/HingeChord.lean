import Packet

/-! Chord test at laws supported on at most two points. -/

noncomputable section
namespace FlagRecovery.Hinge

def Endpoint (g : ℝ → ℝ) (V m c x : ℝ) : Prop :=
  ∀ S p, Law S p → avg S p id = x → spread S p ≤ V → payoff S p g ≤ m*x^2+c

theorem value_zero {h w : ℝ} (hh : 0 < h) (hw : 0 ≤ w) : value h w 0 = h := by
  rw [value,disc, show (h-0-w)^2+4*h*w = (h+w)^2 by ring,
    Real.sqrt_sq (add_nonneg hh.le hw)]
  ring

variable {g : ℝ → ℝ} {V m c x a b k h w : ℝ}

theorem at_endpoint (endpt : Endpoint g V m c x) (hx : 0 ≤ x)
    (ha : a ≤ 0) (hh : 0 < h) (hw : 0 ≤ w) (small : w ≤ V)
    (le : ∀ r, 0 ≤ r → packet a b k h r ≤ g r) :
    result a b k h w (x^2) ≤ m*x^2+c := by
  rcases hx.eq_or_lt with rfl|hz
  · obtain ⟨law,mean,_,zero⟩ := singleton 0
    have f := endpt _ _ law mean (zero.le.trans (hw.trans small))
    simp only [payoff,avg,Finset.sum_singleton,one_mul,sq,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at f
    have t := le 0 le_rfl
    rw [packet,cut,sub_zero,max_eq_left hh.le] at t
    simp only [result,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,value_zero hh hw]
    linarith only [t,f,mul_nonpos_of_nonpos_of_nonneg ha hw]
  obtain ⟨S,p,law,mean,eq,cost⟩ := attain hz hw hh
  have y := (law.mono (f := fun y => packet a b k h (sq y))
    (g := fun y => g (sq y)) (fun y _ => le _ (sq_nonneg y))).trans
    (endpt _ _ law mean (eq.le.trans small))
  have line := law.transform (packet a b k h) a b k h (fun _ _ _ => rfl)
  rw [mean,eq,cost] at line
  exact line.ge.trans y

theorem affine_inside {l r L M A B t : ℝ} (lt : l ≤ t) (tr : t ≤ r)
    (left : A*l+B ≤ M*l+L) (right : A*r+B ≤ M*r+L) :
    A*t+B ≤ M*t+L := by
  rcases le_total M A with z|z
  · linarith only [right,mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr tr)]
  linarith only [left,mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr lt)]

theorem two_chord {l r : ℝ} (hl : 0 ≤ l)
    (left : Endpoint g V m c l) (right : Endpoint g V m c r)
    (reg : Supported g) {S : Finset ℝ} {p : ℝ → ℝ} (law : Law S p)
    (low : l ≤ avg S p id) (high : avg S p id ≤ r) (small : spread S p ≤ V)
    (pair : ∃ y z, ∀ t ∈ S, p t ≠ 0 → t = y ∨ t = z) :
    payoff S p g ≤ m*(avg S p id)^2+c := by
  obtain ⟨y,z,all⟩ := pair
  obtain ⟨a,b,k,h,neg,hk,hh,bound,ey,ez⟩ := packet_under reg y z
  have toLine := law.transform g a b k h (by
    intro t ht hne; rcases all t ht hne with rfl|rfl
    · exact ey
    exact ez)
  have w := law.spread_nonneg
  have up := mul_le_mul_of_nonneg_left (law.hinge hh) hk
  have x : payoff S p g ≤ result a b k h (spread S p) ((avg S p id)^2) := by
    unfold result
    linarith only [up,toLine]
  obtain ⟨A,B,e,below⟩ := packet_line hk hh w a b ((avg S p id)^2)
  have hr := hl.trans (low.trans high)
  have lc := (below (l^2)).trans (at_endpoint left hl neg hh w small bound)
  have rc := (below (r^2)).trans (at_endpoint right hr neg hh w small bound)
  rw [e] at x
  exact x.trans (affine_inside (pow_le_pow_left₀ hl low 2)
    (pow_le_pow_left₀ (hl.trans low) high 2) lc rc)

end FlagRecovery.Hinge
