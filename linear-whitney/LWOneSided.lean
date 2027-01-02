import WHMonomial

/-!
Reading one coordinate from a nonnegative jet and comparing derivative towers
near the origin.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Read

/-- Only lower bounds at zero are required. At the other end of the interval,
use two separate bounds on the same derivative tower. -/
def Majorizes (G : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ∀ i, (if i = n then a else 0) ≤ G i 0

lemma restrict_tower {G : ℕ → ℝ → ℝ} {t T : ℝ} (ht : Tower G T) (hl : t ≤ T) :
    Tower G t := fun i x hx => ht i x ⟨hx.1, hx.2.trans hl⟩

lemma restrict_bounds {w : Weight} {G : ℕ → ℝ → ℝ} {t T C h : ℝ} (hb : Bounds w G T C h)
    (hl : t ≤ T) : Bounds w G t C h :=
  fun i x hx => hb i x ⟨hx.1, hx.2.trans hl⟩

lemma read_origin {w : Weight} {G : ℕ → ℝ → ℝ} {T C h a : ℝ} {n : ℕ}
    (ht : 0 ≤ T) (hb : Bounds w G T C h) (hp : Majorizes G n a) :
    a ≤ C * h^n * w.M n := by
  have he : a ≤ G n 0 := by simpa using hp n
  exact he.trans ((le_abs_self _).trans (hb n 0 (left_mem_Icc.mpr ht)))

/-- Terminal estimate for a nonnegative spike. The only occurrence of the
second bound is at one point and one derivative. -/
theorem read_tail {w : Weight} {G : ℕ → ℝ → ℝ} {t B h a E : ℝ} {n m i : ℕ}
    (hB : 0 < B) (hh : 0 < h) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hG : Tower G t) (hb : Bounds w G t B h) (hp : Majorizes G n a)
    (hi : i ≤ n) (hm : n ≤ m) (hr : 4*h*t < w.R m)
    (he : G i t ≤ E * w.M i) :
    a * mon t (n-i) ≤ (E + 4*B*2^i/2^m*h^i) * w.M i := by
  obtain ⟨l,hl⟩ := w.exists_tail (sub_pos.mpr (hr.trans_le (w.R_anti.antitone hm)))
  have hnl : n ≤ l := (w.R_anti.lt_iff_gt.mp (show w.R l < w.R n by
    linarith only [hl, show 0 ≤ 4*h*t by positivity])).le
  have hs := w.positive_spike_bound hB hh ht hG hb ha hnl (fun j _ => hp j)
    (by linarith only [hl])
  have hd : Bounds w (fun j x => spike n a j x - G j x) t (4*B) h := by
    intro j x hx
    apply (abs_difference _ _).trans
    exact (add_le_add (hs j x hx) (hb j x hx)).trans_eq (by ring)
  have hz (j : ℕ) : spike n a j 0 - G j 0 ≤ 0 := by
    rw [spike_zero]
    exact sub_nonpos.mpr (hp j)
  have hu := w.upper_decay (show 0 < 4*B by positivity) hh
    (spike_diff hG n a) hd hz ht hr i
  change spike n a i t - G i t ≤ _ at hu
  rw [spike, if_pos hi] at hu
  rw [add_mul]
  exact (sub_le_iff_le_add'.mp hu).trans (add_le_add_left he _)

end Read

section Taylor

/-- Propagate an upper jet through a finite tower with only a terminal bound. -/
lemma tower_order {T : ℝ} {G : ℕ → ℝ → ℝ} {j : ℕ} (ht : Tower G T)
    (hz : ∀ i < j, G i 0 ≤ 0) (he : ∀ x ∈ Icc 0 T, G j x ≤ 0) :
    ∀ i ≤ j, ∀ x ∈ Icc 0 T, G i x ≤ 0 := by
  intro i hi
  refine Nat.decreasingInduction' (P := fun k => ∀ x ∈ Icc 0 T, G k x ≤ 0)
    (fun l hlt _ ih => ?_) hi he
  ·
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h|h
    · rw [← h]
      exact hz l hlt
    have hd (t : ℝ) (h : t ∈ Icc 0 x) : HasDerivAt (G l) (G (l+1) t) t :=
      ht l t ⟨h.1,h.2.trans hx.2⟩
    obtain ⟨t,hx',hs⟩ := exists_hasDerivAt_eq_slope (G l) (G (l+1)) h
      (fun t h => (hd t h).continuousAt.continuousWithinAt)
      (fun t h => hd t (Ioo_subset_Icc_self h))
    have hu := ih t ⟨hx'.1.le,hx'.2.le.trans hx.2⟩
    rw [hs, sub_zero, div_le_iff₀ h, zero_mul] at hu
    exact (sub_nonpos.mp hu).trans (hz l hlt)

/-- The Taylor estimate uses the sign of the initial derivatives. -/
theorem read_taylor {w : Weight} {G : ℕ → ℝ → ℝ} {t B h a E : ℝ} {n j i : ℕ}
    (ht : 0 ≤ t) (hG : Tower G t) (hb : Bounds w G t B h)
    (hp : Majorizes G n a) (hi : i ≤ n) (hj : n < j)
    (he : G i t ≤ E * w.M i) :
    a * mon t (n-i) ≤ E * w.M i + B*h^j*w.M j * mon t (j-i) := by
  let u := B*h^j*w.M j
  let g := fun l x => spike n a l x - G l x - spike j u l x
  have ht' : Tower g t := fun l x h =>
    ((spike_diff hG n a) l x h).sub ((spike_tower j u t) l x h)
  have hz (l : ℕ) (hl : l < j) : g l 0 ≤ 0 := by
    unfold g
    rw [spike_zero, spike_zero, if_neg hl.ne, sub_zero]
    exact sub_nonpos.mpr (hp l)
  have htop (x : ℝ) (hx : x ∈ Icc 0 t) : g j x ≤ 0 := by
    have hu : -G j x ≤ u := (neg_le_abs _).trans (hb j x hx)
    simpa [g,spike,not_le.mpr hj,mon] using sub_nonpos.mpr hu
  have hc := tower_order ht' hz htop i (hi.trans hj.le) t (right_mem_Icc.mpr ht)
  unfold g at hc
  rw [spike, if_pos hi, spike, if_pos (hi.trans hj.le)] at hc
  exact (sub_le_iff_le_add'.mp (sub_nonpos.mp hc)).trans (add_le_add_left he _)

end Taylor

section Zero

/-- Read down to any lower order from one terminal derivative bound. -/
theorem prefix_abs {G : ℕ → ℝ → ℝ} {t b : ℝ} {m i : ℕ}
    (ht : 0 ≤ t) (hg : Tower G t) (hz : ∀ j < m, G j 0 = 0)
    (hb : ∀ x ∈ Icc 0 t, |G m x| ≤ b) (hi : i ≤ m) :
    |G i t| ≤ b * mon t (m-i) := by
  have aux (H : ℕ → ℝ → ℝ) (hH : Tower H t)
      (h0 : ∀ j < m, H j 0 = 0) (h1 : ∀ x ∈ Icc 0 t, H m x ≤ b) :
      H i t ≤ b * mon t (m-i) := by
    let f := fun j x => H j x - spike m b j x
    have h : Tower f t := fun j x hx => (hH j x hx).sub (spike_tower m b t j x hx)
    have ha (j : ℕ) (hj : j < m) : f j 0 ≤ 0 := by
      simp [f,spike_zero,hj.ne,h0 j hj]
    have he (x : ℝ) (hx : x ∈ Icc 0 t) : f m x ≤ 0 := by
      unfold f
      simpa [spike,mon] using sub_nonpos.mpr (h1 x hx)
    have hle := tower_order h ha he i hi t (right_mem_Icc.mpr ht)
    simpa [f,spike,hi] using sub_nonpos.mp hle
  exact abs_le'.mpr ⟨aux G hg hz (fun x hx => (le_abs_self _).trans (hb x hx)),
    aux (fun j x => -G j x) (fun j x hx => (hg j x hx).neg)
      (fun j hj => neg_eq_zero.mpr (hz j hj)) (fun x hx => (neg_le_abs _).trans (hb x hx))⟩

lemma flat_preliminary {w : Weight} {G : ℕ → ℝ → ℝ} {t h B s : ℝ}
    (hh : 0 < h) (hc : 0 < B) (ht : 0 ≤ t)
    (hg : Tower G t) (hb : Bounds w G t B h) (hz : ∀ i, G i 0 = 0)
    (hs : 4*h*t < s) :
    Bounds w G t (2*B*(1/2:ℝ)^w.order s) (2*h) := by
  intro i x hx
  have hh' : 4*h*x ≤ 4*h*t := mul_le_mul_of_nonneg_left hx.2 (by positivity)
  rcases (w.order s).eq_zero_or_pos with hn|hn
  · rw [hn,pow_zero,mul_one]
    have hm := w.M_pos i
    apply (hb i x hx).trans
    gcongr <;> linarith
  have hs' : 0 < s := (by positivity : 0 ≤ 4*h*t).trans_lt hs
  have hr := (hh'.trans_lt hs).trans_le (w.order_min hs' (show w.order s-1 < w.order s by omega))
  apply (w.decay hc hh (restrict_tower hg hx.2) (restrict_bounds hb hx.2) hz hx.1 hr i).trans_eq
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm, Nat.succ_sub_one, pow_succ (1/2:ℝ), div_pow, one_pow,mul_pow]
  ring

end Zero

end MixedWhitney.Linear
