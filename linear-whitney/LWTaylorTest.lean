import LWColumnTests

/-!
Long tails, a small quotient, or a short Taylor test. These alternatives give
necessity in the Roumieu case.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Fraction

lemma fraction_exponent {n D : ℕ} (hd : 0 < D) : n ≤ D*(n/D+1) := by
  have hm := Nat.mod_lt n hd
  have he := Nat.mod_add_div n D
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma fraction_cost {n j i D : ℕ} {b h C g : ℝ} (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hc : 1 ≤ C) (hd : 0 < D) (hj : j = n+n/D)
    (hg : (4*b*(h*C)^2)^D ≤ g) :
    b^n*h^j*C^(j-i)*(4:ℝ)^n ≤ g^(j-n+1) := by
  have hp := zero_lt_one.trans_le hb
  have hq := zero_lt_one.trans_le hh
  have hc' := zero_lt_one.trans_le hc
  have h1 : 1 ≤ 4*b*(h*C)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh hc))
  have hj' : j ≤ 2*n := by have := Nat.div_le_self n D; omega
  have hn : n ≤ D*(j-n+1) := by rw [hj,Nat.add_sub_cancel_left]; exact fraction_exponent hd
  calc
    _ ≤ b^n*h^(2*n)*C^(2*n)*(4:ℝ)^n := by
      have hki : j-i ≤ 2*n := (Nat.sub_le _ _).trans hj'
      gcongr <;> assumption
    _ = (4*b*(h*C)^2)^n := by rw [mul_pow,mul_pow,←pow_mul,mul_pow];ring
    _ ≤ (4*b*(h*C)^2)^(D*(j-n+1)) := pow_le_pow_right₀ h1 hn
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hg _

lemma affordable_remainder {w : Weight} {n j i : ℕ} {b h C g B : ℝ}
    (hn : 0 < n) (hi : i ≤ n) (hj : n ≤ j) (hb : 0 < b) (hh : 0 < h)
    (hc : 0 < C) (hg : 0 < g) (hB : 0 < B)
    (he : b^n*h^j*C^(j-i)*(4:ℝ)^n ≤ g^(j-n+1))
    (hu : w.u (j-1) ≤ C*w.level n) :
    b^n*g^(n-i)*(B*h^j*w.M j*mon (w.R (n-1)/g) (j-i)) ≤ B*g*w.M i := by
  have hl := w.level_pos hn
  have hr := w.R_pos (n-1)
  have hm := w.M_pos i
  have ht := mon_nonneg (div_pos hr hg).le (j-i)
  have h0 := block_upper w (hi.trans hj) hu
  have hp := pow_pos hg (j-n)
  have hx := scaled_remainder (w := w) (n := n) (d := j-i) hg
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ g^(j-n)*(b^n*g^(n-i)*(B*h^j*(w.M i*(C*w.level n)^(j-i))*
        mon (w.R (n-1)/g) (j-i))) := by gcongr
    _ = B*w.M i*(b^n*h^j*C^(j-i)) *
        ((g*w.level n)^(j-i)*mon (w.R (n-1)/g) (j-i)) := by
      rw [mul_pow, mul_pow (g:ℝ) (w.level n),
        show g^(j-i) = g^(j-n) * g^(n-i) by rw [← pow_add,show j-n+(n-i)=j-i by omega]]
      ring
    _ ≤ B*w.M i*(b^n*h^j*C^(j-i))*(4:ℝ)^n := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = B*w.M i*(b^n*h^j*C^(j-i)*(4:ℝ)^n) := by ring
    _ ≤ B*w.M i*g^(j-n+1) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [pow_succ]; ring

end Fraction

section Branches

variable {w : Weight}

/-- On the propagation branch only the fixed first scale enters K. -/
lemma propagation_budget {n i K : ℕ} {b g B h : ℝ} (hi : i ≤ n)
    (hb : 0 < b) (hh : 0 < h) (hB : 0 < B) (hg : 2*h ≤ g)
    (hk : b*g ≤ (2:ℝ)^K) :
    b^n*g^(n-i)*(4*B*2^i/2^(K*n)*h^i*w.M i) ≤ 4*B*w.M i := by
  have gp := (by positivity : 0 < 2*h).trans_le hg
  have hp : ((b*g)^n) / 2^(K*n) ≤ (1:ℝ) := by
    rw [div_le_iff₀ (by positivity), one_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk n
  have hm := w.M_pos i
  calc
    _ = 4*B*w.M i*(b^n*g^(n-i)*(2*h)^i/2^(K*n)) := by rw [mul_pow]; ring
    _ ≤ 4*B*w.M i*(b^n*g^(n-i)*g^i/2^(K*n)) := by gcongr
    _ = 4*B*w.M i*((b*g)^n/2^(K*n)) := by
      rw [mul_pow, mul_assoc (b^n), ← pow_add, Nat.sub_add_cancel hi]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hp

lemma cheap_branch {n D i : ℕ} {b h a B : ℝ} (hi : i ≤ n) (hn : 0 < n)
    (hb : 0 < b) (hh : 0 < h) (hB : 0 < B)
    (hd : 4*b*h ≤ D) (hu : w.u (n-1) ≤ 4*w.level n/D)
    (ha : a ≤ B*h^n*w.M n) :
    b^n*a ≤ B * (b*h)^i * w.M i * w.level n^(n-i) := by
  have hl := w.level_pos hn
  have hm := w.M_pos i
  have hd' := (by positivity : 0 < 4*b*h).trans_le hd
  have hh' : b*h*(4*w.level n/D) ≤ w.level n := by
    rw [← mul_div_assoc, div_le_iff₀ hd']
    linarith only [mul_le_mul_of_nonneg_right hd hl.le]
  calc
    _ ≤ b^n*(B*h^n*(w.M i*(4*w.level n/D)^(n-i))) :=
      mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left
        (block_upper w hi hu) (by positivity))) (by positivity)
    _ = B * (b*h)^i * w.M i * (b*h*(4*w.level n/D))^(n-i) := by
      rw [mul_pow (b*h), show b^n = b^i*b^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi],
        show h^n = h^i*h^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      simp only [mul_pow]
      ring
    _ ≤ _ := by gcongr

end Branches

section ProbeRays

variable {w : Weight} {n i : ℕ} {b h a M g H C : ℝ} {F : ℕ → ℝ → ℝ}

lemma long_readout {K : ℕ} (hn : 0 < n) (hi : i ≤ n) (ha : 0 ≤ a)
    (hb : 0 < b) (hh : 0 < h) (hM : 0 < M) (hH : 1 ≤ H) (hC : 0 < C)
    (hg : 1 ≤ g) (hs : 16*h ≤ g) (hl : w.R (n-1) ≤ g)
    (hK : 2 ≤ K) (hk : b*g ≤ (2:ℝ)^K) (hR : w.R (n-1)/2 ≤ w.R (K*n))
    (ht : Tower F 1) (hy : Majorizes F n a) (hm : Bounds w F 1 M h)
    (hx : Bounds w F 1 (C/(b*g)^n) H) :
    b^n*a ≤ (C+4*M)*H^i*w.M i*w.level n^(n-i) := by
  have gp := zero_lt_one.trans_le hg
  have hp := w.R_pos (n-1)
  let t := w.R (n-1)/g
  have ht' : 0 < t := div_pos hp gp
  have hle : t ≤ 1 := (div_le_one gp).mpr hl
  have hw : 4*h*t < w.R (K*n) := by
    apply lt_of_lt_of_le _ hR
    unfold t
    rw [← mul_div_assoc,div_lt_iff₀ gp]
    linarith only [mul_le_mul_of_nonneg_right hs hp.le, mul_pos hh hp]
  have he := (le_abs_self _).trans (hx i t ⟨ht'.le,hle⟩)
  have hd := read_tail (w := w) hM hh ha ht'.le (restrict_tower ht hle)
    (restrict_bounds hm hle) hy hi (Nat.le_mul_of_pos_left n (by omega)) hw he
  rw [add_mul] at hd
  exact probe hn hb hg ha hC.le hH (by positivity) hd
    (propagation_budget hi hb hh hM (by linarith) hk)

lemma short_readout {D K j : ℕ} (hn : 0 < n) (hi : i ≤ n) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hh : 1 ≤ h) (hM : 0 < M) (hH : 1 ≤ H) (hC : 0 < C)
    (hg : 1 ≤ g) (hl : w.R (n-1) ≤ g)
    (hK : 2 ≤ K) (hd : 0 < D) (hj : j = n+n/D)
    (hg' : (4*b*(h*(4*K))^2)^D ≤ g)
    (hu : w.u (j-1) ≤ 4*(K:ℝ)*w.level n)
    (ht : Tower F 1) (hy : Majorizes F n a) (hm : Bounds w F 1 M h)
    (hx : Bounds w F 1 (C/(b*g)^n) H) :
    b^n*a ≤ (C+M*g)*H^i*w.M i*w.level n^(n-i) := by
  have gp := zero_lt_one.trans_le hg
  have bp := zero_lt_one.trans_le hb
  have hp := zero_lt_one.trans_le hh
  have hq := zero_lt_one.trans_le hH
  have hm' := w.M_pos i
  have hnj : n ≤ j := hj.symm ▸ Nat.le_add_right n (n/D)
  have hk' : (1:ℝ) ≤ 4*K := by
    have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  let t := w.R (n-1)/g
  have ht' : 0 < t := div_pos (w.R_pos _) gp
  have hle : t ≤ 1 := (div_le_one gp).mpr hl
  have he := (le_abs_self _).trans (hx i t ⟨ht'.le,hle⟩)
  have hs : a * mon t (n-i) ≤ C/(b*g)^n * H^i * w.M i + M*h^j*w.M j*mon t (j-i) := by
    rcases hnj.eq_or_lt with h|h
    · rw [← h]
      exact (mul_le_mul_of_nonneg_right (read_origin zero_le_one hm hy)
        (mon_nonneg ht'.le _)).trans (le_add_of_nonneg_left (by positivity))
    exact read_taylor ht'.le (restrict_tower ht hle) (restrict_bounds hm hle) hy hi h he
  exact probe hn bp hg ha hC.le hH (by positivity) hs
    (affordable_remainder hn hi hnj bp hp (zero_lt_one.trans_le hk') gp hM
      (fraction_cost hb hh hk' hd hj hg') hu)

end ProbeRays

section Roumieu

variable {P : ℕ → ℝ} {w : Weight}

/-- Necessity in the Roumieu case. The base scale is fixed first, the cost
of the short Taylor experiment next, and only then the second input step.
The two observations are made on the same rays. -/
theorem Rays.necessary_R (q : Rays P) (hr : q.roumieu w) : R P w := by
  intro b hb
  obtain ⟨h,M,hh,hM,h0⟩ := hr 1 zero_lt_one
  simp only [one_pow, div_one] at h0
  have bp := zero_lt_one.trans_le hb
  have hp := zero_lt_one.trans_le hh
  have mp := zero_lt_one.trans_le hM
  let g₀ := max (16*h) (w.R 0)
  have h1 : 16*h ≤ g₀ := le_max_left _ _
  have h2 : 1 ≤ g₀ := by linarith
  have h3 : w.R 0 ≤ g₀ := le_max_right _ _
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (b*g₀) (by norm_num : (1:ℝ) < 2)
  let K := l+2
  have hk : b*g₀ ≤ (2:ℝ)^K :=
    hl.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hK : 2 ≤ K := Nat.le_add_left _ _
  obtain ⟨D,hD⟩ := exists_nat_gt (4*b*h)
  have hd : 0 < D := by exact_mod_cast (by positivity : (0:ℝ) < 4*b*h).trans hD
  let g := max g₀ ((4*b*(h*(4*K))^2)^D)
  have hg : g₀ ≤ g := le_max_left _ _
  have hgg : (4*b*(h*(4*K))^2)^D ≤ g := le_max_right _ _
  have gp := zero_lt_one.trans_le (h2.trans hg)
  obtain ⟨H,C,hH,hC,hx⟩ := hr (b*g) (by positivity)
  have cp := zero_lt_one.trans_le hC
  let V := C+4*M+M*g
  have hV : C+4*M ≤ V := le_add_of_nonneg_right (by positivity)
  have hV' : C+M*g ≤ V := by unfold V; linarith
  refine ⟨max H (b*h),V,hH.trans (le_max_left _ _),by linarith,?_⟩
  intro n hn i hi
  have hm := w.M_pos i
  have hl := w.level_pos hn
  have hR := (w.R_anti.antitone (Nat.zero_le (n-1))).trans h3
  have ht := q.tower n hn
  have hy := q.dominates n hn
  have ha := (q.pos n hn).le
  have hf := h0 n hn
  have Hpos := zero_lt_one.trans_le hH
  rcases blocks w hn hd hK with hlong|hcheap|hshort
  · have hbase : Bounds w (q.F n) 1 (C/(b*g₀)^n) H := by
      intro j x h
      have hj := w.M_pos j
      have hgp := zero_lt_one.trans_le h2
      apply (hx n hn j x h).trans
      gcongr
    apply (long_readout hn hi ha bp hp mp hH cp h2 h1 hR hK hk hlong ht hy hf hbase).trans
    gcongr
    exact le_max_left _ _
  · apply (cheap_branch hi hn bp hp mp hD.le hcheap (read_origin zero_le_one hf hy)).trans
    gcongr
    · linarith only [hV,hM,hC]
    · exact le_max_right _ _
  · apply (short_readout hn hi ha hb hh mp hH cp (h2.trans hg) (hR.trans hg)
      hK hd rfl hgg hshort ht hy hf (hx n hn)).trans
    gcongr
    exact le_max_left _ _

end Roumieu

end MixedWhitney.Linear
