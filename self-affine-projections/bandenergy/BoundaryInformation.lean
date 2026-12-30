import LabelledCells
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! ### BandEntropy -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Repair the product law by restoring the exact boundary marginal. -/

def klTerm (p q : ℝ) : ℝ := p * (Real.log p - Real.log q)

variable {Ω D : Type*} [Fintype Ω]

def rel (p q : Ω → ℝ) : ℝ := ∑ i, klTerm (p i) (q i)

lemma loss_kl {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    loss p q ≤ klTerm p q + q - p := by
  rcases hp.eq_or_lt with hz | h
  · rw [expand hp hq, ← hz]
    simp [klTerm]
  have k := hs h
  have ap := Real.sqrt_pos.mpr h
  have aq := Real.sqrt_pos.mpr k
  have hl := Real.log_le_sub_one_of_pos (div_pos aq ap)
  rw [Real.log_div aq.ne' ap.ne', Real.log_sqrt hq, Real.log_sqrt hp,
    le_sub_iff_add_le, le_div_iff₀ ap] at hl
  have ht := mul_le_mul_of_nonneg_right hl ap.le
  rw [mul_assoc, ← pow_two, Real.sq_sqrt hp] at ht
  rw [expand hp hq]
  unfold klTerm
  linarith only [ht]

lemma loss_rel {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (ht : ∑ i, p i = ∑ i, q i) :
    distance p q ≤ rel p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => loss_kl (hp i) (hq i) (hs i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ht, add_sub_cancel_right] at h
  exact h

lemma basket_le {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Ω → D) (i : Ω) :
    p i ≤ basket p b (b i) := by
  unfold basket
  have h := Finset.single_le_sum (f := fun ω => if b ω = b i then p ω else 0)
    (fun ω _ => by
      change 0 ≤ (if b ω = b i then p ω else 0)
      split
      · exact hp ω
      · exact le_rfl) (Finset.mem_univ i)
  simpa using h

lemma support_basket {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (b : Ω → D) (x : D) :
    0 < basket p b x → 0 < basket q b x := by
  intro h
  by_contra! h'
  apply h.not_ge
  refine Finset.sum_nonpos fun i _ => ?_
  by_cases he : b i = x
  · have hz : p i = 0 := by
      by_contra hn
      have hq' := (hs i ((hp i).lt_of_ne (Ne.symm hn))).trans_le (basket_le hq b i)
      rw [he] at hq'
      exact hq'.not_ge h'
    simp [he, hz]
  · simp [he]

def repair (p q : Ω → ℝ) (b : Ω → D) (i : Ω) : ℝ :=
  q i * (basket p b (b i) / basket q b (b i))

lemma repair_pos {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (b : Ω → D) (i : Ω) : 0 ≤ repair p q b i :=
  mul_nonneg (hq i) (div_nonneg (basket_pos hp _ _) (basket_pos hq _ _))

lemma repair_support {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (b : Ω → D) (i : Ω) :
    0 < p i → 0 < repair p q b i := by
  intro h
  exact mul_pos (hs i h) (div_pos (h.trans_le (basket_le hp b i))
    ((hs i h).trans_le (basket_le hq b i)))

theorem repair_marginal {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (b : Ω → D) (x : D) :
    basket (repair p q b) b x = basket p b x := by
  calc
    _ = basket q b x * (basket p b x / basket q b x) := by
      unfold basket
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : b i = x <;> simp [repair, basket, he]
    _ = _ := by
      rcases (basket_pos hp b x).eq_or_lt with h | h
      · rw [← h, zero_div, mul_zero]
      exact mul_div_cancel₀ _ (support_basket hp hq hs b x h).ne'

variable [Fintype D]

lemma basket_average (p : Ω → ℝ) (b : Ω → D) (f : D → ℝ) :
    (∑ i, p i * f (b i)) = ∑ x, basket p b x * f x := by
  unfold basket
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [ite_mul]

theorem repair_drop {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (b : Ω → D) :
    rel p (repair p q b) = rel p q - rel (basket p b) (basket q b) := by
  unfold rel klTerm
  rw [← basket_average p b (fun x => Real.log (basket p b x) - Real.log (basket q b x)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with h | h
  · rw [← h]; ring
  have k := hs i h
  unfold repair
  have ap := h.trans_le (basket_le hp b i)
  have aq := k.trans_le (basket_le hq b i)
  rw [Real.log_mul k.ne' (div_pos ap aq).ne', Real.log_div ap.ne' aq.ne']
  ring

theorem repair_bound {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) (b : Ω → D) :
    distance p (repair p q b) ≤ rel p q - rel (basket p b) (basket q b) := by
  rw [← repair_drop hp hq hs b]
  apply loss_rel hp (repair_pos hp hq b) (repair_support hp hq hs b)
  rw [← basket_total p b, ← basket_total (repair p q b) b]
  exact Finset.sum_congr rfl fun x _ => (repair_marginal hp hq hs b x).symm

end BandEnergy
end

/-! ### BandBoundary -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Independent halves and the mutual information of the retained boundary. -/

variable {A B X Y : Type*} [Fintype A] [Fintype B]

def independent (p : A × B → ℝ) (x : A × B) : ℝ :=
  basket p Prod.fst x.1 * basket p Prod.snd x.2

def info (p : A × B → ℝ) : ℝ := rel p (independent p)

lemma independent_pos {p : A × B → ℝ} (hp : ∀ i, 0 ≤ p i) (i : A × B) :
    0 ≤ independent p i :=
  mul_nonneg (basket_pos hp _ _) (basket_pos hp _ _)

lemma independent_support {p : A × B → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i : A × B) (hi : 0 < p i) : 0 < independent p i :=
  mul_pos (hi.trans_le (basket_le hp Prod.fst i)) (hi.trans_le (basket_le hp Prod.snd i))

lemma basket_comp {Ω D E : Type*} [Fintype Ω] [Fintype D]
    (p : Ω → ℝ) (b : Ω → D) (c : D → E) (y : E) :
    basket (basket p b) c y = basket p (c ∘ b) y := by
  unfold basket
  have aux (x : D) : (if c x = y then
      ∑ i, (if b i = x then p i else 0) else 0) =
      ∑ i, if c x = y then (if b i = x then p i else 0) else 0 := by
    by_cases h : c x = y <;> simp [h]
  simp_rw [aux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

variable [Fintype X] [Fintype Y]

theorem separate (p : A × B → ℝ) (a : A → X) (b : B → Y) :
    basket (independent p) (Prod.map a b) =
      independent (basket p (Prod.map a b)) := by
  funext z
  let l := basket p Prod.fst
  let r := basket p Prod.snd
  have left :
      basket (basket p (Prod.map a b)) Prod.fst z.1 = basket l a z.1 := by
    unfold l
    rw [basket_comp, basket_comp]
    rfl
  have right :
      basket (basket p (Prod.map a b)) Prod.snd z.2 = basket r b z.2 := by
    unfold r
    rw [basket_comp, basket_comp]
    rfl
  change _ = basket (basket p (Prod.map a b)) Prod.fst z.1 *
    basket (basket p (Prod.map a b)) Prod.snd z.2
  rw [left, right]
  unfold basket
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨x,y⟩ := z
  by_cases hi : a i = x <;> by_cases hj : b j = y <;>
    simp [hi, hj, independent, l, r]

theorem boundary_drop {p : A × B → ℝ} (hp : ∀ i, 0 ≤ p i) (a : A → X) (b : B → Y) :
    rel p (repair p (independent p) (Prod.map a b)) =
    info p - info (basket p (Prod.map a b)) := by
  rw [repair_drop hp (independent_pos hp) (independent_support hp), separate]
  rfl

theorem boundary_estimate {p : A × B → ℝ} (hp : ∀ i, 0 ≤ p i) (a : A → X) (b : B → Y) :
    distance p (repair p (independent p) (Prod.map a b)) ≤
    info p - info (basket p (Prod.map a b)) := by
  have h := repair_bound hp (independent_pos hp) (independent_support hp) (Prod.map a b)
  rw [separate] at h
  exact h

end BandEnergy
end

/-! ### BandMatch -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! Relating a labelled observation of a true path to that of a representative word. -/

variable {Ω D A : Type*} [Fintype Ω]

lemma keep_distance (p q : Ω → ℝ) (e : Ω → Prop) :
    distance (keep p e) (keep q e) ≤ distance p q := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : e i
  · simpa [h, keep, loss] using loss_nonneg (p i) (q i)
  · simp [keep, h]

lemma distance_chain (p q r s : Ω → ℝ) :
    distance p s ≤ 3 * (distance p q + distance q r + distance r s) := by
  unfold distance
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold loss
  linarith only [sq_nonneg (Real.sqrt (p i) + Real.sqrt (r i) - 2 * Real.sqrt (q i)),
    sq_nonneg (Real.sqrt (q i) + Real.sqrt (s i) - 2 * Real.sqrt (r i)),
    sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i) - Real.sqrt (r i) + Real.sqrt (s i))]

lemma l1_majorant {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    distance p q ≤ ∑ i, |p i - q i| := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expand (hp i) (hq i)]
  rcases le_total (p i) (q i) with h | h
  · have h' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (p i))
    rw [← pow_two, Real.sq_sqrt (hp i)] at h'
    linarith only [h', neg_le_abs (p i - q i)]
  · have h' := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (q i))
    rw [← pow_two, Real.sq_sqrt (hq i)] at h'
    linarith only [h', le_abs_self (p i - q i)]

variable [Fintype D]
lemma mismatch {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (f g : Ω → D) :
    distance (basket p f) (basket p g) ≤ 2 * avg p (mark fun ω => f ω ≠ g ω) := by
  apply (l1_majorant (basket_pos hp f) (basket_pos hp g)).trans
  calc
    _ ≤ ∑ i, ∑ ω, |(if f ω = i then p ω else 0) - (if g ω = i then p ω else 0)| := by
      unfold basket
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      unfold avg
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : f ω = g ω
      · simp [h, mark]
      · have he (i : D) : |(if f ω = i then p ω else 0) - (if g ω = i then p ω else 0)| =
            (if f ω = i then p ω else 0) + (if g ω = i then p ω else 0) := by
          by_cases h1 : f ω = i
          · have h2 : g ω ≠ i := fun h2 => h (h1.trans h2.symm)
            simp [h1, h2, abs_of_nonneg (hp ω)]
          · by_cases h2 : g ω = i <;> simp [h1, h2, abs_of_nonneg (hp ω)]
        simp only [he, Finset.sum_add_distrib]
        simp [h, mark, two_mul]

lemma keep_commutes (p : Ω → ℝ) (b : Ω → A) (e : A → Prop) :
    basket (keep p (e ∘ b)) b = keep (basket p b) e := by
  funext x
  by_cases hx : e x
  · unfold basket
    rw [show keep (fun x => ∑ i, if b i = x then p i else 0) e x = 0 by simp [keep, hx]]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases he : b i = x <;> simp [keep, hx, he]
  · have hu : keep (basket p b) e x = basket p b x := by simp [keep, hx]
    rw [hu]
    exact Finset.sum_congr rfl fun i _ => by by_cases he : b i = x <;> simp [keep, hx, he]

end BandEnergy
end

/-! ### BandWord -/

noncomputable section

open scoped Classical BigOperators

namespace BandEnergy

/-! From the information in the boundary to one comparison of labelled children. -/

variable {Ω A B L R D : Type*} [Fintype Ω] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype D]

def joined (p : A × B → ℝ) (a : A → L) (b : B → R) : A × B → ℝ :=
  repair p (independent p) (Prod.map a b)

def representative (w : Ω → ℝ) (W : Ω → A × B) (a : A → L) (b : B → R)
    (e : A × B → Prop) (g : A × B → D) : D → ℝ :=
  basket (keep (joined (basket w W) a b) e) g

/-- The comparison applies before conditioning on good words. In particular the
mass of the entire bad set is not charged here. -/
theorem word_comparison {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (W : Ω → A × B) (a : A → L) (b : B → R) (e : A × B → Prop)
    (f : Ω → D) (g : A × B → D) {t : D → ℝ} (ht : ∀ i, 0 ≤ t i) :
    distance (basket (keep w (e ∘ W)) f) t ≤
    3 * (2 * avg w (mark fun ω => f ω ≠ g (W ω)) +
      (info (basket w W) - info (basket (basket w W) (Prod.map a b))) +
      ∑ i, |representative w W a b e g i - t i|) := by
  let q := keep w (e ∘ W)
  let r := representative w W a b e g
  have hq : ∀ i, 0 ≤ q i := keep_pos hw _
  have hw' := basket_pos hw W
  have hi := independent_pos hw'
  have hr : ∀ i, 0 ≤ r i :=
    basket_pos (keep_pos (repair_pos hw' hi (Prod.map a b)) e) g
  have h1 : distance (basket q f) (basket q (g ∘ W)) ≤
      2 * avg w (mark fun ω => f ω ≠ g (W ω)) := by
    apply (mismatch hq f (g ∘ W)).trans
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_right (keep_le hw _ _) (mark_pos _ _)
  have h2 : distance (basket q (g ∘ W)) r ≤
      info (basket w W) - info (basket (basket w W) (Prod.map a b)) := by
    have eq : basket q (g ∘ W) = basket (keep (basket w W) e) g := by
      funext x
      rw [← basket_comp, show basket q W = keep (basket w W) e from keep_commutes w W e]
    rw [eq]
    have hk := keep_pos (repair_pos hw' hi (Prod.map a b)) e
    exact (contraction (keep_pos hw' e) hk g).trans
      ((keep_distance _ _ _).trans (boundary_estimate hw' a b))
  exact (distance_chain _ (basket q (g ∘ W)) r _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) (l1_majorant hr ht)) (by norm_num))

end BandEnergy
end
