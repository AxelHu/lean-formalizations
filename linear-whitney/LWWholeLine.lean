import LWComparison

/-!
Reflection, restriction by a common cutoff and summation. A one-sided estimate
suffices for a whole-line right inverse.
-/

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney.Linear

section Mirror

open scoped ContDiff

def mirror (n : ℕ) (G : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  if 0 ≤ x then G j x else (-1:ℝ)^(n+j)*G j (-x)

variable {n : ℕ} {G : ℕ → ℝ → ℝ} {x : ℝ}

lemma mirror_abs (n j : ℕ) (G : ℕ → ℝ → ℝ) (x : ℝ) :
    |mirror n G j x| = |G j (|x|)| := by
  unfold mirror
  split
  · rename_i h
    rw [abs_of_nonneg h]
  · rename_i h
    simp [abs_of_neg (lt_of_not_ge h),abs_mul]

lemma mirror_left (hz : ∀ j, G j 0 = unitJet n j) (hx : x ≤ 0) (j : ℕ) :
    mirror n G j x = (-1:ℝ)^(n+j)*G j (-x) := by
  rw [mirror]
  split
  · rename_i hx'
    obtain rfl := hx.antisymm hx'
    rw [neg_zero,hz,unitJet]
    split
    · rename_i hj
      subst j
      rw [(show Even (n+n) from ⟨n,rfl⟩).neg_one_pow,one_mul]
    rw [mul_zero]
  rfl

lemma mirror_right (n : ℕ) (G : ℕ → ℝ → ℝ) (hx : 0 ≤ x) (j : ℕ) :
    mirror n G j x = G j x := if_pos hx

theorem mirror_deriv (ht : Tower G 1) (hz : ∀ j, G j 0 = unitJet n j)
    (hx : |x| < 1) (j : ℕ) :
    HasDerivAt (mirror n G j) (mirror n G (j+1) x) x := by
  have hr (h : 0 ≤ x) : HasDerivWithinAt (mirror n G j)
      (mirror n G (j+1) x) (Ici 0) x := by
    rw [mirror_right n G h]
    apply (ht j x ⟨h,(abs_lt.mp hx).2.le⟩).hasDerivWithinAt.congr
    · exact fun _ hy => mirror_right n G hy j
    exact mirror_right n G h j
  have hl (h : x ≤ 0) : HasDerivWithinAt (mirror n G j)
      (mirror n G (j+1) x) (Iic 0) x := by
    have hd := ht j (-x) ⟨neg_nonneg.mpr h,by linarith only [(abs_lt.mp hx).1]⟩
    have hmul : HasDerivAt (fun t => (-1:ℝ)^(n+j)*G j (-t))
        (mirror n G (j+1) x) x := by
      convert ((hd.comp x (hasDerivAt_id' x).neg).const_mul ((-1:ℝ)^(n+j))) using 1
      rw [mirror_left hz h,← Nat.add_assoc,pow_succ]
      ring
    exact hmul.hasDerivWithinAt.congr (fun y hy => mirror_left hz hy j) (mirror_left hz h j)
  rcases lt_trichotomy x 0 with h|h|h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · subst x
    have hh := (hl le_rfl).union (hr le_rfl)
    rwa [Set.Iic_union_Ici,hasDerivWithinAt_univ] at hh
  exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

end Mirror

section Local

open scoped ContDiff

variable {U : Set ℝ} {G : ℕ → ℝ → ℝ}

theorem local_rows (ho : IsOpen U) (hg : ∀ j, ∀ x ∈ U, HasDerivAt (G j) (G (j+1) x) x) :
    ContDiffOn ℝ ∞ (G 0) U ∧ ∀ j, EqOn (iteratedDeriv j (G 0)) (G j) U := by
  have he (j : ℕ) : EqOn (iteratedDeriv j (G 0)) (G j) U := by
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      have h : iteratedDeriv j (G 0) =ᶠ[𝓝 x] G j :=
        eventually_of_mem (ho.mem_nhds hx) fun _ hy => ih hy
      rw [iteratedDeriv_succ,h.deriv_eq,(hg j x hx).deriv]
  refine ⟨?_,he⟩
  have hd (j : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin j (G 0) U) U := by
    have hg' : DifferentiableOn ℝ (G j) U :=
      fun x hx => (hg j x hx).differentiableAt.differentiableWithinAt
    exact hg'.congr ((iteratedDerivWithin_of_isOpen ho).trans (he j))
  exact (contDiffOn_iff_continuousOn_differentiableOn_deriv ho.uniqueDiffOn).mpr
    ⟨fun j _ => (hd j).continuousOn,fun j _ => hd j⟩

theorem mul_weight (v : Weight) (j k : ℕ) : v.M j * v.M k ≤ v.M (j+k) := by
  unfold Weight.M
  rw [prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (v.M_pos j).le
  exact prod_le_prod (fun i _ => (v.positive i).le)
    fun i _ => v.mono (Nat.le_add_left i j)

theorem product_bound {v : Weight} {g f : ℝ → ℝ} {x b h B H : ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (hf : ContDiffAt ℝ ∞ f x)
    (hb : 0 < b) (hh : 0 < h) (hB : 0 < B) (hH : 0 < H)
    (hu : ∀ i, |iteratedDeriv i g x| ≤ B*b^i*v.M i)
    (hv : ∀ i, |iteratedDeriv i f x| ≤ H*h^i*v.M i) (j : ℕ) :
    |iteratedDeriv j (g*f) x| ≤ B*H*(b+h)^j*v.M j := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)
  rw [iteratedDeriv_mul (hg.of_le hj) (hf.of_le hj)]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [add_pow,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have he := mul_weight v i (j-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at he
  have hy := v.M_pos i
  rw [abs_mul,abs_mul,Nat.abs_cast]
  calc
    _ ≤ (j.choose i:ℝ)*(B*b^i*v.M i)*(H*h^(j-i)*v.M (j-i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg _))
        (hv _) (abs_nonneg _) (by positivity)
    _ = B*H*(b^i*h^(j-i)*(j.choose i:ℝ))*(v.M i*v.M (j-i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end Local

section Collar

open scoped ContDiff

structure Collar (m : ℕ → Weight) where
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  plateau : χ =ᶠ[𝓝 0] fun _ => 1
  outside : ∀ x, 1/2 ≤ |x| → χ x = 0
  bound : ∀ k b, 0 < b → ∃ C, 0 < C ∧ LineBound (m k) χ b C

theorem collar (m : ℕ → Weight) : Nonempty (Collar m) := by
  obtain ⟨l,hl⟩ := padding m
  obtain ⟨χ,hχ⟩ := Box.make (r := 1/2) (D := 2) (by norm_num) (by norm_num)
    hl.pos hl.sum (by norm_num;exact hl.cost)
  refine ⟨χ,hχ.smooth,?_,hχ.outside,?_⟩
  · have h : {x : ℝ | |x| < 1/2/4} ∈ 𝓝 0 :=
      (isOpen_lt continuous_id.abs continuous_const).mem_nhds
        (show |(0:ℝ)| < 1/2/4 by norm_num)
    exact eventually_of_mem h fun x hx => hχ.plateau x (le_of_lt hx)
  · intro k b hb
    have he : 0 < b/32 := by positivity
    obtain ⟨A,hA,ha⟩ := eventual_price hl.pos he (hl.small k _ he) 0
    refine ⟨A,zero_lt_one.trans_le hA,?_⟩
    intro j x
    have hv : price (m k) 0 j = (m k).M j :=
      prod_congr rfl (fun i _ => max_eq_left ((m k).positive i).le)
    apply (hχ.cost j x).trans
    apply (mul_le_mul_of_nonneg_left (ha j) (by positivity : 0 ≤ (16*2:ℝ)^j)).trans_eq
    rw [hv, ← mul_assoc, mul_left_comm _ A,← mul_pow,
      show 16*2*(b/32) = b by ring]

namespace Collar
variable {m : ℕ → Weight} (c : Collar m)

lemma vanishing {x : ℝ} (hx : 1 ≤ |x|) (f : ℝ → ℝ) :
    f*c.χ =ᶠ[𝓝 x] fun _ => 0 := by
  have h : {y : ℝ | 1/2 < |y|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_id.abs).mem_nhds
      (show 1/2 < |x| by linarith)
  filter_upwards [h] with y hy
  rw [Pi.mul_apply,c.outside y (le_of_lt hy),mul_zero]

end Collar

end Collar

section Recovered

open scoped ContDiff

namespace Response
variable {m : ℕ → Weight} (T : Response m)

def row (n : ℕ) := mirror n (T.T (unitJet n))

theorem local_column (n : ℕ) :
    ContDiffOn ℝ ∞ (T.row n 0) {x | |x| < 1} ∧
    ∀ j, EqOn (iteratedDeriv j (T.row n 0)) (T.row n j) {x | |x| < 1} :=
  local_rows (isOpen_lt continuous_id.abs continuous_const)
    (fun j _ hx => mirror_deriv (T.unit n).1 (T.unit n).2 hx j)

lemma at_column (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    ContDiffAt ℝ ∞ (T.row n 0) x :=
  (T.local_column n).1.contDiffAt ((isOpen_lt continuous_id.abs continuous_const).mem_nhds hx)

variable (c : Collar m)

theorem full_cardinal (n : ℕ) : Cardinal n (T.row n 0 * c.χ) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge |x| 1 with hx|hx
    · exact (T.at_column n hx).mul c.smooth.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (c.vanishing hx _)
  · have h : T.row n 0 * c.χ =ᶠ[𝓝 0] T.row n 0 := by
      filter_upwards [c.plateau] with y hy
      rw [Pi.mul_apply,hy,mul_one]
    intro j
    have hz : (0:ℝ) ∈ {x : ℝ | |x| < 1} := by simp
    rw [h.iteratedDeriv_eq j,(T.local_column n).2 j hz,row,mirror_right n _ le_rfl,
      (T.unit n).2]
    rfl

def recovered : Columns := ⟨fun n => T.row n 0 * c.χ,T.full_cardinal c⟩

theorem recover_bound {n k : ℕ} {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B)
    (ht : Bounds (m k) (T.T (unitJet n)) 1 A a)
    (hc : LineBound (m k) c.χ b B) :
    LineBound (m k) ((T.recovered c).f n) (a+b) (A*B) := by
  intro j x
  change |iteratedDeriv j (T.row n 0 * c.χ) x| ≤ _
  rcases lt_or_ge |x| 1 with hx|hx
  · have hu (i : ℕ) : |iteratedDeriv i (T.row n 0) x| ≤ A*a^i*(m k).M i := by
      rw [(T.local_column n).2 i hx,row,mirror_abs]
      exact ht i _ ⟨abs_nonneg _,hx.le⟩
    exact product_bound (T.at_column n hx) c.smooth.contDiffAt ha hb hA hB hu
      (fun i => hc i x) j
  rw [(c.vanishing hx _).iteratedDeriv_eq j,iteratedDeriv_const,ite_self,abs_zero]
  have hm := (m k).M_pos j
  positivity

end Response

end Recovered

section Transfer

variable {m : ℕ → Weight} {T : Response m} {w v : Weight} {K b a : ℝ} {k : ℕ}

/-- A single estimate combined with the extremal coefficient inequality
recovers the entire column family on the whole line. -/
theorem Channel.recover (h : Channel T v (m k) b a) (c : Collar m)
    (hw : Gain w v K) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧
      (T.recovered c).estimate w.M (m k) (K*overhead/b) C (a+d) := by
  obtain ⟨B,hB,hχ⟩ := c.bound k d hd
  refine ⟨h.B*B,mul_pos h.Bpos hB,?_⟩
  intro n j x
  have hh := h.Bpos
  have hb := h.bpos
  have hp := overhead_pos
  have hl := v.L_pos n
  have hn := w.M_pos n
  have ha := h.apos
  have hm := (m k).M_pos j
  let A := h.B/((b/overhead)^n*v.L n)
  have hA : 0 < A := by unfold A; positivity
  have ht : Bounds (m k) (T.T (unitJet n)) 1 A a := by
    intro i t hx
    exact (h.column n i t hx).trans_eq (by unfold A; ring)
  have hg := T.recover_bound c ha hd hA hB ht hχ j x
  apply (mul_le_mul_of_nonneg_left hg hn.le).trans
  apply (mul_le_mul_of_nonneg_right (hw.2 n)
    (by positivity : 0 ≤ A*B*(a+d)^j*(m k).M j)).trans_eq
  unfold A
  rw [div_pow (K*overhead), mul_pow K overhead, div_pow b overhead]
  field_simp

theorem Columns.step {f : Columns} {P : ℕ → ℝ} {C L h : ℝ}
    (hs : f.estimate P w b C h) (hb : 0 < b) (hc : 0 < C) (hh : 0 < h)
    (hL : 0 < L) (he : L*b = 1/2) :
    Step P w f.operator L (2*C) h := by
  intro q F hF hq
  have hf : f.Fit P q w L F b C h := ⟨hq,hs,hL,hF,hb,hc,hh,he⟩
  rw [show 2*C*F = 2*F*C by ring]
  exact hf.member

def MatrixR (m : ℕ → Weight) : Prop :=
  ∃ (S : Submodule ℝ (ℕ → ℝ)) (E : S →ₗ[ℝ] (ℝ → ℝ)),
    ∀ i L, 0 < L → ∃ k h C, 0 < h ∧ 0 < C ∧ Step (m i).M (m k) E L C h

def MatrixB (m : ℕ → Weight) : Prop :=
  ∃ (S : Submodule ℝ (ℕ → ℝ)) (E : S →ₗ[ℝ] (ℝ → ℝ)),
    ∀ k h, 0 < h → ∃ i L C, 0 < L ∧ 0 < C ∧ Step (m i).M (m k) E L C h

end Transfer

section Matrix

variable {m : ℕ → Weight} {T : Response m}

/-- Estimates on jets already attained by core test functions, even if
the output is only known on the half interval, force a right inverse on
all matrix jets. Roumieu version. -/
theorem Response.forward.operator (ht : T.forward) (hm : Increasing m) :
    MatrixR m := by
  obtain ⟨c⟩ := collar m
  refine ⟨(T.recovered c).domain,(T.recovered c).operator,?_⟩
  intro i L hL
  obtain ⟨j,K,_,hK⟩ := ht.gain hm i
  have hk := zero_lt_one.trans_le hK.1
  have hd := overhead_pos
  let b := 2*L*K*overhead
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,a,⟨h⟩⟩ := ht j b hb
  have ha := h.apos
  obtain ⟨C,hC,hc⟩ := h.recover c hK zero_lt_one
  exact ⟨k,a+1,2*C,by positivity,by positivity,
    Columns.step hc (by positivity) hC (by positivity) hL (by unfold b; field_simp)⟩

/-- Beurling version. The output scale is fixed first. -/
theorem Response.backward.operator (ht : T.backward) (hm : Decreasing m) :
    MatrixB m := by
  obtain ⟨c⟩ := collar m
  refine ⟨(T.recovered c).domain,(T.recovered c).operator,?_⟩
  intro k a ha
  have ha' : 0 < a/2 := by positivity
  obtain ⟨j,b,⟨h⟩⟩ := ht k (a/2) ha'
  obtain ⟨i,K,_,hK⟩ := ht.gain hm j
  have hk := zero_lt_one.trans_le hK.1
  have hb := h.bpos
  have hd := overhead_pos
  obtain ⟨C,hC,hc⟩ := h.recover c hK ha'
  rw [add_halves] at hc
  exact ⟨i,b/(2*K*overhead),2*C,by positivity,by positivity,
    Columns.step hc (by positivity) hC ha (by positivity) (by field_simp)⟩

end Matrix

end MixedWhitney.Linear
