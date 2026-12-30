import HingeUpper
import HingeLower

/-! Two lower affine functions give an affine part and one
truncated quadratic. A zero coefficient allows a single line. -/

noncomputable section
namespace FlagRecovery.Hinge

def packet (a b k h s : ℝ) := a*s+b+k*cut h s

def Supported (g : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∃ a b : ℝ, a ≤ 0 ∧ g t = a*t+b ∧ ∀ u, 0 ≤ u → a*u+b ≤ g u

theorem affine_max {a b c d : ℝ} (ac : a ≤ c) :
    ∃ B k h : ℝ, 0 ≤ k ∧ 0 < h ∧ ∀ u, 0 ≤ u →
      max (a*u+b) (c*u+d) = packet c B k h u := by
  rcases ac.eq_or_lt with rfl|lt
  · refine ⟨max b d,0,1,le_rfl,one_pos,?_⟩
    intro u _
    simp only [packet,zero_mul,add_zero,add_max]
  rcases le_or_gt b d with bd|bd
  · refine ⟨d,0,1,le_rfl,one_pos,?_⟩
    intro u hu
    rw [max_eq_right (add_le_add (mul_le_mul_of_nonneg_right ac hu) bd),
      packet,zero_mul,add_zero]
  refine ⟨d,c-a,(b-d)/(c-a),sub_nonneg.mpr ac,
    div_pos (sub_pos.mpr bd) (sub_pos.mpr lt),?_⟩
  intro u _
  rw [packet,cut, mul_max_of_nonneg _ _ (sub_nonneg.mpr ac),
    mul_sub,mul_div_cancel₀ _ (sub_pos.mpr lt).ne',mul_zero,add_max]
  congr 1 <;> ring

theorem two_lines {a b c d : ℝ} (ha : a ≤ 0) (hc : c ≤ 0) :
    ∃ A B k h : ℝ, A ≤ 0 ∧ 0 ≤ k ∧ 0 < h ∧
      ∀ u, 0 ≤ u → max (a*u+b) (c*u+d) = packet A B k h u := by
  rcases le_total a c with ac|ac
  · obtain ⟨B,k,h,p,q,e⟩ := affine_max (b := b) (d := d) ac
    exact ⟨_,_,k,h,hc,p,q,e⟩
  obtain ⟨B,k,h,p,q,e⟩ := affine_max (b := d) (d := b) ac
  exact ⟨_,_,k,h,ha,p,q,fun u hu => (max_comm _ _).trans (e u hu)⟩

theorem packet_under {g : ℝ → ℝ} (reg : Supported g) (x y : ℝ) :
    ∃ a b k h, a ≤ 0 ∧ 0 ≤ k ∧ 0 < h ∧
      (∀ t, 0 ≤ t → packet a b k h t ≤ g t) ∧
      g (sq x) = packet a b k h (sq x) ∧ g (sq y) = packet a b k h (sq y) := by
  obtain ⟨a,b,h₁,x₁,p⟩ := reg (sq x) (sq_nonneg _)
  obtain ⟨c,d,h₂,y₂,q⟩ := reg (sq y) (sq_nonneg _)
  obtain ⟨A,B,k,h,neg,hk,hh,e⟩ := two_lines (b := b) (d := d) h₁ h₂
  have bound : ∀ t, 0 ≤ t → packet A B k h t ≤ g t :=
    fun t ht => (e t ht).symm.le.trans (max_le (p t ht) (q t ht))
  refine ⟨A,B,k,h,neg,hk,hh,bound,le_antisymm ?_ (bound _ (sq_nonneg _)),
    le_antisymm ?_ (bound _ (sq_nonneg _))⟩
  · rw [x₁,← e (sq x) (sq_nonneg _)]
    exact le_max_left _ _
  rw [y₂,← e (sq y) (sq_nonneg _)]
  exact le_max_right _ _

def result (a b k h w s : ℝ) := a*(s+w)+b+k*value h w s

theorem packet_line {k h w : ℝ} (hk : 0 ≤ k) (hh : 0 < h) (hw : 0 ≤ w)
    (a b s : ℝ) :
    ∃ m c : ℝ, result a b k h w s = m*s+c ∧
      ∀ t, m*t+c ≤ result a b k h w t := by
  obtain ⟨u,v,e,q⟩ := support hh hw s
  refine ⟨a+k*u,a*w+b+k*v,?_,?_⟩
  · rw [result,e]; ring
  intro t
  unfold result
  linarith only [mul_le_mul_of_nonneg_left (q t) hk]

end FlagRecovery.Hinge
