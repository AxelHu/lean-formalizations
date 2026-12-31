import RowPerturbation

/-! ### OrderTotals -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! Geometric mass and boundary loss for the finite slice argument.
Here the mixed differences are expressed in units of 10^(-12). -/

def lscale (j : ℕ) := 10^12*lower j
def uscale (j : ℕ) := 10^12*upper j

def mass (x y d : ℝ) :=
  (1-x)⁻¹+(1-y)⁻¹+d*(r/(1-r)^2)

def tail (x y d : ℝ) :=
  x/(1-x)^2+y/(1-y)^2+d*(r*(1+r)/(1-r)^3)

lemma mass_sum {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1) (d : ℝ) :
    HasSum (wave x y d) (mass x y d) := by
  have hh := ((hasSum_geometric_of_lt_one hx hx').add
    (hasSum_geometric_of_lt_one hy hy')).add
    ((first (x := r) (by norm_num [r]) (by norm_num [r])).mul_left d)
  exact hh.congr_fun (fun j => by dsimp [wave]; ring)

lemma tail_sum {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1) (d : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)*wave x y d j) (tail x y d) := by
  have hh := ((first hx hx').add (first hy hy')).add
    ((second (x := r) (by norm_num [r]) (by norm_num [r])).mul_left d)
  exact hh.congr_fun (fun j => by dsimp [wave]; ring)

def lm := 10^12*(24.994/M^2)*mass (k*a) (k*b) 0
def um := 10^12*(25.006/M^2)*mass a b (20/(M*r))
def ub := um + 10^12*(25.006/M^2)*tail a b (20/(M*r))

lemma lower_mass : HasSum lscale lm := by
  have hh := (mass_sum (x := k*a) (y := k*b) (by norm_num [k,M,a]) (by norm_num [k,M,a])
    (by norm_num [k,M,b]) (by norm_num [k,M,b]) 0).mul_left (10^12*(24.994/M^2))
  exact hh.congr_fun (fun _ => (mul_assoc _ _ _).symm)

lemma upper_mass : HasSum uscale um := by
  have hh := (mass_sum (x := a) (y := b) (by norm_num [a]) (by norm_num [a])
    (by norm_num [b]) (by norm_num [b]) (20/(M*r))).mul_left (10^12*(25.006/M^2))
  exact hh.congr_fun (fun _ => (mul_assoc _ _ _).symm)

theorem error_mass : HasSum (fun j => uscale j-lscale j) (um-lm) :=
  upper_mass.sub lower_mass

theorem upper_boundary : HasSum (fun j : ℕ => ((j:ℝ)+1)*uscale j) ub := by
  have hh := (tail_sum (x := a) (y := b) (by norm_num [a]) (by norm_num [a])
    (by norm_num [b]) (by norm_num [b]) (20/(M*r))).mul_left (10^12*(25.006/M^2))
  exact (upper_mass.add hh).congr_fun fun j => by dsimp [uscale,upper]; ring

theorem scaled_squares :
    HasSum (fun j => lscale j ^ 2) ((10^12)^2*lo) ∧
    HasSum (fun j => uscale j ^ 2) ((10^12)^2*hi) :=
  ⟨(lower_total.mul_left (((10:ℝ)^12)^2)).congr_fun (fun _ => mul_pow _ _ _),
    (upper_total.mul_left (((10:ℝ)^12)^2)).congr_fun (fun _ => mul_pow _ _ _)⟩

theorem totals :
    6714.55 ≤ (10^12)^2*lo ∧ (10^12)^2*hi ≤ 6721.52 ∧
    um ≤ 248 ∧ ub ≤ 1280 ∧ 2*(um-lm) ≤ 0.29 := by
  norm_num [lo,hi,lm,um,ub,mass,tail,total,M,k,r,a,b]

lemma wave_range (j : ℕ) :
    0 ≤ lscale j ∧ lscale j ≤ 51 := by
  have ha := pow_le_one₀ (by norm_num [k,M,a] : 0 ≤ k*a) (by norm_num [k,M,a]) (n := j)
  have hb := pow_le_one₀ (by norm_num [k,M,b] : 0 ≤ k*b) (by norm_num [k,M,b]) (n := j)
  refine ⟨mul_nonneg (by norm_num) (lower_nn _),?_⟩
  unfold lscale lower wave M
  linarith

end PermutationGap
end

/-! ### OrderFinite -/

noncomputable section

open scoped Classical BigOperators

namespace PermutationGap

/-! The population correction on a binary slice. The variable h is 1/n,
and x is the exact number of selected positions divided by n. -/

def factor (x h : ℝ) :=
  x*(x-h)*(1-x)*(1-x-h) / ((1-h)*(1-2*h)*(1-3*h))

lemma factor_range {x h : ℝ} (hx : 0.207647 ≤ x) (hx' : x ≤ 0.207650)
    (hh : 0 ≤ h) (hh' : h ≤ 0.000001) :
    0.0270696 ≤ factor x h ∧ factor x h ≤ 0.027071 := by
  have hn : 0 < 1-3*h := by linarith
  have ho : 0 < 1-2*h := by linarith
  have hp : 0 < 1-h := by linarith
  have hd := mul_pos (mul_pos hp ho) hn
  have hd1 : (0.999999:ℝ)*0.999998*0.999997 ≤ (1-h)*(1-2*h)*(1-3*h) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) hp.le)
      (by linarith) (by norm_num) (mul_nonneg hp.le ho.le)
  have hd2 : (1-h)*(1-2*h)*(1-3*h) ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg hp.le ho.le) (by linarith)).trans
      ((mul_le_of_le_one_right hp.le (by linarith)).trans (by linarith))
  have ha : 0 ≤ x := by linarith
  have hb : 0 ≤ x-h := by linarith
  have hc : 0 ≤ 1-x := by linarith
  have he : 0 ≤ 1-x-h := by linarith
  have hl : 0.207647*0.207646*0.792350*0.792349 ≤ x*(x-h)*(1-x)*(1-x-h) :=
    mul_le_mul (mul_le_mul (mul_le_mul hx (by linarith) (by norm_num) ha)
      (by linarith) (by norm_num) (mul_nonneg ha hb))
      (by linarith) (by norm_num) (mul_nonneg (mul_nonneg ha hb) hc)
  have hu : x*(x-h)*(1-x)*(1-x-h) ≤ 0.207650*0.207650*0.792353*0.792353 :=
    mul_le_mul (mul_le_mul (mul_le_mul hx' (by linarith) hb (by norm_num))
      (by linarith) hc (by norm_num)) (by linarith) he (by norm_num)
  unfold factor
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith

theorem finite_interval {x h v Aₗ Aᵤ : ℝ}
    (hx : 0.207647 ≤ x) (hx' : x ≤ 0.207650) (hh : 0 ≤ h) (hh' : h ≤ 0.000001)
    (hl : (10^12)^2*lo-312000*h ≤ Aₗ) (hu : Aᵤ ≤ (10^12)^2*hi)
    (hlo : factor x h * Aₗ - 10*h ≤ v)
    (hhi : v ≤ factor x h * Aᵤ + 10*h + 2*(5000*h+x*0.29^2/4)) :
    181.75 < v ∧ v < 181.98 := by
  obtain ⟨ha,hb⟩ := factor_range hx hx' hh hh'
  have hn : 0 ≤ factor x h := by linarith
  have hs : 6714.55-0.312 ≤ Aₗ := by linarith [totals.1]
  have ht : Aᵤ ≤ 6721.52 := hu.trans totals.2.1
  have h1 := mul_le_mul ha hs (by norm_num) hn
  have h2 := mul_le_mul_of_nonneg_left ht hn
  constructor <;> linarith

end PermutationGap
end
