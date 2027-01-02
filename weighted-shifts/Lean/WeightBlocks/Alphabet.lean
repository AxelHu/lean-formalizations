module
public import WeightBlocks.Support

/-!
# Finite families of tests and the supporting hyperplane
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
open scoped Classical

variable {F : Type*} [Fintype F] {p a : F → ℝ} {V : Set (F → ℝ)} {h g : ℝ}

structure Family (p : F → ℝ) (V : Set (F → ℝ)) : Prop where
  positive : ∀ x, 0 < p x
  total : ∑ x, p x = 1
  fin : V.Finite
  unit : V ⊆ Set.Icc (0:F→ℝ) 1
  singles : ∀ x, atom x ∈ V
  high : ∀ b ∈ convexHull ℝ V, (∀ x, 0 < b x) → 1 ≤ -scoreLog p b

theorem Family.seed (f : Family p V) : p ∈ convexHull ℝ V := by
  have hh := (convex_convexHull ℝ V).sum_mem (t:=univ)
    (fun i _ => (f.positive i).le) f.total
    (fun i _ => subset_convexHull ℝ V (f.singles i))
  have he : ∑ i, p i • atom i = p := by
    funext z
    rw [Finset.sum_apply]
    simp [atom]
  rwa [he] at hh

structure Optimum (p : F → ℝ) (V : Set (F → ℝ)) (h : ℝ) : Prop where
  attained : ∃ b ∈ convexHull ℝ V, (∀ x, 0 < b x) ∧ -scoreLog p b = h
  least : ∀ v ∈ convexHull ℝ V, (∀ x, 0 < v x) → h ≤ -scoreLog p v

theorem Family.prices (f : Family p V) :
    ∃ a h g, Price p a h g ∧ Optimum p V h ∧ ∀ v ∈ V, Test p a v := by
  obtain ⟨b,hb,hb₀,ho⟩ :=
    maximize f.positive f.fin f.unit ⟨p,f.seed,f.positive⟩
  have hbp (z : F) := (hb₀ z).1
  let a (z : F) := -log (b z)
  let Z := ∑ z, p z * exp (a z)
  have hZ : 0 < Z := by
    have hh : 1 ≤ Z := by
      rw [← f.total]
      exact sum_le_sum fun z _ => le_mul_of_one_le_right (f.positive z).le
        (one_le_exp_iff.mpr (neg_nonneg.mpr (log_nonpos (hbp z).le (hb₀ z).2)))
    linarith
  refine ⟨a,-scoreLog p b,log Z,?_,?_,?_⟩
  · refine ⟨fun x => (f.positive x).le,f.total,?_,f.high b hb hbp,?_,(exp_log hZ).symm⟩
    · exact fun z => neg_nonneg.mpr (log_nonpos (hbp z).le (hb₀ z).2)
    · simp only [a,mul_neg,sum_neg_distrib,scoreLog]
  · exact ⟨⟨b,hb,hbp,rfl⟩,fun v hv hv₀ => neg_le_neg (ho v hv hv₀)⟩
  · intro v hv
    have hv₀ (z : F) : 0 ≤ v z := (f.unit hv).1 z
    have hs : ∀ t ∈ Set.Ioo (0:ℝ) 1,
        scoreLog p ((1-t) • b + t • v) ≤ scoreLog p b := by
      intro t ht
      apply ho
      · exact convex_convexHull ℝ V hb (subset_convexHull ℝ V hv)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      · exact fun z => add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr ht.2) (hbp z)) (mul_nonneg ht.1.le (hv₀ z))
    refine ⟨hv₀,fun z => (f.unit hv).2 z,?_⟩
    apply le_trans _ (price_plane f.positive f.total hbp hv₀ hs)
    exact sum_le_sum fun z _ => le_of_eq (by
      rw [show a z = -log (b z) from rfl, exp_neg, exp_log (hbp z), inv_mul_eq_div])

theorem cover_price (d : Price p a h g) {Y : Type*} [Fintype Y] (v : Y → F → ℝ)
    (hv : ∀ i, Test p a (v i)) (hc : ∀ z, 1 ≤ ∑ i, v i z) :
    exp g ≤ Fintype.card Y := by
  rw [← d.weight]
  have hh (z : F) : p z * exp (a z) ≤ ∑ i, p z * (exp (a z) * v i z) := by
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (exp_pos _).le (hc z))
      (d.p_nonneg z)
  apply le_trans (sum_le_sum (s:=univ) fun z _ => hh z)
  rw [sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=univ) fun i _ => (hv i).ok

end
end WeightBlocks.Pool
