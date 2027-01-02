module
public import PrefixChoice.Returns

/-!
# Charging the return inside the very same terminal cylinders

All masses at a terminal forward label are in units of the mass of
that label. Zero-supply groups can be included. Forward splits are
arbitrary, with the integer conservation rule at every vertex.
-/

@[expose] public section
namespace CantorModuli.Swing
open Finset

structure Fibres (r : List Rule) (b z u : ℚ) where
  n : ℕ
  width : ℕ → ℚ
  copies : ℕ → ℕ
  covered : ℕ → ℚ
  width_nn : ∀ i < n, 0 ≤ width i
  total : ∑ i ∈ range n, width i = z
  supply : ∑ i ∈ range n, width i * (b*copies i) ≤ 1
  act : ∀ i < n, Attains occupied r (copies i) (covered i)
  output : u ≤ ∑ i ∈ range n, width i * covered i

inductive Coupled (r : List Rule) (b : ℚ) : List Rule → ℚ → ℕ → ℚ → Prop where
  | leaf {a u : ℚ} {x : ℕ} (deal : Fibres r b (a*x) u) : Coupled r b [] a x u
  | step {a : ℚ} {p : List Rule} {d : Rule} {x : ℕ} {count : ℕ → ℕ} {v : ℕ → ℚ}
      (total : ∑ i ∈ range d.dst, count i = d.src*x)
      (cont : ∀ i < d.dst, Coupled r b p (d.unit a) (count i) (v i)) :
      Coupled r b (d::p) a x (d.mean v)

variable {p r : List Rule} {a b z u Z D h : ℚ} {k x : ℕ}

theorem Fibres.return_loss (f : Fibres r b z u) (plan : Blocks D h r b (k+1))
    (hh : 0 < h) (hb : 0 < b) (hd : (k+2:ℚ)*h ≤ D)
    (hz : 1 ≤ Z*((k:ℚ)+2)*h) (zpos : 0 ≤ Z) :
    above Z z ≤ 8^(k+1)*(z-u) := by
  have val := f.output
  have h0 : u ≤ z := by
    refine val.trans (le_trans (sum_le_sum fun i hi => ?_) f.total.le)
    have le := ((f.act i (mem_range.mp hi)).le_best occupied_concave).trans
      (best_le_one _ _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left le (f.width_nn _ (mem_range.mp hi))
  have pos8 := pow_nonneg (by decide : (0:ℚ) ≤ 8) (k+1)
  refine max_le ?_ (mul_nonneg pos8 (sub_nonneg.mpr h0))
  have bound : (∑ i ∈ range f.n,
      (f.width i-Z*(f.width i*(b*f.copies i)))) ≤ ∑ i ∈ range f.n,
      8^(k+1)*(f.width i-f.width i*f.covered i) := by
    apply sum_le_sum
    intro i hi
    have m := mem_range.mp hi
    have y := plan.return_bound hh hb hd hz (f.act i m)
    linarith only [mul_le_mul_of_nonneg_left y (f.width_nn i m)]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,f.total] at bound
  linarith only [bound,mul_le_mul_of_nonneg_left f.supply zpos,
    mul_le_mul_of_nonneg_left val pos8]

theorem assigned_mean (d : Rule) (a : ℚ) (x : ℕ) (count : ℕ → ℕ)
    (total : ∑ i ∈ range d.dst, count i = d.src*x) :
    d.mean (fun i => d.unit a*count i) = a*x := by
  have eq : (∑ i ∈ range d.dst, (count i:ℚ)) = d.src*(x:ℚ) := by exact_mod_cast total
  unfold Rule.mean Rule.unit
  rw [← mul_sum,eq]
  field_simp [d.src_pos.ne',d.pos.ne']

theorem Coupled.charge (c : Coupled r b p a x u)
    (plan : Blocks D h r b (k+1)) (hh : 0 < h) (hb : 0 < b)
    (hd : (k+2:ℚ)*h ≤ D) (hz : 1 ≤ Z*((k:ℚ)+2)*h) (zpos : 0 ≤ Z) :
    ∃ w, Attains (fun y => above Z (finish p a*y)) p x w ∧
      w ≤ 8^(k+1)*(a*x-u) := by
  induction c with
  | @leaf a u x f =>
    exact ⟨_,.last x,f.return_loss plan hh hb hd hz zpos⟩
  | @step a p d x count v total cont ih =>
    let w i := if hi : i < d.dst then (ih i hi).choose else 0
    have pay (i : ℕ) (hi : i < d.dst) :
        Attains (fun y => above Z (finish p (d.unit a)*y)) p (count i) (w i) := by
      simpa only [w,dite_eq_left hi] using (ih i hi).choose_spec.1
    have upper (i : ℕ) (hi : i < d.dst) :
        w i ≤ 8^(k+1)*(d.unit a*count i-v i) := by
      simpa only [w,dite_eq_left hi] using (ih i hi).choose_spec.2
    refine ⟨d.mean w, .next total pay, ?_⟩
    have lim := d.mean_mono (g := fun i => 8^(k+1)*(d.unit a*count i-v i)) upper
    rw [d.mean_mul,d.mean_sub,assigned_mean d a x count total] at lim
    exact lim

/-- A two-sided loss for an arbitrary pair of actual allocation trees.
The right side uses the terminal covered mass, not a probability
averaged over a new random list of forward labels. -/
theorem Coupled.loss {D' h' : ℚ} {j : ℕ} (c : Coupled r b p a x u)
    (forward : Blocks D h p a j) (back : Blocks D' h' r b (k+1))
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hh' : 0 < h')
    (hd : (j+1:ℚ)*h ≤ D) (hd' : (k+2:ℚ)*h' ≤ D')
    (meet : 1 ≤ ((j:ℚ)*h)*((k:ℚ)+2)*h') :
    a*x ≤ 8^(j+(k+1))*(a*x-u) := by
  obtain ⟨w,pay,hw⟩ := c.charge back hh' hb hd' meet
    (mul_nonneg (Nat.cast_nonneg _) hh.le)
  rw [pow_add,mul_assoc]
  exact (forward.concentrate hh ha hd le_rfl pay).trans
    (mul_le_mul_of_nonneg_left hw (pow_nonneg (by decide) _))

end CantorModuli.Swing
