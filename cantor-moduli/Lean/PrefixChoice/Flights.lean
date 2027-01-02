module
public import PrefixChoice.Barrier

/-!
# Composing deterministic blocks

A block can be certified from the clock data via Certified.band,
Certified.append and Certified.lower. The terminal depth may exceed
the end of the last block.
-/

@[expose] public section
namespace CantorModuli.Swing

def dead (z : ℚ) : ℚ := if z = 0 then 1 else 0

inductive Blocks (D h : ℚ) : List Rule → ℚ → ℕ → Prop where
  | rest (r : List Rule) (a : ℚ) : Blocks D h r a 0
  | first {p r : List Rule} {a : ℚ} {k : ℕ}
      (cost : Certified D p a (8*h^2)) (cap : StepCap h p a)
      (later : Blocks D h r (finish p a) k) :
      Blocks D h (p++r) a (k+1)

variable {h a D t w Z : ℚ} {x k : ℕ} {p r : List Rule}

theorem rise (hh : 0 < h) (ht : t ≤ 0) (hd : 2*h-t ≤ D) :
    Barrier 1 t h D (ramp 1 (t-h)) where
  sign := .inl rfl
  height := hh
  pos _ := le_max_right _ _
  active _ _ lo hi := by constructor <;> linarith only [ht,lo,hi,hd]
  pays q c y _ high := by
    have b := (le_max_left _ (0:ℚ)).trans (run_ramp q c y 1 (t-h))
    linarith only [high,b]

theorem fall (hh : 0 < h) (ht : 2*h ≤ t) (hd : t ≤ D) :
    Barrier (-1) t h D (ramp (-1) (t-h)) where
  sign := .inr rfl
  height := hh
  pos _ := le_max_right _ _
  active _ _ lo hi := by constructor <;> linarith only [ht,lo,hi,hd]
  pays q c y _ high := by
    have b := (le_max_left _ (0:ℚ)).trans (run_ramp q c y (-1) (t-h))
    linarith only [high,b]

theorem final_fall (hh : 0 < h) (hd : 2*h ≤ D) :
    Barrier (-1) (2*h) h D (fun z => h*dead z) where
  sign := .inr rfl
  height := hh
  pos z := by unfold dead; split <;> simp [hh.le]
  active _ _ lo hi := by constructor <;> linarith only [lo,hi,hd]
  pays q c y hc high := by
    have z : y = 0 := by
      by_contra hn
      have hy : (0:ℚ) < y := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith only [high,mul_pos hc hy]
    simp [z,dead]

theorem run_dead (p : List Rule) {a : ℚ} (ha : 0 < a) (x : ℕ) :
    run p a x dead = 1 - best occupied p x := by
  induction p generalizing a x with
  | nil => simp [dead,occupied,ha.ne',best]; split <;> simp_all
  | cons d p ih =>
    have eq (i : ℕ) := ih (d.unit_pos ha) (d.split x i)
    rw [run_cons,d.mean_eq eq,d.mean_sub,d.mean_const]
    rfl

theorem Blocks.up (plan : Blocks D h p a k) (hh : 0 < h) (ha : 0 < a)
    (ht : t ≤ 0) (hd : (k+1:ℚ)*h-t ≤ D) (x : ℕ) :
    ramp 1 t (a*x) ≤ 8^k*run p a x (ramp 1 (t-k*h)) := by
  induction plan generalizing t x with
  | rest p a =>
    simpa using run_ramp p a x 1 t
  | @first p r a k cost cap _ ih =>
    push_cast at hd ⊢
    have hstep : 2*h-t ≤ D := by
      linarith only [hd, mul_nonneg (Nat.cast_nonneg (α := ℚ) k) hh.le]
    have hafter : (k+1:ℚ)*h-(t-h) ≤ D := by linarith only [hd]
    have u := (rise hh ht hstep).move ha cap (cost.spend x)
    rw [show t-(↑k+1)*h = t-h-↑k*h by ring,pow_succ',mul_assoc]
    apply u.trans
    apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℚ) ≤ 8)
    exact run_bind p r a x _ _ _ (ih (suffix_pos p ha) (by linarith only [hh,ht]) hafter)

theorem Blocks.down (plan : Blocks D h p a (k+1)) (hh : 0 < h) (ha : 0 < a)
    (hd : (k+2:ℚ)*h ≤ D) (x : ℕ) :
    ramp (-1) ((k+2:ℚ)*h) (a*x) ≤ 8^(k+1)*run p a x (fun z => h*dead z) := by
  induction k generalizing a p x with
  | zero =>
    cases plan with
    | @first p r a k cost cap tail =>
      simp only [Nat.cast_zero,zero_add,pow_one] at hd ⊢
      have u := (final_fall hh hd).move ha cap (cost.spend x)
      apply u.trans
      apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℚ) ≤ 8)
      have b (y : ℕ) : h*dead (finish p a*y) ≤
          1*run r (finish p a) y (fun z => h*dead z) := by
        by_cases hz : y = 0
        · simp [hz]
        have hn : finish p a*(y:ℚ) ≠ 0 := mul_ne_zero (suffix_pos _ ha).ne' (by exact_mod_cast hz)
        simp only [dead,ite_eq_right hn,mul_zero,one_mul]
        exact run_nonneg _ _ _ (final_fall hh hd).pos
      simpa only [one_mul] using run_bind p r a x 1 (fun z => h*dead z) (fun z => h*dead z) b
  | succ k ih =>
    cases plan with
    | @first p r a m cost cap tail =>
      push_cast at hd ⊢
      have ht : 2*h ≤ ((k:ℚ)+1+2)*h := by
        linarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℚ) k) hh.le]
      have ha' : (k+2:ℚ)*h ≤ D := by linarith only [hd,hh]
      have u := (fall hh ht hd).move ha cap (cost.spend x)
      rw [show ((k:ℚ)+1+2)*h-h = ((k:ℚ)+2)*h by ring] at u
      rw [pow_succ' _ (k+1),mul_assoc]
      apply u.trans
      apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℚ) ≤ 8)
      exact run_bind p r a x _ _ _ (ih tail (suffix_pos p ha) ha')

end CantorModuli.Swing
