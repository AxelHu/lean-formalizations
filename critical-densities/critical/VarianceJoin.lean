import TreeVariance

/-! Variance of two independent scores and of their concatenation,
using the same finite product tree for both. -/
noncomputable section
namespace Critical.Cantor.Walk

def pairs (p : ℝ) (n m : ℕ) (f : Path → Path → ℝ) :=
  avg p (fun u => avg p (f u) m []) n []

variable {p : ℝ} {n m : ℕ} {f g : Path → Path → ℝ}

theorem pairs_mono (h : Range p) (le : ∀ u v, f u v ≤ g u v) :
    pairs p n m f ≤ pairs p n m g :=
  avg_mono h.1.le h.lt.le (fun u => avg_mono h.1.le h.lt.le (le u) m []) n []

theorem pairs_linear (p : ℝ) (n m : ℕ) (a b : ℝ) (f : Path → Path → ℝ) :
    pairs p n m (fun u v => a*f u v + b) = a*pairs p n m f + b := by
  simp only [pairs,avg_mul_add]

theorem pairs_joint (p : ℝ) (n m : ℕ) (f : Cost) :
    pairs p n m (fun u v => f (u++v)) = avg p f (n+m) [] := by
  simp only [pairs,avg_add]
  have t (u : Path) : avg p (fun v => f (u++v)) m [] = avg p f m u := by
    rw [← avg_shift,List.append_nil]
  simp only [t]

theorem pairs_const (p : ℝ) (n m : ℕ) (x : ℝ) :
    pairs p n m (fun _ _ => x) = x := by
  simp only [pairs,avg_const]

theorem avg_center (p : ℝ) (n : ℕ) (w : Path) (f : Cost) (x : ℝ) :
    avg p (fun v => (x+(f v - avg p f n w))^2) n w = x^2 + treeVar p f n w := by
  suffices ∀ y : ℝ, ∀ u : Path,
      avg p (fun v => (x+(f v-y))^2) n u =
      avg p (fun v => f v^2) n u + 2*(x-y)*avg p f n u + (x-y)^2 by
    rw [this,treeVar]
    ring
  intro y u
  induction n generalizing u with
  | zero => simp only [avg]; ring
  | succ k ih => simp only [avg,ih]; ring

def centeredScore (p : ℝ) (n : ℕ) (w : Path) := excess p w - mean p n

theorem centered_sq (p : ℝ) (n : ℕ) :
    avg p (fun u => centeredScore p n u ^ 2) n [] = totalVar p n := by
  simpa only [centeredScore,mean,totalVar,zero_add,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] using avg_center p n [] (excess p) 0

theorem joined_variance (p : ℝ) (n m : ℕ) :
    pairs p n m (fun u v => centeredScore p (n+m) (u++v) ^ 2) = totalVar p (n+m) :=
  (pairs_joint p n m (fun u => centeredScore p (n+m) u ^ 2)).trans (centered_sq p _)

theorem split_variance (p : ℝ) (n m : ℕ) :
    pairs p n m (fun u v => (centeredScore p n u + centeredScore p m v)^2) =
      totalVar p n + totalVar p m := by
  have e (u : Path) :
      avg p (fun v => (centeredScore p n u + centeredScore p m v)^2) m [] =
      (centeredScore p n u)^2 + totalVar p m :=
    avg_center p m [] (excess p) (centeredScore p n u)
  simp only [pairs,e,avg_translate,centered_sq]

end Critical.Cantor.Walk
