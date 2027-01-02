module
public import CantorModuli.Local

/-!
# A uniform certificate for a whole time band

A single finite certificate at each possible starting size covers all
clock words in the band and all trajectories. It contains no count of
active steps. The certificates are obtained from numerical inequalities
in the paper.
-/

@[expose] public section
namespace CantorModuli
open Finset

theorem paid_add (z : ℕ → ℤ) (a b : ℕ) :
    #(paid z (a+b)) = #(paid z a) + #(paid (fun i => z (a+i)) b) := by
  induction b with
  | zero => simp [paid]
  | succ b ih =>
    have hs (w : ℕ → ℤ) (n : ℕ) : #(paid w (n+1)) =
        #(paid w n) + if w n ≠ 0 then 1 else 0 := by
      by_cases hw : w n = 0
      · simp [paid, range_add_one, filter_insert, hw]
      · have h : n ∉ paid w n := by simp [paid]
        simp only [paid] at h
        simp [paid, range_add_one, filter_insert, hw,h]
    rw [← Nat.add_assoc, hs z, hs (fun i => z (a+i)), ih, Nat.add_assoc]

namespace Clock

def tail (d : Clock) (a : ℕ) : Clock where
  q := d.q
  b := d.b
  hq := d.hq
  hb := d.hb
  time i := d.time (a+i)
  monotone _ _ h := d.monotone (Nat.add_le_add_left h a)

theorem jump_tail (d : Clock) (a i t : ℕ) :
    (d.tail a).jump i t = d.jump (a+i) t := by simp [jump,tail,Nat.add_assoc]

theorem factor_tail (d : Clock) (a i t : ℕ) :
    (d.tail a).factor i t = d.factor (a+i) t := by
  unfold factor
  rw [jump_tail]
  rfl

theorem err_tail (d : Clock) (r : ℕ → ℕ) (a i : ℕ) :
    (d.tail a).err (fun j => r (a+j)) i = d.err r (a+i) := by
  unfold err
  rw [factor_tail,Nat.add_assoc]
  rfl

variable {d : Clock} {r : ℕ → ℕ} {N C E s : ℕ} {lo : ℕ → ℕ}

theorem Bounds.sub (g : d.Bounds r N C E) (a n : ℕ) (he : a+n ≤ N) :
    (d.tail a).Bounds (fun i => r (a+i)) n C E where
  upper i h hi := by rw [factor_tail]; exact g.upper _ _ (by omega)
  lower i h hi := by rw [factor_tail]; exact g.lower _ _ (by omega)
  plus i hi := by rw [factor_tail,← Nat.add_assoc]; exact g.plus _ (by omega)
  minus i hi := by rw [factor_tail,← Nat.add_assoc]; exact g.minus _ (by omega)

theorem Spread.sub (sp : d.Spread lo s N) (a n : ℕ) (he : a+n ≤ N) :
    (d.tail a).Spread lo s n := by
  intro i t hi
  rw [jump_tail]
  exact sp _ _ (by omega)

def Tested (d : Clock) (N : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ i t n, 0 < t → t ≤ n → i+t ≤ N →
    d.factor i t + K n * d.factor i t ≤ K n * d.q^t ∨
    d.factor i t + K n * d.q^t ≤ K n * d.factor i t

variable {K : ℕ → ℕ}

theorem Tested.sub (te : d.Tested N K) (a n : ℕ) (he : a+n ≤ N) :
    (d.tail a).Gap n (K n) := by
  intro i h pos hi
  rw [factor_tail]
  exact te (a+i) h n pos (by omega) (by omega)

/-- Only sizes, arities and one-dimensional clock data occur here. -/
def Certificate (d : Clock) (lo K : ℕ → ℕ) (s C E S L R : ℕ) : Prop :=
  (∃ h, 0 < h ∧ h ≤ S ∧ h ≤ L ∧ R < d.modulus (lo h) h) ∨
  (∃ n h k, 0 < h ∧ n+h ≤ S ∧
    C * (K (n+h)*((n+h)*C*E)+(n+h)*C*E) < R ∧
    C * R + (n+h)*C*E < d.modulus (lo h) h ∧
    h * (n+h) ≤ L * ((n - volume (h * (s * (2*E+1))) k) * k))

variable {L S : ℕ}

theorem certified_step (g : d.Bounds r N C E) (sp : d.Spread lo s N)
    (te : d.Tested N K) (a : ℕ) (room : a+S ≤ N) (pos : 0 < r a)
    (cert : d.Certificate lo K s C E S L (r a)) :
    ∃ h, 0 < h ∧ h ≤ S ∧ h ≤ L * #(paid (fun j => d.err r (a+j)) h) := by
  have eq : (fun j => d.err r (a+j)) = (d.tail a).err (fun j => r (a+j)) :=
    funext fun j => (d.err_tail r a j).symm
  rw [eq]
  rcases cert with ⟨h,hp,hs,hl,hm⟩ | ⟨n,h,k,hp,hs,big,small,budget⟩
  · have hr : 0 < r (a+0) := pos
    have hs' := (sp.sub a h (by omega)) 0 h (by omega)
    have hc := short_charge (d.tail a) (fun j => r (a+j)) h hs'.1 hr hm
    exact ⟨h,hp,hs,hl.trans (Nat.le_mul_of_pos_right _ hc)⟩
  · have hrs := g.sub a (n+h) (by omega)
    have hb := hrs.local_density (sp.sub _ _ (by omega)) (te.sub _ _ (by omega))
      big small k
    have ht := budget.trans (Nat.mul_le_mul_left L hb)
    refine ⟨n+h,by omega,hs,Nat.le_of_mul_le_mul_left ?_ hp⟩
    rwa [Nat.mul_left_comm L h] at ht

/-- Every complete band has positive density of nonzero discrepancies,
up to one terminal interval. -/
theorem paid_band (g : d.Bounds r N C E) (sp : d.Spread lo s N)
    (te : d.Tested N K) (hi : ℕ) (rsize : ∀ i < N, 0 < r i ∧ r i ≤ hi)
    (test : ∀ R, 0 < R → R ≤ hi → d.Certificate lo K s C E S L R) :
    N ≤ L * #(paid (d.err r) N) + S := by
  suffices aux : ∀ a t, N = a+t →
      t ≤ L * #(paid (fun j => d.err r (a+j)) t) + S by
    simpa using aux 0 N (by omega)
  intro a t
  induction t using Nat.strong_induction_on generalizing a with
  | ind t ih =>
    intro he
    by_cases hsmall : t ≤ S
    · omega
    have hr := rsize a (by omega)
    obtain ⟨h,hp,hs,hc⟩ := certified_step g sp te a (by omega) hr.1
      (test (r a) hr.1 hr.2)
    have rest := ih (t-h) (by omega) (a+h) (by omega)
    rw [show t = h+(t-h) by omega, paid_add, Nat.mul_add]
    simp only [Nat.add_assoc] at rest ⊢
    omega

end Clock
end CantorModuli
