module
public import CantorModuli.Band
public import CantorModuli.Survival

/-!
# Instantiating the balanced process with an integer clock
-/

@[expose] public section
namespace CantorModuli.Clock
open Finset

variable (d : Clock)

def rule (i : ℕ) : Rule := ⟨d.q,d.factor i 1,d.hq,d.factor_pos i 1⟩

def rules : Clock → ℕ → List Rule
  | _, 0 => []
  | c, n+1 => c.rule 0 :: rules (c.tail 1) n

structure Scale (a : ℕ → ℚ) : Prop where
  positive : ∀ i, 0 < a i
  update : ∀ i, (d.rule i).unit (a i) = a (i+1)

structure Live (D : ℚ) (a : ℕ → ℚ) (r : ℕ → ℕ) (n : ℕ) : Prop where
  positive : ∀ i ≤ n, 0 < r i
  cap : ∀ i ≤ n, a i * r i ≤ D
  realized : ∀ i < n, ∃ j < (d.rule i).dst, r (i+1) = (d.rule i).split (r i) j

def cost (a : ℕ → ℚ) (r : ℕ → ℕ) (i : ℕ) :=
  (a (i+1) * (r (i+1):ℚ) - a i * r i)^2

theorem rule_tail (k i : ℕ) : (d.tail k).rule i = d.rule (k+i) := by
  simp only [rule,factor_tail]
  rfl

variable {d} {D v : ℚ} {a : ℕ → ℚ} {r : ℕ → ℕ} {n : ℕ}

theorem Scale.tail (s : d.Scale a) (k : ℕ) :
    (d.tail k).Scale (fun i => a (k+i)) where
  positive _ := s.positive _
  update i := by rw [rule_tail, s.update, Nat.add_assoc]

theorem energy_eq (s : d.Scale a) (m : ℕ) :
    energy (d.rules m) (a 0) = ∑ i ∈ range m, a (i+1) ^ 2 := by
  induction m generalizing d a with
  | zero => simp [rules,energy]
  | succ m ih =>
    rw [rules,energy,s.update,sum_range_succ',add_comm]
    have hi := ih (s.tail 1)
    simpa only [Nat.add_comm 1,zero_add,Nat.add_zero] using
      congrArg (fun z => z + a 1 ^ 2) hi

/-- Any failure of the recursive spending test exhibits a single
positive path with the correct normalization and small total energy. -/
theorem failure_path (s : d.Scale a) (x : ℕ)
    (p : ¬Spend D (d.rules n) (a 0) x v) :
    ∃ r : ℕ → ℕ, r 0 = x ∧ d.Live D a r n ∧ ∑ i ∈ range n, cost a r i < v := by
  induction n generalizing a d x v with
  | zero =>
    rw [rules,Spend] at p
    push Not at p
    exact ⟨fun _ => x,rfl,⟨fun _ _ => Nat.pos_of_ne_zero p.2.1,
      fun i hi => by rw [Nat.eq_zero_of_le_zero hi];exact p.1,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,by simpa using p.2.2⟩
  | succ n ih =>
    rw [rules,Spend] at p
    push Not at p
    obtain ⟨hp,hx,j,hj,fail⟩ := p
    rw [s.update] at fail
    obtain ⟨u,first,path,hs⟩ := ih (s.tail 1) _ fail
    let r (i : ℕ) := Nat.casesOn (motive := fun _ => ℕ) i x u
    have hz : r 0 = x := rfl
    have hu (i : ℕ) : r (i+1) = u i := rfl
    refine ⟨r,hz,⟨?_,?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · exact Nat.pos_of_ne_zero hx
      exact path.positive i (by omega)
    · rintro (_|i) hi
      · exact hp
      simpa only [hu,Nat.add_comm 1] using path.cap i (by omega)
    · rintro (_|i) hi
      · exact ⟨j,hj,first⟩
      have hh := path.realized i (by omega)
      simpa only [hu,rule_tail,Nat.add_comm 1] using hh
    · rw [sum_range_succ']
      have e (i : ℕ) : cost a r (i+1) = cost (fun t => a (1+t)) u i := by
        simp only [cost,hu,Nat.add_comm 1]
      have e₀ : cost a r 0 = ((d.rule 0).value (a 0) x j - a 0 * x)^2 := by
        simp only [cost,hu,hz,Rule.value,s.update,first]
      simp_rw [e,e₀]
      exact (lt_sub_iff_add_lt.mp hs)

end CantorModuli.Clock
