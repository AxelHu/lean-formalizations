module
public import CantorModuli.Traversal

/-!
# From a numerical clock band to a survival obstruction
-/

@[expose] public section
namespace CantorModuli.Clock
open Finset

variable {d : Clock} {D v : ℚ} {a : ℕ → ℚ} {r : ℕ → ℕ} {n : ℕ}

structure Band (d : Clock) (a : ℕ → ℚ) (n : ℕ) (D v : ℚ) where
  C : ℕ
  E : ℕ
  lo : ℕ → ℕ
  K : ℕ → ℕ
  s : ℕ
  L : ℕ
  S : ℕ
  M : ℕ
  fee : ℚ
  nonneg : 0 ≤ fee
  pos : 0 < L
  upper : ∀ i h, i+h ≤ n → d.q^h ≤ C * d.factor i h
  lower : ∀ i h, i+h ≤ n → d.factor i h ≤ C * d.q^h
  spread : d.Spread lo s n
  tested : d.Tested n K
  arity : ∀ i < n, (d.rule i).dst ≤ E
  ceiling : ∀ i < n, D ≤ a i * M
  floor : ∀ i < n, fee * ((d.rule i).dst:ℚ)^2 ≤ a (i+1)^2
  cert : ∀ R, 0 < R → R ≤ M → d.Certificate lo K s C E S L R
  amount : v * L ≤ fee * (n-S:ℕ)

theorem Band.bounds (B : d.Band a n D v) (h : d.Live D a r n) :
    d.Bounds r n B.C B.E where
  upper := B.upper
  lower := B.lower
  plus i hi := by
    obtain ⟨j,_,e⟩ := h.realized i hi
    rw [e]
    exact ((d.rule i).split_bounds (r i) j).1.trans
      (Nat.add_le_add_left (B.arity i hi) _)
  minus i hi := by
    obtain ⟨j,_,e⟩ := h.realized i hi
    rw [e]
    exact ((d.rule i).split_bounds (r i) j).2.trans
      (Nat.add_le_add_left (B.arity i hi) _)

theorem Band.total (B : d.Band a n D v) (s : d.Scale a) (h : d.Live D a r n) :
    n ≤ B.L * #(paid (d.err r) n) + B.S := by
  apply paid_band (B.bounds h) B.spread B.tested B.M _ B.cert
  intro i hi
  refine ⟨h.positive i hi.le,?_⟩
  have le := (h.cap i hi.le).trans (B.ceiling i hi)
  exact_mod_cast le_of_mul_le_mul_left le (s.positive i)

theorem Band.charge (B : d.Band a n D v) (s : d.Scale a) (h : d.Live D a r n)
    (i : ℕ) (hi : i ∈ paid (d.err r) n) : B.fee ≤ cost a r i := by
  have lt := mem_range.mp (mem_filter.mp hi).1
  obtain ⟨j,_,e⟩ := h.realized i lt
  have ht := (mem_filter.mp hi).2
  have hn : (d.rule i).dst * (d.rule i).split (r i) j ≠ (d.rule i).src * r i := by
    rw [← e]
    intro eq
    apply ht
    apply sub_eq_zero.mpr
    exact_mod_cast eq
  have hl := B.floor i lt
  rw [← s.update i] at hl
  have bound := hl.trans ((d.rule i).jump_cost (r i) j hn)
  unfold cost
  rw [e,← s.update i]
  rw [mul_comm B.fee] at bound
  exact le_of_mul_le_mul_left bound (pow_pos (d.rule i).pos 2)

theorem Band.spend (B : d.Band a n D v) (s : d.Scale a) (x : ℕ) :
    Spend D (d.rules n) (a 0) x v := by
  by_contra hr
  obtain ⟨r,_,p,hs⟩ := failure_path s x hr
  have hs' : (↑(n-B.S):ℚ) ≤ (↑B.L:ℚ) * #(paid (d.err r) n) := by
    exact_mod_cast (show n - B.S ≤ B.L * #(paid (d.err r) n)
      from Nat.sub_le_iff_le_add.mpr (B.total s p))
  have hm : (↑(#(paid (d.err r) n)):ℚ)*B.fee ≤ ∑ i ∈ range n, cost a r i := by
    calc
      _ = ∑ _ ∈ paid (d.err r) n, B.fee := by simp
      _ ≤ ∑ i ∈ paid (d.err r) n, cost a r i :=
        sum_le_sum fun i hi => B.charge s p i hi
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => sq_nonneg _)
  have ha := B.amount.trans (mul_le_mul_of_nonneg_left hs' B.nonneg)
  have ht : (0:ℚ) < B.L := by exact_mod_cast B.pos
  linarith only [ha,mul_lt_mul_of_pos_left (hm.trans_lt hs) ht]

end CantorModuli.Clock
