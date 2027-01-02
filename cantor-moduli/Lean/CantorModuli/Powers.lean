module
public import CantorModuli.Crossover

/-!
# The powered alphabet, without a transition-kernel hypothesis

A table specifies only arities and the two parent maps through their
regular labellings. The rank and full-conversion statements below are
about the original multilinear maps in that table.
-/

@[expose] public section
namespace CantorModuli

def Rule.tensor (d : Rule) (m : ℕ) : Rule :=
  ⟨d.src^m, d.dst^m, Nat.pow_pos d.hsrc, Nat.pow_pos d.hdst⟩

def front (b c : ℕ) (hb : 0 < b) (hc : 0 < c) : Rule :=
  ⟨b*c,b,Nat.mul_pos hb hc,hb⟩

theorem front_value {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (m x : ℕ) (f : ℕ → ℚ) :
    ((front b c hb hc).tensor m).step f x = f (c^m*x) := by
  let d := (front b c hb hc).tensor m
  have he : d.extra x = 0 := by
    change (b*c)^m*x % b^m = 0
    rw [mul_pow,mul_assoc,Nat.mul_mod_right]
  rw [d.unit_back he]
  change f ((b*c)^m*x/b^m) = _
  rw [mul_pow,mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos hb)]

namespace Tree
variable {S T : Forest} {p q : ℕ → ℕ} {n t b c m : ℕ} {d : Rule}
variable {hb : 0 < b} {hc : 0 < c}

theorem Table.cycle_rank (K : Type*) [Field K] (g : Regular S p) (r : Regular T q)
    (ht : Fintype.card (T.vertex 0) = 1)
    (h : Table p q 0 (n+1) ((front b c hb hc).tensor m :: (d.tensor m).cycles t))
    (k : ℕ) :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), loss F D ≤ k) ↔
    (Fintype.card (T.vertex (n+1)):ℚ) ≤
      (Fintype.card (T.vertex (n+1)):ℚ) *
        (d.tensor m).profile t (c^m*Fintype.card (S.vertex 0)) + k := by
  rw [h.rank_iff_best K g r ht,best,front_value]
  rfl

theorem Table.cycle_copies (K : Type*) [Field K] (g : Regular S p) (r : Regular T q)
    (ht : Fintype.card (T.vertex 0) = 1)
    (h : Table p q 0 (n+1) ((front b c hb hc).tensor m :: (d.tensor m).cycles t))
    (hm : 0 < m) (hd : d.dst < d.src) (cop : d.dst.Coprime d.src) :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), Converts (n+1) F D)
      ↔ min (t+1) (d.dst^m) ≤ c^m*Fintype.card (S.vertex 0) := by
  have ha : (d.tensor m).dst < (d.tensor m).src := Nat.pow_lt_pow_left hd hm.ne'
  have hb' : (d.tensor m).dst.Coprime (d.tensor m).src := cop.pow m m
  rw [h.exact_iff K g r ht,← best_full,best,front_value]
  rw [← show (d.tensor m).profile t = best occupied ((d.tensor m).cycles t) from rfl,
    (d.tensor m).cycle_full ha hb']
  rw [min_le_iff]
  rfl

theorem Table.cycle_exact (K : Type*) [Field K] (g : Regular S p) (r : Regular T q)
    (hs : Fintype.card (S.vertex 0) = 1) (ht : Fintype.card (T.vertex 0) = 1)
    (h : Table p q 0 (n+1) ((front b c hb hc).tensor m :: (d.tensor m).cycles t))
    (hm : 0 < m) (hl : c < d.dst) (hd : d.dst < d.src)
    (cop : d.dst.Coprime d.src) :
    (∃ (F : Maps S T K) (D : T.vertex (n+1) → S.vertex (n+1) → K), Converts (n+1) F D)
      ↔ t < c^m := by
  rw [h.cycle_copies K g r ht hm hd cop,hs,mul_one,min_le_iff]
  have he := Nat.pow_lt_pow_left hl hm.ne'
  omega

end Tree
end CantorModuli
