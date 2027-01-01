module
public import RowWindows.Failure

/-!
# The finite register statement

At depth i the source has q^i leaves and the register has 2^(h i)
states. The only quantitative hypothesis is an upper bound on this
number of labels relative to the b^i target labels.
-/

@[expose] public section
namespace RowWindows.Compare

def withBits (q : ℕ) (h : ℕ → ℕ) (i : ℕ) := q * 2^(h (i+1)-h i)

def Critical.register {q b C : ℕ} {h : ℕ → ℕ}
    (hq : 2 ≤ q) (hb : 0 < b) (hc : q.Coprime b)
    (h₀ : h 0 = 0) (hm : Monotone h)
    (hs : ∀ i, q^i * 2^(h i) ≤ C * (i+1) * b^i) :
    Critical (withBits q h) b where
  q := q
  qbig := hq
  bpos := hb
  coprime := hc
  factor _ := Nat.dvd_mul_right _ _
  ratio i := (↑(q^i * 2^(h i)):ℚ) / ↑(b^i)
  pos i := by
    have : 0 < q := by omega
    positivity
  initial := by simp [h₀]
  next i := by
    have he : q^(i+1) * 2^(h (i+1)) = q^i * 2^(h i) * withBits q h i := by
      unfold withBits
      have hw := pow_add (2:ℕ) (h i) (h (i+1) - h i)
      rw [Nat.add_sub_of_le (hm (Nat.le_succ i))] at hw
      rw [hw,pow_succ q]
      ring
    rw [he,pow_succ b,Nat.cast_mul,Nat.cast_mul (b^i)]
    field_simp
  C := C
  bound i := by
    apply (div_le_iff₀ (by positivity : (0:ℚ) < ↑(b^i))).mpr
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (hs i)

/-- The cutoff is uniform in the field, the observations, the decoder
and the particular labelling of the two regular trees. -/
theorem logarithmic_register {q b C : ℕ} {h : ℕ → ℕ}
    (hq : 2 ≤ q) (hb : 0 < b) (hc : q.Coprime b)
    (h₀ : h 0 = 0) (hm : Monotone h)
    (hs : ∀ i, q^i * 2^(h i) ≤ C * (i+1) * b^i) :
    ∃ n, ∀ m ≥ n, ∀ (K : Type) [Field K] (S T : Levels),
      S.arity = withBits q h → T.arity = (fun _ => b) →
      0 < Fintype.card (T.vertex 0) →
      Fintype.card (S.vertex 0) = Fintype.card (T.vertex 0) →
      ∀ (F : Observations S T K) (D : T.vertex m → S.vertex m → K), ¬ Converts m F D := by
  obtain ⟨n,hn⟩ := (Critical.register hq hb hc h₀ hm hs).failure
  refine ⟨n,?_⟩
  intro m hl K inst S T hS hT hpos hr F D hp
  have he := hp.necessary (C := 1) hpos (by rw [hr,one_mul])
  rw [hS,hT] at he
  exact (Nat.ne_of_gt he) (Critical.count_stays_zero hn hl)

end RowWindows.Compare
