module
public import TriplePrice.GenericWords
public import TriplePrice.ChartTransfer

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Orbit
open Matrix Finset
open scoped Matrix

variable {A I : Type*} [Fintype I] [DecidableEq I]

variable {E : Type*} [Field E]

def integers (w : Value E) : Subring E where
  carrier := {x | x ≠ 0 → 0 ≤ w.v x}
  one_mem' := fun _ => w.one.ge
  zero_mem' := fun h => (h rfl).elim
  neg_mem' := by
    intro x h hn
    have hx := neg_ne_zero.mp hn
    rw [w.neg hx]
    exact h hx
  add_mem' := by
    intro x y hx hy hn
    rcases w.add hn with ⟨h,hl⟩|⟨h,hl⟩
    · exact (hx h).trans hl
    exact (hy h).trans hl
  mul_mem' := by
    intro x y hx hy hn
    have hl := left_ne_zero_of_mul hn
    have hr := right_ne_zero_of_mul hn
    rw [w.mul hl hr]
    exact add_nonneg (hx hl) (hy hr)

/-- An integral conjugate, with no bound on the change of coordinates. -/
def Stable (w : Value E) (D : A → Matrix I I E) (P : Matrix I I E) :=
  P.det ≠ 0 ∧ ∀ a i j, (P⁻¹ * D a * P) i j ∈ integers w

def Generates (W : Finset (List A)) (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R] :=
  ∀ (D : A → Matrix I I R) (u : List A),
    ∃ c : W → R, ∑ i, c i • word D i.val = word D u

theorem intertwine (D M : A → Matrix I I E) (P : Matrix I I E)
    (h : ∀ a, P * M a = D a * P) (u : List A) :
    P * word M u = word D u * P := by
  induction u with
  | nil => simp [word]
  | cons a u ih =>
    change P * (M a * word M u) = D a * word D u * P
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem integral_words {D : A → Matrix I I E} {P : Matrix I I E} {w : Value E}
    {W : Finset (List A)} (hW : Generates W I (integers w)) (h : Stable w D P)
    (u : List A) :
    ∃ c : W → E, (∀ i, c i ∈ integers w) ∧ ∑ i, c i • word D i.val = word D u := by
  let M (a) : Matrix I I (integers w) := Matrix.of fun i j => ⟨_,h.2 a i j⟩
  let φ := (integers w).subtype
  let Q a := (M a).map φ
  have hu := isUnit_iff_ne_zero.mpr h.1
  have H (v : List A) : P * word Q v = word D v * P := by
    apply intertwine
    intro a
    change P * (P⁻¹ * D a * P) = D a * P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv P hu,Matrix.one_mul]
  obtain ⟨c,hc⟩ := hW M u
  have he : ∑ i, φ (c i) • word Q i.val = word Q u := by
    have hw (v : List A) : φ.mapMatrix (word M v) = word Q v := map φ M v
    have hs (b : integers w) (N : Matrix I I (integers w)) :
        φ.mapMatrix (b • N) = φ b • φ.mapMatrix N := by
      ext i j
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    simpa only [map_sum,hs,hw] using congrArg φ.mapMatrix hc
  refine ⟨fun i => φ (c i),fun i => (c i).property,?_⟩
  have h₁ : (∑ i, φ (c i) • word D i.val) * P = word D u * P := by
    rw [← H,← he,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul,H,Matrix.smul_mul]
  simpa only [Matrix.mul_assoc,mul_nonsing_inv P hu,Matrix.mul_one] using
    congrArg (· * P⁻¹) h₁

end TriplePrice.Profile.Orbit
