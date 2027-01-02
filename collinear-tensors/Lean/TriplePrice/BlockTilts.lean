module
public import TriplePrice.BlockWords

@[expose] public section
noncomputable section
namespace TriplePrice.Mean

open Finset
variable {B V : Type*} {d f g : B → ℝ} {x y : ℝ}


variable {A Γ J : Type*} [Fintype A] [AddCommMonoid Γ] [Fintype J]


open Real
variable {γ : A → Γ}

/-- q gives squared Frobenius masses on the nonzero degree classes. -/
def arch (q : A → ℝ) (b : Block γ) := log (square q b) / (2 * b.n)

def tilted (z : A → J → ℝ) (q : A → ℝ) (θ : J → ℝ) (a : A) :=
  q a * exp (2 * pairing θ (z a))

def single (z : A → J → ℝ) (q : A → ℝ) (θ : J → ℝ) :=
  log (∑ a, tilted z q θ a) / 2

def archRoof (z : A → J → ℝ) (q : A → ℝ) (μ : J → ℝ) :=
  sInf (Set.range fun θ => single z q θ - pairing θ μ)

theorem total_pairing (δ : Γ →+ (J → ℝ)) (θ : J → ℝ)
    (b : Block γ) (w : Fin b.n → A) (hw : w ∈ words b) :
    ∑ j, pairing θ (δ (γ (w j))) = b.n * pairing θ (average δ b) := by
  have hn : 0 < (b.n : ℝ) := by exact_mod_cast b.pos
  unfold pairing
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, average, ← (words_iff b w).mp hw, map_sum, Finset.sum_apply]
  rw [mul_left_comm, mul_inv_cancel_left₀ hn.ne']

theorem tilted_square (δ : Γ →+ (J → ℝ)) (q : A → ℝ) (θ : J → ℝ) (b : Block γ) :
    square (tilted (fun a => δ (γ a)) q θ) b =
      square q b * exp (2 * (b.n * pairing θ (average δ b))) := by
  rw [square, square, sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [← total_pairing δ θ b w hw, mul_sum, exp_sum]
  simp only [tilted, prod_mul_distrib]

theorem arch_tilt (δ : Γ →+ (J → ℝ)) (q : A → ℝ) (hq : ∀ a, 0 < q a)
    (θ : J → ℝ) (b : Block γ) :
    arch q b + pairing θ (average δ b) ≤ single (fun a => δ (γ a)) q θ := by
  let z := fun a => δ (γ a)
  have ht (a) : 0 < tilted z q θ a := mul_pos (hq a) (exp_pos _)
  have h := log_le_log (square_pos _ ht b) (square_bound _ ht b)
  rw [tilted_square δ q θ b, log_mul (square_pos q hq b).ne' (exp_pos _).ne',
    log_exp, log_pow] at h
  have hn : 0 < (b.n : ℝ) := by exact_mod_cast b.pos
  rw [arch, single, ← le_sub_iff_add_le, div_le_iff₀ (mul_pos zero_lt_two hn)]
  change log (square q b) ≤ (log (∑ a, tilted z q θ a) / 2 - _) * _
  linarith only [h]

theorem arch_bounded (q : A → ℝ) (hq : ∀ a, 0 < q a) :
    Bounded (arch (γ := γ) q) := by
  obtain ⟨l, _, hl⟩ := costs_bounded (γ := γ) (fun a => log (q a))
  refine ⟨l / 2, log (∑ a, q a) / 2, ?_⟩
  intro b
  have hn : 0 < (b.n : ℝ) := by exact_mod_cast b.pos
  have hpos := mul_pos zero_lt_two hn
  unfold arch
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · obtain ⟨w,hw,he⟩ := (max_word (fun a => log (q a)) b).1
    have h₁ : ∏ j, q (w j) ≤ square q b :=
      single_le_sum (f := fun u => ∏ j, q (u j)) (fun _ _ =>
        (prod_pos fun _ _ => hq _).le) hw
    have h₂ := log_le_log (prod_pos fun _ _ => hq _) h₁
    rw [log_prod (fun _ _ => (hq _).ne')] at h₂
    have h₃ := (hl b).1
    rw [← he, word_cost, le_inv_mul_iff₀ hn] at h₃
    linarith only [h₂,h₃]
  have h := log_le_log (square_pos q hq b) (square_bound q hq b)
  rw [log_pow] at h
  linarith only [h]

theorem arch_upper (δ : Γ →+ (J → ℝ)) (μ : J → ℝ)
    (hq : (fibre (fun a => δ (γ a)) μ).Nonempty) (q : A → ℝ) (hp : ∀ a, 0 < q a) :
    Above (fun b : Block γ => error (average δ b) μ) (arch q)
      (archRoof (fun a => δ (γ a)) q μ) :=
  coordinate_tilts (average δ) μ (single (fun a => δ (γ a)) q)
    (approach γ δ μ hq) (arch_bounded q hp) (arch_tilt δ q hp)

end TriplePrice.Mean
