import ParameterSlack

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Sample

variable {C R : Type*} [Fintype C] [NormedField R] [NormedAlgebra ℝ R]
  {d N m n j l k t u v : ℕ} {row : Fin d → Law C} {c : C} {L : Rates}
  {w : Stream C d → ℕ → ℕ → R} {I F : Stream C d → R}
  {z b : R} {J D e : ℝ}

variable {a : ℕ → R} {q : ℝ}

variable {p : Law C} {τ : Equiv.Perm (Fin d)}

open Real
variable {A G σ β κ η δ : ℝ}
  {Y : Type*} [SeminormedAddCommGroup Y] {T : (Stream C d → R) →+ Y}

/-- A single normalization works for every finite comparison. -/
structure Prepared (L : Rates) (a : ℕ → R) (η β : ℝ) (z : R) : Prop where
  scalar : Normalization L a (exp (η/2)) z
  small : ∀ j, Series.small (Series.normalized a z) (exp (-32*β)) (j+1)
  rate : L.speed ≤ exp (-32*β)

theorem prepare [CompleteSpace R] (ha : PieceSeries p c L a) (room : Room β G σ κ η)
    (hb : 64*β ≤ σ) (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hp : L.prefactor ≤ budget η σ β) :
    ∃ z : R, Prepared L a η β z := by
  obtain ⟨hd,sl,lt⟩ := room_disk room hb hr ht hp
  obtain ⟨z,hz⟩ := normalization ha hd
  have hs := le_mul_of_one_le_left L.speed_pos.le hd.base
  exact ⟨z,hz,fun j => Series.root_small hz.root lt sl (j+1),hs.trans lt.le⟩

/-- The iid version needs no terminal estimate. Coefficients are read
    at the left edge. The mean-zero estimate need only hold on masks. -/
theorem normalized_renewal (hz : Prepared L a η β z) (hn : 8 ≤ n)
    (hw : WindowLaw (homogeneous p d) L w c (n+1)) (shift : Shift w n τ)
    (meanAt : ∀ k ≤ n, mean (productLaw (homogeneous p d))
      (fun x => piece (w x) (n+1) 0 k) = a k)
    (F : ℕ → Stream C d → R) (hf : ∀ x, F n (x ∘ τ) = F (n+1) x)
    (h : ∀ j, n ≤ j → j ≤ n+1 → EndsAt I (F j) j l D)
    (room : Room β G σ κ η) (hb : 64*β ≤ σ) (hl : (l:ℝ) ≤ κ*n)
    (hC : (Fintype.card C : ℝ) ≤ exp G) (ha : 1/L.a ≤ exp G)
    (hr : L.ratio ≤ exp (-σ)) (ht : L.total ≤ exp (η/2))
    (hA : 1 ≤ A) (hd : D ≤ A * exp (η*n)) (hδ : 0 ≤ δ) (hδ' : δ ≤ A*exp (-β*n))
    (test : ∀ j, n ≤ j → j ≤ n+1 →
      Tests (gap (homogeneous p d) (n/2) T) (symbols d j c) (3*l+retained κ n) δ)
    (hT : ∀ f, ‖T f‖ ≤ l1 (productLaw (homogeneous p d)) f) :
    ‖T (observed z I (F (n+1)) w (n+1)) - T (observed z I (F n) w n)‖ ≤
      2 * constant (amp A η) η * exp (-η*n) := by
  obtain ⟨hj,_,hq⟩ := room_bounds room hb
  have hc := normalized_coeff p shift meanAt z
  have hN := h (n+1) (by omega) le_rfl
  have tail := terminal_comparison hw hc shift F hf hN (show n/2+n/4 ≤ n by omega)
    hz.rate hq hj.le hz.scalar.bound (fun j _ => hz.small j)
  have he := terminal_rate room hn hl ht hA hj.le le_rfl hN.nonneg hd (exp_pos (-32*β)) le_rfl
  have big := amp_le hA η
  exact conditional_renewal hn hw F h room hl hC ha hr ht (hA.trans big)
    hj.le le_rfl hz.scalar.bound
    (hd.trans (mul_le_mul_of_nonneg_right big (exp_pos _).le))
    (tailError_nn _ _ _ _ _ hj.le hN.nonneg (exp_pos _)) he tail hδ
    (hδ'.trans (mul_le_mul_of_nonneg_right big (exp_pos _).le)) test hT

end Scan

end FlagRecovery.Pressure
