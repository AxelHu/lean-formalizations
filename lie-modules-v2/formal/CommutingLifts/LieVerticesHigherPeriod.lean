module

public import CommutingLifts.LieVerticesHigherInflate

/-!
# The actual cyclic differential on a product representation
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B A M : Type} [CommRing R] [Group G] [Group B] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

def horizontal (ρ : Rep R (G × B) A) : Rep R G A := ρ.comp (MonoidHom.inl G B)
def vertical (ρ : Rep R (G × B) A) : Rep R B A := ρ.comp (MonoidHom.inr G B)

variable (ρ : Rep R (G × B) A)

theorem commute_steps (b : B) : Equivariant (horizontal ρ) (horizontal ρ) (vertical ρ b) := by
  intro g x
  change ρ (1,b) (ρ (g,1) x) = ρ (g,1) (ρ (1,b) x)
  rw [← mul_apply_eq_comp,← map_mul,← mul_apply_eq_comp,← map_mul]
  simp

theorem fixed_iff (x : A) : Fixed ρ x ↔ Fixed (horizontal ρ) x ∧ Fixed (vertical ρ) x := by
  constructor
  · exact fun h => ⟨fun g => h (g,1),fun b => h (1,b)⟩
  rintro ⟨h,k⟩ ⟨g,b⟩
  have he : (g,b) = (g,(1 : B)) * ((1 : G),b) := by simp
  rw [he,map_mul,mul_apply_eq_comp]
  exact (congrArg (ρ (g,1)) (k b)).trans (h g)

def Generates (s : B) : Prop := ∀ b, ∃ n : ℕ, s^n = b

theorem generator_fixed {s : B} (hs : Generates s) {x : A} (hx : vertical ρ s x = x) :
    Fixed (vertical ρ) x := by
  intro b
  obtain ⟨n,rfl⟩ := hs b
  induction n with
  | zero => rw [pow_zero,map_one,one_apply_eq_self]
  | succ n ih => rw [pow_succ,map_mul,mul_apply_eq_comp,hx,ih]

variable [Fintype B] (s : B)

def period : Bool → End R A
  | false => vertical ρ s - LinearMap.id
  | true => ∑ b, vertical ρ b

theorem difference (x : A) : period ρ s false x = vertical ρ s x - x := rfl

theorem norm (x : A) : period ρ s true x = ∑ b, vertical ρ b x :=
  LinearMap.sum_apply _ _ _

theorem period_move (j : Bool) :
    Equivariant (horizontal ρ) (horizontal ρ) (period ρ s j) := by
  intro g x
  cases j with
  | false => rw [difference,difference,commute_steps,map_sub]
  | true =>
    rw [norm,norm,map_sum]
    exact sum_congr rfl fun b _ => commute_steps ρ b g x

theorem period_square (j : Bool) (x : A) : period ρ s (!j) (period ρ s j x) = 0 := by
  cases j with
  | false =>
    rw [Bool.not_false,difference,map_sub,norm,norm]
    simp only [← mul_apply_eq_comp,← map_mul]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight s) (fun b => vertical ρ b x))
  | true =>
    rw [Bool.not_true,difference,norm,map_sum]
    simp only [← mul_apply_eq_comp,← map_mul]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft s) (fun b => vertical ρ b x))

def cyclic : Tensor.Vertical (horizontal ρ) :=
  ⟨period ρ s,period_move ρ s,period_square ρ s⟩

theorem cyclic_start (hs : Generates s) (x : A) :
    Fixed ρ x ↔ Fixed (horizontal ρ) x ∧ (cyclic ρ s).v false x = 0 := by
  rw [fixed_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => sub_eq_zero.mpr (h s),fun h => generator_fixed ρ hs (sub_eq_zero.mp h)⟩

end
end CommutingLifts.LieVertices.Higher
