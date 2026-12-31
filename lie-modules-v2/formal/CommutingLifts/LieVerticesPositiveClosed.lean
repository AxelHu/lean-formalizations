module
public import CommutingLifts.LieVerticesPositivePair
public import CommutingLifts.LieVerticesPositiveSixteen
public import CommutingLifts.LieVerticesHigherBarModel

/-!
# The rank-two twist on the ordinary bar complex in all positive degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting

variable {G : Type} [Group G] [Fintype G]

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsPrincipalIdealRing R]
    {a : ℕ} (h : Source.Elementary G p)

theorem positive_injective : Function.Injective positive := by
  intro f g he
  funext i
  have ht := congrArg (coeff (i+1)) he
  rw [read_positive,read_positive] at ht
  exact_mod_cast ht

def rank_two (ha : height p G = 2) (χ : G →* Rˣ) (hn : χ ≠ 1)
    {ζ : R} (hz : IsPrimitiveRoot ζ p) (i : ℕ) :
    (Bar.ordinary R G).H (twistBy (h.translation R) χ) (i+1) ≃ₗ[R]
    Higher.Powers.Blocks (p : R) (1-ζ) (firstColumn i) (secondColumn p i) := by
  apply Classical.choice
  obtain ⟨f,g,hf,hg,hiso⟩ := both h (a := 1) ha χ hn hz
  have he := positive_injective (hf.trans (pair p).1.symm)
  have hd := positive_injective (hg.trans (pair p).2.symm)
  subst f g
  exact ⟨(Bar.iso _ _).trans (hiso i).some⟩

theorem odd (p t : ℕ) :
    (firstColumn (2*t),secondColumn p (2*t)) = (1,t) := by
  unfold firstColumn secondColumn
  simp

theorem even (p t : ℕ) :
    (firstColumn (2*t+1),secondColumn p (2*t+1)) = (0,t+p) := by
  unfold firstColumn secondColumn
  have he : (2*t+1)%2 = 1 := by omega
  have hd : (2*t+1)/2 = t := by omega
  simp [he,hd]

def rank_two_dyadic (d : Source.Elementary G 2) (ha : height 2 G = 2)
    (χ : G →* Rˣ) (hn : χ ≠ 1) (i : ℕ) :
    (Bar.ordinary R G).H (twistBy (d.translation R) χ) (i+1) ≃ₗ[R]
      (Fin ((i+1)/2 + 1) → Reduction (2 : R) R) := by
  apply Classical.choice
  obtain ⟨u,hu,hiso⟩ := merged d (a := 1) ha χ hn
  have eq : u = (fun n => firstColumn n + secondColumn 2 n) := by
    apply positive_injective
    rw [add_columns,(pair 2).1,(pair 2).2,total,hu]
  have he : (i+1)/2 + 1 = u i := by
    simp only [eq,firstColumn,secondColumn]
    split_ifs <;> omega
  rw [he]
  exact ⟨(Bar.iso _ _).trans (hiso i).some⟩

theorem six :
    (List.range 6).map (fun i => (firstColumn i,secondColumn 3 i)) =
    [(1,0),(0,3),(1,1),(0,4),(1,2),(0,5)] := by decide

def bar_sixteen (S : Sylow 2 (Sn 16)) :
    (Bar.ordinary ℤ S).H (Norms.sub (lieRep ℤ 16) S.toSubgroup) 1 ≃ₗ[ℤ]
      (Fin 16585 → ZMod 2) :=
  (Bar.iso _ _).trans (sixteen S)

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
