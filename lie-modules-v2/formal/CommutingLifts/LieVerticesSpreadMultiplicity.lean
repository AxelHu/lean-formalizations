module
public import CommutingLifts.LieVerticesSpreadCount
public import CommutingLifts.LieVerticesSpreadLocal

/-!
# The modular multiplicity formula at the full quotient of a permutation p-group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Norms NormChange IndFixed Deflation
namespace Spread

variable {n p : ℕ} [Fact p.Prime] {T : Type} [Group T] {H : Subgroup (Sn n)}
    (φ : H →* T) (hφ : Function.Surjective φ)

open Flags.Partition Counting

set_option maxHeartbeats 560000 in
theorem modular_count [Fintype T] (K : Type) [Field K] [CharP K p] (hn : 1 ≤ n) (hg : IsPGroup p H) :
    ∃ (I : Type) (_ : Fintype I) (V : I → Subgroup H)
      (h : ∀ i, Supported (V i) (Letter n) p),
      Copies p (Letter n) V (localSize p n) ∧
      Nonempty (LieLattice.copies (A := ↥(imageSpace K φ))
        (fun i => image φ (elementary (h i))) K
        (imageRep K φ hφ) (fun i => occurrences p φ (V i))) := by
  let := overField K p
  let := LieLattice.local_lie p n
  obtain ⟨I,fi,V,h,hc,⟨D⟩⟩ := on_pgroup φ hφ hn hg
  refine ⟨I,fi,V,h,hc,?_⟩
  exact norm_count p φ hφ (G := ↥H) (T := T)
    (A := ↥(integralLie n)) (L := ↥(ideal (element (Zp p) n)))
    (S := K) (B := ↥(ideal (element K n))) (ρ := model ℤ H)
    (ρl := model (Zp p) H) (ρS := model K H) (localLie p n) (toLie K n)
    (model_local (p := p) H) (model_move K H) (kernel_cover φ hn) (lie_base K hn)
    (Q := fun i => (V i).map φ) (fun i => image φ (elementary (h i)))
    (m := fun i => occurrences p φ (V i)) D

end Spread

end LieVertices

end
end CommutingLifts
