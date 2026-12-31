module

public import CommutingLifts.LieVerticesAffineRegularOrbit

/-!
# Regularity passes from a smaller chart to the paired module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

section

variable {P G : Type} [Lattice P] [OrderBot P] [Geometry P] [Fintype P]
    {E H Y E' H' Y' : P}

theorem reads_transfer (R : Type) [CommRing R] (m : G → Move P)
    (he : ∀ g, (m g).e E = E) (hh : ∀ g, (m g).e H = H) (hy : ∀ g, (m g).e Y = Y)
    (he' : ∀ g, (m g).e E' = E') (hh' : ∀ g, (m g).e H' = H') (hy' : ∀ g, (m g).e Y' = Y')
    (e : E = E') (h : H = H') (y : Y = Y')
    (hr : Reads (fun g => (m g).transport R (he g) (hh g) (hy g))) :
    Reads (fun g => (m g).transport R (he' g) (hh' g) (hy' g)) := by
  subst E' H' Y'
  exact hr

end

open Module Submodule OrderDual Relative.Primal

variable {K V W U : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module K V] [Module K W] [Module K U]

namespace Chart.Action

variable [FiniteDimensional K W] [FiniteDimensional K V] [FiniteDimensional K U]
    {s : Chart K W V} (A : s.Action)
    (R : Type) [CommRing R] [Fintype (Space K W)]

/-- The row and column of the base chart are preserved by the smaller GL.
The nested block is the same pair of modules one dimension lower. -/
theorem step (e : V ≃ₗ[K] K × U) (hd : 0 < dim s.H)
    (hr : Reads ((A.shrink e).op R)) : Reads (A.op R) := by
  let o := s.pair e
  let m (d : U ≃ₗ[K] U) := A.move (stabilizer e d)
  have he (d : U ≃ₗ[K] U) : (m d).e s.H = s.H := A.middle _
  have hh (d : U ≃ₗ[K] U) : (m d).e o.2.val = o.2.val := A.col_move e e d
  have hy (d : U ≃ₗ[K] U) :
      (m d).e (next s.H s.Y o.1.val) = next s.H s.Y o.1.val :=
    (m d).map_next (he d) (A.base (stabilizer e d)) (A.row_move e e d)
  let res (d : U ≃ₗ[K] U) : Block R o ≃ₗ[R] Block R o :=
    (m d).transport R (he d) (hh d) (hy d)
  have hs : Reads res :=
    reads_transfer R m (A.shrink e).high (A.shrink e).middle (A.shrink e).base
      he hh hy (s.child_E e) rfl (s.child_Y e) hr
  have hr' (d : U ≃ₗ[K] U) (T : Hom R s.E s.H s.Y) :
      block R s.cut s.point o (A.op R (stabilizer e d) T) =
        res d (block R s.cut s.point o T) :=
    (m d).block_pull R (A.high (stabilizer e d)) (he d) (A.base (stabilizer e d))
      s.cut s.point s.cut s.point o o (A.row_move e e d) (A.col_move e e d) T
  obtain ⟨f,hf,hg⟩ := s.atlas e
  let n (i : Pair s.E s.H s.Y) := A.move (bridge e (f i) 1)
  have rr (i) : (n i).e o.1.val = i.1.val :=
    (A.row_move e (f i) 1).trans (congrArg (fun j => j.1.val) (hf i))
  have cc (i) : (n i).e o.2.val = i.2.val :=
    (A.col_move e (f i) 1).trans (congrArg (fun j => j.2.val) (hf i))
  let x (i) : Block R i ≃ₗ[R] Block R o :=
    (n i).transport R (A.middle (bridge e (f i) 1)) (cc i)
      ((n i).map_next (A.middle (bridge e (f i) 1)) (A.base (bridge e (f i) 1)) (rr i))
  have ht (i) (T : Hom R s.E s.H s.Y) :
      block R s.cut s.point o (A.op R (bridge e (f i) 1) T) =
        x i (block R s.cut s.point i T) :=
    (n i).block_pull R (A.high (bridge e (f i) 1)) (A.middle (bridge e (f i) 1))
      (A.base (bridge e (f i) 1)) s.cut s.point s.cut s.point o i (rr i) (cc i) T
  apply advance (A.op R) (blocks R s.cut s.point hd) o res hs _ hg x
  intro i d T
  change block R s.cut s.point o (A.op R (bridge e (f i) d) T) =
    res d (x i (block R s.cut s.point i T))
  rw [bridge_mul,A.op_mul,hr',ht]

end Chart.Action

end
end CommutingLifts.LieVertices.AffineRegular
