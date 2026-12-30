theorem IntegrableWords.no_gap [Countable A] (d : IntegrableWords p S)
    (dim : Module.finrank ℝ E = 1) : ¬ S.gap p := by
  rintro ⟨W,w,lt,strict,bad⟩
  obtain ⟨N,_,⟨c⟩⟩ := d.raw
  obtain ⟨x,hx⟩ := (IntegrableWords.carrier_ae p S).exists
  let e := (stdOrthonormalBasis ℝ E).repr
  have arc := d.arcTest w lt strict
  have tested := Panel.supply d c w arc hx e
  have stop : ArcTest.split (Contact.marker S e) (ArcTest.chart e W) = ⊥ := by
    have small := (Submodule.finrank_lt_finrank_of_lt lt).trans_le (Submodule.finrank_le _)
    rw [dim] at small
    have z := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp small)
    have line : finrank ℝ (Space (Fin (finrank ℝ E))) = 1 :=
      e.toLinearEquiv.finrank_eq.symm.trans dim
    have chart : ArcTest.chart e W = ⊥ := by
      apply bot_unique
      intro y hy
      change e.symm y ∈ W at hy
      rw [z,Submodule.mem_bot] at hy
      rw [Submodule.mem_bot]
      exact e.symm.injective (hy.trans (map_zero _).symm)
    rw [ArcTest.split, Rotor.core, chart, line_rotations line]
    simp
  have eq := Ledger.speed_eq d c stop w lt strict hx tested
  exact bad.ne eq.symm
