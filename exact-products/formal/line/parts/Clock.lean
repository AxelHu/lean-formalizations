theorem clock : Integrable (fun x => -Real.log (S.ρ (x 0))) p.μ := by
  obtain ⟨_,_,⟨b⟩⟩ := d.raw
  exact ⟨((measurable_of_countable (fun i => -Real.log (S.ρ i))).comp
    (measurable_pi_apply 0)).aestronglyMeasurable,b.loss⟩
