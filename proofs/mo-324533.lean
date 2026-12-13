import OMAStatements.S_mo_324533

open OMA.S_mo_324533
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_324533.main := by
  intro M _ _ μ _ Φ hΦ G hG hfin hsub U hU hUne hcollar
  have himage : μ (Φ '' G) = μ G := by
    simpa only [Φ.preimage_image] using (hΦ.measure_preimage_equiv (Φ '' G)).symm
  have hzero : μ (Φ '' G \ G) = 0 := by
    rw [measure_sdiff hsub hG.nullMeasurableSet hfin.ne, himage, tsub_self]
  exact (not_le_of_gt (hU.measure_pos μ hUne)) (hzero ▸ measure_mono hcollar)
