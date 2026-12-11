import OMAStatements.S_arxiv_1911_12787

open OMA.S_arxiv_1911_12787

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12787.main := by
  intro N r n _ _ X hX i
  apply LinearMap.ext
  intro v
  apply hX.1 i
  simpa only [LinearMap.zero_apply, map_zero, LinearMap.comp_apply] using
    LinearMap.congr_fun (X.zeroComposition i) v
