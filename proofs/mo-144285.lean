import OMAStatements.S_mo_144285

open OMA.S_mo_144285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  have at_two := h 2 (1 / 16) Nat.prime_two (by norm_num)
    (by norm_num [modelDenominator, eulerDenominator])
    (by norm_num [modelDenominator, eulerDenominator, reflect])
  norm_num [zetaQuotient, goodDenominator, modelDenominator, eulerDenominator, reflect] at at_two
