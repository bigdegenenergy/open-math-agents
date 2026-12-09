import OMAStatements.S_wpc_bloch_kato_l_values

open OMA.S_wpc_bloch_kato_l_values

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_bloch_kato_l_values.main) := by
  intro h
  let M : Motive ℚ := {
    L := fun _ => 1
    vanishingOrder := fun _ => 0
    selmerRank := fun _ => 1
    globalRank := fun _ => 0
    leadingCoefficient := fun _ => 1
    period := 1
    regulator := 1
    tamagawa := 1
    torsion := 1 }
  have hh := (h ℚ M 0).1
  norm_num [OrderFormula, M] at hh
