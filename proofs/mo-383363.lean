import OMAStatements.S_mo_383363

open OMA.S_mo_383363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383363.main) := by
  classical
  rintro ⟨k, hk, hnt, surj⟩
  letI : CommRing k := hk
  letI : Nontrivial k := hnt
  obtain ⟨f, hf⟩ := surj (PowerSeries.mk fun n => LaurentPolynomial.T (R := k) (-(n : ℤ)))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (f.coeff.support.image Int.natAbs)
  have hz : f.coeff (-(n : ℤ)) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hm
    apply hn
    simpa using Finset.mem_image_of_mem Int.natAbs hm
  have he := congrArg (fun p : PowerSeries (LaurentPolynomial k) =>
    (PowerSeries.coeff n p).coeff (-(n : ℤ))) hf
  simp [canonicalMap, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapRange_apply, hz] at he
