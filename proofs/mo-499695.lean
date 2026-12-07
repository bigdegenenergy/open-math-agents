import OMAStatements.S_mo_499695

open OMA.S_mo_499695

namespace OMA.P_mo_499695

lemma baire : Cardinal.mk (ℕ → ℕ) = Cardinal.continuum := by
  rw [Cardinal.mk_arrow]; simp [Cardinal.aleph0_power_aleph0]

lemma char_le (P : Set (ℕ → ℕ) → Prop) (X : Set (ℕ → ℕ)) (h : ¬ P X) :
    characteristic P ≤ Cardinal.mk X :=
  csInf_le' ⟨X, h, rfl⟩

lemma char_le_c (P : Set (ℕ → ℕ) → Prop) (h : ¬ P Set.univ) :
    characteristic P ≤ Cardinal.continuum :=
  (char_le P _ h).trans (by rw [Cardinal.mk_univ, baire])

lemma old_iff (P : Set (ℕ → ℕ) → Prop) (h : ¬ P Set.univ) :
    Old P ↔ characteristic P = Cardinal.continuum := by
  constructor
  · intro hO
    apply le_antisymm (char_le_c P h)
    unfold characteristic
    refine le_csInf ⟨Cardinal.mk (Set.univ : Set (ℕ → ℕ)), Set.univ, h, rfl⟩ ?_
    rintro k ⟨X, hX, rfl⟩
    by_contra hlt
    exact hX (hO X (not_le.mp hlt))
  · intro hc X hX
    by_contra hP
    have := char_le P X hP
    rw [hc] at this
    exact absurd hX (not_lt.mpr this)

lemma char_lt (m : Cardinal) (hm : m < Cardinal.continuum) :
    characteristic (fun X => Cardinal.mk X < m) = m := by
  obtain ⟨Y, -, hY⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (show m ≤ Cardinal.mk (Set.univ : Set (ℕ → ℕ)) by rw [Cardinal.mk_univ, baire]; exact hm.le)
  have hYn : ¬ (fun X : Set (ℕ → ℕ) => Cardinal.mk X < m) Y := by
    show ¬ (Cardinal.mk Y < m)
    rw [hY]
    exact lt_irrefl m
  apply le_antisymm
  · exact csInf_le' ⟨Y, hYn, hY⟩
  · unfold characteristic
    refine le_csInf ⟨m, Y, hYn, hY⟩ ?_
    rintro c ⟨X, hX, rfl⟩
    exact not_lt.mp hX

lemma not_dom : ¬ Dominated Set.univ := by
  rintro ⟨f, hf⟩
  have := hf (fun n => f n + 1) trivial
  apply Set.infinite_univ (α := ℕ)
  convert this using 1
  ext n
  simp

end OMA.P_mo_499695

open OMA.P_mo_499695 in
theorem OMA.solution : type_of% @OMA.S_mo_499695.main := by
  refine ⟨fun P h => old_iff P h, ?_, ?_, old_iff Dominated not_dom⟩
  · intro P Q hP hQ
    refine ⟨?_, ?_⟩
    · rw [old_iff P hP, old_iff Q hQ]
      constructor
      · intro himp
        by_cases hc : characteristic P = Cardinal.continuum
        · exact Or.inr (himp hc)
        · exact Or.inl (lt_of_le_of_ne (char_le_c P hP) hc)
      · rintro (h1 | h2) h3
        · exact absurd h3 (ne_of_lt h1)
        · exact h2
    · intro hle hOP
      rw [old_iff P hP] at hOP
      rw [old_iff Q hQ]
      exact le_antisymm (char_le_c Q hQ) (hOP ▸ hle)
  · intro k l hkl hlc
    have hPu : ¬ (fun X : Set (ℕ → ℕ) => Cardinal.mk X < l) Set.univ := by
      show ¬ (Cardinal.mk (Set.univ : Set (ℕ → ℕ)) < l)
      rw [Cardinal.mk_univ, baire]
      exact not_lt.mpr hlc.le
    have hQu : ¬ (fun X : Set (ℕ → ℕ) => Cardinal.mk X < k) Set.univ := by
      show ¬ (Cardinal.mk (Set.univ : Set (ℕ → ℕ)) < k)
      rw [Cardinal.mk_univ, baire]
      exact not_lt.mpr (hkl.trans hlc).le
    refine ⟨fun X => Cardinal.mk X < l, fun X => Cardinal.mk X < k, fun X => Iff.rfl,
      fun X => Iff.rfl, hPu, hQu, char_lt l hlc, char_lt k (hkl.trans hlc), ?_, ?_⟩
    · intro hO
      have := (old_iff _ hPu).mp hO
      rw [char_lt l hlc] at this
      exact absurd this hlc.ne
    · rw [char_lt l hlc, char_lt k (hkl.trans hlc)]
      exact not_le.mpr hkl
