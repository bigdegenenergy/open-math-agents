import OMAStatements.S_oeis_a387385

open OMA.S_oeis_a387385

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro hPTC parts _ hadm
  obtain ⟨t, ht⟩ := (hPTC (offsets parts) hadm).nonempty
  have h0 : 0 ∈ offsets parts := by
    cases parts <;> simp [offsets]
  have hne : (starts parts).Nonempty := ⟨t, by simpa using ht 0 h0, ht⟩
  have hmem : entry parts ∈ starts parts := Nat.sInf_mem hne
  exact ⟨⟨hmem, fun _ ha => Nat.sInf_le ha⟩, hmem.1⟩
