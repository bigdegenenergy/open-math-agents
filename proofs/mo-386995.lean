import OMAStatements.S_mo_386995

open OMA.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  intro S _ hN hL hR
  obtain ⟨a⟩ := hN
  obtain ⟨e, he⟩ := (hR a).2 a
  change e * a = a at he
  have hl (x : S) : e * x = x := by
    obtain ⟨z, hz⟩ := (hL a).2 x
    change a * z = x at hz
    rw [← hz, ← mul_assoc, he]
  have hr (x : S) : x * e = x := by
    apply (hR e).1
    change (x * e) * e = x * e
    rw [mul_assoc, hl e]
  refine ⟨e, fun x => ⟨hl x, hr x⟩, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (hL x).2 e
  change x * y = e at hy
  refine ⟨y, hy, ?_⟩
  apply (hL x).1
  change x * (y * x) = x * e
  rw [← mul_assoc, hy, hl x, hr x]
