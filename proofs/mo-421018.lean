import OMAStatements.S_mo_421018

open OMA.S_mo_421018

theorem OMA.solution : type_of% @OMA.S_mo_421018.main := by
  intro 𝕜 E _ _ _ H1 H2 h21 A B A2 hB hA2 hsym hsurj v hex
  obtain ⟨vstar, hv⟩ := hex
  obtain ⟨p, hp⟩ := hsurj vstar
  have key : ∀ u : H2, inner 𝕜 (v - (B p : E)) (A2 u) = 0 := by
    intro u
    rw [inner_sub_left, hv u, ← hp, hA2 p, ← hB u, hA2 u, hsym, sub_self]
  obtain ⟨q, hq⟩ := hsurj (v - (B p : E))
  have h0 := key q
  rw [hq] at h0
  have h1 : v - (B p : E) = 0 := inner_self_eq_zero.mp h0
  have h2 : v = (B p : E) := sub_eq_zero.mp h1
  rw [h2]
  exact (B p).property
