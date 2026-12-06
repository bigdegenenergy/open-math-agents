import OMAStatements.S_mo_123340

open OMA.S_mo_123340

namespace OMA.P_mo_123340

theorem source_le_target (e : Edge) : source e ≤ target e := by
  induction e with
  | nil => simp [source, target]
  | cons a e ih =>
    simp only [source, target, List.length_cons, List.map_cons, List.sum_cons] at *
    have ha := a.property
    omega

end OMA.P_mo_123340

theorem OMA.solution : type_of% @OMA.S_mo_123340.main := by
  refine ⟨[⟨2, by decide⟩], [⟨1, by decide⟩], rfl, ?_⟩
  rintro ⟨t, h1, h2⟩
  cases t with
  | nil => change ([] : List ℕ) = [1] at h1; contradiction
  | cons a t =>
    simp only [d1, d2, List.map_cons, List.map_nil, List.cons.injEq] at h1 h2
    have h := OMA.P_mo_123340.source_le_target a.val
    omega
