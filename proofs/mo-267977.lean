import OMAStatements.S_mo_267977

open OMA.S_mo_267977

namespace OMA.P_mo_267977

lemma prime_subset {H : Type} [Monoid H] {I : Set H}
    (hI : IsPrimeIdeal H I) : I ⊆ nonunits H := by
  intro x hx
  rw [mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : (1 : H) ∈ I := by
    simpa using hI.1 (u : H) hx (↑u⁻¹ : H)
  apply hI.2.1
  apply Set.eq_univ_of_forall
  intro y
  simpa using hI.1 1 h1 y

lemma prime_superset {H : Type} [Monoid H] {I : Set H} {k : ℕ}
    (hI : IsPrimeIdeal H I) (hk : powSet H (nonunits H) k ⊆ I) :
    nonunits H ⊆ I := by
  intro x hx
  by_contra h
  have hpow : ∀ n : ℕ, x ^ n ∉ I := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      intro h1
      apply hI.2.1
      apply Set.eq_univ_of_forall
      intro y
      simpa using hI.1 1 h1 y
    | succ n ih =>
      rw [pow_succ]
      exact hI.2.2 _ _ ih h
  apply hpow k
  apply hk
  exact ⟨fun _ => x, fun _ => hx, by rw [List.ofFn_const, List.prod_replicate]⟩

lemma bound (H : Type) [Monoid H] (k : ℕ) : coheight H k ≤ 1 := by
  unfold coheight
  apply sSup_le
  rintro l ⟨n, rfl, p, hp, hm, hprime⟩
  have hn : n ≤ 1 := by
    by_contra h
    have hn2 : 2 ≤ n := by omega
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hi : (0 : Fin (n + 1)) < i.succ := by
      change 0 < 1
      decide
    have hij : i.succ < j.succ := by
      change 1 < 2
      decide
    have hsub : powSet H (nonunits H) k ⊆ p i.succ := by
      rw [← hp]
      exact le_of_lt (hm hi)
    have hni : nonunits H ⊆ p i.succ :=
      prime_superset (hprime i) hsub
    have hnj : p j.succ ⊆ nonunits H := prime_subset (hprime j)
    exact (not_le_of_gt (hm hij)) (hnj.trans hni)
  exact_mod_cast hn

end OMA.P_mo_267977

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  constructor
  · intro H _ k _
    exact OMA.P_mo_267977.bound H k
  · intro H _
    constructor
    rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ z ⟨hiz, hzj⟩
    have hz : z ≤ 1 := hzj.trans (OMA.P_mo_267977.bound H j.val)
    rcases ENat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h
    · exact ⟨i, le_antisymm hiz (by simpa [h] using (bot_le : 0 ≤ coheight H i.val))⟩
    · exact ⟨j, le_antisymm (by simpa [h] using OMA.P_mo_267977.bound H j.val) hzj⟩
