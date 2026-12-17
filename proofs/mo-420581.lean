import OMAStatements.S_mo_420581

namespace OMA.P_mo_420581

open OMA.S_mo_420581

private theorem checked_power {G : Type} [Monoid G] [DecidableEq G] {N : ℕ}
    {solver : BoundedLog G N} {t : ℕ} {b h : G} {e : Fin N}
    (he : checkedLog solver t b h = some e) : b ^ e.val = h := by
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp he).2

private theorem attempt_sound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {N : ℕ} (hN : Fintype.card G = N) {solver : BoundedLog G N}
    {candidates : List G} {b₀ g : G} (hb₀ : b₀ ∈ candidates) (hprim : orderOf b₀ = N)
    {t r : ℕ} {b : G} (hout : attempt solver candidates g t = some (b, r)) :
    b ∈ candidates ∧ orderOf b = N ∧ r = orderOf g := by
  obtain ⟨base, hmem, hout⟩ := List.exists_of_findSome?_eq_some hout
  split at hout
  · rename_i hall
    obtain ⟨e, he, hpair⟩ := Option.map_eq_some_iff.mp hout
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall b₀ hb₀)
    have hbase : orderOf base = N := by
      apply Nat.dvd_antisymm
      · rw [← hN]
        exact orderOf_dvd_card
      · rw [← hprim, ← checked_power hd]
        exact orderOf_pow_dvd _
    refine ⟨hmem, hbase, ?_⟩
    rw [← checked_power he, orderOf_pow, hbase]
  · simp at hout

private theorem attempt_complete {G : Type} [Monoid G] [DecidableEq G]
    {N : ℕ} {solver : BoundedLog G N} {candidates : List G} {b₀ g : G} {t : ℕ}
    (hb₀ : b₀ ∈ candidates)
    (hs : ∀ h ∈ g :: candidates, ∃ e, solver t b₀ h = some e ∧ b₀ ^ e.val = h) :
    (attempt solver candidates g t).isSome := by
  have valid (h : G) (hh : h ∈ g :: candidates) : (checkedLog solver t b₀ h).isSome := by
    obtain ⟨e, he, hpow⟩ := hs h hh
    simp [checkedLog, he, hpow]
  have hall : candidates.all (fun h => (checkedLog solver t b₀ h).isSome) = true :=
    List.all_eq_true.mpr fun h hh => valid h (List.mem_cons_of_mem _ hh)
  apply List.findSome?_isSome_iff.mpr
  exact ⟨b₀, hb₀, by simpa [hall] using valid g (List.mem_cons_self)⟩

private theorem throughRound_sound {α : Type} (probe : ℕ → Option α) (k : ℕ) {a : α}
    (h : throughRound probe k = some a) : ∃ t, probe t = some a := by
  induction k with
  | zero => exact ⟨1, h⟩
  | succ k ih =>
    cases hprev : throughRound probe k with
    | none => exact ⟨2 ^ (k + 1), by simpa only [throughRound, hprev, Option.orElse_none] using h⟩
    | some b =>
      have he : b = a := by simpa only [throughRound, hprev, Option.orElse_some, Option.some.injEq] using h
      subst a
      exact ih hprev

private theorem throughRound_complete {α : Type} (probe : ℕ → Option α) (k : ℕ)
    (h : (probe (2 ^ k)).isSome) : (throughRound probe k).isSome := by
  cases k with
  | zero => simpa [throughRound] using h
  | succ k =>
    cases hprev : throughRound probe k with
    | none => simpa only [throughRound, hprev, Option.orElse_none] using h
    | some b => simp only [throughRound, hprev, Option.orElse_some, Option.isSome_some]

private theorem sum_budgets (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ((2 : ℕ) ^ i + 1)) ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < (2 : ℕ) ^ k := by positivity
    rw [pow_succ (2 : ℕ) k]
    omega

private theorem totalBudget_bound (m T : ℕ) (hT : 0 < T) :
    totalBudget m (T.log2 + 1) ≤ 8 * m * (m + 1) * T := by
  have hpow : 2 ^ T.log2 ≤ T := (Nat.le_log2 (ne_of_gt hT)).mp le_rfl
  calc
    totalBudget m (T.log2 + 1) ≤ m * (m + 1) * (4 * 2 ^ (T.log2 + 1)) :=
      Nat.mul_le_mul_left _ (sum_budgets _)
    _ ≤ m * (m + 1) * (8 * T) := by
      apply Nat.mul_le_mul_left
      rw [pow_succ]
      omega
    _ = 8 * m * (m + 1) * T := by ring

end OMA.P_mo_420581

open OMA.S_mo_420581 OMA.P_mo_420581 in
theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro p n hp hn F fieldF finiteF eqF hF solver candidates b₀ hb₀ hprim g
  have hN : Fintype.card Fˣ = p ^ n - 1 := by rw [Fintype.card_units, hF]
  constructor
  · intro k b r hr
    obtain ⟨t, ht⟩ := throughRound_sound _ k hr
    obtain ⟨hb, hbprim, rfl⟩ := attempt_sound hN hb₀ hprim ht
    refine ⟨hb, hbprim, ⟨⟨orderOf_pos g, pow_orderOf_eq_one g⟩, ?_⟩, Iff.rfl⟩
    exact fun _ hx hp => orderOf_le_of_pow_eq_one hx hp
  · intro T hT hsolver
    let k := T.log2 + 1
    have hcut : T ≤ 2 ^ k := le_of_lt ((Nat.log2_lt (ne_of_gt hT)).mp (Nat.lt_succ_self _))
    have hsuccess := throughRound_complete _ k (attempt_complete hb₀ (hsolver _ hcut))
    obtain ⟨⟨b, r⟩, hbr⟩ := Option.isSome_iff_exists.mp hsuccess
    exact ⟨k, b, r, hbr, totalBudget_bound _ T hT⟩
