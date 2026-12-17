import OMAStatements.S_mo_260008

open OMA.S_mo_260008

namespace OMA.P_mo_260008

def enc : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, α => 2 * enc m (fun i => α (i + 1)) + (if α 0 then 1 else 0)

def dec : Nat → Nat → Bool
  | N, 0 => N % 2 == 1
  | N, i + 1 => dec (N / 2) i

theorem dec_zero : ∀ i, dec 0 i = false := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih => simp only [dec]; exact ih

theorem enc_lt : ∀ m α, enc m α < 2 ^ m := by
  intro m
  induction m with
  | zero => intro α; simp [enc]
  | succ m ih =>
    intro α
    have h := ih (fun i => α (i + 1))
    simp only [enc, Nat.pow_succ]
    split <;> omega

theorem dec_enc : ∀ m α i, i < m → dec (enc m α) i = α i := by
  intro m
  induction m with
  | zero => intro α i h; omega
  | succ m ih =>
    intro α i h
    cases i with
    | zero =>
      simp only [enc, dec]
      cases h0 : α 0 <;> simp <;> omega
    | succ j =>
      simp only [enc, dec]
      have e : (2 * enc m (fun i => α (i + 1)) + (if α 0 then 1 else 0)) / 2
          = enc m (fun i => α (i + 1)) := by split <;> omega
      rw [e]
      exact ih (fun i => α (i + 1)) j (by omega)

theorem dec_high : ∀ m N, N < 2 ^ m → ∀ i, m ≤ i → dec N i = false := by
  intro m
  induction m with
  | zero =>
    intro N hN i _
    have : N = 0 := by simp at hN; omega
    subst this; exact dec_zero i
  | succ m ih =>
    intro N hN i hi
    cases i with
    | zero => omega
    | succ j =>
      simp only [dec]
      apply ih
      · rw [Nat.pow_succ] at hN; omega
      · omega

theorem enc_congr : ∀ m α β, (∀ i, i < m → α i = β i) → enc m α = enc m β := by
  intro m
  induction m with
  | zero => intro α β _; rfl
  | succ m ih =>
    intro α β h
    simp only [enc]
    rw [ih (fun i => α (i + 1)) (fun i => β (i + 1)) (fun i hi => h (i + 1) (by omega)),
      h 0 (by omega)]

theorem enc_dec : ∀ m N, N < 2 ^ m → enc m (dec N) = N := by
  intro m
  induction m with
  | zero => intro N hN; simp at hN; simp [enc]; omega
  | succ m ih =>
    intro N hN
    simp only [enc]
    have e : (fun i => dec N (i + 1)) = dec (N / 2) := by
      funext i; simp only [dec]
    rw [e, ih (N / 2) (by rw [Nat.pow_succ] at hN; omega)]
    simp only [dec]
    by_cases h : N % 2 = 1 <;> simp [h] <;> omega

theorem xorList_congr : ∀ k f g, (∀ j, j < k → f j = g j) → xorList k f = xorList k g := by
  intro k
  induction k with
  | zero => intro f g _; rfl
  | succ k ih =>
    intro f g h
    simp only [xorList]
    rw [ih f g (fun j hj => h j (by omega)), h k (by omega)]

theorem card_closed (n : Nat) : HasCard (IsH1Class n 0) (2 ^ n) := by
  refine ⟨enc n, dec, ?_, ?_⟩
  · intro α hα
    refine ⟨enc_lt n α, ?_⟩
    funext i
    by_cases hi : i < n
    · exact dec_enc n α i hi
    · rw [dec_high n _ (enc_lt n α) i (by omega), hα.1 i (by omega)]
  · intro N hN
    refine ⟨⟨fun i hi => dec_high n N hN i (by omega), rfl⟩, enc_dec n N hN⟩

theorem card_punct (n k : Nat) : HasCard (IsH1Class n (k + 1)) (2 ^ (n + k)) := by
  let D : Nat → (Nat → Bool) := fun N i =>
    if i = n + k then xorList k (fun j => dec N (n + j)) else dec N i
  refine ⟨enc (n + k), D, ?_, ?_⟩
  · intro α hα
    refine ⟨enc_lt _ α, ?_⟩
    funext i
    simp only [D]
    split
    · rename_i hi
      subst hi
      have hc := hα.2
      simp only [coboundary1, xorList] at hc
      rw [xorList_congr k (fun j => dec (enc (n + k) α) (n + j)) (fun j => α (n + j))
        (fun j hj => dec_enc _ α _ (by omega))]
      revert hc
      cases xorList k (fun j => α (n + j)) <;> cases α (n + k) <;> simp
    · rename_i hi
      by_cases hlt : i < n + k
      · exact dec_enc _ α i hlt
      · rw [dec_high _ _ (enc_lt _ α) i (by omega), hα.1 i (by omega)]
  · intro N hN
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [D]
      rw [if_neg (by omega)]
      exact dec_high _ N hN i (by omega)
    · simp only [coboundary1, xorList]
      rw [xorList_congr k (fun j => D N (n + j)) (fun j => dec N (n + j))
        (fun j hj => by simp only [D]; rw [if_neg (by omega)])]
      simp only [D, if_pos rfl]
      cases xorList k (fun j => dec N (n + j)) <;> rfl
    · rw [enc_congr (n + k) (D N) (dec N) (fun i hi => by simp only [D]; rw [if_neg (by omega)])]
      exact enc_dec _ N hN

theorem e2 (n k : Nat) : (2 - eulerChar n k).toNat = n + k := by
  unfold eulerChar; omega

theorem e1 (n k : Nat) : (1 - eulerChar n (k + 1)).toNat = n + k := by
  unfold eulerChar; omega

end OMA.P_mo_260008

open OMA.P_mo_260008 in
theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨α, _, h⟩
    simp [coboundary1, xorList] at h
  · rw [e2 n 0]; exact card_closed n
  · intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e1 n k', e2 n (k' + 1), e1 n (k' + 1)]
    refine ⟨?_, card_punct n k', ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => i == n + k', ?_, ?_⟩
      · intro i hi; simp; omega
      · simp only [coboundary1, xorList]
        rw [xorList_congr k' (fun j => (n + j == n + k')) (fun _ => false)
          (fun j hj => by simp; omega)]
        have : ∀ m, xorList m (fun _ => false) = false := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp only [xorList, ih]; rfl
        rw [this]; simp
    · rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    · rw [← Nat.add_assoc, Nat.pow_succ]
      have := Nat.two_pow_pos (n + k')
      omega
    · intro α hα
      refine ⟨?_, ?_⟩
      · intro i hi; simp only [restrictClass]; rw [if_neg (by omega)]
      · simp only [coboundary1]
        rw [xorList_congr _ (fun j => restrictClass n α (n + j)) (fun _ => false)
          (fun j hj => by simp only [restrictClass]; rw [if_neg (by omega)])]
        have : ∀ m, xorList m (fun _ => false) = false := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp only [xorList, ih]; rfl
        exact this _
    · intro α β hα hβ h
      funext i
      by_cases hi : i < n
      · have := congrFun h i
        simp only [restrictClass, if_pos hi] at this
        exact this
      · rw [hα.1 i (by omega), hβ.1 i (by omega)]
    · rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
  · intro β hβ
    have hn : β n = false := by
      have := hβ.2
      simp only [coboundary1, xorList] at this
      simpa using this
    refine ⟨β, ⟨?_, rfl⟩, ?_⟩
    · intro i hi
      by_cases h : i = n
      · subst h; exact hn
      · exact hβ.1 i (by omega)
    · funext i
      simp only [restrictClass]
      split
      · rfl
      · rename_i hi
        by_cases h : i = n
        · subst h; exact hn.symm
        · exact (hβ.1 i (by omega)).symm
  · rw [e1 n 0, e2 n 0]
