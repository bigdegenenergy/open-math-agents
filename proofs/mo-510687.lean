import OMAStatements.S_mo_510687
import Mathlib

open OMA.S_mo_510687

namespace OMA.P_mo_510687

lemma addCap (n a b : Nat) : min (min a n + b) n = min (a + b) n := by omega

lemma mulCap (n a b : Nat) : min (min a n * b) n = min (a * b) n := by
  by_cases h : a ≤ n
  · rw [min_eq_left h]
  · cases b with
    | zero => simp
    | succ b =>
      have hn : n ≤ n * (b + 1) := by rw [Nat.mul_succ]; omega
      have ha : n ≤ a * (b + 1) :=
        hn.trans (Nat.mul_le_mul_right _ (by omega))
      rw [min_eq_right (by omega : n ≤ a), min_eq_right hn, min_eq_right ha]

lemma addCapRight (n a b : Nat) : min (a + min b n) n = min (a + b) n := by omega

lemma mulCapRight (n a b : Nat) : min (a * min b n) n = min (a * b) n := by
  simpa only [Nat.mul_comm a] using mulCap n b a

lemma allLt (m : Nat) (f : Nat → Bool) :
    boolAllLt m f = true ↔ ∀ v, v < m → f v = true := by
  induction m with
  | zero => simp [boolAllLt]
  | succ m ih =>
    rw [boolAllLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hm⟩ v hv
      by_cases e : v = m
      · simpa [e] using hm
      · exact h v (by omega)
    · exact fun h => ⟨fun v hv => h v (by omega), h m (by omega)⟩

lemma anyLt (m : Nat) (f : Nat → Bool) :
    boolAnyLt m f = true ↔ ∃ v, v < m ∧ f v = true := by
  induction m with
  | zero => simp [boolAnyLt]
  | succ m ih =>
    rw [boolAnyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨v, hv, h⟩ | h)
      · exact ⟨v, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      by_cases e : v = m
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨v, by omega, h⟩

lemma capTerm (env : Nat → Nat) (n : Nat) (t : ArithTerm) :
    evalTermFin n env t = min (evalTermNat env t) n := by
  induction t with
  | var | zero | one => simp [evalTermFin, evalTermNat]
  | add s t hs ht => simp [evalTermFin, evalTermNat, hs, ht, truncAdd, addCap, addCapRight]
  | mul s t hs ht => simp [evalTermFin, evalTermNat, hs, ht, truncMul, mulCap, mulCapRight]

lemma uniformLt (m : Nat) (p : Nat → Nat → Prop)
    (h : ∀ v, v < m → ∃ N, ∀ n, N ≤ n → p v n) :
    ∃ N, ∀ n, N ≤ n → ∀ v, v < m → p v n := by
  induction m with
  | zero => exact ⟨0, fun n hn v hv => by omega⟩
  | succ m ih =>
    obtain ⟨A, hA⟩ := ih (fun v hv => h v (by omega))
    obtain ⟨B, hB⟩ := h m (by omega)
    refine ⟨max A B, fun n hn v hv => ?_⟩
    by_cases e : v = m
    · subst v
      exact hB n (by omega)
    · exact hA n (by omega) v (by omega)

lemma delta (φ : ArithForm) (h : IsDelta0 φ) (env : Nat → Nat) :
    ∃ N, ∀ n, N ≤ n → (satFin n env φ = true ↔ satNat env φ) := by
  induction φ generalizing env with
  | eq s t | lt s t =>
    refine ⟨max (evalTermNat env s) (evalTermNat env t), fun n hn => ?_⟩
    simp [satFin, satNat, capTerm, min_eq_left (show evalTermNat env s ≤ n by omega),
      min_eq_left (show evalTermNat env t ≤ n by omega)]
  | not φ ih =>
    obtain ⟨N, hN⟩ := ih h env
    exact ⟨N, fun n hn => by simpa [satFin, satNat] using not_congr (hN n hn)⟩
  | and φ ψ ihφ ihψ | imp φ ψ ihφ ihψ =>
    change IsDelta0 φ ∧ IsDelta0 ψ at h
    obtain ⟨A, hA⟩ := ihφ h.1 env
    obtain ⟨B, hB⟩ := ihψ h.2 env
    refine ⟨max A B, fun n hn => ?_⟩
    simp [satFin, satNat, ← hA n (by omega), ← hB n (by omega)]
    all_goals cases satFin n env φ <;> simp
  | ball x b φ ih | bex x b φ ih =>
    obtain ⟨N, hN⟩ := uniformLt (evalTermNat env b)
      (fun v n => satFin n (updateEnv env x v) φ = true ↔ satNat (updateEnv env x v) φ)
      (fun v _ => ih h (updateEnv env x v))
    refine ⟨max N (evalTermNat env b), fun n hn => ?_⟩
    simp only [satFin, satNat, capTerm, min_eq_left (show evalTermNat env b ≤ n by omega),
      allLt, anyLt]
    first
    | exact forall_congr' fun v => imp_congr_right fun hv => hN n (by omega) v hv
    | exact exists_congr fun v => and_congr_right fun hv => hN n (by omega) v hv
  | all | ex => exact False.elim h

end OMA.P_mo_510687

open OMA.P_mo_510687

theorem OMA.solution : type_of% @OMA.S_mo_510687.main := by
  refine ⟨?_, ?_, ?_, ?_, delta, ?_, ?_, ?_, ?_⟩
  · intro n a b c ha hb hc
    simp [truncAdd, truncMul, addCap, addCapRight, mulCap, mulCapRight, Nat.add_comm,
      Nat.mul_comm, Nat.add_assoc, Nat.mul_assoc, Nat.add_left_comm, Nat.mul_left_comm, min_eq_left ha, Nat.mul_add]
  · constructor
    · intro n
      simp only [satFin, anyLt, allLt, decide_eq_true_eq, capTerm, evalTermNat]
      exact ⟨n, by omega, fun v hv => by simp [updateEnv]⟩
    · simp [satNat, evalTermNat, updateEnv]
      exact ⟨1, by decide⟩
  · intro n x env φ h0 hs k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      simpa [truncAdd, min_eq_left hk] using hs k (by omega) (ih (by omega))
  · exact fun t env => ⟨evalTermNat env t, fun n hn => by rw [capTerm, min_eq_left hn]⟩
  · rintro x ψ h ⟨v, hv⟩
    obtain ⟨N, hN⟩ := delta ψ h (updateEnv (fun _ => 0) x v)
    exact ⟨max N v, fun n hn => (anyLt _ _).2 ⟨v, by omega, (hN n (by omega)).2 hv⟩⟩
  · rintro x ψ h ⟨N, hN⟩ v
    obtain ⟨B, hB⟩ := delta ψ h (updateEnv (fun _ => 0) x v)
    let n := max N (max B v)
    exact (hB n (by dsimp [n]; omega)).1
      ((allLt _ _).1 (hN n (by dsimp [n]; omega)) v (by dsimp [n]; omega))
  · refine ⟨by simp [satNat, evalTermNat, updateEnv], fun n => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro h
    have hn := (allLt _ _).1 h n (by omega)
    simpa [satFin, capTerm, evalTermNat, updateEnv, min_eq_right (Nat.le_succ n)] using hn
  · intro φ ψ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨N, hN⟩, ⟨B, hB⟩⟩
      have h := hB (max N B) (le_max_right ..)
      simp [satFin, hN _ (le_max_left ..)] at h
    · rintro ⟨N, hN⟩ ⟨B, hB⟩
      refine ⟨max N B, fun n hn => ?_⟩
      simpa [satFin, hB n (by omega)] using hN n (by omega)
    · simp only [InThBd, satFin, Bool.and_eq_true]
      constructor
      · rintro ⟨N, hN⟩
        exact ⟨⟨N, fun n hn => (hN n hn).1⟩, ⟨N, fun n hn => (hN n hn).2⟩⟩
      · rintro ⟨⟨N, hN⟩, ⟨B, hB⟩⟩
        exact ⟨max N B, fun n hn => ⟨hN n (by omega), hB n (by omega)⟩⟩
