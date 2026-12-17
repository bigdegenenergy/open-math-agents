import OMAStatements.S_mo_373884
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open OMA.S_mo_373884

namespace OMA.P_mo_373884

theorem prefix_eq {c : Nat} (f : Fin c → Nat) :
    ∀ (k : Nat) (hk : k ≤ c), finSumPrefix f k hk = ∑ i : Fin k, f (Fin.castLE hk i) := by
  intro k
  induction k with
  | zero => intro hk; simp [finSumPrefix]
  | succ k ih =>
    intro hk
    rw [Fin.sum_univ_castSucc, finSumPrefix, ih]
    rfl

theorem finSum_eq {c : Nat} (f : Fin c → Nat) : finSum f = ∑ i, f i := by
  unfold finSum
  rw [prefix_eq]
  rfl

theorem exists_sub (c : Nat) (d : Fin c → Nat) :
    ∀ N : Nat, N ≤ ∑ i, d i → ∃ β : Fin c → Nat, (∀ i, β i ≤ d i) ∧ ∑ i, β i = N := by
  intro N
  induction N with
  | zero => intro _; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ N ih =>
    intro hN
    obtain ⟨β, hβ, hs⟩ := ih (by omega)
    have : ∃ i, β i < d i := by
      by_contra h
      push_neg at h
      have : ∑ i, d i ≤ ∑ i, β i := Finset.sum_le_sum (fun i _ => h i)
      omega
    obtain ⟨i, hi⟩ := this
    refine ⟨fun j => β j + (Pi.single i 1 : Fin c → Nat) j, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Pi.single_apply, hj, hβ j]
    · rw [Finset.sum_add_distrib, hs]
      simp

end OMA.P_mo_373884

open OMA.P_mo_373884
theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c N e
    unfold inFiltration excessDeg
    rw [finSum_eq]
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      obtain ⟨β, hβ, hs⟩ := exists_sub c (fun i => e.exp i - 1) N hlt
      have := h β (by rw [finSum_eq]; exact hs)
      unfold monomialAct at this
      rw [dif_pos] at this
      · cases this
      · intro i
        have h1 := hβ i
        have h2 := e.pos i
        omega
    · intro hlt β hβ
      unfold monomialAct
      rw [dif_neg]
      intro hall
      rw [finSum_eq] at hβ
      have : ∑ i, β i ≤ ∑ i, (e.exp i - 1) :=
        Finset.sum_le_sum (fun i _ => by have := hall i; omega)
      omega
  · intro c n e
    obtain ⟨⟨ex, pos⟩, he⟩ := e
    apply Subtype.ext
    simp only [ofSym, toSym]
    congr 1
    funext i
    have := pos i
    omega
  · intro c n a
    obtain ⟨deg, total⟩ := a
    simp [ofSym, toSym]
  · intro c a b
    obtain ⟨da, ta⟩ := a
    obtain ⟨db, tb⟩ := b
    rw [finSum_eq, Finset.sum_eq_zero_iff] at ta tb
    congr 1
    funext i
    rw [ta i (Finset.mem_univ _), tb i (Finset.mem_univ _)]
  · intro c a
    obtain ⟨deg, total⟩ := a
    rw [finSum_eq] at total
    have hex : ∃ i, deg i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at total
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hsplit := Finset.add_sum_erase Finset.univ deg (Finset.mem_univ i)
    rw [total] at hsplit
    have hdi : deg i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, deg j = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrest
    funext j
    simp only [normalGen]
    by_cases hj : j = i
    · subst hj; simp [hdi]
    · simp only [hj, if_false]
      exact hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  · intro c i j h
    have := congrFun h i
    simp only [normalGen, if_true] at this
    by_contra hne
    simp [Ne.symm hne] at this
    exact hne this
  · intro c hc
    refine ⟨fun m => ⟨fun _ => m + 1, fun _ => by omega⟩, ?_⟩
    intro m n h
    have := congrArg (fun e => LocalBasis.exp e ⟨0, by omega⟩) h
    simp only at this
    omega
