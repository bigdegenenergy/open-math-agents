import OMAStatements.S_mo_222107
import Mathlib.Tactic.Ring

open OMA.S_mo_222107

namespace OMA.P_mo_222107

lemma projective_dominant {Λ I : Type} (D : BGGReciprocityData Λ I) (lam : Λ)
    (hp : VermaIsProjective D lam) : IsDominant D lam := by
  intro i hneg
  have hz := hp (D.dotRefl i lam) (D.dotRefl_ne_of_neg lam i hneg)
  rw [D.bgg_reciprocity] at hz
  have hpos := D.verma_embed lam i hneg
  omega

lemma projective_iff_factors {Λ I : Type} (D : BGGReciprocityData Λ I) (lam : Λ) :
    VermaIsProjective D lam ↔ ∀ μ : Λ, μ ≠ lam → D.jhMult μ lam = 0 := by
  simp only [VermaIsProjective, D.bgg_reciprocity]

lemma projective_iff_dominant {Λ I : Type} (D : BGGReciprocityData Λ I)
    (hu : ∀ μ lam : Λ, 0 < D.jhMult μ lam → μ ≠ lam → ¬ IsDominant D lam)
    (lam : Λ) : VermaIsProjective D lam ↔ IsDominant D lam := by
  refine ⟨projective_dominant D lam, ?_⟩
  intro hd
  apply (projective_iff_factors D lam).2
  intro μ hne
  have hn : ¬ 0 < D.jhMult μ lam := fun hpos => hu μ lam hpos hne hd
  omega

lemma ofNat_step (k : Nat) : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega

lemma sl2_relations (μ : Int) (v : Nat → Int) :
    seqBracket (sl2H μ) (sl2E μ) v = seqSmul 2 (sl2E μ v) ∧
    seqBracket (sl2H μ) sl2F v = seqSmul (-2) (sl2F v) ∧
    seqBracket (sl2E μ) sl2F v = sl2H μ v := by
  refine ⟨?_, ?_, ?_⟩
  · funext k
    simp only [seqBracket, sl2H, sl2E, seqSmul, Int.ofNat_eq_natCast, ofNat_step]
    ring
  · funext k
    cases k with
    | zero => simp [seqBracket, sl2H, sl2F, seqSmul]
    | succ k =>
      simp only [seqBracket, sl2H, sl2F, seqSmul, Int.ofNat_eq_natCast, ofNat_step]
      ring
  · funext k
    cases k with
    | zero => simp [seqBracket, sl2H, sl2E, sl2F]
    | succ k =>
      simp only [seqBracket, sl2H, sl2E, sl2F, Int.ofNat_eq_natCast, ofNat_step]
      ring

lemma embedding (lam : Int) (hlam : lam ≤ -2) :
    (∀ v₁ v₂ : Nat → Int, vermaEmbed lam v₁ = vermaEmbed lam v₂ → v₁ = v₂) ∧
    vermaEmbed lam (pbwBasis 0) = pbwBasis (-(lam + 1)).toNat ∧
    (∀ v : Nat → Int,
      vermaEmbed lam (sl2H lam v) = sl2H (-lam - 2) (vermaEmbed lam v) ∧
      vermaEmbed lam (sl2F v) = sl2F (vermaEmbed lam v) ∧
      vermaEmbed lam (sl2E lam v) = sl2E (-lam - 2) (vermaEmbed lam v)) := by
  set m := (-(lam + 1)).toNat with hm
  have hmz : (m : Int) = -(lam + 1) := Int.toNat_of_nonneg (by omega)
  have hmp : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro v₁ v₂ h
    funext k
    simpa only [vermaEmbed, ← hm, if_neg (show ¬ k + m < m by omega),
      show k + m - m = k by omega] using congrFun h (k + m)
  · funext k
    simp only [vermaEmbed, ← hm, pbwBasis]
    by_cases hk : k < m
    · rw [if_pos hk, if_neg (show k ≠ m by omega)]
    · simp only [if_neg hk, show (k - m = 0) ↔ k = m by omega]
  · intro v
    refine ⟨?_, ?_, ?_⟩
    · funext k
      simp only [vermaEmbed, ← hm, sl2H, Int.ofNat_eq_natCast]
      by_cases hk : k < m
      · simp only [if_pos hk, mul_zero]
      · rw [if_neg hk, if_neg hk]
        rw [show lam - 2 * ((k - m : Nat) : Int) = -lam - 2 - 2 * (k : Int) by omega]
    · funext k
      cases k with
      | zero => simp only [vermaEmbed, ← hm, if_pos hmp, sl2F]
      | succ k =>
        simp only [vermaEmbed, ← hm, sl2F]
        by_cases hk : k < m
        · rw [if_pos hk]
          by_cases hs : k + 1 < m
          · rw [if_pos hs]
          · rw [if_neg hs, show k + 1 - m = 0 by omega]
        · rw [if_neg hk, if_neg (show ¬ k + 1 < m by omega),
            show k + 1 - m = (k - m) + 1 by omega]
    · funext k
      simp only [vermaEmbed, ← hm, sl2E, Int.ofNat_eq_natCast]
      by_cases hk : k < m
      · rw [if_pos hk]
        by_cases hs : k + 1 < m
        · rw [if_pos hs, mul_zero]
        · rw [show -lam - 2 - (k : Int) = 0 by omega, mul_zero, zero_mul]
      · rw [if_neg hk, if_neg (show ¬ k + 1 < m by omega),
          show k + 1 - m = (k - m) + 1 by omega]
        simp only [ofNat_step]
        rw [show ((k - m : Nat) : Int) = (k : Int) - (m : Int) by omega,
          show lam = -(m : Int) - 1 by omega]
        ring

lemma dominant_obstruction (lam μ : Int) (k : Nat) (hlam : -1 ≤ lam) (hk : 1 ≤ k)
    (hE : sl2E μ (pbwBasis k) = (fun _ => 0)) : μ - 2 * (k : Int) ≠ lam := by
  have he := congrFun hE (k - 1)
  have hi : k - 1 + 1 = k := by omega
  have hb : pbwBasis k k = 1 := by simp [pbwBasis]
  simp only [sl2E, hi, hb, mul_one, Int.ofNat_eq_natCast] at he
  have hz : μ - ((k - 1 : Nat) : Int) = 0 :=
    (Int.mul_eq_zero.mp he).resolve_left (by omega)
  omega

lemma sl2_dominant (lam : Int) : IsDominant sl2BGGData lam ↔ -1 ≤ lam := by
  constructor
  · intro h
    have hn : ¬ lam + 1 < 0 := h ()
    omega
  · intro h i
    change ¬ lam + 1 < 0
    omega

lemma sl2_projective (lam : Int) : VermaIsProjective sl2BGGData lam ↔ -1 ≤ lam := by
  rw [← sl2_dominant]
  apply projective_iff_dominant
  intro μ w hpos hne hd
  have hw := (sl2_dominant w).1 hd
  have hc : ¬ (μ = w ∨ (0 ≤ μ ∧ w = -μ - 2)) := by omega
  change 0 < (if μ = w ∨ (0 ≤ μ ∧ w = -μ - 2) then 1 else 0) at hpos
  rw [if_neg hc] at hpos
  omega

end OMA.P_mo_222107

open OMA.P_mo_222107

theorem OMA.solution : type_of% @OMA.S_mo_222107.main := by
  refine ⟨?_, sl2_relations, embedding, dominant_obstruction, sl2_dominant,
    sl2_projective, (sl2_projective 0).2 (by omega), (sl2_projective (-1)).2 (by omega), ?_⟩
  · intro Λ I D
    exact ⟨projective_dominant D, projective_iff_factors D, projective_iff_dominant D⟩
  · intro h
    have hw := (sl2_projective (-2)).1 h
    omega
