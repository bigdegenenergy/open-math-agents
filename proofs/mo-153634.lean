import OMAStatements.S_mo_153634
import Mathlib.Tactic

open OMA.S_mo_153634

theorem OMA.solution : type_of% @OMA.S_mo_153634.main := by
  classical
  intro ι M N _ _ _ _ P _ b θ hθ hmax x hx ht
  letI := P.indexNeg
  let F : M →ₗ[ℝ] ℝ := P.toLinearMap.flip x
  change ∀ j ∈ b.support, 0 < F (P.root j) at hx
  change F (P.root θ) = 1 at ht
  have hsum (c : ι → ℝ) (hc : ∀ j ∈ b.support, 0 ≤ c j) :
      0 ≤ F (∑ j ∈ b.support, c j • P.root j) ∧
        (F (∑ j ∈ b.support, c j • P.root j) = 0 →
          ∑ j ∈ b.support, c j • P.root j = 0) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    have hn (j) (hj : j ∈ b.support) := mul_nonneg (hc j hj) (hx j hj).le
    refine ⟨Finset.sum_nonneg hn, fun he => Finset.sum_eq_zero ?_⟩
    intro j hj
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he j hj
    rw [(mul_eq_zero.mp hz).resolve_right (hx j hj).ne', zero_smul]
  have hp (i) (hi : b.IsPos i) : 0 < F (P.root i) := by
    obtain ⟨f, _, hs, hr⟩ := b.exists_root_eq_sum_int i
    rw [b.isPos_iff, RootPairing.Base.height_eq_sum hr] at hi
    have hf : ∀ j, 0 ≤ f j := by
      rcases hs with hs | hs
      · exact hs.le
      · exact (hi.not_ge (Finset.sum_nonpos fun j _ => hs.le j)).elim
    have he : P.root i = ∑ j ∈ b.support, (f j : ℝ) • P.root j := by
      simpa only [Int.cast_smul_eq_zsmul] using hr
    obtain ⟨h, hz⟩ := hsum (fun j => (f j : ℝ)) fun j _ => by exact_mod_cast hf j
    exact lt_of_le_of_ne (he ▸ h) fun heq => P.ne_zero i (he.trans (hz (by rw [← he, ← heq])))
  have hneg (i) : F (P.root (P.reflectionPerm i i)) = - F (P.root i) := by
    simp [P.root_reflectionPerm]
  have hnp (i) (hi : ¬ b.IsPos i) : F (P.root i) < 0 := by
    have h := hp (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).mpr hi)
    change 0 < F (P.root (P.reflectionPerm i i)) at h
    rw [hneg] at h
    linarith
  have hupper (i) : F (P.root i) ≤ 1 ∧ (F (P.root i) = 1 ↔ i = θ) := by
    obtain ⟨c, he⟩ := hmax i
    obtain ⟨h, hz⟩ := hsum (fun j => (c j : ℝ)) fun j _ => Nat.cast_nonneg (c j)
    rw [← he, map_sub, ht] at h hz
    refine ⟨by linarith, ⟨fun hh => ?_, fun hh => hh ▸ ht⟩⟩
    exact P.root.injective (sub_eq_zero.mp (hz (by linarith))).symm
  have hlower (i) : -1 ≤ F (P.root i) ∧
      (F (P.root i) = -1 ↔ i = P.reflectionPerm θ θ) := by
    obtain ⟨h, he⟩ := hupper (P.reflectionPerm i i)
    rw [hneg] at h he
    refine ⟨by linarith, ⟨fun hh => ?_, fun hh => by rw [hh, hneg, ht]⟩⟩
    have hroot := he.mp (by linarith)
    have hinj := P.root.injective (show P.root i = P.root (P.reflectionPerm θ θ) by
      rw [P.root_reflectionPerm, P.reflection_apply_self, ← hroot,
        P.root_reflectionPerm, P.reflection_apply_self, neg_neg])
    exact hinj
  have hnθ : ¬ b.IsPos (P.reflectionPerm θ θ) := by
    intro h
    have hh := hp _ h
    rw [hneg, ht] at hh
    linarith
  have classify (γ : ι × ℤ) :
      (0 < affRootEval P x γ ↔ isUnipRadExplicit b θ γ) ∧
      (0 < affRootEval P x γ ↔ isPosAffRoot b γ ∧ γ ≠ (P.reflectionPerm θ θ, 1)) ∧
      (0 ≤ affRootEval P x γ ↔ isPosAffRoot b γ ∨ γ = (θ, -1)) ∧
      (affRootEval P x γ = 0 ↔ γ = (P.reflectionPerm θ θ, 1) ∨ γ = (θ, -1)) := by
    rcases γ with ⟨i, k⟩
    obtain ⟨hu, hue⟩ := hupper i
    obtain ⟨hl, hle⟩ := hlower i
    change (0 < (k : ℝ) + F (P.root i) ↔ _) ∧
      (0 < (k : ℝ) + F (P.root i) ↔ _) ∧
      (0 ≤ (k : ℝ) + F (P.root i) ↔ _) ∧
      ((k : ℝ) + F (P.root i) = 0 ↔ _)
    simp only [isPosAffRoot, isUnipRadExplicit, Prod.mk.injEq]
    have hk : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases hk with hk | rfl | rfl | rfl | hk
    · have hr : (k : ℝ) ≤ -2 := by exact_mod_cast hk
      have hf : ¬ (0 ≤ k) ∧ ¬ (1 ≤ k) ∧ ¬ (2 ≤ k) ∧ k ≠ 1 ∧ k ≠ -1 := by omega
      obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hf
      simp [h₀, h₁, h₂, h₃, h₄] <;> (repeat' apply And.intro) <;> linarith
    · by_cases h : i = θ
      · subst i
        norm_num [ht]
      · have hh := lt_of_le_of_ne hu (hue.not.mpr h)
        norm_num [h] <;> (repeat' apply And.intro) <;> linarith
    · by_cases h : b.IsPos i
      · have hh := hp i h
        norm_num [h] <;> (repeat' apply And.intro) <;> linarith
      · have hh := hnp i h
        norm_num [h] <;> (repeat' apply And.intro) <;> linarith
    · by_cases h : i = P.reflectionPerm θ θ
      · subst i
        norm_num [hneg, ht, hnθ]
      · have hh := lt_of_le_of_ne hl (Ne.symm (hle.not.mpr h))
        by_cases hi : b.IsPos i <;>
          norm_num [h, hi] <;> (repeat' apply And.intro) <;> linarith
    · have hr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hf : 0 ≤ k ∧ 1 ≤ k ∧ k ≠ 1 ∧ k ≠ -1 := by omega
      obtain ⟨h₀, h₁, h₂, h₃⟩ := hf
      have hpos : 0 < (k : ℝ) + F (P.root i) := by linarith
      simp only [Ne, Prod.mk.injEq, hk, h₀, h₁, h₂, h₃, hpos, hpos.le, hpos.ne',
        true_and, and_true, and_false, or_false, not_false_eq_true]
      tauto
  have hinv (γ : ι × ℤ) : affineReflection P θ (affineReflection P θ γ) = γ := by
    have h := P.pairingIn_reflectionPerm ℤ θ γ.1 θ
    rw [P.pairingIn_reflectionPerm_self_right] at h
    simp [affineReflection, P.reflectionPerm_self, ← h, add_assoc]
  have hflip : affineReflection P θ (P.reflectionPerm θ θ, 1) = (θ, -1) := by
    simp [affineReflection, P.reflectionPerm_self]
  have heval (γ : ι × ℤ) : affRootEval P x (affineReflection P θ γ) = affRootEval P x γ := by
    change ((γ.2 + P.pairingIn ℤ γ.1 θ : ℤ) : ℝ) +
      F (P.root (P.reflectionPerm θ γ.1)) = (γ.2 : ℝ) + F (P.root γ.1)
    rw [Int.cast_add, P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul,
      smul_eq_mul, ht, mul_one]
    have hc : (P.pairingIn ℤ γ.1 θ : ℝ) = P.pairing γ.1 θ := P.algebraMap_pairingIn ℤ _ _
    linarith
  refine ⟨hinv, hflip, fun γ => (classify γ).1, fun γ => (classify γ).2.1, ?_,
    fun γ => (classify γ).2.2.1, fun γ => (classify γ).2.2.2, ?_⟩
  · intro γ
    constructor
    · intro h
      exact ⟨((classify γ).2.1.mp h).1,
        ((classify _).2.1.mp (by rwa [heval])).1⟩
    · rintro ⟨hγ, hs⟩
      apply (classify γ).2.1.mpr
      refine ⟨hγ, fun he => ?_⟩
      rw [he, hflip] at hs
      simp [isPosAffRoot] at hs
  · intro γ₁ γ₂ β h₁ h₂ hr
    change 0 ≤ (γ₁.2 : ℝ) + F (P.root γ₁.1) at h₁
    change 0 < (γ₂.2 : ℝ) + F (P.root γ₂.1) at h₂
    change 0 < ((γ₁.2 + γ₂.2 : ℤ) : ℝ) + F (P.root β)
    rw [Int.cast_add, hr, map_add]
    linarith
