import OMAStatements.S_mo_496110

open OMA.S_mo_496110

theorem OMA.solution : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T hzero hsimple hstep hNone hN hc hTone hT hmove
  let p (w : W) (χ : X) : K := ∏ α ∈ N w, c α χ
  have hnorm (w₁ w₂ : W) (hlen : l (w₁ * w₂) = l w₁ + l w₂) (f : X → K) :
      normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f) := by
    obtain ⟨hdisj, hunion⟩ := hN w₁ w₂ hlen
    have hinj : Function.Injective (fun α : Φ => w₂⁻¹ • α) := by
      intro α β h
      simpa only [smul_inv_smul] using congrArg (fun γ : Φ => w₂ • γ) h
    have hp (χ : X) : p (w₁ * w₂) χ = p w₂ χ * p w₁ (w₂ • χ) := by
      unfold p
      rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => hinj h)]
      congr 1
      apply Finset.prod_congr rfl
      intro α _
      simpa only [smul_inv_smul] using (hc w₂ (w₂⁻¹ • α) χ).symm
    change T (w₁ * w₂) (fun χ => p (w₁ * w₂) χ * f χ) =
      T w₁ (fun χ => p w₁ χ * T w₂ (fun ψ => p w₂ ψ * f ψ) χ)
    rw [hT w₁ w₂ hlen]
    congr 1
    funext χ
    rw [hmove w₂ (p w₁) (fun ψ => p w₂ ψ * f ψ) χ]
    congr 1
    funext ψ
    rw [hp, ← mul_assoc, mul_comm (p w₂ ψ) (p w₁ (w₂ • ψ))]
  refine ⟨hnorm, ?_⟩
  intro F hFone hF hagree
  have hall (n : ℕ) : ∀ w : W, l w = n → ∀ f : X → K, F w f = normOp N c T w f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw f
      by_cases hn : l w = 0
      · rw [hzero w hn]
        rw [hFone]
        unfold normOp
        simp only [hNone, Finset.prod_empty, one_mul, hTone]
      · obtain ⟨s, hs, v, rfl, hv⟩ := hstep w (Nat.pos_of_ne_zero hn)
        have hlen : l (s * v) = l s + l v := by rw [hsimple s hs, hv]
        have hlt : l v < n := by
          rw [← hw, hv, Nat.add_comm]
          exact Nat.lt_succ_self (l v)
        rw [hF s v hlen, ih (l v) hlt v rfl, hagree s hs, hnorm s v hlen]
  intro w f
  exact hall (l w) w rfl f
