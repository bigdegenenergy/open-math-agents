import OMAStatements.S_mo_281899

open OMA.S_mo_281899

namespace OMA.P_mo_281899

theorem leVal_trans (a b c : Option Int) : leVal a b → leVal b c → leVal a c := by
  cases a <;> cases b <;> cases c <;> simp [leVal] <;> omega

def W : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := by
    intro ⟨a, s⟩ ⟨b, t⟩ ⟨c, u⟩
    cases s <;> cases t <;> cases u <;> simp [affMul] <;> omega
  one_mul := by
    intro ⟨a, s⟩
    cases s <;> simp [affMul]
  mul_left_inv := by
    intro ⟨a, s⟩
    cases s <;> simp [affMul, affInv] <;> omega
  act_one := by
    intro x
    simp [affAct]
  act_mul := by
    intro ⟨a, s⟩ ⟨b, t⟩ x
    cases s <;> cases t <;> simp [affMul, affAct] <;> omega

end OMA.P_mo_281899

open OMA.P_mo_281899

theorem OMA.solution : type_of% @OMA.S_mo_281899.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro G1 B1 G2 B2 A1 A2 f fhat hf
    refine ⟨?_, ?_, ?_⟩
    · intro x g hg
      unfold ptStab at *
      rw [← hf, hg]
    · intro F g hg y ⟨x, hx, hxy⟩
      subst hxy
      rw [← hf, hg x hx]
    · intro F1 F2 g h12 hg x hx
      exact hg x (h12 x hx)
  · intro G1 B1 G2 B2 G3 B3 A1 A2 A3 f1 f2 fhat1 fhat2 h1 h2 g x
    show fhat2 (fhat1 (A1.act g x)) = A3.act (f2 (f1 g)) (fhat2 (fhat1 x))
    rw [h1, h2]
  · intro G1 B1 G2 B2 K1 K2 A1 A2 f fhat k1 k2 kOne1 kOne2 fbar hf hbar hk x g ⟨hg, hkg⟩
    refine ⟨?_, ?_⟩
    · unfold ptStab at *
      rw [← hf, hg]
    · rw [hk, hkg, hbar]
  · intro U V r
    refine ⟨?_, ?_, ?_⟩
    · unfold mpSub
      rw [V.val_zero]
      exact True.intro
    · intro u v hu hv
      exact V.val_add_ge r u v hu hv
    · intro u hu
      unfold mpSub at *
      rw [V.val_neg]
      exact hu
  · intro U V r1 r2 u h hu
    unfold mpSub at *
    exact leVal_trans _ _ _ (by simp [leVal]; omega) hu
  · intro U1 U2 V1 V2 phi r u hphi hu
    exact leVal_trans _ _ _ hu (hphi u)
  · refine ⟨W, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro ⟨a, s⟩
      unfold ptStab
      show affAct (a, s) 0 = 0 ↔ _
      cases s <;> simp [affAct] <;> omega
    · intro ⟨a, s⟩
      unfold facetStab
      show (∀ x, (x = 0 ∨ x = 1) → affAct (a, s) x = x) ↔ _
      constructor
      · intro h
        have h0 := h 0 (Or.inl rfl)
        have h1 := h 1 (Or.inr rfl)
        cases s <;> simp [affAct] at h0 h1 ⊢ <;> omega
      · intro h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        intro x _
        simp [affAct]
    · refine ⟨rfl, ?_, ?_⟩
      · intro g h
        rfl
      · intro g
        rfl
    · intro g x
      rfl
  · intro G1 B1 G2 B2 T A1 A2 f fhat c hf
    refine ⟨?_, ?_⟩
    · intro g x
      show (fhat (A1.act g x), c) = (A2.act (f g) (fhat x), c)
      rw [hf]
    · intro y h
      show (A2.act h y, c) = (y, c) ↔ A2.act h y = y
      constructor
      · intro e
        exact congrArg Prod.fst e
      · intro e
        rw [e]
