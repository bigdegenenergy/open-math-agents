import OMAStatements.S_mo_511397

open OMA.S_mo_511397

namespace OMA.P_mo_511397

theorem vec_zero {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hK : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) (h g : G) :
    ∀ vComb : List (F × G), (∀ q ∈ vComb, h * g * q.2 ∉ K) →
      ℓ (π.act h (π.act g (linCombVec π v vComb))) = 0 := by
  intro vComb
  induction vComb with
  | nil => intro _; simp [linCombVec]
  | cons p rest ih =>
    obtain ⟨c, q⟩ := p
    intro hq
    simp only [linCombVec, map_add, map_smul, smul_eq_mul]
    have h1 : ℓ (π.act h (π.act g (π.act q v))) = 0 := by
      rw [← π.act_mul, ← π.act_mul]
      exact hK _ (hq (c, q) (by simp))
    rw [h1, ih (fun r hr => hq r (by simp [hr]))]
    simp

theorem dual_zero {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hK : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) (vComb : List (F × G)) (g : G) :
    ∀ lComb : List (F × G), (∀ p ∈ lComb, ∀ q ∈ vComb, p.2 * g * q.2 ∉ K) →
      (linCombDual π ℓ lComb) (π.act g (linCombVec π v vComb)) = 0 := by
  intro lComb
  induction lComb with
  | nil => intro _; simp [linCombDual]
  | cons p rest ih =>
    obtain ⟨d, h⟩ := p
    intro hp
    simp only [linCombDual, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      smul_eq_mul]
    rw [vec_zero K π v ℓ hK h g vComb (fun q hq => hp (d, h) (by simp) q hq),
      ih (fun r hr q hq => hp r (by simp [hr]) q hq)]
    simp

end OMA.P_mo_511397

theorem OMA.solution : type_of% @OMA.S_mo_511397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G W _ _ _ _ K _ σ w lam
    let f : CInd K σ :=
      { toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
        equivariant := by
          intro k g
          by_cases hg : g ∈ K
          · have hkg : (k : G) * g ∈ K := K.mul_mem k.2 hg
            rw [dif_pos hkg, dif_pos hg, ← σ.act_mul]
            rfl
          · have hkg : (k : G) * g ∉ K := by
              intro h
              apply hg
              have := K.mul_mem (K.inv_mem k.2) h
              simpa using this
            rw [dif_neg hkg, dif_neg hg, map_zero]
        finSuppModK := by
          refine ⟨[1], fun g hg => ⟨1, by simp, ?_⟩⟩
          by_contra h
          apply hg
          have : g ∉ K := by simpa using h
          exact dif_neg this }
    refine ⟨f, fun φ => lam (φ.toFun 1), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro f1 f2 f3 h
      simp only [h, map_add]
    · intro c f1 f2 h
      simp only [h, map_smul, smul_eq_mul]
    · intro g hg
      show lam (f.toFun (1 * g)) = 0
      simp only [one_mul, f, dif_neg hg, map_zero]
    · intro k
      show lam (f.toFun (1 * (k : G))) = _
      simp only [one_mul, f, dif_pos k.2]
    · intro hw
      show lam (f.toFun (1 * 1)) ≠ 0
      simp only [one_mul, f, dif_pos K.one_mem]
      have : σ.act ⟨1, K.one_mem⟩ w = w := σ.act_one w
      rw [this]
      exact hw
    · intro k1 k2 g hg
      have hn : (k1 : G) * g * (k2 : G) ∉ K := by
        intro h
        apply hg
        have := K.mul_mem (K.mul_mem (K.inv_mem k1.2) h) (K.inv_mem k2.2)
        simpa [mul_assoc] using this
      show lam (f.toFun (1 * ((k1 : G) * g * (k2 : G)))) = 0
      simp only [one_mul, f, dif_neg hn, map_zero]
  · intro F G W _ _ _ _ K σ f t lam
    obtain ⟨S, hS⟩ := f.finSuppModK
    refine ⟨S, fun g hg => ?_⟩
    have h0 : f.toFun (t * g) ≠ 0 := by
      intro h
      apply hg
      show lam (f.toFun (t * g)) = 0
      rw [h, map_zero]
    exact hS (t * g) h0
  · intro F G V _ _ _ _ K π v ℓ hK
    refine ⟨?_, ?_⟩
    · intro g1 g2 g hg
      show ℓ (π.act g1 (π.act g (π.act g2 v))) = 0
      rw [← π.act_mul, ← π.act_mul]
      exact hK _ hg
    · intro vComb lComb g h
      exact OMA.P_mo_511397.dual_zero K π v ℓ hK vComb g lComb h
  · intro F G V _ _ _ _ K π v ℓ hK hv
    refine ⟨?_, ?_⟩
    · intro g hg heq
      apply hv
      have := hK g hg
      simp only [matrixCoeff, heq] at this
      exact this
    · refine ⟨fun u x => ℓ (π.act x u), ?_, ?_, ?_⟩
      · intro g x u
        simp only [π.act_mul]
      · intro x hx
        exact hK x hx
      · simp only [π.act_one]
        exact hv
