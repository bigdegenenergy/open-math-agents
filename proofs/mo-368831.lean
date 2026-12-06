import OMAStatements.S_mo_368831

open OMA.S_mo_368831
open MvPolynomial

namespace OMA.P_mo_368831

lemma pb (i : Fin 3) : pullback (X i) = ![X 0, X 1 ^ 2, X 2 ^ 2 + X 0 * X 1] i := by
  simp [pullback]

lemma free_finite :
    (letI : Module Coordinates Coordinates :=
        @Algebra.toModule Coordinates Coordinates _ _ pullback.toRingHom.toAlgebra
     Module.Free Coordinates Coordinates ∧ Module.Finite Coordinates Coordinates) := by
  classical
  let A := Coordinates
  let P : Polynomial A := Polynomial.X ^ 2 - Polynomial.C (X 1)
  let B := AdjoinRoot P
  let Q : Polynomial B := Polynomial.X ^ 2 -
    Polynomial.C (AdjoinRoot.of P (X 2) - AdjoinRoot.of P (X 0) * AdjoinRoot.root P)
  let D := AdjoinRoot Q
  have hP : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hQ : Q.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  letI : Module.Free A B := hP.free_adjoinRoot
  letI : Module.Finite A B := hP.finite_adjoinRoot
  letI : Module.Free B D := hQ.free_adjoinRoot
  letI : Module.Finite B D := hQ.finite_adjoinRoot
  letI : Module.Free A D := Module.Free.trans (S := B)
  letI : Module.Finite A D := Module.Finite.trans B D
  let f : B →ₐ[ℂ] Coordinates := AdjoinRoot.liftAlgHom P pullback (X 1) (by
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change X 1 ^ 2 - pullback (X 1) = 0
    rw [show pullback (X 1) = X 1 ^ 2 from pb 1, sub_self])
  have fo (a : A) : f (AdjoinRoot.of P a) = pullback a :=
    AdjoinRoot.liftAlgHom_of P pullback (X 1) _ _
  have fr : f (AdjoinRoot.root P) = X 1 :=
    AdjoinRoot.liftAlgHom_root P pullback (X 1) _
  let h : D →ₐ[ℂ] Coordinates := AdjoinRoot.liftAlgHom Q f (X 2) (by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change X 2 ^ 2 - f (AdjoinRoot.of P (X 2) - AdjoinRoot.of P (X 0) * AdjoinRoot.root P) = 0
    rw [map_sub, map_mul, fo, fo, fr, show pullback (X 2) = X 2 ^ 2 + X 0 * X 1 from pb 2,
      show pullback (X 0) = X 0 from pb 0, add_sub_cancel_right, sub_self])
  let g : Coordinates →ₐ[ℂ] D := aeval ![AdjoinRoot.of Q (AdjoinRoot.of P (X 0)),
    AdjoinRoot.of Q (AdjoinRoot.root P), AdjoinRoot.root Q]
  have pr : AdjoinRoot.root P ^ 2 = AdjoinRoot.of P (X 1) := by
    have e := AdjoinRoot.eval₂_root P
    simpa [P, sub_eq_zero] using e
  have qr : AdjoinRoot.root Q ^ 2 =
      AdjoinRoot.of Q (AdjoinRoot.of P (X 2) - AdjoinRoot.of P (X 0) * AdjoinRoot.root P) := by
    have e := AdjoinRoot.eval₂_root Q
    simpa [Q, sub_eq_zero] using e
  have gx (i : Fin 3) : g (X i) = ![AdjoinRoot.of Q (AdjoinRoot.of P (X 0)),
      AdjoinRoot.of Q (AdjoinRoot.root P), AdjoinRoot.root Q] i := aeval_X _ _
  have hgp : g.comp pullback = (AdjoinRoot.ofAlgHom ℂ Q).comp (AdjoinRoot.ofAlgHom ℂ P) := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (pullback (X i)) = AdjoinRoot.of Q (AdjoinRoot.of P (X i))
    rw [pb]
    fin_cases i
    · exact gx 0
    · change g (X 1 ^ 2) = AdjoinRoot.of Q (AdjoinRoot.of P (X 1))
      rw [map_pow, gx]
      change AdjoinRoot.of Q (AdjoinRoot.root P) ^ 2 = _
      rw [← map_pow, pr]
    · change g (X 2 ^ 2 + X 0 * X 1) = AdjoinRoot.of Q (AdjoinRoot.of P (X 2))
      simp only [map_add, map_pow, map_mul, gx]
      change AdjoinRoot.root Q ^ 2 + AdjoinRoot.of Q (AdjoinRoot.of P (X 0)) *
        AdjoinRoot.of Q (AdjoinRoot.root P) = _
      rw [qr, map_sub, map_mul, sub_add_cancel]
  have hl (a : A) : h (AdjoinRoot.of Q (AdjoinRoot.of P a)) = pullback a := by
    have e1 : h (AdjoinRoot.of Q (AdjoinRoot.of P a)) = f (AdjoinRoot.of P a) :=
      AdjoinRoot.liftAlgHom_of Q f (X 2) _ _
    have e2 : f (AdjoinRoot.of P a) = pullback a :=
      AdjoinRoot.liftAlgHom_of P pullback (X 1) _ _
    exact e1.trans e2
  have hr1 : h (AdjoinRoot.of Q (AdjoinRoot.root P)) = X 1 := by
    have e1 : h (AdjoinRoot.of Q (AdjoinRoot.root P)) = f (AdjoinRoot.root P) :=
      AdjoinRoot.liftAlgHom_of Q f (X 2) _ _
    exact e1.trans (AdjoinRoot.liftAlgHom_root P pullback (X 1) _)
  have hr2 : h (AdjoinRoot.root Q) = X 2 :=
    AdjoinRoot.liftAlgHom_root Q f (X 2) _
  have hf : h.comp g = AlgHom.id ℂ Coordinates := by
    apply MvPolynomial.algHom_ext
    intro i
    change h (aeval _ (X i)) = X i
    rw [aeval_X]
    fin_cases i
    · change h (AdjoinRoot.of Q (AdjoinRoot.of P (X 0))) = X 0
      exact (hl (X 0)).trans (pb 0)
    · exact hr1
    · exact hr2
  have hg : g.comp h = AlgHom.id ℂ D := by
    apply AdjoinRoot.algHom_ext'
    · apply AdjoinRoot.algHom_ext'
      · apply AlgHom.ext
        intro a
        change g (h (AdjoinRoot.of Q (AdjoinRoot.of P a))) = AdjoinRoot.of Q (AdjoinRoot.of P a)
        rw [hl]
        exact DFunLike.congr_fun hgp a
      · change g (h (AdjoinRoot.of Q (AdjoinRoot.root P))) = AdjoinRoot.of Q (AdjoinRoot.root P)
        rw [hr1]
        exact aeval_X _ _
    · change g (h (AdjoinRoot.root Q)) = AdjoinRoot.root Q
      rw [hr2]
      exact aeval_X _ _
  letI : Module Coordinates Coordinates := @Algebra.toModule Coordinates Coordinates _ _ pullback.toRingHom.toAlgebra
  let e : D ≃ₗ[A] Coordinates :=
    { toFun := h
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hg x
      right_inv := fun x => DFunLike.congr_fun hf x
      map_add' := map_add h
      map_smul' := by
        intro a b
        rw [RingHom.id_apply]
        have ha : a • b = algebraMap A D a * b := Algebra.smul_def a b
        rw [ha, map_mul]
        change h (algebraMap A D a) * h b = pullback a * h b
        congr 1
        change h (AdjoinRoot.of Q (AdjoinRoot.of P a)) = _
        have ea := DFunLike.congr_fun hgp a
        change g (pullback a) = AdjoinRoot.of Q (AdjoinRoot.of P a) at ea
        rw [← ea]
        exact DFunLike.congr_fun hf (pullback a) }
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

lemma proper : IsProperMap counterexample := by
  let e : Space ≃ₜ Space :=
    { toFun := fun p => (p.1, p.2.1, p.2.2 + p.1 * p.2.1)
      invFun := fun p => (p.1, p.2.1, p.2.2 - p.1 * p.2.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hs : IsProperMap (fun x : ℂ => x ^ 2) := by
    have he : (fun x : ℂ => x ^ 2) = (Polynomial.X ^ 2 : Polynomial ℂ).eval := by
      funext x
      exact (Polynomial.eval_X_pow 2).symm
    rw [he]
    exact (Polynomial.X ^ 2 : Polynomial ℂ).isProperMap_eval (by simp)
  have h := (isProperMap_id.prodMap (hs.prodMap isProperMap_id)).comp
    (e.isProperMap.comp (isProperMap_id.prodMap (isProperMap_id.prodMap hs)))
  exact h

lemma derivative (p v : Space) :
    fderiv ℂ counterexample p v =
      (v.1, p.2.1 * v.2.1 + p.2.1 * v.2.1,
        p.2.2 * v.2.2 + p.2.2 * v.2.2 + (p.1 * v.2.1 + p.2.1 * v.1)) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have h₂ := (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).fst
  have h₃ := (hasFDerivAt_snd (𝕜 := ℂ) (p := p)).snd
  have h := h₁.prodMk ((h₂.mul h₂).prodMk ((h₃.mul h₃).add (h₁.mul h₂)))
  have he : counterexample = fun p => (p.1, p.2.1 * p.2.1, p.2.2 * p.2.2 + p.1 * p.2.1) := by
    funext p
    simp [counterexample, pow_two]
  rw [he]
  have hh := h.fderiv
  change fderiv ℂ (fun p : Space => (p.1, p.2.1 * p.2.1, p.2.2 * p.2.2 + p.1 * p.2.1)) p = _ at hh
  rw [hh]
  simp [mul_comm, mul_add, add_comm]

lemma rankfacts (p : Space) : 1 ≤ tangentRank p ∧ (tangentRank p = 1 ↔ p = 0) := by
  let S := LinearMap.range (fderiv ℂ counterexample p).toLinearMap
  let w : Space := (1, 0, p.2.1)
  have hw : w ∈ S := ⟨(1,0,0), by simp [derivative, w]⟩
  have hw0 : w ≠ 0 := by simp [w]
  have hn : 1 ≤ tangentRank p := by
    change 1 ≤ Module.finrank ℂ S
    rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    exact ⟨w, hw, hw0⟩
  refine ⟨hn, ?_⟩
  constructor
  · intro hr
    have hS := eq_span_singleton_of_mem_of_finrank_eq_one hr hw hw0
    have hv (v : Space) : ∃ c : ℂ, c • w = fderiv ℂ counterexample p v := by
      apply Submodule.mem_span_singleton.mp
      rw [← hS]
      exact ⟨v, rfl⟩
    obtain ⟨a, ha⟩ := hv (0,1,0)
    obtain ⟨b, hb⟩ := hv (0,0,1)
    rw [derivative] at ha hb
    have a0 : a = 0 := by simpa [w] using congrArg Prod.fst ha
    have b0 : b = 0 := by simpa [w] using congrArg Prod.fst hb
    have hx : p.1 = 0 := by
      simpa [a0, w] using (congrArg (fun q : Space => q.2.2) ha).symm
    have hy : p.2.1 = 0 := by
      simpa [a0, w, add_self_eq_zero] using (congrArg (fun q : Space => q.2.1) ha).symm
    have hz : p.2.2 = 0 := by
      simpa [b0, w, add_self_eq_zero] using (congrArg (fun q : Space => q.2.2) hb).symm
    exact Prod.ext hx (Prod.ext hy hz)
  · intro hp
    subst p
    change Module.finrank ℂ S = 1
    have hS : S = Submodule.span ℂ {w} := by
      apply le_antisymm
      · rintro v ⟨u, rfl⟩
        apply Submodule.mem_span_singleton.mpr
        exact ⟨u.1, by simp [w, derivative]⟩
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)
    rw [hS, finrank_span_singleton hw0]

end OMA.P_mo_368831

open OMA.P_mo_368831

theorem OMA.solution : type_of% @OMA.S_mo_368831.main := by
  refine ⟨free_finite, ?_, ?_, proper, fun p => (rankfacts p).1, ?_, ?_⟩
  · intro p g
    change (aeval ![p.1, p.2.1, p.2.2]) (pullback g) = (aeval ![(counterexample p).1, (counterexample p).2.1, (counterexample p).2.2]) g
    have h : (aeval ![p.1, p.2.1, p.2.2]).comp pullback =
        aeval ![(counterexample p).1, (counterexample p).2.1, (counterexample p).2.2] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [pb, counterexample]
    exact DFunLike.congr_fun h g
  · intro p hp
    have h₁ : AnalyticAt ℂ (fun p : Space => p.1) p := analyticAt_fst
    have hs : AnalyticAt ℂ (fun p : Space => p.2) p := analyticAt_snd
    have h₂ : AnalyticAt ℂ (fun p : Space => p.2.1) p :=
      (analyticAt_fst (𝕜 := ℂ) (p := p.2)).comp hs
    have h₃ : AnalyticAt ℂ (fun p : Space => p.2.2) p :=
      (analyticAt_snd (𝕜 := ℂ) (p := p.2)).comp hs
    exact h₁.prod ((h₂.pow 2).prod ((h₃.pow 2).add (h₁.mul h₂)))
  · ext p
    exact (rankfacts p).2
  · have h : {p | tangentRank p = 1} = {0} := Set.ext fun p => (rankfacts p).2
    rw [h, Set.image_singleton]
    simp [counterexample]
