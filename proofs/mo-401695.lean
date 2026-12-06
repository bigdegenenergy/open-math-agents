import OMAStatements.S_mo_401695

open OMA.S_mo_401695
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace OMA.P_mo_401695

noncomputable def sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

@[simp] theorem sp_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) : sp (g.comp f) = sp g ≫ sp f := by
  simp [sp]

@[simp] theorem sp_id (A : Type) [CommRing A] : sp (RingHom.id A) = 𝟙 _ := by
  simp [sp]

noncomputable def transport {F L : Type} [Field F] [Field L]
    (i : F →+* L) (s : F ≃+* F) {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) :
    Points (conjugate p s) i ≃ Points p (i.comp s.toRingHom) := by
  have h₁ : s.toRingHom.comp s.symm.toRingHom = RingHom.id F := by
    ext x
    simp
  have h₂ : s.symm.toRingHom.comp s.toRingHom = RingHom.id F := by
    ext x
    simp
  refine
    { toFun := fun x => ⟨x.val, ?_⟩
      invFun := fun x => ⟨x.val, ?_⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl }
  · have hx : x.val ≫ (p ≫ sp s.symm.toRingHom) = sp i := x.property
    change x.val ≫ p = sp (i.comp s.toRingHom)
    rw [sp_comp, ← hx, ← Category.assoc, Category.assoc (x.val ≫ p),
      ← sp_comp, h₂, sp_id, Category.comp_id]
  · have hx : x.val ≫ p = sp (i.comp s.toRingHom) := x.property
    change x.val ≫ (p ≫ sp s.symm.toRingHom) = sp i
    rw [← Category.assoc, hx, sp_comp, Category.assoc, ← sp_comp, h₁, sp_id,
      Category.comp_id]

noncomputable def changeEmbedding {F L : Type} [Field F] [Field L]
    (i : F →+* L) (t : L ≃+* L) {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) :
    Points p i ≃ Points p (t.toRingHom.comp i) := by
  have h₁ : t.toRingHom.comp t.symm.toRingHom = RingHom.id L := by
    ext x
    simp
  have h₂ : t.symm.toRingHom.comp t.toRingHom = RingHom.id L := by
    ext x
    simp
  refine
    { toFun := fun x => ⟨sp t.toRingHom ≫ x.val, ?_⟩
      invFun := fun x => ⟨sp t.symm.toRingHom ≫ x.val, ?_⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun x => Subtype.ext ?_ }
  · change (sp t.toRingHom ≫ x.val) ≫ p = sp (t.toRingHom.comp i)
    rw [Category.assoc, show x.val ≫ p = sp i from x.property, sp_comp]
  · change (sp t.symm.toRingHom ≫ x.val) ≫ p = sp i
    rw [Category.assoc, show x.val ≫ p = sp (t.toRingHom.comp i) from x.property,
      sp_comp, ← Category.assoc, ← sp_comp, h₂, sp_id, Category.id_comp]
  · change sp t.symm.toRingHom ≫ (sp t.toRingHom ≫ x.val) = x.val
    rw [← Category.assoc, ← sp_comp, h₂, sp_id, Category.id_comp]
  · change sp t.toRingHom ≫ (sp t.symm.toRingHom ≫ x.val) = x.val
    rw [← Category.assoc, ← sp_comp, h₁, sp_id, Category.id_comp]

noncomputable def sameEmbedding {F L : Type} [Field F] [Field L]
    (i : F →+* L) (s : F ≃+* F) (t : L ≃+* L)
    (h : ∀ a, t (i a) = i (s a)) {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) :
    Points p i ≃ Points (conjugate p s) i := by
  have he : t.toRingHom.comp i = i.comp s.toRingHom := RingHom.ext h
  have e := changeEmbedding i t p
  rw [he] at e
  exact e.trans (transport i s p).symm

theorem conic :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* ℝ)
      (σ : F ≃ₐ[ℚ] F) (a : F), a ≠ 0 ∧ ConicHasPoint i a ∧ ¬ ConicHasPoint i (σ a) := by
  let q : ℚ[X] := X ^ 2 - C 2
  have hn : ¬ IsSquare (2 : ℚ) := (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)).mp
    (by simpa using irrational_sqrt_two)
  have hq : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb =>
    hn ⟨b, by simpa [pow_two] using hb.symm⟩
  letI : Fact (Irreducible q) := ⟨hq⟩
  let F := AdjoinRoot q
  let r : F := AdjoinRoot.root q
  letI : FiniteDimensional ℚ F := (monic_X_pow_sub_C (2 : ℚ) (by decide : 2 ≠ 0)).finite_adjoinRoot
  letI : NumberField F := ⟨⟩
  have hr : r ^ 2 = 2 := by
    have hh := AdjoinRoot.eval₂_root q
    simpa [q, r, sub_eq_zero] using hh
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let i : F →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2)
    (by simp [q, hs])
  have hi : i r = Real.sqrt 2 := AdjoinRoot.lift_root _
  have hroot : q.eval₂ (Algebra.ofId ℚ F) (-r) = 0 := by simp [q, hr, neg_sq]
  let f : F →ₐ[ℚ] F := AdjoinRoot.liftAlgHom q (Algebra.ofId ℚ F) (-r) hroot
  let s := AlgEquiv.ofBijective f f.bijective
  have hf : s r = -r := AdjoinRoot.liftAlgHom_root q _ _ hroot
  have hp : 0 < i r := by rw [hi]; positivity
  have hm : i (s r) < 0 := by rw [hf, map_neg]; linarith
  refine ⟨F, inferInstance, inferInstance, i, s, r, ?_, ?_, ?_⟩
  · intro h
    simp [h] at hp
  · refine ⟨Real.sqrt (i r), 0, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    simp [Real.sq_sqrt hp.le]
  · rintro ⟨x,y,z,hne,he⟩
    have hz : z = 0 := by
      by_contra hz
      have hh := mul_neg_of_neg_of_pos hm (sq_pos_of_ne_zero hz)
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hx : x = 0 := by rw [hz] at he; nlinarith [sq_nonneg y]
    have hy : y = 0 := by rw [hz] at he; nlinarith [sq_nonneg x]
    simpa [hx, hy, hz] using hne

end OMA.P_mo_401695

open OMA.P_mo_401695

theorem OMA.solution : type_of% @OMA.S_mo_401695.main := by
  refine ⟨?_, conic, ?_⟩
  · intro F L _ _ _ i s C p
    exact ⟨⟨transport i s.toRingEquiv p⟩, fun t h => ⟨sameEmbedding i s.toRingEquiv t h p⟩⟩
  · intro F K L _ _ _ _ _ _ _ _ _ _ _ _ _ s C p
    let E := K ⊗[ℚ] F
    letI : Field E := fieldOfFiniteDimensional K E
    let f : E →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L)
      (IsScalarTower.toAlgHom ℚ F L) (fun _ _ => Commute.all _ _)
    letI : Algebra E L := f.toRingHom.toAlgebra
    letI : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    let u : E ≃ₐ[K] E := Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) s
    let t := u.liftNormal L
    have h : ∀ a : F, t (algebraMap F L a) = algebraMap F L (s a) := by
      intro a
      have hh := u.liftNormal_commutes L (1 ⊗ₜ[ℚ] a)
      change t (f (1 ⊗ₜ[ℚ] a)) = f (u (1 ⊗ₜ[ℚ] a)) at hh
      have ff (b : F) : f (1 ⊗ₜ[ℚ] b) = algebraMap F L b := by
        change Algebra.TensorProduct.lift (Algebra.ofId K L) (IsScalarTower.toAlgHom ℚ F L)
          (fun _ _ => Commute.all _ _) (1 ⊗ₜ[ℚ] b) = _
        calc
          _ = (Algebra.ofId K L) 1 * (IsScalarTower.toAlgHom ℚ F L) b :=
            Algebra.TensorProduct.lift_tmul _ _ _ 1 b
          _ = _ := by simp
      have uu : u (1 ⊗ₜ[ℚ] a) = 1 ⊗ₜ[ℚ] s a := by
        change Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) s (1 ⊗ₜ[ℚ] a) = _
        rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
        simp
      rw [uu, ff, ff] at hh
      exact hh
    exact ⟨sameEmbedding (algebraMap F L) s.toRingEquiv t.toRingEquiv h p⟩
