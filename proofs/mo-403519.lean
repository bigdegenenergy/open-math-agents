import OMAStatements.S_mo_403519

open OMA.S_mo_403519

namespace OMA.P_mo_403519

variable {R : Type} [CommRing R]

private abbrev productModule (M : ℕ → ModuleCat.{0} R) : ModuleCat.{0} R :=
  ModuleCat.of R (∀ j, M j)

private def productAction {P : Presentation R} {M : ℕ → ModuleCat.{0} R}
    (A : ∀ j, Model P (M j)) (n : ℕ) (g : P.Gen n) :
    MultilinearMap R (fun _ : Fin n => productModule M) (productModule M) :=
  MultilinearMap.pi fun j =>
    (A j).action n g |>.compLinearMap (fun _ => LinearMap.proj j)

private theorem eval_product {P : Presentation R} {M : ℕ → ModuleCat.{0} R}
    (A : ∀ j, Model P (M j)) {n : ℕ} (x : Fin n → productModule M)
    (t : Tree P.Gen n) (j : ℕ) :
    t.eval (productAction A) x j = t.eval (A j).action (fun i => x i j) := by
  induction t with
  | input i => rfl
  | node g children ih =>
    change (A j).action _ g (fun i => (children i).eval (productAction A) x j) =
      (A j).action _ g (fun i => (children i).eval (A j).action (fun l => x l j))
    simp only [ih]

private def productModel {P : Presentation R} {M : ℕ → ModuleCat.{0} R}
    (A : ∀ j, Model P (M j)) : Model P (productModule M) where
  action := productAction A
  respects n r x := by
    funext j
    change (LinearMap.proj j : productModule M →ₗ[R] M j)
        ((P.lhs n r).sum (fun t a => a • t.1.eval (productAction A) x)) =
      (LinearMap.proj j : productModule M →ₗ[R] M j)
        ((P.rhs n r).sum (fun t a => a • t.1.eval (productAction A) x))
    simpa only [Finsupp.sum, map_sum, map_smul, LinearMap.proj_apply, eval_product]
      using (A j).respects n r (fun i => x i j)

private theorem productModel_preserves {P : Presentation R} {M : ℕ → ModuleCat.{0} R}
    (A : ∀ j, Model P (M j)) (j : ℕ) :
    (productModel A).Preserves (A j) (LinearMap.proj j) := by
  intro n g x
  rfl

private abbrev Dual (R : Type) [CommRing R] := TrivSqZeroExt R R

private def dualProj (d i : ℤ) : Dual R →ₗ[R] Dual R :=
  if i = 0 then
    (TrivSqZeroExt.inlAlgHom R R R).toLinearMap.comp
      (TrivSqZeroExt.fstHom R R R).toLinearMap
  else if i = d then
    (TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.sndHom R R)
  else 0

private theorem dualProj_apply (d i : ℤ) (x : Dual R) :
    dualProj d i x =
      if i = 0 then TrivSqZeroExt.inl x.fst
      else if i = d then TrivSqZeroExt.inr x.snd
      else 0 := by
  unfold dualProj
  split_ifs <;> rfl

private theorem dualProj_mul_zero (d : ℤ) {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0)
    (a b : Dual R) : dualProj d i a * dualProj d j b = 0 := by
  by_cases hid : i = d <;> by_cases hjd : j = d <;>
    simp_all [dualProj_apply]

private theorem dualProj_mul (d : ℤ) (hd : d ≠ 0) (i j : ℤ) (a b : Dual R) :
    dualProj d (i + j) (dualProj d i a * dualProj d j b) =
      dualProj d i a * dualProj d j b := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp only [zero_add, dualProj_apply, ite_true, ← TrivSqZeroExt.inl_mul,
        TrivSqZeroExt.fst_inl]
    by_cases hjd : j = d
    · subst j
      simp only [zero_add, dualProj_apply, ite_true, if_neg hd,
        TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr]
    · simp [dualProj_apply, hj, hjd]
  by_cases hj : j = 0
  · subst j
    by_cases hid : i = d
    · subst i
      simp only [add_zero, dualProj_apply, ite_true, if_neg hd,
        TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.snd_inr]
    · simp [dualProj_apply, hi, hid]
  rw [dualProj_mul_zero d hi hj a b, map_zero]

private def dualGraded (d : ℤ) (hd : d ≠ 0) :
    KoszulAlgebra (ModuleCat.of R (Dual R)) where
  mul := LinearMap.mul R (Dual R)
  unit := 1
  assoc := mul_assoc
  unit_mul := one_mul
  mul_unit := mul_one
  proj := dualProj d
  proj_proj i j a := by
    by_cases hj : j = 0
    · subst j
      simp [dualProj_apply]
    by_cases hjd : j = d
    · subst j
      by_cases hi : i = 0
      · subst i
        simp [dualProj_apply, hd, Ne.symm hd]
      · simp [dualProj_apply, hi, hd]
    · simp [dualProj_apply, hj, hjd]
  finite_sum a := by
    refine ⟨{0, d}, ?_, ?_⟩
    · intro i h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [dualProj_apply, h.1, h.2]
    · change (∑ i ∈ ({0, d} : Finset ℤ), dualProj d i a) = a
      simpa [dualProj_apply, hd, Ne.symm hd] using TrivSqZeroExt.inl_fst_add_inr_snd_eq a
  unit_degree := by
    change dualProj d 0 (1 : Dual R) = 1
    simp [dualProj_apply]
  mul_degree i j a b ha hb := by
    change dualProj d i a = a at ha
    change dualProj d j b = b at hb
    change dualProj d (i + j) (a * b) = a * b
    simpa only [ha, hb] using dualProj_mul d hd i j a b
  koszul i j a b ha hb := by
    change dualProj d i a = a at ha
    change dualProj d j b = b at hb
    change a * b = if Even (i * j) then b * a else -(b * a)
    split
    · exact mul_comm a b
    · rename_i hn
      have hi : i ≠ 0 := by
        intro h
        exact hn (by simp [h])
      have hj : j ≠ 0 := by
        intro h
        exact hn (by simp [h])
      have hab : a * b = 0 := by
        simpa only [ha, hb] using dualProj_mul_zero d hi hj a b
      rw [mul_comm b a, hab, neg_zero]

theorem noOperadicDescription [Nontrivial R] : ¬ Nonempty (OperadicDescription R) := by
  rintro ⟨D⟩
  let degree (j : ℕ) : ℤ := (j : ℤ) + 1
  let M (_ : ℕ) := ModuleCat.of R (Dual R)
  let B (j : ℕ) : KoszulAlgebra (M j) := dualGraded (degree j) (by dsimp [degree]; omega)
  let A (j : ℕ) : Model D.presentation (M j) := (D.identify (M j)).symm (B j)
  let C := D.identify (productModule M) (productModel A)
  have hproj (j : ℕ) : C.Preserves (B j) (LinearMap.proj j) := by
    have hj := (D.preserves (productModel A) (A j) (LinearMap.proj j)).mp
      (productModel_preserves A j)
    simpa [C, A] using hj
  let x : productModule M := fun _ => TrivSqZeroExt.inr 1
  obtain ⟨s, hs, _⟩ := C.finite_sum x
  have hmem (j : ℕ) : degree j ∈ s := by
    by_contra hj
    have h := (hproj j).2.2 (degree j) x
    rw [hs (degree j) hj, map_zero] at h
    change (0 : Dual R) = dualProj (degree j) (degree j) (TrivSqZeroExt.inr 1) at h
    have hd : degree j ≠ 0 := by dsimp [degree]; omega
    rw [dualProj_apply, if_neg hd, if_pos rfl, TrivSqZeroExt.snd_inr] at h
    exact one_ne_zero ((congrArg TrivSqZeroExt.snd h).symm)
  have hinj : Function.Injective degree := by
    intro a b hab
    dsimp [degree] at hab
    omega
  exact (Set.infinite_of_injective_forall_mem hinj
    (fun j => Finset.mem_coe.mpr (hmem j))) s.finite_toSet

end OMA.P_mo_403519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403519.main) := by
  intro h
  exact OMA.P_mo_403519.noOperadicDescription (h ℤ)
