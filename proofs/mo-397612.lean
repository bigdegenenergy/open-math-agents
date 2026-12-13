import OMAStatements.S_mo_397612
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Group.Int.Even

open OMA.S_mo_397612
open scoped TensorProduct

namespace OMA.P_mo_397612

theorem multiple {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] k) {v : V} (hv : v ≠ 0) (x : V) :
    ∃ c : k, x = c • v := by
  have hn : e v ≠ 0 := fun h => hv (e.injective (h.trans e.map_zero.symm))
  refine ⟨e x / e v, e.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

theorem lineMap {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] k) (f : W ≃ₗ[k] k)
    (L : V →ₗ[k] W) {v : V} (h : L v ≠ 0) : Function.Bijective L := by
  have hv : v ≠ 0 := by rintro rfl; exact h L.map_zero
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := multiple e hv x
    rw [map_smul, smul_eq_zero] at hx
    simp [hx.resolve_right h]
  · intro w
    obtain ⟨c, rfl⟩ := multiple f h w
    exact ⟨c • v, L.map_smul c v⟩

theorem adjacent (m : ℕ) (i : Fin (m + 1)) :
    insertPerm m 2 i (Equiv.swap 0 1) = Equiv.swap i.castSucc i.succ := by
  apply Equiv.ext
  intro j
  change (if h : i.val ≤ j.val ∧ j.val < i.val + 2 then
      (⟨i.val + (Equiv.swap (0 : Fin 2) 1 ⟨j.val - i.val, by omega⟩).val, by omega⟩ :
        Fin (m + 2)) else j) = _
  by_cases h₀ : j = i.castSucc
  · subst j
    rw [Equiv.swap_apply_left, dif_pos (by simp)]
    have hh : (⟨i.castSucc.val - i.val, by simp⟩ : Fin 2) = 0 := by
      apply Fin.ext
      simp
    simp [hh, Fin.ext_iff]
  by_cases h₁ : j = i.succ
  · subst j
    rw [Equiv.swap_apply_right, dif_pos (by simp)]
    have hh : (⟨i.succ.val - i.val, by simp⟩ : Fin 2) = 1 := by
      apply Fin.ext
      simp
    simp [hh, Fin.ext_iff]
  rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁, dif_neg]
  intro h
  have v₀ : j.val ≠ i.val := fun e => h₀ (Fin.ext e)
  have v₁ : j.val ≠ i.val + 1 := fun e => h₁ (Fin.ext e)
  omega

end OMA.P_mo_397612

open OMA.P_mo_397612

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_397612.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k _ O _ _ A u C hS hH
    obtain ⟨hId, hMul, hLeft, hRight, hAssoc, hInsert, hSwap⟩ := hS
    obtain ⟨P, _, _, AP, uP, CP, F, _, _, hComp⟩ := hH
    have dim (n : ℕ) : Module.finrank k (O n) = 1 ∧ Module.finrank k (P n) = 1 := by
      have h := (F n).finrank_eq
      rw [Module.finrank_tensorProduct, Module.finrank_self] at h
      exact ⟨Nat.dvd_one.mp ⟨_, h.symm⟩, Nat.dvd_one.mp ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩⟩
    let E (n : ℕ) : O n ≃ₗ[k] k :=
      (Module.nonempty_linearEquiv_of_finrank_eq_one (dim n).1).some.symm
    let G (n : ℕ) : P n ≃ₗ[k] k :=
      (Module.nonempty_linearEquiv_of_finrank_eq_one (dim n).2).some.symm
    let z : O 0 := (E 0).symm 1
    let b : O 2 := (E 2).symm 1
    have generator {V : Type} [AddCommGroup V] [Module k V] (e : V ≃ₗ[k] k) :
        e.symm 1 ≠ 0 := by
      intro h
      have := congrArg e h
      simpa using this
    have hz : z ≠ 0 := generator (E 0)
    have hb : b ≠ 0 := generator (E 2)
    have tn (n : ℕ) (x : O n) (hx : x ≠ 0) :
        F n (x ⊗ₜ[k] (G n).symm 1) ≠ 0 := by
      intro h
      have ht : x ⊗ₜ[k] (G n).symm 1 = 0 :=
        (F n).injective (h.trans (F n).map_zero.symm)
      have hh := congrArg (fun t => TensorProduct.lid k k
        (TensorProduct.map (E n).toLinearMap (G n).toLinearMap t)) ht
      exact hx ((E n).injective (by simpa [TensorProduct.lid_tmul] using hh))
    have cn (m n : ℕ) (i : Fin (m + 1)) (x : O (m + 1)) (y : O n)
        (hx : x ≠ 0) (hy : y ≠ 0) : C m n i x y ≠ 0 := by
      intro h
      have hh := hComp m n i x y ((G (m + 1)).symm 1) ((G n).symm 1)
      rw [h, TensorProduct.zero_tmul, map_zero] at hh
      exact mul_ne_zero (tn _ x hx) (tn _ y hy) hh.symm
    let D (m : ℕ) (i : Fin (m + 1)) : O (m + 1) →ₗ[k] O m :=
      (C m 0 i).flip z
    have dB (m : ℕ) (i : Fin (m + 1)) : Function.Bijective (D m i) :=
      lineMap (E (m + 1)) (E m) (D m i) (cn m 0 i _ _ (generator (E (m + 1))) hz)
    have swap₂ : ∀ x, A 2 (Equiv.swap 0 1) x = x := by
      intro x
      have hs := hSwap 0 0 x z z
      have hp : swapBlock 0 0 = 1 := Equiv.ext fun j => Fin.elim0 j
      rw [hp, hId] at hs
      exact (dB 1 0).injective ((dB 0 0).injective hs)
    have acts (n : ℕ) (σ : Equiv.Perm (Fin n)) : A n σ = LinearEquiv.refl k (O n) := by
      cases n with
      | zero => rw [show σ = 1 from Equiv.ext fun j => Fin.elim0 j, hId]
      | succ n =>
        have hj (i : Fin n) : ∀ x, A (n + 1) (Equiv.swap i.castSucc i.succ) x = x := by
          cases n with
          | zero => exact Fin.elim0 i
          | succ m =>
            have he := hInsert m 2 i (Equiv.swap 0 1) ((E (m + 1)).symm 1) b
            rw [adjacent, swap₂] at he
            intro x
            obtain ⟨c, rfl⟩ := multiple (E (m + 2))
              (cn m 2 i _ _ (generator (E (m + 1))) hb) x
            rw [map_smul, he]
        have hc : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
          rw [Equiv.Perm.mclosure_swap_castSucc_succ]
          trivial
        apply LinearEquiv.ext
        exact Submonoid.closure_induction (fun p ⟨i, h⟩ => h ▸ hj i)
          (by simp [hId]) (fun p q _ _ hp hq x => by rw [hMul, hq, hp]; rfl) hc
    have dboth : D 1 0 b = D 1 1 b := by
      have hs := hSwap 0 1 b z u
      rw [swap₂, acts] at hs
      change C 0 1 0 (C 1 0 0 b z) u = C 1 0 1 (C 1 1 0 b u) z at hs
      rw [hRight, hRight] at hs
      exact hs
    have dassoc (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1))
        (x : O (m + 1)) (y : O (n + 1)) :
        D (m + n) ⟨i.val + j.val, by omega⟩ (C m (n+1) i x y) =
          C m n i x (D n j y) :=
      hAssoc m n 0 i j x y z
    have dadj (m : ℕ) (i : Fin (m + 1)) (w : O (m + 2)) :
        D (m + 1) i.castSucc w = D (m + 1) i.succ w := by
      obtain ⟨x, rfl⟩ := (lineMap (E (m + 1)) (E (m + 2)) ((C m 2 i).flip b)
        (cn m 2 i _ _ (generator (E (m + 1))) hb)).surjective w
      exact (dassoc m 1 i 0 x b).trans
        ((congrArg (C m 1 i x) dboth).trans (dassoc m 1 i 1 x b).symm)
    have dall (m : ℕ) (i : Fin (m + 1)) (w : O (m + 1)) : D m i w = D m 0 w := by
      cases m with
      | zero => rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]
      | succ m =>
        suffices h : ∀ j (hj : j < m + 2), D (m + 1) ⟨j, hj⟩ w = D (m + 1) 0 w from
          h i.val i.isLt
        intro j
        induction j with
        | zero => intro; rfl
        | succ j ih =>
          intro h
          exact (dadj m ⟨j, by omega⟩ w).symm.trans (ih (by omega))
    let φ : ∀ n, O n ≃ₗ[k] k := Nat.rec (motive := fun n => O n ≃ₗ[k] k) (E 0)
      (fun m e => (LinearEquiv.ofBijective (D m 0) (dB m 0)).trans e)
    have step (m : ℕ) (i : Fin (m + 1)) (w : O (m + 1)) :
        φ (m + 1) w = φ m (D m i w) := by
      rw [dall m i]
      rfl
    refine ⟨acts, φ, ?_, fun n σ x => by rw [acts]; rfl, ?_⟩
    · change E 0 (C 0 0 0 u z) = 1
      exact (congrArg (E 0) (hLeft 0 z)).trans ((E 0).apply_symm_apply 1)
    · intro m n i x y
      induction n with
      | zero =>
        obtain ⟨c, rfl⟩ := multiple (E 0) hz y
        have h : φ 0 z = 1 := (E 0).apply_symm_apply 1
        rw [step m i, map_smul, map_smul, map_smul, h]
        change c * φ m (D m i x) = φ m (D m i x) * (c * 1)
        rw [mul_one, mul_comm]
      | succ n ih =>
        rw [step n 0 y]
        exact (step (m+n) ⟨i.val, by omega⟩ _).trans
          ((congrArg (φ (m+n)) (dassoc m n i 0 x y)).trans (ih (D n 0 y)))
  · intro k _ d₁ d₂ n σ τ
    have hs : ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    refine ⟨by simp [suspDeg, mul_add], by simp [suspDeg], by simp [suspSign], ?_, ?_, ?_⟩
    · by_cases h : Even d₁ <;> simp [suspSign, h]
    · by_cases h₁ : Even d₁ <;> by_cases h₂ : Even d₂ <;>
        simp [suspSign, h₁, h₂, Int.even_add, hs]
    · by_cases h₁ : Even d₁ <;> simp [suspSign, h₁, hs]
  · intro X f g e u hf hg hi
    have he : e = u := by
      simpa [(hf _).1, (hf _).2, (hg _).1, (hg _).2] using hi u e e u
    subst u
    have hg' : f = g := by
      funext x y
      simpa [(hf _).1, (hf _).2, (hg _).1, (hg _).2] using hi x e e y
    subst g
    exact ⟨rfl, rfl,
      fun x y => by simpa [(hf _).1, (hf _).2] using (hi e y x e).symm,
      fun x y z => by simpa [(hf _).1, (hf _).2] using hi x y e z⟩
