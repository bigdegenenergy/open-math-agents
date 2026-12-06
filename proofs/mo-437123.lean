import OMAStatements.S_mo_437123
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_437123
open AlgebraicGeometry CategoryTheory
open scoped BigOperators AlgebraicGeometry

namespace OMA.P_mo_437123

lemma det_of_minors {R : Type*} [CommRing R] {k m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (c : Fin k ↪ Fin m)
    (h : ∀ r : Fin k ↪ Fin m, (A.submatrix r c).det = 0) : A.det = 0 := by
  classical
  induction m with
  | zero =>
    have hk := Fintype.card_le_of_embedding c
    simp only [Fintype.card_fin] at hk
    have : k = 0 := by omega
    subst k
    simpa using h c
  | succ m ih =>
    by_cases he : k = m + 1
    · subst k
      rw [← Matrix.det_submatrix_equiv_self c.equivOfFiniteSelfEmbedding A]
      exact h c
    · have hc := Fintype.card_le_of_embedding c
      simp only [Fintype.card_fin] at hc
      have hns : ¬ Function.Surjective c := by
        intro hs
        have := Fintype.card_le_of_surjective c hs
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨j, hj⟩ : ∃ j, ∀ a, c a ≠ j := by
        simpa only [Function.Surjective, not_forall, not_exists] using hns
      have hpre : ∀ a : Fin k, ∃ b : Fin m, j.succAbove b = c a := by
        intro a
        change c a ∈ Set.range j.succAbove
        rw [Fin.range_succAbove]
        simpa [eq_comm] using hj a
      choose d hd using hpre
      let d' : Fin k ↪ Fin m := ⟨d, fun a b hab => c.injective (by rw [← hd a, ← hd b, hab])⟩
      rw [Matrix.det_succ_column A j]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hsub : (A.submatrix i.succAbove j.succAbove).det = 0 := by
        apply ih _ d'
        intro r
        convert h (r.trans i.succAboveEmb) using 1
        congr 1
        ext a b
        exact congrArg (A (i.succAbove (r a))) (hd b)
      simp [hsub]

universe u

lemma test_iff {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) :
    DeterminantTest R M n ↔ ∀ (k : ℕ) (q : (Fin (k+n) → R) →ₗ[R] M),
      Function.Surjective q → minorIdeal (k := k) (n := n) q = ⊥ := by
  classical
  constructor
  · intro H k q hq
    apply le_antisymm _ bot_le
    apply Ideal.span_le.mpr
    rintro z ⟨r,v,hv,rfl⟩
    let p := Set.range r
    have hp : Fintype.card p = k := (Fintype.card_congr r.toEquivRange).symm.trans (Fintype.card_fin k)
    have hc : Fintype.card (pᶜ : Set (Fin (k+n))) = n := by
      change Fintype.card {x : Fin (k+n) // x ∉ p} = n
      rw [Fintype.card_subtype_compl, Fintype.card_fin, hp]
      omega
    let e : Fin k ⊕ Fin n ≃ Fin (k+n) :=
      (Equiv.sumCongr r.toEquivRange (Fintype.equivOfCardEq (by simpa using hc.symm))).trans
        (Equiv.Set.sumCompl p)
    have er (j : Fin k) : e (Sum.inl j) = r j := rfl
    let B : Matrix (Fin (k+n)) (Fin (k+n)) R := Matrix.of (fun i j =>
      match e.symm j with
      | Sum.inl a => v a i
      | Sum.inr b => if i = e (Sum.inr b) then 1 else 0)
    let y : Fin n → M := fun b => q (fun i => if i = e (Sum.inr b) then 1 else 0)
    have hB : B.det = 0 := H k q hq B y (by
      intro j
      obtain ⟨a,rfl⟩ := e.surjective j
      cases a with
      | inl a => simpa [B, hv] using (Submodule.zero_mem (Submodule.span R (Set.range y)))
      | inr b => simpa [B, y] using (Submodule.subset_span (R := R) (Set.mem_range_self b) :
          y b ∈ Submodule.span R (Set.range y)))
    have HB : B.submatrix e e = Matrix.fromBlocks (Matrix.of (fun i j => v j (r i)))
        (0 : Matrix (Fin k) (Fin n) R) (Matrix.of (fun i j => v j (e (Sum.inr i))))
        (1 : Matrix (Fin n) (Fin n) R) := by
      ext i j
      cases i <;> cases j <;> simp [B, Matrix.one_apply, Matrix.submatrix_apply] <;> simp [er]
    rw [← Matrix.det_submatrix_equiv_self e B, HB, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one] at hB
    exact Ideal.mem_bot.mpr hB
  · intro H k q hq B y hy
    have hminor (r : Fin k ↪ Fin (k+n)) (v : Fin k → Fin (k+n) → R)
        (hv : ∀ j, q (v j) = 0) : (Matrix.of (fun i j => v j (r i))).det = 0 := by
      have hh := Ideal.subset_span (a := (Matrix.of (fun i j => v j (r i))).det)
        (s := {z | ∃ (r : Fin k ↪ Fin (k+n)) (v : Fin k → Fin (k+n) → R),
            (∀ j, q (v j) = 0) ∧ z = Matrix.det (fun i j => v j (r i))})
        ⟨r,v,hv,rfl⟩
      change _ ∈ minorIdeal q at hh
      simpa [H k q hq] using hh
    choose w hw using fun a => hq (y a)
    choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R).mp (hy j)
    let v : Fin (k+n) → Fin (k+n) → R := fun j => (fun i => B i j) - ∑ a, c j a • w a
    have hv (j) : q (v j) = 0 := by simp [v, map_sum, hw, hc j]
    let g (j : Fin (k+n)) (a : Option (Fin n)) : Fin (k+n) → R :=
      match a with
      | none => v j
      | some b => c j b • w b
    have hsum (j) : (∑ a, g j a) = fun i => B i j := by
      rw [Fintype.sum_option]
      simp [g, v]
    rw [← Matrix.det_transpose]
    change Matrix.detRowAlternating B.transpose = 0
    have heq : B.transpose = fun j => ∑ a, g j a := by ext j i; exact congrFun (hsum j).symm i
    rw [heq]
    change Matrix.detRowAlternating.toMultilinearMap (fun j => ∑ a, g j a) = 0
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    let W : Matrix (Fin (k+n)) (Fin (k+n)) R := Matrix.of (fun i j =>
      match a j with
      | none => v j i
      | some b => w b i)
    have he : (fun j => g j (a j)) = fun j =>
        (match a j with | none => (1 : R) | some b => c j b) • (fun i => W i j) := by
      funext j
      cases h : a j <;> simp [g, W, h]
    rw [he]
    change Matrix.detRowAlternating _ = 0
    suffices hW : W.det = 0 by
      let coeff := fun j : Fin (k+n) => match a j with | none => (1 : R) | some b => c j b
      have hm := (Matrix.detRowAlternating (R := R) (n := Fin (k+n))).map_smul_univ
        coeff (fun j i => W i j)
      change Matrix.detRowAlternating (fun j => coeff j • (fun i => W i j)) = 0
      rw [hm]
      rw [← Matrix.det_transpose W] at hW
      change Matrix.detRowAlternating (fun j i => W i j) = 0 at hW
      rw [hW, smul_zero]
    by_cases hdup : ∃ i j b, i ≠ j ∧ a i = some b ∧ a j = some b
    · obtain ⟨i,j,b,hij,hi,hj⟩ := hdup
      exact Matrix.det_zero_of_column_eq hij (fun l => by simp [W, hi, hj])
    · let p := fun j => a j = none
      have hex (j : {j // ¬ p j}) : ∃ b, a j.1 = some b := by
        cases h : a j.1 with
        | none => exact False.elim (j.2 h)
        | some b => exact ⟨b,rfl⟩
      choose b hb using hex
      have hinj : Function.Injective b := by
        intro i j hij
        apply Subtype.ext
        by_contra hne
        exact hdup ⟨i.1,j.1,b i,hne,hb i,hij ▸ hb j⟩
      have hcard := Fintype.card_le_of_injective b hinj
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin] at hcard
      obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := {j // p j}) (by simp; omega)
      let rr := r.trans (Function.Embedding.subtype p)
      apply det_of_minors W rr
      intro s
      convert hminor s (fun j => v (rr j)) (fun j => hv (rr j)) using 1
      congr 1
      ext i j
      have h := (r j).2
      change a (rr j) = none at h
      simp [W, h, Matrix.submatrix_apply]

end OMA.P_mo_437123

open OMA.P_mo_437123

theorem OMA.solution : type_of% @OMA.S_mo_437123.main := by
  intro S F n I hi T f
  have hh : HasDeterminantTest ((Scheme.Modules.pullback f).obj F) n ↔ I.comap f = ⊥ := by
    constructor
    · intro ht
      apply Scheme.IdealSheafData.ext
      funext U
      obtain ⟨⟨k,q,hq⟩,h⟩ := hi T f U
      rw [h k q hq, Scheme.IdealSheafData.ideal_bot]
      exact (test_iff n).mp (ht U) k q hq
    · intro ht U
      apply (test_iff n).mpr
      intro k q hq
      rw [← (hi T f U).2 k q hq, ht, Scheme.IdealSheafData.ideal_bot]
      rfl
  rw [hh, ← le_bot_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le,
    Scheme.IdealSheafData.map_bot]
  constructor
  · intro h
    have h' : I.subschemeι.ker ≤ f.ker := by simpa using h
    refine ⟨IsClosedImmersion.lift I.subschemeι f h', IsClosedImmersion.lift_fac _ _ _, ?_⟩
    intro g hg
    rw [← cancel_mono I.subschemeι, hg, IsClosedImmersion.lift_fac]
  · rintro ⟨g,hg,_⟩
    rw [← hg]
    simpa using Scheme.Hom.le_ker_comp g I.subschemeι
