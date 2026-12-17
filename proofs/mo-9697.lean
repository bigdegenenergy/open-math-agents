import OMAStatements.S_mo_9697
import Mathlib

open OMA.S_mo_9697
open Module Polynomial

namespace OMA.P_mo_9697

theorem tri_basis : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    finrank ℂ V = n → ∀ f : Module.End ℂ V,
    ∃ b : Basis (Fin n) ℂ V, ∀ i j : Fin n, j < i → b.repr (f (b j)) i = 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hV f
    exact ⟨Module.finBasisOfFinrankEq ℂ V hV, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ hV f
    haveI : Nontrivial (Module.Dual ℂ V) := by
      apply Module.nontrivial_of_finrank_pos (R := ℂ)
      rw [Subspace.dual_finrank_eq, hV]; omega
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f.dualMap
    obtain ⟨φ, hφ⟩ := hc.exists_hasEigenvector
    have hφf : ∀ v, φ (f v) = c * φ v := by
      intro v
      have := congrArg (fun ψ : Module.Dual ℂ V => ψ v) hφ.apply_eq_smul
      simpa using this
    have hφ0 : φ ≠ 0 := hφ.2
    obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
      by_contra h
      push_neg at h
      exact hφ0 (LinearMap.ext h)
    have hinv : ∀ w ∈ LinearMap.ker φ, f w ∈ LinearMap.ker φ := by
      intro w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hφf, hw, mul_zero]
    have hrange : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro z
      exact ⟨(z / φ v) • v, by simp [hv]⟩
    have hWr : finrank ℂ (LinearMap.ker φ) = n := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      rw [hrange, finrank_top, Module.finrank_self, hV] at this
      omega
    obtain ⟨b', hb'⟩ := ih (LinearMap.ker φ) hWr (f.restrict hinv)
    let u : Fin (n+1) → V := Fin.snoc (fun i => ((b' i : LinearMap.ker φ) : V)) v
    have hli : LinearIndependent ℂ u := by
      rw [linearIndependent_finSnoc]
      refine ⟨b'.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _), ?_⟩
      intro hmem
      have : v ∈ LinearMap.ker φ := by
        refine (Submodule.span_le.mpr ?_) hmem
        rintro _ ⟨i, rfl⟩
        exact (b' i).2
      exact hv this
    have hcard : Fintype.card (Fin (n+1)) = finrank ℂ V := by simp [hV]
    let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hB : ∀ i, B (Fin.castSucc i) = ((b' i : LinearMap.ker φ) : V) := by
      intro i; simp [B, u]
    refine ⟨B, ?_⟩
    intro i j hji
    have hj : j ≠ Fin.last n := by
      intro h; rw [h] at hji; exact absurd hji (not_lt.mpr (Fin.le_last i))
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    have key : f (B (Fin.castSucc j')) =
        ∑ k, (b'.repr (f.restrict hinv (b' j')) k) • B (Fin.castSucc k) := by
      rw [hB]
      have h1 := b'.sum_repr (f.restrict hinv (b' j'))
      have h2 := congrArg (fun x : LinearMap.ker φ => (x : V)) h1
      simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.restrict_coe_apply] at h2
      rw [← h2]
      simp [hB]
    rw [key, map_sum]
    simp only [map_smul, Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with hk
    · rw [hb' k j' ?_, zero_mul]
      rw [← hk] at hji
      exact Fin.castSucc_lt_castSucc_iff.mp hji
    · rw [mul_zero]

theorem tri_matrix {n : ℕ} (F : Matrix (Fin n) (Fin n) ℂ) :
    ∃ P Q T : Matrix (Fin n) (Fin n) ℂ, P * Q = 1 ∧ Q * P = 1 ∧ F = P * T * Q ∧
      T.IsUpperTriangular := by
  obtain ⟨B, hB⟩ := tri_basis n (Fin n → ℂ) (Module.finrank_fin_fun ℂ) (Matrix.toLin' F)
  let S := Pi.basisFun ℂ (Fin n)
  refine ⟨S.toMatrix B, B.toMatrix S, LinearMap.toMatrix B B (Matrix.toLin' F),
    S.toMatrix_mul_toMatrix_flip B, B.toMatrix_mul_toMatrix_flip S, ?_, ?_⟩
  · rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  · intro i j hij
    rw [LinearMap.toMatrix_apply]
    exact hB i j hij

theorem E_mul_apply {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) (A : skewSubmodule n) :
    exteriorSquareFrob (X * Y) A = exteriorSquareFrob X (exteriorSquareFrob Y A) := by
  apply Subtype.ext
  show X * Y * A.1 * (X * Y).transpose = X * (Y * A.1 * Y.transpose) * X.transpose
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem E_one_apply {n : ℕ} (A : skewSubmodule n) :
    exteriorSquareFrob (1 : Matrix (Fin n) (Fin n) ℂ) A = A := by
  apply Subtype.ext
  show 1 * A.1 * (1 : Matrix (Fin n) (Fin n) ℂ).transpose = A.1
  simp

theorem skew_apply {n : ℕ} (A : skewSubmodule n) (i j : Fin n) : A.1 j i = -A.1 i j := by
  have h : A.1.transpose = -A.1 := A.2
  have := congrFun (congrFun h i) j
  simpa using this

theorem skew_diag {n : ℕ} (A : skewSubmodule n) (i : Fin n) : A.1 i i = 0 := by
  have h := skew_apply A i i
  linear_combination h / 2

abbrev Idx (n : ℕ) := {p : Lex (Fin n × Fin n) // (ofLex p).1 < (ofLex p).2}

def idxEquiv (n : ℕ) : Idx n ≃ {p : Fin n × Fin n // p.1 < p.2} :=
  { toFun := fun p => ⟨ofLex p.1, p.2⟩, invFun := fun p => ⟨toLex p.1, p.2⟩,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }

noncomputable def skewMat {n : ℕ} (c : Idx n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if h : i < j then c ⟨toLex (i, j), h⟩
    else if h' : j < i then -c ⟨toLex (j, i), h'⟩ else 0

theorem skewMat_mem {n : ℕ} (c : Idx n → ℂ) : skewMat c ∈ skewSubmodule n := by
  change (skewMat c).transpose = -(skewMat c)
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewMat, Matrix.of_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp
  · simp [h, not_lt.mpr h.le]

noncomputable def skewEquiv (n : ℕ) : skewSubmodule n ≃ₗ[ℂ] (Idx n → ℂ) where
  toFun A p := A.1 (ofLex p.1).1 (ofLex p.1).2
  map_add' A B := rfl
  map_smul' c A := rfl
  invFun c := ⟨skewMat c, skewMat_mem c⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [skewMat, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h; simp [skew_diag]
    · simp [h, not_lt.mpr h.le]
      rw [skew_apply A i j, neg_neg]
  right_inv c := by
    funext p
    simp only [skewMat, Matrix.of_apply, dif_pos p.2]
    rfl

noncomputable def bS (n : ℕ) : Basis (Idx n) ℂ (skewSubmodule n) := Basis.ofEquivFun (skewEquiv n)

theorem card_idx (n : ℕ) : Fintype.card (Idx n) = n.choose 2 := by
  have e : Idx n ≃ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun := fun p => ⟨ofLex p.1, p.2⟩, invFun := fun p => ⟨toLex p.1, p.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem finrank_skew (n : ℕ) : finrank ℂ (skewSubmodule n) = n.choose 2 := by
  rw [Module.finrank_eq_card_basis (bS n), card_idx]

theorem bS_apply {n : ℕ} (r : Idx n) (k l : Fin n) :
    (bS n r).1 k l = (if k = (ofLex r.1).1 ∧ l = (ofLex r.1).2 then 1 else 0)
      - (if k = (ofLex r.1).2 ∧ l = (ofLex r.1).1 then 1 else 0) := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ := r
  change i < j at hij
  rw [bS, Basis.coe_ofEquivFun]
  change skewMat _ k l = _
  simp only [skewMat, Matrix.of_apply]
  change _ = (if k = i ∧ l = j then (1:ℂ) else 0) - (if k = j ∧ l = i then 1 else 0)
  rcases lt_trichotomy k l with h | h | h
  · rw [dif_pos h, Pi.single_apply]
    by_cases h1 : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_pos (show k = k ∧ l = l from ⟨rfl, rfl⟩),
        if_neg (show ¬ (k = l ∧ l = k) by rintro ⟨h1, -⟩; exact (ne_of_lt h) h1)]
      split_ifs with hh
      · simp
      · exact absurd rfl hh
    · have h2 : ¬ (k = j ∧ l = i) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm h hij
      rw [if_neg h1, if_neg h2, if_neg]
      · simp
      · intro he
        apply h1
        have := congrArg (fun x : Idx n => ofLex x.1) he
        simp only at this
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · subst h
    have h1 : ¬ (k = i ∧ k = j) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
    have h2 : ¬ (k = j ∧ k = i) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
    rw [dif_neg (lt_irrefl k), dif_neg (lt_irrefl k), if_neg h1, if_neg h2]
    simp
  · rw [dif_neg (not_lt.mpr h.le), dif_pos h, Pi.single_apply]
    by_cases h1 : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h1
      rw [if_neg (show ¬ (k = l ∧ l = k) by rintro ⟨h1, -⟩; exact (ne_of_lt h) h1.symm),
        if_pos (show k = k ∧ l = l from ⟨rfl, rfl⟩)]
      split_ifs with hh
      · simp
      · exact absurd rfl hh
    · have h2 : ¬ (k = i ∧ l = j) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm h hij
      rw [if_neg h1, if_neg h2, if_neg]
      · simp
      · intro he
        apply h1
        have := congrArg (fun x : Idx n => ofLex x.1) he
        simp only at this
        exact ⟨congrArg Prod.snd this, congrArg Prod.fst this⟩

theorem E_entry {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (p r : Idx n) :
    LinearMap.toMatrix (bS n) (bS n) (exteriorSquareFrob T) p r =
      T (ofLex p.1).1 (ofLex r.1).1 * T (ofLex p.1).2 (ofLex r.1).2
        - T (ofLex p.1).1 (ofLex r.1).2 * T (ofLex p.1).2 (ofLex r.1).1 := by
  rw [LinearMap.toMatrix_apply, bS, Basis.ofEquivFun_repr_apply]
  change (T * (bS n r).1 * T.transpose) (ofLex p.1).1 (ofLex p.1).2 = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bS_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem E_charpoly_tri {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) :
    (exteriorSquareFrob T).charpoly =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (X - C (T p.1.1 p.1.1 * T p.1.2 p.1.2)) := by
  rw [← LinearMap.charpoly_toMatrix (exteriorSquareFrob T) (bS n)]
  rw [Matrix.charpoly_of_isUpperTriangular]
  · refine Fintype.prod_equiv (idxEquiv n) _ _ ?_
    intro p
    rw [E_entry]
    have h0 : T (ofLex p.1).2 (ofLex p.1).1 = 0 := hT p.2
    rw [h0, mul_zero, sub_zero]
    rfl
  · intro p r hrp
    obtain ⟨⟨a, b⟩, hab⟩ := p
    obtain ⟨⟨i, j⟩, hij⟩ := r
    change a < b at hab
    change i < j at hij
    change toLex (i, j) < toLex (a, b) at hrp
    rw [Prod.Lex.toLex_lt_toLex] at hrp
    rw [E_entry]
    change T a i * T b j - T a j * T b i = 0
    rcases hrp with h | ⟨h1, h2⟩
    · have h3 : T a i = 0 := hT h
      have h4 : T b i = 0 := hT (h.trans hab)
      rw [h3, h4]; ring
    · change i = a at h1
      change j < b at h2
      subst h1
      have h3 : T b j = 0 := hT h2
      have h4 : T b i = 0 := hT hab
      rw [h3, h4]; ring

theorem smul_id_charpoly (q : ℂ) : ((q • LinearMap.id : Module.End ℂ ℂ)).charpoly = X - C q := by
  rw [← LinearMap.charpoly_toMatrix _ (Basis.singleton (Fin 1) ℂ)]
  rw [Matrix.charpoly_of_isUpperTriangular]
  · simp [LinearMap.toMatrix_apply]
  · intro i j h
    exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

theorem trace_pow_tri {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsUpperTriangular) (m : ℕ) :
    ∀ i, (T ^ m) i i = T i i ^ m := by
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · have : (T ^ m) i k = 0 := (hT.pow m) h
        rw [this, zero_mul]
      · have : T k i = 0 := hT h
        rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem spec (n : ℕ) (q : ℝ) (F : Matrix (Fin n) (Fin n) ℂ) :
    ∃ α : Fin n → ℂ,
      F.charpoly = ∏ i : Fin n, (X - C (α i)) ∧
      (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
            ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (X - C (α p.1.1 * α p.1.2)) ∧
      (∀ x, Module.End.HasEigenvalue (Matrix.toLin' F) x ↔ ∃ i, x = α i) ∧
      (∀ μ, (sym2H2Frob q F).HasEigenvalue μ ↔
          μ = q ∨ ∃ p : {p : Fin n × Fin n // p.1 < p.2}, μ = α p.1.1 * α p.1.2) ∧
      (∀ m : ℕ, (F ^ m).trace = ∑ i, α i ^ m) := by
  obtain ⟨P, Q, T, hPQ, hQP, hF, hT⟩ := tri_matrix F
  refine ⟨fun i => T i i, ?_⟩
  have hc1 : F.charpoly = ∏ i : Fin n, (X - C (T i i)) := by
    rw [hF, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one,
      Matrix.charpoly_of_isUpperTriangular _ hT]
  let cE : skewSubmodule n ≃ₗ[ℂ] skewSubmodule n :=
    LinearEquiv.ofLinear (exteriorSquareFrob P) (exteriorSquareFrob Q)
      (by ext A : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [← E_mul_apply, hPQ, E_one_apply])
      (by ext A : 1; simp only [LinearMap.comp_apply, LinearMap.id_apply]
          rw [← E_mul_apply, hQP, E_one_apply])
  have hconj : cE.conj (exteriorSquareFrob T) = exteriorSquareFrob F := by
    ext A : 1
    rw [LinearEquiv.conj_apply_apply, hF, E_mul_apply, E_mul_apply]
    rfl
  have hc2 : (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
      ∏ p : {p : Fin n × Fin n // p.1 < p.2}, (X - C (T p.1.1 p.1.1 * T p.1.2 p.1.2)) := by
    rw [sym2H2Frob, LinearMap.charpoly_prodMap, smul_id_charpoly, ← hconj,
      LinearEquiv.charpoly_conj, E_charpoly_tri T hT]
  refine ⟨hc1, hc2, ?_, ?_, ?_⟩
  · intro x
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hc1,
      Polynomial.isRoot_prod]
    simp only [Finset.mem_univ, true_and, Polynomial.root_X_sub_C]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  · intro μ
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hc2, Polynomial.root_mul,
      Polynomial.isRoot_prod]
    simp only [Finset.mem_univ, true_and, Polynomial.root_X_sub_C]
    constructor
    · rintro (h | ⟨p, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨p, h.symm⟩
    · rintro (h | ⟨p, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨p, h.symm⟩
  · intro m
    have hpow : F ^ m = P * T ^ m * Q := by
      induction m with
      | zero => simp [hPQ]
      | succ m ih =>
        rw [pow_succ, ih, hF, pow_succ]
        calc P * T ^ m * Q * (P * T * Q) = P * T ^ m * (Q * P) * T * Q := by
              simp only [Matrix.mul_assoc]
          _ = P * (T ^ m * T) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hpow, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun i _ => trace_pow_tri T hT m i

theorem pair_eig {n : ℕ} (q : ℝ) (F : Matrix (Fin n) (Fin n) ℂ) (α : Fin n → ℂ)
    (hμ : ∀ μ, (sym2H2Frob q F).HasEigenvalue μ ↔
          μ = q ∨ ∃ p : {p : Fin n × Fin n // p.1 < p.2}, μ = α p.1.1 * α p.1.2)
    (u v : Fin n) (huv : u ≠ v) : (sym2H2Frob q F).HasEigenvalue (α u * α v) := by
  rw [hμ]
  right
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨⟨(u, v), h⟩, rfl⟩
  · exact ⟨⟨(v, u), h⟩, mul_comm _ _⟩

theorem part3 (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : 3 ≤ n) (F : Matrix (Fin n) (Fin n) ℂ) :
    (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ↔
      (∀ α : ℂ, Module.End.HasEigenvalue (Matrix.toLin' F) α → ‖α‖ = Real.sqrt q) := by
  obtain ⟨α, -, -, hx, hμ, -⟩ := spec n q F
  constructor
  · intro hH x hxe
    obtain ⟨i, rfl⟩ := (hx x).mp hxe
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
          Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp)⟩
      · by_cases h1 : i.val = 1
        · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
            Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp)⟩
        · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp; omega),
            Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp)⟩
    have hab := hH _ (pair_eig q F α hμ i j hij)
    have hac := hH _ (pair_eig q F α hμ i k hik)
    have hbc := hH _ (pair_eig q F α hμ j k hjk)
    rw [norm_mul] at hab hac hbc
    have ha : 0 ≤ ‖α i‖ := norm_nonneg _
    have h1 : ‖α i‖ ^ 2 * (‖α j‖ * ‖α k‖) = (‖α i‖ * ‖α j‖) * (‖α i‖ * ‖α k‖) := by ring
    rw [hab, hac] at h1
    rw [hbc] at h1
    have h2 : ‖α i‖ ^ 2 = q := by
      have := mul_right_cancel₀ hq.ne' (h1.trans (mul_comm q q))
      exact this
    rw [← h2, Real.sqrt_sq ha]
  · intro hH1 μ hμe
    have hall : ∀ i, ‖α i‖ = Real.sqrt q := fun i => hH1 _ ((hx _).mpr ⟨i, rfl⟩)
    rcases (hμ μ).mp hμe with h | ⟨p, h⟩
    · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    · rw [h, norm_mul, hall, hall, Real.mul_self_sqrt hq.le]

end OMA.P_mo_9697

theorem OMA.solution : type_of% @OMA.S_mo_9697.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro g g₁ g₂ hg hs
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hg
    have h2 : 2 * (2 + t) - 1 = 3 + 2 * t := by omega
    rw [h2]
    zify at hs ⊢
    nlinarith [sq_nonneg ((g₁ : ℤ) - g₂)]
  · intro n q F
    obtain ⟨α, h1, h2, -⟩ := OMA.P_mo_9697.spec n q F
    refine ⟨?_, α, h1, h2⟩
    rw [Module.finrank_prod, Module.finrank_self, OMA.P_mo_9697.finrank_skew]
  · intro q hq g hg F
    exact OMA.P_mo_9697.part3 q hq (2 * g) (by omega) F
  · intro q hq
    refine ⟨Matrix.diagonal ![(q : ℂ), 1], ?_, 1, ?_, ?_⟩
    · have hmap : sym2H2Frob q (Matrix.diagonal ![(q : ℂ), 1]) = (q : ℂ) • LinearMap.id := by
        apply LinearMap.ext
        rintro ⟨c, A⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          show Matrix.diagonal ![(q : ℂ), 1] * A.1 * (Matrix.diagonal ![(q : ℂ), 1]).transpose
            = (q : ℂ) • A.1
          rw [Matrix.diagonal_transpose]
          ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          have h00 := OMA.P_mo_9697.skew_diag A 0
          have h11 := OMA.P_mo_9697.skew_diag A 1
          fin_cases i <;> fin_cases j <;> simp [h00, h11, mul_comm]
      intro μ hμ
      rw [hmap] at hμ
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have h := hv.apply_eq_smul
      have hne := hv.2
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
      have h' : (q : ℂ) = μ := smul_left_injective ℂ hne h
      rw [← h', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    · apply Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single 1 1)
      refine ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        funext x
        fin_cases x <;> simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      · intro h
        have := congrFun h 1
        simp at this
    · rw [norm_one]
      intro h
      have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
      rw [← h] at h2
      linarith
  · intro q hq g g' hg' F F' ι hinj hcomm hH α hα
    obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
    have hFv := hv.apply_eq_smul
    have hne : ι v ≠ 0 := by
      intro h
      exact hv.2 (hinj (h.trans (map_zero ι).symm))
    have hα' : Module.End.HasEigenvalue (Matrix.toLin' F') α := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := ι v)
      refine ⟨?_, hne⟩
      rw [Module.End.mem_eigenspace_iff]
      have := congrArg (fun f => f v) hcomm
      simp only [LinearMap.comp_apply] at this
      rw [← this, hFv, map_smul]
    exact (OMA.P_mo_9697.part3 q hq (2 * g') (by omega) F').mp hH α hα'
  · intro q hq g hg F hH m
    obtain ⟨α, -, -, hx, -, htr⟩ := OMA.P_mo_9697.spec (2 * g) q F
    have hall : ∀ i, ‖α i‖ = Real.sqrt q := fun i =>
      (OMA.P_mo_9697.part3 q hq (2 * g) (by omega) F).mp hH _ ((hx _).mpr ⟨i, rfl⟩)
    rw [htr m]
    calc ‖∑ i, α i ^ m‖ ≤ ∑ i, ‖α i ^ m‖ := norm_sum_le _ _
      _ = ∑ _i : Fin (2 * g), Real.sqrt q ^ m := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_pow, hall]
      _ = (2 * g : ℝ) * Real.sqrt q ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
