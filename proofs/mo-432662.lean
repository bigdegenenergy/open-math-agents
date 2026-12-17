import OMAStatements.S_mo_432662
import Mathlib

open OMA.S_mo_432662

namespace OMA.P_mo_432662

open Matrix Module

lemma le_rank_of_det {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n k) {s : ℕ} (f : Fin s → m) (g : Fin s → n)
    (h : (A.submatrix f g).det ≠ 0) : s ≤ A.rank := by
  have h1 := rank_submatrix_le A f g
  rwa [rank_of_det_ne_zero h, Fintype.card_fin] at h1

lemma exists_minor {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n k) : ∃ (f : Fin A.rank → m) (g : Fin A.rank → n),
      (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent'.{0} k A.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = A.rank := by
    rw [rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let B := A.submatrix id a
  have hBcol : B.col = A.col ∘ a := rfl
  have hBr : B.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, hBcol, finrank_span_eq_card hli]
  obtain ⟨μ, b, hb, hsp2, hli2⟩ := exists_linearIndependent'.{0} k B.row
  have : Finite μ := Finite.of_injective b hb
  let _ : Fintype μ := Fintype.ofFinite μ
  have hμ : Fintype.card μ = Fintype.card κ := by
    rw [← hBr, rank_eq_finrank_span_row, ← hsp2, finrank_span_eq_card hli2]
  let σ : μ ≃ κ := Fintype.equivOfCardEq hμ
  let e : Fin A.rank ≃ μ := (Fintype.equivFinOfCardEq (hμ.trans hκ)).symm
  let C := A.submatrix b (a ∘ σ)
  have hC : LinearIndependent k C.row := by
    have : C.row = (LinearEquiv.funCongrLeft k k σ).toLinearMap ∘ (B.row ∘ b) := by
      ext i j; rfl
    rw [this]
    exact hli2.map' _ (LinearEquiv.ker _)
  have hCdet : C.det ≠ 0 :=
    ((isUnit_iff_isUnit_det C).mp (linearIndependent_rows_iff_isUnit.mp hC)).ne_zero
  refine ⟨b ∘ e, a ∘ σ ∘ e, ?_⟩
  have : A.submatrix (b ∘ e) (a ∘ σ ∘ e) = C.submatrix e e := rfl
  rw [this, det_submatrix_equiv_self]
  exact hCdet

lemma det_sub_map (k : Type) [Field k] {m n : Type} {s : ℕ} (A : Matrix m n ℤ)
    (f : Fin s → m) (g : Fin s → n) :
    ((A.map (Int.castRingHom k)).submatrix f g).det = (((A.submatrix f g).det : ℤ) : k) := by
  rw [show (A.map (Int.castRingHom k)).submatrix f g = (A.submatrix f g).map (Int.castRingHom k)
    from rfl]
  exact (RingHom.map_det (Int.castRingHom k) (A.submatrix f g)).symm

lemma rank_le_of_minors {k₁ k₂ : Type} [Field k₁] [Field k₂] {m n : Type} [Fintype m]
    [Fintype n] (A : Matrix m n ℤ)
    (h : ∀ (s : ℕ) (f : Fin s → m) (g : Fin s → n),
      (((A.submatrix f g).det : ℤ) : k₁) ≠ 0 → (((A.submatrix f g).det : ℤ) : k₂) ≠ 0) :
    (A.map (Int.castRingHom k₁)).rank ≤ (A.map (Int.castRingHom k₂)).rank := by
  obtain ⟨f, g, hfg⟩ := exists_minor (A.map (Int.castRingHom k₁))
  apply le_rank_of_det _ f g
  rw [det_sub_map] at hfg ⊢
  exact h _ f g hfg

lemma cast_ne_zero_of_char {k₁ k₂ : Type} [Field k₁] [Field k₂]
    (h : ringChar k₁ = ringChar k₂) (d : ℤ) : (d : k₁) ≠ 0 → (d : k₂) ≠ 0 := by
  intro h1 h2
  apply h1
  rw [CharP.intCast_eq_zero_iff k₁ (ringChar k₁), h]
  exact (CharP.intCast_eq_zero_iff k₂ (ringChar k₂) d).mp h2

lemma rank_eq_of_char {k₁ k₂ : Type} [Field k₁] [Field k₂] (h : ringChar k₁ = ringChar k₂)
    {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    (A.map (Int.castRingHom k₁)).rank = (A.map (Int.castRingHom k₂)).rank :=
  le_antisymm (rank_le_of_minors A fun _ _ _ => cast_ne_zero_of_char h _)
    (rank_le_of_minors A fun _ _ _ => cast_ne_zero_of_char h.symm _)

lemma rank_le_rat (k : Type) [Field k] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    (A.map (Int.castRingHom k)).rank ≤ (A.map (Int.castRingHom ℚ)).rank :=
  rank_le_of_minors A fun _ _ _ h1 => by
    intro h2
    apply h1
    rw [Int.cast_eq_zero] at h2
    rw [h2, Int.cast_zero]

lemma rank_eq_rat_large {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], (ringChar k = 0 ∨ N < ringChar k) →
      (A.map (Int.castRingHom k)).rank = (A.map (Int.castRingHom ℚ)).rank := by
  obtain ⟨f, g, hfg⟩ := exists_minor (A.map (Int.castRingHom ℚ))
  rw [det_sub_map] at hfg
  have hd : (A.submatrix f g).det ≠ 0 := by
    intro h; apply hfg; rw [h, Int.cast_zero]
  refine ⟨(A.submatrix f g).det.natAbs, fun k _ hk => le_antisymm (rank_le_rat k A) ?_⟩
  apply le_rank_of_det _ f g
  rw [det_sub_map]
  intro h0
  rw [CharP.intCast_eq_zero_iff k (ringChar k)] at h0
  rcases hk with hk | hk
  · rw [hk, Nat.cast_zero, zero_dvd_iff] at h0
    exact hd h0
  · have h1 := Int.natAbs_dvd_natAbs.mpr h0
    rw [Int.natAbs_natCast] at h1
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h1
    omega

/-- rank of the base-changed differential -/
noncomputable def rk (k : Type) [Field k] (C : IntegralCochainComplex) (j : ℕ) : ℕ :=
  ((C.diff j).map (Int.castRingHom k)).rank

lemma finrank_range_diffMap (k : Type) [Field k] (C : IntegralCochainComplex) (j : ℕ) :
    finrank k (LinearMap.range (diffMap k C j)) = rk k C j := by
  rw [diffMap, Matrix.toLin'_apply']
  rfl

lemma finrank_cocycles (k : Type) [Field k] (C : IntegralCochainComplex) (j : ℕ) :
    finrank k (cocycles k C j) + rk k C j = C.rank j := by
  have h := LinearMap.finrank_range_add_finrank_ker (diffMap k C j)
  rw [Module.finrank_fin_fun, finrank_range_diffMap] at h
  unfold cocycles
  omega

lemma coh_aux (k : Type) [Field k] (C : IntegralCochainComplex) (i : ℕ)
    (hle : coboundaries k C i ≤ cocycles k C i) :
    finrank k (Cohomology k C i) + finrank k (coboundaries k C i) = finrank k (cocycles k C i) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((coboundaries k C i).comap (cocycles k C i).subtype)
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)] at h1
  exact h1

lemma coh0 (k : Type) [Field k] (C : IntegralCochainComplex) :
    finrank k (Cohomology k C 0) + rk k C 0 = C.rank 0 := by
  have hb : coboundaries k C 0 = ⊥ := rfl
  have h := coh_aux k C 0 (by rw [hb]; exact bot_le)
  have hfb : finrank k (coboundaries k C 0) = 0 := by rw [hb]; exact finrank_bot k _
  have := finrank_cocycles k C 0
  omega

lemma cohS (k : Type) [Field k] (C : IntegralCochainComplex) (j : ℕ) :
    finrank k (Cohomology k C (j + 1)) + rk k C (j + 1) + rk k C j = C.rank (j + 1) := by
  have hb : coboundaries k C (j + 1) = LinearMap.range (diffMap k C j) := rfl
  have hle : coboundaries k C (j + 1) ≤ cocycles k C (j + 1) := by
    rw [hb]
    rintro x ⟨y, rfl⟩
    have hcomp : (diffMap k C (j + 1)).comp (diffMap k C j) = 0 := by
      rw [diffMap, diffMap, ← Matrix.toLin'_mul, ← Matrix.map_mul, C.diff_comp]
      simp
    exact LinearMap.congr_fun hcomp y
  have h := coh_aux k C (j + 1) hle
  have hfb : finrank k (coboundaries k C (j + 1)) = rk k C j := by
    rw [hb, finrank_range_diffMap]
  have := finrank_cocycles k C (j + 1)
  omega

lemma rk_eq_zero_of_rank (k : Type) [Field k] (C : IntegralCochainComplex) (j : ℕ)
    (h : C.rank j = 0) : rk k C j = 0 := by
  have := rank_le_card_width ((C.diff j).map (Int.castRingHom k))
  rw [Fintype.card_fin] at this
  unfold rk
  omega

lemma rk_bound (k : Type) [Field k] (C : IntegralCochainComplex) : rk k C C.bound = 0 := by
  have := rank_le_card_height ((C.diff C.bound).map (Int.castRingHom k))
  rw [Fintype.card_fin] at this
  have h0 : C.rank (C.bound + 1) = 0 := C.rank_eq_zero _ (by omega)
  unfold rk
  omega

lemma euler_aux (h n r : ℕ → ℕ) (h0 : h 0 + r 0 = n 0)
    (hs : ∀ j, h (j + 1) + r (j + 1) + r j = n (j + 1)) :
    ∀ t, ∑ i ∈ Finset.range (t + 1), (-1 : ℤ) ^ i * (h i : ℤ) =
      ∑ i ∈ Finset.range (t + 1), (-1 : ℤ) ^ i * (n i : ℤ) - (-1) ^ t * (r t : ℤ) := by
  intro t
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (t + 1)]
    have e : (n (t + 1) : ℤ) = h (t + 1) + r (t + 1) + r t := by exact_mod_cast (hs t).symm
    rw [e, pow_succ]
    ring

/-- integer incidence matrix -/
def IM (a m : ℕ) (w : ℕ × ℕ × ℕ) : Matrix (weightBasis a m w) (weightBasis (a - 1) (m + 1) w) ℤ :=
  fun t s => incidenceEntry s.1 t.1

lemma flag_dims (k : Type) [Field k] (a m : ℕ) (w : ℕ × ℕ × ℕ) :
    finrank k (FlagH1 k a m w) + ((IM a m w).map (Int.castRingHom k)).rank =
      Fintype.card (weightBasis (a - 1) (m + 1) w) ∧
    finrank k (FlagH2 k a m w) + ((IM a m w).map (Int.castRingHom k)).rank =
      Fintype.card (weightBasis a m w) := by
  have hf : flagIncidenceMap k a m w = Matrix.toLin' ((IM a m w).map (Int.castRingHom k)) := rfl
  have hr : ((IM a m w).map (Int.castRingHom k)).rank =
      finrank k (LinearMap.range (flagIncidenceMap k a m w)) := by
    rw [hf, Matrix.toLin'_apply']; rfl
  rw [hr]
  constructor
  · have := LinearMap.finrank_range_add_finrank_ker (flagIncidenceMap k a m w)
    rw [Module.finrank_fintype_fun_eq_card] at this
    show finrank k (LinearMap.ker _) + _ = _
    omega
  · have := Submodule.finrank_quotient_add_finrank (LinearMap.range (flagIncidenceMap k a m w))
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this

lemma rank_eq_of_left_inv {k : Type} [Field k] {s : ℕ} (A B : Matrix (Fin s) (Fin s) ℤ) (c : ℤ)
    (hBA : B * A = c • 1) (hc : (c : k) ≠ 0) : (A.map (Int.castRingHom k)).rank = s := by
  have h1 : B.map (Int.castRingHom k) * A.map (Int.castRingHom k) = (c : k) • 1 := by
    rw [← Matrix.map_mul, hBA]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        eq_intCast]
    · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, map_zero]
  have h2 : ((c : k)⁻¹ • B.map (Int.castRingHom k)) * A.map (Int.castRingHom k) = 1 := by
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [rank_of_isUnit _ (IsUnit.of_mul_eq_one_right _ h2), Fintype.card_fin]

lemma le_rank_of_left_inv {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n] {s : ℕ}
    (A : Matrix m n ℤ) (f : Fin s → m) (g : Fin s → n) (B : Matrix (Fin s) (Fin s) ℤ) (c : ℤ)
    (hBA : B * A.submatrix f g = c • 1) (hc : (c : k) ≠ 0) :
    s ≤ (A.map (Int.castRingHom k)).rank := by
  have h := rank_submatrix_le (A.map (Int.castRingHom k)) f g
  rw [show (A.map (Int.castRingHom k)).submatrix f g = (A.submatrix f g).map (Int.castRingHom k)
    from rfl, rank_eq_of_left_inv _ B c hBA hc] at h
  exact h

lemma rank_succ_le_of_ker {k : Type} [Field k] {t s : ℕ} (A : Matrix (Fin t) (Fin s) k)
    (v : Fin s → k) (hv0 : v ≠ 0) (hv : A *ᵥ v = 0) : A.rank + 1 ≤ s := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  have hmem : v ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv
  have hpos : 0 < finrank k (LinearMap.ker A.mulVecLin) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0] at hmem
    exact hv0 ((Submodule.mem_bot k).mp hmem)
  unfold Matrix.rank
  omega

lemma natCast_ne_zero_of_ringChar {k : Type} [Field k] (p : ℕ) (hp : p.Prime)
    (h : ringChar k ≠ p) : (p : k) ≠ 0 := by
  intro h0
  rw [ringChar.spec] at h0
  rcases (Nat.dvd_prime hp).mp h0 with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact h h1

lemma natCast_eq_zero_of_ringChar {k : Type} [Field k] (p : ℕ) (h : ringChar k = p) :
    (p : k) = 0 := by
  rw [← h]; exact ringChar.Nat.cast_ringChar

-- Explicit data for `(2, -4)` at weight `(2, 2, 2)`

def S3f : Fin 3 → weightBasis (2 - 1) (4 + 1) (2, 2, 2) :=
  ![⟨((0, 0, 1), (2, 2, 1)), by decide⟩, ⟨((0, 1, 0), (2, 1, 2)), by decide⟩,
    ⟨((1, 0, 0), (1, 2, 2)), by decide⟩]

def T3f : Fin 3 → weightBasis 2 4 (2, 2, 2) :=
  ![⟨((0, 1, 1), (2, 1, 1)), by decide⟩, ⟨((1, 0, 1), (1, 2, 1)), by decide⟩,
    ⟨((1, 1, 0), (1, 1, 2)), by decide⟩]

lemma S3b : Function.Bijective S3f := by decide
lemma T3b : Function.Bijective T3f := by decide

def A3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

lemma hA3 : (IM 2 4 (2, 2, 2)).submatrix (Equiv.ofBijective T3f T3b)
    (Equiv.ofBijective S3f S3b) = A3 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma rank3 (k : Type) [Field k] :
    ((IM 2 4 (2, 2, 2)).map (Int.castRingHom k)).rank = (A3.map (Int.castRingHom k)).rank := by
  rw [← rank_submatrix _ (Equiv.ofBijective T3f T3b) (Equiv.ofBijective S3f S3b), ← hA3]
  rfl

lemma card3 : Fintype.card (weightBasis (2 - 1) (4 + 1) (2, 2, 2)) = 3 ∧
    Fintype.card (weightBasis 2 4 (2, 2, 2)) = 3 :=
  ⟨by rw [← Fintype.card_congr (Equiv.ofBijective S3f S3b), Fintype.card_fin],
   by rw [← Fintype.card_congr (Equiv.ofBijective T3f T3b), Fintype.card_fin]⟩

lemma A3_rank_ne (k : Type) [Field k] (h : ringChar k ≠ 2) :
    (A3.map (Int.castRingHom k)).rank = 3 := by
  apply rank_eq_of_left_inv A3 !![1, 1, -1; 1, -1, 1; -1, 1, 1] 2 (by decide)
  have := natCast_ne_zero_of_ringChar (k := k) 2 Nat.prime_two h
  exact_mod_cast this

lemma A3_rank_eq (k : Type) [Field k] (h : ringChar k = 2) :
    (A3.map (Int.castRingHom k)).rank = 2 := by
  have h2 : (2 : k) = 0 := by exact_mod_cast natCast_eq_zero_of_ringChar (k := k) 2 h
  apply le_antisymm
  · have := rank_succ_le_of_ker (A3.map (Int.castRingHom k)) (fun _ => 1)
      (fun h0 => one_ne_zero (congr_fun h0 0)) (by
        ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          linear_combination h2)
    omega
  · exact le_rank_of_left_inv A3 ![0, 1] ![0, 1] !![0, 1; 1, -1] 1 (by decide) (by simp)

-- Explicit data for `(3, -5)` at weight `(2, 3, 3)`

def S5f : Fin 5 → weightBasis (3 - 1) (5 + 1) (2, 3, 3) :=
  ![⟨((0, 0, 2), (2, 3, 1)), by decide⟩, ⟨((0, 1, 1), (2, 2, 2)), by decide⟩,
    ⟨((0, 2, 0), (2, 1, 3)), by decide⟩, ⟨((1, 0, 1), (1, 3, 2)), by decide⟩,
    ⟨((1, 1, 0), (1, 2, 3)), by decide⟩]

def T5f : Fin 5 → weightBasis 3 5 (2, 3, 3) :=
  ![⟨((0, 1, 2), (2, 2, 1)), by decide⟩, ⟨((0, 2, 1), (2, 1, 2)), by decide⟩,
    ⟨((1, 0, 2), (1, 3, 1)), by decide⟩, ⟨((1, 1, 1), (1, 2, 2)), by decide⟩,
    ⟨((1, 2, 0), (1, 1, 3)), by decide⟩]

lemma S5b : Function.Bijective S5f := by decide
lemma T5b : Function.Bijective T5f := by decide

def A5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 1, 0, 0, 1, 0; 0, 1, 0, 1, 1; 0, 0, 1, 0, 1]

lemma hA5 : (IM 3 5 (2, 3, 3)).submatrix (Equiv.ofBijective T5f T5b)
    (Equiv.ofBijective S5f S5b) = A5 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma rank5 (k : Type) [Field k] :
    ((IM 3 5 (2, 3, 3)).map (Int.castRingHom k)).rank = (A5.map (Int.castRingHom k)).rank := by
  rw [← rank_submatrix _ (Equiv.ofBijective T5f T5b) (Equiv.ofBijective S5f S5b), ← hA5]
  rfl

lemma card5 : Fintype.card (weightBasis (3 - 1) (5 + 1) (2, 3, 3)) = 5 ∧
    Fintype.card (weightBasis 3 5 (2, 3, 3)) = 5 :=
  ⟨by rw [← Fintype.card_congr (Equiv.ofBijective S5f S5b), Fintype.card_fin],
   by rw [← Fintype.card_congr (Equiv.ofBijective T5f T5b), Fintype.card_fin]⟩

lemma A5_rank_ne (k : Type) [Field k] (h : ringChar k ≠ 3) :
    (A5.map (Int.castRingHom k)).rank = 5 := by
  apply rank_eq_of_left_inv A5
    !![2, -1, 1, -1, 1; 1, 1, -1, 1, -1; -1, 2, 1, -1, 1; -2, 1, 2, 1, -1; 1, -2, -1, 1, 2]
    3 (by decide)
  have := natCast_ne_zero_of_ringChar (k := k) 3 Nat.prime_three h
  exact_mod_cast this

lemma A5_rank_eq (k : Type) [Field k] (h : ringChar k = 3) :
    (A5.map (Int.castRingHom k)).rank = 4 := by
  have h3 : (3 : k) = 0 := by exact_mod_cast natCast_eq_zero_of_ringChar (k := k) 3 h
  apply le_antisymm
  · have := rank_succ_le_of_ker (A5.map (Int.castRingHom k)) ![2, 1, 2, 1, 1]
      (fun h0 => one_ne_zero (congr_fun h0 1)) (by
        ext i; fin_cases i <;> simp [A5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
          linear_combination h3)
    omega
  · exact le_rank_of_left_inv A5 ![1, 2, 3, 4] ![0, 1, 2, 3]
      !![1, 1, -1, -1; 1, 0, 0, -1; 0, 0, 0, 1; -1, 0, 1, 1] 1 (by decide) (by simp)

end OMA.P_mo_432662

open OMA.P_mo_432662
theorem OMA.solution : type_of% @OMA.S_mo_432662.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C k₁ k₂ _ _ h i
    have e : ∀ j, rk k₁ C j = rk k₂ C j := fun j => rank_eq_of_char h (C.diff j)
    cases i with
    | zero =>
      have a := coh0 k₁ C; have b := coh0 k₂ C; rw [e 0] at a; omega
    | succ j =>
      have a := cohS k₁ C j; have b := cohS k₂ C j; rw [e (j + 1), e j] at a; omega
  · intro C k _
    rw [euler_aux (fun i => Module.finrank k (Cohomology k C i)) C.rank (rk k C) (coh0 k C)
      (cohS k C) C.bound, rk_bound]
    simp
  · intro C
    constructor
    · intro k _ i
      have e : ∀ j, rk k C j ≤ rk ℚ C j := fun j => rank_le_rat k (C.diff j)
      cases i with
      | zero =>
        have a := coh0 k C; have b := coh0 ℚ C; have := e 0; omega
      | succ j =>
        have a := cohS k C j; have b := cohS ℚ C j; have := e j; have := e (j + 1); omega
    · choose N hN using fun j => rank_eq_rat_large (C.diff j)
      refine ⟨∑ j ∈ Finset.range (C.bound + 1), N j, fun k _ hk i => ?_⟩
      have e : ∀ j, rk k C j = rk ℚ C j := by
        intro j
        by_cases hj : j ≤ C.bound
        · apply hN j k
          rcases hk with h | h
          · exact Or.inl h
          · right
            have : N j ≤ ∑ j ∈ Finset.range (C.bound + 1), N j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            omega
        · have h0 : C.rank j = 0 := C.rank_eq_zero j (by omega)
          rw [rk_eq_zero_of_rank k C j h0, rk_eq_zero_of_rank ℚ C j h0]
      cases i with
      | zero =>
        have a := coh0 k C; have b := coh0 ℚ C; have := e 0; omega
      | succ j =>
        have a := cohS k C j; have b := cohS ℚ C j; have := e j; have := e (j + 1); omega
  · intro a m w k₁ k₂ _ _ h
    have d1 := flag_dims k₁ a m w
    have d2 := flag_dims k₂ a m w
    have e := rank_eq_of_char h (IM a m w)
    constructor <;> omega
  · intro k _
    have d := flag_dims k 2 4 (2, 2, 2)
    rw [rank3, card3.1, card3.2] at d
    constructor
    · intro h; have := A3_rank_eq k h; omega
    · intro h; have := A3_rank_ne k h; omega
  · intro k _
    have d := flag_dims k 3 5 (2, 3, 3)
    rw [rank5, card5.1, card5.2] at d
    constructor
    · intro h; have := A5_rank_eq k h; omega
    · intro h; have := A5_rank_ne k h; omega
