import OMAStatements.S_mo_332671

open OMA.S_mo_332671
open Matrix Polynomial BigOperators

namespace OMA.P_mo_332671

def tr {R : Type*} [Ring R] (n : ℕ) (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  (tri n x).map (Int.castRingHom R)

lemma tr_apply {R : Type*} [Ring R] {n} (x : Fin n → ℕ) (i j : Fin n) :
    tr (R := R) n x i j =
      if i = j then (x i : R) else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  unfold tr tri
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

def q {R : Type*} [Ring R] {n : ℕ} (x : Fin n → ℕ) (v : Fin n → R) : R :=
  ∑ i, ∑ j, v i * tr n x i j * v j

lemma tr_succ_succ {R : Type*} [Ring R] {n} (x : Fin (n+1) → ℕ) (i j : Fin n) :
    tr (R := R) (n+1) x i.succ j.succ = tr n (fun k => x k.succ) i j := by
  simp [tr_apply, Fin.val_succ]

lemma tr_zero_succ {R : Type*} [Ring R] {n} (x : Fin (n+1) → ℕ) (j : Fin n) :
    tr (R := R) (n+1) x 0 j.succ = if (j : ℕ) = 0 then -1 else 0 := by
  have h : (0 : Fin (n+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
  simp [tr_apply, Fin.val_succ, h]

lemma tr_succ_zero {R : Type*} [Ring R] {n} (x : Fin (n+1) → ℕ) (i : Fin n) :
    tr (R := R) (n+1) x i.succ 0 = if (i : ℕ) = 0 then -1 else 0 := by
  simp [tr_apply, Fin.val_succ, Fin.succ_ne_zero]

lemma q_step {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n+2) → ℕ) (v : Fin (n+2) → R) :
    q x v = (x 0 : R) * v 0 ^ 2 - 2 * v 0 * v (Fin.succ 0) +
      q (fun i : Fin (n+1) => x i.succ) (fun i => v i.succ) := by
  unfold q
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := n+1)]
  simp only [tr_succ_succ, tr_zero_succ, tr_succ_zero, tr_apply x 0 0, if_true]
  simp_rw [Finset.sum_add_distrib]
  have h (j : Fin (n+1)) : (j : ℕ) = 0 ↔ j = 0 := by
    exact ⟨fun hj => Fin.ext hj, fun hj => by simp [hj]⟩
  simp [h, Finset.sum_ite_eq', Finset.sum_ite_eq, mul_ite, ite_mul]
  ring

lemma q_bound {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) (x : Fin (n+1) → ℕ) (hx : ∀ i, 2 ≤ x i) (v : Fin (n+1) → R) :
    v 0 ^ 2 ≤ q x v ∧ ∀ i, v i ^ 2 ≤ (5 : R)^n * q x v := by
  induction n with
  | zero =>
    have he : q x v = (x 0 : R) * v 0 ^ 2 := by simp [q, Fin.sum_univ_one, tr_apply]; ring
    rw [he]
    have h0 : (2 : R) ≤ (x 0 : R) := by exact_mod_cast hx 0
    have hh := mul_nonneg (sub_nonneg.mpr h0) (sq_nonneg (v 0))
    constructor
    · nlinarith
    · intro i
      have : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        simpa using (show (i : ℕ) = 0 by omega)
      rw [this, pow_zero, one_mul]
      nlinarith
  | succ n ih =>
    let t := q (fun i : Fin (n+1) => x i.succ) (fun i => v i.succ)
    obtain ⟨ht, hb⟩ := ih (fun i => x i.succ) (fun i => hx i.succ) (fun i => v i.succ)
    change v (Fin.succ 0) ^ 2 ≤ t at ht
    have he : q x v = (x 0 : R) * v 0 ^ 2 - 2 * v 0 * v (Fin.succ 0) + t := q_step x v
    have h0 : (2 : R) ≤ (x 0 : R) := by exact_mod_cast hx 0
    have hh := mul_nonneg (sub_nonneg.mpr h0) (sq_nonneg (v 0))
    have ha : v 0 ^ 2 ≤ q x v := by nlinarith [sq_nonneg (v 0 - v (Fin.succ 0))]
    have hd : (v 0 - v (Fin.succ 0)) ^ 2 ≤ q x v := by nlinarith [sq_nonneg (v 0)]
    have hc : v (Fin.succ 0) ^ 2 ≤ 4 * q x v := by nlinarith [sq_nonneg (2 * v 0 - v (Fin.succ 0))]
    have ht' : t ≤ 5 * q x v := by nlinarith [sq_nonneg (v 0 - v (Fin.succ 0))]
    refine ⟨ha, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha.trans (by
        have hq := (sq_nonneg (v 0)).trans ha
        have hp : (1 : R) ≤ 5 ^ (n+1) := one_le_pow₀ (by norm_num : (1 : R) ≤ 5)
        simpa using mul_le_mul_of_nonneg_right hp hq)
    · calc
        v j.succ ^ 2 ≤ (5 : R)^n * t := hb j
        _ ≤ (5 : R)^n * (5 * q x v) := mul_le_mul_of_nonneg_left ht' (by positivity)
        _ = (5 : R)^(n+1) * q x v := by rw [pow_succ]; ring

lemma q_col {n} (x : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : Aᵀ * tri n x * A = tri n x) (j : Fin n) :
    q x (fun i => A i j) = (x j : ℤ) := by
  have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℤ => B j j) h
  calc
    q x (fun i => A i j) = (Aᵀ * tri n x * A) j j := by
      simp only [q, tr, Matrix.map_apply, Int.coe_castRingHom, Int.cast_id,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = tri n x j j := he
    _ = (x j : ℤ) := by simp [tri]

lemma det_ne {n} (x : Fin (n+1) → ℕ) (hx : ∀ i, 2 ≤ x i) : (tri (n+1) x).det ≠ 0 := by
  have hp : (tr (R := ℝ) (n+1) x).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, tr_apply]
      by_cases h : i = j
      · subst j; simp
      · simp [h, Ne.symm h, or_comm]
    · intro v hv
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      have hb := (q_bound n x hx v).2 i
      have hs : 0 < v i ^ 2 := sq_pos_of_ne_zero hi
      have hq : 0 < q x v := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (5:ℝ)^n) h)) (hs.trans_le hb)
      simpa [q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hq
  intro h
  have he := (Int.castRingHom ℝ).map_det (tri (n+1) x)
  exact (ne_of_gt hp.det_pos) (by simpa [tr, h] using he.symm)

lemma cyclo_prod (p : ℤ[X]) (hp : p.Monic)
    (h : ∀ z : ℂ, IsRoot (p.map (Int.castRingHom ℂ)) z → IsOfFinOrder z) :
    ∃ s : Multiset ℕ, (∀ d ∈ s, 0 < d) ∧ p = (s.map fun d => cyclotomic d ℤ).prod := by
  classical
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases hz : p.natDegree = 0
    · exact ⟨0, by simp, by simpa using hp.natDegree_eq_zero.mp hz⟩
    obtain ⟨z, hzroot⟩ := IsAlgClosed.exists_root (p.map (Int.castRingHom ℂ)) (by
      rw [degree_map_eq_of_injective Int.cast_injective, degree_eq_natDegree hp.ne_zero]
      exact_mod_cast hz)
    have hfin := h z hzroot
    have hprim := IsPrimitiveRoot.orderOf z
    have hdpos := hfin.orderOf_pos
    have hdiv : cyclotomic (orderOf z) ℤ ∣ p := by
      rw [cyclotomic_eq_minpoly hprim hdpos]
      apply minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hdpos)
      simpa [IsRoot, aeval_def, eval_map] using hzroot
    obtain ⟨r, hr⟩ := hdiv
    have hm := cyclotomic.monic (orderOf z) ℤ
    have hrm : r.Monic := hm.of_mul_monic_left (hr ▸ hp)
    have hrdeg : r.natDegree < k := by
      rw [← hd, hr, natDegree_mul hm.ne_zero hrm.ne_zero, natDegree_cyclotomic]
      exact Nat.lt_add_of_pos_left (Nat.totient_pos.mpr hdpos)
    obtain ⟨s, hs, he⟩ := ih r.natDegree hrdeg r hrm (fun w hw => h w (by
      rw [hr, Polynomial.map_mul, IsRoot, eval_mul]
      rw [show eval w (r.map (Int.castRingHom ℂ)) = 0 from hw, mul_zero])) rfl
    exact ⟨orderOf z ::ₘ s, by
      intro d hd
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · exact hdpos
      · exact hs d hd, by rw [hr, he]; simp⟩

end OMA.P_mo_332671

open OMA.P_mo_332671

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  classical
  intro n x hx hn
  cases n with
  | zero => obtain ⟨i, _⟩ := hn; exact Fin.elim0 i
  | succ n =>
    let S := {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ | Aᵀ * tri (n+1) x * A = tri (n+1) x}
    let B : ℤ := 5^n * ∑ j, (x j : ℤ) + 1
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hbound : ∀ A ∈ S, ∀ i j, A i j ∈ Set.Icc (-B) B := by
      intro A hA i j
      have hb := (q_bound n x hx (fun i => A i j)).2 i
      rw [q_col x A hA j] at hb
      have hj : (x j : ℤ) ≤ ∑ k, (x k : ℤ) := Finset.single_le_sum (f := fun k => (x k : ℤ)) (fun k _ => by positivity) (Finset.mem_univ j)
      have hc := mul_le_mul_of_nonneg_left hj (by positivity : (0:ℤ) ≤ 5^n)
      have hd : A i j ^ 2 ≤ B - 1 := by dsimp [B]; linarith
      change -B ≤ A i j ∧ A i j ≤ B
      constructor <;> nlinarith [sq_nonneg (A i j - 1), sq_nonneg (A i j + 1)]
    have hf : S.Finite := by
      letI : Finite (Set.Icc (-B) B) := Set.finite_coe_iff.mpr (Set.finite_Icc _ _)
      apply Set.finite_coe_iff.mp
      exact Finite.of_injective (fun A : S => fun i j => (⟨A.1 i j, hbound A.1 A.2 i j⟩ : Set.Icc (-B) B))
        (fun A C he => Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun he i) j)))
    refine ⟨hf, fun A hA => ?_⟩
    have hdet := congrArg Matrix.det hA
    simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
    have hm := det_ne x hx
    have hd : A.det * A.det = 1 := by
      apply mul_right_cancel₀ hm
      calc
        A.det * A.det * (tri (n+1) x).det = A.det * (tri (n+1) x).det * A.det := by ring
        _ = (tri (n+1) x).det := hdet
        _ = 1 * (tri (n+1) x).det := by simp
    have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_mul_self_iff.mp (hd ▸ isUnit_one))
    obtain ⟨u, rfl⟩ := hu
    let U : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := ↑u
    have hpow : ∀ k : ℕ, U^k ∈ S := by
      intro k
      induction k with
      | zero => simp [S]
      | succ k ih =>
        change (U^(k+1))ᵀ * tri _ x * U^(k+1) = tri _ x
        have he : (U^k)ᵀ * tri _ x * U^k = tri _ x := ih
        rw [pow_succ, Matrix.transpose_mul]
        calc
          _ = Uᵀ * ((U^k)ᵀ * tri _ x * U^k) * U := by noncomm_ring
          _ = _ := by rw [he]; exact hA
    have hfin : IsOfFinOrder u := by
      by_contra hc
      letI : Finite S := Set.finite_coe_iff.mpr hf
      haveI : Finite ℕ := Finite.of_injective (fun k : ℕ => (⟨U^k, hpow k⟩ : S))
        (fun a b he => (injective_pow_iff_not_isOfFinOrder.mpr hc) (Units.ext (congrArg Subtype.val he)))
      exact not_finite ℕ
    obtain ⟨k, hk, hku⟩ := hfin.exists_pow_eq_one
    have huc : ((Int.castRingHom ℂ).mapMatrix U) ^ k = 1 := by
      have hU : U^k = 1 := congrArg Units.val hku
      rw [← map_pow, hU, map_one]
    apply cyclo_prod _ (Matrix.charpoly_monic _)
    intro z hz
    have hz' : z ∈ spectrum ℂ ((Int.castRingHom ℂ).mapMatrix U) := by
      apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      change (U.map (Int.castRingHom ℂ)).charpoly.IsRoot z
      rwa [Matrix.charpoly_map]
    have hzpow := spectrum.pow_mem_pow _ k hz'
    rw [huc, spectrum.one_eq, Set.mem_singleton_iff] at hzpow
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hzpow⟩
