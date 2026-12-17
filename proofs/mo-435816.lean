import OMAStatements.S_mo_435816
import Mathlib

open OMA.S_mo_435816

namespace OMA.P_mo_435816

open Matrix

lemma q_ext {x y : Quat} (h1 : x.re = y.re) (h2 : x.i = y.i) (h3 : x.j = y.j) (h4 : x.k = y.k) :
    x = y := by
  cases x; cases y; simp only [Quat.mk.injEq]; exact ⟨h1, h2, h3, h4⟩

lemma lin_assoc (e f a b c d x1 x2 : Quat) :
    qadd (qmul e (qadd (qmul a x1) (qmul b x2))) (qmul f (qadd (qmul c x1) (qmul d x2))) =
    qadd (qmul (qadd (qmul e a) (qmul f c)) x1) (qmul (qadd (qmul e b) (qmul f d)) x2) := by
  apply q_ext <;> simp only [qadd, qmul] <;> ring

lemma one_zero_mul' (x1 x2 : Quat) : qadd (qmul qone x1) (qmul qzero x2) = x1 := by
  apply q_ext <;> simp only [qadd, qmul, qone, qzero] <;> ring

lemma zero_one_mul' (x1 x2 : Quat) : qadd (qmul qzero x1) (qmul qone x2) = x2 := by
  apply q_ext <;> simp only [qadd, qmul, qone, qzero] <;> ring

lemma mul_qzero_add (e f : Quat) : qadd (qmul e qzero) (qmul f qzero) = qzero := by
  apply q_ext <;> simp only [qadd, qmul, qzero] <;> ring

lemma normSq_pos (x : Quat) (h : x ≠ qzero) : 0 < x.re ^ 2 + x.i ^ 2 + x.j ^ 2 + x.k ^ 2 := by
  rcases x with ⟨a, b, c, d⟩
  by_contra hc
  push_neg at hc
  apply h
  simp only at hc
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc' : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd : d ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  simp only [qzero, Quat.mk.injEq]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ha, pow_eq_zero_iff two_ne_zero |>.1 hb,
    pow_eq_zero_iff two_ne_zero |>.1 hc', pow_eq_zero_iff two_ne_zero |>.1 hd⟩

lemma std1 : IsADHM1 stdInstanton1 := by
  refine ⟨fun x1 x2 => ?_, fun x1 x2 hx => ?_⟩
  · simp only [qIsReal, gram1, stdInstanton1, qadd, qmul, qconj, qzero, qone]
    refine ⟨by ring, by ring, by ring⟩
  · simp only [gram1, stdInstanton1, qadd, qmul, qconj, qzero, qone]
    rcases hx with h | h
    · nlinarith [normSq_pos x1 h, sq_nonneg x2.re, sq_nonneg x2.i, sq_nonneg x2.j, sq_nonneg x2.k]
    · nlinarith [normSq_pos x2 h, sq_nonneg x1.re, sq_nonneg x1.i, sq_nonneg x1.j, sq_nonneg x1.k]

lemma gram1_conf (g : Mat2H) (D : ADHM1) (x1 x2 : Quat) :
    gram1 (confAct1 g D) x1 x2 =
      gram1 D (qadd (qmul g.1.1 x1) (qmul g.1.2 x2)) (qadd (qmul g.2.1 x1) (qmul g.2.2 x2)) := by
  simp only [gram1, confAct1, ← lin_assoc]

lemma conf_pres (g : Mat2H) (D : ADHM1) (hg : IsInv2H g) (hD : IsADHM1 D) :
    IsADHM1 (confAct1 g D) := by
  obtain ⟨gi, _, h2⟩ := hg
  refine ⟨fun x1 x2 => ?_, fun x1 x2 hx => ?_⟩
  · rw [gram1_conf]; exact hD.1 _ _
  · rw [gram1_conf]; apply hD.2
    by_contra hc
    push_neg at hc
    obtain ⟨hy1, hy2⟩ := hc
    have e11 : qadd (qmul gi.1.1 g.1.1) (qmul gi.1.2 g.2.1) = qone :=
      congrArg (fun m : Mat2H => m.1.1) h2
    have e12 : qadd (qmul gi.1.1 g.1.2) (qmul gi.1.2 g.2.2) = qzero :=
      congrArg (fun m : Mat2H => m.1.2) h2
    have e21 : qadd (qmul gi.2.1 g.1.1) (qmul gi.2.2 g.2.1) = qzero :=
      congrArg (fun m : Mat2H => m.2.1) h2
    have e22 : qadd (qmul gi.2.1 g.1.2) (qmul gi.2.2 g.2.2) = qone :=
      congrArg (fun m : Mat2H => m.2.2) h2
    have hx1 : x1 = qzero := by
      have := lin_assoc gi.1.1 gi.1.2 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2
      rw [hy1, hy2, mul_qzero_add, e11, e12, one_zero_mul'] at this
      exact this.symm
    have hx2 : x2 = qzero := by
      have := lin_assoc gi.2.1 gi.2.2 g.1.1 g.1.2 g.2.1 g.2.2 x1 x2
      rw [hy1, hy2, mul_qzero_add, e21, e22, zero_one_mul'] at this
      exact this.symm
    rcases hx with h | h
    · exact h hx1
    · exact h hx2

lemma part1c (lam : ℚ) (b : Quat) (hl : 0 < lam) :
    ∃ g : Mat2H, IsInv2H g ∧ confAct1 g stdInstanton1 = affineInstanton1 lam b := by
  have hl' : lam ≠ 0 := hl.ne'
  refine ⟨((qone, qneg b), (qzero, ⟨lam, 0, 0, 0⟩)),
    ⟨((qone, qsmul (1 / lam) b), (qzero, ⟨1 / lam, 0, 0, 0⟩)), ?_, ?_⟩, ?_⟩
  · simp only [mat2H_mul, mat2H_id, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply q_ext <;>
      simp only [qadd, qmul, qone, qzero, qneg, qsmul] <;> field_simp <;> ring
  · simp only [mat2H_mul, mat2H_id, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply q_ext <;>
      simp only [qadd, qmul, qone, qzero, qneg, qsmul] <;> field_simp <;> ring
  · simp only [confAct1, stdInstanton1, affineInstanton1, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply q_ext <;>
      simp only [qadd, qmul, qone, qzero, qneg] <;> ring

lemma g2 (rho : ℚ) (x1 x2 : Quat) (r c : Fin 2) :
    qIsReal (gram2 (stdInstanton2 rho) x1 x2 r c) ∧
    (gram2 (stdInstanton2 rho) x1 x2 r c).re = phiStd2 rho (nullConeMap x1 x2) r c := by
  obtain ⟨a1, b1, c1, d1⟩ := x1
  obtain ⟨a2, b2, c2, d2⟩ := x2
  fin_cases r <;> fin_cases c <;>
    simp [gram2, stdInstanton2, phiStd2, nullConeMap, qIsReal, qadd, qmul, qconj, qsmul, qone,
      qzero, qI, qneg, qnormSq] <;> ring_nf <;> simp

lemma phi00 (rho : ℚ) (h : Herm2) :
    phiStd2 rho h 0 0 = h.u + (1 + rho ^ 2 / 2) ^ 2 * h.v + 2 * h.w0 := rfl
lemma phi01 (rho : ℚ) (h : Herm2) : phiStd2 rho h 0 1 = -(rho ^ 2) * h.w1 := rfl
lemma phi10 (rho : ℚ) (h : Herm2) : phiStd2 rho h 1 0 = -(rho ^ 2) * h.w1 := rfl
lemma phi11 (rho : ℚ) (h : Herm2) :
    phiStd2 rho h 1 1 = h.u + (1 + rho ^ 2 / 2) ^ 2 * h.v - 2 * h.w0 := rfl

lemma posdet (rho u v w0 w1 w2 w3 : ℚ) (hr : 0 < rho ^ 2) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : 0 < u + v) (huv : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = u * v) :
    0 < u + (1 + rho ^ 2 / 2) ^ 2 * v + 2 * w0 ∧
    0 < (u + (1 + rho ^ 2 / 2) ^ 2 * v + 2 * w0) * (u + (1 + rho ^ 2 / 2) ^ 2 * v - 2 * w0)
      - (-(rho ^ 2) * w1) ^ 2 := by
  set c0 := (1 + rho ^ 2 / 2) ^ 2 with hc0def
  have hc1 : 1 ≤ c0 := by rw [hc0def]; nlinarith
  have hA : 0 < 4 * c0 - 4 := by rw [hc0def]; nlinarith
  have hB : 0 < 4 * c0 - rho ^ 4 := by rw [hc0def]; nlinarith
  have hdet : (u + c0 * v + 2 * w0) * (u + c0 * v - 2 * w0) - (-(rho ^ 2) * w1) ^ 2 =
      (u - c0 * v) ^ 2 + (4 * c0 - 4) * w0 ^ 2 + (4 * c0 - rho ^ 4) * w1 ^ 2
        + 4 * c0 * (w2 ^ 2 + w3 ^ 2) := by
    linear_combination (-(4 * c0)) * huv
  have hD : 0 < (u + c0 * v + 2 * w0) * (u + c0 * v - 2 * w0) - (-(rho ^ 2) * w1) ^ 2 := by
    rw [hdet]
    by_contra hneg
    push_neg at hneg
    have t1 := sq_nonneg (u - c0 * v)
    have t2 := mul_nonneg hA.le (sq_nonneg w0)
    have t3 := mul_nonneg hB.le (sq_nonneg w1)
    have t4 := mul_nonneg (by linarith : (0:ℚ) ≤ 4 * c0) (add_nonneg (sq_nonneg w2) (sq_nonneg w3))
    have z1 : (u - c0 * v) ^ 2 = 0 := by linarith
    have z2 : (4 * c0 - 4) * w0 ^ 2 = 0 := by linarith
    have z3 : (4 * c0 - rho ^ 4) * w1 ^ 2 = 0 := by linarith
    have z4 : 4 * c0 * (w2 ^ 2 + w3 ^ 2) = 0 := by linarith
    have z2' : w0 ^ 2 = 0 := (mul_eq_zero.1 z2).resolve_left hA.ne'
    have z3' : w1 ^ 2 = 0 := (mul_eq_zero.1 z3).resolve_left hB.ne'
    have z4' : w2 ^ 2 + w3 ^ 2 = 0 := (mul_eq_zero.1 z4).resolve_left (by linarith)
    have huv0 : u * v = 0 := by linarith
    have hu' : u = c0 * v := by
      have := pow_eq_zero_iff two_ne_zero |>.1 z1; linarith
    have hupos : 0 < u := by nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ c0 - 1) hv]
    have hv0 : v = 0 := (mul_eq_zero.1 huv0).resolve_left hupos.ne'
    rw [hv0, mul_zero] at hu'
    linarith
  refine ⟨?_, hD⟩
  by_contra hP
  push_neg at hP
  have hcv : 0 ≤ c0 * v := mul_nonneg (by linarith) hv
  have hQ : 0 ≤ u + c0 * v - 2 * w0 := by linarith
  nlinarith [mul_nonneg (neg_nonneg.2 hP) hQ, sq_nonneg (-(rho ^ 2) * w1)]

lemma adhm2 (rho : ℚ) (hr : rho ≠ 0) : IsADHM2 (stdInstanton2 rho) := by
  have hr2 : 0 < rho ^ 2 := by positivity
  refine ⟨fun x1 x2 r c => (g2 rho x1 x2 r c).1, fun x1 x2 => ?_, fun x1 x2 hx => ?_⟩
  · rw [(g2 rho x1 x2 0 1).2, (g2 rho x1 x2 1 0).2]; rfl
  · rw [(g2 rho x1 x2 0 0).2, (g2 rho x1 x2 1 1).2, (g2 rho x1 x2 0 1).2, phi00, phi11, phi01]
    have huv : (nullConeMap x1 x2).w0 ^ 2 + (nullConeMap x1 x2).w1 ^ 2 +
        (nullConeMap x1 x2).w2 ^ 2 + (nullConeMap x1 x2).w3 ^ 2 =
        (nullConeMap x1 x2).u * (nullConeMap x1 x2).v := by
      simp only [nullConeMap, qmul, qconj, qnormSq]; ring
    have hu : 0 ≤ (nullConeMap x1 x2).u := by simp only [nullConeMap, qnormSq]; positivity
    have hv : 0 ≤ (nullConeMap x1 x2).v := by simp only [nullConeMap, qnormSq]; positivity
    have h0 : 0 < (nullConeMap x1 x2).u + (nullConeMap x1 x2).v := by
      simp only [nullConeMap, qnormSq]
      have a1 : 0 ≤ x1.re ^ 2 + x1.i ^ 2 + x1.j ^ 2 + x1.k ^ 2 := by positivity
      have a2 : 0 ≤ x2.re ^ 2 + x2.i ^ 2 + x2.j ^ 2 + x2.k ^ 2 := by positivity
      rcases hx with h | h
      · have := normSq_pos x1 h; linarith
      · have := normSq_pos x2 h; linarith
    exact posdet rho _ _ _ _ _ _ hr2 hu hv h0 huv

def toM (A : Mat3) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of A

lemma toM_mul (A B : Mat3) : toM (mat3Mul A B) = toM A * toM B := by
  ext i k; simp [toM, mat3Mul, Matrix.mul_apply, Fin.sum_univ_three]
lemma toM_T (A : Mat3) : toM (mat3T A) = (toM A)ᵀ := by ext i j; simp [toM, mat3T]
lemma toM_smul (a : ℚ) (A : Mat3) : toM (mat3Smul a A) = a • toM A := by
  ext i j; simp [toM, mat3Smul]
lemma det_eq (A : Mat3) : mat3Det A = (toM A).det := by
  rw [Matrix.det_fin_three]; simp [toM, mat3Det]; ring
lemma tr_eq (A : Mat3) : mat3Tr A = (toM A).trace := by
  simp [Matrix.trace, Fin.sum_univ_three, toM, mat3Tr]
lemma JJ : toM mat3J * toM mat3J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toM, mat3J, Matrix.mul_apply, Fin.sum_univ_three]
lemma detJ : (toM mat3J).det = 1 := by
  rw [Matrix.det_fin_three]; simp [toM, mat3J]

lemma confInv_eq (M : Mat3) :
    confInv M = (toM mat3J * toM M).det / ((toM mat3J * toM M).trace) ^ 3 := by
  simp only [confInv, det_eq, tr_eq, toM_mul]

lemma part3 (M P : Mat3) (alpha : ℚ) (hP : IsO21 P) (ha : alpha ≠ 0) :
    confInv (mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul M P))) = confInv M := by
  rw [confInv_eq, confInv_eq]
  simp only [toM_smul, toM_mul, toM_T]
  have hP' : (toM P)ᵀ * (toM mat3J * toM P) = toM mat3J := by
    have := congrArg toM hP
    rw [toM_mul, toM_T, toM_mul] at this
    exact this
  set J := toM mat3J
  set Q := toM P
  set N := toM M
  have hJJ : J * J = 1 := JJ
  have hdetQ : Q.det ^ 2 = 1 := by
    have := congrArg Matrix.det hP'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, detJ] at this
    linear_combination this
  have hinv : (J * Qᵀ * J) * Q = 1 := by
    calc (J * Qᵀ * J) * Q = J * (Qᵀ * (J * Q)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP', hJJ]
  have hinv2 : Q * (J * Qᵀ * J) = 1 := mul_eq_one_comm.mp hinv
  have hQJQ : Q * J * Qᵀ = J := by
    calc Q * J * Qᵀ = Q * (J * Qᵀ * J) * J := by simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
    _ = J := by rw [hinv2, Matrix.one_mul]
  have htr : (J * (alpha • (Qᵀ * (N * Q)))).trace = alpha * (J * N).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [show J * (Qᵀ * (N * Q)) = (J * Qᵀ * N) * Q by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show Q * (J * Qᵀ * N) = (Q * J * Qᵀ) * N by
        simp only [Matrix.mul_assoc], hQJQ]
  have hdet : (J * (alpha • (Qᵀ * (N * Q)))).det = alpha ^ 3 * (J * N).det := by
    rw [Matrix.mul_smul, Matrix.det_smul]
    simp only [Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
    linear_combination ((J.det * N.det) * alpha ^ 3) * hdetQ
  rw [htr, hdet, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 ha)]

lemma cf (rho : ℚ) : confInv (stdDetMat rho) =
    (rho ^ 4 + 2 * rho ^ 2) ^ 2 / (2 * ((rho ^ 4 + 2 * rho ^ 2) + 4) ^ 3) := by
  simp [confInv, mat3Det, mat3Tr, mat3Mul, mat3J, stdDetMat]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma part4a (rho : ℚ) (hr : rho ≠ 0) :
    confInv (stdDetMat rho) = rho ^ 4 * (rho ^ 2 + 2) ^ 2 / (2 * (rho ^ 4 + 2 * rho ^ 2 + 4) ^ 3) ∧
    confInv (stdDetMat rho) ≤ 1 / 54 ∧
    (confInv (stdDetMat rho) = 1 / 54 ↔ rho ^ 2 = 2) ∧
    confInv (stdDetMat (2 / rho)) = confInv (stdDetMat rho) := by
  have hp : 0 ≤ rho ^ 4 + 2 * rho ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cf, div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [cf, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg (rho ^ 4 + 2 * rho ^ 2 - 8)) (by linarith :
      (0:ℚ) ≤ rho ^ 4 + 2 * rho ^ 2 + 1)]
  · rw [cf, div_eq_div_iff (by positivity) (by norm_num)]
    constructor
    · intro h
      have h1 : (rho ^ 4 + 2 * rho ^ 2 - 8) ^ 2 * (rho ^ 4 + 2 * rho ^ 2 + 1) = 0 := by
        linear_combination (-1/2 : ℚ) * h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
        have h4 : (rho ^ 2 - 2) * (rho ^ 2 + 4) = 0 := by linear_combination h3
        rcases mul_eq_zero.1 h4 with h5 | h5
        · linarith
        · nlinarith [sq_nonneg rho]
      · nlinarith
    · intro h
      have h4 : rho ^ 4 = 4 := by
        rw [show rho ^ 4 = (rho ^ 2) ^ 2 by ring, h]; norm_num
      rw [h4, h]; norm_num
  · have h2 : (2 / rho) ≠ 0 := div_ne_zero two_ne_zero hr
    rw [cf, cf, div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring

lemma part4b (rho1 rho2 : ℚ) (h1 : 0 < rho1 ^ 2) (h12 : rho1 ^ 2 < rho2 ^ 2) (h2 : rho2 ^ 2 ≤ 2) :
    confInv (stdDetMat rho1) < confInv (stdDetMat rho2) ∧
    ¬ ∃ (P : Mat3) (alpha : Rat),
      IsO21 P ∧ alpha ≠ 0 ∧
      mat3Smul alpha (mat3Mul (mat3T P) (mat3Mul (stdDetMat rho1) P)) = stdDetMat rho2 := by
  have key : confInv (stdDetMat rho1) < confInv (stdDetMat rho2) := by
    have ha : 0 < rho1 ^ 4 + 2 * rho1 ^ 2 := by nlinarith [pow_pos h1 2]
    have hab : rho1 ^ 4 + 2 * rho1 ^ 2 < rho2 ^ 4 + 2 * rho2 ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 h12) (by linarith : (0:ℚ) < rho2 ^ 2 + rho1 ^ 2)]
    have hb8 : rho2 ^ 4 + 2 * rho2 ^ 2 ≤ 8 := by
      nlinarith [mul_le_mul h2 h2 (sq_nonneg rho2) (by norm_num)]
    rw [cf, cf]
    generalize rho1 ^ 4 + 2 * rho1 ^ 2 = a at ha hab ⊢
    generalize rho2 ^ 4 + 2 * rho2 ^ 2 = b at hab hb8 ⊢
    have hb0 : 0 < b := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have key2 : b ^ 2 * (a + 4) ^ 3 - a ^ 2 * (b + 4) ^ 3 =
        (b - a) * (48 * a * b + 64 * (a + b) - a ^ 2 * b ^ 2) := by ring
    have hb2 : b ^ 2 ≤ 64 := by nlinarith
    have hab2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * 64 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)
    have hab3 : a * a < a * b := mul_lt_mul_of_pos_left hab ha
    have h8 : 0 < a * (8 - a) := mul_pos ha (by linarith)
    have hR : 0 < 48 * a * b + 64 * (a + b) - a ^ 2 * b ^ 2 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hab) hR]
  refine ⟨key, ?_⟩
  rintro ⟨P, alpha, hP, ha, heq⟩
  have := part3 (stdDetMat rho1) P alpha hP ha
  rw [heq] at this
  linarith

end OMA.P_mo_435816

theorem OMA.solution : type_of% @OMA.S_mo_435816.main := by
  refine ⟨⟨OMA.P_mo_435816.std1, fun g D hg hD => OMA.P_mo_435816.conf_pres g D hg hD,
    OMA.P_mo_435816.part1c⟩, fun rho hr => ⟨OMA.P_mo_435816.adhm2 rho hr,
    fun x1 x2 r c => (OMA.P_mo_435816.g2 rho x1 x2 r c).2, fun a b c => ?_, fun v w0 w1 => ?_, ?_⟩,
    fun M P alpha hP ha => OMA.P_mo_435816.part3 M P alpha hP ha,
    fun rho hr => OMA.P_mo_435816.part4a rho hr, OMA.P_mo_435816.part4b⟩
  · dsimp only
    refine ⟨fun r c' => ?_, fun hne => ?_⟩
    · fin_cases r <;> fin_cases c' <;> simp [phiStd2]
    · simp only [minkQ]
      have hc : 0 < (1 + rho ^ 2 / 2) ^ 2 := by positivity
      rcases hne with h | h | h
      · have : 0 < a ^ 2 := by positivity
        nlinarith [sq_nonneg b, sq_nonneg c, mul_pos hc this]
      · have : 0 < b ^ 2 := by positivity
        nlinarith [sq_nonneg a, sq_nonneg c, mul_nonneg hc.le (sq_nonneg a)]
      · have : 0 < c ^ 2 := by positivity
        nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg hc.le (sq_nonneg a)]
  · dsimp only
    constructor
    · simp only [minkQ]; ring
    · rw [OMA.P_mo_435816.phi00, OMA.P_mo_435816.phi11, OMA.P_mo_435816.phi01]; ring
  · dsimp only; ring
