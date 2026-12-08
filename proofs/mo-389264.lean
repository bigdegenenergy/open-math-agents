import OMAStatements.S_mo_389264
import Mathlib

open Matrix OMA.S_mo_389264

namespace OMA.P_mo_389264

def f {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) : ℝ :=
  dotProduct x (M.mulVec y)

lemma fsym {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (h : Mᵀ = M) (x y : Fin d → ℝ) :
    f M x y = f M y x := by
  unfold f
  calc
    _ = dotProduct x (Mᵀ.mulVec y) := by rw [h]
    _ = _ := dotProduct_transpose_mulVec M x y

lemma faddl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℝ) :
    f M (x+y) z = f M x z + f M y z := by simp [f, add_dotProduct]
lemma faddr {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℝ) :
    f M x (y+z) = f M x y + f M x z := by simp [f, mulVec_add, dotProduct_add]
lemma fsubl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℝ) :
    f M (x-y) z = f M x z - f M y z := by simp [f, sub_dotProduct]
lemma fsubr {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x y z : Fin d → ℝ) :
    f M x (y-z) = f M x y - f M x z := by simp [f, mulVec_sub, dotProduct_sub]
lemma fsmull {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (x y : Fin d → ℝ) :
    f M (a • x) y = a * f M x y := by simp [f, smul_eq_mul]
lemma fsmulr {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (x y : Fin d → ℝ) :
    f M x (a • y) = a * f M x y := by simp [f, mulVec_smul, smul_eq_mul]

end OMA.P_mo_389264

open OMA.P_mo_389264

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_389264.main := by
  intro n m Q I C J q b μ xs ls H S hQ hpos hμ hHI hIH hSJ hJS hx hl
  let A := I * Cᵀ
  let B := J * C
  have hH : Hᵀ = H := by simp [H, hQ, transpose_mul]
  have hHA : H * A = Cᵀ := by rw [show A = I * Cᵀ from rfl, ← Matrix.mul_assoc, hHI, Matrix.one_mul]
  have hCA : C * A = S := by simp [A, S, Matrix.mul_assoc]
  have hSB : S * B = C := by rw [show B = J * C from rfl, ← Matrix.mul_assoc, hSJ, Matrix.one_mul]
  have hBA : B * A = 1 := by rw [show B = J * C from rfl, Matrix.mul_assoc, hCA, hJS]
  have pH (x : Fin n → ℝ) : 0 ≤ f H x x := by
    have h : 0 ≤ dotProduct (C.mulVec x) (C.mulVec x) := by
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    unfold f
    simp only [H, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    exact add_nonneg (hpos x) (mul_nonneg hμ h)
  have Fsym := fsym H hH
  have FA (x : Fin n → ℝ) (l : Fin m → ℝ) : f H x (A.mulVec l) = f S l (B.mulVec x) := by
    simp only [f, mulVec_mulVec, hHA, hSB, dotProduct_transpose_mulVec]
  have FAA (l k : Fin m → ℝ) : f H (A.mulVec l) (A.mulVec k) = f S k l := by
    rw [FA, mulVec_mulVec, hBA, one_mulVec]
  have Gsym (l k : Fin m → ℝ) : f S l k = f S k l := by rw [← FAA k l, ← FAA l k, Fsym]
  have pS (l : Fin m → ℝ) : 0 ≤ f S l l := by rw [← FAA]; exact pH _
  have boundB (x : Fin n → ℝ) : f S (B.mulVec x) (B.mulVec x) ≤ f H x x := by
    have h := pH (x - A.mulVec (B.mulVec x))
    simp only [fsubl, fsubr, FA, FAA, Fsym (A.mulVec (B.mulVec x)) x] at h
    simp only [mulVec_sub, mulVec_mulVec (M := B) (N := A), hBA, one_mulVec, fsubr] at h
    linarith
  have EV (x : Fin n → ℝ) (l : Fin m → ℝ) :
      primalDualEnergy H S x l = f H x x + f S l l := rfl
  have LV (x : Fin n → ℝ) (l : Fin m → ℝ) :
      lyapunov H C S x l = f H x x + f S l (B.mulVec x) + f S l l := by
    simp only [lyapunov, f, mulVec_mulVec, hSB]
    rw [dotProduct_comm (C.mulVec x) l]
  have cross (x : Fin n → ℝ) (l : Fin m → ℝ) :
      2 * f S l (B.mulVec x) ≤ primalDualEnergy H S x l ∧
      -primalDualEnergy H S x l ≤ 2 * f S l (B.mulVec x) := by
    have h1 := pH (x - A.mulVec l)
    have h2 := pH (x + A.mulVec l)
    simp only [fsubl, fsubr, FA, FAA, Fsym (A.mulVec l) x] at h1
    simp only [faddl, faddr, FA, FAA, Fsym (A.mulVec l) x] at h2
    simp only [mulVec_sub, mulVec_add, mulVec_mulVec (M := B) (N := A), hBA, one_mulVec, fsubr, faddr] at h1 h2
    rw [EV]
    constructor <;> linarith
  have gx (x : Fin n → ℝ) (l : Fin m → ℝ) :
      gradX Q C q b μ x l = H.mulVec (x-xs) + Cᵀ.mulVec (l-ls) := by
    simp only [mulVec_sub]
    change H.mulVec xs + Cᵀ.mulVec ls + (q - μ • Cᵀ.mulVec b) = 0 at hx
    change H.mulVec x + Cᵀ.mulVec l + (q - μ • Cᵀ.mulVec b) = _
    rw [eq_neg_of_add_eq_zero_right hx]
    abel
  have gl (x : Fin n → ℝ) : gradL C b x = C.mulVec (x-xs) := by
    have h : C.mulVec xs = b := sub_eq_zero.mp hl
    simp [gradL, mulVec_sub, h]
  have gI (x : Fin n → ℝ) (l : Fin m → ℝ) :
      I.mulVec (gradX Q C q b μ x l) = x-xs + A.mulVec (l-ls) := by
    simp only [gx, mulVec_add, mulVec_mulVec, hIH, one_mulVec, A]
  have gJ (x : Fin n → ℝ) : J.mulVec (gradL C b x) = B.mulVec (x-xs) := by simp [gl, B]
  have step (a : ℝ) (x l) (k : ℕ) :
      let p := newtonIter Q I C J q b μ a x l k
      let t := newtonIter Q I C J q b μ a x l (k+1)
      t.1-xs = (p.1-xs) - a • ((p.1-xs) + A.mulVec (p.2-ls)) ∧
      t.2-ls = (p.2-ls) + a • B.mulVec (p.1-xs) := by
    dsimp only
    rw [newtonIter]
    simp only [gI, gJ]
    constructor <;> abel
  have ident (a : ℝ) (x : Fin n → ℝ) (l : Fin m → ℝ) :
      lyapunov H C S (x - a • (x + A.mulVec l)) (l + a • B.mulVec x) =
      (1-a+a^2) * lyapunov H C S x l - a * (f H x x - f S (B.mulVec x) (B.mulVec x)) := by
    simp only [LV, mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec (M := B) (N := A), hBA, one_mulVec,
      faddl, faddr, fsubl, fsubr, fsmull, fsmulr, FA, FAA,
      Fsym (A.mulVec l) x, Gsym (B.mulVec x) l]
    ring
  have gradBound (x : Fin n → ℝ) (l : Fin m → ℝ) :
      dotProduct (gradX Q C q b μ x l) (I.mulVec (gradX Q C q b μ x l)) +
      dotProduct (gradL C b x) (J.mulVec (gradL C b x)) ≤ 3 * primalDualEnergy H S (x-xs) (l-ls) := by
    rw [gI, gJ, gx, gl]
    let u := x-xs
    let v := l-ls
    change dotProduct (H.mulVec u + Cᵀ.mulVec v) (u + A.mulVec v) + dotProduct (C.mulVec u) (B.mulVec u) ≤ _
    have he : H.mulVec (u + A.mulVec v) = H.mulVec u + Cᵀ.mulVec v := by simp [mulVec_add, hHA]
    rw [← he, dotProduct_comm (H.mulVec (u + A.mulVec v))]
    change f H (u+A.mulVec v) (u+A.mulVec v) + dotProduct (C.mulVec u) (B.mulVec u) ≤ _
    have hb : dotProduct (C.mulVec u) (B.mulVec u) = f S (B.mulVec u) (B.mulVec u) := by simp [f, hSB, dotProduct_comm]
    rw [hb, EV]
    change _ ≤ 3 * (f H u u + f S v v)
    simp only [faddl, faddr, FA, FAA, Fsym (A.mulVec v) u]
    simp only [mulVec_add, mulVec_mulVec, hBA, one_mulVec, faddr]
    have h := (cross u v).1
    rw [EV] at h
    linarith [boundB u, pS v]
  constructor
  · intro a ha ha'
    have hp : 0 < 1-a+a^2 := by nlinarith [sq_nonneg (a-1)]
    refine ⟨hp, by nlinarith [mul_pos ha (sub_pos.mpr ha')], by nlinarith [sq_nonneg (a-1/2)], ?_⟩
    intro x l k
    let p := newtonIter Q I C J q b μ a x l
    have decay (j : ℕ) : lyapunov H C S ((p j).1-xs) ((p j).2-ls) ≤
        (1-a+a^2)^j * lyapunov H C S (x-xs) (l-ls) := by
      induction j with
      | zero => simp [p, newtonIter]
      | succ j ih =>
        obtain ⟨h1,h2⟩ := step a x l j
        change (p (j+1)).1-xs = _ at h1
        change (p (j+1)).2-ls = _ at h2
        rw [h1,h2,ident,pow_succ (1-a+a^2) j]
        calc
          _ ≤ (1-a+a^2) * lyapunov H C S ((p j).1-xs) ((p j).2-ls) := by
            linarith [mul_nonneg ha.le (sub_nonneg.mpr (boundB ((p j).1-xs)))]
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left ih hp.le]
    dsimp only
    have h := cross ((p k).1-xs) ((p k).2-ls)
    have h0 := cross (x-xs) (l-ls)
    have hlow : (1/2:ℝ) * primalDualEnergy H S ((p k).1-xs) ((p k).2-ls) ≤ lyapunov H C S ((p k).1-xs) ((p k).2-ls) := by rw [EV, LV]; rw [EV] at h; linarith [h.2]
    have hhigh : lyapunov H C S ((p k).1-xs) ((p k).2-ls) ≤ (3/2:ℝ) * primalDualEnergy H S ((p k).1-xs) ((p k).2-ls) := by rw [EV, LV]; rw [EV] at h; linarith [h.1]
    have hhigh0 : lyapunov H C S (x-xs) (l-ls) ≤ (3/2:ℝ) * primalDualEnergy H S (x-xs) (l-ls) := by rw [EV,LV]; rw [EV] at h0; linarith [h0.1]
    have hb := mul_le_mul_of_nonneg_left hhigh0 (pow_nonneg hp.le k)
    have he : primalDualEnergy H S ((p k).1-xs) ((p k).2-ls) ≤ 3*(1-a+a^2)^k * primalDualEnergy H S (x-xs) (l-ls) := by linarith [decay k]
    exact ⟨hlow,hhigh,he,by linarith [gradBound (p k).1 (p k).2]⟩
  · intro a ha l k
    let x := xs + I.mulVec (Cᵀ.mulVec (l-ls))
    let p := newtonIter Q I C J q b μ a x l
    have BAv (v : Fin m → ℝ) : B.mulVec (A.mulVec v) = v := by
      rw [mulVec_mulVec, hBA, one_mulVec]
    have keep (u : Fin n → ℝ) (v : Fin m → ℝ) (hu : u = A.mulVec (B.mulVec u)) :
        u - a • (u + A.mulVec v) = A.mulVec (B.mulVec (u - a • (u + A.mulVec v))) := by
      simp only [mulVec_sub, mulVec_add, mulVec_smul, BAv]
      rw [← hu]
    have hkeep (j : ℕ) : (p j).1-xs = A.mulVec (B.mulVec ((p j).1-xs)) := by
      induction j with
      | zero =>
        change x-xs = A.mulVec (B.mulVec (x-xs))
        have hx0 : x-xs = A.mulVec (l-ls) := by simp [x, A]
        rw [hx0, BAv]
      | succ j ih =>
        obtain ⟨h1,h2⟩ := step a x l j
        change (p (j+1)).1-xs = _ at h1
        rw [h1]
        exact keep _ _ ih
    have hp : 1 ≤ 1-a+a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a by linarith)]
    have he (j : ℕ) : lyapunov H C S ((p j).1-xs) ((p j).2-ls) =
        (1-a+a^2)^j * lyapunov H C S (x-xs) (l-ls) := by
      induction j with
      | zero => simp [p,newtonIter]
      | succ j ih =>
        obtain ⟨h1,h2⟩ := step a x l j
        change (p (j+1)).1-xs = _ at h1
        change (p (j+1)).2-ls = _ at h2
        rw [h1,h2,ident,ih,pow_succ (1-a+a^2) j]
        have hh : f H ((p j).1-xs) ((p j).1-xs) = f S (B.mulVec ((p j).1-xs)) (B.mulVec ((p j).1-xs)) := by
          conv_lhs => arg 2; rw [hkeep j]
          rw [Fsym]
          exact FA _ _
        rw [hh]
        ring
    have hinit : 0 ≤ lyapunov H C S (x-xs) (l-ls) := by
      have h := (cross (x-xs) (l-ls)).2
      rw [EV] at h
      rw [LV]
      linarith [pH (x-xs),pS (l-ls)]
    change lyapunov H C S ((p k).1-xs) ((p k).2-ls) = _ ∧ _ ≤ lyapunov H C S ((p k).1-xs) ((p k).2-ls)
    refine ⟨he k, ?_⟩
    rw [he]
    exact le_mul_of_one_le_left hinit (one_le_pow₀ hp)
