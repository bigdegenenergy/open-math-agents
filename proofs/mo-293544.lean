import OMAStatements.S_mo_293544
import Mathlib

open OMA.S_mo_293544
open Matrix Polynomial

namespace OMA.P_mo_293544

lemma sum_eq {n : ℕ} (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]; rfl

lemma apply_eq {r m : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (u : Fin r → ℤ) :
    matApply M u = M *ᵥ u := by
  funext i
  exact sum_eq _

lemma form_eq {n : ℕ} (Q : SymForm n) (u v : Fin n → ℤ) :
    formEval Q u v = u ⬝ᵥ (Q.gram *ᵥ v) := by
  simp only [formEval, sum_eq, Matrix.mulVec, dotProduct]

lemma injective_of_form {r m : ℕ} {Q₁ : SymForm r} {Q₂ : SymForm m}
    {M : Matrix (Fin m) (Fin r) ℤ} (hn : IsNonDegenerate Q₁)
    (hp : PreservesForm Q₁ Q₂ M) : Function.Injective (matApply M) := by
  intro u v huv
  have hp' := hp (u - v)
  simp only [apply_eq, Matrix.mulVec_sub, show M *ᵥ u = M *ᵥ v from
    (apply_eq M u).symm.trans (huv.trans (apply_eq M v)), sub_self,
    form_eq, zero_dotProduct] at hp'
  exact sub_eq_zero.mp (hn (u - v) fun w => by simpa only [form_eq] using (hp' w).symm)

lemma rank_of_injective {r m : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (h : Function.Injective (matApply M)) : r ≤ m := by
  have h' : Function.Injective M.mulVecLin := by
    rw [Matrix.coe_mulVecLin, ← (show matApply M = M.mulVec from funext (apply_eq M))]
    exact h
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h'

lemma rank_of_surjective {r m : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (h : Function.Surjective (matApply M)) : m ≤ r := by
  have h' : Function.Surjective M.mulVecLin := by
    rw [Matrix.coe_mulVecLin, ← (show matApply M = M.mulVec from funext (apply_eq M))]
    exact h
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective h'

lemma gram_eq {r m : ℕ} {Q₁ : SymForm r} {Q₂ : SymForm m}
    {M : Matrix (Fin m) (Fin r) ℤ} (hp : PreservesForm Q₁ Q₂ M) :
    Mᵀ * Matrix.of Q₂.gram * M = Matrix.of Q₁.gram := by
  ext i j
  have h := hp (Pi.single i 1) (Pi.single j 1)
  change formEval Q₂ (matApply M (Pi.single i 1)) (matApply M (Pi.single j 1)) = _ at h
  rw [form_eq, form_eq, apply_eq M, apply_eq M] at h
  change (M *ᵥ Pi.single i 1) ⬝ᵥ (Matrix.of Q₂.gram *ᵥ (M *ᵥ Pi.single j 1)) =
    Pi.single i 1 ⬝ᵥ (Matrix.of Q₁.gram *ᵥ Pi.single j 1) at h
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, single_one_dotProduct,
    Matrix.mulVec_single_one, single_one_dotProduct] at h
  rw [← Matrix.mulVec_single_one M j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one] at h
  exact h

lemma det_eq (A : Matrix (Fin 2) (Fin 2) ℤ) : det2 A = A.det := by
  rw [Matrix.det_fin_two]
  rfl

lemma surj_det (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Function.Surjective (matApply M) ↔ det2 M = 1 ∨ det2 M = -1 := by
  rw [show matApply M = M.mulVec from funext (apply_eq M)]
  simp only [det_eq, ← Int.isUnit_iff, Matrix.mulVec_surjective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det]

lemma diag_id (n : ℕ) : Matrix.of (idMat n) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [idMat]
  · exact (if_neg (fun e => h (Fin.ext e))).trans (Matrix.one_apply_ne h).symm

lemma blowup_nd (r : ℕ) : IsNonDegenerate (blowupForm r) := by
  intro u hu
  have hdiag : ((blowupForm r).gram : Matrix (Fin (r+1)) (Fin (r+1)) ℤ) =
      Matrix.diagonal (fun i => if i.val = 0 then 1 else -1) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [blowupForm]
    · simp [blowupForm, Matrix.diagonal_apply_ne _ h, show i.val ≠ j.val from fun e => h (Fin.ext e)]
  funext i
  have h := hu (Pi.single i 1)
  rw [form_eq, hdiag, Matrix.diagonal_mulVec_single, dotProduct_single] at h
  split at h <;> omega

noncomputable def homEval (x y : ℤ[X]) : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c * y ^ cs.length + x * homEval x y cs

lemma add_length (p q : List ℤ) : (polyAdd p q).length = max p.length q.length := by
  induction p generalizing q <;> cases q <;> simp_all [polyAdd, Nat.succ_max_succ]

lemma hom_scale (x y : ℤ[X]) (a : ℤ) (q : List ℤ) :
    homEval x y (q.map (a * ·)) = C a * homEval x y q := by
  induction q <;> simp only [List.map_nil, List.map_cons, List.length_map, homEval, map_mul, *] <;> ring

lemma mul_length (p q : List ℤ) (hp : p ≠ []) (hq : q ≠ []) :
    (polyMul p q).length + 1 = p.length + q.length := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simp [polyMul, Nat.add_comm]
    | cons b p =>
      have h := ih (List.cons_ne_nil b p)
      have he : (q.map (a * ·)).length ≤ (0 :: polyMul (b :: p) q).length := by
        simp only [List.length_map, List.length_cons] at *
        omega
      change (polyAdd (q.map (a * ·)) (0 :: polyMul (b :: p) q)).length + 1 = _
      rw [add_length, max_eq_right he]
      simp only [List.length_cons] at *
      omega

lemma hom_pad_add (x y : ℤ[X]) {p q : List ℤ} (h : p.length ≤ q.length) :
    homEval x y (polyAdd p q) = homEval x y p * y ^ (q.length - p.length) + homEval x y q := by
  induction p generalizing q with
  | nil => simp [polyAdd, homEval]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp only [polyAdd, homEval, add_length, max_eq_right h, ih h, List.length_cons,
        Nat.add_sub_add_right, map_add, add_mul, mul_assoc]
      rw [← pow_add, Nat.add_sub_of_le h]
      ring

lemma hom_mul (x y : ℤ[X]) (p q : List ℤ) (hq : q ≠ []) :
    homEval x y (polyMul p q) = homEval x y p * homEval x y q := by
  induction p with
  | nil => simp [polyMul, homEval]
  | cons a p ih =>
    cases p with
    | nil => simp [polyMul, homEval, hom_scale]
    | cons b p =>
      have hl := mul_length (b :: p) q (List.cons_ne_nil _ _) hq
      have hh : (q.map (a * ·)).length ≤ (0 :: polyMul (b :: p) q).length := by
        simp only [List.length_map, List.length_cons] at *
        omega
      change homEval x y (polyAdd (q.map (a * ·)) (0 :: polyMul (b :: p) q)) = _
      rw [hom_pad_add x y hh, hom_scale]
      simp only [List.length_map, List.length_cons, homEval, map_zero, zero_mul, zero_add, ih]
      have he : (polyMul (b :: p) q).length + 1 - q.length = p.length + 1 := by
        simp only [List.length_cons] at hl
        omega
      rw [he]
      ring

lemma hom_append_one (x y : ℤ[X]) (p : List ℤ) (a : ℤ) :
    homEval x y (p ++ [a]) = y * homEval x y p + C a * x ^ p.length := by
  induction p with
  | nil => simp [homEval]
  | cons b p ih =>
    simp only [List.cons_append, homEval, ih, List.length_append, List.length_cons,
      List.length_nil, pow_succ]
    ring

lemma hom_reverse (x y : ℤ[X]) (p : List ℤ) :
    homEval x y p.reverse = homEval y x p := by
  induction p <;> simp only [List.reverse_nil, List.reverse_cons, hom_append_one, List.length_reverse, homEval, *] <;> ring

lemma hom_pow (x y : ℤ[X]) (a : ℕ) :
    (polyPow [-1, 1] a ≠ []) ∧ homEval x y (polyPow [-1, 1] a) = (x - y) ^ a := by
  induction a with
  | zero => simp [polyPow, homEval]
  | succ a ih =>
    rw [polyPow]
    have hl := mul_length [-1, 1] (polyPow [-1, 1] a) (by simp) ih.1
    refine ⟨fun h => by simp [h] at hl; omega, ?_⟩
    rw [hom_mul x y _ _ ih.1, ih.2, pow_succ']
    simp [homEval, sub_eq_add_neg, add_comm]

lemma eval_hom_one (p : List ℤ) (x y : ℤ[X]) (hx : x.eval 1 = 1) (hy : y.eval 1 = 1) :
    (homEval x y p).eval 1 = polyEval p 1 := by
  induction p <;> simp [homEval, polyEval, hx, hy, *]

lemma parity (a : ℕ) (p : List ℤ) (hn : p ≠ []) (he : polyEval p 1 ≠ 0)
    (h : (polyMul (polyPow [-1, 1] a) p).reverse = polyMul (polyPow [-1, 1] a) p) :
    a % 2 = 0 := by
  have hh := congrArg (homEval X 1) h
  rw [hom_reverse, hom_mul 1 X _ _ hn, hom_mul X 1 _ _ hn, (hom_pow 1 X a).2, (hom_pow X 1 a).2] at hh
  rw [show (1 : ℤ[X]) - X = -(X - 1) by ring, neg_pow, mul_assoc] at hh
  have hne : (X - (1 : ℤ[X])) ^ a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (by simpa using (X_ne_C (1 : ℤ))))
  have hh' := mul_left_cancel₀ hne (show (X - 1) ^ a * ((-1) ^ a * homEval 1 X p) =
      (X - 1) ^ a * homEval X 1 p by
    rw [mul_left_comm]; exact hh)
  have hv := congrArg (Polynomial.eval 1) hh'
  simp only [eval_mul, eval_pow, eval_neg, eval_one,
    eval_hom_one p 1 X (by simp) (by simp), eval_hom_one p X 1 (by simp) (by simp)] at hv
  by_contra hn'
  have ha : a = 2 * (a / 2) + 1 := by omega
  rw [ha, pow_add, pow_mul] at hv
  norm_num at hv
  omega

end OMA.P_mo_293544

open OMA.P_mo_293544

theorem OMA.solution : type_of% @OMA.S_mo_293544.main := by
  have gl (D : FultonSpecDiagram) (h : Function.Surjective D.resS) : Function.Surjective D.sp := by
    intro y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨D.resEta x, D.comm x⟩
  have ns (r m : ℕ) (M : Matrix (Fin m) (Fin r) ℤ) (h : r < m) :
      ¬ Function.Surjective (matApply M) := fun hs => (not_le_of_gt h) (rank_of_surjective hs)
  refine ⟨fun D => ⟨gl D, fun h hi => ⟨hi, gl D h⟩⟩,
    ⟨fun _ _ _ _ _ hn hp _ _ h => injective_of_form hn hp h, ns, ?_, surj_det⟩,
    ⟨parity, ?_⟩, ?_, ?_⟩
  · intro Q₁ Q₂ M h
    calc
      det2 Q₁.gram = (Matrix.of Q₁.gram).det := det_eq _
      _ = (Matrix.of M).det * (Matrix.of M).det * (Matrix.of Q₂.gram).det := by
        rw [← gram_eq (M := Matrix.of M) h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        ring
      _ = det2 M * det2 M * det2 Q₂.gram := by
        exact congrArg₂ (· * ·)
          (congrArg₂ (· * ·) (det_eq (Matrix.of M)).symm (det_eq (Matrix.of M)).symm)
          (det_eq (Matrix.of Q₂.gram)).symm

  · intro S r Q m Qs M hr hn hm hp s
    have hh := rank_of_injective (injective_of_form hn (hp s))
    have hs := hm s
    have hl : r < m s := by omega
    exact ⟨hl, ns r (m s) (M s) hl⟩
  · intro r
    have h (u : Fin (r + 1) → ℤ) : matApply (idMat (r + 1)) u = u := by
      calc
        matApply (idMat (r + 1)) u = Matrix.of (idMat (r + 1)) *ᵥ u := apply_eq _ _
        _ = u := by
          rw [show Matrix.of (idMat (r + 1)) = 1 from diag_id _, Matrix.one_mulVec]
    exact ⟨blowup_nd r, fun u v => by rw [h, h], fun u v huv => by simpa only [h] using huv,
      fun y => ⟨y, h y⟩⟩
  · have h (u : Fin 2 → ℤ) (i : Fin 2) : matApply twiceId2 u i = 2 * u i := by
      fin_cases i <;> simp [matApply, twiceId2, finSum]
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp only [formEval, sum_eq, Fin.sum_univ_two, h]
      norm_num [hypForm, hypForm4]
      <;> ring
    · intro u v huv
      funext i
      have hi := congrFun huv i
      rw [h, h] at hi
      omega
    · intro hs
      obtain ⟨u, hu⟩ := hs (fun _ => 1)
      have hu' := congrFun hu 0
      rw [h] at hu'
      omega
