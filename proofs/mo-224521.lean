import OMAStatements.S_mo_224521
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

open OMA.S_mo_224521

namespace OMA.P_mo_224521

def C (z : QComplex) : ℂ := ⟨z.re, z.im⟩
@[simp] lemma cAdd (z w : QComplex) : C (qcAdd z w) = C z + C w := by apply Complex.ext <;> simp [C, qcAdd]
@[simp] lemma cSub (z w : QComplex) : C (qcSub z w) = C z - C w := by apply Complex.ext <;> simp [C, qcSub]
@[simp] lemma cMul (z w : QComplex) : C (qcMul z w) = C z * C w := by apply Complex.ext <;> simp [C, qcMul]
@[simp] lemma cZero : C qcZero = 0 := by apply Complex.ext <;> simp [C, qcZero]
@[simp] lemma cRat (q : ℚ) : C (qcOfRat q) = ((q : ℝ) : ℂ) := by apply Complex.ext <;> simp [C, qcOfRat]
@[simp] lemma cPow (z : QComplex) (n : ℕ) : C (qcPow z n) = C z ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [C, qcPow, qcOne]
  | succ n ih => simp [qcPow, pow_succ, ih]

lemma normSq (z : QComplex) : ((qcNormSq z : ℚ) : ℝ) = ‖C z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [C, qcNormSq]

lemma ball (z : QComplex) (b : ℚ) (hb : 0 ≤ b) :
    qcNormSq z ≤ b * b ↔ ‖C z‖ ≤ (b : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hb), ← normSq, pow_two]
  exact_mod_cast (Iff.rfl : (qcNormSq z ≤ b * b) ↔ (qcNormSq z ≤ b * b))

lemma distBound (z : QComplex) (n : ℕ) :
    qcNormSq z * (((n + 1 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ)) ≤ 1 ↔
      ‖C z‖ * ((n : ℝ) + 1) ≤ 1 := by
  have h : 0 ≤ ‖C z‖ * ((n : ℝ) + 1) := by positivity
  rw [← sq_le_sq₀ h zero_le_one, mul_pow, ← normSq]
  norm_cast
  simp only [pow_two, Nat.cast_succ, Nat.cast_zero, zero_add, one_mul]

lemma modC (D : QComplex → Prop) (f : QComplex → QComplex) (h : ℕ → ℕ) :
    HasUniformModulus D f h ↔ ∀ k z w, D z → D w →
      ‖C z - C w‖ * ((h k : ℝ) + 1) ≤ 1 →
      ‖C (f z) - C (f w)‖ * ((k : ℝ) + 1) ≤ 1 := by
  simp only [HasUniformModulus, distBound, cSub]

lemma lipC (D : QComplex → Prop) (f : QComplex → QComplex) (L : ℚ) :
    IsLipschitzOn D f L ↔ 0 ≤ L ∧ ∀ z w, D z → D w →
      ‖C (f z) - C (f w)‖ ≤ (L : ℝ) * ‖C z - C w‖ := by
  unfold IsLipschitzOn
  apply and_congr_right
  intro hL
  congr! 4
  rename_i z w
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by exact_mod_cast hL) (norm_nonneg _)),
    mul_pow, ← cSub, ← cSub, ← normSq, ← normSq, pow_two]
  norm_cast

lemma lipMod (D f) (L : ℕ) (h : IsLipschitzOn D f (L : ℚ)) :
    HasUniformModulus D f (lipModulus L) := by
  intro k z w hz hw hzw
  apply (distBound _ _).2
  simp only [cSub]
  have hi := (distBound _ _).1 hzw
  simp only [cSub, lipModulus, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hi
  have hl := ((lipC ..).1 h).2 z w hz hw
  norm_cast at hl
  have hd := norm_nonneg (C z - C w)
  nlinarith only [hi, hd, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (k : ℝ) + 1)]

lemma subAdd (a b c d : ℂ) :
    ‖a + b - (c + d)‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show a + b - (c + d) = (a - c) + (b - d) by abel]
  exact norm_add_le ..

lemma subMul (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  simpa only [norm_mul] using norm_add_le ((a - c) * b) (c * (b - d))

lemma powBound (x y : ℂ) (r : ℝ) (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖x - y‖ := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.succ_sub_one] at ih ⊢
      rw [pow_succ x, pow_succ y]
      calc
        _ ≤ ‖x ^ (n + 1) - y ^ (n + 1)‖ * ‖x‖ + ‖y ^ (n + 1)‖ * ‖x - y‖ :=
          subMul ..
        _ ≤ ((n + 1 : ℕ) : ℝ) * r ^ n * ‖x - y‖ * r + r ^ (n + 1) * ‖x - y‖ := by
          rw [norm_pow]
          gcongr
        _ = _ := by push_cast; rw [pow_succ r n]; ring

lemma poly (a : ℕ → QComplex) (B : ℕ → ℚ) (R : ℚ) (N : ℕ) (hr : 0 ≤ R)
    (hb : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N) := by
  apply (lipC ..).2
  induction N with
  | zero => simp [polyLipBound, evalPoly]
  | succ n ih =>
    obtain ⟨hB, hA⟩ := hb n (Nat.lt_succ_self n)
    obtain ⟨hp, hi⟩ := ih (fun j hj => hb j (by omega))
    refine ⟨by simp only [polyLipBound]; positivity, ?_⟩
    intro z w hz hw
    have hR : 0 ≤ (R : ℝ) := by exact_mod_cast hr
    have hZ := (ball z R hr).1 hz
    have hW := (ball w R hr).1 hw
    have hA' := (ball (a n) (B n) hB).1 hA
    simp only [evalPoly, cAdd, cMul, cPow, polyLipBound, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_pow]
    refine (subAdd ..).trans ?_
    rw [← mul_sub, norm_mul, add_mul]
    apply add_le_add (hi z w hz hw)
    calc
      _ ≤ (B n : ℝ) * ((n : ℝ) * (R : ℝ) ^ (n - 1) * ‖C z - C w‖) := by
        gcongr
        exact powBound _ _ _ hR hZ hW n
      _ = _ := by ring

lemma factPos (n : ℕ) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

lemma expStep (n : ℕ) :
    (n + 1 : ℚ) * (1 / (natFact (n + 1) : ℚ)) = 1 / (natFact n : ℚ) := by
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hf : (natFact n : ℚ) ≠ 0 := by exact_mod_cast (factPos n).ne'
  simp only [natFact, Nat.cast_mul, Nat.cast_succ]
  field_simp

lemma expMajor (n : ℕ) :
    polyLipBound (fun j => 1 / (natFact j : ℚ)) 1 (n + 3) ≤
      3 - 1 / (natFact (n + 1) : ℚ) := by
  induction n with
  | zero => norm_num [polyLipBound, natFact]
  | succ n ih =>
    change polyLipBound (fun j => 1 / (natFact j : ℚ)) 1 (n + 3) +
      ((n + 3 : ℕ) : ℚ) * (1 / (natFact (n + 3) : ℚ)) * 1 ^ (n + 3 - 1) ≤ _
    rw [one_pow, mul_one, show (n + 3 : ℕ) = n + 2 + 1 by omega, Nat.cast_succ, expStep (n + 2)]
    have he := expStep (n + 1)
    have hn : (0 : ℚ) ≤ n := by positivity
    have hf : (0 : ℚ) ≤ 1 / (natFact (n + 2) : ℚ) := by positivity
    push_cast at he
    nlinarith only [ih, he, mul_nonneg hn hf]

lemma dirichlet (D : QComplex → Prop) (a : ℕ → QComplex) (phi : ℕ → QComplex → QComplex)
    (B N : ℕ) (ha : ∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * (B : ℚ))
    (hp : ∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (phi n) (1 / ((n : ℚ) * (n : ℚ)))) :
    ∀ z w, D z → D w → ‖C (dirichletPartial a phi N z) - C (dirichletPartial a phi N w)‖ ≤
      (B : ℝ) * (2 - 2 / ((N : ℝ) + 1)) * ‖C z - C w‖ := by
  induction N with
  | zero => simp [dirichletPartial]
  | succ n ih =>
    intro z w hz hw
    have hi := ih (fun j hj hj' => ha j hj (by omega))
      (fun j hj hj' => hp j hj (by omega)) z w hz hw
    have hA := (ball (a (n + 1)) (B : ℚ) (by positivity)).1
      (ha (n + 1) (by omega) (by omega))
    have hP := ((lipC ..).1 (hp (n + 1) (by omega) (by omega))).2 z w hz hw
    push_cast at hA hP
    have hT : 2 - 2 / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) ≤
        2 - 2 / ((n : ℝ) + 2) := by
      have hn : (0 : ℝ) ≤ n := by positivity
      field_simp
      nlinarith
    simp only [dirichletPartial, cAdd, cMul, Nat.cast_succ]
    refine (subAdd ..).trans ?_
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ _ + (B : ℝ) * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1)) * ‖C z - C w‖) :=
        add_le_add hi (mul_le_mul hA hP (norm_nonneg _) (by positivity))
      _ = (B : ℝ) * (2 - 2 / ((n : ℝ) + 1) +
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 1))) * ‖C z - C w‖ := by ring
      _ ≤ _ := by
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by positivity)) (norm_nonneg _)

lemma grid (f : ℚ → ℚ) (m j : ℕ) :
    (∃ i : ℕ, i ≤ j ∧ f ((i : ℚ) / m) = gridMax f m j) ∧
      ∀ i : ℕ, i ≤ j → f ((i : ℚ) / m) ≤ gridMax f m j := by
  induction j with
  | zero => simp [gridMax]
  | succ j ih =>
    obtain ⟨⟨i, hij, hi⟩, hb⟩ := ih
    rw [gridMax]
    constructor
    · rcases le_total (gridMax f m j) (f (((j + 1 : ℕ) : ℚ) / m)) with h | h
      · exact ⟨j + 1, le_rfl, (max_eq_right h).symm⟩
      · exact ⟨i, by omega, hi.trans (max_eq_left h).symm⟩
    · intro k hk
      by_cases h : k = j + 1
      · subst k; exact le_max_right ..
      · exact (hb k (by omega)).trans (le_max_left ..)

lemma gridBound (f : ℚ → ℚ) (h : ℕ → ℕ) (hf : HasRealUniformModulus f h) :
    (∀ k, ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = approxSup f h k) ∧
    (∀ (k : ℕ) (x : ℚ), 0 ≤ x → x ≤ 1 → f x ≤ approxSup f h k + 1 / ((k + 1 : ℕ) : ℚ)) := by
  have hm (k : ℕ) : (0 : ℚ) < ((h k + 1 : ℕ) : ℚ) := by positivity
  have unitGrid (m i : ℕ) (hm : (0 : ℚ) < m) (hi : i ≤ m) :
      0 ≤ (i : ℚ) / m ∧ (i : ℚ) / m ≤ 1 := by
    exact ⟨by positivity, (div_le_iff₀ hm).2 (by simpa using (Nat.cast_le.2 hi : (i : ℚ) ≤ m))⟩
  constructor
  · intro k
    obtain ⟨i, hi, he⟩ := (grid f (h k + 1) (h k + 1)).1
    exact ⟨_, (unitGrid _ _ (hm k) hi).1, (unitGrid _ _ (hm k) hi).2, he⟩
  · intro k x hx hx'
    let m : ℕ := h k + 1
    let i := ⌊x * (m : ℚ)⌋₊
    let y : ℚ := (i : ℚ) / m
    have hm' : (0 : ℚ) < m := hm k
    have hi : i ≤ m := Nat.floor_le_of_le (by nlinarith)
    obtain ⟨hy, hy'⟩ := unitGrid m i hm' hi
    have hlow : (i : ℚ) ≤ x * m := Nat.floor_le (by positivity)
    have hhigh : x * m < (i : ℚ) + 1 := Nat.lt_floor_add_one _
    have hyx : y ≤ x := (div_le_iff₀ hm').2 hlow
    have he : (x - y) * (m : ℚ) ≤ 1 := by
      rw [sub_mul, div_mul_cancel₀ _ hm'.ne']; linarith
    have he' : (x - y) * (m : ℚ) ≥ 0 := by positivity
    have hh := hf k x y hx hx' hy hy' (by
      change (x - y) * (x - y) * ((m : ℚ) * m) ≤ 1
      calc
        _ = ((x - y) * (m : ℚ)) * ((x - y) * (m : ℚ)) := by ring
        _ ≤ 1 * 1 := mul_le_mul he he he' zero_le_one
        _ = 1 := by ring)
    have hk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hdiff : (f x - f y) * ((k + 1 : ℕ) : ℚ) ≤ 1 := by nlinarith
    have hf' := (le_div_iff₀ hk).2 hdiff
    have hmax : f y ≤ approxSup f h k := (grid f m m).2 i hi
    linarith

end OMA.P_mo_224521

open OMA.P_mo_224521

theorem OMA.solution : type_of% @OMA.S_mo_224521.main := by
  refine ⟨⟨lipMod, ?_, ?_, ?_⟩, poly, ?_, ⟨?_, ?_⟩, gridBound⟩
  · intro D f g hf hg hF hG
    apply (modC ..).2
    intro k z w hz hw hzw
    have hF' := ((modC ..).1 hF) (2 * k + 1) z w hz hw
    have hG' := ((modC ..).1 hG) (2 * k + 1) z w hz hw
    have haux (j : ℕ) (hj : j ≤ sumModulus hf hg k) :
        ‖C z - C w‖ * ((j : ℝ) + 1) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_succ hj)) (norm_nonneg _)).trans hzw
    have h₁ := hF' (haux _ (le_max_left ..))
    have h₂ := hG' (haux _ (le_max_right ..))
    push_cast at h₁ h₂
    simp only [cAdd]
    have hh := mul_le_mul_of_nonneg_right (subAdd (C (f z)) (C (g z)) (C (f w)) (C (g w)))
      (by positivity : 0 ≤ (k : ℝ) + 1)
    nlinarith only [h₁, h₂, hh]
  · intro D₁ D₂ f g hf hg hd hF hG k z w hz hw hzw
    exact hG k (f z) (f w) (hd z hz) (hd w hw) (hF (hg k) z w hz hw hzw)
  · intro D f g M hf hg hfb hgb hF hG
    apply (modC ..).2
    intro k z w hz hw hzw
    have haux (j : ℕ) (hj : j ≤ mulModulus M hf hg k) :
        ‖C z - C w‖ * ((j : ℝ) + 1) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.succ_le_succ hj)) (norm_nonneg _)).trans hzw
    let j := 2 * M * (k + 1)
    have h₁ := ((modC ..).1 hF) j z w hz hw (haux _ (le_max_left ..))
    have h₂ := ((modC ..).1 hG) j z w hz hw (haux _ (le_max_right ..))
    dsimp [j] at h₁ h₂
    push_cast at h₁ h₂
    have h₃ : ‖C (f w)‖ ≤ (M : ℝ) := by
      exact_mod_cast (ball _ (M : ℚ) (by positivity)).1 (hfb w hw)
    have h₄ : ‖C (g z)‖ ≤ (M : ℝ) := by
      exact_mod_cast (ball _ (M : ℚ) (by positivity)).1 (hgb z hz)
    simp only [cMul]
    have hh := (subMul (C (f z)) (C (g z)) (C (f w)) (C (g w))).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)))
    have hh' := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (k : ℝ) + 1)
    nlinarith only [h₁, h₂, hh', norm_nonneg (C (f z) - C (f w)),
      norm_nonneg (C (g z) - C (g w))]
  · intro D f seq r h hc hs
    apply (modC ..).2
    intro k z w hz hw hzw
    have h₁ : ‖C (f z) - C (seq (r k) z)‖ * (3 * (k : ℝ) + 3) ≤ 1 := by
      simpa [cSub, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using (distBound (qcSub (f z) (seq (r k) z)) (3 * k + 2)).1 (hc k z hz)
    have h₂ : ‖C (seq (r k) z) - C (seq (r k) w)‖ * (3 * (k : ℝ) + 3) ≤ 1 := by
      convert ((modC ..).1 (hs (r k))) (3 * k + 2) z w hz hw hzw using 1 <;> push_cast <;> ring
    have h₃ : ‖C (seq (r k) w) - C (f w)‖ * (3 * (k : ℝ) + 3) ≤ 1 := by
      rw [norm_sub_rev]
      simpa [cSub, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using (distBound (qcSub (f w) (seq (r k) w)) (3 * k + 2)).1 (hc k w hw)
    have htri := norm_sub_le_norm_sub_add_norm_sub (C (f z)) (C (seq (r k) z)) (C (f w))
    have htri' := norm_sub_le_norm_sub_add_norm_sub (C (seq (r k) z)) (C (seq (r k) w)) (C (f w))
    have hh := mul_le_mul_of_nonneg_right (htri.trans (add_le_add_right htri' _))
      (by positivity : 0 ≤ (k : ℝ) + 1)
    nlinarith only [h₁, h₂, h₃, hh]
  · intro N
    have hp := poly (fun j => qcOfRat (1 / (natFact j : ℚ)))
      (fun j => 1 / (natFact j : ℚ)) 1 N zero_le_one (fun n _ => by
        have h : (0 : ℚ) ≤ 1 / (natFact n : ℚ) := by positivity
        exact ⟨h, by simp [qcNormSq, qcOfRat]⟩)
    have hN : polyLipBound (fun j => 1 / (natFact j : ℚ)) 1 N ≤ 3 := by
      rcases N with _ | ⟨_ | ⟨_ | n⟩⟩
      · norm_num [polyLipBound]
      · norm_num [polyLipBound, natFact]
      · norm_num [polyLipBound, natFact]
      · exact (expMajor n).trans (sub_le_self _ (by positivity))
    have hL : IsLipschitzOn (closedDisk 1) (expPartial N) 3 := (lipC ..).2
      ⟨by norm_num, fun z w hz hw => (((lipC ..).1 hp).2 z w hz hw).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (norm_nonneg _))⟩
    exact ⟨hL, lipMod _ _ 3 hL⟩
  · intro D a phi B N ha hp
    have hL : IsLipschitzOn D (dirichletPartial a phi N) ((2 * B : ℕ) : ℚ) :=
      (lipC ..).2 ⟨by positivity, fun z w hz hw => (dirichlet D a phi B N ha hp z w hz hw).trans (by
        push_cast
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h : 0 ≤ 2 / ((N : ℝ) + 1) := by positivity
        have hB : 0 ≤ (B : ℝ) := by positivity
        nlinarith only [mul_nonneg hB h])⟩
    exact ⟨hL, lipMod _ _ _ hL⟩
