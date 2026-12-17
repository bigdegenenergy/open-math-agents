import OMAStatements.S_mo_73432

open OMA.S_mo_73432

namespace OMA.P_mo_73432
noncomputable section

private def bow (m : ℕ) (s h : ℝ) : Cloud m :=
  ![pt m s h, pt m (-s) (-h), pt m (-s) h, pt m s (-h)]

private def radius (x y : ℝ) : ℝ := Real.sqrt (x^2 + y^2)

private def lengths (a b c : ℝ) (i j : Fin 4) : ℝ :=
  if i.val = j.val then 0 else if i.val + j.val = 3 then c
  else if i.val % 2 = j.val % 2 then b else a

private theorem pt_dist (m : ℕ) (x y u v : ℝ) :
    dist (pt m x y) (pt m u v) = radius (x-u) (y-v) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [pt, PiLp.toLp_apply, Fin.val_succ, radius, Real.dist_eq, sq_abs]

private theorem double_radius (x y : ℝ) : radius (2*x) (2*y) = 2 * radius x y := by
  unfold radius
  rw [show (2*x)^2 + (2*y)^2 = 4 * (x^2+y^2) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

private theorem radius_axis (x : ℝ) (hx : 0 ≤ x) :
    radius x 0 = x ∧ radius 0 x = x := by
  simp [radius, Real.sqrt_sq hx]

private theorem rect_dist (h : ℝ) (hh : 0 < h) (i j : Fin 4) :
    dist (rectangle h i) (rectangle h j) = 2 * lengths 1 (radius 1 h) h i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rectangle, lengths, pt_dist] <;>
    first
    | (rw [← double_radius]; unfold radius; congr 1 <;> ring)
    | (norm_num [radius]; done)
    | (conv_rhs => rw [← (radius_axis h hh.le).2, ← double_radius]
       unfold radius
       congr 1 <;> ring)

private theorem bow_dist (m : ℕ) (s h : ℝ) (hs : 0 < s) (hh : 0 < h) (i j : Fin 4) :
    dist (bow m s h i) (bow m s h j) = 2 * lengths (radius s h) s h i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [bow, lengths, pt_dist] <;>
    first
    | (rw [← double_radius]; unfold radius; congr 1 <;> ring)
    | (conv_rhs => rw [← (radius_axis s hs.le).1, ← double_radius]
       unfold radius
       congr 1 <;> ring)
    | (conv_rhs => rw [← (radius_axis h hh.le).2, ← double_radius]
       unfold radius
       congr 1 <;> ring)

private theorem update_scale {m : ℕ} (X : Cloud 1) (Z : Cloud m) (k : ℝ)
    (hk : 0 < k) : update X (k • Z) = update X Z := by
  funext i
  unfold update
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg hk.le,
    ← smul_sub, smul_smul]
  by_cases hd : dist (Z i) (Z j) = 0
  · simp [hd]
  · congr 1
    field_simp [ne_of_gt hk, hd]

set_option maxHeartbeats 1500000 in
private theorem bow_update (m : ℕ) (h : ℝ) (hh : 0 < h)
    (s : ℝ) (hs : 0 < s) (hs' : s = radius 1 h) (q : ℝ) (hq : 0 < q)
    (hq' : q = radius s h) :
    update (rectangle h) (bow m s h) = ((1 + 1/q)/2 : ℝ) • bow m s h := by
  funext i
  apply PiLp.ext
  intro t
  simp only [update, Fin.sum_univ_four]
  simp only [rect_dist h hh, bow_dist m s h hs hh, ← hs', ← hq']
  fin_cases i <;>
    simp only [bow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
      pt, PiLp.toLp_apply] <;>
    by_cases ht : t = 0 <;> by_cases hu : (t : ℕ) = 1 <;>
    norm_num [lengths, ht, hu] <;>
    field_simp [ne_of_gt hs, ne_of_gt hh, ne_of_gt hq] <;> ring

private theorem rect_uncrossed (h : ℝ) (hh : 0 < h) : ¬ crosses (rectangle h) := by
  rintro ⟨p, ⟨a,b,_,_,hab,e⟩, ⟨c,d,_,_,hcd,f⟩⟩
  have e' := congrArg (fun z : E 1 => z 1) e
  have f' := congrArg (fun z : E 1 => z 1) f
  simp [rectangle, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e' f'
  nlinarith

private theorem bow_crossed (m : ℕ) (s h k : ℝ) : crosses (k • bow m s h) := by
  refine ⟨0, ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
  apply PiLp.ext <;> intro t <;>
  by_cases ht : (t : ℕ) = 0 <;> by_cases hu : (t : ℕ) = 1 <;>
  simp [bow, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht, hu] <;> split <;> ring

private theorem bow_injective (m : ℕ) (s h q k : ℝ)
    (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hk : 0 < k) (hq' : q = radius s h) :
    Function.Injective (k • bow m s h) := by
  intro i j e
  have z := (dist_eq_zero.mpr e : dist ((k • bow m s h) i) ((k • bow m s h) j) = 0)
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg hk.le,
    bow_dist m s h hs hh, ← hq'] at z
  have zz := (mul_eq_zero.mp z).resolve_left hk.ne'
  fin_cases i <;> fin_cases j <;> simp [lengths, hs.ne', hh.ne', hq.ne'] at zz ⊢

end
end OMA.P_mo_73432

open OMA.P_mo_73432

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_73432.main := by
  intro ε hε
  let h := ε / 2
  have hh : 0 < h := by dsimp [h]; linarith
  let s := radius 1 h
  let q := radius s h
  have ss : s^2 = 1 + h^2 := by
    simpa [s, radius] using Real.sq_sqrt (by positivity : 0 ≤ (1:ℝ)^2 + h^2)
  have qq : q^2 = s^2 + h^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs : 1 ≤ s := by nlinarith
  have hq : 1 < q := by nlinarith
  have hsU : s ≤ 1+h := by nlinarith
  have hqU : q ≤ 1+2*h := by nlinarith
  let k : ℝ := (1+1/q)/2
  have kq : k*q = (q+1)/2 := by dsimp [k]; field_simp [ne_of_gt (by linarith : 0 < q)] <;> ring
  have hk : 0 < k := by dsimp [k]; positivity
  have hkU : k < 1 := by nlinarith [mul_pos (sub_pos.mpr hq) (sub_pos.mpr (show (0:ℝ) < 1/2 by norm_num)), mul_pos (show 0 < q by linarith) (show 0 < k by exact hk)]
  have hkL : 1-h ≤ k := by nlinarith [mul_nonneg (show 0 ≤ 1-k by linarith) (show 0 ≤ q-1 by linarith)]
  have A : |k*q-1| ≤ ε*1 := by rw [abs_le]; dsimp [h] at hqU; constructor <;> linarith
  have B : |k*s-s| ≤ ε*s := by
    rw [abs_le]
    have := mul_nonneg (show 0 ≤ k - (1-h) by linarith) hs0
    have := mul_nonneg (show 0 ≤ 1-k by linarith) hs0
    have := mul_nonneg (show 0 ≤ ε-h by dsimp [h]; linarith) hs0
    constructor <;> nlinarith
  have C : |k*h-h| ≤ ε*h := by
    rw [abs_le]
    have := mul_nonneg (show 0 ≤ k - (1-h) by linarith) hh.le
    have := mul_nonneg (show 0 ≤ 1-k by linarith) hh.le
    have := mul_nonneg (show 0 ≤ ε-h by dsimp [h]; linarith) hh.le
    constructor <;> nlinarith
  refine ⟨h, hh, rect_uncrossed h hh, ?_⟩
  intro m
  let Z := bow m s h
  have hu := bow_update m h hh s (by linarith) rfl q (by linarith) rfl
  refine ⟨Z, k • Z, ?_, bow_injective m s h q k (by linarith) hh (by linarith) hk rfl,
    ?_, hu, (update_scale _ _ k hk).trans hu, bow_crossed m s h k, ?_⟩
  · simpa [Z] using bow_injective m s h q 1 (by linarith) hh (by linarith) one_pos rfl
  · intro e
    have f := congrArg (fun P : Cloud m => P 0 0) e
    simp [Z, bow, pt, PiLp.smul_apply, smul_eq_mul] at f
    nlinarith [mul_pos (show 0 < 1-k by linarith) (show 0 < s by linarith)]
  · intro i j
    rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg hk.le, rect_dist h hh,
      bow_dist m s h (by linarith) hh]
    change |k * (2 * lengths q s h i j) - 2 * lengths 1 s h i j| ≤ ε * (2 * lengths 1 s h i j)
    rw [show k*(2*lengths q s h i j)-2*lengths 1 s h i j =
        2*(k*lengths q s h i j-lengths 1 s h i j) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    fin_cases i <;> fin_cases j <;> norm_num [lengths] at * <;> linarith
