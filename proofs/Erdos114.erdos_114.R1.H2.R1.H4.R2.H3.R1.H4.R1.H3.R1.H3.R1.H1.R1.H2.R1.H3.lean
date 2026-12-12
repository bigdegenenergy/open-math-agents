import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

noncomputable section
namespace EHP
open Polynomial Complex Finset Metric Set
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree  ≤  p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree  ≤  p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree  ≤  1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree  ≤  p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree  ≤  j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0  ≤  z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

namespace EHP.Certificates



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_nonneg (N d : ℕ) : 0  ≤  stripSineLower N d :=
  (by positivity : 0  ≤  2*((d:ℚ)/N)).trans (le_max_left ..)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_margin {x t : ℝ} (ht : 0  ≤  t)
    (hlo : Real.pi*t  ≤  x) (hhi : x  ≤  Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6)  ≤  |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t  ≤  y := le_min hlo (by linarith)
  have hy0 : 0  ≤  y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y  ≤  Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0  ≤  2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t  ≤  y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d  ≤  stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ))  ≤  θ)
    (hhi : θ  ≤  (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ)  ≤  |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width  ≤  N := by omega
  have hlowNat : N*(start/N)+d  ≤  start := by omega
  have hhighNat : start+width+d  ≤  N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ)  ≤  start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ)  ≤  (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a  ≤  θ at hlo
  change θ  ≤  (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N then
    1+(2*Q*stripAngleMargin N start width)/N else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start%N+width ≤ N) (t : ℝ)
    (hl : start*(Real.pi/N) ≤ t) (hr : t ≤ (start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N)%2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k ≤ start := by dsimp only [k]; omega
  have hhi : start+width ≤ N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ) ≤ (start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ) ≤ ((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a ≤ t at hl
  change t ≤ ((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi ≤ Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width  ≤  Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start%N) (N-start%N-width)
    have h₂ := min_le_right (start%N) (N-start%N-width)
    have hmin : 2*stripAngleMargin N start width ≤ N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width ≤ Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _ ≤ _ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P) ≤ t) (hr : t ≤ (i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N) ≤ v) (vr : v ≤ (start+width:ℕ)*(Real.pi/N))
    (hX : 0 ≤ X) (hx : X ≤ |Real.sin t|) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v)))  ≤ 
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N)  ≤  stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ)  ≤  (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N)  ≤  |Real.sin v| := lr.trans nonnegSin
    have jj : J*N ≤ 2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q  ≤  2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N ≤ 2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N)%2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q)  ≤  2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,if_pos ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,if_false,Nat.add_sub_cancel_left] 
    change -(2*Real.sin t*(B*(b*Real.sin v)))  ≤  -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _  ≤  _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,if_neg ok,stripSignedUpper,if_pos rfl]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))|  ≤  2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have ht : |Real.sin t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _  ≤  2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod

end EHP.Certificates


noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1  ≤  q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree) :
    q.coeff (q.natDegree-1)^2  ≤  (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _  ≤  q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (hzero : q.coeff 0  ≠  0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i  ≠  0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i  ≠  0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ) ^ 2  ≤ 
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2  ≤  q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2  ≤  g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP

noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0  ≤  (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0|  ≤  A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0)  ≤  B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D  ≤  |q.coeff 0|)
    (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) (hT : 0  ≤  T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff  ≤  T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0  ≤  (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2  ≤ 
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP

noncomputable section

open Polynomial

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D A B : ℝ} (hX : 0  ≤  X) (hl : X  ≤  |q.leadingCoeff|) (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2*|q.coeff 2|  ≤  B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0  ≤  v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
         ≤  (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _  ≤  _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0))  ≤  2*|q.coeff 2| := by
    calc
      _  ≤  s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v  ≤  A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)  ≤ 
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP

noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_forward_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.coeff 0 / q.leadingCoeff)^2  ≤ 
      ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
        2*q.coeff (q.natDegree-2)/q.leadingCoeff)^q.natDegree := by
  classical
  obtain ⟨r, _, _, hconst, hsums, _⟩ := split_real_root_moments q hs hm hzero
  have hm' : 0 < q.natDegree := by omega
  have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun e => hzero (by simp [e]))
  have hp : (∏ i, r i ^ 2) = (q.coeff 0 / q.leadingCoeff)^2 := by
    rw [hconst, mul_div_cancel_left₀ _ hlc, ← prod_pow]
    simp only [neg_sq]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => r i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using (show (0:ℝ)<q.natDegree by exact_mod_cast hm')) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hg
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) hg q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm'.ne',
    div_pow,hp,hsums] at hpow
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hm' : (0:ℝ)<q.natDegree) _)).mp hpow


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_forward_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D T : ℝ} (hX : 0<X) (hx : X ≤ |q.leadingCoeff|) (hD : 0<D)
    (hd : D ≤ |q.coeff 0|)
    (htop : |q.leadingCoeff| * ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
      2*q.coeff (q.natDegree-2)/q.leadingCoeff)  ≤  T)
    (htest : T^q.natDegree < (q.natDegree:ℝ)^q.natDegree * X^(q.natDegree-2) * D^2) :
    ¬q.Splits := by
  intro hs
  let a := |q.leadingCoeff|
  let v := (q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
    2*q.coeff (q.natDegree-2)/q.leadingCoeff
  have ha : 0<a := hX.trans_le hx
  have hz := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r,_,_,_,hr,_⟩ := split_real_root_moments q hs hm hz
  have hv : 0 ≤ v := by dsimp only [v]; rw [←hr]; positivity
  have he := split_real_forward_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at he
  have hqa : q.leadingCoeff^2=a^2 := (sq_abs _).symm
  have hpow : a^(q.natDegree-2)*a^2=a^q.natDegree := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hcancel : (q.coeff 0/q.leadingCoeff)^2 * a^2 = |q.coeff 0|^2 := by
    rw [div_pow,hqa,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),sq_abs]
  have hid : ((q.natDegree:ℝ)^q.natDegree*(q.coeff 0/q.leadingCoeff)^2) * a^q.natDegree =
      (q.natDegree:ℝ)^q.natDegree * a^(q.natDegree-2) * |q.coeff 0|^2 := by
    rw [←hpow,←hcancel]
    ring
  have hscl := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le q.natDegree)
  rw [hid,←mul_pow,mul_comm v a] at hscl
  have hb := hscl.trans (pow_le_pow_left₀ (mul_nonneg ha.le hv) htop _)
  have hlow : (q.natDegree:ℝ)^q.natDegree*X^(q.natDegree-2)*D^2  ≤ 
      (q.natDegree:ℝ)^q.natDegree*a^(q.natDegree-2)*|q.coeff 0|^2 := by gcongr
  exact (not_lt_of_ge (hlow.trans hb)) htest

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_top (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := realHasseSlice p d u h
    let E := u^(m+d)
    let G := rotatedHasseSlice p d u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedHasseSlice p d u
  have hmd : 1 ≤ m := by omega
  have hmₙ : p.coeff (m+d)=1 := hd ▸ hp.coeff_natDegree
  have hc₁ : p.coeff (m-1+d)=0 := by
    rw [show m-1+d=p.natDegree-1 by omega]
    exact hc
  have htop : G.coeff m=u^(m+d) := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hd,hmₙ,div_self (by exact_mod_cast (Nat.choose_pos (by omega : d ≤ m+d)).ne')]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hc₁]
    ring
  have top := realHasseSlice_coeff_sum p d u h m 0 (by omega)
  have sub := realHasseSlice_coeff_sum p d u h (m-1) 1 (by omega)
  have third := realHasseSlice_coeff_sum p d u h (m-2) 2 (by omega)
  change (realHasseSlice p d u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hmd]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,G]
    ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_natDegree_of_im_ne_zero (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) : (realHasseSlice p d u h).natDegree=m := by
  have ht := (realHasseSlice_top p hp hm hd hc u h).1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero (ht ▸ ha))
  intro j hj
  rw [realHasseSlice_coeff_sum p d u h j 0 (by omega)]
  simp only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d),mul_zero,
    zero_mul,Complex.zero_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_moment (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := realHasseSlice p d u h
    let a := (u^(m+d)).im
    q.coeff (m-1)^2-2*a*q.coeff (m-2) =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨_,hb,he⟩ := realHasseSlice_top p hp hm hd hc u h
  dsimp only at hb he ⊢
  have hunit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at hunit
  rw [hb,he,mul_pow,mul_pow,←hunit]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_centered_moment_nonneg_of_hasse_splits (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) (hs : (realHasseSlice p d u h).Splits) :
    0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨ha',hb,_⟩ := realHasseSlice_top p hp hm hd hc u h
  have moment := realHasseSlice_moment p hp hm hd hc u hu h
  have deg := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have hv := split_real_centered_sum_nonneg _ hs (by omega)
  dsimp only at ha' hb moment
  rw [deg,leadingCoeff,deg,ha',moment,hb] at hv
  have unit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at unit
  rw [mul_pow,mul_pow,←unit] at hv
  have hp₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (mul_nonneg_iff_of_pos_left hp₀).mp
  linarith only [hv]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_signed_product (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h X D T : ℝ) (hx : 0<X) (hXa : X ≤ |(u^(m+d)).im|) (hD : 0<D)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hT : (m:ℝ)*h^2*((m:ℝ)-(u^(m+d)).im^2)-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im  ≤  T)
    (test : T^m < (m:ℝ)^m * X^(2*m-2) * D^2) : ¬(realHasseSlice p d u h).Splits := by
  intro hs
  let q := realHasseSlice p d u h
  let a := (u^(m+d)).im
  have ha : a ≠ 0 := abs_pos.mp (hx.trans_le hXa)
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  let V := (q.coeff (m-1)/a)^2 - 2*q.coeff (m-2)/a
  have hV : 0 ≤ V := by
    obtain ⟨r,_,_,_,hsum,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have hpos : 0 ≤ (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
        2*q.coeff (q.natDegree-2)/q.leadingCoeff := hsum ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [deg,top,V] using hpos
  have hVT : a^2*V ≤ T := by
    calc a^2*V = q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp [V]; field_simp [ha]
         _  ≤  T := (realHasseSlice_moment p hp hm hd hc u hu h).le.trans hT
  have hprod := split_real_forward_product_bound q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
  rw [deg,top] at hprod
  change (m:ℝ)^m*(q.coeff 0/a)^2  ≤  V^m at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod (pow_nonneg (sq_nonneg a) m)
  have hexp : 2*m=2*m-2+2 := by omega
  have heq : (a^2)^m*((m:ℝ)^m*(q.coeff 0/a)^2) =
      (m:ℝ)^m * |a|^(2*m-2) * |q.coeff 0|^2 := by
    rw [←pow_mul,←pow_abs_two_mul (n:=m) a]
    conv_lhs => rw [hexp,pow_add]
    rw [sq_abs,sq_abs,div_pow]
    field_simp [ha]
  have hlow : (m:ℝ)^m*X^(2*m-2)*D^2  ≤  (m:ℝ)^m*|a|^(2*m-2)*|q.coeff 0|^2 := by gcongr
  rw [heq,←mul_pow] at hscaled
  exact (not_lt_of_ge (hlow.trans (hscaled.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg a) hV) hVT m)))) test

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenSliceTail {K : Type*} [CommSemiring K] (m : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ i ∈ range m, if Even (i+1) then B (i+1)*H^(i+1) else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem even_average (m : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    ((∑ j ∈ range (m+1), a j*t^j)+(∑ j ∈ range (m+1), a j*(-t)^j))/2-a 0 =
      ∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0 := by
  have split : (∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0) =
      ((∑ j ∈ range m, a (j+1)*t^(j+1))+(∑ j ∈ range m, a (j+1)*(-t)^(j+1)))/2 := by
    rw [←sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : Even (j+1)
    · rw [if_pos h,h.neg_pow]
      ring
    · rw [if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  rw [split,sum_range_succ',sum_range_succ' (f:=fun j => a j*(-t)^j)]
  simp only [pow_zero,mul_one]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem realHasseSlice_constant_sum (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h : ℝ) :
    (realHasseSlice p d u h).coeff 0 =
      (∑ j ∈ range (m+1), (rotatedHasseSlice p d u).coeff j*((h:ℂ)*I)^j).im := by
  simpa only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    realHasseSlice_coeff_sum p d u h 0 m (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_constant_im (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    ((rotatedHasseSlice p d u).coeff 0).im = (p.coeff d*u^d).im/(p.natDegree.choose d:ℝ) := by
  rw [rotatedHasseSlice_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_div,mul_assoc,
    ←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree < k) (hj : j < k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖ ≤ H) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < k → ‖P.coeff t‖ ≤ B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖  ≤ 
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree  <  b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d) (u : ℂ)
    (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im| / (p.natDegree.choose d:ℝ) -
      (∑ j ∈ range m, B (j+1)*H^(j+1))  ≤  |(realHasseSlice p d u h).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have hbound := hasse_eval_tail_bound G (m+1) 0 (by
    have e := natDegree_hasseDeriv_le (p.comp (C u*X)) d
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt e
    have hrot : (p.comp (C u*X)).natDegree  ≤  p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
    omega) (by omega) H t ht B (fun j hj hj' => hB j hj (by omega))
  simp only [hasseDeriv_zero,LinearMap.id_apply,Nat.add_one_sub_one,Nat.sub_zero,
    Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hbound
  have hn := (abs_im_le_norm _).trans hbound
  rw [Complex.sub_im] at hn
  have hs : (realHasseSlice p d u h).coeff 0=(G.eval t).im := by
    rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff_zero]
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [hs,←hgabs]
  have hab := abs_sub_abs_le_abs_sub (G.coeff 0).im (G.eval t).im
  rw [abs_sub_comm] at hab
  linarith only [hab,hn]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_opposite_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im|/(p.natDegree.choose d:ℝ)-evenSliceTail m B H  ≤ 
      max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  let A := ∑ j ∈ range (m+1), G.coeff j*t^j
  let B' := ∑ j ∈ range (m+1), G.coeff j*(-t)^j
  have ha : (realHasseSlice p d u h).coeff 0=A.im := realHasseSlice_constant_sum p d m hd u h
  have hb : (realHasseSlice p d u (-h)).coeff 0=B'.im := by
    simpa only [B',t,G,Complex.ofReal_neg,neg_mul] using realHasseSlice_constant_sum p d m hd u (-h)
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have bound : ‖(A+B')/2-G.coeff 0‖  ≤  evenSliceTail m B H := by
    rw [show (A+B')/2-G.coeff 0=_ from even_average m G.coeff t]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    by_cases he : Even (j+1)
    · simp only [if_pos he,norm_mul,norm_pow]
      apply mul_le_mul (hB _ (by omega) (by have := mem_range.mp hj; omega))
        (pow_le_pow_left₀ (norm_nonneg t) ht _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB _ (by omega) (by have := mem_range.mp hj; omega)))
    · simp [he]
  have hdiff := (abs_im_le_norm _).trans bound
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at hdiff
  have hsum : |(A.im+B'.im)/2|  ≤  max |A.im| |B'.im| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [abs_add_le A.im B'.im,le_max_left |A.im| |B'.im|,le_max_right |A.im| |B'.im|]
  have he := abs_sub_abs_le_abs_sub (G.coeff 0).im ((A.im+B'.im)/2)
  rw [abs_sub_comm] at he
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [ha,hb,←hgabs]
  linarith only [hdiff,hsum,he]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseHeightCoefficient {K : Type*} [CommSemiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j+1), ((l+j).choose j:K)*B (l+j)*H^l

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_abs_coeff_le (p : ℂ[X]) {d m j : ℕ} (hd : p.natDegree=m+d)
    (hj : 1 ≤ j) (hm : j ≤ m) (u : ℂ) {h H : ℝ} (hh : |h| ≤ H) (B : ℕ→ℝ)
    (hB : ∀ k, 0<k → k ≤ m → ‖(rotatedHasseSlice p d u).coeff k‖ ≤ B k) :
    |(realHasseSlice p d u h).coeff j|  ≤  hasseHeightCoefficient m j B H := by
  rw [realHasseSlice_coeff_sum p d u h j (m-j) (by omega)]
  refine (abs_im_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum ?_))
  intro l hl
  have hk : l+j ≤ m := by have := mem_range.mp hl; omega
  simp only [norm_mul,norm_natCast,norm_pow,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (by omega) hk) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg h) hh l) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB _ (by omega) hk)))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedHasseStripTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (H X A D W Z : K) : Prop :=
  let T := (m:K)*H^2*((m:K)-X^2)+A
  0<X ∧ ((m:K)*((m:K)-1)*H^2+A<0 ∨ (0<D ∧
    ((W^2/D+Z)^m<(m:K)^m*X^2*D^(m-2) ∨
     T^m<(m:K)^m*X^(2*m-2)*D^2 ∨
     (T/X^2)*(W^2+D*Z)<(m:K)^2*D^2)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signedHasseStripTest_cast (m : ℕ) (H X A D W Z : ℚ)
    (ht : signedHasseStripTest m H X A D W Z) :
    signedHasseStripTest m (H:ℝ) X A D W Z := by
  unfold signedHasseStripTest at ht ⊢
  dsimp only at ht ⊢
  exact_mod_cast ht


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_strip_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    {h H X A D W Z : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  A)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hW : |(realHasseSlice p d u h).coeff 1| ≤ W)
    (hZ : 2*|(realHasseSlice p d u h).coeff 2| ≤ Z)
    (test : signedHasseStripTest m H X A D W Z) : ¬(realHasseSlice p d u h).Splits := by
  let a := (u^(m+d)).im
  let b := ((rotatedHasseSlice p d u).coeff (m-2)).im
  let q := realHasseSlice p d u h
  let T := (m:ℝ)*H^2*((m:ℝ)-X^2)+A
  obtain ⟨hx,criteria⟩ := test
  change (m:ℝ)*((m:ℝ)-1)*H^2+A<0 ∨ 0<D ∧
    ((W^2/D+Z)^m<(m:ℝ)^m*X^2*D^(m-2) ∨ T^m<(m:ℝ)^m*X^(2*m-2)*D^2 ∨
     T/X^2*(W^2+D*Z)<(m:ℝ)^2*D^2) at criteria
  have hapos : 0 < |a| := hx.trans_le hX
  have ha := abs_pos.mp hapos
  have hh₂ : h^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA' : -(2*a*b) ≤ A := hA
  rcases criteria with center|⟨hD,tests⟩
  · intro hs
    have v := signed_centered_moment_nonneg_of_hasse_splits p hp hm hd hc u hu h ha hs
    change 0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*a*b at v
    have hh' := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm₁))
    linarith only [v,hA',hh',center]
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  have xa : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have aunit : |a| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have a₂ : a^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) aunit 2
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (Nat.cast_nonneg m))
    (sub_le_sub_left xa (m:ℝ)) (sub_nonneg.mpr (a₂.trans hm₁))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg H))
  have hT : (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*b  ≤  T := by
    dsimp only [T]; linarith only [prod,hA']
  rcases tests with hr|hf|hM
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le (top ▸ hX) hD hDq hW hZ
    simpa only [deg] using hr
  · exact nonsplit_hasse_of_signed_product p hp hm hd hc u hu h X D T hx hX hD hDq hT hf
  · intro hs
    let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
    obtain ⟨r,_,_,_,hv,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have vnonneg : 0 ≤ V := by
      have hn : 0  ≤  (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
          2*q.coeff (q.natDegree-2)/q.leadingCoeff := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [deg,top,V] using hn
    have raw := realHasseSlice_moment p hp hm hd hc u hu h
    have vT : a^2*V ≤ T := by
      calc a^2*V=q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp only [V]; field_simp [ha]
           _  ≤  T := raw.le.trans hT
    have vbound : V ≤ T/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      ((mul_le_mul_of_nonneg_left xa vnonneg).trans ((mul_comm V (a^2)).le.trans vT))
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (T/X^2) hD hDq hW hZ
      (vnonneg.trans vbound) _ _ hs
    · simpa only [deg,top] using vbound
    · simpa only [deg] using hM


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_coefficient_envelope {x X X₁ b b₀ b₁ j j₀ B : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hx : X ≤ x) (hx₁ : x ≤ X₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) (hj : j₀ ≤ j) :
    -(2*B*b*x*j)  ≤  if 0 ≤ j₀ then -(2*B*b₀*X*j₀) else -(2*B*b₁*X₁*j₀) := by
  have hb' : 0 ≤ b := hb₀.trans hb
  have hx' : 0 ≤ x := hX.trans hx
  have base := mul_le_mul_of_nonneg_left hj (mul_nonneg (mul_nonneg (by positivity) hb') hx')
  split_ifs with hz
  · have v : 2*B*b₀*X*j₀  ≤  2*B*b*x*j₀ := by gcongr
    linarith only [base,v]
  · have v := mul_le_mul_of_nonpos_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2*B)) hx₁ hx'
        (mul_nonneg (by positivity) (hb'.trans hb₁))) (le_of_not_ge hz)
    linarith only [base,v]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseRatio (K : Type*) [DivisionSemiring K] (n d k : ℕ) : K :=
  (k.choose d:K)/(n.choose d:K)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseCoeffBound {K : Type*} [DivisionSemiring K] (n d : ℕ) (cap : ℕ→K) (j : ℕ) : K :=
  hasseRatio K n d (j+d) * cap (j+d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_im (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    ((rotatedHasseSlice p d u).coeff j).im =
      hasseRatio ℝ p.natDegree d (j+d)*(p.coeff (j+d)*u^(j+d)).im := by
  rw [rotatedHasseSlice_coeff,mul_assoc]
  have scalar : ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) =
      (hasseRatio ℝ p.natDegree d (j+d):ℂ) := by simp [hasseRatio]
  rw [scalar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_norm (p : ℂ[X]) (d : ℕ) (u : ℂ) (hu : ‖u‖=1) (j : ℕ) :
    ‖(rotatedHasseSlice p d u).coeff j‖ =
      hasseRatio ℝ p.natDegree d (j+d)*‖p.coeff (j+d)‖ := by
  simp [rotatedHasseSlice_coeff,hasseRatio,norm_mul,norm_div,norm_pow,hu]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseStripConstant {K : Type*} [Field K] (m n d : ℕ) (B : ℕ→K) (H S : K) (pair : Bool) : K :=
  S/(n.choose d:K) - if pair then evenSliceTail m B H else ∑ j ∈ range m, B (j+1)*H^(j+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseGridTest {K : Type*} [Field K] [LinearOrder K] (m d : ℕ) (cap : ℕ→K)
    (H X S A : K) (pair : Bool) : Prop :=
  let B := hasseCoeffBound (m+d) d cap
  signedHasseStripTest m H X A (hasseStripConstant m (m+d) d B H S pair)
    (hasseHeightCoefficient m 1 B H) (2*hasseHeightCoefficient m 2 B H)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasseGridTest_cast (m d : ℕ) (cap : ℕ→ℚ) (H X S A : ℚ) (pair : Bool)
    (ht : hasseGridTest m d cap H X S A pair) :
    hasseGridTest m d (fun j => (cap j:ℝ)) (H:ℝ) X S A pair := by
  let B := hasseCoeffBound (m+d) d cap
  have hB : hasseCoeffBound (m+d) d (fun j => (cap j:ℝ)) = fun j => (B j:ℝ) := by
    funext j
    simp [B,hasseCoeffBound,hasseRatio]
  have hcoef (j : ℕ) : hasseHeightCoefficient m j (fun k => (B k:ℝ)) (H:ℝ) =
      (hasseHeightCoefficient m j B H:ℚ) := by
    simp [hasseHeightCoefficient,Rat.cast_sum]
  have hconst : hasseStripConstant m (m+d) d (fun k => (B k:ℝ)) H S pair =
      (hasseStripConstant m (m+d) d B H S pair:ℚ) := by
    cases pair <;> simp [hasseStripConstant,evenSliceTail,Rat.cast_sum,apply_ite]
  unfold hasseGridTest
  dsimp only
  rw [hB,hcoef,hcoef,hconst]
  have ht' := signedHasseStripTest_cast m _ _ _ _ _ _ ht
  push_cast only [Rat.cast_mul,Rat.cast_ofNat] at ht'
  exact ht'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_grid_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (cap : ℕ→ℝ)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ cap j)
    {h H X S A : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|) (hS : S ≤ |(p.coeff d*u^d).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ A)
    (pair : Bool) (test : hasseGridTest m d cap H X S A pair) :
    if pair then (¬(realHasseSlice p d u h).Splits ∨ ¬(realHasseSlice p d u (-h)).Splits)
    else ¬(realHasseSlice p d u h).Splits := by
  let B := hasseCoeffBound (m+d) d cap
  have bounds (j : ℕ) (hj : 0<j) (hjm : j ≤ m) : ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j := by
    rw [rotatedHasseSlice_coeff_norm p d u hu j,hd]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by unfold hasseRatio; positivity)
  let D := hasseStripConstant m (m+d) d B H S pair
  have bad (t : ℝ) (ht : |t| ≤ H) (hD : D ≤ |(realHasseSlice p d u t).coeff 0|) :
      ¬(realHasseSlice p d u t).Splits :=
    nonsplit_hasse_of_strip_test p hp hm hd hc u hu ht hX hA hD
      (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 1) (by omega) u ht B bounds)
      (mul_le_mul_of_nonneg_left (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 2) hm u ht B bounds)
        (by norm_num : (0:ℝ) ≤ 2)) test
  have hdiv := div_le_div_of_nonneg_right hS (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ _)
  cases pair with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply bad h hh
    have e := hasse_constant_lower p d m hd u h H hh B bounds
    exact (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
  | true =>
    simp only [if_true]
    have e := hasse_opposite_constant_lower p d m hd u h H hh B bounds
    have choice : D  ≤  max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| :=
      (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
    rcases le_max_iff.mp choice with yes|yes
    · left; exact bad h hh yes
    · right; exact bad (-h) (by simpa only [abs_neg] using hh) yes

end EHP

open Finset
namespace EHP.Certificates

structure PairedStripGrid where
  
  sectors : ℕ
  
  step : ℕ
  levels : ℕ
  den : ℕ

namespace PairedStripGrid

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def period (g : PairedStripGrid) := g.step*g.sectors
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def count (g : PairedStripGrid) (n : ℕ) := n*g.period

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def bins (g : PairedStripGrid) (n d i f k : ℕ) : ℕ × ℕ × ℕ :=
  let N := g.count n
  (stripAngleMargin g.period i 1,
   stripAngleMargin N (d*i+g.step*k) (d+g.step)/g.step,
   stripSignedBin N g.period g.levels i ((n-2)*i+g.step*f) (n-2+g.step))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def cellTest (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Prop :=
  let n := m+d
  let X := stripSineLower g.period x
  let S := v*stripSineLower (g.count n) (g.step*y)
  let A := stripSignedUpper g.levels j (hasseRatio ℚ n d (n-2)) b₀ (cap (n-2)) X
  hasseGridTest m d cap ((h:ℚ)/g.den) X S A pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j h : ℕ) (pair : Bool) : Decidable (g.cellTest m d cap v b₀ x y j h pair) := by
  unfold cellTest hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def validPair (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Prop :=
  height.1  ≤  height.2 ∧ (0<height.1 → g.cellTest m d cap v b₀ x y j height.1 false) ∧
    (0<height.2 → g.cellTest m d cap v b₀ x y j height.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : PairedStripGrid) (m d : ℕ) (cap : ℕ→ℚ) (v b₀ : ℚ)
    (x y j : ℕ) (height : ℕ×ℕ) : Decidable (g.validPair m d cap v b₀ x y j height) := by
  unfold validPair; infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def heightAt (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ)
    (f k i : ℕ) : ℕ×ℕ :=
  let b := g.bins n d i f k
  height b.1 b.2.1 b.2.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def area (g : PairedStripGrid) (n d : ℕ) (height : ℕ→ℕ→ℕ→ℕ×ℕ) (f k : ℕ) : ℕ :=
  ∑ i ∈ range (g.count n), let h := g.heightAt n d height f k i; h.1+h.2

end PairedStripGrid
end EHP.Certificates

open Finset
namespace EHP.Certificates


structure PairedHeightTable where
  xCount : ℕ
  yCount : ℕ
  base : ℕ
  row : ℕ → ℕ → Array ℕ

namespace PairedHeightTable

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def heights (t : PairedHeightTable) (x y j : ℕ) : ℕ × ℕ :=
  if x < t.xCount ∧ y < t.yCount then
    let entry := ((t.row x (if j = 0 then 0 else 1))[y]?).getD 0
    (entry / t.base, entry % t.base)
  else (0, 0)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem valid_of_cells (t : PairedHeightTable) (g : PairedStripGrid)
    (m d : ℕ) (cap : ℕ → ℚ) (v : ℚ)
    (cells : ∀ x : Fin t.xCount, ∀ j : Fin 2, ∀ y : Fin t.yCount,
      g.validPair m d cap v 0 x.val y.val j.val (t.heights x.val y.val j.val)) :
    ∀ x y j : ℕ, g.validPair m d cap v 0 x y j (t.heights x y j) := by
  intro x y j
  by_cases hx : x < t.xCount
  · by_cases hy : y < t.yCount
    · cases j with
      | zero => exact cells ⟨x, hx⟩ 0 ⟨y, hy⟩
      | succ j =>
        have h := cells ⟨x, hx⟩ 1 ⟨y, hy⟩
        change g.validPair m d cap v 0 x y 1 (t.heights x y 1) at h
        simpa only [heights, Nat.succ_ne_zero, one_ne_zero, if_false,
          PairedStripGrid.validPair, PairedStripGrid.cellTest, stripSignedUpper,
          mul_zero, zero_mul, zero_div, neg_zero] using h
    · simp [heights, hy, PairedStripGrid.validPair]
  · simp [heights, hx, PairedStripGrid.validPair]

end PairedHeightTable

namespace PairedStripGrid


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def heightSum (weight : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => heightSum weight j + weight j

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem heightSum_eq (weight : ℕ → ℕ) (n : ℕ) :
    heightSum weight n = ∑ i ∈ range n, weight i := by
  induction n with
  | zero => simp [heightSum]
  | succ n ih => simp [heightSum, sum_range_succ, ih]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def areaSum (g : PairedStripGrid) (n d : ℕ) (height : ℕ → ℕ → ℕ → ℕ × ℕ)
    (f k : ℕ) : ℕ :=
  heightSum (fun i => let h := g.heightAt n d height f k i; h.1+h.2) (g.count n)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem areaSum_eq (g : PairedStripGrid) (n d : ℕ) (height : ℕ → ℕ → ℕ → ℕ × ℕ)
    (f k : ℕ) : g.areaSum n d height f k = g.area n d height f k := by
  exact heightSum_eq _ _

end PairedStripGrid
end EHP.Certificates

namespace EHP
open Polynomial Complex Set Finset
open EHP.Certificates
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_cell_bounds {a θ β : ℝ} {i s j k : ℕ}
    (hθ : θ∈Set.Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hβ : β∈Set.Icc ((j:ℝ)*(s*a)) ((j+1:ℕ)*(s*a))) :
    (k:ℝ)*θ+β ∈ Set.Icc (((k*i+s*j:ℕ):ℝ)*a)
      (((k*i+s*j+(k+s):ℕ):ℝ)*a) := by
  have lo := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hβ.1
  have hi := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hβ.2
  constructor
  · convert lo using 1 <;> push_cast <;> ring
  · convert hi using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem stripSignedUpper_cast (Q j : ℕ) (B lo hi X : ℚ) :
    ((stripSignedUpper Q j B lo hi X:ℚ):ℝ)=stripSignedUpper Q j (B:ℝ) lo hi X := by
  unfold stripSignedUpper
  split_ifs <;> push_cast <;> rfl

set_option maxHeartbeats 1200000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem bad_on_paired_strip_cell (g : PairedStripGrid) (hs : 0<g.step)
    (hg : 0<g.sectors) (hQ : 0<g.levels)
    (p : ℂ[X]) (hp : p.Monic) {m d : ℕ} (hm : 3 ≤ m) (hd : p.natDegree=m+d)
    (hc : IsCentered p) (cap : ℕ→ℚ) (v lo : ℚ) (hv : 0 ≤ v) (hlo : 0 ≤ lo)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ (cap j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (hsmall : (lo:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (hφ : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (hγ : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (i f k : ℕ) (a : ℝ) (ha : a=Real.pi/(g.count (m+d):ℝ))
    (hθ : θ∈Set.Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hf : φ∈Set.Icc ((f:ℝ)*(g.step*a)) ((f+1:ℕ)*(g.step*a)))
    (hk : γ∈Set.Icc ((k:ℝ)*(g.step*a)) ((k+1:ℕ)*(g.step*a)))
    (t : ℕ) (pair : Bool)
    (test : let b := g.bins (m+d) d i f k
            g.cellTest m d cap v lo b.1 b.2.1 b.2.2 t pair)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.den) :
    if pair then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let N := g.count n
  let P := g.period
  let u := exp ((θ:ℂ)*I)
  let x := stripAngleMargin P i 1
  let y := stripAngleMargin N (d*i+g.step*k) (d+g.step)/g.step
  let j := stripSignedBin N P g.levels i ((n-2)*i+g.step*f) (n-2+g.step)
  let X := stripSineLower P x
  let Y := stripSineLower N (g.step*y)
  let B := hasseRatio ℚ n d (n-2)
  let A := stripSignedUpper g.levels j B lo (cap (n-2)) X
  have hP : 0<P := Nat.mul_pos hs hg
  have hn : 0<n := by dsimp only [n]; omega
  have hN : 0<N := Nat.mul_pos hn hP
  have scale : (n:ℝ)*a=Real.pi/P := by
    rw [ha]
    change (n:ℝ)*(Real.pi/((n*P:ℕ):ℝ))=Real.pi/P
    rw [Nat.cast_mul]
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne',show (P:ℝ) ≠ 0 by exact_mod_cast hP.ne']
  have tbox : (n:ℝ)*θ ∈ Set.Icc ((i:ℝ)*(Real.pi/P)) ((i+1:ℕ)*(Real.pi/P)) := by
    rw [←scale]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg n)],
      by linarith only [mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg n)]⟩
  have topbox := phase_cell_bounds (k:=n-2) hθ hf
  have dbox := phase_cell_bounds (k:=d) hθ hk
  rw [ha] at topbox dbox
  have projection : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (X:ℝ) ≤ |(u^n).im| := projection ▸ stripSineLower_le (start:=i) (width:=1)
    hP le_rfl _ tbox.1 tbox.2
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| :=
    stripSineLower_le (N:=N) (start:=d*i+g.step*k) (width:=d+g.step) hN
      (by dsimp only [y]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _) _ dbox.1 dbox.2
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,hγ,Rat.cast_mul]
    exact mul_le_mul hlin hy (by exact_mod_cast stripSineLower_nonneg N _) (norm_nonneg _)
  have hkdeg : m-2+d=n-2 := by dsimp only [n]; omega
  have Bcast : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,hkdeg,hd,Bcast]
    rw [show (p.coeff (n-2)*u^(n-2)).im=_ from coefficient_phase_projection _ (n-2) θ φ hφ]
  have htop : ‖p.coeff (n-2)‖ ≤ (cap (n-2):ℝ) := hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hA : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  (A:ℝ) := by
    rw [subcoeff,projection,show (A:ℝ)=_ from stripSignedUpper_cast g.levels j B lo (cap (n-2)) X]
    refine stripSignedUpper_sound hN hP hQ _ _ _ _ _ _ _ tbox.1 tbox.2 topbox.1 topbox.2
      (by exact_mod_cast stripSineLower_nonneg P x) (projection ▸ hx) ?_ (by exact_mod_cast hlo) hsmall htop
    dsimp only [B,hasseRatio]
    positivity
  have ok := hasseGridTest_cast m d cap ((t:ℚ)/g.den) X (v*Y) A pair test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _
    hcap hh hx hS hA pair ok


end EHP

namespace EHP.Certificates.PairedFirstDerivative




set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def grid7 : PairedStripGrid := ⟨12, 2, 1, 256⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def box7 : ℕ → ℚ
  | 1 => 23/32
  | 2 => 159/500
  | 3 => 27/100
  | 4 => 33/50
  | 5 => 1/2
  | 7 => 1
  | _ => 0


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_0_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_0_1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_1_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 258, 772, 1286, 1543, 1801, 2314, 2572, 2829, 3086, 3343, 3600, 3857, 3858, 4114, 4371, 4372, 4628, 4629, 4885, 4886, 4886, 5142, 5142, 5143, 5143, 5143, 5400]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_1_1 : Array ℕ := #[0, 1543, 1800, 2056, 2057, 2313, 2313, 2313, 2314, 2570, 2570, 2570, 2570, 2571, 2827, 2827, 2827, 2827, 2827, 2827, 2827, 2828, 2829, 3086, 3343, 3600, 3857, 3858, 4114, 4371, 4372, 4628, 4629, 4885, 4886, 4886, 5142, 5142, 5143, 5143, 5143, 5400]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_2_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 514, 1029, 1543, 2058, 2316, 2829, 3087, 3601, 3858, 4116, 4629, 4886, 5143, 5400, 5401, 5658, 5915, 6171, 6172, 6429, 6429, 6686, 6686, 6686, 6942, 6943, 6943, 6943, 6943, 7200]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_2_1 : Array ℕ := #[0, 2060, 3086, 3343, 3600, 3856, 4113, 4113, 4370, 4370, 4626, 4627, 4627, 4883, 4883, 4884, 4884, 4884, 5140, 5140, 5140, 5141, 5141, 5142, 5143, 5400, 5401, 5658, 5915, 6171, 6172, 6429, 6429, 6686, 6686, 6686, 6942, 6943, 6943, 6943, 6943, 7200]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_3_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 515, 1287, 1801, 2316, 2830, 3344, 3858, 4116, 4629, 4887, 5144, 5401, 5659, 5916, 6173, 6430, 6687, 6943, 7200, 7201, 7457, 7458, 7714, 7715, 7715, 7971, 7971, 7972, 7972, 7972, 8229]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_3_1 : Array ℕ := #[0, 2321, 3859, 4629, 4886, 5399, 5655, 5656, 5913, 6169, 6170, 6426, 6426, 6683, 6683, 6683, 6940, 6940, 6940, 6940, 7197, 7197, 7197, 7197, 7453, 7453, 7454, 7455, 7455, 7456, 7457, 7457, 7458, 7714, 7715, 7715, 7971, 7971, 7972, 7972, 7972, 8229]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_4_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 515, 1287, 1802, 2316, 2831, 3345, 3859, 4373, 4887, 5144, 5402, 5915, 6173, 6430, 6687, 6944, 7201, 7458, 7715, 7715, 7972, 7973, 8229, 8230, 8486, 8486, 8487, 8743, 8743, 8743, 8743, 9000]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_4_1 : Array ℕ := #[0, 2325, 4376, 5402, 5916, 6429, 6942, 7198, 7455, 7456, 7712, 7969, 7969, 8226, 8226, 8483, 8483, 8739, 8740, 8740, 8996, 8996, 8997, 8997, 9253, 9253, 9253, 9253, 9254, 9510, 9510, 9510, 9510, 9510, 9510, 9510, 9511, 9511, 9511, 9511, 9511, 9768]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_5_0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 259, 1288, 2059, 2573, 3086, 3600, 3857, 4114, 4371, 4629, 4887, 5145, 5659, 5916, 6430, 6687, 6944, 7201, 7458, 7715, 7972, 8229, 8230, 8486, 8487, 8743, 8744, 9000, 9001, 9001, 9257, 9257, 9257, 9258, 9515]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_5_1 : Array ℕ := #[0, 2329, 4381, 5919, 6689, 7458, 7715, 8228, 8485, 8742, 8998, 9255, 9512, 9768, 9769, 10025, 10026, 10282, 10282, 10539, 10539, 10539, 10796, 10796, 10796, 10796, 11052, 11053, 11053, 11053, 11053, 11309, 11309, 11309, 11310, 11310, 11310, 11310, 11310, 11310, 11310, 11310]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_6_0 : Array ℕ := #[0, 0, 0, 0, 1290, 2574, 3345, 3860, 4629, 4887, 5400, 5658, 6171, 6428, 6685, 6941, 6942, 7199, 7455, 7712, 7713, 7969, 7970, 8226, 8227, 8484, 8485, 8486, 8743, 8744, 8744, 9001, 9001, 9258, 9258, 9515, 9515, 9515, 9515, 9515, 9772, 10028]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_6_1 : Array ℕ := #[0, 2332, 4640, 6179, 7205, 7975, 8744, 9257, 9514, 9771, 10284, 10541, 10541, 10798, 11055, 11311, 11312, 11568, 11568, 11825, 11825, 12081, 12082, 12082, 12338, 12339, 12339, 12595, 12595, 12595, 12596, 12596, 12852, 12852, 12852, 12852, 12852, 12852, 12852, 12852, 12852, 13109]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_7_0 : Array ℕ := #[0, 0, 519, 2063, 3348, 4375, 5145, 5659, 6173, 6687, 7200, 7457, 7714, 7971, 8228, 8485, 8742, 8998, 9255, 9256, 9512, 9769, 9769, 10025, 10026, 10026, 10283, 10283, 10283, 10539, 10540, 10540, 10796, 10796, 10796, 10797, 10797, 10797, 10797, 10797, 10797, 11054]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_7_1 : Array ℕ := #[0, 2334, 4644, 6439, 7721, 8491, 9260, 9774, 10287, 10800, 11057, 11314, 11570, 11827, 12084, 12340, 12597, 12597, 12854, 12854, 13111, 13111, 13367, 13368, 13624, 13624, 13625, 13881, 13881, 13881, 13881, 14138, 14138, 14138, 14138, 14138, 14138, 14138, 14138, 14138, 14394, 14395]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_8_0 : Array ℕ := #[0, 0, 1808, 3350, 4378, 5405, 6175, 6689, 7459, 7972, 8230, 8743, 9000, 9257, 9514, 9771, 10027, 10284, 10541, 10541, 10798, 11054, 11055, 11311, 11312, 11568, 11569, 11825, 11825, 11825, 11826, 12082, 12082, 12082, 12082, 12083, 12339, 12339, 12339, 12339, 12339, 12339]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_8_1 : Array ℕ := #[0, 2336, 4646, 6442, 7724, 9006, 9776, 10289, 10803, 11316, 11829, 12086, 12342, 12599, 12856, 13113, 13369, 13626, 13882, 13883, 14139, 14140, 14396, 14396, 14653, 14653, 14653, 14910, 14910, 14910, 15166, 15166, 15167, 15167, 15167, 15167, 15423, 15423, 15423, 15423, 15423, 15424]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_9_0 : Array ℕ := #[0, 264, 2324, 3866, 5150, 6177, 6947, 7461, 8231, 8744, 9002, 9515, 9772, 10285, 10542, 10799, 11056, 11312, 11313, 11570, 11826, 11827, 12083, 12340, 12340, 12597, 12597, 12597, 12854, 12854, 12854, 13110, 13111, 13111, 13111, 13367, 13367, 13367, 13367, 13367, 13368, 13368]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_9_1 : Array ℕ := #[0, 2338, 4648, 6444, 7983, 9009, 10035, 10804, 11318, 11831, 12344, 12601, 13114, 13371, 13627, 13884, 14141, 14397, 14398, 14654, 14911, 14911, 15168, 15168, 15424, 15425, 15425, 15681, 15682, 15682, 15938, 15938, 15938, 15939, 16195, 16195, 16195, 16195, 16195, 16195, 16195, 16451]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_10_0 : Array ℕ := #[0, 780, 2839, 4381, 5408, 6435, 7462, 7976, 8746, 9259, 9517, 10030, 10287, 10800, 11057, 11314, 11571, 11827, 12084, 12341, 12341, 12598, 12854, 12855, 13111, 13112, 13368, 13368, 13369, 13625, 13625, 13626, 13882, 13882, 13882, 13882, 13882, 13882, 13882, 14139, 14139, 14139]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_10_1 : Array ℕ := #[0, 2339, 4650, 6446, 7984, 9267, 10293, 11062, 11576, 12089, 12602, 13115, 13372, 13629, 13886, 14142, 14399, 14656, 14912, 15169, 15169, 15426, 15682, 15683, 15939, 15939, 16196, 16196, 16196, 16452, 16453, 16453, 16453, 16709, 16709, 16709, 16710, 16710, 16710, 16710, 16710, 16966]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_11_0 : Array ℕ := #[0, 782, 2840, 4382, 5666, 6693, 7463, 8233, 8747, 9516, 9774, 10287, 10544, 11057, 11314, 11571, 11828, 12085, 12341, 12598, 12599, 12855, 13112, 13112, 13369, 13369, 13625, 13626, 13882, 13882, 13883, 14139, 14139, 14139, 14140, 14140, 14396, 14396, 14396, 14396, 14396, 14396]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def row7_11_1 : Array ℕ := #[0, 2339, 4650, 6446, 7985, 9268, 10293, 11063, 11833, 12346, 12859, 13116, 13629, 13886, 14143, 14399, 14656, 14913, 15169, 15426, 15426, 15683, 15939, 15940, 16196, 16196, 16453, 16453, 16453, 16710, 16710, 16710, 16710, 16966, 16967, 16967, 16967, 16967, 16967, 16967, 16967, 17223]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def table7 : PairedHeightTable := ⟨12, 42, 256, entries⟩ where
  entries : ℕ → ℕ → Array ℕ
    | 0, 0 => row7_0_0
    | 0, 1 => row7_0_1
    | 1, 0 => row7_1_0
    | 1, 1 => row7_1_1
    | 2, 0 => row7_2_0
    | 2, 1 => row7_2_1
    | 3, 0 => row7_3_0
    | 3, 1 => row7_3_1
    | 4, 0 => row7_4_0
    | 4, 1 => row7_4_1
    | 5, 0 => row7_5_0
    | 5, 1 => row7_5_1
    | 6, 0 => row7_6_0
    | 6, 1 => row7_6_1
    | 7, 0 => row7_7_0
    | 7, 1 => row7_7_1
    | 8, 0 => row7_8_0
    | 8, 1 => row7_8_1
    | 9, 0 => row7_9_0
    | 9, 1 => row7_9_1
    | 10, 0 => row7_10_0
    | 10, 1 => row7_10_1
    | 11, 0 => row7_11_0
    | 11, 1 => row7_11_1
    | _, _ => #[]

abbrev valid7 (x y j : ℕ) := (grid7).validPair 6 1 box7 (box7 1) 0 x y j ((table7).heights x y j)

abbrev area7 (f k : ℕ) := (grid7).areaSum 7 1 (table7).heights f k

end EHP.Certificates.PairedFirstDerivative

namespace EHP.Certificates.PairedFirstDerivative




set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_0_0 : ∀ y : Fin 42, valid7 0 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_0_1 : ∀ y : Fin 42, valid7 0 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_1_0 : ∀ y : Fin 42, valid7 1 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_1_1 : ∀ y : Fin 42, valid7 1 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_2_0 : ∀ y : Fin 42, valid7 2 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_2_1 : ∀ y : Fin 42, valid7 2 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_3_0 : ∀ y : Fin 42, valid7 3 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_3_1 : ∀ y : Fin 42, valid7 3 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_4_0 : ∀ y : Fin 42, valid7 4 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_4_1 : ∀ y : Fin 42, valid7 4 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_5_0 : ∀ y : Fin 42, valid7 5 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_5_1 : ∀ y : Fin 42, valid7 5 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_6_0 : ∀ y : Fin 42, valid7 6 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_6_1 : ∀ y : Fin 42, valid7 6 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_7_0 : ∀ y : Fin 42, valid7 7 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_7_1 : ∀ y : Fin 42, valid7 7 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_8_0 : ∀ y : Fin 42, valid7 8 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_8_1 : ∀ y : Fin 42, valid7 8 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_9_0 : ∀ y : Fin 42, valid7 9 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_9_1 : ∀ y : Fin 42, valid7 9 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_10_0 : ∀ y : Fin 42, valid7 10 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_10_1 : ∀ y : Fin 42, valid7 10 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_11_0 : ∀ y : Fin 42, valid7 11 y.val 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem valid7_11_1 : ∀ y : Fin 42, valid7 11 y.val 1 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem heightsChecked7 (x y j : ℕ) : valid7 x y j := by
  apply PairedHeightTable.valid_of_cells
  change ∀ x : Fin 12, ∀ j : Fin 2, ∀ y : Fin 42, valid7 x.val y.val j.val
  rintro ⟨x,hx⟩ ⟨j,hj⟩ y
  interval_cases x <;> interval_cases j
  · exact valid7_0_0 y
  · exact valid7_0_1 y
  · exact valid7_1_0 y
  · exact valid7_1_1 y
  · exact valid7_2_0 y
  · exact valid7_2_1 y
  · exact valid7_3_0 y
  · exact valid7_3_1 y
  · exact valid7_4_0 y
  · exact valid7_4_1 y
  · exact valid7_5_0 y
  · exact valid7_5_1 y
  · exact valid7_6_0 y
  · exact valid7_6_1 y
  · exact valid7_7_0 y
  · exact valid7_7_1 y
  · exact valid7_8_0 y
  · exact valid7_8_1 y
  · exact valid7_9_0 y
  · exact valid7_9_1 y
  · exact valid7_10_0 y
  · exact valid7_10_1 y
  · exact valid7_11_0 y
  · exact valid7_11_1 y

end EHP.Certificates.PairedFirstDerivative

namespace EHP.Certificates.PairedFirstDerivative




set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from0 : ∀ j : Fin 4, 10128  ≤  area7 16 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from4 : ∀ j : Fin 4, 10128  ≤  area7 16 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from8 : ∀ j : Fin 4, 10128  ≤  area7 16 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from12 : ∀ j : Fin 4, 10128  ≤  area7 16 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from16 : ∀ j : Fin 4, 10128  ≤  area7 16 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from20 : ∀ j : Fin 4, 10128  ≤  area7 16 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from24 : ∀ j : Fin 4, 10128  ≤  area7 16 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from28 : ∀ j : Fin 4, 10128  ≤  area7 16 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from32 : ∀ j : Fin 4, 10128  ≤  area7 16 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from36 : ∀ j : Fin 4, 10128  ≤  area7 16 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from40 : ∀ j : Fin 4, 10128  ≤  area7 16 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from44 : ∀ j : Fin 4, 10128  ≤  area7 16 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from48 : ∀ j : Fin 4, 10128  ≤  area7 16 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from52 : ∀ j : Fin 4, 10128  ≤  area7 16 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from56 : ∀ j : Fin 4, 10128  ≤  area7 16 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from60 : ∀ j : Fin 4, 10128  ≤  area7 16 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from64 : ∀ j : Fin 4, 10128  ≤  area7 16 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from68 : ∀ j : Fin 4, 10128  ≤  area7 16 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from72 : ∀ j : Fin 4, 10128  ≤  area7 16 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from76 : ∀ j : Fin 4, 10128  ≤  area7 16 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_16_from80 : ∀ j : Fin 4, 10128  ≤  area7 16 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_16 : ∀ k : Fin 84, 10128  ≤  area7 16 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_16_from0 ⟨0, by decide⟩
  · exact area7_16_from0 ⟨1, by decide⟩
  · exact area7_16_from0 ⟨2, by decide⟩
  · exact area7_16_from0 ⟨3, by decide⟩
  · exact area7_16_from4 ⟨0, by decide⟩
  · exact area7_16_from4 ⟨1, by decide⟩
  · exact area7_16_from4 ⟨2, by decide⟩
  · exact area7_16_from4 ⟨3, by decide⟩
  · exact area7_16_from8 ⟨0, by decide⟩
  · exact area7_16_from8 ⟨1, by decide⟩
  · exact area7_16_from8 ⟨2, by decide⟩
  · exact area7_16_from8 ⟨3, by decide⟩
  · exact area7_16_from12 ⟨0, by decide⟩
  · exact area7_16_from12 ⟨1, by decide⟩
  · exact area7_16_from12 ⟨2, by decide⟩
  · exact area7_16_from12 ⟨3, by decide⟩
  · exact area7_16_from16 ⟨0, by decide⟩
  · exact area7_16_from16 ⟨1, by decide⟩
  · exact area7_16_from16 ⟨2, by decide⟩
  · exact area7_16_from16 ⟨3, by decide⟩
  · exact area7_16_from20 ⟨0, by decide⟩
  · exact area7_16_from20 ⟨1, by decide⟩
  · exact area7_16_from20 ⟨2, by decide⟩
  · exact area7_16_from20 ⟨3, by decide⟩
  · exact area7_16_from24 ⟨0, by decide⟩
  · exact area7_16_from24 ⟨1, by decide⟩
  · exact area7_16_from24 ⟨2, by decide⟩
  · exact area7_16_from24 ⟨3, by decide⟩
  · exact area7_16_from28 ⟨0, by decide⟩
  · exact area7_16_from28 ⟨1, by decide⟩
  · exact area7_16_from28 ⟨2, by decide⟩
  · exact area7_16_from28 ⟨3, by decide⟩
  · exact area7_16_from32 ⟨0, by decide⟩
  · exact area7_16_from32 ⟨1, by decide⟩
  · exact area7_16_from32 ⟨2, by decide⟩
  · exact area7_16_from32 ⟨3, by decide⟩
  · exact area7_16_from36 ⟨0, by decide⟩
  · exact area7_16_from36 ⟨1, by decide⟩
  · exact area7_16_from36 ⟨2, by decide⟩
  · exact area7_16_from36 ⟨3, by decide⟩
  · exact area7_16_from40 ⟨0, by decide⟩
  · exact area7_16_from40 ⟨1, by decide⟩
  · exact area7_16_from40 ⟨2, by decide⟩
  · exact area7_16_from40 ⟨3, by decide⟩
  · exact area7_16_from44 ⟨0, by decide⟩
  · exact area7_16_from44 ⟨1, by decide⟩
  · exact area7_16_from44 ⟨2, by decide⟩
  · exact area7_16_from44 ⟨3, by decide⟩
  · exact area7_16_from48 ⟨0, by decide⟩
  · exact area7_16_from48 ⟨1, by decide⟩
  · exact area7_16_from48 ⟨2, by decide⟩
  · exact area7_16_from48 ⟨3, by decide⟩
  · exact area7_16_from52 ⟨0, by decide⟩
  · exact area7_16_from52 ⟨1, by decide⟩
  · exact area7_16_from52 ⟨2, by decide⟩
  · exact area7_16_from52 ⟨3, by decide⟩
  · exact area7_16_from56 ⟨0, by decide⟩
  · exact area7_16_from56 ⟨1, by decide⟩
  · exact area7_16_from56 ⟨2, by decide⟩
  · exact area7_16_from56 ⟨3, by decide⟩
  · exact area7_16_from60 ⟨0, by decide⟩
  · exact area7_16_from60 ⟨1, by decide⟩
  · exact area7_16_from60 ⟨2, by decide⟩
  · exact area7_16_from60 ⟨3, by decide⟩
  · exact area7_16_from64 ⟨0, by decide⟩
  · exact area7_16_from64 ⟨1, by decide⟩
  · exact area7_16_from64 ⟨2, by decide⟩
  · exact area7_16_from64 ⟨3, by decide⟩
  · exact area7_16_from68 ⟨0, by decide⟩
  · exact area7_16_from68 ⟨1, by decide⟩
  · exact area7_16_from68 ⟨2, by decide⟩
  · exact area7_16_from68 ⟨3, by decide⟩
  · exact area7_16_from72 ⟨0, by decide⟩
  · exact area7_16_from72 ⟨1, by decide⟩
  · exact area7_16_from72 ⟨2, by decide⟩
  · exact area7_16_from72 ⟨3, by decide⟩
  · exact area7_16_from76 ⟨0, by decide⟩
  · exact area7_16_from76 ⟨1, by decide⟩
  · exact area7_16_from76 ⟨2, by decide⟩
  · exact area7_16_from76 ⟨3, by decide⟩
  · exact area7_16_from80 ⟨0, by decide⟩
  · exact area7_16_from80 ⟨1, by decide⟩
  · exact area7_16_from80 ⟨2, by decide⟩
  · exact area7_16_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from0 : ∀ j : Fin 4, 10128  ≤  area7 17 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from4 : ∀ j : Fin 4, 10128  ≤  area7 17 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from8 : ∀ j : Fin 4, 10128  ≤  area7 17 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from12 : ∀ j : Fin 4, 10128  ≤  area7 17 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from16 : ∀ j : Fin 4, 10128  ≤  area7 17 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from20 : ∀ j : Fin 4, 10128  ≤  area7 17 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from24 : ∀ j : Fin 4, 10128  ≤  area7 17 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from28 : ∀ j : Fin 4, 10128  ≤  area7 17 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from32 : ∀ j : Fin 4, 10128  ≤  area7 17 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from36 : ∀ j : Fin 4, 10128  ≤  area7 17 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from40 : ∀ j : Fin 4, 10128  ≤  area7 17 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from44 : ∀ j : Fin 4, 10128  ≤  area7 17 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from48 : ∀ j : Fin 4, 10128  ≤  area7 17 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from52 : ∀ j : Fin 4, 10128  ≤  area7 17 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from56 : ∀ j : Fin 4, 10128  ≤  area7 17 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from60 : ∀ j : Fin 4, 10128  ≤  area7 17 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from64 : ∀ j : Fin 4, 10128  ≤  area7 17 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from68 : ∀ j : Fin 4, 10128  ≤  area7 17 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from72 : ∀ j : Fin 4, 10128  ≤  area7 17 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from76 : ∀ j : Fin 4, 10128  ≤  area7 17 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_17_from80 : ∀ j : Fin 4, 10128  ≤  area7 17 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_17 : ∀ k : Fin 84, 10128  ≤  area7 17 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_17_from0 ⟨0, by decide⟩
  · exact area7_17_from0 ⟨1, by decide⟩
  · exact area7_17_from0 ⟨2, by decide⟩
  · exact area7_17_from0 ⟨3, by decide⟩
  · exact area7_17_from4 ⟨0, by decide⟩
  · exact area7_17_from4 ⟨1, by decide⟩
  · exact area7_17_from4 ⟨2, by decide⟩
  · exact area7_17_from4 ⟨3, by decide⟩
  · exact area7_17_from8 ⟨0, by decide⟩
  · exact area7_17_from8 ⟨1, by decide⟩
  · exact area7_17_from8 ⟨2, by decide⟩
  · exact area7_17_from8 ⟨3, by decide⟩
  · exact area7_17_from12 ⟨0, by decide⟩
  · exact area7_17_from12 ⟨1, by decide⟩
  · exact area7_17_from12 ⟨2, by decide⟩
  · exact area7_17_from12 ⟨3, by decide⟩
  · exact area7_17_from16 ⟨0, by decide⟩
  · exact area7_17_from16 ⟨1, by decide⟩
  · exact area7_17_from16 ⟨2, by decide⟩
  · exact area7_17_from16 ⟨3, by decide⟩
  · exact area7_17_from20 ⟨0, by decide⟩
  · exact area7_17_from20 ⟨1, by decide⟩
  · exact area7_17_from20 ⟨2, by decide⟩
  · exact area7_17_from20 ⟨3, by decide⟩
  · exact area7_17_from24 ⟨0, by decide⟩
  · exact area7_17_from24 ⟨1, by decide⟩
  · exact area7_17_from24 ⟨2, by decide⟩
  · exact area7_17_from24 ⟨3, by decide⟩
  · exact area7_17_from28 ⟨0, by decide⟩
  · exact area7_17_from28 ⟨1, by decide⟩
  · exact area7_17_from28 ⟨2, by decide⟩
  · exact area7_17_from28 ⟨3, by decide⟩
  · exact area7_17_from32 ⟨0, by decide⟩
  · exact area7_17_from32 ⟨1, by decide⟩
  · exact area7_17_from32 ⟨2, by decide⟩
  · exact area7_17_from32 ⟨3, by decide⟩
  · exact area7_17_from36 ⟨0, by decide⟩
  · exact area7_17_from36 ⟨1, by decide⟩
  · exact area7_17_from36 ⟨2, by decide⟩
  · exact area7_17_from36 ⟨3, by decide⟩
  · exact area7_17_from40 ⟨0, by decide⟩
  · exact area7_17_from40 ⟨1, by decide⟩
  · exact area7_17_from40 ⟨2, by decide⟩
  · exact area7_17_from40 ⟨3, by decide⟩
  · exact area7_17_from44 ⟨0, by decide⟩
  · exact area7_17_from44 ⟨1, by decide⟩
  · exact area7_17_from44 ⟨2, by decide⟩
  · exact area7_17_from44 ⟨3, by decide⟩
  · exact area7_17_from48 ⟨0, by decide⟩
  · exact area7_17_from48 ⟨1, by decide⟩
  · exact area7_17_from48 ⟨2, by decide⟩
  · exact area7_17_from48 ⟨3, by decide⟩
  · exact area7_17_from52 ⟨0, by decide⟩
  · exact area7_17_from52 ⟨1, by decide⟩
  · exact area7_17_from52 ⟨2, by decide⟩
  · exact area7_17_from52 ⟨3, by decide⟩
  · exact area7_17_from56 ⟨0, by decide⟩
  · exact area7_17_from56 ⟨1, by decide⟩
  · exact area7_17_from56 ⟨2, by decide⟩
  · exact area7_17_from56 ⟨3, by decide⟩
  · exact area7_17_from60 ⟨0, by decide⟩
  · exact area7_17_from60 ⟨1, by decide⟩
  · exact area7_17_from60 ⟨2, by decide⟩
  · exact area7_17_from60 ⟨3, by decide⟩
  · exact area7_17_from64 ⟨0, by decide⟩
  · exact area7_17_from64 ⟨1, by decide⟩
  · exact area7_17_from64 ⟨2, by decide⟩
  · exact area7_17_from64 ⟨3, by decide⟩
  · exact area7_17_from68 ⟨0, by decide⟩
  · exact area7_17_from68 ⟨1, by decide⟩
  · exact area7_17_from68 ⟨2, by decide⟩
  · exact area7_17_from68 ⟨3, by decide⟩
  · exact area7_17_from72 ⟨0, by decide⟩
  · exact area7_17_from72 ⟨1, by decide⟩
  · exact area7_17_from72 ⟨2, by decide⟩
  · exact area7_17_from72 ⟨3, by decide⟩
  · exact area7_17_from76 ⟨0, by decide⟩
  · exact area7_17_from76 ⟨1, by decide⟩
  · exact area7_17_from76 ⟨2, by decide⟩
  · exact area7_17_from76 ⟨3, by decide⟩
  · exact area7_17_from80 ⟨0, by decide⟩
  · exact area7_17_from80 ⟨1, by decide⟩
  · exact area7_17_from80 ⟨2, by decide⟩
  · exact area7_17_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from0 : ∀ j : Fin 4, 10128  ≤  area7 18 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from4 : ∀ j : Fin 4, 10128  ≤  area7 18 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from8 : ∀ j : Fin 4, 10128  ≤  area7 18 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from12 : ∀ j : Fin 4, 10128  ≤  area7 18 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from16 : ∀ j : Fin 4, 10128  ≤  area7 18 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from20 : ∀ j : Fin 4, 10128  ≤  area7 18 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from24 : ∀ j : Fin 4, 10128  ≤  area7 18 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from28 : ∀ j : Fin 4, 10128  ≤  area7 18 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from32 : ∀ j : Fin 4, 10128  ≤  area7 18 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from36 : ∀ j : Fin 4, 10128  ≤  area7 18 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from40 : ∀ j : Fin 4, 10128  ≤  area7 18 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from44 : ∀ j : Fin 4, 10128  ≤  area7 18 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from48 : ∀ j : Fin 4, 10128  ≤  area7 18 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from52 : ∀ j : Fin 4, 10128  ≤  area7 18 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from56 : ∀ j : Fin 4, 10128  ≤  area7 18 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from60 : ∀ j : Fin 4, 10128  ≤  area7 18 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from64 : ∀ j : Fin 4, 10128  ≤  area7 18 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from68 : ∀ j : Fin 4, 10128  ≤  area7 18 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from72 : ∀ j : Fin 4, 10128  ≤  area7 18 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from76 : ∀ j : Fin 4, 10128  ≤  area7 18 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_18_from80 : ∀ j : Fin 4, 10128  ≤  area7 18 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_18 : ∀ k : Fin 84, 10128  ≤  area7 18 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_18_from0 ⟨0, by decide⟩
  · exact area7_18_from0 ⟨1, by decide⟩
  · exact area7_18_from0 ⟨2, by decide⟩
  · exact area7_18_from0 ⟨3, by decide⟩
  · exact area7_18_from4 ⟨0, by decide⟩
  · exact area7_18_from4 ⟨1, by decide⟩
  · exact area7_18_from4 ⟨2, by decide⟩
  · exact area7_18_from4 ⟨3, by decide⟩
  · exact area7_18_from8 ⟨0, by decide⟩
  · exact area7_18_from8 ⟨1, by decide⟩
  · exact area7_18_from8 ⟨2, by decide⟩
  · exact area7_18_from8 ⟨3, by decide⟩
  · exact area7_18_from12 ⟨0, by decide⟩
  · exact area7_18_from12 ⟨1, by decide⟩
  · exact area7_18_from12 ⟨2, by decide⟩
  · exact area7_18_from12 ⟨3, by decide⟩
  · exact area7_18_from16 ⟨0, by decide⟩
  · exact area7_18_from16 ⟨1, by decide⟩
  · exact area7_18_from16 ⟨2, by decide⟩
  · exact area7_18_from16 ⟨3, by decide⟩
  · exact area7_18_from20 ⟨0, by decide⟩
  · exact area7_18_from20 ⟨1, by decide⟩
  · exact area7_18_from20 ⟨2, by decide⟩
  · exact area7_18_from20 ⟨3, by decide⟩
  · exact area7_18_from24 ⟨0, by decide⟩
  · exact area7_18_from24 ⟨1, by decide⟩
  · exact area7_18_from24 ⟨2, by decide⟩
  · exact area7_18_from24 ⟨3, by decide⟩
  · exact area7_18_from28 ⟨0, by decide⟩
  · exact area7_18_from28 ⟨1, by decide⟩
  · exact area7_18_from28 ⟨2, by decide⟩
  · exact area7_18_from28 ⟨3, by decide⟩
  · exact area7_18_from32 ⟨0, by decide⟩
  · exact area7_18_from32 ⟨1, by decide⟩
  · exact area7_18_from32 ⟨2, by decide⟩
  · exact area7_18_from32 ⟨3, by decide⟩
  · exact area7_18_from36 ⟨0, by decide⟩
  · exact area7_18_from36 ⟨1, by decide⟩
  · exact area7_18_from36 ⟨2, by decide⟩
  · exact area7_18_from36 ⟨3, by decide⟩
  · exact area7_18_from40 ⟨0, by decide⟩
  · exact area7_18_from40 ⟨1, by decide⟩
  · exact area7_18_from40 ⟨2, by decide⟩
  · exact area7_18_from40 ⟨3, by decide⟩
  · exact area7_18_from44 ⟨0, by decide⟩
  · exact area7_18_from44 ⟨1, by decide⟩
  · exact area7_18_from44 ⟨2, by decide⟩
  · exact area7_18_from44 ⟨3, by decide⟩
  · exact area7_18_from48 ⟨0, by decide⟩
  · exact area7_18_from48 ⟨1, by decide⟩
  · exact area7_18_from48 ⟨2, by decide⟩
  · exact area7_18_from48 ⟨3, by decide⟩
  · exact area7_18_from52 ⟨0, by decide⟩
  · exact area7_18_from52 ⟨1, by decide⟩
  · exact area7_18_from52 ⟨2, by decide⟩
  · exact area7_18_from52 ⟨3, by decide⟩
  · exact area7_18_from56 ⟨0, by decide⟩
  · exact area7_18_from56 ⟨1, by decide⟩
  · exact area7_18_from56 ⟨2, by decide⟩
  · exact area7_18_from56 ⟨3, by decide⟩
  · exact area7_18_from60 ⟨0, by decide⟩
  · exact area7_18_from60 ⟨1, by decide⟩
  · exact area7_18_from60 ⟨2, by decide⟩
  · exact area7_18_from60 ⟨3, by decide⟩
  · exact area7_18_from64 ⟨0, by decide⟩
  · exact area7_18_from64 ⟨1, by decide⟩
  · exact area7_18_from64 ⟨2, by decide⟩
  · exact area7_18_from64 ⟨3, by decide⟩
  · exact area7_18_from68 ⟨0, by decide⟩
  · exact area7_18_from68 ⟨1, by decide⟩
  · exact area7_18_from68 ⟨2, by decide⟩
  · exact area7_18_from68 ⟨3, by decide⟩
  · exact area7_18_from72 ⟨0, by decide⟩
  · exact area7_18_from72 ⟨1, by decide⟩
  · exact area7_18_from72 ⟨2, by decide⟩
  · exact area7_18_from72 ⟨3, by decide⟩
  · exact area7_18_from76 ⟨0, by decide⟩
  · exact area7_18_from76 ⟨1, by decide⟩
  · exact area7_18_from76 ⟨2, by decide⟩
  · exact area7_18_from76 ⟨3, by decide⟩
  · exact area7_18_from80 ⟨0, by decide⟩
  · exact area7_18_from80 ⟨1, by decide⟩
  · exact area7_18_from80 ⟨2, by decide⟩
  · exact area7_18_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from0 : ∀ j : Fin 4, 10128  ≤  area7 19 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from4 : ∀ j : Fin 4, 10128  ≤  area7 19 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from8 : ∀ j : Fin 4, 10128  ≤  area7 19 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from12 : ∀ j : Fin 4, 10128  ≤  area7 19 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from16 : ∀ j : Fin 4, 10128  ≤  area7 19 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from20 : ∀ j : Fin 4, 10128  ≤  area7 19 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from24 : ∀ j : Fin 4, 10128  ≤  area7 19 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from28 : ∀ j : Fin 4, 10128  ≤  area7 19 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from32 : ∀ j : Fin 4, 10128  ≤  area7 19 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from36 : ∀ j : Fin 4, 10128  ≤  area7 19 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from40 : ∀ j : Fin 4, 10128  ≤  area7 19 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from44 : ∀ j : Fin 4, 10128  ≤  area7 19 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from48 : ∀ j : Fin 4, 10128  ≤  area7 19 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from52 : ∀ j : Fin 4, 10128  ≤  area7 19 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from56 : ∀ j : Fin 4, 10128  ≤  area7 19 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from60 : ∀ j : Fin 4, 10128  ≤  area7 19 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from64 : ∀ j : Fin 4, 10128  ≤  area7 19 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from68 : ∀ j : Fin 4, 10128  ≤  area7 19 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from72 : ∀ j : Fin 4, 10128  ≤  area7 19 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from76 : ∀ j : Fin 4, 10128  ≤  area7 19 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_19_from80 : ∀ j : Fin 4, 10128  ≤  area7 19 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_19 : ∀ k : Fin 84, 10128  ≤  area7 19 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_19_from0 ⟨0, by decide⟩
  · exact area7_19_from0 ⟨1, by decide⟩
  · exact area7_19_from0 ⟨2, by decide⟩
  · exact area7_19_from0 ⟨3, by decide⟩
  · exact area7_19_from4 ⟨0, by decide⟩
  · exact area7_19_from4 ⟨1, by decide⟩
  · exact area7_19_from4 ⟨2, by decide⟩
  · exact area7_19_from4 ⟨3, by decide⟩
  · exact area7_19_from8 ⟨0, by decide⟩
  · exact area7_19_from8 ⟨1, by decide⟩
  · exact area7_19_from8 ⟨2, by decide⟩
  · exact area7_19_from8 ⟨3, by decide⟩
  · exact area7_19_from12 ⟨0, by decide⟩
  · exact area7_19_from12 ⟨1, by decide⟩
  · exact area7_19_from12 ⟨2, by decide⟩
  · exact area7_19_from12 ⟨3, by decide⟩
  · exact area7_19_from16 ⟨0, by decide⟩
  · exact area7_19_from16 ⟨1, by decide⟩
  · exact area7_19_from16 ⟨2, by decide⟩
  · exact area7_19_from16 ⟨3, by decide⟩
  · exact area7_19_from20 ⟨0, by decide⟩
  · exact area7_19_from20 ⟨1, by decide⟩
  · exact area7_19_from20 ⟨2, by decide⟩
  · exact area7_19_from20 ⟨3, by decide⟩
  · exact area7_19_from24 ⟨0, by decide⟩
  · exact area7_19_from24 ⟨1, by decide⟩
  · exact area7_19_from24 ⟨2, by decide⟩
  · exact area7_19_from24 ⟨3, by decide⟩
  · exact area7_19_from28 ⟨0, by decide⟩
  · exact area7_19_from28 ⟨1, by decide⟩
  · exact area7_19_from28 ⟨2, by decide⟩
  · exact area7_19_from28 ⟨3, by decide⟩
  · exact area7_19_from32 ⟨0, by decide⟩
  · exact area7_19_from32 ⟨1, by decide⟩
  · exact area7_19_from32 ⟨2, by decide⟩
  · exact area7_19_from32 ⟨3, by decide⟩
  · exact area7_19_from36 ⟨0, by decide⟩
  · exact area7_19_from36 ⟨1, by decide⟩
  · exact area7_19_from36 ⟨2, by decide⟩
  · exact area7_19_from36 ⟨3, by decide⟩
  · exact area7_19_from40 ⟨0, by decide⟩
  · exact area7_19_from40 ⟨1, by decide⟩
  · exact area7_19_from40 ⟨2, by decide⟩
  · exact area7_19_from40 ⟨3, by decide⟩
  · exact area7_19_from44 ⟨0, by decide⟩
  · exact area7_19_from44 ⟨1, by decide⟩
  · exact area7_19_from44 ⟨2, by decide⟩
  · exact area7_19_from44 ⟨3, by decide⟩
  · exact area7_19_from48 ⟨0, by decide⟩
  · exact area7_19_from48 ⟨1, by decide⟩
  · exact area7_19_from48 ⟨2, by decide⟩
  · exact area7_19_from48 ⟨3, by decide⟩
  · exact area7_19_from52 ⟨0, by decide⟩
  · exact area7_19_from52 ⟨1, by decide⟩
  · exact area7_19_from52 ⟨2, by decide⟩
  · exact area7_19_from52 ⟨3, by decide⟩
  · exact area7_19_from56 ⟨0, by decide⟩
  · exact area7_19_from56 ⟨1, by decide⟩
  · exact area7_19_from56 ⟨2, by decide⟩
  · exact area7_19_from56 ⟨3, by decide⟩
  · exact area7_19_from60 ⟨0, by decide⟩
  · exact area7_19_from60 ⟨1, by decide⟩
  · exact area7_19_from60 ⟨2, by decide⟩
  · exact area7_19_from60 ⟨3, by decide⟩
  · exact area7_19_from64 ⟨0, by decide⟩
  · exact area7_19_from64 ⟨1, by decide⟩
  · exact area7_19_from64 ⟨2, by decide⟩
  · exact area7_19_from64 ⟨3, by decide⟩
  · exact area7_19_from68 ⟨0, by decide⟩
  · exact area7_19_from68 ⟨1, by decide⟩
  · exact area7_19_from68 ⟨2, by decide⟩
  · exact area7_19_from68 ⟨3, by decide⟩
  · exact area7_19_from72 ⟨0, by decide⟩
  · exact area7_19_from72 ⟨1, by decide⟩
  · exact area7_19_from72 ⟨2, by decide⟩
  · exact area7_19_from72 ⟨3, by decide⟩
  · exact area7_19_from76 ⟨0, by decide⟩
  · exact area7_19_from76 ⟨1, by decide⟩
  · exact area7_19_from76 ⟨2, by decide⟩
  · exact area7_19_from76 ⟨3, by decide⟩
  · exact area7_19_from80 ⟨0, by decide⟩
  · exact area7_19_from80 ⟨1, by decide⟩
  · exact area7_19_from80 ⟨2, by decide⟩
  · exact area7_19_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative

namespace EHP.Certificates.PairedFirstDerivative




set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from0 : ∀ j : Fin 4, 10128  ≤  area7 20 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from4 : ∀ j : Fin 4, 10128  ≤  area7 20 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from8 : ∀ j : Fin 4, 10128  ≤  area7 20 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from12 : ∀ j : Fin 4, 10128  ≤  area7 20 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from16 : ∀ j : Fin 4, 10128  ≤  area7 20 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from20 : ∀ j : Fin 4, 10128  ≤  area7 20 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from24 : ∀ j : Fin 4, 10128  ≤  area7 20 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from28 : ∀ j : Fin 4, 10128  ≤  area7 20 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from32 : ∀ j : Fin 4, 10128  ≤  area7 20 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from36 : ∀ j : Fin 4, 10128  ≤  area7 20 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from40 : ∀ j : Fin 4, 10128  ≤  area7 20 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from44 : ∀ j : Fin 4, 10128  ≤  area7 20 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from48 : ∀ j : Fin 4, 10128  ≤  area7 20 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from52 : ∀ j : Fin 4, 10128  ≤  area7 20 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from56 : ∀ j : Fin 4, 10128  ≤  area7 20 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from60 : ∀ j : Fin 4, 10128  ≤  area7 20 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from64 : ∀ j : Fin 4, 10128  ≤  area7 20 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from68 : ∀ j : Fin 4, 10128  ≤  area7 20 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from72 : ∀ j : Fin 4, 10128  ≤  area7 20 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from76 : ∀ j : Fin 4, 10128  ≤  area7 20 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_20_from80 : ∀ j : Fin 4, 10128  ≤  area7 20 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_20 : ∀ k : Fin 84, 10128  ≤  area7 20 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_20_from0 ⟨0, by decide⟩
  · exact area7_20_from0 ⟨1, by decide⟩
  · exact area7_20_from0 ⟨2, by decide⟩
  · exact area7_20_from0 ⟨3, by decide⟩
  · exact area7_20_from4 ⟨0, by decide⟩
  · exact area7_20_from4 ⟨1, by decide⟩
  · exact area7_20_from4 ⟨2, by decide⟩
  · exact area7_20_from4 ⟨3, by decide⟩
  · exact area7_20_from8 ⟨0, by decide⟩
  · exact area7_20_from8 ⟨1, by decide⟩
  · exact area7_20_from8 ⟨2, by decide⟩
  · exact area7_20_from8 ⟨3, by decide⟩
  · exact area7_20_from12 ⟨0, by decide⟩
  · exact area7_20_from12 ⟨1, by decide⟩
  · exact area7_20_from12 ⟨2, by decide⟩
  · exact area7_20_from12 ⟨3, by decide⟩
  · exact area7_20_from16 ⟨0, by decide⟩
  · exact area7_20_from16 ⟨1, by decide⟩
  · exact area7_20_from16 ⟨2, by decide⟩
  · exact area7_20_from16 ⟨3, by decide⟩
  · exact area7_20_from20 ⟨0, by decide⟩
  · exact area7_20_from20 ⟨1, by decide⟩
  · exact area7_20_from20 ⟨2, by decide⟩
  · exact area7_20_from20 ⟨3, by decide⟩
  · exact area7_20_from24 ⟨0, by decide⟩
  · exact area7_20_from24 ⟨1, by decide⟩
  · exact area7_20_from24 ⟨2, by decide⟩
  · exact area7_20_from24 ⟨3, by decide⟩
  · exact area7_20_from28 ⟨0, by decide⟩
  · exact area7_20_from28 ⟨1, by decide⟩
  · exact area7_20_from28 ⟨2, by decide⟩
  · exact area7_20_from28 ⟨3, by decide⟩
  · exact area7_20_from32 ⟨0, by decide⟩
  · exact area7_20_from32 ⟨1, by decide⟩
  · exact area7_20_from32 ⟨2, by decide⟩
  · exact area7_20_from32 ⟨3, by decide⟩
  · exact area7_20_from36 ⟨0, by decide⟩
  · exact area7_20_from36 ⟨1, by decide⟩
  · exact area7_20_from36 ⟨2, by decide⟩
  · exact area7_20_from36 ⟨3, by decide⟩
  · exact area7_20_from40 ⟨0, by decide⟩
  · exact area7_20_from40 ⟨1, by decide⟩
  · exact area7_20_from40 ⟨2, by decide⟩
  · exact area7_20_from40 ⟨3, by decide⟩
  · exact area7_20_from44 ⟨0, by decide⟩
  · exact area7_20_from44 ⟨1, by decide⟩
  · exact area7_20_from44 ⟨2, by decide⟩
  · exact area7_20_from44 ⟨3, by decide⟩
  · exact area7_20_from48 ⟨0, by decide⟩
  · exact area7_20_from48 ⟨1, by decide⟩
  · exact area7_20_from48 ⟨2, by decide⟩
  · exact area7_20_from48 ⟨3, by decide⟩
  · exact area7_20_from52 ⟨0, by decide⟩
  · exact area7_20_from52 ⟨1, by decide⟩
  · exact area7_20_from52 ⟨2, by decide⟩
  · exact area7_20_from52 ⟨3, by decide⟩
  · exact area7_20_from56 ⟨0, by decide⟩
  · exact area7_20_from56 ⟨1, by decide⟩
  · exact area7_20_from56 ⟨2, by decide⟩
  · exact area7_20_from56 ⟨3, by decide⟩
  · exact area7_20_from60 ⟨0, by decide⟩
  · exact area7_20_from60 ⟨1, by decide⟩
  · exact area7_20_from60 ⟨2, by decide⟩
  · exact area7_20_from60 ⟨3, by decide⟩
  · exact area7_20_from64 ⟨0, by decide⟩
  · exact area7_20_from64 ⟨1, by decide⟩
  · exact area7_20_from64 ⟨2, by decide⟩
  · exact area7_20_from64 ⟨3, by decide⟩
  · exact area7_20_from68 ⟨0, by decide⟩
  · exact area7_20_from68 ⟨1, by decide⟩
  · exact area7_20_from68 ⟨2, by decide⟩
  · exact area7_20_from68 ⟨3, by decide⟩
  · exact area7_20_from72 ⟨0, by decide⟩
  · exact area7_20_from72 ⟨1, by decide⟩
  · exact area7_20_from72 ⟨2, by decide⟩
  · exact area7_20_from72 ⟨3, by decide⟩
  · exact area7_20_from76 ⟨0, by decide⟩
  · exact area7_20_from76 ⟨1, by decide⟩
  · exact area7_20_from76 ⟨2, by decide⟩
  · exact area7_20_from76 ⟨3, by decide⟩
  · exact area7_20_from80 ⟨0, by decide⟩
  · exact area7_20_from80 ⟨1, by decide⟩
  · exact area7_20_from80 ⟨2, by decide⟩
  · exact area7_20_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from0 : ∀ j : Fin 4, 10128  ≤  area7 21 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from4 : ∀ j : Fin 4, 10128  ≤  area7 21 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from8 : ∀ j : Fin 4, 10128  ≤  area7 21 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from12 : ∀ j : Fin 4, 10128  ≤  area7 21 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from16 : ∀ j : Fin 4, 10128  ≤  area7 21 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from20 : ∀ j : Fin 4, 10128  ≤  area7 21 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from24 : ∀ j : Fin 4, 10128  ≤  area7 21 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from28 : ∀ j : Fin 4, 10128  ≤  area7 21 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from32 : ∀ j : Fin 4, 10128  ≤  area7 21 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from36 : ∀ j : Fin 4, 10128  ≤  area7 21 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from40 : ∀ j : Fin 4, 10128  ≤  area7 21 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from44 : ∀ j : Fin 4, 10128  ≤  area7 21 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from48 : ∀ j : Fin 4, 10128  ≤  area7 21 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from52 : ∀ j : Fin 4, 10128  ≤  area7 21 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from56 : ∀ j : Fin 4, 10128  ≤  area7 21 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from60 : ∀ j : Fin 4, 10128  ≤  area7 21 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from64 : ∀ j : Fin 4, 10128  ≤  area7 21 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from68 : ∀ j : Fin 4, 10128  ≤  area7 21 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from72 : ∀ j : Fin 4, 10128  ≤  area7 21 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from76 : ∀ j : Fin 4, 10128  ≤  area7 21 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_21_from80 : ∀ j : Fin 4, 10128  ≤  area7 21 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_21 : ∀ k : Fin 84, 10128  ≤  area7 21 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_21_from0 ⟨0, by decide⟩
  · exact area7_21_from0 ⟨1, by decide⟩
  · exact area7_21_from0 ⟨2, by decide⟩
  · exact area7_21_from0 ⟨3, by decide⟩
  · exact area7_21_from4 ⟨0, by decide⟩
  · exact area7_21_from4 ⟨1, by decide⟩
  · exact area7_21_from4 ⟨2, by decide⟩
  · exact area7_21_from4 ⟨3, by decide⟩
  · exact area7_21_from8 ⟨0, by decide⟩
  · exact area7_21_from8 ⟨1, by decide⟩
  · exact area7_21_from8 ⟨2, by decide⟩
  · exact area7_21_from8 ⟨3, by decide⟩
  · exact area7_21_from12 ⟨0, by decide⟩
  · exact area7_21_from12 ⟨1, by decide⟩
  · exact area7_21_from12 ⟨2, by decide⟩
  · exact area7_21_from12 ⟨3, by decide⟩
  · exact area7_21_from16 ⟨0, by decide⟩
  · exact area7_21_from16 ⟨1, by decide⟩
  · exact area7_21_from16 ⟨2, by decide⟩
  · exact area7_21_from16 ⟨3, by decide⟩
  · exact area7_21_from20 ⟨0, by decide⟩
  · exact area7_21_from20 ⟨1, by decide⟩
  · exact area7_21_from20 ⟨2, by decide⟩
  · exact area7_21_from20 ⟨3, by decide⟩
  · exact area7_21_from24 ⟨0, by decide⟩
  · exact area7_21_from24 ⟨1, by decide⟩
  · exact area7_21_from24 ⟨2, by decide⟩
  · exact area7_21_from24 ⟨3, by decide⟩
  · exact area7_21_from28 ⟨0, by decide⟩
  · exact area7_21_from28 ⟨1, by decide⟩
  · exact area7_21_from28 ⟨2, by decide⟩
  · exact area7_21_from28 ⟨3, by decide⟩
  · exact area7_21_from32 ⟨0, by decide⟩
  · exact area7_21_from32 ⟨1, by decide⟩
  · exact area7_21_from32 ⟨2, by decide⟩
  · exact area7_21_from32 ⟨3, by decide⟩
  · exact area7_21_from36 ⟨0, by decide⟩
  · exact area7_21_from36 ⟨1, by decide⟩
  · exact area7_21_from36 ⟨2, by decide⟩
  · exact area7_21_from36 ⟨3, by decide⟩
  · exact area7_21_from40 ⟨0, by decide⟩
  · exact area7_21_from40 ⟨1, by decide⟩
  · exact area7_21_from40 ⟨2, by decide⟩
  · exact area7_21_from40 ⟨3, by decide⟩
  · exact area7_21_from44 ⟨0, by decide⟩
  · exact area7_21_from44 ⟨1, by decide⟩
  · exact area7_21_from44 ⟨2, by decide⟩
  · exact area7_21_from44 ⟨3, by decide⟩
  · exact area7_21_from48 ⟨0, by decide⟩
  · exact area7_21_from48 ⟨1, by decide⟩
  · exact area7_21_from48 ⟨2, by decide⟩
  · exact area7_21_from48 ⟨3, by decide⟩
  · exact area7_21_from52 ⟨0, by decide⟩
  · exact area7_21_from52 ⟨1, by decide⟩
  · exact area7_21_from52 ⟨2, by decide⟩
  · exact area7_21_from52 ⟨3, by decide⟩
  · exact area7_21_from56 ⟨0, by decide⟩
  · exact area7_21_from56 ⟨1, by decide⟩
  · exact area7_21_from56 ⟨2, by decide⟩
  · exact area7_21_from56 ⟨3, by decide⟩
  · exact area7_21_from60 ⟨0, by decide⟩
  · exact area7_21_from60 ⟨1, by decide⟩
  · exact area7_21_from60 ⟨2, by decide⟩
  · exact area7_21_from60 ⟨3, by decide⟩
  · exact area7_21_from64 ⟨0, by decide⟩
  · exact area7_21_from64 ⟨1, by decide⟩
  · exact area7_21_from64 ⟨2, by decide⟩
  · exact area7_21_from64 ⟨3, by decide⟩
  · exact area7_21_from68 ⟨0, by decide⟩
  · exact area7_21_from68 ⟨1, by decide⟩
  · exact area7_21_from68 ⟨2, by decide⟩
  · exact area7_21_from68 ⟨3, by decide⟩
  · exact area7_21_from72 ⟨0, by decide⟩
  · exact area7_21_from72 ⟨1, by decide⟩
  · exact area7_21_from72 ⟨2, by decide⟩
  · exact area7_21_from72 ⟨3, by decide⟩
  · exact area7_21_from76 ⟨0, by decide⟩
  · exact area7_21_from76 ⟨1, by decide⟩
  · exact area7_21_from76 ⟨2, by decide⟩
  · exact area7_21_from76 ⟨3, by decide⟩
  · exact area7_21_from80 ⟨0, by decide⟩
  · exact area7_21_from80 ⟨1, by decide⟩
  · exact area7_21_from80 ⟨2, by decide⟩
  · exact area7_21_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from0 : ∀ j : Fin 4, 10128  ≤  area7 22 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from4 : ∀ j : Fin 4, 10128  ≤  area7 22 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from8 : ∀ j : Fin 4, 10128  ≤  area7 22 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from12 : ∀ j : Fin 4, 10128  ≤  area7 22 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from16 : ∀ j : Fin 4, 10128  ≤  area7 22 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from20 : ∀ j : Fin 4, 10128  ≤  area7 22 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from24 : ∀ j : Fin 4, 10128  ≤  area7 22 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from28 : ∀ j : Fin 4, 10128  ≤  area7 22 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from32 : ∀ j : Fin 4, 10128  ≤  area7 22 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from36 : ∀ j : Fin 4, 10128  ≤  area7 22 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from40 : ∀ j : Fin 4, 10128  ≤  area7 22 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from44 : ∀ j : Fin 4, 10128  ≤  area7 22 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from48 : ∀ j : Fin 4, 10128  ≤  area7 22 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from52 : ∀ j : Fin 4, 10128  ≤  area7 22 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from56 : ∀ j : Fin 4, 10128  ≤  area7 22 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from60 : ∀ j : Fin 4, 10128  ≤  area7 22 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from64 : ∀ j : Fin 4, 10128  ≤  area7 22 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from68 : ∀ j : Fin 4, 10128  ≤  area7 22 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from72 : ∀ j : Fin 4, 10128  ≤  area7 22 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from76 : ∀ j : Fin 4, 10128  ≤  area7 22 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_22_from80 : ∀ j : Fin 4, 10128  ≤  area7 22 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_22 : ∀ k : Fin 84, 10128  ≤  area7 22 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_22_from0 ⟨0, by decide⟩
  · exact area7_22_from0 ⟨1, by decide⟩
  · exact area7_22_from0 ⟨2, by decide⟩
  · exact area7_22_from0 ⟨3, by decide⟩
  · exact area7_22_from4 ⟨0, by decide⟩
  · exact area7_22_from4 ⟨1, by decide⟩
  · exact area7_22_from4 ⟨2, by decide⟩
  · exact area7_22_from4 ⟨3, by decide⟩
  · exact area7_22_from8 ⟨0, by decide⟩
  · exact area7_22_from8 ⟨1, by decide⟩
  · exact area7_22_from8 ⟨2, by decide⟩
  · exact area7_22_from8 ⟨3, by decide⟩
  · exact area7_22_from12 ⟨0, by decide⟩
  · exact area7_22_from12 ⟨1, by decide⟩
  · exact area7_22_from12 ⟨2, by decide⟩
  · exact area7_22_from12 ⟨3, by decide⟩
  · exact area7_22_from16 ⟨0, by decide⟩
  · exact area7_22_from16 ⟨1, by decide⟩
  · exact area7_22_from16 ⟨2, by decide⟩
  · exact area7_22_from16 ⟨3, by decide⟩
  · exact area7_22_from20 ⟨0, by decide⟩
  · exact area7_22_from20 ⟨1, by decide⟩
  · exact area7_22_from20 ⟨2, by decide⟩
  · exact area7_22_from20 ⟨3, by decide⟩
  · exact area7_22_from24 ⟨0, by decide⟩
  · exact area7_22_from24 ⟨1, by decide⟩
  · exact area7_22_from24 ⟨2, by decide⟩
  · exact area7_22_from24 ⟨3, by decide⟩
  · exact area7_22_from28 ⟨0, by decide⟩
  · exact area7_22_from28 ⟨1, by decide⟩
  · exact area7_22_from28 ⟨2, by decide⟩
  · exact area7_22_from28 ⟨3, by decide⟩
  · exact area7_22_from32 ⟨0, by decide⟩
  · exact area7_22_from32 ⟨1, by decide⟩
  · exact area7_22_from32 ⟨2, by decide⟩
  · exact area7_22_from32 ⟨3, by decide⟩
  · exact area7_22_from36 ⟨0, by decide⟩
  · exact area7_22_from36 ⟨1, by decide⟩
  · exact area7_22_from36 ⟨2, by decide⟩
  · exact area7_22_from36 ⟨3, by decide⟩
  · exact area7_22_from40 ⟨0, by decide⟩
  · exact area7_22_from40 ⟨1, by decide⟩
  · exact area7_22_from40 ⟨2, by decide⟩
  · exact area7_22_from40 ⟨3, by decide⟩
  · exact area7_22_from44 ⟨0, by decide⟩
  · exact area7_22_from44 ⟨1, by decide⟩
  · exact area7_22_from44 ⟨2, by decide⟩
  · exact area7_22_from44 ⟨3, by decide⟩
  · exact area7_22_from48 ⟨0, by decide⟩
  · exact area7_22_from48 ⟨1, by decide⟩
  · exact area7_22_from48 ⟨2, by decide⟩
  · exact area7_22_from48 ⟨3, by decide⟩
  · exact area7_22_from52 ⟨0, by decide⟩
  · exact area7_22_from52 ⟨1, by decide⟩
  · exact area7_22_from52 ⟨2, by decide⟩
  · exact area7_22_from52 ⟨3, by decide⟩
  · exact area7_22_from56 ⟨0, by decide⟩
  · exact area7_22_from56 ⟨1, by decide⟩
  · exact area7_22_from56 ⟨2, by decide⟩
  · exact area7_22_from56 ⟨3, by decide⟩
  · exact area7_22_from60 ⟨0, by decide⟩
  · exact area7_22_from60 ⟨1, by decide⟩
  · exact area7_22_from60 ⟨2, by decide⟩
  · exact area7_22_from60 ⟨3, by decide⟩
  · exact area7_22_from64 ⟨0, by decide⟩
  · exact area7_22_from64 ⟨1, by decide⟩
  · exact area7_22_from64 ⟨2, by decide⟩
  · exact area7_22_from64 ⟨3, by decide⟩
  · exact area7_22_from68 ⟨0, by decide⟩
  · exact area7_22_from68 ⟨1, by decide⟩
  · exact area7_22_from68 ⟨2, by decide⟩
  · exact area7_22_from68 ⟨3, by decide⟩
  · exact area7_22_from72 ⟨0, by decide⟩
  · exact area7_22_from72 ⟨1, by decide⟩
  · exact area7_22_from72 ⟨2, by decide⟩
  · exact area7_22_from72 ⟨3, by decide⟩
  · exact area7_22_from76 ⟨0, by decide⟩
  · exact area7_22_from76 ⟨1, by decide⟩
  · exact area7_22_from76 ⟨2, by decide⟩
  · exact area7_22_from76 ⟨3, by decide⟩
  · exact area7_22_from80 ⟨0, by decide⟩
  · exact area7_22_from80 ⟨1, by decide⟩
  · exact area7_22_from80 ⟨2, by decide⟩
  · exact area7_22_from80 ⟨3, by decide⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from0 : ∀ j : Fin 4, 10128  ≤  area7 23 (0+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from4 : ∀ j : Fin 4, 10128  ≤  area7 23 (4+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from8 : ∀ j : Fin 4, 10128  ≤  area7 23 (8+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from12 : ∀ j : Fin 4, 10128  ≤  area7 23 (12+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from16 : ∀ j : Fin 4, 10128  ≤  area7 23 (16+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from20 : ∀ j : Fin 4, 10128  ≤  area7 23 (20+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from24 : ∀ j : Fin 4, 10128  ≤  area7 23 (24+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from28 : ∀ j : Fin 4, 10128  ≤  area7 23 (28+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from32 : ∀ j : Fin 4, 10128  ≤  area7 23 (32+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from36 : ∀ j : Fin 4, 10128  ≤  area7 23 (36+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from40 : ∀ j : Fin 4, 10128  ≤  area7 23 (40+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from44 : ∀ j : Fin 4, 10128  ≤  area7 23 (44+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from48 : ∀ j : Fin 4, 10128  ≤  area7 23 (48+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from52 : ∀ j : Fin 4, 10128  ≤  area7 23 (52+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from56 : ∀ j : Fin 4, 10128  ≤  area7 23 (56+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from60 : ∀ j : Fin 4, 10128  ≤  area7 23 (60+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from64 : ∀ j : Fin 4, 10128  ≤  area7 23 (64+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from68 : ∀ j : Fin 4, 10128  ≤  area7 23 (68+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from72 : ∀ j : Fin 4, 10128  ≤  area7 23 (72+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from76 : ∀ j : Fin 4, 10128  ≤  area7 23 (76+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem area7_23_from80 : ∀ j : Fin 4, 10128  ≤  area7 23 (80+j.val) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem phase7_23 : ∀ k : Fin 84, 10128  ≤  area7 23 k.val := by
  rintro ⟨k,hk⟩
  interval_cases k
  · exact area7_23_from0 ⟨0, by decide⟩
  · exact area7_23_from0 ⟨1, by decide⟩
  · exact area7_23_from0 ⟨2, by decide⟩
  · exact area7_23_from0 ⟨3, by decide⟩
  · exact area7_23_from4 ⟨0, by decide⟩
  · exact area7_23_from4 ⟨1, by decide⟩
  · exact area7_23_from4 ⟨2, by decide⟩
  · exact area7_23_from4 ⟨3, by decide⟩
  · exact area7_23_from8 ⟨0, by decide⟩
  · exact area7_23_from8 ⟨1, by decide⟩
  · exact area7_23_from8 ⟨2, by decide⟩
  · exact area7_23_from8 ⟨3, by decide⟩
  · exact area7_23_from12 ⟨0, by decide⟩
  · exact area7_23_from12 ⟨1, by decide⟩
  · exact area7_23_from12 ⟨2, by decide⟩
  · exact area7_23_from12 ⟨3, by decide⟩
  · exact area7_23_from16 ⟨0, by decide⟩
  · exact area7_23_from16 ⟨1, by decide⟩
  · exact area7_23_from16 ⟨2, by decide⟩
  · exact area7_23_from16 ⟨3, by decide⟩
  · exact area7_23_from20 ⟨0, by decide⟩
  · exact area7_23_from20 ⟨1, by decide⟩
  · exact area7_23_from20 ⟨2, by decide⟩
  · exact area7_23_from20 ⟨3, by decide⟩
  · exact area7_23_from24 ⟨0, by decide⟩
  · exact area7_23_from24 ⟨1, by decide⟩
  · exact area7_23_from24 ⟨2, by decide⟩
  · exact area7_23_from24 ⟨3, by decide⟩
  · exact area7_23_from28 ⟨0, by decide⟩
  · exact area7_23_from28 ⟨1, by decide⟩
  · exact area7_23_from28 ⟨2, by decide⟩
  · exact area7_23_from28 ⟨3, by decide⟩
  · exact area7_23_from32 ⟨0, by decide⟩
  · exact area7_23_from32 ⟨1, by decide⟩
  · exact area7_23_from32 ⟨2, by decide⟩
  · exact area7_23_from32 ⟨3, by decide⟩
  · exact area7_23_from36 ⟨0, by decide⟩
  · exact area7_23_from36 ⟨1, by decide⟩
  · exact area7_23_from36 ⟨2, by decide⟩
  · exact area7_23_from36 ⟨3, by decide⟩
  · exact area7_23_from40 ⟨0, by decide⟩
  · exact area7_23_from40 ⟨1, by decide⟩
  · exact area7_23_from40 ⟨2, by decide⟩
  · exact area7_23_from40 ⟨3, by decide⟩
  · exact area7_23_from44 ⟨0, by decide⟩
  · exact area7_23_from44 ⟨1, by decide⟩
  · exact area7_23_from44 ⟨2, by decide⟩
  · exact area7_23_from44 ⟨3, by decide⟩
  · exact area7_23_from48 ⟨0, by decide⟩
  · exact area7_23_from48 ⟨1, by decide⟩
  · exact area7_23_from48 ⟨2, by decide⟩
  · exact area7_23_from48 ⟨3, by decide⟩
  · exact area7_23_from52 ⟨0, by decide⟩
  · exact area7_23_from52 ⟨1, by decide⟩
  · exact area7_23_from52 ⟨2, by decide⟩
  · exact area7_23_from52 ⟨3, by decide⟩
  · exact area7_23_from56 ⟨0, by decide⟩
  · exact area7_23_from56 ⟨1, by decide⟩
  · exact area7_23_from56 ⟨2, by decide⟩
  · exact area7_23_from56 ⟨3, by decide⟩
  · exact area7_23_from60 ⟨0, by decide⟩
  · exact area7_23_from60 ⟨1, by decide⟩
  · exact area7_23_from60 ⟨2, by decide⟩
  · exact area7_23_from60 ⟨3, by decide⟩
  · exact area7_23_from64 ⟨0, by decide⟩
  · exact area7_23_from64 ⟨1, by decide⟩
  · exact area7_23_from64 ⟨2, by decide⟩
  · exact area7_23_from64 ⟨3, by decide⟩
  · exact area7_23_from68 ⟨0, by decide⟩
  · exact area7_23_from68 ⟨1, by decide⟩
  · exact area7_23_from68 ⟨2, by decide⟩
  · exact area7_23_from68 ⟨3, by decide⟩
  · exact area7_23_from72 ⟨0, by decide⟩
  · exact area7_23_from72 ⟨1, by decide⟩
  · exact area7_23_from72 ⟨2, by decide⟩
  · exact area7_23_from72 ⟨3, by decide⟩
  · exact area7_23_from76 ⟨0, by decide⟩
  · exact area7_23_from76 ⟨1, by decide⟩
  · exact area7_23_from76 ⟨2, by decide⟩
  · exact area7_23_from76 ⟨3, by decide⟩
  · exact area7_23_from80 ⟨0, by decide⟩
  · exact area7_23_from80 ⟨1, by decide⟩
  · exact area7_23_from80 ⟨2, by decide⟩
  · exact area7_23_from80 ⟨3, by decide⟩

end EHP.Certificates.PairedFirstDerivative

open EHP.Certificates EHP.Certificates.PairedFirstDerivative

open Polynomial Complex Metric Set MeasureTheory Filter EHP
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro F hF hd hc a2 a3 a4 a5 a1 φ hφ phase
  let g := grid7
  let a : ℝ := Real.pi/168
  have hcent : IsCentered F := by simpa [IsCentered,hd] using hc
  have hcap (j : ℕ) (hj : 1<j) (hjn : j≤7) : ‖F.coeff j‖≤(box7 j:ℝ) := by
    have htop : F.coeff 7 = 1 := hd ▸ hF.coeff_natDegree
    interval_cases j
    · change ‖F.coeff 2‖ ≤ ((159/500:ℚ):ℝ)
      norm_num <;> linarith only [a2]
    · change ‖F.coeff 3‖ ≤ ((27/100:ℚ):ℝ)
      norm_num <;> linarith only [a3]
    · change ‖F.coeff 4‖ ≤ ((33/50:ℚ):ℝ)
      norm_num <;> linarith only [a4]
    · change ‖F.coeff 5‖ ≤ ((1/2:ℚ):ℝ)
      norm_num <;> linarith only [a5]
    · change ‖F.coeff 6‖ ≤ ((0:ℚ):ℝ)
      simp [hc]
    · change ‖F.coeff 7‖ ≤ ((1:ℚ):ℝ)
      simp [htop]
  have hlin : (box7 1:ℝ)≤‖F.coeff 1‖ := by simpa [box7] using a1
  obtain ⟨γ,hγ,gamma⟩ := exists_absolute_sine_phase (F.coeff 1)
  obtain ⟨f,hf,fl,fr⟩ := exists_closed_strip_cell 8 (by decide) (Real.pi/84) (φ-16*(Real.pi/84))
    (by linarith [hφ.1]) (by norm_num; linarith [hφ.2])
  let j := f+16
  have hj0 : 16≤j := by dsimp [j]; omega
  have hj1 : j<24 := by dsimp [j]; omega
  have fphase : φ∈Icc ((j:ℝ)*(g.step*a)) ((j+1:ℕ)*(g.step*a)) := by
    simp only [Set.mem_Icc,j,g,grid7,PairedStripGrid.step,a] at *
    push_cast at fl fr ⊢
    constructor <;> linarith
  obtain ⟨k,hk,kl,kr⟩ := exists_closed_strip_cell 84 (by decide) (Real.pi/84) γ hγ.1
    (by norm_num; linarith [hγ.2])
  have kphase : γ∈Icc ((k:ℝ)*(g.step*a)) ((k+1:ℕ)*(g.step*a)) := by
    simp only [Set.mem_Icc,g,grid7,PairedStripGrid.step,a]
    constructor <;> linarith
  let W := g.heightAt 7 1 table7.heights j k
  let A (i : ℕ) : ℝ := ((W i).1:ℝ)/g.den
  let C (i : ℕ) : ℝ := ((W i).2:ℝ)/g.den
  have checked (i : ℕ) := heightsChecked7 (g.bins 7 1 i j k).1 (g.bins 7 1 i j k).2.1
    (g.bins 7 1 i j k).2.2
  have pos (i : ℕ) (_ : i<168) : 0≤A i ∧ A i≤C i := by
    have h : (W i).1≤(W i).2 := (checked i).1
    exact ⟨by dsimp [A]; positivity, div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  have area : 10128 ≤ g.area 7 1 table7.heights j k := by
    rw [←PairedStripGrid.areaSum_eq]
    have hh : k<84 := hk
    interval_cases j
    · exact phase7_16 ⟨k,hk⟩
    · exact phase7_17 ⟨k,hk⟩
    · exact phase7_18 ⟨k,hk⟩
    · exact phase7_19 ⟨k,hk⟩
    · exact phase7_20 ⟨k,hk⟩
    · exact phase7_21 ⟨k,hk⟩
    · exact phase7_22 ⟨k,hk⟩
    · exact phase7_23 ⟨k,hk⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : let b := g.bins 7 1 i j k; g.cellTest 6 1 box7 (box7 1) 0 b.1 b.2.1 b.2.2 t pair)
        (h : ℝ) (hh : |h|≤(t:ℝ)/g.den) :=
      bad_on_paired_strip_cell g (by decide) (by decide) (by decide) F hF
      (by decide : 3≤6) hd hcent box7 (box7 1) 0 (by norm_num [box7]) le_rfl
      hcap hlin (by simpa using norm_nonneg (F.coeff 5))
      φ γ θ phase gamma i j k a (by rfl) hθ fphase kphase t pair ht h hh
    have eqbad (h : ℝ) : (¬(realHasseSlice F 1 (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) =
      (let G := Polynomial.C ((7:ℂ)⁻¹) * hasseDeriv 1 (F.comp (Polynomial.C (Complex.exp ((θ:ℂ)*Complex.I))*Polynomial.X))
       let P := taylor ((h:ℂ)*Complex.I) G
       let S : ℝ[X] := Polynomial.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
       ¬ S.Splits) := by simp [realHasseSlice,rotatedHasseSlice,EHP.imaginaryPart,hd]
    constructor
    · intro h hh
      have ht : 0<(W i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have hy : |h|≤A i := by rw [abs_of_pos hh.1]; exact hh.2
      have hneg : |-h|≤A i := by rwa [abs_neg]
      rw [←eqbad h,←eqbad (-h)]
      exact ⟨useTest (W i).1 false ((checked i).2.1 ht) h hy,
        useTest (W i).1 false ((checked i).2.1 ht) (-h) hneg⟩
    · intro h hh
      have hp' : 0<h := (pos i hi).1.trans_lt hh.1
      have ht : 0<(W i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hp')
      have hy : |h|≤C i := by rw [abs_of_pos hp']; exact hh.2
      rw [←eqbad h,←eqbad (-h)]
      exact useTest (W i).2 true ((checked i).2.2 ht) h hy
  · have hs : (10128:ℝ)≤∑ i ∈ Finset.range 168,(((W i).1:ℝ)+(W i).2) := by
      exact_mod_cast area
    calc
      _ ≤ (Real.pi/168)*((∑ i∈Finset.range 168,(((W i).1:ℝ)+(W i).2))/256) := by gcongr
      _ = _ := by simp [A,C,g,grid7,←add_div,Finset.sum_div]
