import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired


namespace EHP
open Polynomial Complex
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


end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates


namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magBin (Q : ℕ) (s : IntSpan) : ℕ := s.absLo.toNat*Q/65536
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def productBin (Q : ℕ) (s t : IntSpan) : ℤ := ((s.mul t).lo*(Q:ℤ))/4294967296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem magBin_le (Q : ℕ) (hQ : 0 < Q) (s : IntSpan) (x : ℝ)
    (hx : s.Contains (65536*x)) :
    (magBin Q s:ℝ)/Q  ≤  |x| := by
  have hn : 0 ≤ s.absLo := le_max_left ..
  have habs : (s.absLo:ℝ)  ≤  |65536*x| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at habs
  have hin : magBin Q s * 65536  ≤  s.absLo.toNat*Q := Nat.div_mul_le_self _ _
  have hr : (magBin Q s:ℝ)*65536  ≤  ((s.absLo.toNat:ℕ):ℝ)*Q := by exact_mod_cast hin
  rw [show ((s.absLo.toNat:ℕ):ℝ)=(s.absLo:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn] at hr
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem productBin_le (Q : ℕ) (hQ : 0 < Q) (s t : IntSpan) (x y : ℝ)
    (hx : s.Contains (65536*x)) (hy : t.Contains (65536*y)) :
    (productBin Q s t:ℝ)/Q  ≤  x*y := by
  have hm := (IntSpan.mul_mem hx hy).1
  have hi : productBin Q s t*4294967296  ≤  (s.mul t).lo*(Q:ℤ) := by
    unfold productBin
    omega
  have hr : (productBin Q s t:ℝ)*4294967296  ≤  ((s.mul t).lo:ℝ)*(Q:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

structure Grid where
  count : ℕ
  xDen : ℕ
  yDen : ℕ
  prodDen : ℕ
  heightDen : ℕ

/- Endpoints of both closed phase intervals in units of π/count. -/
structure Phase where
  topStart : ℕ
  topWidth : ℕ
  lowStart : ℕ
  lowWidth : ℕ

structure Bin where
  x : ℕ
  y : ℕ
  prod : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.bin (g : Grid) (n d : ℕ) (b : Phase) (i : ℕ) : Bin :=
  let X := sinBox g.count (n*i) n
  let Y := sinBox g.count (d*i+b.lowStart) (d+b.lowWidth)
  let T := sinBox g.count ((n-2)*i+b.topStart) (n-2+b.topWidth)
  ⟨magBin g.xDen X,magBin g.yDen Y,productBin g.prodDen X T⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def correction {K : Type*} [Field K] [LinearOrder K] (b lo hi A : K) : K :=
  -(2*b*((if 0 ≤ A then lo else hi)*A))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem correction_bound (b lo v hi A actual : ℝ) (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (hlo' : lo ≤ v) (hv : v ≤ hi) (ha : A ≤ actual) :
    -(2*b*(v*actual)) ≤ correction b lo hi A := by
  have pos := hlo.trans hlo'
  have hvA := mul_le_mul_of_nonneg_left ha pos
  unfold correction
  split_ifs with hA
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlo' hA).trans hvA) (by positivity))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_right hv (le_of_not_ge hA)).trans hvA) (by positivity))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.test (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Prop :=
  let B := hasseRatio ℚ (m+d) d (m+d-2)
  hasseGridTest m d caps ((h:ℚ)/g.heightDen) ((s.x:ℚ)/g.xDen)
    (lower*((s.y:ℚ)/g.yDen)) (correction B top (caps (m+d-2)) ((s.prod:ℚ)/g.prodDen)) pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Decidable (g.test m d caps lower top s h pair) := by
  unfold Grid.test hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.valid (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Prop :=
  h.1 ≤ h.2 ∧ (0 < h.1 → g.test m d caps lower top s h.1 false) ∧
    (0 < h.2 → g.test m d caps lower top s h.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Decidable (g.valid m d caps lower top s h) := by
  unfold Grid.valid
  infer_instance

end EHP.Certificates.FineStrip


noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Phase.Contains (b : Phase) (step φ γ : ℝ) : Prop :=
  φ∈Icc ((b.topStart:ℝ)*step) ((b.topStart+b.topWidth:ℕ)*step) ∧
  γ∈Icc ((b.lowStart:ℝ)*step) ((b.lowStart+b.lowWidth:ℕ)*step)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.mass (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (b : Phase) : ℕ :=
  ∑ i ∈ range g.count, let h := height (g.bin n d b i); h.1+h.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_bounds (k i l w : ℕ) (a θ φ : ℝ)
    (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hφ : φ∈Icc ((l:ℝ)*a) ((l+w:ℕ)*a)) :
    (k:ℝ)*θ+φ∈Icc ((k*i+l:ℕ)*a) ((k*i+l+(k+w):ℕ)*a) := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hφ.1
  have hr := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hφ.2
  constructor
  · convert hl using 1 <;> push_cast <;> ring
  · convert hr using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Grid.slice_of_test (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (p : ℂ[X]) (hp : p.Monic) (m d : ℕ)
    (hm : 3 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (caps : ℕ→ℚ)
    (v top : ℚ) (htop₀ : 0 ≤ top)
    (hcap : ∀j,d < j → j ≤ m+d → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (htop : (top:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (phase : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (b : Phase) (phasebox : b.Contains (Real.pi/g.count) φ γ) (i : ℕ)
    (hθ : θ∈Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)))
    (t : ℕ) (pa : Bool) (test : g.test m d caps v top (g.bin (m+d) d b i) t pa)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :
    if pa then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let u := exp ((θ:ℂ)*I)
  let s := g.bin n d b i
  let B := hasseRatio ℚ n d (n-2)
  let magX : ℚ := s.x/g.xDen
  let Y : ℚ := s.y/g.yDen
  let A : ℚ := s.prod/g.prodDen
  have bnd (k start width : ℕ) (β : ℝ)
      (hm' : β∈Icc ((start:ℝ)*(Real.pi/g.count)) ((start+width:ℕ)*(Real.pi/g.count))) :=
    phase_bounds k i start width _ θ β hθ hm'
  have θ₀ := bnd n 0 0 0 (by simp)
  simp only [add_zero] at θ₀
  have tX := sinBox_mem g.count (n*i) n gN _ θ₀.1 θ₀.2
  have tl := bnd d _ _ γ phasebox.2
  have tY := sinBox_mem g.count _ _ gN _ tl.1 tl.2
  have tt := bnd (n-2) _ _ φ phasebox.1
  have tT := sinBox_mem g.count _ _ gN _ tt.1 tt.2
  have castX : (magX:ℝ)=(s.x:ℝ)/g.xDen := by simp [magX]
  have castY : (Y:ℝ)=(s.y:ℝ)/g.yDen := by simp [Y]
  have castA : (A:ℝ)=(s.prod:ℝ)/g.prodDen := by simp [A]
  have lead : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (magX:ℝ) ≤ |(u^n).im| := by rw [lead,castX]; exact magBin_le _ gx _ _ tX
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| := by rw [castY]; exact magBin_le _ gy _ _ tY
  have hY : 0 ≤ (Y:ℝ) := by rw [castY]; positivity
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,low,Rat.cast_mul]
    exact mul_le_mul hlin hy hY (norm_nonneg _)
  have prod : (A:ℝ) ≤ Real.sin ((n:ℝ)*θ)*Real.sin ((n-2:ℕ)*θ+φ) := by
    rw [castA]; exact productBin_le _ ga _ _ _ _ tX tT
  have hB : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,show m-2+d=n-2 by dsimp only [n]; omega,hd,hB,
      show (p.coeff (n-2)*u^(n-2)).im = _ from coefficient_phase_projection _ (n-2) θ φ phase]
  have hcorr : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤ 
      ((correction B top (caps (n-2)) A:ℚ):ℝ) := by
    have cast : ((correction B top (caps (n-2)) A:ℚ):ℝ)=
        correction (B:ℝ) (top:ℝ) (caps (n-2):ℝ) (A:ℝ) := by
      unfold correction
      split_ifs <;> push_cast at * <;> first | rfl | norm_cast at *
    rw [cast,lead,subcoeff]
    convert correction_bound (B:ℝ) (top:ℝ) ‖p.coeff (n-2)‖ _ (A:ℝ) _
      (by rw [hB]; unfold hasseRatio; positivity) (by exact_mod_cast htop₀) htop
      (hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)) prod using 1 <;> ring
  have ok := hasseGridTest_cast m d caps ((t:ℚ)/g.heightDen) magX (v*Y)
    (correction B top (caps (n-2)) A) pa test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _ hcap hh hx hS hcorr pa ok

end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section

def localCheck (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  g.valid m 1 caps v top (g.bin (m+1) 1 b i) (heights i)

instance (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Decidable (localCheck g m caps v top b heights i) := by
  unfold localCheck
  infer_instance

theorem localWitness (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (gh : 0 < g.heightDen)
    (m : ℕ) (hm : 3 ≤ m) (caps : ℕ → ℚ) (v top : ℚ) (htop : 0 ≤ top)
    (b : Phase) (heights : ℕ → ℕ × ℕ) (units : ℕ)
    (checked : ∀ i < g.count, localCheck g m caps v top b heights i)
    (mass : units ≤ ∑ i ∈ range g.count, ((heights i).1+(heights i).2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hcap : ∀ j, 1 < j → j ≤ m+1 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff 1‖) (hsmall : (top:ℝ) ≤ ‖p.coeff (m+1-2)‖)
    (φ γ : ℝ) (phase : p.coeff (m+1-2)=(‖p.coeff (m+1-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff 1*exp ((t:ℂ)*I)).im|=‖p.coeff 1‖*|Real.sin (t+γ)|)
    (hb : b.Contains (Real.pi/g.count) φ γ) :
    ∃ A C : ℕ → ℝ,
      (∀ i < g.count, 0 ≤ A i ∧ A i ≤ C i) ∧
      (let bad := fun θ h : ℝ => ¬(realHasseSlice p 1 (exp ((θ:ℂ)*I)) h).Splits
       ∀ i < g.count, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)),
         (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
         (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
      (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤
        (Real.pi/g.count)*∑ i ∈ range g.count,(A i+C i) := by
  let A (i : ℕ) := ((heights i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((heights i).2:ℝ)/g.heightDen
  have pos (i : ℕ) (hi : i < g.count) : 0 ≤ A i ∧ A i ≤ C i := by
    have h : (heights i).1 ≤ (heights i).2 := (checked i hi).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : g.test m 1 caps v top (g.bin (m+1) 1 b i) t pair)
        (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :=
      g.slice_of_test gN gx gy ga p hp m 1 hm hd hc caps v top htop hcap hlin hsmall
        φ γ θ phase low b hb i hθ t pair ht h hh
    constructor
    · intro h hh
      have ht : 0 < (heights i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have y : |h| ≤ A i := by rw [abs_of_pos hh.1]; exact hh.2
      exact ⟨useTest _ false ((checked i hi).2.1 ht) h y,
        useTest _ false ((checked i hi).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
    · intro h hh
      have hpos : 0 < h := (pos i hi).1.trans_lt hh.1
      have ht : 0 < (heights i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hpos)
      have y : |h| ≤ C i := by rw [abs_of_pos hpos]; exact hh.2
      exact useTest _ true ((checked i hi).2.2 ht) h y
  · have sum : (units:ℝ) ≤ ∑ i ∈ range g.count,(((heights i).1:ℝ)+(heights i).2) := by exact_mod_cast mass
    have h := div_le_div_of_nonneg_right sum (Nat.cast_nonneg g.heightDen : (0:ℝ) ≤ g.heightDen)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [A,C,←add_div,sum_div] using h
end
end EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGrid : Grid := ⟨768,24,24,24,512⟩
def localCaps : ℕ → ℚ
| 2 => 709/1000
  | 3 => 600/1000
  | 4 => 600/1000
  | 6 => 1000/1000
  | _ => 0

def localPhase0 : Phase := ⟨0,64,0,12⟩
def localArray0 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,25⟩,⟨9,25⟩,⟨9,28⟩,⟨9,31⟩,⟨9,31⟩,⟨9,33⟩,⟨9,33⟩,⟨9,36⟩,⟨9,36⟩,⟨9,38⟩,⟨9,38⟩,⟨19,49⟩,⟨19,49⟩,⟨19,52⟩,⟨19,52⟩,⟨19,55⟩,⟨19,55⟩,⟨19,57⟩,⟨19,57⟩,⟨19,60⟩,⟨27,67⟩,⟨27,67⟩,⟨27,70⟩,⟨27,70⟩,⟨28,73⟩,⟨28,73⟩,⟨28,73⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,78⟩,⟨28,78⟩,⟨36,85⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,91⟩,⟨36,91⟩,⟨36,91⟩,⟨44,97⟩,⟨44,97⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨58,110⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨57,98⟩,⟨63,102⟩,⟨63,102⟩,⟨62,98⟩,⟨62,98⟩,⟨62,98⟩,⟨62,93⟩,⟨62,93⟩,⟨62,93⟩,⟨61,89⟩,⟨61,89⟩,⟨63,87⟩,⟨63,87⟩,⟨63,87⟩,⟨62,83⟩,⟨62,83⟩,⟨60,78⟩,⟨60,78⟩,⟨58,74⟩,⟨58,74⟩,⟨55,69⟩,⟨55,69⟩,⟨55,66⟩,⟨55,66⟩,⟨52,61⟩,⟨52,61⟩,⟨48,56⟩,⟨48,56⟩,⟨45,51⟩,⟨45,51⟩,⟨41,46⟩,⟨37,40⟩,⟨37,40⟩,⟨32,35⟩,⟨33,35⟩,⟨28,30⟩,⟨28,30⟩,⟨22,23⟩,⟨16,17⟩,⟨16,17⟩,⟨9,9⟩,⟨9,9⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨18,22⟩,⟨22,27⟩,⟨22,27⟩,⟨31,37⟩,⟨31,37⟩,⟨34,41⟩,⟨34,41⟩,⟨41,50⟩,⟨41,50⟩,⟨46,57⟩,⟨46,57⟩,⟨51,63⟩,⟨51,63⟩,⟨56,69⟩,⟨56,69⟩,⟨61,76⟩,⟨61,76⟩,⟨61,76⟩,⟨67,84⟩,⟨67,84⟩,⟨71,90⟩,⟨71,90⟩,⟨71,90⟩,⟨74,96⟩,⟨74,96⟩,⟨75,98⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨84,111⟩,⟨86,113⟩,⟨86,113⟩,⟨86,113⟩,⟨87,114⟩,⟨90,120⟩,⟨90,120⟩,⟨91,121⟩,⟨91,121⟩,⟨94,123⟩,⟨97,130⟩,⟨97,130⟩,⟨97,130⟩,⟨98,132⟩,⟨98,132⟩,⟨98,132⟩,⟨99,133⟩,⟨99,133⟩,⟨100,134⟩,⟨100,134⟩,⟨100,134⟩,⟨101,136⟩,⟨101,136⟩,⟨101,136⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨102,132⟩,⟨102,132⟩,⟨102,132⟩,⟨102,132⟩,⟨102,132⟩,⟨100,127⟩,⟨100,127⟩,⟨100,127⟩,⟨100,127⟩,⟨102,129⟩,⟨100,123⟩,⟨100,123⟩,⟨100,123⟩,⟨97,118⟩,⟨97,118⟩,⟨97,118⟩,⟨94,113⟩,⟨94,113⟩,⟨94,113⟩,⟨90,107⟩,⟨90,107⟩,⟨87,102⟩,⟨87,102⟩,⟨87,102⟩,⟨83,97⟩,⟨83,97⟩,⟨80,91⟩,⟨81,92⟩,⟨77,87⟩,⟨77,87⟩,⟨73,81⟩,⟨73,81⟩,⟨68,75⟩,⟨68,75⟩,⟨64,70⟩,⟨64,70⟩,⟨59,64⟩,⟨59,64⟩,⟨54,58⟩,⟨54,58⟩,⟨49,52⟩,⟨44,46⟩,⟨44,46⟩,⟨38,40⟩,⟨38,40⟩,⟨32,33⟩,⟨32,33⟩,⟨26,26⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨17,20⟩,⟨5,8⟩,⟨24,28⟩,⟨17,21⟩,⟨30,35⟩,⟨25,30⟩,⟨36,42⟩,⟨31,37⟩,⟨41,48⟩,⟨37,44⟩,⟨46,54⟩,⟨43,50⟩,⟨51,59⟩,⟨48,56⟩,⟨55,65⟩,⟨52,62⟩,⟨59,71⟩,⟨57,68⟩,⟨57,68⟩,⟨63,76⟩,⟨61,74⟩,⟨67,82⟩,⟨65,79⟩,⟨65,79⟩,⟨71,87⟩,⟨71,87⟩,⟨71,87⟩,⟨77,94⟩,⟨75,92⟩,⟨75,92⟩,⟨81,100⟩,⟨81,100⟩,⟨79,98⟩,⟨79,98⟩,⟨79,98⟩,⟨85,105⟩,⟨85,105⟩,⟨83,104⟩,⟨83,104⟩,⟨83,104⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨91,114⟩,⟨91,114⟩,⟨91,114⟩,⟨91,114⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨94,118⟩,⟨89,111⟩,⟨91,112⟩,⟨91,112⟩,⟨92,114⟩,⟨92,114⟩,⟨87,107⟩,⟨89,109⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨86,102⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨21,22⟩,⟨12,13⟩,⟨24,26⟩,⟨24,26⟩,⟨28,30⟩,⟨28,30⟩,⟨37,39⟩,⟨40,44⟩,⟨40,44⟩,⟨44,48⟩,⟨44,48⟩,⟨48,53⟩,⟨48,53⟩,⟨55,61⟩,⟨52,58⟩,⟨59,66⟩,⟨56,63⟩,⟨60,68⟩,⟨60,68⟩,⟨66,75⟩,⟨64,73⟩,⟨68,78⟩,⟨68,78⟩,⟨72,83⟩,⟨72,83⟩,⟨69,81⟩,⟨75,88⟩,⟨73,86⟩,⟨77,92⟩,⟨75,90⟩,⟨75,90⟩,⟨79,95⟩,⟨79,95⟩,⟨77,93⟩,⟨82,100⟩,⟨81,98⟩,⟨81,98⟩,⟨84,104⟩,⟨84,104⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨86,107⟩,⟨86,107⟩,⟨85,105⟩,⟨85,105⟩,⟨83,104⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨83,104⟩,⟨83,104⟩,⟨83,104⟩,⟨82,104⟩,⟨82,104⟩,⟨77,96⟩,⟨77,96⟩,⟨77,96⟩,⟨79,98⟩,⟨79,98⟩,⟨73,91⟩,⟨73,91⟩,⟨75,93⟩,⟨69,85⟩,⟨69,85⟩,⟨71,87⟩,⟨65,79⟩,⟨65,79⟩,⟨67,82⟩,⟨61,74⟩,⟨63,76⟩,⟨57,68⟩,⟨57,68⟩,⟨59,71⟩,⟨52,62⟩,⟨55,65⟩,⟨48,56⟩,⟨51,59⟩,⟨43,50⟩,⟨44,52⟩,⟨36,42⟩,⟨39,46⟩,⟨30,35⟩,⟨34,40⟩,⟨23,28⟩,⟨29,34⟩,⟨15,19⟩,⟨23,27⟩,⟨0,1⟩,⟨15,18⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,11⟩,⟨10,11⟩,⟨18,19⟩,⟨18,19⟩,⟨25,26⟩,⟨32,33⟩,⟨32,33⟩,⟨38,40⟩,⟨38,40⟩,⟨44,46⟩,⟨44,46⟩,⟨49,52⟩,⟨54,58⟩,⟨53,58⟩,⟨58,63⟩,⟨58,63⟩,⟨63,69⟩,⟨63,69⟩,⟨67,75⟩,⟨67,75⟩,⟨72,80⟩,⟨72,80⟩,⟨76,86⟩,⟨76,86⟩,⟨80,91⟩,⟨80,91⟩,⟨83,97⟩,⟨83,97⟩,⟨87,102⟩,⟨87,102⟩,⟨87,102⟩,⟨88,106⟩,⟨88,106⟩,⟨91,111⟩,⟨91,111⟩,⟨91,111⟩,⟨94,116⟩,⟨94,116⟩,⟨94,116⟩,⟨97,122⟩,⟨97,122⟩,⟨97,122⟩,⟨100,127⟩,⟨100,127⟩,⟨100,127⟩,⟨99,126⟩,⟨96,124⟩,⟨98,129⟩,⟨97,128⟩,⟨97,128⟩,⟨96,126⟩,⟨96,126⟩,⟨98,132⟩,⟨97,130⟩,⟨97,130⟩,⟨97,130⟩,⟨96,129⟩,⟨96,129⟩,⟨95,127⟩,⟨95,127⟩,⟨95,127⟩,⟨91,124⟩,⟨91,124⟩,⟨90,122⟩,⟨90,122⟩,⟨90,122⟩,⟨89,121⟩,⟨89,121⟩,⟨88,119⟩,⟨88,119⟩,⟨88,119⟩,⟨86,118⟩,⟨84,112⟩,⟨80,109⟩,⟨80,109⟩,⟨79,108⟩,⟨79,108⟩,⟨76,102⟩,⟨76,102⟩,⟨75,100⟩,⟨75,100⟩,⟨75,100⟩,⟨71,94⟩,⟨71,94⟩,⟨71,94⟩,⟨67,88⟩,⟨66,86⟩,⟨66,86⟩,⟨59,77⟩,⟨59,77⟩,⟨59,77⟩,⟨54,71⟩,⟨54,71⟩,⟨51,66⟩,⟨51,66⟩,⟨51,66⟩,⟨46,59⟩,⟨46,59⟩,⟨40,51⟩,⟨40,51⟩,⟨34,44⟩,⟨34,44⟩,⟨27,35⟩,⟨27,35⟩,⟨22,30⟩,⟨22,30⟩,⟨9,15⟩,⟨17,24⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,9⟩,⟨9,9⟩,⟨16,16⟩,⟨16,16⟩,⟨22,23⟩,⟨27,29⟩,⟨27,29⟩,⟨32,35⟩,⟨31,34⟩,⟨35,39⟩,⟨35,39⟩,⟨39,45⟩,⟨43,50⟩,⟨43,50⟩,⟨47,55⟩,⟨47,55⟩,⟨50,60⟩,⟨50,60⟩,⟨53,64⟩,⟨50,63⟩,⟨52,67⟩,⟨52,67⟩,⟨54,72⟩,⟨54,72⟩,⟨56,76⟩,⟨56,76⟩,⟨58,81⟩,⟨58,81⟩,⟨59,85⟩,⟨55,82⟩,⟨55,82⟩,⟨55,86⟩,⟨55,86⟩,⟨56,90⟩,⟨56,90⟩,⟨56,90⟩,⟨57,94⟩,⟨57,94⟩,⟨57,94⟩,⟨57,98⟩,⟨57,98⟩,⟨51,95⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,102⟩,⟨51,102⟩,⟨51,102⟩,⟨44,97⟩,⟨44,97⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨44,100⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨28,86⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,78⟩,⟨19,69⟩,⟨19,69⟩,⟨19,67⟩,⟨19,67⟩,⟨19,67⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨19,62⟩,⟨9,51⟩,⟨9,49⟩,⟨9,49⟩,⟨9,49⟩,⟨9,47⟩,⟨9,47⟩,⟨9,45⟩,⟨9,45⟩,⟨9,43⟩,⟨9,43⟩,⟨9,41⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights0 (i : ℕ) : ℕ×ℕ := localArray0[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked0_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 (736+i.val) := by decide +kernel

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,64,12,12⟩
def localArray1 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨5,6⟩,⟨5,6⟩,⟨7,10⟩,⟨7,10⟩,⟨9,14⟩,⟨9,18⟩,⟨9,18⟩,⟨9,21⟩,⟨16,25⟩,⟨17,29⟩,⟨17,29⟩,⟨18,32⟩,⟨18,36⟩,⟨18,36⟩,⟨18,39⟩,⟨18,39⟩,⟨18,43⟩,⟨26,47⟩,⟨27,50⟩,⟨27,50⟩,⟨27,54⟩,⟨27,54⟩,⟨27,57⟩,⟨27,57⟩,⟨27,60⟩,⟨27,60⟩,⟨27,64⟩,⟨27,64⟩,⟨27,67⟩,⟨35,72⟩,⟨35,72⟩,⟨36,75⟩,⟨36,75⟩,⟨36,79⟩,⟨36,79⟩,⟨36,79⟩,⟨36,82⟩,⟨36,82⟩,⟨44,87⟩,⟨44,90⟩,⟨44,90⟩,⟨44,90⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,97⟩,⟨44,97⟩,⟨44,97⟩,⟨51,102⟩,⟨51,102⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨51,105⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨65,114⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨69,109⟩,⟨69,105⟩,⟨69,105⟩,⟨69,105⟩,⟨68,100⟩,⟨68,100⟩,⟨68,100⟩,⟨66,96⟩,⟨66,96⟩,⟨66,96⟩,⟨65,92⟩,⟨69,94⟩,⟨67,89⟩,⟨67,89⟩,⟨67,89⟩,⟨65,85⟩,⟨65,85⟩,⟨63,80⟩,⟨63,80⟩,⟨61,75⟩,⟨61,75⟩,⟨58,71⟩,⟨58,71⟩,⟨57,67⟩,⟨57,67⟩,⟨54,62⟩,⟨54,62⟩,⟨50,57⟩,⟨50,57⟩,⟨46,52⟩,⟨46,52⟩,⟨42,47⟩,⟨38,41⟩,⟨38,41⟩,⟨33,35⟩,⟨34,36⟩,⟨28,30⟩,⟨28,30⟩,⟨23,24⟩,⟨17,17⟩,⟨17,17⟩,⟨9,10⟩,⟨9,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,24⟩,⟨20,24⟩,⟨24,29⟩,⟨24,29⟩,⟨33,39⟩,⟨33,39⟩,⟨36,43⟩,⟨36,43⟩,⟨43,51⟩,⟨43,51⟩,⟨48,59⟩,⟨48,59⟩,⟨51,63⟩,⟨51,63⟩,⟨56,69⟩,⟨58,71⟩,⟨63,78⟩,⟨63,78⟩,⟨63,78⟩,⟨69,86⟩,⟨69,86⟩,⟨73,92⟩,⟨73,92⟩,⟨73,92⟩,⟨77,98⟩,⟨77,98⟩,⟨78,100⟩,⟨84,107⟩,⟨84,107⟩,⟨84,107⟩,⟨87,113⟩,⟨89,115⟩,⟨89,115⟩,⟨89,115⟩,⟨90,116⟩,⟨93,122⟩,⟨93,122⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨97,130⟩,⟨97,130⟩,⟨100,132⟩,⟨101,134⟩,⟨101,134⟩,⟨101,134⟩,⟨102,135⟩,⟨102,135⟩,⟨103,136⟩,⟨103,136⟩,⟨103,136⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨104,138⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨105,134⟩,⟨105,134⟩,⟨105,134⟩,⟨105,134⟩,⟨105,134⟩,⟨102,129⟩,⟨102,129⟩,⟨102,129⟩,⟨102,129⟩,⟨102,129⟩,⟨100,123⟩,⟨100,123⟩,⟨100,123⟩,⟨97,118⟩,⟨97,118⟩,⟨99,119⟩,⟨96,114⟩,⟨96,114⟩,⟨96,114⟩,⟨92,109⟩,⟨92,109⟩,⟨89,103⟩,⟨89,103⟩,⟨89,103⟩,⟨85,98⟩,⟨85,98⟩,⟨81,92⟩,⟨81,92⟩,⟨77,87⟩,⟨77,87⟩,⟨73,81⟩,⟨73,81⟩,⟨68,75⟩,⟨69,76⟩,⟨65,71⟩,⟨65,71⟩,⟨60,65⟩,⟨60,65⟩,⟨55,59⟩,⟨55,59⟩,⟨50,53⟩,⟨44,47⟩,⟨44,47⟩,⟨38,40⟩,⟨38,40⟩,⟨32,33⟩,⟨32,33⟩,⟨26,26⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨17,20⟩,⟨5,8⟩,⟨24,28⟩,⟨17,21⟩,⟨30,35⟩,⟨25,30⟩,⟨36,42⟩,⟨31,37⟩,⟨41,48⟩,⟨37,44⟩,⟨46,54⟩,⟨43,50⟩,⟨51,59⟩,⟨49,58⟩,⟨57,66⟩,⟨54,64⟩,⟨61,72⟩,⟨59,70⟩,⟨59,70⟩,⟨65,78⟩,⟨63,75⟩,⟨69,83⟩,⟨67,81⟩,⟨67,81⟩,⟨73,89⟩,⟨71,87⟩,⟨71,87⟩,⟨77,94⟩,⟨75,92⟩,⟨75,92⟩,⟨81,100⟩,⟨81,100⟩,⟨79,98⟩,⟨79,98⟩,⟨79,98⟩,⟨85,105⟩,⟨85,105⟩,⟨83,104⟩,⟨83,104⟩,⟨83,104⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨91,114⟩,⟨91,114⟩,⟨91,114⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨91,112⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨90,109⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨86,102⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨21,22⟩,⟨12,13⟩,⟨24,26⟩,⟨24,26⟩,⟨28,30⟩,⟨28,30⟩,⟨37,39⟩,⟨40,44⟩,⟨40,44⟩,⟨44,48⟩,⟨44,48⟩,⟨48,53⟩,⟨48,53⟩,⟨55,61⟩,⟨52,58⟩,⟨59,66⟩,⟨55,62⟩,⟨59,67⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨66,77⟩,⟨66,77⟩,⟨70,82⟩,⟨70,82⟩,⟨68,79⟩,⟨74,87⟩,⟨72,84⟩,⟨77,92⟩,⟨75,90⟩,⟨75,90⟩,⟨79,95⟩,⟨79,95⟩,⟨77,93⟩,⟨82,100⟩,⟨81,98⟩,⟨81,98⟩,⟨84,104⟩,⟨84,104⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨86,107⟩,⟨86,107⟩,⟨85,105⟩,⟨85,105⟩,⟨83,104⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨81,102⟩,⟨81,102⟩,⟨81,102⟩,⟨82,104⟩,⟨82,104⟩,⟨77,96⟩,⟨77,96⟩,⟨77,96⟩,⟨79,98⟩,⟨79,98⟩,⟨73,91⟩,⟨73,91⟩,⟨75,93⟩,⟨69,85⟩,⟨69,85⟩,⟨71,87⟩,⟨65,79⟩,⟨63,78⟩,⟨65,80⟩,⟨59,72⟩,⟨62,74⟩,⟨55,66⟩,⟨55,66⟩,⟨57,69⟩,⟨50,61⟩,⟨53,63⟩,⟨46,55⟩,⟨49,58⟩,⟨41,49⟩,⟨44,52⟩,⟨36,42⟩,⟨39,46⟩,⟨30,35⟩,⟨34,40⟩,⟨23,28⟩,⟨29,34⟩,⟨15,19⟩,⟨23,27⟩,⟨0,1⟩,⟨13,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,11⟩,⟨10,10⟩,⟨18,19⟩,⟨18,19⟩,⟨25,26⟩,⟨31,33⟩,⟨31,33⟩,⟨37,39⟩,⟨37,39⟩,⟨43,46⟩,⟨43,46⟩,⟨48,52⟩,⟨53,58⟩,⟨53,58⟩,⟨58,63⟩,⟨58,63⟩,⟨63,69⟩,⟨63,69⟩,⟨67,75⟩,⟨66,74⟩,⟨70,79⟩,⟨70,79⟩,⟨74,85⟩,⟨74,85⟩,⟨78,90⟩,⟨78,90⟩,⟨82,95⟩,⟨82,95⟩,⟨85,101⟩,⟨85,101⟩,⟨85,101⟩,⟨88,106⟩,⟨88,106⟩,⟨91,111⟩,⟨89,110⟩,⟨89,110⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨94,120⟩,⟨94,120⟩,⟨94,120⟩,⟨97,125⟩,⟨97,125⟩,⟨97,125⟩,⟨96,124⟩,⟨96,124⟩,⟨98,129⟩,⟨97,128⟩,⟨94,126⟩,⟨93,124⟩,⟨93,124⟩,⟨95,129⟩,⟨94,128⟩,⟨94,128⟩,⟨94,128⟩,⟨93,127⟩,⟨93,127⟩,⟨92,125⟩,⟨92,125⟩,⟨92,125⟩,⟨87,121⟩,⟨87,121⟩,⟨86,120⟩,⟨86,120⟩,⟨86,120⟩,⟨85,118⟩,⟨85,118⟩,⟨84,117⟩,⟨84,117⟩,⟨84,117⟩,⟨83,115⟩,⟨80,109⟩,⟨80,109⟩,⟨80,109⟩,⟨79,108⟩,⟨76,105⟩,⟨73,100⟩,⟨73,100⟩,⟨71,98⟩,⟨71,98⟩,⟨71,98⟩,⟨68,92⟩,⟨68,92⟩,⟨68,92⟩,⟨64,86⟩,⟨63,84⟩,⟨63,84⟩,⟨55,75⟩,⟨55,75⟩,⟨55,75⟩,⟨51,68⟩,⟨51,68⟩,⟨49,64⟩,⟨49,64⟩,⟨49,64⟩,⟨43,57⟩,⟨43,57⟩,⟨37,49⟩,⟨37,49⟩,⟨31,42⟩,⟨31,42⟩,⟨24,32⟩,⟨24,32⟩,⟨19,27⟩,⟨19,27⟩,⟨4,9⟩,⟨14,20⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,9⟩,⟨9,9⟩,⟨15,16⟩,⟨15,16⟩,⟨21,22⟩,⟨26,28⟩,⟨26,28⟩,⟨30,33⟩,⟨30,33⟩,⟨34,38⟩,⟨34,38⟩,⟨38,44⟩,⟨41,49⟩,⟨41,49⟩,⟨45,53⟩,⟨45,53⟩,⟨47,58⟩,⟨45,56⟩,⟨47,61⟩,⟨47,61⟩,⟨49,65⟩,⟨49,65⟩,⟨51,70⟩,⟨51,70⟩,⟨52,74⟩,⟨52,74⟩,⟨53,78⟩,⟨53,78⟩,⟨55,82⟩,⟨49,79⟩,⟨49,79⟩,⟨50,83⟩,⟨50,83⟩,⟨50,87⟩,⟨50,87⟩,⟨50,87⟩,⟨50,91⟩,⟨50,91⟩,⟨44,87⟩,⟨44,90⟩,⟨44,90⟩,⟨44,90⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,94⟩,⟨44,97⟩,⟨44,97⟩,⟨44,97⟩,⟨36,91⟩,⟨36,91⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨36,94⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨19,75⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨9,56⟩,⟨9,56⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights1 (i : ℕ) : ℕ×ℕ := localArray1[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked1_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 (736+i.val) := by decide +kernel

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,32,24,12⟩
def localArray2 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,7⟩,⟨10,12⟩,⟨10,12⟩,⟨13,16⟩,⟨18,23⟩,⟨18,23⟩,⟨21,27⟩,⟨21,27⟩,⟨23,31⟩,⟨23,31⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨33,50⟩,⟨34,54⟩,⟨34,54⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨35,61⟩,⟨35,65⟩,⟨35,65⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨43,80⟩,⟨43,83⟩,⟨43,83⟩,⟨43,83⟩,⟨44,87⟩,⟨44,87⟩,⟨50,91⟩,⟨51,95⟩,⟨51,95⟩,⟨51,95⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨74,112⟩,⟨74,112⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨72,103⟩,⟨72,103⟩,⟨72,103⟩,⟨71,98⟩,⟨71,98⟩,⟨71,98⟩,⟨69,94⟩,⟨73,96⟩,⟨71,91⟩,⟨71,91⟩,⟨71,91⟩,⟨68,87⟩,⟨68,87⟩,⟨66,82⟩,⟨66,82⟩,⟨63,77⟩,⟨63,77⟩,⟨60,72⟩,⟨60,72⟩,⟨59,68⟩,⟨59,68⟩,⟨55,63⟩,⟨55,63⟩,⟨51,58⟩,⟨51,58⟩,⟨47,53⟩,⟨47,53⟩,⟨43,47⟩,⟨39,42⟩,⟨39,42⟩,⟨34,36⟩,⟨34,37⟩,⟨29,31⟩,⟨29,31⟩,⟨23,24⟩,⟨17,17⟩,⟨17,17⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,1⟩,⟨20,24⟩,⟨20,24⟩,⟨24,29⟩,⟨26,31⟩,⟨34,40⟩,⟨34,40⟩,⟨38,45⟩,⟨38,45⟩,⟨44,53⟩,⟨44,53⟩,⟨50,60⟩,⟨50,60⟩,⟨56,67⟩,⟨56,67⟩,⟨61,74⟩,⟨63,75⟩,⟨65,79⟩,⟨67,82⟩,⟨67,82⟩,⟨72,88⟩,⟨72,88⟩,⟨76,94⟩,⟨76,94⟩,⟨76,94⟩,⟨79,100⟩,⟨79,100⟩,⟨81,102⟩,⟨84,107⟩,⟨84,107⟩,⟨84,107⟩,⟨90,115⟩,⟨91,117⟩,⟨91,117⟩,⟨91,117⟩,⟨93,118⟩,⟨96,124⟩,⟨96,124⟩,⟨96,124⟩,⟨97,125⟩,⟨97,125⟩,⟨100,132⟩,⟨100,132⟩,⟨100,132⟩,⟨101,134⟩,⟨101,134⟩,⟨105,137⟩,⟨105,137⟩,⟨105,137⟩,⟨106,138⟩,⟨106,138⟩,⟨106,138⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨105,134⟩,⟨105,134⟩,⟨105,134⟩,⟨108,136⟩,⟨108,136⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨102,125⟩,⟨102,125⟩,⟨102,125⟩,⟨99,119⟩,⟨99,119⟩,⟨99,119⟩,⟨96,114⟩,⟨96,114⟩,⟨96,114⟩,⟨92,109⟩,⟨92,109⟩,⟨90,104⟩,⟨90,104⟩,⟨90,104⟩,⟨86,99⟩,⟨86,99⟩,⟨82,93⟩,⟨82,93⟩,⟨78,88⟩,⟨78,88⟩,⟨74,82⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,71⟩,⟨65,71⟩,⟨60,65⟩,⟨60,65⟩,⟨55,59⟩,⟨55,59⟩,⟨50,53⟩,⟨44,47⟩,⟨44,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨17,20⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨49,58⟩,⟨57,66⟩,⟨54,64⟩,⟨61,72⟩,⟨59,70⟩,⟨59,70⟩,⟨65,78⟩,⟨63,75⟩,⟨69,83⟩,⟨67,81⟩,⟨67,81⟩,⟨73,89⟩,⟨71,87⟩,⟨71,87⟩,⟨77,94⟩,⟨75,92⟩,⟨75,92⟩,⟨81,100⟩,⟨81,100⟩,⟨79,98⟩,⟨79,98⟩,⟨79,98⟩,⟨85,105⟩,⟨85,105⟩,⟨83,104⟩,⟨83,104⟩,⟨83,104⟩,⟨88,111⟩,⟨88,111⟩,⟨88,111⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,7⟩,⟨7,8⟩,⟨21,22⟩,⟨21,22⟩,⟨30,32⟩,⟨24,26⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨67,76⟩,⟨67,76⟩,⟨71,81⟩,⟨71,81⟩,⟨74,86⟩,⟨74,86⟩,⟨72,84⟩,⟨77,91⟩,⟨76,89⟩,⟨81,96⟩,⟨79,94⟩,⟨79,94⟩,⟨82,99⟩,⟨82,99⟩,⟨81,97⟩,⟨86,104⟩,⟨84,102⟩,⟨84,102⟩,⟨87,107⟩,⟨87,107⟩,⟨87,107⟩,⟨86,105⟩,⟨86,105⟩,⟨89,111⟩,⟨89,111⟩,⟨89,111⟩,⟨88,109⟩,⟨85,107⟩,⟨89,112⟩,⟨89,112⟩,⟨89,112⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨81,102⟩,⟨81,102⟩,⟨81,102⟩,⟨82,104⟩,⟨82,104⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨65,80⟩,⟨59,72⟩,⟨62,74⟩,⟨55,66⟩,⟨55,66⟩,⟨57,69⟩,⟨50,61⟩,⟨53,63⟩,⟨46,55⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨13,17⟩,⟨21,25⟩,⟨0,0⟩,⟨13,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,19⟩,⟨18,19⟩,⟨25,26⟩,⟨31,33⟩,⟨31,33⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,45⟩,⟨48,51⟩,⟨53,57⟩,⟨53,57⟩,⟨57,63⟩,⟨57,63⟩,⟨62,68⟩,⟨62,68⟩,⟨66,74⟩,⟨66,74⟩,⟨70,79⟩,⟨70,79⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨76,89⟩,⟨80,94⟩,⟨80,94⟩,⟨83,99⟩,⟨83,99⟩,⟨83,99⟩,⟨86,104⟩,⟨86,104⟩,⟨89,110⟩,⟨89,110⟩,⟨89,110⟩,⟨92,115⟩,⟨89,113⟩,⟨89,113⟩,⟨92,118⟩,⟨92,118⟩,⟨92,118⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨96,129⟩,⟨96,129⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨94,131⟩,⟨93,130⟩,⟨93,130⟩,⟨93,130⟩,⟨92,129⟩,⟨92,129⟩,⟨92,129⟩,⟨91,127⟩,⟨91,127⟩,⟨90,126⟩,⟨90,126⟩,⟨89,124⟩,⟨86,122⟩,⟨86,122⟩,⟨85,120⟩,⟨85,120⟩,⟨85,120⟩,⟨84,119⟩,⟨84,119⟩,⟨84,119⟩,⟨80,112⟩,⟨80,112⟩,⟨80,112⟩,⟨79,110⟩,⟨76,108⟩,⟨73,102⟩,⟨72,101⟩,⟨72,101⟩,⟨72,101⟩,⟨72,101⟩,⟨69,95⟩,⟨68,93⟩,⟨68,93⟩,⟨65,87⟩,⟨65,87⟩,⟨65,87⟩,⟨58,79⟩,⟨58,79⟩,⟨58,79⟩,⟨54,73⟩,⟨54,73⟩,⟨50,67⟩,⟨50,67⟩,⟨50,67⟩,⟨46,60⟩,⟨46,60⟩,⟨41,53⟩,⟨41,53⟩,⟨32,43⟩,⟨32,43⟩,⟨29,39⟩,⟨29,39⟩,⟨22,30⟩,⟨22,30⟩,⟨18,25⟩,⟨18,25⟩,⟨3,7⟩,⟨3,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,9⟩,⟨9,9⟩,⟨15,16⟩,⟨15,16⟩,⟨21,22⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨46,67⟩,⟨47,71⟩,⟨47,71⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨43,80⟩,⟨43,83⟩,⟨43,83⟩,⟨43,83⟩,⟨44,87⟩,⟨44,87⟩,⟨36,82⟩,⟨36,85⟩,⟨36,85⟩,⟨36,85⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,56⟩,⟨9,56⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,25⟩,⟨9,25⟩,⟨9,21⟩,⟨9,21⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights2 (i : ℕ) : ℕ×ℕ := localArray2[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked2_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 (736+i.val) := by decide +kernel

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨32,32,24,12⟩
def localArray3 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,7⟩,⟨10,12⟩,⟨10,12⟩,⟨13,16⟩,⟨18,23⟩,⟨18,23⟩,⟨21,27⟩,⟨21,27⟩,⟨23,31⟩,⟨23,31⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨33,50⟩,⟨34,54⟩,⟨34,54⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨35,61⟩,⟨35,65⟩,⟨35,65⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨43,80⟩,⟨43,83⟩,⟨43,83⟩,⟨43,83⟩,⟨44,87⟩,⟨44,87⟩,⟨50,91⟩,⟨51,95⟩,⟨51,95⟩,⟨51,95⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨51,98⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,106⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨58,110⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨74,112⟩,⟨74,112⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨72,103⟩,⟨72,103⟩,⟨72,103⟩,⟨71,98⟩,⟨71,98⟩,⟨71,98⟩,⟨69,94⟩,⟨73,96⟩,⟨71,91⟩,⟨71,91⟩,⟨71,91⟩,⟨68,87⟩,⟨68,87⟩,⟨66,82⟩,⟨66,82⟩,⟨63,77⟩,⟨63,77⟩,⟨60,72⟩,⟨60,72⟩,⟨59,68⟩,⟨59,68⟩,⟨55,63⟩,⟨55,63⟩,⟨51,58⟩,⟨51,58⟩,⟨47,53⟩,⟨47,53⟩,⟨43,47⟩,⟨39,42⟩,⟨39,42⟩,⟨34,36⟩,⟨34,37⟩,⟨29,31⟩,⟨29,31⟩,⟨23,24⟩,⟨17,17⟩,⟨17,17⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,12⟩,⟨0,0⟩,⟨15,18⟩,⟨26,30⟩,⟨26,30⟩,⟨29,34⟩,⟨31,36⟩,⟨38,44⟩,⟨38,44⟩,⟨45,52⟩,⟨45,52⟩,⟨50,59⟩,⟨48,56⟩,⟨53,63⟩,⟨53,63⟩,⟨58,70⟩,⟨58,70⟩,⟨63,76⟩,⟨65,78⟩,⟨71,86⟩,⟨71,86⟩,⟨71,86⟩,⟨75,92⟩,⟨75,92⟩,⟨79,98⟩,⟨79,98⟩,⟨79,98⟩,⟨84,105⟩,⟨84,105⟩,⟨84,105⟩,⟨87,111⟩,⟨88,112⟩,⟨88,112⟩,⟨94,120⟩,⟨95,121⟩,⟨95,121⟩,⟨95,121⟩,⟨96,123⟩,⟨99,128⟩,⟨99,128⟩,⟨100,130⟩,⟨100,130⟩,⟨100,130⟩,⟨103,136⟩,⟨103,136⟩,⟨103,136⟩,⟨104,138⟩,⟨104,138⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨105,134⟩,⟨105,134⟩,⟨105,134⟩,⟨108,136⟩,⟨108,136⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨105,130⟩,⟨102,125⟩,⟨102,125⟩,⟨102,125⟩,⟨99,119⟩,⟨99,119⟩,⟨99,119⟩,⟨96,114⟩,⟨96,114⟩,⟨96,114⟩,⟨92,109⟩,⟨92,109⟩,⟨90,104⟩,⟨90,104⟩,⟨90,104⟩,⟨86,99⟩,⟨86,99⟩,⟨82,93⟩,⟨82,93⟩,⟨78,88⟩,⟨78,88⟩,⟨74,82⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,71⟩,⟨65,71⟩,⟨60,65⟩,⟨60,65⟩,⟨55,59⟩,⟨55,59⟩,⟨50,53⟩,⟨44,47⟩,⟨44,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨17,20⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨49,58⟩,⟨57,66⟩,⟨54,64⟩,⟨61,72⟩,⟨59,70⟩,⟨59,70⟩,⟨65,78⟩,⟨63,75⟩,⟨69,83⟩,⟨67,81⟩,⟨67,81⟩,⟨73,89⟩,⟨71,87⟩,⟨71,87⟩,⟨77,94⟩,⟨75,92⟩,⟨75,92⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨86,107⟩,⟨86,107⟩,⟨86,107⟩,⟨86,107⟩,⟨86,107⟩,⟨91,114⟩,⟨91,114⟩,⟨91,114⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨27,27⟩,⟨19,20⟩,⟨19,20⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨21,22⟩,⟨12,13⟩,⟨24,26⟩,⟨24,26⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨68,79⟩,⟨66,77⟩,⟨72,84⟩,⟨70,82⟩,⟨70,82⟩,⟨74,87⟩,⟨74,87⟩,⟨77,92⟩,⟨77,92⟩,⟨75,90⟩,⟨79,95⟩,⟨79,95⟩,⟨79,95⟩,⟨82,100⟩,⟨82,100⟩,⟨81,98⟩,⟨86,105⟩,⟨84,104⟩,⟨84,104⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨86,107⟩,⟨86,107⟩,⟨85,105⟩,⟨82,104⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨81,102⟩,⟨81,102⟩,⟨81,102⟩,⟨82,104⟩,⟨82,104⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨65,80⟩,⟨59,72⟩,⟨62,74⟩,⟨55,66⟩,⟨55,66⟩,⟨57,69⟩,⟨50,61⟩,⟨53,63⟩,⟨46,55⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨13,17⟩,⟨21,25⟩,⟨13,16⟩,⟨13,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,19⟩,⟨18,19⟩,⟨25,26⟩,⟨31,33⟩,⟨31,33⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,45⟩,⟨48,51⟩,⟨53,57⟩,⟨53,57⟩,⟨57,63⟩,⟨57,63⟩,⟨62,68⟩,⟨62,68⟩,⟨66,74⟩,⟨66,74⟩,⟨70,79⟩,⟨70,79⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨76,89⟩,⟨80,94⟩,⟨80,94⟩,⟨83,99⟩,⟨83,99⟩,⟨83,99⟩,⟨86,104⟩,⟨86,104⟩,⟨89,110⟩,⟨89,110⟩,⟨89,110⟩,⟨92,115⟩,⟨89,113⟩,⟨89,113⟩,⟨92,118⟩,⟨92,118⟩,⟨92,118⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨93,122⟩,⟨93,122⟩,⟨95,127⟩,⟨94,126⟩,⟨90,123⟩,⟨90,123⟩,⟨89,122⟩,⟨91,127⟩,⟨90,126⟩,⟨90,126⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨88,123⟩,⟨88,123⟩,⟨88,123⟩,⟨87,121⟩,⟨87,121⟩,⟨86,120⟩,⟨83,117⟩,⟨83,117⟩,⟨82,116⟩,⟨82,116⟩,⟨82,116⟩,⟨81,114⟩,⟨81,114⟩,⟨81,114⟩,⟨77,107⟩,⟨77,107⟩,⟨77,107⟩,⟨76,105⟩,⟨72,103⟩,⟨69,97⟩,⟨69,97⟩,⟨69,97⟩,⟨68,95⟩,⟨68,95⟩,⟨65,89⟩,⟨65,89⟩,⟨65,89⟩,⟨61,83⟩,⟨61,83⟩,⟨61,83⟩,⟨54,75⟩,⟨54,75⟩,⟨54,75⟩,⟨50,68⟩,⟨50,68⟩,⟨46,62⟩,⟨46,62⟩,⟨46,62⟩,⟨40,54⟩,⟨40,54⟩,⟨35,47⟩,⟨38,50⟩,⟨28,39⟩,⟨28,39⟩,⟨20,29⟩,⟨25,34⟩,⟨16,23⟩,⟨16,23⟩,⟨10,17⟩,⟨10,17⟩,⟨0,0⟩,⟨3,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,9⟩,⟨9,9⟩,⟨15,16⟩,⟨15,16⟩,⟨21,22⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨46,67⟩,⟨47,71⟩,⟨47,71⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨43,80⟩,⟨43,83⟩,⟨43,83⟩,⟨43,83⟩,⟨44,87⟩,⟨44,87⟩,⟨36,82⟩,⟨36,85⟩,⟨36,85⟩,⟨36,85⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨36,88⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨28,86⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,56⟩,⟨9,56⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,17⟩,⟨7,17⟩,⟨5,11⟩,⟨5,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights3 (i : ℕ) : ℕ×ℕ := localArray3[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked3_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 (736+i.val) := by decide +kernel

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,32,36,6⟩
def localArray4 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,7⟩,⟨7,7⟩,⟨12,13⟩,⟨12,13⟩,⟨15,18⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨28,38⟩,⟨30,42⟩,⟨30,42⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨40,61⟩,⟨40,61⟩,⟨41,65⟩,⟨41,65⟩,⟨47,71⟩,⟨47,71⟩,⟨48,75⟩,⟨48,75⟩,⟨49,79⟩,⟨49,79⟩,⟨49,79⟩,⟨50,83⟩,⟨50,83⟩,⟨50,87⟩,⟨50,87⟩,⟨56,90⟩,⟨57,94⟩,⟨57,94⟩,⟨57,94⟩,⟨57,98⟩,⟨57,98⟩,⟨57,98⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨79,115⟩,⟨79,115⟩,⟨78,110⟩,⟨78,110⟩,⟨78,110⟩,⟨76,105⟩,⟨76,105⟩,⟨76,105⟩,⟨74,101⟩,⟨74,101⟩,⟨74,101⟩,⟨73,96⟩,⟨76,98⟩,⟨73,93⟩,⟨73,93⟩,⟨73,93⟩,⟨71,88⟩,⟨71,88⟩,⟨68,83⟩,⟨68,83⟩,⟨65,78⟩,⟨65,78⟩,⟨62,73⟩,⟨62,73⟩,⟨61,70⟩,⟨61,70⟩,⟨57,64⟩,⟨57,64⟩,⟨53,59⟩,⟨53,59⟩,⟨49,54⟩,⟨49,54⟩,⟨44,48⟩,⟨39,43⟩,⟨39,43⟩,⟨34,37⟩,⟨35,37⟩,⟨30,31⟩,⟨30,31⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨5,8⟩,⟨21,25⟩,⟨21,25⟩,⟨26,31⟩,⟨27,32⟩,⟨36,42⟩,⟨36,42⟩,⟨40,46⟩,⟨40,46⟩,⟨46,54⟩,⟨46,54⟩,⟨52,62⟩,⟨52,62⟩,⟨58,69⟩,⟨58,69⟩,⟨63,75⟩,⟨63,75⟩,⟨65,79⟩,⟨67,82⟩,⟨69,83⟩,⟨74,89⟩,⟨74,89⟩,⟨78,96⟩,⟨78,96⟩,⟨78,96⟩,⟨82,102⟩,⟨82,102⟩,⟨83,103⟩,⟨87,109⟩,⟨87,109⟩,⟨87,109⟩,⟨90,115⟩,⟨91,117⟩,⟨91,117⟩,⟨94,118⟩,⟨95,120⟩,⟨98,126⟩,⟨98,126⟩,⟨98,126⟩,⟨100,127⟩,⟨100,127⟩,⟨103,134⟩,⟨103,134⟩,⟨103,134⟩,⟨104,136⟩,⟨104,136⟩,⟨105,137⟩,⟨105,137⟩,⟨105,137⟩,⟨109,140⟩,⟨109,140⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨105,130⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨101,121⟩,⟨98,115⟩,⟨98,115⟩,⟨98,115⟩,⟨94,110⟩,⟨94,110⟩,⟨90,104⟩,⟨90,104⟩,⟨90,104⟩,⟨86,99⟩,⟨86,99⟩,⟨82,93⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨49,58⟩,⟨57,66⟩,⟨54,64⟩,⟨61,72⟩,⟨59,70⟩,⟨59,70⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,7⟩,⟨7,8⟩,⟨21,22⟩,⟨21,22⟩,⟨30,32⟩,⟨24,26⟩,⟨33,35⟩,⟨33,35⟩,⟨41,44⟩,⟨44,48⟩,⟨44,48⟩,⟨51,55⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨67,76⟩,⟨67,76⟩,⟨71,81⟩,⟨71,81⟩,⟨74,86⟩,⟨74,86⟩,⟨72,84⟩,⟨77,91⟩,⟨76,89⟩,⟨81,96⟩,⟨79,94⟩,⟨79,94⟩,⟨82,99⟩,⟨82,99⟩,⟨81,97⟩,⟨86,104⟩,⟨84,102⟩,⟨84,102⟩,⟨87,107⟩,⟨87,107⟩,⟨87,107⟩,⟨86,105⟩,⟨86,105⟩,⟨89,111⟩,⟨87,109⟩,⟨87,109⟩,⟨85,107⟩,⟨85,107⟩,⟨89,112⟩,⟨89,112⟩,⟨89,112⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨81,102⟩,⟨81,102⟩,⟨81,102⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨65,80⟩,⟨59,72⟩,⟨62,74⟩,⟨55,66⟩,⟨55,66⟩,⟨57,69⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨13,17⟩,⟨21,25⟩,⟨0,0⟩,⟨13,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨25,26⟩,⟨31,32⟩,⟨31,32⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,45⟩,⟨48,51⟩,⟨53,57⟩,⟨53,57⟩,⟨57,63⟩,⟨57,63⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨65,73⟩,⟨69,78⟩,⟨69,78⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨76,89⟩,⟨80,94⟩,⟨80,94⟩,⟨83,99⟩,⟨83,99⟩,⟨83,99⟩,⟨84,103⟩,⟨84,103⟩,⟨87,108⟩,⟨87,108⟩,⟨87,108⟩,⟨89,113⟩,⟨89,113⟩,⟨89,113⟩,⟨92,118⟩,⟨92,118⟩,⟨92,118⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨91,121⟩,⟨91,121⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨94,131⟩,⟨93,130⟩,⟨93,130⟩,⟨93,130⟩,⟨92,129⟩,⟨92,129⟩,⟨88,126⟩,⟨88,125⟩,⟨88,125⟩,⟨87,123⟩,⟨87,123⟩,⟨86,122⟩,⟨86,122⟩,⟨86,122⟩,⟨85,120⟩,⟨85,120⟩,⟨85,120⟩,⟨84,119⟩,⟨80,116⟩,⟨80,116⟩,⟨77,109⟩,⟨77,109⟩,⟨77,109⟩,⟨76,108⟩,⟨76,108⟩,⟨73,102⟩,⟨72,101⟩,⟨72,101⟩,⟨72,101⟩,⟨72,101⟩,⟨66,93⟩,⟨64,91⟩,⟨64,91⟩,⟨61,85⟩,⟨61,85⟩,⟨61,85⟩,⟨58,79⟩,⟨58,79⟩,⟨58,79⟩,⟨54,73⟩,⟨54,73⟩,⟨50,67⟩,⟨47,64⟩,⟨47,64⟩,⟨43,58⟩,⟨43,58⟩,⟨38,51⟩,⟨38,51⟩,⟨32,43⟩,⟨32,43⟩,⟨29,39⟩,⟨29,39⟩,⟨22,30⟩,⟨22,30⟩,⟨15,21⟩,⟨15,21⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨41,65⟩,⟨41,65⟩,⟨42,68⟩,⟨42,68⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨36,75⟩,⟨36,79⟩,⟨36,79⟩,⟨36,79⟩,⟨36,82⟩,⟨36,82⟩,⟨36,82⟩,⟨36,85⟩,⟨36,85⟩,⟨28,78⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,86⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,43⟩,⟨9,41⟩,⟨9,41⟩,⟨9,38⟩,⟨9,38⟩,⟨9,36⟩,⟨9,36⟩,⟨9,33⟩,⟨9,33⟩,⟨9,31⟩,⟨9,31⟩,⟨18,32⟩,⟨17,29⟩,⟨17,29⟩,⟨16,25⟩,⟨16,25⟩,⟨6,10⟩,⟨6,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights4 (i : ℕ) : ℕ×ℕ := localArray4[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked4_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 (736+i.val) := by decide +kernel

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨0,32,42,6⟩
def localArray5 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨46,67⟩,⟨47,71⟩,⟨47,71⟩,⟨48,75⟩,⟨48,75⟩,⟨49,79⟩,⟨55,82⟩,⟨55,82⟩,⟨55,86⟩,⟨55,86⟩,⟨56,90⟩,⟨56,90⟩,⟨56,90⟩,⟨57,94⟩,⟨57,94⟩,⟨57,94⟩,⟨57,98⟩,⟨57,98⟩,⟨63,102⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨70,113⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨75,116⟩,⟨75,116⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨78,110⟩,⟨78,110⟩,⟨78,110⟩,⟨76,105⟩,⟨80,107⟩,⟨80,107⟩,⟨78,103⟩,⟨78,103⟩,⟨78,103⟩,⟨76,98⟩,⟨76,98⟩,⟨73,93⟩,⟨73,93⟩,⟨73,93⟩,⟨71,88⟩,⟨71,88⟩,⟨71,85⟩,⟨71,85⟩,⟨67,80⟩,⟨67,80⟩,⟨64,75⟩,⟨64,75⟩,⟨61,70⟩,⟨61,70⟩,⟨57,64⟩,⟨57,64⟩,⟨53,59⟩,⟨53,59⟩,⟨50,55⟩,⟨50,55⟩,⟨45,49⟩,⟨40,43⟩,⟨40,43⟩,⟨35,37⟩,⟨35,37⟩,⟨30,31⟩,⟨30,31⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,11⟩,⟨23,27⟩,⟨23,27⟩,⟨27,32⟩,⟨27,32⟩,⟨36,42⟩,⟨36,42⟩,⟨40,46⟩,⟨40,46⟩,⟨46,54⟩,⟨46,54⟩,⟨52,62⟩,⟨52,62⟩,⟨59,70⟩,⟨59,70⟩,⟨65,77⟩,⟨65,77⟩,⟨67,81⟩,⟨69,83⟩,⟨69,83⟩,⟨74,89⟩,⟨74,89⟩,⟨78,96⟩,⟨78,96⟩,⟨78,96⟩,⟨82,102⟩,⟨82,102⟩,⟨83,103⟩,⟨89,111⟩,⟨89,111⟩,⟨89,111⟩,⟨93,117⟩,⟨94,118⟩,⟨94,118⟩,⟨94,118⟩,⟨95,120⟩,⟨98,126⟩,⟨98,126⟩,⟨98,126⟩,⟨100,127⟩,⟨100,127⟩,⟨103,134⟩,⟨103,134⟩,⟨106,136⟩,⟨107,137⟩,⟨107,137⟩,⟨108,139⟩,⟨108,139⟩,⟨108,139⟩,⟨109,140⟩,⟨109,140⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨101,121⟩,⟨98,115⟩,⟨98,115⟩,⟨98,115⟩,⟨94,110⟩,⟨94,110⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,7⟩,⟨7,8⟩,⟨21,22⟩,⟨21,22⟩,⟨30,32⟩,⟨24,26⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨67,76⟩,⟨67,76⟩,⟨71,81⟩,⟨71,81⟩,⟨74,86⟩,⟨74,86⟩,⟨72,84⟩,⟨77,91⟩,⟨76,89⟩,⟨81,96⟩,⟨79,94⟩,⟨79,94⟩,⟨82,99⟩,⟨82,99⟩,⟨81,97⟩,⟨86,104⟩,⟨84,102⟩,⟨84,102⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨84,104⟩,⟨84,104⟩,⟨87,109⟩,⟨87,109⟩,⟨87,109⟩,⟨85,107⟩,⟨85,107⟩,⟨89,112⟩,⟨89,112⟩,⟨89,112⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨10,14⟩,⟨19,23⟩,⟨0,0⟩,⟨11,14⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨25,26⟩,⟨31,32⟩,⟨31,32⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨52,56⟩,⟨56,62⟩,⟨56,62⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨65,73⟩,⟨69,78⟩,⟨69,78⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨75,88⟩,⟨78,93⟩,⟨78,93⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨84,103⟩,⟨84,103⟩,⟨87,108⟩,⟨87,108⟩,⟨87,108⟩,⟨89,113⟩,⟨89,113⟩,⟨89,113⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨92,126⟩,⟨90,129⟩,⟨89,128⟩,⟨89,128⟩,⟨89,128⟩,⟨88,126⟩,⟨88,126⟩,⟨88,126⟩,⟨88,125⟩,⟨88,125⟩,⟨87,123⟩,⟨87,123⟩,⟨86,122⟩,⟨82,119⟩,⟨82,119⟩,⟨81,118⟩,⟨81,118⟩,⟨81,118⟩,⟨80,116⟩,⟨80,116⟩,⟨80,116⟩,⟨77,109⟩,⟨77,109⟩,⟨77,109⟩,⟨76,108⟩,⟨72,105⟩,⟨69,100⟩,⟨68,98⟩,⟨68,98⟩,⟨68,98⟩,⟨68,98⟩,⟨66,93⟩,⟨64,91⟩,⟨64,91⟩,⟨61,85⟩,⟨61,85⟩,⟨61,85⟩,⟨54,77⟩,⟨54,77⟩,⟨54,77⟩,⟨51,71⟩,⟨51,71⟩,⟨47,64⟩,⟨47,64⟩,⟨47,64⟩,⟨43,58⟩,⟨43,58⟩,⟨38,51⟩,⟨38,51⟩,⟨29,40⟩,⟨29,40⟩,⟨26,36⟩,⟨26,36⟩,⟨18,27⟩,⟨18,27⟩,⟨15,21⟩,⟨15,21⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨40,61⟩,⟨40,61⟩,⟨41,65⟩,⟨41,65⟩,⟨42,68⟩,⟨42,68⟩,⟨35,68⟩,⟨35,68⟩,⟨35,72⟩,⟨35,72⟩,⟨35,72⟩,⟨36,75⟩,⟨36,75⟩,⟨36,79⟩,⟨36,79⟩,⟨28,73⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,78⟩,⟨28,78⟩,⟨28,78⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,49⟩,⟨9,47⟩,⟨9,47⟩,⟨9,45⟩,⟨9,45⟩,⟨9,43⟩,⟨9,43⟩,⟨9,41⟩,⟨9,41⟩,⟨9,38⟩,⟨9,38⟩,⟨18,43⟩,⟨18,43⟩,⟨18,39⟩,⟨18,39⟩,⟨18,36⟩,⟨18,36⟩,⟨18,32⟩,⟨17,29⟩,⟨17,29⟩,⟨21,27⟩,⟨21,27⟩,⟨10,13⟩,⟨10,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights5 (i : ℕ) : ℕ×ℕ := localArray5[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked5_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 (736+i.val) := by decide +kernel

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨32,32,36,6⟩
def localArray6 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,7⟩,⟨7,7⟩,⟨12,13⟩,⟨12,13⟩,⟨15,18⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨28,38⟩,⟨30,42⟩,⟨30,42⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨40,61⟩,⟨40,61⟩,⟨41,65⟩,⟨41,65⟩,⟨47,71⟩,⟨47,71⟩,⟨48,75⟩,⟨48,75⟩,⟨49,79⟩,⟨49,79⟩,⟨49,79⟩,⟨50,83⟩,⟨50,83⟩,⟨50,87⟩,⟨50,87⟩,⟨56,90⟩,⟨57,94⟩,⟨57,94⟩,⟨57,94⟩,⟨57,98⟩,⟨57,98⟩,⟨57,98⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨58,102⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨65,114⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨79,115⟩,⟨79,115⟩,⟨78,110⟩,⟨78,110⟩,⟨78,110⟩,⟨76,105⟩,⟨76,105⟩,⟨76,105⟩,⟨74,101⟩,⟨74,101⟩,⟨74,101⟩,⟨73,96⟩,⟨76,98⟩,⟨73,93⟩,⟨73,93⟩,⟨73,93⟩,⟨71,88⟩,⟨71,88⟩,⟨68,83⟩,⟨68,83⟩,⟨65,78⟩,⟨65,78⟩,⟨62,73⟩,⟨62,73⟩,⟨61,70⟩,⟨61,70⟩,⟨57,64⟩,⟨57,64⟩,⟨53,59⟩,⟨53,59⟩,⟨49,54⟩,⟨49,54⟩,⟨44,48⟩,⟨39,43⟩,⟨39,43⟩,⟨34,37⟩,⟨35,37⟩,⟨30,31⟩,⟨30,31⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨12,14⟩,⟨0,0⟩,⟨17,20⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨32,37⟩,⟨40,46⟩,⟨40,46⟩,⟨46,53⟩,⟨46,53⟩,⟨52,60⟩,⟨49,57⟩,⟨55,64⟩,⟨55,64⟩,⟨60,71⟩,⟨60,71⟩,⟨65,78⟩,⟨65,78⟩,⟨71,86⟩,⟨71,86⟩,⟨73,87⟩,⟨77,93⟩,⟨77,93⟩,⟨81,99⟩,⟨81,99⟩,⟨81,99⟩,⟨86,107⟩,⟨86,107⟩,⟨86,107⟩,⟨90,112⟩,⟨91,114⟩,⟨91,114⟩,⟨94,120⟩,⟨95,121⟩,⟨95,121⟩,⟨98,123⟩,⟨99,124⟩,⟨102,130⟩,⟨102,130⟩,⟨103,131⟩,⟨103,131⟩,⟨103,131⟩,⟨106,138⟩,⟨106,138⟩,⟨106,138⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨107,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨108,136⟩,⟨105,130⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨101,121⟩,⟨98,115⟩,⟨98,115⟩,⟨98,115⟩,⟨94,110⟩,⟨94,110⟩,⟨90,104⟩,⟨90,104⟩,⟨90,104⟩,⟨86,99⟩,⟨86,99⟩,⟨82,93⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨49,58⟩,⟨57,66⟩,⟨54,64⟩,⟨61,72⟩,⟨59,70⟩,⟨59,70⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨27,27⟩,⟨19,20⟩,⟨19,20⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨21,22⟩,⟨12,13⟩,⟨24,26⟩,⟨24,26⟩,⟨28,30⟩,⟨28,30⟩,⟨37,39⟩,⟨40,44⟩,⟨40,44⟩,⟨44,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨68,79⟩,⟨66,77⟩,⟨72,84⟩,⟨70,82⟩,⟨70,82⟩,⟨74,87⟩,⟨74,87⟩,⟨77,92⟩,⟨77,92⟩,⟨75,90⟩,⟨79,95⟩,⟨79,95⟩,⟨79,95⟩,⟨82,100⟩,⟨82,100⟩,⟨81,98⟩,⟨86,105⟩,⟨84,104⟩,⟨84,104⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨84,105⟩,⟨84,105⟩,⟨82,104⟩,⟨82,104⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨81,102⟩,⟨81,102⟩,⟨81,102⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨65,80⟩,⟨59,72⟩,⟨62,74⟩,⟨55,66⟩,⟨55,66⟩,⟨57,69⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨13,17⟩,⟨21,25⟩,⟨13,16⟩,⟨13,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨25,26⟩,⟨31,32⟩,⟨31,32⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,45⟩,⟨48,51⟩,⟨53,57⟩,⟨53,57⟩,⟨57,63⟩,⟨57,63⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨65,73⟩,⟨69,78⟩,⟨69,78⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨76,89⟩,⟨80,94⟩,⟨80,94⟩,⟨83,99⟩,⟨83,99⟩,⟨83,99⟩,⟨84,103⟩,⟨84,103⟩,⟨87,108⟩,⟨87,108⟩,⟨87,108⟩,⟨89,113⟩,⟨89,113⟩,⟨89,113⟩,⟨92,118⟩,⟨92,118⟩,⟨92,118⟩,⟨94,123⟩,⟨94,123⟩,⟨94,123⟩,⟨90,120⟩,⟨90,120⟩,⟨91,125⟩,⟨90,123⟩,⟨90,123⟩,⟨90,123⟩,⟨89,122⟩,⟨91,127⟩,⟨90,126⟩,⟨90,126⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨85,120⟩,⟨85,120⟩,⟨85,120⟩,⟨84,119⟩,⟨84,119⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨82,116⟩,⟨82,116⟩,⟨82,116⟩,⟨81,114⟩,⟨77,111⟩,⟨77,111⟩,⟨73,104⟩,⟨73,104⟩,⟨73,104⟩,⟨72,103⟩,⟨72,103⟩,⟨69,97⟩,⟨69,97⟩,⟨69,97⟩,⟨68,95⟩,⟨68,95⟩,⟨61,87⟩,⟨61,87⟩,⟨61,87⟩,⟨58,81⟩,⟨58,81⟩,⟨58,81⟩,⟨54,75⟩,⟨54,75⟩,⟨54,75⟩,⟨50,68⟩,⟨50,68⟩,⟨46,62⟩,⟨42,59⟩,⟨42,59⟩,⟨37,52⟩,⟨37,52⟩,⟨31,44⟩,⟨35,47⟩,⟨28,39⟩,⟨28,39⟩,⟨20,29⟩,⟨25,34⟩,⟨16,23⟩,⟨16,23⟩,⟨6,11⟩,⟨6,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨41,65⟩,⟨41,65⟩,⟨42,68⟩,⟨42,68⟩,⟨42,72⟩,⟨42,72⟩,⟨43,76⟩,⟨43,76⟩,⟨43,76⟩,⟨43,80⟩,⟨36,75⟩,⟨36,79⟩,⟨36,79⟩,⟨36,79⟩,⟨36,82⟩,⟨36,82⟩,⟨36,82⟩,⟨36,85⟩,⟨36,85⟩,⟨28,78⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,83⟩,⟨28,86⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,43⟩,⟨9,41⟩,⟨9,41⟩,⟨9,38⟩,⟨9,38⟩,⟨9,36⟩,⟨9,36⟩,⟨9,33⟩,⟨9,28⟩,⟨8,25⟩,⟨8,25⟩,⟨15,27⟩,⟨13,22⟩,⟨13,22⟩,⟨11,17⟩,⟨11,17⟩,⟨6,10⟩,⟨6,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights6 (i : ℕ) : ℕ×ℕ := localArray6[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked6_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 (736+i.val) := by decide +kernel

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨32,32,42,6⟩
def localArray7 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨46,67⟩,⟨47,71⟩,⟨47,71⟩,⟨48,75⟩,⟨48,75⟩,⟨49,79⟩,⟨55,82⟩,⟨55,82⟩,⟨55,86⟩,⟨55,86⟩,⟨56,90⟩,⟨56,90⟩,⟨56,90⟩,⟨57,94⟩,⟨57,94⟩,⟨57,94⟩,⟨57,98⟩,⟨57,98⟩,⟨63,102⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨64,110⟩,⟨70,113⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨75,116⟩,⟨75,116⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨78,110⟩,⟨78,110⟩,⟨78,110⟩,⟨76,105⟩,⟨80,107⟩,⟨80,107⟩,⟨78,103⟩,⟨78,103⟩,⟨78,103⟩,⟨76,98⟩,⟨76,98⟩,⟨73,93⟩,⟨73,93⟩,⟨73,93⟩,⟨71,88⟩,⟨71,88⟩,⟨71,85⟩,⟨71,85⟩,⟨67,80⟩,⟨67,80⟩,⟨64,75⟩,⟨64,75⟩,⟨61,70⟩,⟨61,70⟩,⟨57,64⟩,⟨57,64⟩,⟨53,59⟩,⟨53,59⟩,⟨50,55⟩,⟨50,55⟩,⟨45,49⟩,⟨40,43⟩,⟨40,43⟩,⟨35,37⟩,⟨35,37⟩,⟨30,31⟩,⟨30,31⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨14,16⟩,⟨0,0⟩,⟨18,22⟩,⟨29,33⟩,⟨29,33⟩,⟨32,37⟩,⟨32,37⟩,⟨40,46⟩,⟨40,46⟩,⟨46,53⟩,⟨46,53⟩,⟨52,60⟩,⟨49,57⟩,⟨55,64⟩,⟨55,64⟩,⟨62,73⟩,⟨62,73⟩,⟨67,79⟩,⟨67,79⟩,⟨73,87⟩,⟨73,87⟩,⟨73,87⟩,⟨77,93⟩,⟨77,93⟩,⟨81,99⟩,⟨81,99⟩,⟨81,99⟩,⟨86,107⟩,⟨86,107⟩,⟨86,107⟩,⟨92,114⟩,⟨93,116⟩,⟨93,116⟩,⟨97,121⟩,⟨98,123⟩,⟨98,123⟩,⟨98,123⟩,⟨99,124⟩,⟨102,130⟩,⟨102,130⟩,⟨103,131⟩,⟨103,131⟩,⟨103,131⟩,⟨106,138⟩,⟨106,138⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨101,121⟩,⟨98,115⟩,⟨98,115⟩,⟨98,115⟩,⟨94,110⟩,⟨94,110⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨33,39⟩,⟨43,49⟩,⟨39,45⟩,⟨47,55⟩,⟨44,52⟩,⟨52,61⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨27,27⟩,⟨19,20⟩,⟨19,20⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨21,22⟩,⟨12,13⟩,⟨24,26⟩,⟨24,26⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨68,79⟩,⟨66,77⟩,⟨72,84⟩,⟨70,82⟩,⟨70,82⟩,⟨74,87⟩,⟨74,87⟩,⟨77,92⟩,⟨77,92⟩,⟨75,90⟩,⟨79,95⟩,⟨79,95⟩,⟨79,95⟩,⟨82,100⟩,⟨82,100⟩,⟨81,98⟩,⟨84,104⟩,⟨82,102⟩,⟨82,102⟩,⟨80,100⟩,⟨80,100⟩,⟨85,107⟩,⟨84,105⟩,⟨84,105⟩,⟨82,104⟩,⟨82,104⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨73,91⟩,⟨67,83⟩,⟨67,83⟩,⟨69,85⟩,⟨63,78⟩,⟨63,78⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨34,41⟩,⟨38,45⟩,⟨28,34⟩,⟨33,39⟩,⟨21,26⟩,⟨27,32⟩,⟨10,14⟩,⟨19,23⟩,⟨11,14⟩,⟨11,14⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨25,26⟩,⟨31,32⟩,⟨31,32⟩,⟨37,39⟩,⟨37,39⟩,⟨42,45⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨52,56⟩,⟨56,62⟩,⟨56,62⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨65,73⟩,⟨69,78⟩,⟨69,78⟩,⟨73,84⟩,⟨73,84⟩,⟨76,89⟩,⟨75,88⟩,⟨78,93⟩,⟨78,93⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨84,103⟩,⟨84,103⟩,⟨87,108⟩,⟨87,108⟩,⟨87,108⟩,⟨89,113⟩,⟨89,113⟩,⟨89,113⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨90,120⟩,⟨90,120⟩,⟨91,125⟩,⟨90,123⟩,⟨90,123⟩,⟨90,123⟩,⟨89,122⟩,⟨88,125⟩,⟨87,123⟩,⟨87,123⟩,⟨86,122⟩,⟨86,122⟩,⟨86,122⟩,⟨85,120⟩,⟨85,120⟩,⟨85,120⟩,⟨84,119⟩,⟨84,119⟩,⟨83,117⟩,⟨79,115⟩,⟨79,115⟩,⟨78,113⟩,⟨78,113⟩,⟨78,113⟩,⟨77,111⟩,⟨77,111⟩,⟨77,111⟩,⟨73,104⟩,⟨73,104⟩,⟨73,104⟩,⟨72,103⟩,⟨68,100⟩,⟨65,94⟩,⟨65,94⟩,⟨65,94⟩,⟨64,92⟩,⟨64,92⟩,⟨61,87⟩,⟨61,87⟩,⟨61,87⟩,⟨58,81⟩,⟨58,81⟩,⟨58,81⟩,⟨51,72⟩,⟨51,72⟩,⟨51,72⟩,⟨47,65⟩,⟨47,65⟩,⟨42,59⟩,⟨42,59⟩,⟨42,59⟩,⟨37,52⟩,⟨37,52⟩,⟨31,44⟩,⟨35,47⟩,⟨25,36⟩,⟨25,36⟩,⟨16,25⟩,⟨22,31⟩,⟨12,19⟩,⟨12,19⟩,⟨6,11⟩,⟨6,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨40,61⟩,⟨40,61⟩,⟨41,65⟩,⟨41,65⟩,⟨42,68⟩,⟨42,68⟩,⟨35,68⟩,⟨35,68⟩,⟨35,72⟩,⟨35,72⟩,⟨35,72⟩,⟨36,75⟩,⟨36,75⟩,⟨36,79⟩,⟨36,79⟩,⟨28,73⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,78⟩,⟨28,78⟩,⟨28,78⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨28,81⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨19,75⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,49⟩,⟨9,47⟩,⟨9,47⟩,⟨9,45⟩,⟨9,45⟩,⟨9,43⟩,⟨9,43⟩,⟨9,41⟩,⟨9,41⟩,⟨9,38⟩,⟨9,38⟩,⟨18,43⟩,⟨18,43⟩,⟨18,39⟩,⟨17,35⟩,⟨16,31⟩,⟨16,31⟩,⟨15,27⟩,⟨13,22⟩,⟨13,22⟩,⟨15,20⟩,⟨15,20⟩,⟨10,13⟩,⟨10,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights7 (i : ℕ) : ℕ×ℕ := localArray7[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked7_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 (736+i.val) := by decide +kernel

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨0,32,48,6⟩
def localArray8 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨51,70⟩,⟨52,74⟩,⟨52,74⟩,⟨53,78⟩,⟨53,78⟩,⟨55,82⟩,⟨55,82⟩,⟨55,82⟩,⟨55,86⟩,⟨55,86⟩,⟨56,90⟩,⟨56,90⟩,⟨62,93⟩,⟨62,98⟩,⟨62,98⟩,⟨62,98⟩,⟨63,102⟩,⟨63,102⟩,⟨63,102⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨69,109⟩,⟨69,109⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨83,117⟩,⟨83,117⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨80,107⟩,⟨80,107⟩,⟨80,107⟩,⟨78,103⟩,⟨78,103⟩,⟨78,103⟩,⟨76,98⟩,⟨79,100⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨73,90⟩,⟨73,90⟩,⟨71,85⟩,⟨71,85⟩,⟨67,80⟩,⟨67,80⟩,⟨64,75⟩,⟨64,75⟩,⟨62,71⟩,⟨62,71⟩,⟨58,65⟩,⟨58,65⟩,⟨54,60⟩,⟨54,60⟩,⟨50,55⟩,⟨50,55⟩,⟨45,49⟩,⟨40,43⟩,⟨40,43⟩,⟨35,37⟩,⟨35,37⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,11⟩,⟨23,27⟩,⟨23,27⟩,⟨27,32⟩,⟨27,32⟩,⟨36,42⟩,⟨36,42⟩,⟨41,48⟩,⟨41,48⟩,⟨48,56⟩,⟨48,56⟩,⟨54,63⟩,⟨54,63⟩,⟨59,70⟩,⟨59,70⟩,⟨65,77⟩,⟨65,77⟩,⟨67,81⟩,⟨69,83⟩,⟨69,83⟩,⟨74,89⟩,⟨74,89⟩,⟨80,97⟩,⟨80,97⟩,⟨80,97⟩,⟨84,103⟩,⟨84,103⟩,⟨86,105⟩,⟨89,111⟩,⟨89,111⟩,⟨89,111⟩,⟨93,117⟩,⟨94,118⟩,⟨94,118⟩,⟨94,118⟩,⟨95,120⟩,⟨98,126⟩,⟨101,127⟩,⟨101,127⟩,⟨102,129⟩,⟨102,129⟩,⟨106,136⟩,⟨106,136⟩,⟨106,136⟩,⟨107,137⟩,⟨107,137⟩,⟨108,139⟩,⟨108,139⟩,⟨108,139⟩,⟨109,140⟩,⟨109,140⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨6,6⟩,⟨6,7⟩,⟨21,22⟩,⟨21,22⟩,⟨30,31⟩,⟨24,25⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨67,76⟩,⟨67,76⟩,⟨71,81⟩,⟨71,81⟩,⟨74,86⟩,⟨74,86⟩,⟨72,84⟩,⟨77,91⟩,⟨76,89⟩,⟨81,96⟩,⟨79,94⟩,⟨79,94⟩,⟨81,97⟩,⟨81,97⟩,⟨79,95⟩,⟨84,102⟩,⟨82,100⟩,⟨82,100⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨84,104⟩,⟨84,104⟩,⟨87,109⟩,⟨87,109⟩,⟨87,109⟩,⟨85,107⟩,⟨85,107⟩,⟨89,112⟩,⟨89,112⟩,⟨89,112⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨31,37⟩,⟨19,24⟩,⟨25,30⟩,⟨10,14⟩,⟨19,23⟩,⟨0,0⟩,⟨11,14⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨42,44⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨52,56⟩,⟨56,62⟩,⟨56,62⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨64,72⟩,⟨67,77⟩,⟨67,77⟩,⟨71,82⟩,⟨71,82⟩,⟨75,88⟩,⟨75,88⟩,⟨78,93⟩,⟨78,93⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨84,103⟩,⟨84,103⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨87,119⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨90,129⟩,⟨89,128⟩,⟨89,128⟩,⟨89,128⟩,⟨88,126⟩,⟨88,126⟩,⟨84,124⟩,⟨83,122⟩,⟨83,122⟩,⟨83,121⟩,⟨83,121⟩,⟨82,119⟩,⟨82,119⟩,⟨82,119⟩,⟨81,118⟩,⟨81,118⟩,⟨81,118⟩,⟨80,116⟩,⟨75,113⟩,⟨75,113⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨72,105⟩,⟨72,105⟩,⟨69,100⟩,⟨68,98⟩,⟨68,98⟩,⟨68,98⟩,⟨68,98⟩,⟨62,90⟩,⟨60,88⟩,⟨60,88⟩,⟨57,82⟩,⟨57,82⟩,⟨57,82⟩,⟨54,77⟩,⟨54,77⟩,⟨54,77⟩,⟨51,71⟩,⟨51,71⟩,⟨47,64⟩,⟨44,62⟩,⟨44,62⟩,⟨39,55⟩,⟨39,55⟩,⟨35,48⟩,⟨35,48⟩,⟨29,40⟩,⟨29,40⟩,⟨26,36⟩,⟨26,36⟩,⟨18,27⟩,⟨14,23⟩,⟨10,17⟩,⟨10,17⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨35,61⟩,⟨35,65⟩,⟨35,65⟩,⟨35,68⟩,⟨35,68⟩,⟨35,72⟩,⟨27,67⟩,⟨27,67⟩,⟨27,70⟩,⟨27,70⟩,⟨28,73⟩,⟨28,73⟩,⟨28,73⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,78⟩,⟨28,78⟩,⟨19,69⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨9,57⟩,⟨9,57⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,52⟩,⟨9,52⟩,⟨9,51⟩,⟨9,51⟩,⟨9,49⟩,⟨9,49⟩,⟨9,49⟩,⟨9,47⟩,⟨9,47⟩,⟨9,45⟩,⟨9,45⟩,⟨19,52⟩,⟨19,52⟩,⟨19,49⟩,⟨19,49⟩,⟨19,46⟩,⟨19,46⟩,⟨18,43⟩,⟨18,43⟩,⟨18,39⟩,⟨26,43⟩,⟨25,39⟩,⟨25,39⟩,⟨24,35⟩,⟨23,31⟩,⟨23,31⟩,⟨21,27⟩,⟨21,27⟩,⟨10,13⟩,⟨10,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights8 (i : ℕ) : ℕ×ℕ := localArray8[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked8_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 (736+i.val) := by decide +kernel

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨0,32,54,6⟩
def localArray9 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨45,56⟩,⟨47,61⟩,⟨47,61⟩,⟨49,65⟩,⟨49,65⟩,⟨51,70⟩,⟨51,70⟩,⟨52,74⟩,⟨52,74⟩,⟨53,78⟩,⟨53,78⟩,⟨55,82⟩,⟨59,85⟩,⟨59,85⟩,⟨61,89⟩,⟨61,89⟩,⟨62,93⟩,⟨62,93⟩,⟨62,93⟩,⟨62,98⟩,⟨62,98⟩,⟨62,98⟩,⟨69,105⟩,⟨69,105⟩,⟨69,105⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨75,116⟩,⟨75,116⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨80,119⟩,⟨80,119⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨80,107⟩,⟨83,110⟩,⟨83,110⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨79,100⟩,⟨79,100⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨73,90⟩,⟨73,90⟩,⟨73,86⟩,⟨73,86⟩,⟨69,81⟩,⟨69,81⟩,⟨66,76⟩,⟨66,76⟩,⟨62,71⟩,⟨62,71⟩,⟨58,65⟩,⟨58,65⟩,⟨54,60⟩,⟨54,60⟩,⟨50,55⟩,⟨51,55⟩,⟨46,50⟩,⟨41,44⟩,⟨41,44⟩,⟨36,38⟩,⟨36,38⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,11⟩,⟨25,28⟩,⟨25,28⟩,⟨29,34⟩,⟨29,34⟩,⟨37,43⟩,⟨37,43⟩,⟨41,48⟩,⟨41,48⟩,⟨48,56⟩,⟨48,56⟩,⟨54,63⟩,⟨54,63⟩,⟨59,70⟩,⟨59,70⟩,⟨65,77⟩,⟨66,78⟩,⟨69,82⟩,⟨71,85⟩,⟨71,85⟩,⟨76,91⟩,⟨76,91⟩,⟨80,97⟩,⟨80,97⟩,⟨80,97⟩,⟨84,103⟩,⟨84,103⟩,⟨86,105⟩,⟨89,111⟩,⟨89,111⟩,⟨89,111⟩,⟨95,119⟩,⟨96,120⟩,⟨96,120⟩,⟨96,120⟩,⟨98,122⟩,⟨101,127⟩,⟨101,127⟩,⟨101,127⟩,⟨102,129⟩,⟨102,129⟩,⟨106,136⟩,⟨106,136⟩,⟨106,136⟩,⟨107,137⟩,⟨107,137⟩,⟨108,139⟩,⟨108,139⟩,⟨108,139⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,7⟩,⟨6,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,6⟩,⟨6,6⟩,⟨6,7⟩,⟨21,22⟩,⟨21,22⟩,⟨30,31⟩,⟨24,25⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨67,76⟩,⟨67,76⟩,⟨71,81⟩,⟨71,81⟩,⟨74,86⟩,⟨74,86⟩,⟨70,82⟩,⟨76,89⟩,⟨74,87⟩,⟨79,94⟩,⟨77,92⟩,⟨77,92⟩,⟨81,97⟩,⟨81,97⟩,⟨79,95⟩,⟨84,102⟩,⟨82,100⟩,⟨82,100⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨84,104⟩,⟨84,104⟩,⟨87,109⟩,⟨87,109⟩,⟨87,109⟩,⟨85,107⟩,⟨85,107⟩,⟨89,112⟩,⟨89,112⟩,⟨89,112⟩,⟨87,111⟩,⟨87,111⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨45,55⟩,⟨37,45⟩,⟨41,49⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨31,37⟩,⟨19,24⟩,⟨25,30⟩,⟨10,14⟩,⟨19,23⟩,⟨0,0⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨42,44⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨51,55⟩,⟨55,61⟩,⟨55,61⟩,⟨59,66⟩,⟨59,66⟩,⟨64,72⟩,⟨64,72⟩,⟨67,77⟩,⟨67,77⟩,⟨71,82⟩,⟨71,82⟩,⟨75,88⟩,⟨75,88⟩,⟨78,93⟩,⟨76,91⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨81,101⟩,⟨81,101⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨89,116⟩,⟨85,114⟩,⟨85,114⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨86,126⟩,⟨85,125⟩,⟨85,125⟩,⟨85,125⟩,⟨84,124⟩,⟨84,124⟩,⟨84,124⟩,⟨83,122⟩,⟨83,122⟩,⟨83,121⟩,⟨83,121⟩,⟨82,119⟩,⟨77,116⟩,⟨77,116⟩,⟨76,115⟩,⟨76,115⟩,⟨76,115⟩,⟨75,113⟩,⟨75,113⟩,⟨75,113⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨72,105⟩,⟨67,102⟩,⟨65,97⟩,⟨64,95⟩,⟨64,95⟩,⟨64,95⟩,⟨64,95⟩,⟨62,90⟩,⟨60,88⟩,⟨60,88⟩,⟨57,82⟩,⟨57,82⟩,⟨57,82⟩,⟨51,74⟩,⟨51,74⟩,⟨51,74⟩,⟨47,68⟩,⟨47,68⟩,⟨44,62⟩,⟨44,62⟩,⟨44,62⟩,⟨39,55⟩,⟨39,55⟩,⟨35,48⟩,⟨31,45⟩,⟨25,37⟩,⟨25,37⟩,⟨23,33⟩,⟨23,33⟩,⟨14,23⟩,⟨14,23⟩,⟨10,17⟩,⟨10,17⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨32,46⟩,⟨32,46⟩,⟨33,50⟩,⟨33,50⟩,⟨34,54⟩,⟨34,54⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨27,57⟩,⟨27,60⟩,⟨27,60⟩,⟨27,64⟩,⟨27,64⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,70⟩,⟨27,70⟩,⟨28,73⟩,⟨28,73⟩,⟨19,65⟩,⟨19,67⟩,⟨19,67⟩,⟨19,67⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨19,71⟩,⟨19,71⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,55⟩,⟨9,55⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,51⟩,⟨9,51⟩,⟨9,49⟩,⟨19,60⟩,⟨19,60⟩,⟨19,57⟩,⟨19,57⟩,⟨19,55⟩,⟨19,55⟩,⟨19,52⟩,⟨19,52⟩,⟨19,49⟩,⟨27,54⟩,⟨27,50⟩,⟨27,50⟩,⟨26,47⟩,⟨26,47⟩,⟨26,43⟩,⟨26,43⟩,⟨25,39⟩,⟨25,39⟩,⟨24,35⟩,⟨23,31⟩,⟨23,31⟩,⟨24,29⟩,⟨24,29⟩,⟨12,15⟩,⟨12,15⟩,⟨4,5⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights9 (i : ℕ) : ℕ×ℕ := localArray9[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked9_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 (736+i.val) := by decide +kernel

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨0,32,60,6⟩
def localArray10 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨45,56⟩,⟨47,61⟩,⟨47,61⟩,⟨49,65⟩,⟨49,65⟩,⟨51,70⟩,⟨54,72⟩,⟨56,76⟩,⟨56,76⟩,⟨58,81⟩,⟨58,81⟩,⟨59,85⟩,⟨59,85⟩,⟨59,85⟩,⟨61,89⟩,⟨61,89⟩,⟨66,96⟩,⟨66,96⟩,⟨66,96⟩,⟨68,100⟩,⟨68,100⟩,⟨68,100⟩,⟨69,105⟩,⟨69,105⟩,⟨69,105⟩,⟨69,109⟩,⟨69,109⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨87,119⟩,⟨87,119⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨79,100⟩,⟨81,101⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨76,91⟩,⟨76,91⟩,⟨73,86⟩,⟨73,86⟩,⟨69,81⟩,⟨69,81⟩,⟨66,76⟩,⟨66,76⟩,⟨62,71⟩,⟨64,72⟩,⟨59,66⟩,⟨59,66⟩,⟨55,61⟩,⟨55,61⟩,⟨51,55⟩,⟨51,55⟩,⟨46,50⟩,⟨41,44⟩,⟨41,44⟩,⟨36,38⟩,⟨36,38⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨11,14⟩,⟨25,28⟩,⟨25,28⟩,⟨29,34⟩,⟨29,34⟩,⟨37,43⟩,⟨37,43⟩,⟨41,48⟩,⟨41,48⟩,⟨48,56⟩,⟨49,57⟩,⟨56,64⟩,⟨56,64⟩,⟨61,71⟩,⟨61,71⟩,⟨66,78⟩,⟨66,78⟩,⟨69,82⟩,⟨71,85⟩,⟨71,85⟩,⟨76,91⟩,⟨76,91⟩,⟨80,97⟩,⟨80,97⟩,⟨80,97⟩,⟨86,105⟩,⟨86,105⟩,⟨88,107⟩,⟨92,113⟩,⟨92,113⟩,⟨92,113⟩,⟨95,119⟩,⟨96,120⟩,⟨96,120⟩,⟨96,120⟩,⟨98,122⟩,⟨101,127⟩,⟨101,127⟩,⟨101,127⟩,⟨102,129⟩,⟨102,129⟩,⟨106,136⟩,⟨106,136⟩,⟨109,138⟩,⟨110,139⟩,⟨110,139⟩,⟨111,141⟩,⟨111,141⟩,⟨111,141⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨38,40⟩,⟨38,40⟩,⟨30,32⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,6⟩,⟨6,6⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,6⟩,⟨6,6⟩,⟨6,7⟩,⟨21,22⟩,⟨21,22⟩,⟨30,31⟩,⟨24,25⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨57,63⟩,⟨57,63⟩,⟨60,67⟩,⟨60,67⟩,⟨64,72⟩,⟨64,72⟩,⟨66,75⟩,⟨66,75⟩,⟨69,80⟩,⟨69,80⟩,⟨72,85⟩,⟨72,85⟩,⟨70,82⟩,⟨76,89⟩,⟨74,87⟩,⟨79,94⟩,⟨77,92⟩,⟨77,92⟩,⟨81,97⟩,⟨81,97⟩,⟨79,95⟩,⟨84,102⟩,⟨82,100⟩,⟨82,100⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨84,104⟩,⟨84,104⟩,⟨87,109⟩,⟨87,109⟩,⟨87,109⟩,⟨85,107⟩,⟨83,105⟩,⟨86,110⟩,⟨86,110⟩,⟨86,110⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨51,63⟩,⟨51,63⟩,⟨53,66⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨45,55⟩,⟨37,45⟩,⟨41,49⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨6,10⟩,⟨17,21⟩,⟨0,0⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨41,44⟩,⟨41,44⟩,⟨46,50⟩,⟨51,55⟩,⟨51,55⟩,⟨55,61⟩,⟨55,61⟩,⟨59,66⟩,⟨59,66⟩,⟨64,72⟩,⟨64,72⟩,⟨67,77⟩,⟨66,76⟩,⟨69,81⟩,⟨69,81⟩,⟨73,86⟩,⟨73,86⟩,⟨76,91⟩,⟨76,91⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨81,101⟩,⟨81,101⟩,⟨84,106⟩,⟨81,105⟩,⟨81,105⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨83,117⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨86,126⟩,⟨85,125⟩,⟨85,125⟩,⟨85,125⟩,⟨84,124⟩,⟨84,124⟩,⟨80,121⟩,⟨79,119⟩,⟨79,119⟩,⟨78,118⟩,⟨78,118⟩,⟨77,116⟩,⟨77,116⟩,⟨77,116⟩,⟨76,115⟩,⟨76,115⟩,⟨76,115⟩,⟨75,113⟩,⟨71,110⟩,⟨71,110⟩,⟨68,104⟩,⟨68,104⟩,⟨68,104⟩,⟨67,102⟩,⟨67,102⟩,⟨65,97⟩,⟨64,95⟩,⟨64,95⟩,⟨64,95⟩,⟨64,95⟩,⟨57,87⟩,⟨56,85⟩,⟨56,85⟩,⟨53,79⟩,⟨53,79⟩,⟨53,79⟩,⟨51,74⟩,⟨51,74⟩,⟨51,74⟩,⟨47,68⟩,⟨47,68⟩,⟨40,59⟩,⟨40,59⟩,⟨40,59⟩,⟨36,52⟩,⟨36,52⟩,⟨31,45⟩,⟨31,45⟩,⟨25,37⟩,⟨25,37⟩,⟨23,33⟩,⟨19,29⟩,⟨10,18⟩,⟨10,18⟩,⟨5,11⟩,⟨5,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨28,38⟩,⟨30,42⟩,⟨30,42⟩,⟨32,46⟩,⟨32,46⟩,⟨33,50⟩,⟨26,47⟩,⟨27,50⟩,⟨27,50⟩,⟨27,54⟩,⟨27,54⟩,⟨27,57⟩,⟨27,57⟩,⟨27,60⟩,⟨27,60⟩,⟨27,64⟩,⟨27,64⟩,⟨27,67⟩,⟨19,60⟩,⟨19,60⟩,⟨19,62⟩,⟨19,62⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨19,67⟩,⟨19,67⟩,⟨9,53⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,57⟩,⟨9,57⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨19,62⟩,⟨19,62⟩,⟨19,60⟩,⟨19,60⟩,⟨19,60⟩,⟨19,57⟩,⟨27,64⟩,⟨27,60⟩,⟨27,60⟩,⟨27,57⟩,⟨27,57⟩,⟨27,54⟩,⟨27,54⟩,⟨27,50⟩,⟨27,50⟩,⟨26,47⟩,⟨26,47⟩,⟨26,43⟩,⟨32,46⟩,⟨30,42⟩,⟨30,42⟩,⟨28,38⟩,⟨26,33⟩,⟨26,33⟩,⟨24,29⟩,⟨24,29⟩,⟨12,15⟩,⟨14,17⟩,⟨6,8⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights10 (i : ℕ) : ℕ×ℕ := localArray10[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked10_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 (736+i.val) := by decide +kernel

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked10_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨0,32,66,6⟩
def localArray11 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨47,58⟩,⟨50,63⟩,⟨50,63⟩,⟨52,67⟩,⟨52,67⟩,⟨54,72⟩,⟨54,72⟩,⟨56,76⟩,⟨56,76⟩,⟨58,81⟩,⟨62,83⟩,⟨63,87⟩,⟨63,87⟩,⟨63,87⟩,⟨65,92⟩,⟨65,92⟩,⟨66,96⟩,⟨66,96⟩,⟨66,96⟩,⟨68,100⟩,⟨68,100⟩,⟨72,103⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨80,119⟩,⟨80,119⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨85,122⟩,⟨85,122⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨83,110⟩,⟨86,111⟩,⟨86,111⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨81,101⟩,⟨81,101⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨76,91⟩,⟨76,91⟩,⟨73,86⟩,⟨75,88⟩,⟨71,82⟩,⟨71,82⟩,⟨67,77⟩,⟨67,77⟩,⟨64,72⟩,⟨64,72⟩,⟨59,66⟩,⟨59,66⟩,⟨55,61⟩,⟨55,61⟩,⟨51,55⟩,⟨51,55⟩,⟨46,50⟩,⟨42,44⟩,⟨42,44⟩,⟨36,38⟩,⟨36,38⟩,⟨31,32⟩,⟨31,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨11,14⟩,⟨25,28⟩,⟨25,28⟩,⟨29,34⟩,⟨30,35⟩,⟨39,44⟩,⟨39,44⟩,⟨43,49⟩,⟨43,49⟩,⟨49,57⟩,⟨49,57⟩,⟨56,64⟩,⟨56,64⟩,⟨61,71⟩,⟨61,71⟩,⟨66,78⟩,⟨66,78⟩,⟨69,82⟩,⟨71,85⟩,⟨73,86⟩,⟨78,92⟩,⟨78,92⟩,⟨82,99⟩,⟨82,99⟩,⟨82,99⟩,⟨86,105⟩,⟨86,105⟩,⟨88,107⟩,⟨92,113⟩,⟨92,113⟩,⟨92,113⟩,⟨95,119⟩,⟨96,120⟩,⟨96,120⟩,⟨96,120⟩,⟨98,122⟩,⟨101,127⟩,⟨103,129⟩,⟨103,129⟩,⟨105,131⟩,⟨105,131⟩,⟨109,138⟩,⟨109,138⟩,⟨109,138⟩,⟨110,139⟩,⟨110,139⟩,⟨111,141⟩,⟨111,141⟩,⟨111,141⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨89,101⟩,⟨89,101⟩,⟨85,95⟩,⟨85,95⟩,⟨81,89⟩,⟨81,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨57,62⟩,⟨51,55⟩,⟨54,58⟩,⟨48,51⟩,⟨48,51⟩,⟨45,47⟩,⟨37,39⟩,⟨37,39⟩,⟨30,31⟩,⟨35,36⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,6⟩,⟨6,6⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,6⟩,⟨6,6⟩,⟨6,7⟩,⟨21,22⟩,⟨21,22⟩,⟨30,31⟩,⟨24,25⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,47⟩,⟨43,47⟩,⟨50,54⟩,⟨47,51⟩,⟨53,59⟩,⟨50,55⟩,⟨56,62⟩,⟨56,62⟩,⟨59,66⟩,⟨59,66⟩,⟨62,71⟩,⟨62,71⟩,⟨66,75⟩,⟨66,75⟩,⟨69,80⟩,⟨69,80⟩,⟨72,85⟩,⟨72,85⟩,⟨70,82⟩,⟨76,89⟩,⟨74,87⟩,⟨79,94⟩,⟨77,92⟩,⟨77,92⟩,⟨81,97⟩,⟨81,97⟩,⟨79,95⟩,⟨84,102⟩,⟨82,100⟩,⟨82,100⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨81,102⟩,⟨81,102⟩,⟨85,107⟩,⟨85,107⟩,⟨85,107⟩,⟨83,105⟩,⟨83,105⟩,⟨86,110⟩,⟨86,110⟩,⟨86,110⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨68,87⟩,⟨63,79⟩,⟨63,79⟩,⟨65,82⟩,⟨59,74⟩,⟨59,74⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨51,63⟩,⟨51,63⟩,⟨53,66⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨43,53⟩,⟨35,43⟩,⟨39,47⟩,⟨30,37⟩,⟨34,41⟩,⟨24,30⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨6,10⟩,⟨17,21⟩,⟨0,0⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨17,18⟩,⟨17,18⟩,⟨24,25⟩,⟨30,32⟩,⟨30,32⟩,⟨36,38⟩,⟨36,38⟩,⟨41,44⟩,⟨41,44⟩,⟨46,50⟩,⟨51,55⟩,⟨51,55⟩,⟨55,61⟩,⟨54,60⟩,⟨58,65⟩,⟨58,65⟩,⟨62,71⟩,⟨62,71⟩,⟨66,76⟩,⟨66,76⟩,⟨69,81⟩,⟨69,81⟩,⟨73,86⟩,⟨73,86⟩,⟨76,91⟩,⟨76,91⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨79,100⟩,⟨79,100⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨85,114⟩,⟨82,112⟩,⟨82,112⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨81,124⟩,⟨80,122⟩,⟨80,122⟩,⟨80,122⟩,⟨80,121⟩,⟨80,121⟩,⟨80,121⟩,⟨79,119⟩,⟨79,119⟩,⟨78,118⟩,⟨78,118⟩,⟨77,116⟩,⟨73,113⟩,⟨73,113⟩,⟨72,112⟩,⟨72,112⟩,⟨72,112⟩,⟨71,110⟩,⟨71,110⟩,⟨71,110⟩,⟨68,104⟩,⟨68,104⟩,⟨68,104⟩,⟨67,102⟩,⟨62,99⟩,⟨61,94⟩,⟨60,92⟩,⟨60,92⟩,⟨60,92⟩,⟨60,92⟩,⟨57,87⟩,⟨56,85⟩,⟨56,85⟩,⟨53,79⟩,⟨53,79⟩,⟨49,76⟩,⟨46,70⟩,⟨46,70⟩,⟨46,70⟩,⟨43,65⟩,⟨43,65⟩,⟨40,59⟩,⟨40,59⟩,⟨40,59⟩,⟨36,52⟩,⟨32,49⟩,⟨27,41⟩,⟨27,41⟩,⟨21,33⟩,⟨21,33⟩,⟨19,29⟩,⟨19,29⟩,⟨10,18⟩,⟨10,18⟩,⟨5,11⟩,⟨5,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨26,47⟩,⟨27,50⟩,⟨27,50⟩,⟨27,54⟩,⟨27,54⟩,⟨27,57⟩,⟨19,52⟩,⟨19,55⟩,⟨19,55⟩,⟨19,57⟩,⟨19,57⟩,⟨19,60⟩,⟨19,60⟩,⟨19,60⟩,⟨19,62⟩,⟨9,51⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,56⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨19,67⟩,⟨19,67⟩,⟨19,67⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨27,70⟩,⟨27,70⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,64⟩,⟨27,64⟩,⟨27,60⟩,⟨27,60⟩,⟨27,57⟩,⟨27,57⟩,⟨27,54⟩,⟨34,58⟩,⟨34,54⟩,⟨34,54⟩,⟨33,50⟩,⟨33,50⟩,⟨32,46⟩,⟨32,46⟩,⟨30,42⟩,⟨30,42⟩,⟨32,39⟩,⟨29,35⟩,⟨29,35⟩,⟨26,30⟩,⟨26,30⟩,⟨14,17⟩,⟨14,17⟩,⟨6,8⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights11 (i : ℕ) : ℕ×ℕ := localArray11[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked11_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 (736+i.val) := by decide +kernel

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked11_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨0,32,72,6⟩
def localArray12 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨38,44⟩,⟨41,49⟩,⟨41,49⟩,⟨45,53⟩,⟨45,53⟩,⟨47,58⟩,⟨47,58⟩,⟨50,63⟩,⟨50,63⟩,⟨52,67⟩,⟨55,69⟩,⟨58,74⟩,⟨58,74⟩,⟨60,78⟩,⟨60,78⟩,⟨62,83⟩,⟨62,83⟩,⟨63,87⟩,⟨63,87⟩,⟨63,87⟩,⟨65,92⟩,⟨69,94⟩,⟨71,98⟩,⟨71,98⟩,⟨71,98⟩,⟨72,103⟩,⟨72,103⟩,⟨72,103⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨74,112⟩,⟨74,112⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨90,129⟩,⟨90,129⟩,⟨90,129⟩,⟨90,129⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨91,121⟩,⟨91,121⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨81,101⟩,⟨81,101⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨78,93⟩,⟨78,93⟩,⟨75,88⟩,⟨75,88⟩,⟨71,82⟩,⟨71,82⟩,⟨67,77⟩,⟨67,77⟩,⟨64,72⟩,⟨64,72⟩,⟨59,66⟩,⟨61,67⟩,⟨56,62⟩,⟨56,62⟩,⟨52,56⟩,⟨52,56⟩,⟨47,50⟩,⟨42,44⟩,⟨42,44⟩,⟨36,38⟩,⟨36,38⟩,⟨31,32⟩,⟨31,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨2,4⟩,⟨2,4⟩,⟨13,16⟩,⟨26,30⟩,⟨26,30⟩,⟨30,35⟩,⟨30,35⟩,⟨39,44⟩,⟨39,44⟩,⟨43,49⟩,⟨43,49⟩,⟨49,57⟩,⟨49,57⟩,⟨56,64⟩,⟨56,64⟩,⟨63,73⟩,⟨63,73⟩,⟨68,80⟩,⟨68,80⟩,⟨71,84⟩,⟨73,86⟩,⟨73,86⟩,⟨78,92⟩,⟨78,92⟩,⟨82,99⟩,⟨82,99⟩,⟨82,99⟩,⟨86,105⟩,⟨86,105⟩,⟨88,107⟩,⟨92,113⟩,⟨92,113⟩,⟨92,113⟩,⟨97,120⟩,⟨99,122⟩,⟨99,122⟩,⟨99,122⟩,⟨100,123⟩,⟨103,129⟩,⟨103,129⟩,⟨103,129⟩,⟨105,131⟩,⟨105,131⟩,⟨109,138⟩,⟨109,138⟩,⟨109,138⟩,⟨110,139⟩,⟨110,139⟩,⟨111,141⟩,⟨111,141⟩,⟨111,141⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨101,118⟩,⟨97,112⟩,⟨97,112⟩,⟨93,106⟩,⟨93,106⟩,⟨93,106⟩,⟨89,101⟩,⟨89,101⟩,⟨85,95⟩,⟨85,95⟩,⟨81,89⟩,⟨81,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨81,100⟩,⟨81,100⟩,⟨81,100⟩,⟨87,107⟩,⟨87,107⟩,⟨85,105⟩,⟨85,105⟩,⟨85,105⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨90,113⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨92,115⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨93,114⟩,⟨93,114⟩,⟨93,114⟩,⟨94,116⟩,⟨94,116⟩,⟨91,110⟩,⟨91,110⟩,⟨93,112⟩,⟨93,112⟩,⟨94,114⟩,⟨89,107⟩,⟨89,107⟩,⟨91,109⟩,⟨88,104⟩,⟨88,104⟩,⟨88,104⟩,⟨84,99⟩,⟨84,99⟩,⟨86,101⟩,⟨81,94⟩,⟨83,96⟩,⟨78,89⟩,⟨79,91⟩,⟨79,91⟩,⟨76,87⟩,⟨76,87⟩,⟨73,82⟩,⟨73,82⟩,⟨67,75⟩,⟨69,78⟩,⟨64,71⟩,⟨66,73⟩,⟨60,66⟩,⟨60,66⟩,⟨57,62⟩,⟨56,61⟩,⟨50,54⟩,⟨53,58⟩,⟨47,50⟩,⟨47,50⟩,⟨44,47⟩,⟨37,39⟩,⟨37,39⟩,⟨30,31⟩,⟨35,36⟩,⟨28,29⟩,⟨28,29⟩,⟨19,20⟩,⟨6,6⟩,⟨6,6⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,6⟩,⟨6,6⟩,⟨6,7⟩,⟨21,22⟩,⟨21,22⟩,⟨30,31⟩,⟨24,25⟩,⟨33,35⟩,⟨33,35⟩,⟨40,43⟩,⟨43,46⟩,⟨43,46⟩,⟨49,54⟩,⟨46,50⟩,⟨52,58⟩,⟨49,55⟩,⟨56,62⟩,⟨56,62⟩,⟨59,66⟩,⟨59,66⟩,⟨62,71⟩,⟨62,71⟩,⟨66,75⟩,⟨66,75⟩,⟨69,80⟩,⟨69,80⟩,⟨72,85⟩,⟨72,85⟩,⟨70,82⟩,⟨76,89⟩,⟨74,87⟩,⟨79,94⟩,⟨77,92⟩,⟨77,92⟩,⟨81,97⟩,⟨81,97⟩,⟨79,95⟩,⟨82,100⟩,⟨80,99⟩,⟨80,99⟩,⟨83,104⟩,⟨83,104⟩,⟨83,104⟩,⟨81,102⟩,⟨81,102⟩,⟨85,107⟩,⟨85,107⟩,⟨85,107⟩,⟨83,105⟩,⟨83,105⟩,⟨86,110⟩,⟨86,110⟩,⟨86,110⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨85,109⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨70,90⟩,⟨70,90⟩,⟨71,92⟩,⟨71,92⟩,⟨66,85⟩,⟨66,85⟩,⟨68,87⟩,⟨63,79⟩,⟨63,79⟩,⟨65,82⟩,⟨59,74⟩,⟨59,74⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨49,61⟩,⟨49,61⟩,⟨51,64⟩,⟨44,55⟩,⟨47,58⟩,⟨40,49⟩,⟨43,53⟩,⟨35,43⟩,⟨39,47⟩,⟨30,37⟩,⟨34,41⟩,⟨24,30⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨1,4⟩,⟨14,19⟩,⟨0,0⟩,⟨4,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨17,18⟩,⟨17,18⟩,⟨24,25⟩,⟨30,32⟩,⟨30,32⟩,⟨36,38⟩,⟨36,38⟩,⟨40,43⟩,⟨40,43⟩,⟨45,49⟩,⟨50,55⟩,⟨50,55⟩,⟨54,60⟩,⟨54,60⟩,⟨58,65⟩,⟨58,65⟩,⟨62,71⟩,⟨62,71⟩,⟨66,76⟩,⟨66,76⟩,⟨67,80⟩,⟨67,80⟩,⟨71,85⟩,⟨71,85⟩,⟨73,90⟩,⟨73,90⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨79,100⟩,⟨79,100⟩,⟨81,105⟩,⟨78,103⟩,⟨78,103⟩,⟨80,107⟩,⟨80,107⟩,⟨80,107⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨79,115⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨81,124⟩,⟨80,122⟩,⟨80,122⟩,⟨80,122⟩,⟨80,121⟩,⟨80,121⟩,⟨75,118⟩,⟨74,116⟩,⟨74,116⟩,⟨73,115⟩,⟨73,115⟩,⟨73,113⟩,⟨73,113⟩,⟨73,113⟩,⟨72,112⟩,⟨72,112⟩,⟨72,112⟩,⟨71,110⟩,⟨66,107⟩,⟨66,107⟩,⟨64,100⟩,⟨64,100⟩,⟨64,100⟩,⟨62,99⟩,⟨62,99⟩,⟨61,94⟩,⟨60,92⟩,⟨60,92⟩,⟨60,92⟩,⟨55,88⟩,⟨53,83⟩,⟨51,81⟩,⟨51,81⟩,⟨49,76⟩,⟨49,76⟩,⟨49,76⟩,⟨46,70⟩,⟨46,70⟩,⟨46,70⟩,⟨39,61⟩,⟨39,61⟩,⟨35,55⟩,⟨35,55⟩,⟨35,55⟩,⟨32,49⟩,⟨32,49⟩,⟨27,41⟩,⟨27,41⟩,⟨21,33⟩,⟨21,33⟩,⟨19,29⟩,⟨14,25⟩,⟨3,9⟩,⟨3,9⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨18,23⟩,⟨18,23⟩,⟨21,27⟩,⟨21,27⟩,⟨23,31⟩,⟨23,31⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨18,43⟩,⟨19,46⟩,⟨19,46⟩,⟨19,49⟩,⟨19,49⟩,⟨19,52⟩,⟨19,52⟩,⟨19,55⟩,⟨19,55⟩,⟨9,47⟩,⟨9,47⟩,⟨9,49⟩,⟨9,49⟩,⟨9,49⟩,⟨9,51⟩,⟨9,51⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,53⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨19,73⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,73⟩,⟨28,73⟩,⟨28,73⟩,⟨27,70⟩,⟨27,70⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,64⟩,⟨35,68⟩,⟨35,65⟩,⟨35,65⟩,⟨35,61⟩,⟨35,61⟩,⟨34,58⟩,⟨34,58⟩,⟨34,54⟩,⟨34,54⟩,⟨38,52⟩,⟨38,52⟩,⟨36,48⟩,⟨36,48⟩,⟨34,44⟩,⟨34,44⟩,⟨32,39⟩,⟨29,35⟩,⟨29,35⟩,⟨26,30⟩,⟨27,31⟩,⟨16,18⟩,⟨16,18⟩,⟨8,9⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights12 (i : ℕ) : ℕ×ℕ := localArray12[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked12_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 (736+i.val) := by decide +kernel

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked12_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨32,32,48,6⟩
def localArray13 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨41,55⟩,⟨43,59⟩,⟨43,59⟩,⟨45,63⟩,⟨45,63⟩,⟨46,67⟩,⟨51,70⟩,⟨52,74⟩,⟨52,74⟩,⟨53,78⟩,⟨53,78⟩,⟨55,82⟩,⟨55,82⟩,⟨55,82⟩,⟨55,86⟩,⟨55,86⟩,⟨56,90⟩,⟨56,90⟩,⟨62,93⟩,⟨62,98⟩,⟨62,98⟩,⟨62,98⟩,⟨63,102⟩,⟨63,102⟩,⟨63,102⟩,⟨64,106⟩,⟨64,106⟩,⟨64,106⟩,⟨69,109⟩,⟨69,109⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨71,117⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨83,117⟩,⟨83,117⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨80,107⟩,⟨80,107⟩,⟨80,107⟩,⟨78,103⟩,⟨78,103⟩,⟨78,103⟩,⟨76,98⟩,⟨79,100⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨73,90⟩,⟨73,90⟩,⟨71,85⟩,⟨71,85⟩,⟨67,80⟩,⟨67,80⟩,⟨64,75⟩,⟨64,75⟩,⟨62,71⟩,⟨62,71⟩,⟨58,65⟩,⟨58,65⟩,⟨54,60⟩,⟨54,60⟩,⟨50,55⟩,⟨50,55⟩,⟨45,49⟩,⟨40,43⟩,⟨40,43⟩,⟨35,37⟩,⟨35,37⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨14,16⟩,⟨0,0⟩,⟨18,22⟩,⟨29,33⟩,⟨29,33⟩,⟨32,37⟩,⟨32,37⟩,⟨40,46⟩,⟨40,46⟩,⟨48,55⟩,⟨48,55⟩,⟨54,62⟩,⟨51,59⟩,⟨57,66⟩,⟨57,66⟩,⟨62,73⟩,⟨62,73⟩,⟨67,79⟩,⟨67,79⟩,⟨73,87⟩,⟨73,87⟩,⟨73,87⟩,⟨77,93⟩,⟨77,93⟩,⟨83,101⟩,⟨83,101⟩,⟨83,101⟩,⟨89,108⟩,⟨89,108⟩,⟨89,108⟩,⟨92,114⟩,⟨93,116⟩,⟨93,116⟩,⟨97,121⟩,⟨98,123⟩,⟨98,123⟩,⟨98,123⟩,⟨99,124⟩,⟨102,130⟩,⟨104,132⟩,⟨105,133⟩,⟨105,133⟩,⟨105,133⟩,⟨109,140⟩,⟨109,140⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨104,126⟩,⟨104,126⟩,⟨104,126⟩,⟨101,121⟩,⟨101,121⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨61,65⟩,⟨61,65⟩,⟨56,59⟩,⟨56,59⟩,⟨50,53⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨8,11⟩,⟨26,29⟩,⟨19,23⟩,⟨32,36⟩,⟨27,31⟩,⟨37,43⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨27,27⟩,⟨19,20⟩,⟨19,20⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨21,22⟩,⟨11,12⟩,⟨24,25⟩,⟨24,25⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨68,79⟩,⟨66,77⟩,⟨72,84⟩,⟨70,82⟩,⟨70,82⟩,⟨74,87⟩,⟨74,87⟩,⟨77,92⟩,⟨77,92⟩,⟨75,90⟩,⟨77,93⟩,⟨77,93⟩,⟨77,93⟩,⟨80,98⟩,⟨80,98⟩,⟨79,96⟩,⟨84,104⟩,⟨82,102⟩,⟨82,102⟩,⟨80,100⟩,⟨80,100⟩,⟨85,107⟩,⟨84,105⟩,⟨84,105⟩,⟨82,104⟩,⟨82,104⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨75,94⟩,⟨75,94⟩,⟨76,96⟩,⟨76,96⟩,⟨71,89⟩,⟨71,89⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨49,59⟩,⟨51,62⟩,⟨44,53⟩,⟨47,56⟩,⟨39,47⟩,⟨43,51⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨31,37⟩,⟨19,24⟩,⟨25,30⟩,⟨10,14⟩,⟨19,23⟩,⟨11,14⟩,⟨11,14⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨42,44⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨52,56⟩,⟨56,62⟩,⟨56,62⟩,⟨61,67⟩,⟨61,67⟩,⟨65,73⟩,⟨64,72⟩,⟨67,77⟩,⟨67,77⟩,⟨71,82⟩,⟨71,82⟩,⟨75,88⟩,⟨75,88⟩,⟨78,93⟩,⟨78,93⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨84,103⟩,⟨84,103⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨91,121⟩,⟨91,121⟩,⟨91,121⟩,⟨90,120⟩,⟨86,118⟩,⟨88,123⟩,⟨87,121⟩,⟨87,121⟩,⟨87,121⟩,⟨86,120⟩,⟨88,125⟩,⟨87,123⟩,⟨87,123⟩,⟨86,122⟩,⟨86,122⟩,⟨86,122⟩,⟨81,118⟩,⟨81,118⟩,⟨81,118⟩,⟨80,116⟩,⟨80,116⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨78,113⟩,⟨78,113⟩,⟨78,113⟩,⟨77,111⟩,⟨72,108⟩,⟨72,108⟩,⟨69,101⟩,⟨69,101⟩,⟨69,101⟩,⟨68,100⟩,⟨68,100⟩,⟨65,94⟩,⟨65,94⟩,⟨65,94⟩,⟨64,92⟩,⟨64,92⟩,⟨57,84⟩,⟨57,84⟩,⟨57,84⟩,⟨54,78⟩,⟨54,78⟩,⟨54,78⟩,⟨51,72⟩,⟨51,72⟩,⟨51,72⟩,⟨47,65⟩,⟨47,65⟩,⟨42,59⟩,⟨39,56⟩,⟨39,56⟩,⟨34,49⟩,⟨34,49⟩,⟨28,40⟩,⟨31,44⟩,⟨25,36⟩,⟨25,36⟩,⟨16,25⟩,⟨22,31⟩,⟨12,19⟩,⟨6,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨36,48⟩,⟨36,48⟩,⟨38,52⟩,⟨38,52⟩,⟨39,57⟩,⟨39,57⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨35,61⟩,⟨35,65⟩,⟨35,65⟩,⟨35,68⟩,⟨35,68⟩,⟨35,72⟩,⟨27,67⟩,⟨27,67⟩,⟨27,70⟩,⟨27,70⟩,⟨28,73⟩,⟨28,73⟩,⟨28,73⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,78⟩,⟨28,78⟩,⟨19,69⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,73⟩,⟨19,73⟩,⟨19,73⟩,⟨9,57⟩,⟨9,57⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,52⟩,⟨9,52⟩,⟨9,51⟩,⟨9,51⟩,⟨9,49⟩,⟨9,49⟩,⟨9,49⟩,⟨9,47⟩,⟨9,47⟩,⟨9,45⟩,⟨9,45⟩,⟨19,52⟩,⟨19,52⟩,⟨19,49⟩,⟨19,49⟩,⟨19,46⟩,⟨19,46⟩,⟨18,43⟩,⟨18,43⟩,⟨18,39⟩,⟨24,39⟩,⟨22,35⟩,⟨22,35⟩,⟨20,30⟩,⟨18,25⟩,⟨18,25⟩,⟨15,20⟩,⟨15,20⟩,⟨10,13⟩,⟨10,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights13 (i : ℕ) : ℕ×ℕ := localArray13[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked13_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 (736+i.val) := by decide +kernel

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked13_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨32,32,54,6⟩
def localArray14 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨34,41⟩,⟨37,46⟩,⟨37,46⟩,⟨39,50⟩,⟨39,50⟩,⟨41,55⟩,⟨45,56⟩,⟨47,61⟩,⟨47,61⟩,⟨49,65⟩,⟨49,65⟩,⟨51,70⟩,⟨51,70⟩,⟨52,74⟩,⟨52,74⟩,⟨53,78⟩,⟨53,78⟩,⟨55,82⟩,⟨59,85⟩,⟨59,85⟩,⟨61,89⟩,⟨61,89⟩,⟨62,93⟩,⟨62,93⟩,⟨62,93⟩,⟨62,98⟩,⟨62,98⟩,⟨62,98⟩,⟨69,105⟩,⟨69,105⟩,⟨69,105⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨69,109⟩,⟨70,113⟩,⟨70,113⟩,⟨70,113⟩,⟨75,116⟩,⟨75,116⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨80,119⟩,⟨80,119⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨80,107⟩,⟨83,110⟩,⟨83,110⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨79,100⟩,⟨79,100⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨73,90⟩,⟨73,90⟩,⟨73,86⟩,⟨73,86⟩,⟨69,81⟩,⟨69,81⟩,⟨66,76⟩,⟨66,76⟩,⟨62,71⟩,⟨62,71⟩,⟨58,65⟩,⟨58,65⟩,⟨54,60⟩,⟨54,60⟩,⟨50,55⟩,⟨51,55⟩,⟨46,50⟩,⟨41,44⟩,⟨41,44⟩,⟨36,38⟩,⟨36,38⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨17,18⟩,⟨17,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨14,16⟩,⟨0,0⟩,⟨18,22⟩,⟨30,34⟩,⟨30,34⟩,⟨34,38⟩,⟨34,38⟩,⟨41,47⟩,⟨41,47⟩,⟨48,55⟩,⟨48,55⟩,⟨54,62⟩,⟨51,59⟩,⟨57,66⟩,⟨57,66⟩,⟨62,73⟩,⟨62,73⟩,⟨67,79⟩,⟨68,80⟩,⟨75,89⟩,⟨75,89⟩,⟨75,89⟩,⟨79,95⟩,⟨79,95⟩,⟨83,101⟩,⟨83,101⟩,⟨83,101⟩,⟨89,108⟩,⟨89,108⟩,⟨89,108⟩,⟨92,114⟩,⟨93,116⟩,⟨93,116⟩,⟨99,123⟩,⟨100,125⟩,⟨100,125⟩,⟨100,125⟩,⟨101,126⟩,⟨104,132⟩,⟨104,132⟩,⟨105,133⟩,⟨105,133⟩,⟨105,133⟩,⟨109,140⟩,⟨109,140⟩,⟨109,140⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨110,141⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨107,132⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨75,83⟩,⟨75,83⟩,⟨70,77⟩,⟨70,77⟩,⟨66,71⟩,⟨66,71⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨18,22⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨27,27⟩,⟨19,20⟩,⟨19,20⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨21,22⟩,⟨11,12⟩,⟨24,25⟩,⟨24,25⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨65,74⟩,⟨63,72⟩,⟨68,79⟩,⟨66,77⟩,⟨72,84⟩,⟨70,82⟩,⟨68,80⟩,⟨72,85⟩,⟨72,85⟩,⟨75,90⟩,⟨75,90⟩,⟨73,88⟩,⟨77,93⟩,⟨77,93⟩,⟨77,93⟩,⟨80,98⟩,⟨80,98⟩,⟨79,96⟩,⟨84,104⟩,⟨82,102⟩,⟨82,102⟩,⟨80,100⟩,⟨80,100⟩,⟨85,107⟩,⟨84,105⟩,⟨84,105⟩,⟨82,104⟩,⟨82,104⟩,⟨87,111⟩,⟨87,111⟩,⟨86,109⟩,⟨86,109⟩,⟨86,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨78,100⟩,⟨78,100⟩,⟨78,100⟩,⟨80,102⟩,⟨80,102⟩,⟨75,94⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨63,78⟩,⟨57,70⟩,⟨59,73⟩,⟨53,65⟩,⟨53,65⟩,⟨56,67⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨45,55⟩,⟨37,45⟩,⟨41,49⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨31,37⟩,⟨19,24⟩,⟨25,30⟩,⟨10,14⟩,⟨19,23⟩,⟨11,14⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨42,44⟩,⟨42,44⟩,⟨47,50⟩,⟨52,56⟩,⟨51,55⟩,⟨55,61⟩,⟨55,61⟩,⟨59,66⟩,⟨59,66⟩,⟨64,72⟩,⟨64,72⟩,⟨67,77⟩,⟨67,77⟩,⟨71,82⟩,⟨71,82⟩,⟨75,88⟩,⟨75,88⟩,⟨78,93⟩,⟨76,91⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨81,101⟩,⟨81,101⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨89,116⟩,⟨85,114⟩,⟨85,114⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨86,118⟩,⟨86,118⟩,⟨88,123⟩,⟨87,121⟩,⟨87,121⟩,⟨87,121⟩,⟨86,120⟩,⟨83,122⟩,⟨83,121⟩,⟨83,121⟩,⟨82,119⟩,⟨82,119⟩,⟨82,119⟩,⟨81,118⟩,⟨81,118⟩,⟨81,118⟩,⟨80,116⟩,⟨80,116⟩,⟨79,115⟩,⟨74,112⟩,⟨74,112⟩,⟨73,110⟩,⟨73,110⟩,⟨73,110⟩,⟨72,108⟩,⟨72,108⟩,⟨72,108⟩,⟨69,101⟩,⟨69,101⟩,⟨69,101⟩,⟨68,100⟩,⟨64,97⟩,⟨61,91⟩,⟨61,91⟩,⟨61,91⟩,⟨60,89⟩,⟨60,89⟩,⟨57,84⟩,⟨57,84⟩,⟨57,84⟩,⟨54,78⟩,⟨54,78⟩,⟨54,78⟩,⟨47,69⟩,⟨47,69⟩,⟨47,69⟩,⟨43,62⟩,⟨43,62⟩,⟨39,56⟩,⟨39,56⟩,⟨39,56⟩,⟨34,49⟩,⟨34,49⟩,⟨28,40⟩,⟨27,41⟩,⟨21,32⟩,⟨21,32⟩,⟨12,20⟩,⟨18,28⟩,⟨6,13⟩,⟨6,13⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨26,30⟩,⟨29,35⟩,⟨29,35⟩,⟨32,39⟩,⟨34,44⟩,⟨34,44⟩,⟨32,46⟩,⟨32,46⟩,⟨33,50⟩,⟨33,50⟩,⟨34,54⟩,⟨34,54⟩,⟨34,58⟩,⟨34,58⟩,⟨35,61⟩,⟨27,57⟩,⟨27,60⟩,⟨27,60⟩,⟨27,64⟩,⟨27,64⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,70⟩,⟨27,70⟩,⟨28,73⟩,⟨28,73⟩,⟨19,65⟩,⟨19,67⟩,⟨19,67⟩,⟨19,67⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨19,71⟩,⟨19,71⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,55⟩,⟨9,55⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,51⟩,⟨9,51⟩,⟨9,49⟩,⟨19,60⟩,⟨19,60⟩,⟨19,57⟩,⟨19,57⟩,⟨19,55⟩,⟨19,55⟩,⟨19,52⟩,⟨19,52⟩,⟨19,49⟩,⟨27,54⟩,⟨27,50⟩,⟨27,50⟩,⟨26,47⟩,⟨26,47⟩,⟨26,43⟩,⟨24,39⟩,⟨22,35⟩,⟨22,35⟩,⟨20,30⟩,⟨18,25⟩,⟨18,25⟩,⟨18,22⟩,⟨18,22⟩,⟨12,15⟩,⟨12,15⟩,⟨4,5⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights14 (i : ℕ) : ℕ×ℕ := localArray14[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked14_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 (736+i.val) := by decide +kernel

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked14_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨32,32,60,6⟩
def localArray15 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨23,26⟩,⟨23,26⟩,⟨27,31⟩,⟨27,31⟩,⟨31,36⟩,⟨31,36⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨45,56⟩,⟨47,61⟩,⟨47,61⟩,⟨49,65⟩,⟨49,65⟩,⟨51,70⟩,⟨54,72⟩,⟨56,76⟩,⟨56,76⟩,⟨58,81⟩,⟨58,81⟩,⟨59,85⟩,⟨59,85⟩,⟨59,85⟩,⟨61,89⟩,⟨61,89⟩,⟨66,96⟩,⟨66,96⟩,⟨66,96⟩,⟨68,100⟩,⟨68,100⟩,⟨68,100⟩,⟨69,105⟩,⟨69,105⟩,⟨69,105⟩,⟨69,109⟩,⟨69,109⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨76,121⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨85,122⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨87,119⟩,⟨87,119⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨79,100⟩,⟨81,101⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨76,91⟩,⟨76,91⟩,⟨73,86⟩,⟨73,86⟩,⟨69,81⟩,⟨69,81⟩,⟨66,76⟩,⟨66,76⟩,⟨62,71⟩,⟨64,72⟩,⟨59,66⟩,⟨59,66⟩,⟨55,61⟩,⟨55,61⟩,⟨51,55⟩,⟨51,55⟩,⟨46,50⟩,⟨41,44⟩,⟨41,44⟩,⟨36,38⟩,⟨36,38⟩,⟨30,32⟩,⟨30,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨15,17⟩,⟨0,0⟩,⟨20,23⟩,⟨30,34⟩,⟨30,34⟩,⟨34,38⟩,⟨34,38⟩,⟨41,47⟩,⟨41,47⟩,⟨48,55⟩,⟨48,55⟩,⟨54,62⟩,⟨52,60⟩,⟨58,67⟩,⟨58,67⟩,⟨63,74⟩,⟨63,74⟩,⟨68,80⟩,⟨68,80⟩,⟨75,89⟩,⟨75,89⟩,⟨75,89⟩,⟨79,95⟩,⟨79,95⟩,⟨83,101⟩,⟨83,101⟩,⟨83,101⟩,⟨91,110⟩,⟨91,110⟩,⟨91,110⟩,⟨94,116⟩,⟨96,117⟩,⟨96,117⟩,⟨99,123⟩,⟨100,125⟩,⟨100,125⟩,⟨100,125⟩,⟨101,126⟩,⟨104,132⟩,⟨104,132⟩,⟨105,133⟩,⟨105,133⟩,⟨105,133⟩,⟨109,140⟩,⟨109,140⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨110,138⟩,⟨110,138⟩,⟨110,138⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨88,100⟩,⟨88,100⟩,⟨84,94⟩,⟨84,94⟩,⟨79,89⟩,⟨79,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨42,44⟩,⟨42,44⟩,⟨35,37⟩,⟨35,37⟩,⟨28,29⟩,⟨28,29⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨21,22⟩,⟨11,12⟩,⟨24,25⟩,⟨24,25⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨54,60⟩,⟨51,57⟩,⟨58,65⟩,⟨55,62⟩,⟨61,69⟩,⟨59,67⟩,⟨63,73⟩,⟨61,70⟩,⟨67,78⟩,⟨65,75⟩,⟨70,82⟩,⟨68,80⟩,⟨68,80⟩,⟨72,85⟩,⟨72,85⟩,⟨75,90⟩,⟨75,90⟩,⟨73,88⟩,⟨77,93⟩,⟨77,93⟩,⟨77,93⟩,⟨80,98⟩,⟨80,98⟩,⟨79,96⟩,⟨84,104⟩,⟨82,102⟩,⟨82,102⟩,⟨80,100⟩,⟨80,100⟩,⟨85,107⟩,⟨84,105⟩,⟨84,105⟩,⟨82,104⟩,⟨80,102⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨71,89⟩,⟨65,81⟩,⟨65,81⟩,⟨67,83⟩,⟨61,76⟩,⟨61,76⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨51,63⟩,⟨51,63⟩,⟨53,66⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨45,55⟩,⟨37,45⟩,⟨41,49⟩,⟨32,39⟩,⟨36,43⟩,⟨26,32⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨6,10⟩,⟨17,21⟩,⟨8,11⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨18,18⟩,⟨18,18⟩,⟨24,25⟩,⟨31,32⟩,⟨31,32⟩,⟨36,38⟩,⟨36,38⟩,⟨41,44⟩,⟨41,44⟩,⟨46,50⟩,⟨51,55⟩,⟨51,55⟩,⟨55,61⟩,⟨55,61⟩,⟨59,66⟩,⟨59,66⟩,⟨64,72⟩,⟨64,72⟩,⟨67,77⟩,⟨66,76⟩,⟨69,81⟩,⟨69,81⟩,⟨73,86⟩,⟨73,86⟩,⟨76,91⟩,⟨76,91⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨81,101⟩,⟨81,101⟩,⟨84,106⟩,⟨81,105⟩,⟨81,105⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨86,118⟩,⟨82,115⟩,⟨84,120⟩,⟨83,119⟩,⟨83,119⟩,⟨83,119⟩,⟨82,117⟩,⟨83,122⟩,⟨83,121⟩,⟨83,121⟩,⟨82,119⟩,⟨82,119⟩,⟨82,119⟩,⟨76,115⟩,⟨76,115⟩,⟨76,115⟩,⟨75,113⟩,⟨75,113⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨73,110⟩,⟨73,110⟩,⟨73,110⟩,⟨72,108⟩,⟨68,105⟩,⟨68,105⟩,⟨65,98⟩,⟨65,98⟩,⟨65,98⟩,⟨64,97⟩,⟨64,97⟩,⟨61,91⟩,⟨61,91⟩,⟨61,91⟩,⟨60,89⟩,⟨60,89⟩,⟨53,80⟩,⟨53,80⟩,⟨53,80⟩,⟨50,75⟩,⟨50,75⟩,⟨50,75⟩,⟨47,69⟩,⟨47,69⟩,⟨47,69⟩,⟨43,62⟩,⟨43,62⟩,⟨35,52⟩,⟨35,52⟩,⟨35,52⟩,⟨30,45⟩,⟨30,45⟩,⟨24,37⟩,⟨27,41⟩,⟨21,32⟩,⟨21,32⟩,⟨12,20⟩,⟨13,23⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨18,20⟩,⟨22,25⟩,⟨22,25⟩,⟨26,30⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨28,38⟩,⟨30,42⟩,⟨30,42⟩,⟨32,46⟩,⟨32,46⟩,⟨33,50⟩,⟨26,47⟩,⟨27,50⟩,⟨27,50⟩,⟨27,54⟩,⟨27,54⟩,⟨27,57⟩,⟨27,57⟩,⟨27,60⟩,⟨27,60⟩,⟨27,64⟩,⟨27,64⟩,⟨27,67⟩,⟨19,60⟩,⟨19,60⟩,⟨19,62⟩,⟨19,62⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨19,67⟩,⟨19,67⟩,⟨9,53⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,57⟩,⟨9,57⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨19,62⟩,⟨19,62⟩,⟨19,60⟩,⟨19,60⟩,⟨19,60⟩,⟨19,57⟩,⟨27,64⟩,⟨27,60⟩,⟨27,60⟩,⟨27,57⟩,⟨27,57⟩,⟨27,54⟩,⟨27,54⟩,⟨27,50⟩,⟨27,50⟩,⟨26,47⟩,⟨26,47⟩,⟨26,43⟩,⟨29,42⟩,⟨27,38⟩,⟨27,38⟩,⟨24,33⟩,⟨21,28⟩,⟨21,28⟩,⟨18,22⟩,⟨18,22⟩,⟨12,15⟩,⟨14,17⟩,⟨6,8⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights15 (i : ℕ) : ℕ×ℕ := localArray15[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked15_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 (736+i.val) := by decide +kernel

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked15_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked15_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked15_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked15_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked15_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked15_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked15_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked15_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked15_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked15_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked15_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked15_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked15_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked15_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked15_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked15_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked15_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked15_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked15_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked15_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked15_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked15_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked15_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked15_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

def localPhase16 : Phase := ⟨32,32,66,6⟩
def localArray16 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨14,15⟩,⟨14,15⟩,⟨19,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨36,42⟩,⟨39,47⟩,⟨39,47⟩,⟨42,52⟩,⟨42,52⟩,⟨45,56⟩,⟨47,58⟩,⟨50,63⟩,⟨50,63⟩,⟨52,67⟩,⟨52,67⟩,⟨54,72⟩,⟨54,72⟩,⟨56,76⟩,⟨56,76⟩,⟨58,81⟩,⟨62,83⟩,⟨63,87⟩,⟨63,87⟩,⟨63,87⟩,⟨65,92⟩,⟨65,92⟩,⟨66,96⟩,⟨66,96⟩,⟨66,96⟩,⟨68,100⟩,⟨68,100⟩,⟨72,103⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨74,112⟩,⟨75,116⟩,⟨75,116⟩,⟨75,116⟩,⟨80,119⟩,⟨80,119⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨85,122⟩,⟨85,122⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨85,114⟩,⟨85,114⟩,⟨85,114⟩,⟨83,110⟩,⟨86,111⟩,⟨86,111⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨81,101⟩,⟨81,101⟩,⟨79,96⟩,⟨79,96⟩,⟨79,96⟩,⟨76,91⟩,⟨76,91⟩,⟨73,86⟩,⟨75,88⟩,⟨71,82⟩,⟨71,82⟩,⟨67,77⟩,⟨67,77⟩,⟨64,72⟩,⟨64,72⟩,⟨59,66⟩,⟨59,66⟩,⟨55,61⟩,⟨55,61⟩,⟨51,55⟩,⟨51,55⟩,⟨46,50⟩,⟨42,44⟩,⟨42,44⟩,⟨36,38⟩,⟨36,38⟩,⟨31,32⟩,⟨31,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨15,17⟩,⟨0,0⟩,⟨20,23⟩,⟨30,34⟩,⟨30,34⟩,⟨34,38⟩,⟨35,40⟩,⟨43,48⟩,⟨43,48⟩,⟨49,56⟩,⟨49,56⟩,⟨55,63⟩,⟨52,60⟩,⟨58,67⟩,⟨58,67⟩,⟨63,74⟩,⟨63,74⟩,⟨68,80⟩,⟨68,80⟩,⟨75,89⟩,⟨75,89⟩,⟨77,90⟩,⟨81,96⟩,⟨81,96⟩,⟨85,102⟩,⟨85,102⟩,⟨85,102⟩,⟨91,110⟩,⟨91,110⟩,⟨91,110⟩,⟨94,116⟩,⟨96,117⟩,⟨96,117⟩,⟨99,123⟩,⟨100,125⟩,⟨100,125⟩,⟨100,125⟩,⟨101,126⟩,⟨104,132⟩,⟨107,133⟩,⟨108,135⟩,⟨108,135⟩,⟨108,135⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨99,117⟩,⟨96,111⟩,⟨96,111⟩,⟨92,105⟩,⟨92,105⟩,⟨92,105⟩,⟨89,101⟩,⟨89,101⟩,⟨85,95⟩,⟨85,95⟩,⟨81,89⟩,⟨81,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,68⟩,⟨57,61⟩,⟨57,61⟩,⟨51,54⟩,⟨51,54⟩,⟨48,51⟩,⟨41,44⟩,⟨41,44⟩,⟨35,36⟩,⟨35,36⟩,⟨28,29⟩,⟨28,29⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨21,22⟩,⟨11,12⟩,⟨24,25⟩,⟨24,25⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨40,43⟩,⟨40,43⟩,⟨43,48⟩,⟨43,48⟩,⟨50,55⟩,⟨47,52⟩,⟨53,59⟩,⟨50,56⟩,⟨56,64⟩,⟨54,61⟩,⟨60,68⟩,⟨57,65⟩,⟨63,73⟩,⟨61,70⟩,⟨67,78⟩,⟨65,75⟩,⟨70,82⟩,⟨68,80⟩,⟨68,80⟩,⟨72,85⟩,⟨72,85⟩,⟨75,90⟩,⟨75,90⟩,⟨73,88⟩,⟨77,93⟩,⟨77,93⟩,⟨77,93⟩,⟨80,98⟩,⟨80,98⟩,⟨79,96⟩,⟨84,104⟩,⟨82,102⟩,⟨82,102⟩,⟨78,98⟩,⟨78,98⟩,⟨83,105⟩,⟨81,103⟩,⟨81,103⟩,⟨80,102⟩,⟨80,102⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨72,92⟩,⟨72,92⟩,⟨74,94⟩,⟨74,94⟩,⟨69,87⟩,⟨69,87⟩,⟨68,87⟩,⟨63,79⟩,⟨63,79⟩,⟨65,82⟩,⟨59,74⟩,⟨59,74⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨51,63⟩,⟨51,63⟩,⟨53,66⟩,⟨47,57⟩,⟨49,60⟩,⟨42,51⟩,⟨43,53⟩,⟨35,43⟩,⟨39,47⟩,⟨30,37⟩,⟨34,41⟩,⟨24,30⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨6,10⟩,⟨17,21⟩,⟨8,11⟩,⟨8,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨17,18⟩,⟨17,18⟩,⟨24,25⟩,⟨30,32⟩,⟨30,32⟩,⟨36,38⟩,⟨36,38⟩,⟨41,44⟩,⟨41,44⟩,⟨46,50⟩,⟨51,55⟩,⟨51,55⟩,⟨55,61⟩,⟨54,60⟩,⟨58,65⟩,⟨58,65⟩,⟨62,71⟩,⟨62,71⟩,⟨66,76⟩,⟨66,76⟩,⟨69,81⟩,⟨69,81⟩,⟨73,86⟩,⟨73,86⟩,⟨76,91⟩,⟨76,91⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨79,100⟩,⟨79,100⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨83,110⟩,⟨83,110⟩,⟨83,110⟩,⟨85,114⟩,⟨82,112⟩,⟨82,112⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨82,115⟩,⟨82,115⟩,⟨84,120⟩,⟨83,119⟩,⟨83,119⟩,⟨83,119⟩,⟨82,117⟩,⟨79,119⟩,⟨78,118⟩,⟨78,118⟩,⟨77,116⟩,⟨77,116⟩,⟨77,116⟩,⟨76,115⟩,⟨76,115⟩,⟨76,115⟩,⟨75,113⟩,⟨75,113⟩,⟨74,112⟩,⟨70,109⟩,⟨70,109⟩,⟨69,107⟩,⟨69,107⟩,⟨69,107⟩,⟨68,105⟩,⟨68,105⟩,⟨68,105⟩,⟨65,98⟩,⟨65,98⟩,⟨65,98⟩,⟨64,97⟩,⟨59,93⟩,⟨57,88⟩,⟨57,88⟩,⟨57,88⟩,⟨55,86⟩,⟨55,86⟩,⟨53,80⟩,⟨53,80⟩,⟨53,80⟩,⟨50,75⟩,⟨50,75⟩,⟨46,71⟩,⟨42,65⟩,⟨42,65⟩,⟨42,65⟩,⟨39,59⟩,⟨39,59⟩,⟨35,52⟩,⟨35,52⟩,⟨35,52⟩,⟨30,45⟩,⟨25,41⟩,⟨19,32⟩,⟨23,37⟩,⟨16,28⟩,⟨16,28⟩,⟨6,14⟩,⟨13,23⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨8,8⟩,⟨8,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨21,24⟩,⟨21,24⟩,⟨24,29⟩,⟨24,29⟩,⟨26,33⟩,⟨26,33⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨26,47⟩,⟨27,50⟩,⟨27,50⟩,⟨27,54⟩,⟨27,54⟩,⟨27,57⟩,⟨19,52⟩,⟨19,55⟩,⟨19,55⟩,⟨19,57⟩,⟨19,57⟩,⟨19,60⟩,⟨19,60⟩,⟨19,60⟩,⟨19,62⟩,⟨9,51⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,53⟩,⟨9,53⟩,⟨9,53⟩,⟨9,55⟩,⟨9,55⟩,⟨9,55⟩,⟨9,56⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨9,56⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨19,67⟩,⟨19,67⟩,⟨19,67⟩,⟨19,65⟩,⟨19,65⟩,⟨19,65⟩,⟨27,70⟩,⟨27,70⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,64⟩,⟨27,64⟩,⟨27,60⟩,⟨27,60⟩,⟨27,57⟩,⟨27,57⟩,⟨27,54⟩,⟨34,58⟩,⟨34,54⟩,⟨34,54⟩,⟨33,50⟩,⟨33,50⟩,⟨32,46⟩,⟨29,42⟩,⟨27,38⟩,⟨27,38⟩,⟨28,35⟩,⟨24,30⟩,⟨24,30⟩,⟨20,24⟩,⟨20,24⟩,⟨14,17⟩,⟨14,17⟩,⟨6,8⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights16 (i : ℕ) : ℕ×ℕ := localArray16[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked16_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 (736+i.val) := by decide +kernel

theorem checked16 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked16_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked16_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked16_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked16_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked16_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked16_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked16_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked16_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked16_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked16_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked16_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked16_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked16_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked16_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked16_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked16_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked16_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked16_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked16_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked16_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked16_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked16_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked16_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked16_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass16 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights16 i).1+(localHeights16 i).2) := by decide +kernel

def localPhase17 : Phase := ⟨32,32,72,6⟩
def localArray17 : Array (ℕ×ℕ) := #[⟨0,0⟩,⟨0,0⟩,⟨8,9⟩,⟨8,9⟩,⟨15,15⟩,⟨15,15⟩,⟨20,21⟩,⟨25,27⟩,⟨25,27⟩,⟨29,32⟩,⟨29,32⟩,⟨33,37⟩,⟨33,37⟩,⟨38,44⟩,⟨41,49⟩,⟨41,49⟩,⟨45,53⟩,⟨45,53⟩,⟨47,58⟩,⟨47,58⟩,⟨50,63⟩,⟨50,63⟩,⟨52,67⟩,⟨55,69⟩,⟨58,74⟩,⟨58,74⟩,⟨60,78⟩,⟨60,78⟩,⟨62,83⟩,⟨62,83⟩,⟨63,87⟩,⟨63,87⟩,⟨63,87⟩,⟨65,92⟩,⟨69,94⟩,⟨71,98⟩,⟨71,98⟩,⟨71,98⟩,⟨72,103⟩,⟨72,103⟩,⟨72,103⟩,⟨73,107⟩,⟨73,107⟩,⟨73,107⟩,⟨74,112⟩,⟨74,112⟩,⟨79,115⟩,⟨79,115⟩,⟨79,115⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨80,119⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨81,124⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨86,126⟩,⟨90,129⟩,⟨90,129⟩,⟨90,129⟩,⟨90,129⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨89,124⟩,⟨87,119⟩,⟨87,119⟩,⟨87,119⟩,⟨91,121⟩,⟨91,121⟩,⟨89,116⟩,⟨89,116⟩,⟨89,116⟩,⟨86,111⟩,⟨86,111⟩,⟨86,111⟩,⟨84,106⟩,⟨84,106⟩,⟨84,106⟩,⟨81,101⟩,⟨81,101⟩,⟨81,98⟩,⟨81,98⟩,⟨81,98⟩,⟨78,93⟩,⟨78,93⟩,⟨75,88⟩,⟨75,88⟩,⟨71,82⟩,⟨71,82⟩,⟨67,77⟩,⟨67,77⟩,⟨64,72⟩,⟨64,72⟩,⟨59,66⟩,⟨61,67⟩,⟨56,62⟩,⟨56,62⟩,⟨52,56⟩,⟨52,56⟩,⟨47,50⟩,⟨42,44⟩,⟨42,44⟩,⟨36,38⟩,⟨36,38⟩,⟨31,32⟩,⟨31,32⟩,⟨24,25⟩,⟨18,18⟩,⟨18,18⟩,⟨10,10⟩,⟨10,10⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨16,19⟩,⟨2,4⟩,⟨21,24⟩,⟨31,35⟩,⟨31,35⟩,⟨35,40⟩,⟨35,40⟩,⟨43,48⟩,⟨43,48⟩,⟨49,56⟩,⟨49,56⟩,⟨55,63⟩,⟨52,60⟩,⟨58,67⟩,⟨58,67⟩,⟨65,75⟩,⟨65,75⟩,⟨70,82⟩,⟨70,82⟩,⟨77,90⟩,⟨77,90⟩,⟨77,90⟩,⟨81,96⟩,⟨81,96⟩,⟨85,102⟩,⟨85,102⟩,⟨85,102⟩,⟨91,110⟩,⟨91,110⟩,⟨91,110⟩,⟨94,116⟩,⟨96,117⟩,⟨96,117⟩,⟨101,125⟩,⟨103,126⟩,⟨103,126⟩,⟨103,126⟩,⟨104,128⟩,⟨107,133⟩,⟨107,133⟩,⟨108,135⟩,⟨108,135⟩,⟨108,135⟩,⟨112,142⟩,⟨112,142⟩,⟨112,142⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨113,143⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨115,145⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨112,139⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨109,133⟩,⟨106,128⟩,⟨106,128⟩,⟨106,128⟩,⟨103,122⟩,⟨103,122⟩,⟨103,122⟩,⟨99,117⟩,⟨99,117⟩,⟨101,118⟩,⟨97,112⟩,⟨97,112⟩,⟨93,106⟩,⟨93,106⟩,⟨93,106⟩,⟨89,101⟩,⟨89,101⟩,⟨85,95⟩,⟨85,95⟩,⟨81,89⟩,⟨81,89⟩,⟨76,84⟩,⟨76,84⟩,⟨71,78⟩,⟨71,78⟩,⟨67,72⟩,⟨67,72⟩,⟨62,66⟩,⟨62,66⟩,⟨56,60⟩,⟨56,60⟩,⟨51,54⟩,⟨45,47⟩,⟨45,47⟩,⟨39,41⟩,⟨39,41⟩,⟨33,34⟩,⟨33,34⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨20,23⟩,⟨11,14⟩,⟨27,31⟩,⟨21,25⟩,⟨33,38⟩,⟨28,33⟩,⟨39,44⟩,⟨35,40⟩,⟨44,50⟩,⟨40,47⟩,⟨49,56⟩,⟨46,53⟩,⟨54,62⟩,⟨51,59⟩,⟨58,68⟩,⟨56,65⟩,⟨63,74⟩,⟨60,71⟩,⟨60,71⟩,⟨67,79⟩,⟨65,77⟩,⟨71,85⟩,⟨69,83⟩,⟨69,83⟩,⟨75,90⟩,⟨73,88⟩,⟨73,88⟩,⟨79,96⟩,⟨77,94⟩,⟨77,94⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨83,102⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨88,109⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨93,116⟩,⟨95,118⟩,⟨95,118⟩,⟨95,118⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨96,119⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨98,121⟩,⟨99,123⟩,⟨99,123⟩,⟨100,124⟩,⟨96,117⟩,⟨96,117⟩,⟨97,119⟩,⟨97,119⟩,⟨99,121⟩,⟨94,114⟩,⟨96,115⟩,⟨96,115⟩,⟨96,115⟩,⟨97,117⟩,⟨92,110⟩,⟨94,112⟩,⟨94,112⟩,⟨91,107⟩,⟨91,107⟩,⟨92,109⟩,⟨88,102⟩,⟨89,104⟩,⟨89,104⟩,⟨86,100⟩,⟨86,100⟩,⟨81,93⟩,⟨83,95⟩,⟨83,95⟩,⟨80,91⟩,⟨80,91⟩,⟨77,86⟩,⟨77,86⟩,⟨72,80⟩,⟨74,82⟩,⟨69,76⟩,⟨69,76⟩,⟨65,72⟩,⟨65,72⟩,⟨60,65⟩,⟨62,67⟩,⟨56,60⟩,⟨56,60⟩,⟨50,54⟩,⟨50,54⟩,⟨48,50⟩,⟨41,44⟩,⟨41,44⟩,⟨35,36⟩,⟨35,36⟩,⟨28,29⟩,⟨28,29⟩,⟨26,27⟩,⟨19,19⟩,⟨19,19⟩,⟨11,11⟩,⟨11,11⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨6,7⟩,⟨21,22⟩,⟨11,12⟩,⟨24,25⟩,⟨24,25⟩,⟨27,29⟩,⟨27,29⟩,⟨36,39⟩,⟨39,42⟩,⟨39,42⟩,⟨42,47⟩,⟨42,47⟩,⟨49,55⟩,⟨46,51⟩,⟨53,59⟩,⟨50,56⟩,⟨56,64⟩,⟨54,61⟩,⟨60,68⟩,⟨57,65⟩,⟨63,73⟩,⟨61,70⟩,⟨67,78⟩,⟨65,75⟩,⟨70,82⟩,⟨68,80⟩,⟨68,80⟩,⟨72,85⟩,⟨72,85⟩,⟨75,90⟩,⟨75,90⟩,⟨73,88⟩,⟨77,93⟩,⟨77,93⟩,⟨77,93⟩,⟨78,97⟩,⟨78,97⟩,⟨77,95⟩,⟨81,102⟩,⟨80,100⟩,⟨80,100⟩,⟨78,98⟩,⟨78,98⟩,⟨83,105⟩,⟨81,103⟩,⟨81,103⟩,⟨80,102⟩,⟨80,102⟩,⟨85,109⟩,⟨85,109⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨83,107⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨81,105⟩,⟨76,98⟩,⟨76,98⟩,⟨76,98⟩,⟨77,99⟩,⟨77,99⟩,⟨72,92⟩,⟨70,90⟩,⟨70,90⟩,⟨71,92⟩,⟨71,92⟩,⟨66,85⟩,⟨66,85⟩,⟨68,87⟩,⟨63,79⟩,⟨63,79⟩,⟨65,82⟩,⟨59,74⟩,⟨59,74⟩,⟨61,76⟩,⟨55,68⟩,⟨57,71⟩,⟨49,61⟩,⟨49,61⟩,⟨51,64⟩,⟨44,55⟩,⟨47,58⟩,⟨40,49⟩,⟨43,53⟩,⟨35,43⟩,⟨39,47⟩,⟨30,37⟩,⟨34,41⟩,⟨24,30⟩,⟨29,35⟩,⟨17,22⟩,⟨23,29⟩,⟨1,4⟩,⟨14,19⟩,⟨4,7⟩,⟨4,7⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨10,10⟩,⟨10,10⟩,⟨17,18⟩,⟨17,18⟩,⟨24,25⟩,⟨30,32⟩,⟨30,32⟩,⟨36,38⟩,⟨36,38⟩,⟨40,43⟩,⟨40,43⟩,⟨45,49⟩,⟨50,55⟩,⟨50,55⟩,⟨54,60⟩,⟨54,60⟩,⟨58,65⟩,⟨58,65⟩,⟨62,71⟩,⟨62,71⟩,⟨66,76⟩,⟨66,76⟩,⟨67,80⟩,⟨67,80⟩,⟨71,85⟩,⟨71,85⟩,⟨73,90⟩,⟨73,90⟩,⟨76,95⟩,⟨76,95⟩,⟨76,95⟩,⟨79,100⟩,⟨79,100⟩,⟨81,105⟩,⟨78,103⟩,⟨78,103⟩,⟨80,107⟩,⟨80,107⟩,⟨80,107⟩,⟨82,112⟩,⟨82,112⟩,⟨82,112⟩,⟨83,117⟩,⟨83,117⟩,⟨83,117⟩,⟨82,115⟩,⟨78,113⟩,⟨79,118⟩,⟨79,116⟩,⟨79,116⟩,⟨79,116⟩,⟨78,115⟩,⟨79,119⟩,⟨78,118⟩,⟨78,118⟩,⟨77,116⟩,⟨77,116⟩,⟨77,116⟩,⟨72,112⟩,⟨72,112⟩,⟨72,112⟩,⟨71,110⟩,⟨71,110⟩,⟨70,109⟩,⟨70,109⟩,⟨70,109⟩,⟨69,107⟩,⟨69,107⟩,⟨69,107⟩,⟨68,105⟩,⟨63,102⟩,⟨63,102⟩,⟨60,95⟩,⟨60,95⟩,⟨60,95⟩,⟨59,93⟩,⟨59,93⟩,⟨57,88⟩,⟨57,88⟩,⟨57,88⟩,⟨55,86⟩,⟨51,82⟩,⟨48,77⟩,⟨48,77⟩,⟨48,77⟩,⟨46,71⟩,⟨46,71⟩,⟨46,71⟩,⟨42,65⟩,⟨42,65⟩,⟨42,65⟩,⟨34,55⟩,⟨34,55⟩,⟨30,48⟩,⟨30,48⟩,⟨30,48⟩,⟨25,41⟩,⟨25,41⟩,⟨19,32⟩,⟨23,37⟩,⟨16,28⟩,⟨16,28⟩,⟨6,14⟩,⟨7,16⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨7,8⟩,⟨7,8⟩,⟨13,14⟩,⟨13,14⟩,⟨17,19⟩,⟨18,23⟩,⟨18,23⟩,⟨21,27⟩,⟨21,27⟩,⟨23,31⟩,⟨23,31⟩,⟨24,35⟩,⟨25,39⟩,⟨25,39⟩,⟨26,43⟩,⟨26,43⟩,⟨26,47⟩,⟨18,43⟩,⟨19,46⟩,⟨19,46⟩,⟨19,49⟩,⟨19,49⟩,⟨19,52⟩,⟨19,52⟩,⟨19,55⟩,⟨19,55⟩,⟨9,47⟩,⟨9,47⟩,⟨9,49⟩,⟨9,49⟩,⟨9,49⟩,⟨9,51⟩,⟨9,51⟩,⟨9,52⟩,⟨9,52⟩,⟨9,52⟩,⟨9,53⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,58⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨9,57⟩,⟨19,73⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,71⟩,⟨19,69⟩,⟨19,69⟩,⟨19,69⟩,⟨28,76⟩,⟨28,76⟩,⟨28,76⟩,⟨28,73⟩,⟨28,73⟩,⟨28,73⟩,⟨27,70⟩,⟨27,70⟩,⟨27,67⟩,⟨27,67⟩,⟨27,67⟩,⟨27,64⟩,⟨35,68⟩,⟨35,65⟩,⟨35,65⟩,⟨35,61⟩,⟨35,61⟩,⟨34,58⟩,⟨34,58⟩,⟨34,54⟩,⟨34,54⟩,⟨38,52⟩,⟨38,52⟩,⟨36,48⟩,⟨33,45⟩,⟨31,40⟩,⟨31,40⟩,⟨28,35⟩,⟨24,30⟩,⟨24,30⟩,⟨20,24⟩,⟨22,25⟩,⟨16,18⟩,⟨16,18⟩,⟨8,9⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩]
def localHeights17 (i : ℕ) : ℕ×ℕ := localArray17[i]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_0 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_32 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_64 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_96 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_128 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_160 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_192 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_224 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_256 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_288 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_320 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_352 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_384 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_416 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_448 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_480 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_512 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_544 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_576 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_608 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_640 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_672 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_704 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem checked17_736 : ∀ i : Fin 32, localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 (736+i.val) := by decide +kernel

theorem checked17 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 i := by
  change i < 768 at hi
  by_cases h0 : i < 32
  · have hh := checked17_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := checked17_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := checked17_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := checked17_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := checked17_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := checked17_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := checked17_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := checked17_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := checked17_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := checked17_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := checked17_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := checked17_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := checked17_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := checked17_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := checked17_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := checked17_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := checked17_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := checked17_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := checked17_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := checked17_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := checked17_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := checked17_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := checked17_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := checked17_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass17 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights17 i).1+(localHeights17 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((670/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c3]
  have hsmall : ((0/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> try exact norm_nonneg _
  by_cases hcut0 : γ ≤ ((48:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((36:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((36:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((24:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((12:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((12:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((12:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((36:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((36:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((42:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((36:ℝ)*(Real.pi/768)) ((42:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((42:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((42:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((36:ℝ)*(Real.pi/768)) ((42:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((42:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
            91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((32:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((60:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((54:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((54:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
            91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((54:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
            91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((66:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((66:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((72:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
              91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase12,localGrid] using And.intro hL1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
              91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((60:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((54:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((54:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((54:ℝ)*(Real.pi/768)) ((60:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
            91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        by_cases hcut3 : γ ≤ ((66:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((60:ℝ)*(Real.pi/768)) ((66:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
            91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((72:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((66:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR1 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
              91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((78:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR1 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
