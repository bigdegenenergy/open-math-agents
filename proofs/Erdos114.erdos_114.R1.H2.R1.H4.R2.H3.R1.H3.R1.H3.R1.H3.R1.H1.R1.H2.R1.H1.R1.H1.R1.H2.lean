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

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0700,0x400700,0x90008400701,0xf000f400702,0x150014400703,0x1c001a400804,0x21001e400805,0x260022410806,0x2c0026410807,0x310029410808,0x310029420808,0x35002d420809,0x37002f420909,0x3c003242090a,0x3c003243090a,0x40003543090b,0x45003744090c,0x4a003a44090d,0x4a003a45090d,0x4e003c45090e,0x4e003c46090e,0x550041460a0f,0x590043470a10,0x590043480a10,0x5e0045480a11,0x5e0045490a11,0x620047490a12,0x6200474a0a12,0x6700484a0a13,0x6700484b0a13,0x69004c4b0b13,0x6e004e4c0b14,0x73004f4d0b15,0x73004f4e0b15,0x73004f4f0b15,0x7700504f0b16,0x770050500b16,0x7a0055500c16,0x7e0056510c17,0x7e0056520c17,0x7e0056530c17,0x81005a530d17,0x81005a540d17,0x7c0059540d16,0x7e005c540e16,0x79005b530e15,0x740059530e14,0x740059520e14,0x6f0056520e13,0x6f0056510e13,0x710059510f13,0x6c0057510f12,0x6c0057500f12,0x670054500f11,0x6700544f0f11,0x6200514f0f10,0x6200514e0f10,0x5d004e4e0f0f,0x5d004e4d0f0f,0x58004b4d0f0e,0x58004b4c0f0e,0x5200474c0f0d,0x5400494c100d,0x4e00454b100c]
  | 1 => #[0x4900414a100b,0x43003d49100a,0x3e0038481009,0x380034471008,0x380034461008,0x32002f461007,0x2c002a451006,0x260024441005,0x270025441105,0x20001f431104,0x1a0019421103,0x120012421102,0x120012411102,0xa000a411101,0xa000a401101,0x401100,0x3f1100,0x3e1100,0x3e1101,0x3d1101,0x3d1102,0x3c1202,0x3c1203,0x3c1204,0x3b1204,0x3b1205,0x3a1205,0x400023a1206,0x10000d391207,0x1e001a391208,0x23001e381209,0x2c002738120a,0x32002c37130b,0x3a003337130c,0x42003937130d,0x49003f37130e,0x50004437130f,0x540047361310,0x560049371310,0x5c004e371311,0x630052371312,0x6a0058371413,0x6c005a381413,0x72005e381414,0x780061381415,0x7a0063391415,0x7b00643a1415,0x8100673a1416,0x8300693b1416,0x8a006d3c1417,0x8b006e3d1417,0x8e00713e1517,0x9000723f1517,0x910073401517,0x910073411517,0x910073421517,0x910073431517,0x8b0070431516,0x8b0070441516,0x85006d451515,0x85006d461515,0x80006a461514,0x81006c461614,0x7b0069471613]
  | 2 => #[0x760065471612,0x700061471611,0x6a005d481610,0x6a005d471610,0x65005948160f,0x65005947160f,0x5f005547160e,0x59005147160d,0x54004c47160c,0x4e004747160b,0x48004346160a,0x42003e461609,0x3c0038451608,0x360033451607,0x2f002d441606,0x290027441605,0x290027431605,0x220021431704,0x1b001b421703,0x140013421702,0x140013411702,0xb000b411701,0xb000b401701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1701,0x3d1702,0x3c1702,0x3b1703,0x3b1704,0x3a1704,0x3a1705,0x391705,0x391706,0x381706,0x371707,0x170014371708,0xe000b361708,0x1f001b361709,0x190015351709,0x26002135170a,0x21001c34170a,0x2c002734170b,0x28002333170b,0x32002c33170c,0x2f002832170c,0x38003132170d,0x35002e31170d,0x3e003631170e,0x3b003330170e,0x44003a30170f,0x4100382f170f,0x4a003f2f1710,0x47003c2e1710,0x4f00432e1711,0x4d00412d1711,0x5500472d1712,0x5300452c1712,0x5a004b2c1713,0x5800492b1713,0x60004f2b1714,0x5e004d2a1714]
  | 3 => #[0x6600532a1715,0x640051291715,0x6b0057291716,0x690055281716,0x71005a281717,0x73005c291717,0x74005d2a1717,0x76005f2b1717,0x7700602c1717,0x72005d2d1716,0x74005e2e1716,0x6e005b2f1715,0x70005d301715,0x72005e311715,0x6b0059311714,0x6d005b321714,0x680058331713,0x630054341712,0x650056351712,0x5e0051351711,0x600053361711,0x59004e361710,0x5b004f371710,0x57004c38170f,0x52004939170e,0x4b004339170d,0x4d00443a160d,0x46003f3a160c,0x4800413b160c,0x42003b3b160b,0x3d00383c160a,0x3600323c1609,0x3a00353d1609,0x32002f3d1608,0x2f002c3e1607,0x2700253e1606,0x1f001e3e1605,0x2400233f1605,0x1d001c3f1604,0x1400133f1603,0x600063f1602,0x3f1601,0x3f1600,0x700063e1603,0x1600153e1604,0x1500143e1504,0x1f001d3e1505,0x1900173d1505,0x2200203d1506,0x2a00273d1507,0x2e002b3c1508,0x3600313c1509,0x32002e3b1509,0x3a00343b150a,0x3700313a150a,0x3e00383a150b,0x42003b39150c,0x47003e38150d,0x4b004237150e,0x50004536150f,0x550048351510,0x520046341510,0x59004c341511,0x57004a331511]
  | 4 => #[0x5d004d331412,0x5b004b321412,0x5f004e311413,0x5e004d301413,0x640052301414,0x6300502f1414,0x6800532e1415,0x6600512d1415,0x6b00552c1416,0x6900532b1416,0x6e00562a1417,0x6c00542a1317,0x6b0052291317,0x690051281317,0x5f0049281216,0x61004b291216,0x5a0046291215,0x5c00472a1215,0x5500422a1214,0x5700442b1214,0x4f003f2b1213,0x4f003e2c1113,0x4800382c1112,0x4a003b2d1112,0x4200352d1111,0x4500372e1111,0x3d00312e1110,0x4000332f1110,0x37002c2f110f,0x3a002f30110f,0x31002830110e,0x35002b31110e,0x2b002331110d,0x2f002732110d,0x23001b32100c,0x27002033100c,0x1c001533100b,0x21001b34100b,0x13000e34100a,0x1b001535100a,0x40001351009,0x13000e361009,0x361008,0x70004371008,0x371007,0x381006,0x391006,0x391005,0x3a1005,0x3a0f04,0x3b0f04,0x3c0f03,0x3c0f02,0x3d0f02,0x3d0f01,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0xa000a400f01,0xa000a410f01,0x120011410f02,0x120011420e02,0x190018420e03]
  | 5 => #[0x1f001e420e04,0x1f001e430e04,0x250023430e05,0x2b0028440e06,0x31002d440e07,0x370032440e08,0x370032450e08,0x3c0036450e09,0x400039450d0a,0x46003d450d0b,0x46003d460d0b,0x4b0040460d0c,0x500043460d0d,0x550047460d0e,0x5a0049460d0f,0x5d0049460c10,0x62004c450c11,0x67004e450c12,0x6b0050450c13,0x6b0050440c13,0x700052440c14,0x6e004e440b14,0x73004f430b15,0x73004f420b15,0x770050420b16,0x770050410b16,0x770050400b16,0x79004c400a17,0x77004c3f0a17,0x76004b3e0a17,0x74004a3d0a17,0x7300493c0a17,0x7100493b0a17,0x6e00433b0917,0x6c00433a0917,0x6b0042390917,0x640040380916,0x5f0039370816,0x5a0038370815,0x580037360815,0x530035360814,0x510033350814,0x48002c350713,0x43002a350712,0x3d0027350711,0x370023350710,0x31002035070f,0x2c001b35060f,0x25001635060e,0x1c001035060d,0x19000e36060c,0x9000336060b,0x37060a,0x370509,0x380508,0x390507,0x390506,0x3a0505,0x3b0504,0x3b0404,0x3c0403,0x3c0402,0x3d0402,0x3d0401]
  | 6 => #[0x3e0401,0x3e0400,0x3f0400,0x400300,0x70007400301,0x70007410301,0xd000c410302,0xd000c420302,0x12000f430303,0x170012430304,0x170012440304,0x1b0015440305,0x1b0015450305,0x1f0017450306,0x1f0017460306,0x200012460207,0x240012470208,0x270012480209,0x2b001249020a,0x2e00134a020b,0x2900094b010c,0x2b00094c010d,0x2d00094d010e,0x2f00094e010f,0x3100094e0110,0x3100094f0110,0x4f0011,0x500011,0x500012,0x510012,0x510013,0x520014,0x520015,0x530015,0x530016,0x530017,0x520017,0x3a0009520117,0x3a0009510117,0x3a0009500117,0x3a00094f0117,0x4b00134f0217,0x4900134e0216,0x4900134d0216,0x4700134d0215,0x4700134c0215,0x51001c4c0315,0x51001c4b0315,0x4e001c4a0314,0x4c001c490313,0x4c001c480313,0x49001c480312,0x49001c470312,0x4b0024470411,0x4b0024460411,0x480023460410,0x480023450410,0x44002345040f,0x44002344040f,0x41002344040e,0x41002943050d,0x3d002843050c,0x3d002842050c,0x39002742050b]
  | 7 => #[0x34002641050a,0x300024410509,0x2e0025400608,0x290022400607,0x24001f400606,0x1f001b400605,0x1200103f0604,0x900083f0603,0x3f0602,0x3f0702,0x3f0701,0x400800,0x90009400801,0x10000f400802,0x160015400803,0x270023410906,0x2d0027410907,0x32002b410908,0x32002b420908,0x47003a440a0c,0x4b003d440a0d,0x4b003d450a0d,0x50003f450a0e,0x50003f460a0e,0x600049490b11,0x65004a490b12,0x65004a4a0b12,0x69004c4a0b13,0x7500534e0c15,0x7500534f0c15,0x7a00554f0c16,0x81005a520d17,0x83005e540e17,0x76005c520f14,0x710059520f13,0x6300534e1010,0x5e00504e100f,0x5e00504d100f,0x59004c4d100e,0x59004c4c100e,0x390035471108,0x390035461108,0x330030461107,0x2d002a451106,0x3f1200,0x3e1200,0x3e1201,0x3d1201,0x3d1202,0x240020381309,0x2e002838130a,0x640054371412,0x8d00703d1517,0x870070461615,0x220021431604,0x1b001a421603,0x130013421602,0x130013411602,0xb000b411601,0x6d00592f1615,0x6f005b301615,0x70005c311615,0x690057311614,0x6b0059321614]
  | 8 => #[0x660056331613,0x610053341612,0x630054351612,0x5d004f351611,0x5f0051361611,0x58004c361610,0x5a004e371610,0x55004b38160f,0x51004839160e,0x4a004239160d,0x1300133f1503,0x600053f1502,0x3f1501,0x3f1500,0x600053e1503,0x3600303a140a,0x3d00373a140b,0x41003a39140c,0x46003d38140d,0x4a004037140e,0x4f004436140f,0x530047351410,0x510045341410,0x58004a341411,0x560048331411,0x63004f301314,0x61004e2f1314,0x6600512e1315,0x64004f2d1315,0x6900522c1316,0x6700512b1316,0x68004f291217,0x67004e281217,0x5f0048291116,0x580043291115,0x5a00452a1115,0x5200402a1114,0x5500422b1114,0x4d003c2b1113,0x4800382d1012,0x4000322d1011,0x4300352e1011,0x3b002e2e1010,0x3e00312f1010,0x35002a2f100f,0x38002d30100f,0x2f002630100e,0x33002931100e,0x29002131100d,0x2d002532100d,0x1f0019340f0b,0x10000b340f0a,0x180013350f0a,0x350f09,0x10000c360f09,0x360f08,0x370f08,0x370f07,0x380f06,0x390f06,0x390f05,0x3a0f05,0x3a0e04,0x3b0e04]
  | 9 => #[0x3c0e03,0x3c0e02,0x3d0e02,0x3d0e01,0x3e0e01,0x3e0e00,0x3f0e00,0x400e00,0xa000a400e01,0xa000a410e01,0x120011410e02,0x180017420d03,0x1f001d420d04,0x1f001d430d04,0x250022430d05,0x2b0027440d06,0x30002c440d07,0x360031440d08,0x360031450d08,0x3b0035450d09,0x3f0037450c0a,0x44003b450c0b,0x44003b460c0b,0x49003e460c0c,0x4e0041460c0d,0x530044460c0e,0x580047460c0f,0x5b0047460b10,0x600049450b11,0x65004a450b12,0x69004c450b13,0x69004c440b13,0x6b0049440a14,0x70004a430a15,0x70004a420a15,0x74004b420a16,0x74004b410a16,0x74004b400a16,0x750047400917,0x7400463f0917,0x7300463e0917,0x7100453d0917,0x6f00443c0917,0x6a003e3b0817,0x69003d3a0817,0x67003c390817,0x61003a380816,0x5d0035380716,0x5b0034370716,0x560032370715,0x540031360715,0x4f0030360714,0x4d002e350714,0x440027350613,0x3e0024350612,0x390022350611,0x33001f350610,0x2e0019350510,0x27001535050f,0x20001135050e,0x16000a35050d,0x12000836050c,0x36050b,0x37040a]
  | 10 => #[0x370409,0x380408,0x390407,0x390406,0x3a0305,0x3b0304,0x3c0303,0x3c0302,0x3d0302,0x3d0301,0x3e0301,0x3e0300,0x3f0300,0x400200,0x70006400201,0x70006410201,0xc000a410202,0xc000a420202,0x10000d430203,0x15000f430204,0x15000f440204,0x190010440205,0x150009450105,0x190009450106,0x190009460106,0x1c0009460107,0x1f0009470108,0x210009480109,0x24000949010a,0x2600094a010b,0x4a000b,0x4b000c,0x4c000d,0x4d000e,0x4e000f,0x4e0010,0x4f0010,0x3a0009530117,0x4b0013510217,0x4b0013500217,0x53001c4e0316,0x53001c4d0316,0x51001c4d0315,0x520024490413,0x520024480413,0x4f0024480412,0x4f0024470412,0x4c002b450510,0x48002a45050f,0x48002a44050f,0x44002a44050e,0x37002941060a,0x320027410609,0x20001d400705,0x1400113f0704,0xb000a3f0703,0x1c001a410804,0x21001e410805,0x260022420806,0x2c0026420807,0x310029430808,0x35002d430809,0x37002f430909,0x3c003244090a]
  | 11 => #[0x40003544090b,0x40003545090b,0x45003745090c,0x45003746090c,0x4a003a46090d,0x4e003c47090e,0x550041480a0f,0x590043490a10,0x5e00454a0a11,0x6200474b0a12,0x6200474c0a12,0x6700484c0a13,0x6700484d0a13,0x69004c4d0b13,0x6e004e4d0b14,0x6e004e4e0b14,0x73004f500b15,0x770050510b16,0x7a0055520c16,0x7e0056540c17,0x81005a550d17,0x79005b540e15,0x5400494b100d,0x4e00454a100c,0x49004149100b,0x43003d48100a,0x3e0038471009,0x1300103b1206,0x1800153a1207,0x23001f3a1208,0x280023391209,0x30002b39120a,0x39003239130b,0x40003839130c,0x3d003638130c,0x44003c38130d,0x4b004138130e,0x52004638130f,0x5a004d391310,0x600051391311,0x660055391312,0x6f005d3a1413,0x7500603a1414,0x7700623b1414,0x7d00653b1415,0x7e00673c1415,0x8000683d1415,0x85006b3d1416,0x87006c3e1416,0x8e00703f1417,0x8f0071401417,0x910073441517,0x910073451517,0x910073461517,0x8b0070461516,0x8b0070471516,0x85006d471515,0x85006d481515,0x80006a481514,0x80006a491514,0x81006c491614,0x7b0069491613,0x760065491612,0x700061491611]
  | 12 => #[0x6a005d491610,0x65005949160f,0x5f005549160e,0x59005149160d,0x59005148160d,0x54004c48160c,0x4e004748160b,0x48004347160a,0x42003e471609,0x3c0038461608,0x2f002d451606,0x6d00582a1716,0x7900622d1717,0x7b00632e1717,0x7c00642f1717,0x7500602f1716,0x770061301716,0x790063311716,0x730060321715,0x750061331715,0x6e005c331714,0x70005e341714,0x6b005b351713,0x6d005c361713,0x660058361712,0x680059371712,0x640056381711,0x5d0051381710,0x5f0053391710,0x5b00503a170f,0x56004d3b170e,0x5000483b170d,0x5100493c160d,0x4b00433c160c,0x4700403d160b,0x40003b3d160a,0x43003e3e160a,0x3c00383e1609,0x3600323e1608,0x3200303f1607,0x2c00293f1606,0x1b001a401603,0x130013401602,0xb000b401601,0x401600,0x3e1602,0xb000a3d1504,0x1d001b3c1506,0x2600233c1507,0x2a00273b1508,0x2f002a3a1509,0x33002e39150a,0x3b003539150b,0x38003238150b,0x40003838150c,0x3d003637150c,0x44003c37150d,0x41003936150d,0x49003f36150e,0x46003d35150e,0x4e004335150f,0x4b004134150f,0x500044331510,0x550048321511]
  | 13 => #[0x590049311412,0x560048301412,0x5c004b2f1413,0x61004e2e1414,0x5f004d2d1414,0x6400502c1415,0x62004e2b1415,0x6700512a1416,0x660050291416,0x6d0055291417,0x381007,0x250023420e05,0x2b0028430e06,0x31002d430e07,0x3c0036440e09,0x400039440d0a,0x46003d440d0b,0x4b0040440d0c,0x500043440d0d,0x550047440d0e,0x5a0049440d0f,0x5d0049440c10,0x62004c430c11,0x67004e430c12,0x6b0050420c13,0x700052410c14,0x6e004e410b14,0x73004f410b15,0x73004f400b15,0x71004e3f0b15,0x76004f3f0b16,0x74004f3e0b16,0x73004e3d0b16,0x7000483a0a17,0x6e0047390a17,0x6d0046380a17,0x690041380917,0x670040370917,0x66003f360917,0x5f003c350916,0x590036340816,0x540034340815,0x520033330815,0x4d0030330814,0x430029330713,0x3d0026330712,0x370022330711,0x30001e330710,0x29001933070f,0x24001433060f,0x1b000e33060e,0x20001234060e,0x16000b34060d,0x34060c,0x10000735060c,0x35060b,0x36060a,0x360509,0x370508,0x380507,0x380506,0x390505,0x3a0504,0x3b0403]
  | 14 => #[0x2f00094d010f,0x500013,0x510014,0x510015,0x510016,0x510017,0x500017,0x3a00094e0117,0x3a00094d0117,0x4b00134d0217,0x4b00134c0217,0x4900134c0216,0x4900134b0216,0x4700134a0215,0x51001c490315,0x4e001c480314,0x4e001c470314,0x4c001c470313,0x4c001c460313,0x49001c460312,0x49001c450312,0x4b0024450411,0x4b0024440411,0x480023440410,0x480023430410,0x44002343040f,0x44002342040f,0x41002342040e,0x41002942050d,0x41002941050d,0x3d002841050c,0x39002740050b,0x34002640050a,0x300024400509,0x2d00213f0509,0x2a00213f0608,0x25001e3f0607,0x1f001a3f0606,0x1900163f0605,0x270023420906,0x2d0027420907,0x32002b430908,0x47003a450a0c,0x47003a460a0c,0x4b003d460a0d,0x50003f470a0e,0x6000494a0b11,0x65004a4b0b12,0x65004a4c0b12,0x69004c4c0b13,0x750053500c15,0x7a0055510c16,0x83005e550e17,0x290024391309,0x31002c39130a,0x680057391412,0x870070481615,0x81006c481614,0x72005d321615,0x74005f331615,0x6d005a331614,0x6f005c341614,0x6a0059351613,0x6c005b361613]
  | 15 => #[0x650056361612,0x670058371612,0x620055381611,0x5c0050381610,0x5e0052391610,0x59004f3a160f,0x55004c3b160e,0x4f00473b160d,0x1b001a401503,0x130013401502,0xb000b401501,0x401500,0x3e1502,0x32002d39140a,0x3a003439140b,0x37003138140b,0x3e003738140c,0x3c003437140c,0x43003b37140d,0x40003836140d,0x48003e36140e,0x45003c35140e,0x4c004135140f,0x4a003f34140f,0x4f0043331410,0x540046321411,0x5f004c2e1314,0x5d004a2d1314,0x62004d2c1315,0x60004c2b1315,0x65004f2a1316,0x63004d291316,0x380f07,0x250022420d05,0x2b0027430d06,0x30002c430d07,0x3b0035440d09,0x3f0037440c0a,0x44003b440c0b,0x49003e440c0c,0x4e0041440c0d,0x530044440c0e,0x580047440c0f,0x5b0047440b10,0x600049430b11,0x65004a430b12,0x69004c420b13,0x6b0049410a14,0x70004a410a15,0x70004a400a15,0x6e004a3f0a15,0x73004b3f0a16,0x71004a3e0a16,0x7000493d0a16,0x65003c380817,0x64003b370817,0x62003a360817,0x5b0037350816,0x570032350716,0x550031340716,0x50002f340715,0x4e002d330715,0x49002b330714,0x3f0023330613]
  | 16 => #[0x390021330612,0x33001d330611,0x2c0019330610,0x260013330510,0x1e000e33050f,0x13000733050e,0x1a000c34050e,0xc000434050d,0x34050c,0x35050c,0x35050b,0x36040a,0x360409,0x370408,0x380407,0x380406,0x390305,0x3a0304,0x3b0303,0x4d000f,0x4b00134e0217,0x53001c4c0316,0x53001c4b0316,0x51001c4a0315,0x520024470413,0x520024460413,0x4f0024460412,0x4f0024450412,0x4c002b430510,0x48002a43050f,0x48002a42050f,0x44002a42050e,0x37002940060a,0x320027400609,0x2f00243f0609,0x1a00173f0705,0x3f0900,0x400900,0x90009400901,0x10000f400902,0x160015400903,0x1c001a400904,0x22001f400905,0x230020400a05,0x280025410a06,0x2e0029410a07,0x33002d410a08,0x33002d420a08,0x380030420a09,0x3d0034420a0a,0x3d0034430a0a,0x420037430a0b,0x48003c440b0c,0x4d003f440b0d,0x4d003f450b0d,0x520042450b0e,0x520042460b0e,0x570044460b0f,0x5b0047470b10,0x5b0047480b10,0x600049480b11,0x62004c490c11,0x67004e490c12,0x67004e4a0c12]
  | 17 => #[0x6b00504a0c13,0x6b00504b0c13,0x7000524c0c14,0x7500534d0c15,0x7700574e0d15,0x7700574f0d15,0x7c00594f0d16,0x7c0059500d16,0x81005a510d17,0x83005e520e17,0x83005e530e17,0x860062540f17,0x810060540f16,0x7b005e530f15,0x76005c530f14,0x78005e521014,0x73005c521013,0x73005c511013,0x6e0059511012,0x6e0059501012,0x680056501011,0x6800564f1011,0x6300534f1010,0x5a004e4d110e,0x5a004e4c110e,0x55004a4c110d,0x4f00464b110c,0x4a00424a110b,0x44003e49110a,0x3f0039481109,0x2e002b451206,0x270025441205,0x21001f431204,0x1a0019421203,0x130012421202,0x130012411202,0xa000a411201,0xa000a401201,0x401200,0x3c1302,0x3c1303,0x3c1304,0x3b1304,0x3b1305,0x3a1305,0x800063a1306,0x11000f391307,0x1f001b391308,0x51004637140f,0x550049361410,0x57004b371410,0x5e004f371411,0x7b0065391515,0x7d00663a1515,0x83006a3a1516,0x84006b3b1516,0x8c006f3c1517,0x920076421617,0x920076431617,0x8d0073431616,0x8d0073441616,0x870070451615,0x3c0039451708,0x360033451707]
  | 18 => #[0x30002e441706,0x290028441705,0x290028431705,0x72005b2a1617,0x74005d2b1617,0x76005e2c1617,0x70005b2d1616,0x72005c2e1616,0x3d00373c150a,0x3900343d1509,0x32002e3d1508,0x2e002b3e1507,0x2700253e1506,0x2400223f1505,0x1c001b3f1504,0x1500143e1404,0x1e001d3e1405,0x1800163d1405,0x22001f3d1406,0x2a00273d1407,0x2d002a3c1408,0x3500303c1409,0x31002d3b1409,0x3900333b140a,0x4d004236130f,0x520045351310,0x500043341310,0x560048341311,0x540046331311,0x5b004b331312,0x590049321312,0x5e004c311313,0x5c004b301313,0x62004d2d1215,0x6700502c1216,0x65004e2b1216,0x6a00512a1217,0x64004b281117,0x5d0046281116,0x550040291015,0x5700422a1015,0x50003d2a1014,0x52003f2b1014,0x4b00392b1013,0x4d003c2c1013,0x4600362c1012,0x38002c2e0f10,0x3b002e2f0f10,0x3300272f0f0f,0x36002b300f0f,0x2d0023300f0e,0x310027310f0e,0x27001e310f0d,0x2b0022320f0d,0x200019320f0c,0x25001e330f0c,0x190013330f0b,0x1d0016340e0b,0xb0007340e0a,0x160010350e0a,0x350e09,0xc0008360e09,0x360e08,0x370e08]
  | 19 => #[0x370e07,0x380e06,0x390e06,0x390e05,0x3a0e05,0x3c0d02,0x3d0d02,0x3d0d01,0x3e0d01,0x3e0d00,0x3f0d00,0x400d00,0xa000a400d01,0xa000a410d01,0x110011410d02,0x110011420d02,0x180017420c03,0x1e001c420c04,0x1e001c430c04,0x240022430c05,0x2a0027440c06,0x2f002b440c07,0x35002f440c08,0x35002f450c08,0x3a0033450c09,0x3e0036450b0a,0x430039450b0b,0x430039460b0b,0x48003c460b0c,0x4d003f460b0d,0x590043460a10,0x5e0045450a11,0x620047450a12,0x670048450a13,0x670048440a13,0x690045440914,0x6d0045430915,0x6d0045420915,0x710046420916,0x710046410916,0x6e0040400816,0x720041400817,0x7000403f0817,0x6f00403e0817,0x6d003f3d0817,0x6800393c0717,0x6600383b0717,0x6400373a0717,0x630037390717,0x58002f380616,0x56002e370616,0x52002d370615,0x50002c360615,0x460024360514,0x440023350514,0x3f0021350513,0x3a001f350512,0x34001c350511,0x280013350410,0x21000f35040f,0x19000a35040e,0xb000335040d,0x4000036040c,0x36030c]
  | 20 => #[0x36030b,0x37030a,0x370309,0x380308,0x390307,0x390306,0x3a0205,0x3b0204,0x3c0203,0x3c0202,0x3d0202,0x3d0201,0x3e0201,0x3e0100,0x3f0100,0x400100,0x60005400101,0x60005410101,0xa0007410102,0xa0007420102,0xe0009430103,0x120009430104,0x120009440104,0x440005,0x450005,0x450006,0x460006,0x460007,0x470008,0x480009,0x49000a,0x370009520114,0x380009520115,0x380009530115,0x390009530116,0x4b0013530217,0x4b0013520217,0x56001c510317,0x56001c500317,0x56001c4f0317,0x5b00244e0416,0x5b00244d0416,0x5800244d0415,0x5800244c0415,0x5800244b0415,0x5a002c4a0514,0x57002c490513,0x57002c480513,0x53002b480512,0x53002b470512,0x50002b470511,0x50002b460511,0x4c002b460510,0x4f0031450610,0x4b003045060f,0x4b003044060f,0x47002f44060e,0x43002e43060d,0x3f002d43060c,0x41003142070c,0x3d002f42070b,0x38002d41070a,0x34002a410709,0x2f0027400708]
  | 21 => #[0x2a0024400707,0x250021400706,0x1500133f0804,0xc000b3f0803,0x3f0802,0x3f0801,0x3f0800,0x1c001a410904,0x22001f410905,0x230020410a05,0x280025420a06,0x2e0029420a07,0x33002d430a08,0x380030430a09,0x3d0034440a0a,0x420037440a0b,0x420037450a0b,0x48003c450b0c,0x520042470b0e,0x570044480b0f,0x5b0047490b10,0x62004c4a0c11,0x67004e4b0c12,0x67004e4c0c12,0x6b00504c0c13,0x6b00504d0c13,0x7000524d0c14,0x7000524e0c14,0x770057500d15,0x7c0059510d16,0x7c0059520d16,0x860062550f17,0x7b005e540f15,0x55004a4b110d,0x4f00464a110c,0x4a004249110b,0x44003e48110a,0x3f0039471109,0x3d1302,0x1400123b1306,0x1900173a1307,0x2400203a1308,0x4c004338140e,0x53004838140f,0x5b004e391410,0x620053391411,0x8000693c1515,0x81006a3d1515,0x87006d3d1516,0x88006e3e1516,0x920076451617,0x920076461617,0x8d0073461616,0x8d0073471616,0x870070471615,0x3c0039461708,0x30002e451706,0x77005f2d1617,0x7900612e1617,0x7a00622f1617,0x74005e2f1616,0x75005f301616,0x770060311616,0x42003d3e150a]
  | 22 => #[0x3c00373e1509,0x3500323e1508,0x32002f3f1507,0x2b00293f1506,0xa00093d1404,0x1c001a3c1406,0x2500223c1407,0x2900263b1408,0x2e00293a1409,0x48003d34130f,0x4d0041331310,0x520044321311,0x570047311312,0x550045301312,0x5a00492f1313,0x5e00492b1215,0x63004c2a1216,0x380e07,0x240022420c05,0x2a0027430c06,0x2f002b430c07,0x3a0033440c09,0x3e0036440b0a,0x430039440b0b,0x520042440b0e,0x570044440b0f,0x590043440a10,0x5e0045430a11,0x620047430a12,0x670048420a13,0x690045410914,0x6d0045410915,0x6d0045400915,0x6b00453f0915,0x7000453f0916,0x6e00453e0916,0x69003f3d0816,0x6c003f3c0817,0x610036380717,0x5f0035370717,0x5e0034360717,0x52002c350616,0x50002b340616,0x4b0029340615,0x490028330615,0x3f0020330514,0x39001d330513,0x33001b330512,0x2d0017330511,0x1f000d330410,0x15000733040f,0x33040e,0x11000534040e,0x34040d,0x34040c,0x35030c,0x35030b,0x36030a,0x360309,0x370308,0x380307,0x380306,0x390205,0x3a0204]
  | 23 => #[0x3b0203,0x370009510114,0x380009510115,0x390009510116,0x56001c4e0317,0x56001c4d0317,0x56001c4c0317,0x5b00244c0416,0x5b00244b0416,0x5800244a0415,0x580024490415,0x5a002c480514,0x5a002c470514,0x57002c470513,0x57002c460513,0x53002b460512,0x53002b450512,0x50002b450511,0x50002b440511,0x4c002b440510,0x4f0031430610,0x4b003043060f,0x4b003042060f,0x47002f42060e,0x43002e42060d,0x43002e41060d,0x3f002d41060c,0x41003141070c,0x3d002f40070b,0x38002d40070a,0x34002a400709,0x3000273f0709,0x2b00243f0708,0x2600203f0707,0x21001c3f0706,0x1c00193f0805,0x3f0a00,0x400a00,0x90009400a01,0x100010400a02,0x170016400a03,0x1d001b400a04,0x230021400b05,0x290026410b06,0x2f002a410b07,0x34002e410b08,0x34002e420b08,0x390032420b09,0x3e0036420b0a,0x3e0036430b0a,0x430039430b0b,0x4e0041450c0d,0x530044450c0e,0x5d0049470c10,0x5d0049480c10,0x62004c480c11,0x64004f480d11,0x690051490d12,0x6900514a0d12,0x6e00534a0d13,0x6e00534b0d13,0x7200554b0d14,0x7200554c0d14,0x7700574c0d15]
  | 24 => #[0x7700574d0d15,0x79005b4d0e15,0x79005b4e0e15,0x7e005c4e0e16,0x7e005c4f0e16,0x7e005c500e16,0x83005e500e17,0x83005e510e17,0x860062520f17,0x860062530f17,0x880065531017,0x830063531016,0x830063521016,0x7d0061521015,0x78005e511014,0x74005e501113,0x6f005b501112,0x6f005b4f1112,0x6a00584f1111,0x6a00584e1111,0x6500554e1110,0x6500554d1110,0x5f00524d110f,0x5f00524c110f,0x5a004e4b110e,0x56004c4a120d,0x5000484a120c,0x4b004349120b,0x45003f48120a,0x3f003a471209,0x3a0035461208,0x340030451207,0x2e002b441206,0x270025431205,0x21001f421204,0x1a0019421303,0x130012421302,0x130012411302,0xb000a411301,0xb000a401301,0x401300,0x3f1300,0x3e1300,0x3e1301,0x3d1301,0xa00083a1406,0x130010391407,0x20001d391408,0x250021381409,0x2f002938140a,0x34002d37140b,0x5f0051371511,0x660056371512,0x6c005a371513,0x6e005c381513,0x740060381514,0x7a0064381515,0x8e00733d1617,0x9000743e1617,0x9100753f1617,0x920076401617,0x920076411617,0x60005647170e,0x5a005247170d]
  | 25 => #[0x54004d47170c,0x4f004847170b,0x4f004846170b,0x49004346170a,0x43003e461709,0x43003e451709,0x220021421704,0x6f0058281617,0x71005a291617,0x6f00592c1616,0x6b00572e1615,0x640054321613,0x59004c371510,0x54004938150f,0x50004639150e,0x49004139150d,0x4c00433a150d,0x45003e3a150c,0x4700403b150c,0x41003a3b150b,0x500053f1402,0x3f1401,0x3f1400,0x3e1402,0x500043e1403,0x2d00283a1309,0x36002f38130b,0x3f003636130d,0x46003c36130e,0x44003a35130e,0x4b003f321310,0x500042311311,0x550045311212,0x530043301212,0x5800462f1213,0x5600452e1213,0x5d004a2e1214,0x5b00482d1214,0x60004b2c1215,0x620048281017,0x5b0043281016,0x5d0045291016,0x55003f2a0f15,0x4e003a2a0f14,0x50003c2b0f14,0x4800372b0f13,0x4b00392c0f13,0x4300332c0f12,0x4600352d0f12,0x3e002f2d0f11,0x4100322e0f11,0x3600292e0e10,0x39002c2f0e10,0x3000252f0e0f,0x340028300e0f,0x2b0020300e0e,0x2f0024310e0e,0x24001c310e0d,0x290020320e0d,0x1e0016320e0c,0x23001b330e0c,0x160010330e0b,0x350d09,0x70003360d09]
  | 26 => #[0x360d08,0x370d08,0x370d07,0x380d06,0x390d06,0x390d05,0x3a0d05,0x3a0d04,0x3b0d04,0x3b0d03,0x3c0c02,0x3d0c02,0x3d0c01,0x3e0c01,0x3e0c00,0x3f0c00,0x400c00,0xa0009400c01,0xa0009410c01,0x110011410c02,0x170016420b03,0x1e001c420b04,0x230021420b05,0x230021430b05,0x290026430b06,0x2f002a430b07,0x34002e430b08,0x34002e440b08,0x390032440b09,0x50003f440a0e,0x550041440a0f,0x57003f440910,0x57003f430910,0x5c0041430911,0x600042430912,0x600042420912,0x640044420913,0x66003f410814,0x6a0040410815,0x6a0040400815,0x68003f3f0815,0x6c00403f0816,0x6b003f3e0816,0x6700393e0716,0x6500393d0716,0x6900393d0717,0x5e0030390617,0x5c002f380617,0x5b002f370617,0x59002e360617,0x530027360517,0x510026350517,0x4d0025350516,0x4b0024340516,0x460023340515,0x440021330515,0x380019330414,0x330017330413,0x2f0015320413,0x290012320412,0x170006320311,0x130005330310,0x33030f,0x33030e]
  | 27 => #[0x34030d,0x34030c,0x34020c,0x35020b,0x35020a,0x36020a,0x360209,0x370208,0x380107,0x380106,0x390106,0x390105,0x3a0105,0x3a0104,0x3b0104,0x3b0103,0x3c0102,0x3d0102,0x3d0101,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x410001,0x410002,0x420002,0x420003,0x430004,0x460008,0x470009,0x48000a,0x49000b,0x4a000c,0x4b000d,0x4c000e,0x4d0010,0x3300094e0111,0x3400094f0112,0x3500094f0113,0x350009500113,0x370009500114,0x450013500214,0x470013500215,0x470013510215,0x490013510216,0x53001c510316,0x5e00244f0417,0x5e00244e0417,0x5e00244d0417,0x64002c4d0517,0x64002c4c0517,0x61002c4c0516,0x61002c4b0516,0x61002c4a0516,0x5e002c4a0515,0x5e002c490515,0x5e002c480515,0x5f0033480614,0x5f0033470614,0x5b0032470613,0x5b0032460613,0x570032460612,0x570032450612]
  | 28 => #[0x560037440711,0x520037440710,0x520037430710,0x4e003543070f,0x4e003542070f,0x4a003442070e,0x46003341070d,0x43003441080c,0x3f003240080b,0x3a002f40080a,0x35002d400809,0x32002a3f0809,0x2d00263f0808,0x2700223f0807,0x23001f3f0906,0x1d001a3f0905,0x1600143f0904,0xd000c3f0903,0x3f0902,0x3f0901,0x3f0b00,0x400b00,0x90009400b01,0x110010400b02,0x170016400b03,0x1e001c400b04,0x240022400c05,0x2a0027410c06,0x2f002b410c07,0x35002f410c08,0x35002f420c08,0x3a0033420c09,0x3f0037420c0a,0x3f0037430c0a,0x44003b430c0b,0x500043450d0d,0x550047450d0e,0x5f004c470d10,0x5f004c480d10,0x650051480e11,0x6a0054490e12,0x6a00544a0e12,0x6f00564a0e13,0x6f00564b0e13,0x7400594b0e14,0x7400594c0e14,0x79005b4c0e15,0x8100604e0f16,0x8100604f0f16,0x810060500f16,0x860062500f17,0x860062510f17,0x880065521017,0x840066521116,0x7f0064521115,0x7a0061511114,0x74005e511113,0x71005e4f1212,0x6b005a4f1211,0x6b005a4e1211,0x6600574e1210,0x6600574d1210,0x6100534d120f,0x6100534c120f]
  | 29 => #[0x5b00504c120e,0x5b00504b120e,0x56004c4b120d,0x46004048130a,0x40003b471309,0x3a0036461308,0x340031451307,0x2e002c451306,0x2e002c441306,0x280026441305,0x280026431305,0x210020431304,0x210020421304,0x3e1400,0x3e1401,0x3d1401,0x3d1402,0x3c1402,0x3c1403,0x3c1404,0x3b1404,0x3b1405,0x3a1405,0x35002f37150b,0x57004a361510,0x7d0067391615,0x7e00683a1615,0x84006c3a1616,0x86006d3b1616,0x8d00723c1617,0x7d006a471713,0x770067471712,0x710063471711,0x6c005f471710,0x66005b47170f,0x5c004b2a1614,0x6400512a1615,0x62004f291615,0x690055291616,0x680053281616,0x680055311514,0x6a0057321514,0x630052321513,0x650054331513,0x600051341512,0x620052351512,0x5b004e351511,0x5d004f361511,0x3800333d1409,0x31002d3d1408,0x2e002b3e1407,0x2600243e1406,0x2400223f1405,0x1c001b3f1404,0x1300123f1403,0x3e1302,0x300033e1303,0x1400133e1304,0x900073d1304,0x1700163d1305,0x1b00193c1306,0x2500223c1307,0x2900253b1308,0x39003137120c]
  | 30 => #[0x3e003536120d,0x45003b36120e,0x42003835120e,0x47003c34120f,0x4c003f331210,0x49003d321210,0x500042321211,0x4e0040311211,0x5b00472e1114,0x5900452d1114,0x5e00482c1115,0x5c00472b1115,0x61004a2a1116,0x5f0045280f17,0x580040280f16,0x5a0042290f16,0x53003d290f15,0x52003c2a0e15,0x4b00372a0e14,0x4d00392b0e14,0x4600342b0e13,0x4800362c0e13,0x4100302c0e12,0x4300332d0e12,0x3b002d2d0e11,0x3e002f2e0e11,0x2e00222f0d0f,0x310025300d0f,0x28001e300d0e,0x2c0021310d0e,0x220019310d0d,0x27001d320d0d,0x1b0013320d0c,0x210019330d0c,0x12000c330d0b,0x1a0013340d0b,0x30000340d0a,0x13000d350d0a,0x350c09,0x360c09,0x360c08,0x370c08,0x370c07,0x380c06,0x390c06,0x390c05,0x3a0c05,0x3a0c04,0x3b0c04,0x3b0c03,0x3c0b02,0x3d0b02,0x3d0b01,0x3e0b01,0x3e0b00,0x90009410b01,0x110010410b02,0x170016420a03,0x1d001b420a04,0x230020420a05,0x230020430a05,0x280025430a06,0x2e0029430a07,0x33002d440a08]
  | 31 => #[0x380030440a09,0x4e003c44090e,0x53003e44090f,0x51003a44080f,0x55003b440810,0x55003b430810,0x59003d430811,0x5d003e430812,0x5d003e420812,0x62003e420813,0x5e0039420713,0x620039410714,0x66003a410715,0x66003a400715,0x6500393f0715,0x69003a3f0716,0x6300333e0616,0x6100323d0616,0x6500323d0617,0x6300323c0617,0x6100313b0617,0x5a002a3a0517,0x590029390517,0x570029380517,0x550028370517,0x4c0020360417,0x4a001f350417,0x46001e350416,0x44001d340416,0x3f001c340415,0x340013330315,0x2f0011330314,0x2a000f330313,0x26000d320313,0x1f000a320312,0x320211,0x330210,0x33020f,0x33020e,0x34010d,0x34010c,0x35010b,0x35010a,0x36010a,0x360109,0x370108,0x370008,0x380007,0x380006,0x390006,0x390005,0x3a0005,0x3a0004,0x3b0004,0x3b0003,0x3c0002,0x3d0002,0x3d0001,0x26000949010b,0x2900094a010c,0x2b00094b010d,0x2d00094c010e,0x3c00134d0210,0x3c00134e0210]
  | 32 => #[0x3e00134e0211,0x4100134f0212,0x4300134f0213,0x4c001c500313,0x4e001c500314,0x51001c500315,0x51001c510315,0x5b0024510416,0x5e0024510417,0x5e0024500417,0x64002c500517,0x64002c4f0517,0x64002c4e0517,0x6900334d0617,0x6900334c0617,0x6600334c0616,0x6600334b0616,0x6600334a0616,0x6200334a0615,0x620033490615,0x66003a490715,0x66003a480715,0x620039480714,0x620039470714,0x5e0039470713,0x5e0039460713,0x5a0038460712,0x5a0038450712,0x59003d440811,0x51003a43080f,0x51003a42080f,0x4c003842080e,0x48003641080d,0x4a003a41090d,0x45003741090c,0x40003540090b,0x3c003240090a,0x37002f400909,0x33002c3f0909,0x2e00283f0908,0x2a00253f0a07,0x2400203f0a06,0x1d001b3f0a05,0x1600153f0a04,0xe000d3f0a03,0x3f0a02,0x3f0a01,0x110011400c02,0x180017400c03,0x1e001c400c04,0x250022400d05,0x2b0027410d06,0x30002c410d07,0x360031410d08,0x360031420d08,0x3b0035420d09,0x400039420d0a,0x400039430d0a,0x46003d430d0b,0x4c0042440e0c,0x510045440e0d,0x510045450e0d,0x560049450e0e,0x560049460e0e]
  | 33 => #[0x5b004c460e0f,0x60004f470e10,0x60004f480e10,0x6c00574a0f12,0x7100594a0f13,0x7100594b0f13,0x76005c4b0f14,0x76005c4c0f14,0x7b005e4c0f15,0x7b005e4d0f15,0x7b005e4e0f15,0x8300634e1016,0x8300634f1016,0x830063501016,0x880065501017,0x880065511017,0x8a0068521117,0x8a0068531117,0x840066531116,0x810066521215,0x7b0064511214,0x760061511213,0x760061501213,0x71005e501212,0x6700594d1310,0x6200554d130f,0x6200554c130f,0x5c00514c130e,0x5c00514b130e,0x57004d4b130d,0x57004d4a130d,0x5100494a130c,0x4b004449130b,0x2f002c451406,0x2f002c441406,0x280026441405,0x280026431405,0x210020431404,0x210020421404,0x1a001a421403,0x130013421402,0x130013411402,0xb000b411401,0xb000b401401,0x401400,0x3b1505,0x3a1505,0xc000a3a1506,0x140012391507,0x21001e391508,0x260022381509,0x30002b38150a,0x6d005c371613,0x6f005e381613,0x750062381614,0x7b0066381615,0x8e0075441716,0x880072451715,0x880072461715,0x82006e461714,0x46003b2e1610,0x4e00412e1611,0x4b003f2d1611,0x5300452d1612]
  | 34 => #[0x5100432c1612,0x5900492c1613,0x5700472b1613,0x5e004d2b1614,0x74005c2c1517,0x6d00572c1516,0x6f00582d1516,0x70005a2e1516,0x6900552e1515,0x6b00572f1515,0x6d0058301515,0x4f004539140e,0x48003f39140d,0x4a00423a140d,0x44003c3a140c,0x46003f3b140c,0x4000393b140b,0x3c00363c140a,0x1300123f1303,0x400043f1302,0x3f1301,0x1a00183c1206,0x2400213c1207,0x2800243b1208,0x2c00273a1209,0x38003139120b,0x35002e38120b,0x3c003438120c,0x45003a34110f,0x4a003d331110,0x48003b321110,0x4f0040321111,0x4c003e311111,0x530043311112,0x510041301112,0x5600442f1113,0x5400422e1113,0x5c00452c1015,0x5a00442b1015,0x5f00472a1016,0x5c0041280e17,0x55003d280e16,0x57003e290e16,0x50003a290e15,0x4b00362b0d14,0x4300302b0d13,0x4600332c0d13,0x3e002d2c0d12,0x4100302d0d12,0x39002a2d0d11,0x3c002c2e0d11,0x3300262e0d10,0x3700292f0d10,0x2b001f2f0c0f,0x2f0022300c0f,0x25001a300c0e,0x29001e310c0e,0x1f0015310c0d,0x24001a320c0d,0x170010320c0c,0x1e0016330c0c,0xe0008330c0b,0x170010340c0b,0x340c0a]
  | 35 => #[0xf0009350c0a,0x350b09,0x360b09,0x360b08,0x370b08,0x370b07,0x380b06,0x390b06,0x390b05,0x3a0b05,0x3a0b04,0x3b0b04,0x3b0b03,0x3c0a02,0x3d0a02,0x3d0a01,0x3e0a01,0x3e0a00,0x90009410a01,0x100010410a02,0x160015420903,0x1c001a420904,0x22001f420905,0x22001f430905,0x270023430906,0x2d0027430907,0x32002b440908,0x37002f440909,0x35002d440809,0x3a002f44080a,0x3f003244080b,0x43003444080c,0x48003644080d,0x4c003844080e,0x4a003444070e,0x4e003544070f,0x560037430711,0x5a0038430712,0x5a0038420712,0x5b0032420613,0x5f0033410614,0x620033410615,0x620033400615,0x6100333f0615,0x5c002c3f0515,0x5f002c3f0516,0x5e002b3e0516,0x5c002b3d0516,0x5f002b3d0517,0x5e002b3c0517,0x5c002a3b0517,0x5400223a0417,0x520022390417,0x500021380417,0x4e0021370417,0x460019370317,0x440018360317,0x420017350317,0x3e0016350316,0x3b0015340316,0x370014340315,0x28000b330215,0x230009330214,0x1d0007330213]
  | 36 => #[0x170005320213,0x320112,0x320111,0x330110,0x33010f,0x33010e,0x33000e,0x34000d,0x34000c,0x35000b,0x35000a,0x36000a,0x360009,0x150009440105,0x1f0009460108,0x210009470109,0x2b001248020a,0x2e001349020b,0x3100134a020c,0x3400134b020d,0x3700134c020e,0x3c001b4c030e,0x40001b4d030f,0x43001b4d0310,0x43001b4e0310,0x46001b4e0311,0x49001c4f0312,0x4c001c4f0313,0x520024500413,0x550024500414,0x580024500415,0x580024510415,0x5e002c510515,0x61002c510516,0x64002c510517,0x690033500617,0x6900334f0617,0x6900334e0617,0x6e003a4d0717,0x6e003a4c0717,0x6a003a4c0716,0x6a003a4b0716,0x6a003a4a0716,0x66003a4a0715,0x6a0040490815,0x6a0040480815,0x66003f480814,0x66003f470814,0x62003e470813,0x62003e460813,0x5d003e460812,0x600042450912,0x5c0041440911,0x53003e43090f,0x53003e42090f,0x4e003c42090e,0x4b003d410a0d,0x47003a410a0c,0x420037400a0b,0x3d0034400a0a,0x380030400a09,0x35002d3f0a09,0x2f00293f0a08,0x2b00263f0b07]
  | 37 => #[0x2500213f0b06,0x1e001c3f0b05,0x1700153f0b04,0xe000d3f0b03,0x3f0b02,0x3f0b01,0x110011400d02,0x180017400d03,0x1f001d400d04,0x250023400e05,0x2b0028410e06,0x31002d410e07,0x370032410e08,0x370032420e08,0x3c0036420e09,0x41003a420e0a,0x41003a430e0a,0x47003e430e0b,0x520047450f0d,0x58004b450f0e,0x58004b460f0e,0x5d004e460f0f,0x620051470f10,0x620051480f10,0x670054480f11,0x6c0057490f12,0x6e00594a1012,0x73005c4a1013,0x73005c4b1013,0x78005e4b1014,0x78005e4c1014,0x7d00614c1015,0x7d00614d1015,0x7d00614e1015,0x8400664f1116,0x840066501116,0x8a0068501117,0x8a0068511117,0x8c006b521217,0x8c006b531217,0x860069531216,0x860069521216,0x7d0066511314,0x770063511313,0x770063501313,0x720060501312,0x7200604f1312,0x6d005c4f1311,0x6d005c4e1311,0x6700594e1310,0x58004e4a140d,0x52004a4a140c,0x4c004549140b,0x47004148140a,0x41003c471409,0x3b0037461408,0x350032451407,0x3e1500,0x3e1501,0x3d1501,0x3d1502,0x3c1502,0x3c1503,0x3c1504]
  | 38 => #[0x3b1504,0x3e003737160c,0x45003d37160d,0x4a004136160e,0x51004736160f,0x600053371611,0x940078401717,0x940078411717,0x940078421717,0x940078431717,0x8e0075431716,0x1f001b34160a,0x2b002534160b,0x27002133160b,0x31002b33160c,0x2d002732160c,0x37002f32160d,0x34002c31160d,0x3d003431160e,0x3a003130160e,0x42003930160f,0x4000362f160f,0x48003d2f1610,0x6f0057291517,0x7000592a1517,0x72005a2b1517,0x610050321413,0x630052331413,0x5f004f341412,0x600051351412,0x5a004c351411,0x5c004e361411,0x3b00353c130a,0x34002f3c1309,0x3700333d1309,0x30002d3d1308,0x2d002a3e1307,0x2600233e1306,0x1e001c3e1305,0x2300213f1305,0x1b001a3f1304,0x3f1201,0x3e1202,0x3e1203,0x1400123e1204,0x700063d1204,0x1700153d1205,0x2b00263a1109,0x2f002939110a,0x37003039110b,0x33002d38110b,0x3b003338110c,0x38003037110c,0x3c003336110d,0x43003936110e,0x41003635110e,0x460038321010,0x4d003e321011,0x4a003c311011,0x510041311012,0x4f003f301012,0x5400422f1013,0x5200402e1013,0x5900442e1014]
  | 39 => #[0x5700432d1014,0x5700412b0f15,0x5c00432a0f16,0x520039280d16,0x54003b290d16,0x4d0036290d15,0x4f00382a0d15,0x4800332a0d14,0x4800322b0c14,0x40002d2b0c13,0x43002f2c0c13,0x3b002a2c0c12,0x3e002c2d0c12,0x3600262d0c11,0x3900292e0c11,0x3000232e0c10,0x3400262f0c10,0x28001b2f0b0f,0x2c001f300b0f,0x220017300b0e,0x26001b310b0e,0x1b0012310b0d,0x210017320b0d,0x13000b320b0c,0x1a0012330b0c,0x60002330b0b,0x13000c340b0b,0x340b0a,0x90004350b0a,0x350a09,0x360a09,0x360a08,0x370a08,0x370a07,0x380a06,0x390a06,0x390a05,0x3a0a05,0x3a0a04,0x3b0a04,0x3b0a03,0x3c0902,0x3d0902,0x3d0901,0x3e0901,0x3e0900,0x90009410901,0x10000f410902,0x10000f410802,0x160015420803,0x1c001a420804,0x21001e420805,0x21001e430805,0x260022430806,0x2c0026430807,0x2f0027440708,0x34002a440709,0x38002d44070a,0x3d002f44070b,0x41003144070c,0x46003344070d,0x4f0031440610,0x530032430611,0x570032430612]
  | 40 => #[0x53002b430512,0x53002b420512,0x57002c420513,0x5a002c410514,0x5e002c410515,0x5e002c400515,0x5600243f0415,0x5900243f0416,0x5800243e0416,0x5600233d0416,0x5900233d0417,0x5700233c0417,0x4f001b3c0317,0x4e001b3b0317,0x4c001a3a0317,0x4a001a390317,0x480019380317,0x3b0010370217,0x390010360217,0x36000f350217,0x33000e350216,0x30000d340216,0x1c0004340116,0x170003340115,0x110001330115,0x40000330114,0x330113,0x320113,0x320013,0x320012,0x320011,0x330010,0x33000f,0x3e0101,0x10000d420203,0x1d0011450206,0x240012460208,0x270019470308,0x2b001a470309,0x2b001a480309,0x2f001a48030a,0x2f001a49030a,0x32001b49030b,0x32001b4a030b,0x36001b4a030c,0x39001b4b030d,0x4100234c040e,0x4400234d040f,0x4800234d0410,0x4800234e0410,0x4b00244e0411,0x4f00244f0412,0x53002b4f0512,0x57002c4f0513,0x57002c500513,0x5a002c500514,0x5e002c500515,0x620033510615,0x660033510616,0x690033510617,0x6e003a500717,0x6e003a4f0717,0x6e003a4e0717,0x7200414d0817]
  | 41 => #[0x7200414c0817,0x6e00404c0816,0x6e00404b0816,0x6e00404a0816,0x6d00454a0915,0x6d0045490915,0x6d0045480915,0x690045480914,0x690045470914,0x640044470913,0x640044460913,0x620047460a12,0x5e0045440a11,0x590043430a10,0x550041430a0f,0x550041420a0f,0x50003f420a0e,0x4d003f410b0d,0x48003c410b0c,0x430039400b0b,0x3e0036400b0a,0x390032400b09,0x36002f3f0b09,0x30002b3f0b08,0x2c00273f0c07,0x2600223f0c06,0x1f001d3f0c05,0x1800163f0c04,0xf000e3f0c03,0x3f0c02,0x3f0c01,0x120011400e02,0x190018400e03,0x1f001e400e04,0x32002e410f07,0x370033410f08,0x370033420f08,0x3d0037420f09,0x42003b420f0a,0x42003b430f0a,0x480040430f0b,0x4d0043440f0c,0x520047440f0d,0x54004945100d,0x59004c45100e,0x59004c46100e,0x5e005046100f,0x630053471010,0x630053481010,0x680056481011,0x6e0059491012,0x74005e4b1113,0x7a00614b1114,0x7a00614c1114,0x7f00644c1115,0x7f00644d1115,0x7f00644e1115,0x8400664e1116,0x8c006b501217,0x8c006b511217,0x8d006e531317,0x88006c531316,0x88006c521316,0x820069521315]
  | 42 => #[0x7300624f1412,0x6e005e4f1411,0x6e005e4e1411,0x68005a4e1410,0x68005a4d1410,0x6300564d140f,0x6300564c140f,0x5d00524c140e,0x5d00524b140e,0x58004e4b140d,0x3b0038461508,0x350032451507,0x2f002d451506,0x2f002d441506,0x290027441505,0x290027431505,0x220021431504,0x220021421504,0x1b001a421503,0x130013421502,0x130013411502,0xb000b411501,0xd000c3a1606,0x160013391607,0x22001f391608,0x280023381609,0x31002c38160a,0x36003037160b,0x87006f3b1716,0x8f00743c1717,0x9000753d1717,0x9100763e1717,0x9300773f1717,0x3b1604,0x3a1604,0x3a1605,0x391605,0x391606,0x381606,0x371607,0x160012371608,0xb0008361608,0x1d001a361609,0x170013351609,0x24002035160a,0x680052291516,0x660051281516,0x6d0056281517,0x6d00562d1416,0x6e00582e1416,0x6900552f1415,0x6b0056301415,0x660053311414,0x680055321414,0x4d004339130e,0x47003e39130d,0x4900403a130d,0x43003b3a130c,0x45003e3b130c,0x3f00383b130b,0x2500233e1206,0x1d001b3e1205,0x2300213f1205,0x1b001a3f1204]
  | 43 => #[0x1200113f1203,0x300033f1202,0x3e1102,0x3e1103,0x1300123e1104,0x500043d1104,0x1600143d1105,0x1900173c1106,0x2300203c1107,0x2700233b1108,0x35002e39100b,0x32002b38100b,0x39003138100c,0x36002e37100c,0x3b003136100d,0x42003736100e,0x3f003535100e,0x44003834100f,0x48003b331010,0x4f003e310f12,0x4d003c300f12,0x52003f2f0f13,0x50003d2e0f13,0x5600422e0f14,0x5400402d0f14,0x5900422c0f15,0x54003e2b0e15,0x5900402a0e16,0x59003d280d17,0x4f0035280c16,0x510037290c16,0x4a0033290c15,0x4c00352a0c15,0x4500302a0c14,0x44002e2b0b14,0x3d00292b0b13,0x3f002b2c0b13,0x3800262c0b12,0x3b00292d0b12,0x3200232d0b11,0x3600262e0b11,0x2d001f2e0b10,0x3100222f0b10,0x2400172f0a0f,0x28001b300a0f,0x1d0013300a0e,0x230017310a0e,0x16000d310a0d,0x1d0013320a0d,0xd0006320a0c,0x16000e330a0c,0x330a0b,0xe0008340a0b,0x340a0a,0x350a0a,0x350909,0x360909,0x360908,0x370908,0x370907,0x380906,0x390906,0x390905,0x3a0905]
  | 44 => #[0x3a0904,0x3b0904,0x3b0803,0x3c0802,0x3d0802,0x3d0801,0x3e0801,0x3e0800,0x90008410701,0xf000f410702,0x150014420703,0x1b0019420704,0x20001d420705,0x20001d430705,0x250021430706,0x2a0024430707,0x2f0027430708,0x2e0025440608,0x320027440609,0x37002944060a,0x3b002b44060b,0x3f002d44060c,0x41002944050d,0x50002b430511,0x4f0024430412,0x4f0024420412,0x520024420413,0x550024410414,0x580024410415,0x51001c400315,0x4f001b3f0315,0x52001b3f0316,0x50001b3e0316,0x4e001b3d0316,0x51001b3d0317,0x4500123c0217,0x4300123b0217,0x4100123a0217,0x3f0011390217,0x3d0011380217,0x2c0008380117,0x290007370117,0x270006360117,0x230006350117,0x200005350116,0x340016,0x340015,0x330015,0x330014,0x330013,0x3e0200,0x3f0200,0x12000f420303,0x230018460307,0x270019460308,0x2a001e470408,0x2e0020470409,0x2e0020480409,0x32002148040a,0x32002149040a,0x36002249040b,0x3600224a040b,0x3a00224a040c,0x4100294b050d]
  | 45 => #[0x44002a4c050e,0x48002a4d050f,0x4c002b4d0510,0x4c002b4e0510,0x50002b4e0511,0x5700324f0612,0x5b00324f0613,0x5b0032500613,0x5f0033500614,0x620033500615,0x66003a500715,0x66003a510715,0x6a003a510716,0x6e003a510717,0x720041500817,0x7200414f0817,0x7200414e0817,0x7500474e0917,0x7500474d0917,0x7500474c0917,0x7100464c0916,0x7100464b0916,0x74004b4a0a16,0x70004a4a0a15,0x70004a490a15,0x70004a480a15,0x6b0049480a14,0x6b0049470a14,0x670048470a13,0x670048460a13,0x65004a460b12,0x600049440b11,0x5b0047430b10,0x570044430b0f,0x570044420b0f,0x520042420b0e,0x4e0041410c0d,0x49003e410c0c,0x44003b400c0b,0x3f0037400c0a,0x3a0033400c09,0x3700313f0c09,0x31002c3f0c08,0x2d00293f0d07,0x2600233f0d06,0x20001d3f0d05,0x1800173f0d04,0x10000f3f0d03,0x3f0d02,0x3f0d01,0x120011400f02,0x190018400f03,0x20001e400f04,0x260024400f05,0x2c0029410f06,0x32002f411007,0x380034411008,0x380034421008,0x3e0038421009,0x43003d42100a,0x43003d43100a,0x49004143100b,0x4e004544100c,0x54004944100d]
  | 46 => #[0x5f005246110f,0x650055471110,0x650055481110,0x6a0058481111,0x6a0058491111,0x6f005b491112,0x6f005b4a1112,0x74005e4a1113,0x7b00644c1214,0x8100664d1215,0x8100664e1215,0x8100664f1215,0x8600694f1216,0x860069501216,0x8d006e541317,0x88006c541316,0x84006b531415,0x7e0068531414,0x7e0068521414,0x790065521413,0x790065511413,0x730062511412,0x730062501412,0x6e005e501411,0x68005a4f1410,0x6300564e140f,0x5d00524d140e,0x5e00544c150e,0x59004f4c150d,0x53004b4b150c,0x4d00464a150b,0x47004249150a,0x41003d481509,0x3b0038471508,0x350032461507,0x3e1600,0x3e1601,0x3d1601,0x3d1602,0x3c1602,0x3c1603,0x3c1604,0x3b1605,0x4c004337160e,0x53004937160f,0x770064381714,0x7d0068381715,0x7e0069391715,0x80006a3a1715,0x86006e3a1716,0x6c005f481710,0x66005b48170f,0x3b1603,0x4f00412c1512,0x5700472c1513,0x5500452b1513,0x5d004b2b1514,0x5b00492a1514,0x62004f2a1515,0x60004d291515,0x7000582b1417,0x7200592c1417,0x6d0058311415,0x640051311314]
  | 47 => #[0x660053321314,0x620050331313,0x5d004d341312,0x5f004f351312,0x58004a351311,0x5a004c361311,0x48003f3a120d,0x42003a3a120c,0x44003c3b120c,0x3e00373b120b,0x3a00343c120a,0x33002e3c1209,0x3600323d1209,0x30002c3d1208,0x2c00293e1207,0x1200113f1103,0x200023f1102,0x3f1101,0x1200113e1004,0x1c001a3e1005,0x1500133d1005,0x1f001c3d1006,0x2700233d1007,0x2a00263c1008,0x31002c3c1009,0x2e00283b1009,0x35002f3b100a,0x31002b3a100a,0x3900313a100b,0x3c003439100c,0x3b0032390f0c,0x3f0035380f0d,0x430038370f0e,0x47003a360f0f,0x4b003d350f10,0x49003b340f10,0x50003f340f11,0x4d003d330f11,0x52003f330e12,0x50003d320e12,0x540040310e13,0x52003e300e13,0x580042300e14,0x5600402f0e14,0x5b00432e0e15,0x5900412d0e15,0x5d00432c0e16,0x5a00402c0d16,0x58003e2b0d16,0x5d00412a0d17,0x5b003f290d17,0x560039280c17,0x4b0031280b16,0x4e0033290b16,0x46002f290b15,0x4900312a0b15,0x42002c2a0b14,0x41002a2b0a14,0x3900252b0a13,0x3c00272c0a13,0x3400222c0a12,0x3700252d0a12,0x2f001f2d0a11,0x3200222e0a11]
  | 48 => #[0x29001b2e0a10,0x2d001f2f0a10,0x1f00132f090f,0x24001730090f,0x19000e30090e,0x1f001331090e,0x10000831090d,0x19000f32090d,0x32090c,0x11000933090c,0x33090b,0x5000134090b,0x34090a,0x35080a,0x350809,0x360809,0x360808,0x370808,0x370807,0x380806,0x390806,0x390805,0x3a0805,0x3a0704,0x3b0704,0x3c0703,0x3c0702,0x3d0702,0x3d0701,0x3e0701,0x3e0700,0x80008410601,0xf000e410602,0xf000e420602,0x150013420603,0x1a0017420604,0x1a0017430604,0x1f001b430605,0x24001f440606,0x23001d440506,0x270020440507,0x2c0022440508,0x2c0022450508,0x300024450509,0x34002645050a,0x39002745050b,0x39002746050b,0x3d002846050c,0x3d002346040d,0x41002346040e,0x44002346040f,0x46001b450311,0x4c001c450313,0x4c001c440313,0x4e001c440314,0x51001c430315,0x470013430215,0x470013420215,0x490013420216,0x490013410216,0x490013400216,0x3a0009400117,0x3900093f0117,0x3700093e0117]
  | 49 => #[0x3600093d0117,0x3400093c0117,0x3b0017,0x3a0017,0x390017,0x380016,0x370016,0x370015,0x360015,0x360014,0x350014,0x350013,0x350012,0x350011,0x350010,0x35000f,0x35010f,0x35010e,0x35010d,0x36010c,0x36010b,0x37010a,0x370209,0x380208,0x390207,0x390206,0x80007410401,0xe000d410402,0xe000d420402,0x130011430403,0x180015430404,0x180015440404,0x1d0018440405,0x1d0018450405,0x21001a450406,0x23001d460506,0x270020460507,0x2c0022470508,0x300024480509,0x34002649050a,0x3900274a050b,0x3d00284b050c,0x43002e4c060d,0x47002f4d060e,0x4b00304e060f,0x4f00314e0610,0x4f00314f0610,0x5600374f0711,0x560037500711,0x5a0038500712,0x5a0038510712,0x5e0039510713,0x620039520714,0x66003a520715,0x6a0040520815,0x6a0040530815,0x6e0040530816,0x720041530817,0x750047530917,0x750047520917,0x750047510917,0x79004c510a17,0x79004c500a17,0x79004c4f0a17]
  | 50 => #[0x74004b4e0a16,0x74004b4d0a16,0x7700504d0b16,0x73004f4c0b15,0x73004f4b0b15,0x6e004e4a0b14,0x69004c490b13,0x69004c480b13,0x67004e480c12,0x67004e470c12,0x62004c470c11,0x62004c460c11,0x5d0049450c10,0x580047450c0f,0x500043430d0d,0x4b0040430d0c,0x4b0040420d0c,0x46003d420d0b,0x400039410d0a,0x3b0035410d09,0x360031400d08,0x31002d400e07,0x2b0028400e06,0x1900183f0e04,0x10000f3f0e03,0x3f0e02,0x3f0e01,0x20001e410f04,0x260024410f05,0x2c0029420f06,0x32002f421007,0x380034431008,0x3e0038431009,0x43003d44100a,0x49004144100b,0x49004145100b,0x4e004545100c,0x4e004546100c,0x54004946100d,0x59004c47100e,0x5f005248110f,0x650055491110,0x6a00584a1111,0x6f005b4b1112,0x6f005b4c1112,0x74005e4c1113,0x74005e4d1113,0x7a00614d1114,0x7a00614e1114,0x7b00644e1214,0x810066501215,0x860069511216,0x8c006b541217,0x8d006e551317,0x84006b541415,0x59004f4b150d,0x53004b4a150c,0x4d004649150b,0x47004248150a,0x41003d471509,0x1700153b1606,0x1c001a3a1607,0x2700233a1608,0x2c0028391609]
  | 51 => #[0x34002f39160a,0x3c003639160b,0x43003c39160c,0x41003a38160c,0x48004038160d,0x4f004538160e,0x640056391611,0x6a005b391612,0x7200613a1613,0x7a00663a1714,0x7b00683b1714,0x81006c3b1715,0x83006d3c1715,0x84006e3d1715,0x8a00723d1716,0x8b00733e1716,0x940078441717,0x940078451717,0x940078461717,0x8e0075461716,0x8e0075471716,0x880072471715,0x880072481715,0x82006e481714,0x82006e491714,0x7d006a491713,0x770067491712,0x710063491711,0x6c005f491710,0x66005b49170f,0x60005649170e,0x5a005249170d,0x5a005248170d,0x54004d48170c,0x4f004848170b,0x49004347170a,0x43003e471709,0x6900542a1516,0x73005a2d1417,0x75005c2e1417,0x77005d2f1417,0x7000592f1416,0x72005a301416,0x73005c311416,0x6f0059321415,0x70005b331415,0x6a0056331414,0x6a0056341314,0x650053351313,0x670055361313,0x610050361312,0x5e004f381311,0x58004b381310,0x56004a3a130f,0x5200473b130e,0x4c00433b130d,0x4d00433c120d,0x47003f3c120c,0x43003c3d120b,0x3d00373d120a,0x40003a3e120a,0x3a00353e1209,0x33002f3e1208,0x30002d3f1207]
  | 52 => #[0x2a00273f1206,0x1a0019401103,0x120012401102,0x200013d1004,0x1800163c1006,0x22001f3c1007,0x2600223b1008,0x2a00253a1009,0x2e002839100a,0x35002c370f0c,0x3c0032370f0d,0x390030360f0d,0x400035360f0e,0x3e0033350f0e,0x450038350f0f,0x420036340f0f,0x460038330f10,0x4b003b320f11,0x4d003b310e12,0x4b0039300e12,0x4f003c2f0e13,0x54003f2e0e14,0x52003d2d0e14,0x57003f2c0e15,0x5b00422b0e16,0x56003d2a0d16,0x380807,0x1f001b420605,0x24001f430606,0x23001d430506,0x270020430507,0x300024440509,0x34002644050a,0x39002744050b,0x3d002844050c,0x3d002344040d,0x46001b430311,0x49001c430312,0x4c001c420313,0x4e001c410314,0x51001c410315,0x470013400215,0x4600133f0215,0x4800133f0216,0x4600133e0216,0x4400123d0216,0x3200093b0117,0x3000083a0117,0x2e0008390117,0x380017,0x370017,0x360017,0x350016,0x330012,0x330011,0x34010e,0x35010c,0x380207,0x380206,0x4b00304d060f,0x5e0039500713,0x620039510714,0x6a0040510815,0x6e0040510816]
  | 53 => #[0x720041510817,0x750047500917,0x7500474f0917,0x79004c4e0a17,0x79004c4d0a17,0x79004c4c0a17,0x74004b4c0a16,0x74004b4b0a16,0x7700504b0b16,0x73004f4a0b15,0x73004f490b15,0x6e004e480b14,0x6e004e470b14,0x69004c470b13,0x69004c460b13,0x67004e460c12,0x62004c440c11,0x5d0049430c10,0x580047430c0f,0x580047420c0f,0x530044420c0e,0x500043420d0d,0x500043410d0d,0x4b0040410d0c,0x46003d400d0b,0x400039400d0a,0x3b0035400d09,0x3800323f0d09,0x32002d3f0d08,0x2d002a3f0e07,0x2700243f0e06,0x20001e3f0e05,0x401000,0xa000a401001,0x120012401002,0x190018401003,0x20001f401004,0x260024401005,0x2c002a411006,0x3f0039421109,0x44003e42110a,0x44003e43110a,0x4a004243110b,0x4f004644110c,0x55004a44110d,0x55004a45110d,0x5a004e45110e,0x5a004e46110e,0x660057471210,0x660057481210,0x6b005a481211,0x6b005a491211,0x71005e491212,0x71005e4a1212,0x7600614a1213,0x7600614b1213,0x8200694e1315,0x8200694f1315,0x88006c4f1316,0x88006c501316,0x8d006e511317,0x8d006e521317,0x8f0071531417,0x8f0071541417]
  | 54 => #[0x8a006e541416,0x80006a521514,0x7a0067521513,0x7a0067511513,0x750063511512,0x750063501512,0x6f0060501511,0x6f00604f1511,0x69005c4f1510,0x69005c4e1510,0x6400584e150f,0x6400584d150f,0x5e00544d150e,0x3c0038471608,0x360033461607,0x290025381709,0x32002d38170a,0x37003137170b,0x3f003837170c,0x46003f37170d,0x4d004437170e,0x54004a37170f,0x620054371711,0x6f005e371713,0x70005f381713,0x4a003d2d1511,0x5200432d1512,0x690054301315,0x6b0055311315,0x4c004239120e,0x46003d39120d,0x2500223e1106,0x1d001b3e1105,0x2200203f1105,0x1b00193f1104,0x3f1001,0x3f1002,0x3e1003,0x2c00273b0f09,0x34002d3b0f0a,0x30002a3a0f0a,0x3700303a0f0b,0x49003b350e10,0x470038340e10,0x4e003d340e11,0x4b003b330e11,0x58003f2e0d15,0x56003e2d0d15,0x5a003d2a0c17,0x58003b290c17,0x520035280b17,0x43002a290a15,0x45002c2a0a15,0x3e00282a0a14,0x3300202d0912,0x2b001a2d0911,0x2e001e2e0911,0x2500172e0910,0x2a001a2f0910,0x13000a32080d,0x32080c,0x9000333080c,0x33080b,0x34080b]
  | 55 => #[0x34080a,0x370708,0x370707,0x380706,0x390706,0x390705,0x3a0705,0x3e0601,0x3e0600,0x3f0600,0x400600,0x80008400601,0x190016430504,0x1e001a430505,0x32002145040a,0x36002245040b,0x36002246040b,0x3a002246040c,0x3c001b46030e,0x40001b46030f,0x43001b460310,0x430013440213,0x450013440214,0x380009420115,0x390009420116,0x390009410116,0x390009400116,0x3e0017,0x3d0017,0x3c0017,0x100002350113,0x30000350112,0x350111,0x350110,0x35020f,0x35020e,0x35020d,0x36020c,0x36020b,0x3f0500,0x400500,0x80008400501,0x80008410501,0xe000d410502,0xe000d420502,0x140012430503,0x190016440504,0x1e001a440505,0x1f001b450605,0x24001f450606,0x24001f460606,0x290022460607,0x2e0025470608,0x320027480609,0x37002949060a,0x3b002b4a060b,0x3d002f4a070b,0x4100314b070c,0x4600334c070d,0x4a00344d070e,0x4e00354e070f,0x5200374e0710,0x5200374f0710,0x59003d4f0811]
  | 56 => #[0x59003d500811,0x5d003e500812,0x5d003e510812,0x62003e510813,0x66003f520814,0x690045520914,0x6d0045520915,0x6d0045530915,0x710046530916,0x79004c530a17,0x79004c520a17,0x7c0051510b17,0x7c0051500b17,0x7c00514f0b17,0x7700504e0b16,0x7a00554d0c16,0x7500534c0c15,0x7500534b0c15,0x7000524a0c14,0x6b0050490c13,0x6b0050480c13,0x690051480d12,0x690051470d12,0x64004f470d11,0x64004f460d11,0x5f004c460d10,0x5f004c450d10,0x5a0049450d0f,0x510045430e0d,0x4c0042430e0c,0x4c0042420e0c,0x47003e420e0b,0x41003a410e0a,0x3c0036410e09,0x370032400e08,0x2c0029400f06,0x1a00183f0f04,0x1100103f0f03,0x3f0f02,0x3f0f01,0x3f1000,0x270025401105,0x2d002a411106,0x330030411107,0x390035411108,0x390035421108,0x56004c45120d,0x5b005045120e,0x5b005046120e,0x61005346120f,0x7700634b1313,0x7d00664c1314,0x8200694d1315,0x8f0071521417,0x85006d531515,0x80006a531514,0x4e00474a160b,0x48004349160a,0x42003e481609,0xf000d3a1706,0x170014391707,0x230020391708,0x41003730150f,0x3e00342f150f]
  | 57 => #[0x47003b2f1510,0x4400392e1510,0x4c003f2e1511,0x6b0053281417,0x6b00542d1316,0x6c00552e1316,0x6800522f1315,0x59004a361211,0x520045361210,0x550047371210,0x50004438120f,0x3900333c110a,0x32002d3c1109,0x3600303d1109,0x2f002b3d1108,0x2c00283e1107,0x1e001b3d0f06,0x2600223d0f07,0x2900253c0f08,0x30002b3c0f09,0x3d0033380e0d,0x410036370e0e,0x450038360e0f,0x51003d310d13,0x4f003b300d13,0x56003f300d14,0x54003d2f0d14,0x57003c2c0c16,0x55003b2b0c16,0x47002d280a16,0x4a002f290a16,0x3d00262b0914,0x3500202b0913,0x3800232c0913,0x30001e2c0912,0x2500162f0810,0x1a000d2f080f,0x20001230080f,0x12000830080e,0x1a000e31080e,0x5000131080d,0x34070b,0x34070a,0x35070a,0x350709,0x360709,0x360708,0x3a0604,0x3b0604,0x3c0603,0x3c0602,0x3d0602,0x3d0601,0x140012420503,0x190016420504,0x21001a440406,0x26001c440407,0x2a001e440408,0x2a001e450408,0x2e0020450409,0x32001b46030b,0x36001b46030c,0x39001b46030d,0x3e0013450211]
  | 58 => #[0x410013450212,0x430013450213,0x370009440114,0x380009430115,0x400016,0x400017,0x3f0017,0x200005360115,0x1c0004360114,0x170003350114,0x200009350212,0x1a0007350211,0x120003350210,0xc000235030e,0x35030d,0x3a0405,0x3c0502,0x3d0502,0x3d0501,0x3e0501,0x3e0500,0x150013430603,0x1a0017440604,0x1f001b440605,0x2f0027470708,0x34002a480709,0x38002d49070a,0x4c00384d080e,0x51003a4e080f,0x55003b4e0810,0x55003b4f0810,0x600042510912,0x640044510913,0x70004a530a15,0x74004b530a16,0x7c0051520b17,0x7e00564f0c17,0x7a00554e0c16,0x7200554a0d14,0x6e0053490d13,0x6e0053480d13,0x60004f450e10,0x5b004c450e0f,0x5b004c440e0f,0x560049440e0e,0x42003b410f0a,0x3d0037410f09,0x370033400f08,0x32002e400f07,0x20001f401104,0x45003f43120a,0x4b004343120b,0x50004844120c,0x56004c44120d,0x6d005c491311,0x720060491312,0x7200604a1312,0x7700634a1313,0x8a006e501416,0x8f0071511417,0x910073541517,0x8b0070541516,0x5f00554d160e,0x5f00554c160e]
  | 59 => #[0x5900514c160d,0x54004c4b160c,0x3c1703,0x3c1704,0x3b1705,0x30002933150c,0x2c002532150c,0x36002e32150d,0x32002b31150d,0x3b003331150e,0x38003030150e,0x64004e281416,0x6e00552b1317,0x7000562c1317,0x60004e331213,0x5b004b341212,0x5d004d351212,0x570048351211,0x47003d3a110d,0x4100383a110c,0x43003b3b110c,0x3d00363b110b,0x2200203f1005,0x1a00193f1004,0x1100103f1003,0x3e0f03,0x1200103e0f04,0x1b00193e0f05,0x1400123d0f05,0x2f00283a0e0a,0x36002e3a0e0b,0x3a0031390e0c,0x450036340d10,0x4b003a340d11,0x490038330d11,0x50003c330d12,0x4d003b320d12,0x55003c2e0c15,0x53003a2d0c15,0x5600392a0b17,0x540037290b17,0x4e0031280a17,0x3e0026290915,0x4100282a0915,0x3a00232a0914,0x2b00192c0812,0x2f001c2d0812,0x2600152d0811,0x2a00192e0811,0x2000122e0810,0x13000931070e,0x31070d,0xa000332070d,0x32070c,0x33070c,0x33070b,0x370608,0x370607,0x380606,0x390606,0x390605,0x3a0605,0x130011420403,0x180015420404]
  | 60 => #[0x1d0018430405,0x270019450308,0x2b001a450309,0x2f001a45030a,0x32001b45030b,0x37001346020e,0x39001346020f,0x3c0013460210,0x340009450112,0x350009450113,0x350009440113,0x420015,0x420016,0x410016,0x290007380116,0x270007370116,0x230006370115,0x2b000c350214,0x26000b350213,0x20000c350310,0x18000835030f,0x36040b,0x3c0503,0x20001d440705,0x20001d450705,0x250021450706,0x250021460706,0x2a0024460707,0x3f00324a080b,0x4300344b080c,0x4800364c080d,0x57003f4f0910,0x5c00414f0911,0x5c0041500911,0x600042500912,0x6b0049520a14,0x70004a520a15,0x7c0051530b17,0x7e0056500c17,0x7c00594d0d16,0x7700574b0d15,0x6a0054480e12,0x6a0054470e12,0x650051470e11,0x650051460e11,0x60004f460e10,0x520047430f0d,0x4d0043430f0c,0x4d0043420f0c,0x480040420f0b,0x20001f411004,0x260024411005,0x2c002a421006,0x3f0039431109,0x44003e44110a,0x4a004244110b,0x4a004245110b,0x4f004645110c,0x4f004646110c,0x55004a46110d,0x5a004e47110e,0x660057491210,0x6b005a4a1211,0x71005e4b1212]
  | 61 => #[0x71005e4c1212,0x7600614c1213,0x7600614d1213,0x7b00644d1214,0x820069501315,0x88006c511316,0x8f0071551417,0x2d0029391709,0x35003039170a,0x3d003739170b,0x44003d39170c,0x42003b38170c,0x49004138170d,0x50004738170e,0x650058391711,0x6c005c391712,0x7400623a1713,0x6d0057321315,0x6e0058331315,0x680054331314,0x5100463b120e,0x4b00413b120d,0x2900263f1106,0x3e1002,0x2800233a0f09,0x2c0026390f0a,0x34002d390f0b,0x310029380f0b,0x380030380f0c,0x440036330e10,0x490039320e11,0x54003c2c0d15,0x52003a2b0d15,0x380707,0x1e001a420505,0x32002144040a,0x36002244040b,0x3a002244040c,0x3c001b44030e,0x40001b44030f,0x43001b440310,0x430013420213,0x450013410214,0x470013410215,0x3600093f0115,0x3700093f0116,0x3600093e0116,0x3400093d0116,0x330112,0x330111,0x34020e,0x34020d,0x35020c,0x3a0404,0x4e00354d070f,0x62003e500813,0x66003f510814,0x690045510914,0x6d0045510915,0x710046510916,0x7c00514e0b17,0x7c00514d0b17,0x7c00514c0b17,0x7700504c0b16]
  | 62 => #[0x7a00554b0c16,0x7500534a0c15,0x750053490c15,0x700052480c14,0x700052470c14,0x6b0050470c13,0x6b0050460c13,0x690051460d12,0x690051450d12,0x64004f450d11,0x64004f440d11,0x5f004c440d10,0x5f004c430d10,0x5a0049430d0f,0x5a0049420d0f,0x550047420d0e,0x510045420e0d,0x510045410e0d,0x4c0042410e0c,0x47003e400e0b,0x41003a400e0a,0x3c0036400e09,0x3900333f0e09,0x33002f3f0e08,0x2800253f0f06,0x21001f3f0f05,0x270025411105,0x2d002a421106,0x330030421107,0x390035431108,0x56004c46120d,0x5b005047120e,0x61005348120f,0x7700634d1313,0x7d00664d1314,0x7d00664e1314,0x85006d541515,0x4e004749160b,0x48004348160a,0x1800163b1706,0x1d001b3a1707,0x2800243a1708,0x700058301316,0x720059311316,0x5d004e381211,0x570049381210,0x59004b391210,0x5500483a120f,0x3f00393e110a,0x3900343e1109,0x32002e3e1108,0x2f002c3f1107,0x1700153c0f06,0x21001e3c0f07,0x2500203b0f08,0x37002e360e0d,0x3f0033360e0e,0x3c0030350e0e,0x430036350e0f,0x400033340e0f,0x4d00392f0d13,0x51003b2e0d14,0x4f00392d0d14,0x5300392a0c16]
  | 63 => #[0x21001a430406,0x26001c430407,0x2e0020440409,0x32001b44030b,0x36001b44030c,0x39001b44030d,0x3e0013430211,0x410013430212,0x370009410114,0x380009410115,0x380009400115,0x3d0016,0x150004330212,0x90001330211,0x34030e,0x390405,0x51003a4d080f,0x640044500913,0x74004b510a16,0x7e00564d0c17,0x7e00564c0c17,0x7a00554c0c16,0x720055480d14,0x720055470d14,0x6e0053470d13,0x6e0053460d13,0x60004f430e10,0x5b004c430e0f,0x5b004c420e0f,0x560049420e0e,0x42003b400f0a,0x3d0037400f09,0x3a00343f0f09,0x3400303f0f08,0x2e002a3f0f07,0x20001f411104,0x45003f44120a,0x4b004344120b,0x4b004345120b,0x50004845120c,0x50004846120c,0x6d005c4a1311,0x7200604b1312,0x7200604c1312,0x7700634c1313,0x8a006e521416,0x910073551517,0x5900514b160d,0x54004c4a160c,0x7100582d1317,0x7300592e1317,0x75005b2f1317,0x6e00572f1316,0x640051351213,0x650052361213,0x5f004e361212,0x610050371212,0x4c00423c110d,0x46003d3c110c,0x42003b3d110b,0x3c00363d110a,0x3e0f02,0x3d0f04,0x2b0025390e0a]
  | 64 => #[0x33002b390e0b,0x2f0028380e0b,0x37002e380e0c,0x33002b370e0c,0x3b0030370e0d,0x420033330d10,0x470036320d11,0x4b0038310d12,0x490036300d12,0x5100382c0c15,0x4f00372b0c15,0x380607,0x1d0018420405,0x270019440308,0x2b001a440309,0x2f001a44030a,0x37001344020e,0x39001344020f,0x3c0013440210,0x340009430112,0x350009420113,0x3f0015,0x3f0016,0x3e0016,0x35040b,0x3b0503,0x57003f4e0910,0x6b0049510a14,0x70004a510a15,0x7e00564e0c17,0x7c00594b0d16,0x7700574a0d15,0x770057490d15,0x6a0054460e12,0x6a0054450e12,0x650051450e11,0x650051440e11,0x60004f440e10,0x520047410f0d,0x4d0043410f0c,0x480040400f0b]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (670/1000) (0/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 4137 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOK phase a i) := by
  unfold refOK
  infer_instance
theorem bin_eq (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0 : ∀ i : Fin 32, validPacked (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32 : ∀ i : Fin 32, validPacked (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64 : ∀ i : Fin 32, validPacked (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96 : ∀ i : Fin 32, validPacked (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128 : ∀ i : Fin 32, validPacked (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160 : ∀ i : Fin 32, validPacked (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192 : ∀ i : Fin 32, validPacked (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224 : ∀ i : Fin 32, validPacked (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256 : ∀ i : Fin 32, validPacked (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288 : ∀ i : Fin 32, validPacked (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320 : ∀ i : Fin 32, validPacked (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352 : ∀ i : Fin 32, validPacked (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384 : ∀ i : Fin 32, validPacked (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416 : ∀ i : Fin 32, validPacked (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448 : ∀ i : Fin 32, validPacked (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480 : ∀ i : Fin 32, validPacked (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512 : ∀ i : Fin 32, validPacked (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544 : ∀ i : Fin 32, validPacked (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576 : ∀ i : Fin 32, validPacked (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608 : ∀ i : Fin 32, validPacked (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640 : ∀ i : Fin 32, validPacked (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672 : ∀ i : Fin 32, validPacked (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704 : ∀ i : Fin 32, validPacked (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736 : ∀ i : Fin 32, validPacked (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768 : ∀ i : Fin 32, validPacked (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800 : ∀ i : Fin 32, validPacked (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832 : ∀ i : Fin 32, validPacked (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864 : ∀ i : Fin 32, validPacked (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896 : ∀ i : Fin 32, validPacked (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928 : ∀ i : Fin 32, validPacked (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960 : ∀ i : Fin 32, validPacked (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992 : ∀ i : Fin 32, validPacked (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024 : ∀ i : Fin 32, validPacked (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056 : ∀ i : Fin 32, validPacked (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088 : ∀ i : Fin 32, validPacked (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120 : ∀ i : Fin 32, validPacked (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152 : ∀ i : Fin 32, validPacked (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184 : ∀ i : Fin 32, validPacked (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216 : ∀ i : Fin 32, validPacked (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248 : ∀ i : Fin 32, validPacked (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280 : ∀ i : Fin 32, validPacked (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312 : ∀ i : Fin 32, validPacked (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344 : ∀ i : Fin 32, validPacked (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376 : ∀ i : Fin 32, validPacked (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408 : ∀ i : Fin 32, validPacked (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440 : ∀ i : Fin 32, validPacked (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472 : ∀ i : Fin 32, validPacked (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504 : ∀ i : Fin 32, validPacked (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536 : ∀ i : Fin 32, validPacked (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568 : ∀ i : Fin 32, validPacked (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600 : ∀ i : Fin 32, validPacked (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632 : ∀ i : Fin 32, validPacked (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664 : ∀ i : Fin 32, validPacked (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696 : ∀ i : Fin 32, validPacked (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728 : ∀ i : Fin 32, validPacked (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760 : ∀ i : Fin 32, validPacked (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792 : ∀ i : Fin 32, validPacked (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824 : ∀ i : Fin 32, validPacked (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856 : ∀ i : Fin 32, validPacked (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888 : ∀ i : Fin 32, validPacked (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920 : ∀ i : Fin 32, validPacked (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952 : ∀ i : Fin 32, validPacked (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984 : ∀ i : Fin 32, validPacked (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016 : ∀ i : Fin 32, validPacked (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048 : ∀ i : Fin 32, validPacked (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080 : ∀ i : Fin 32, validPacked (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112 : ∀ i : Fin 32, validPacked (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144 : ∀ i : Fin 32, validPacked (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176 : ∀ i : Fin 32, validPacked (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208 : ∀ i : Fin 32, validPacked (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240 : ∀ i : Fin 32, validPacked (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272 : ∀ i : Fin 32, validPacked (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304 : ∀ i : Fin 32, validPacked (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336 : ∀ i : Fin 32, validPacked (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368 : ∀ i : Fin 32, validPacked (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400 : ∀ i : Fin 32, validPacked (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432 : ∀ i : Fin 32, validPacked (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464 : ∀ i : Fin 32, validPacked (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496 : ∀ i : Fin 32, validPacked (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528 : ∀ i : Fin 32, validPacked (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560 : ∀ i : Fin 32, validPacked (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592 : ∀ i : Fin 32, validPacked (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624 : ∀ i : Fin 32, validPacked (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656 : ∀ i : Fin 32, validPacked (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688 : ∀ i : Fin 32, validPacked (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720 : ∀ i : Fin 32, validPacked (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752 : ∀ i : Fin 32, validPacked (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784 : ∀ i : Fin 32, validPacked (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816 : ∀ i : Fin 32, validPacked (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848 : ∀ i : Fin 32, validPacked (2848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2880 : ∀ i : Fin 32, validPacked (2880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2912 : ∀ i : Fin 32, validPacked (2912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2944 : ∀ i : Fin 32, validPacked (2944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2976 : ∀ i : Fin 32, validPacked (2976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3008 : ∀ i : Fin 32, validPacked (3008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3040 : ∀ i : Fin 32, validPacked (3040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3072 : ∀ i : Fin 32, validPacked (3072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3104 : ∀ i : Fin 32, validPacked (3104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3136 : ∀ i : Fin 32, validPacked (3136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3168 : ∀ i : Fin 32, validPacked (3168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3200 : ∀ i : Fin 32, validPacked (3200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3232 : ∀ i : Fin 32, validPacked (3232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3264 : ∀ i : Fin 32, validPacked (3264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3296 : ∀ i : Fin 32, validPacked (3296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3328 : ∀ i : Fin 32, validPacked (3328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3360 : ∀ i : Fin 32, validPacked (3360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3392 : ∀ i : Fin 32, validPacked (3392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3424 : ∀ i : Fin 32, validPacked (3424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3456 : ∀ i : Fin 32, validPacked (3456+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3488 : ∀ i : Fin 32, validPacked (3488+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3520 : ∀ i : Fin 32, validPacked (3520+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3552 : ∀ i : Fin 32, validPacked (3552+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3584 : ∀ i : Fin 32, validPacked (3584+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3616 : ∀ i : Fin 32, validPacked (3616+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3648 : ∀ i : Fin 32, validPacked (3648+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3680 : ∀ i : Fin 32, validPacked (3680+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3712 : ∀ i : Fin 32, validPacked (3712+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3744 : ∀ i : Fin 32, validPacked (3744+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3776 : ∀ i : Fin 32, validPacked (3776+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3808 : ∀ i : Fin 32, validPacked (3808+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3840 : ∀ i : Fin 32, validPacked (3840+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3872 : ∀ i : Fin 32, validPacked (3872+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3904 : ∀ i : Fin 32, validPacked (3904+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3936 : ∀ i : Fin 32, validPacked (3936+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3968 : ∀ i : Fin 32, validPacked (3968+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4000 : ∀ i : Fin 32, validPacked (4000+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4032 : ∀ i : Fin 32, validPacked (4032+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4064 : ∀ i : Fin 32, validPacked (4064+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4096 : ∀ i : Fin 32, validPacked (4096+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4128 : ∀ i : Fin 9, validPacked (4128+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4137) : validPacked i := by
  by_cases h0 : i < 32
  · have hh := validCert_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016 ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048 ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080 ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112 ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144 ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176 ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208 ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240 ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272 ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304 ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336 ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368 ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400 ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432 ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464 ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496 ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528 ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560 ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592 ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624 ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656 ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688 ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720 ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752 ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784 ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816 ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2848 : i < 2880
  · have hh := validCert_2848 ⟨i-2848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2880 : i < 2912
  · have hh := validCert_2880 ⟨i-2880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2912 : i < 2944
  · have hh := validCert_2912 ⟨i-2912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2944 : i < 2976
  · have hh := validCert_2944 ⟨i-2944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2976 : i < 3008
  · have hh := validCert_2976 ⟨i-2976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3008 : i < 3040
  · have hh := validCert_3008 ⟨i-3008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3040 : i < 3072
  · have hh := validCert_3040 ⟨i-3040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3072 : i < 3104
  · have hh := validCert_3072 ⟨i-3072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3104 : i < 3136
  · have hh := validCert_3104 ⟨i-3104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3136 : i < 3168
  · have hh := validCert_3136 ⟨i-3136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3168 : i < 3200
  · have hh := validCert_3168 ⟨i-3168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3200 : i < 3232
  · have hh := validCert_3200 ⟨i-3200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3232 : i < 3264
  · have hh := validCert_3232 ⟨i-3232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3264 : i < 3296
  · have hh := validCert_3264 ⟨i-3264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3296 : i < 3328
  · have hh := validCert_3296 ⟨i-3296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3328 : i < 3360
  · have hh := validCert_3328 ⟨i-3328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3360 : i < 3392
  · have hh := validCert_3360 ⟨i-3360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3392 : i < 3424
  · have hh := validCert_3392 ⟨i-3392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3424 : i < 3456
  · have hh := validCert_3424 ⟨i-3424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3456 : i < 3488
  · have hh := validCert_3456 ⟨i-3456,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3488 : i < 3520
  · have hh := validCert_3488 ⟨i-3488,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3520 : i < 3552
  · have hh := validCert_3520 ⟨i-3520,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3552 : i < 3584
  · have hh := validCert_3552 ⟨i-3552,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3584 : i < 3616
  · have hh := validCert_3584 ⟨i-3584,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3616 : i < 3648
  · have hh := validCert_3616 ⟨i-3616,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3648 : i < 3680
  · have hh := validCert_3648 ⟨i-3648,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3680 : i < 3712
  · have hh := validCert_3680 ⟨i-3680,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3712 : i < 3744
  · have hh := validCert_3712 ⟨i-3712,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3744 : i < 3776
  · have hh := validCert_3744 ⟨i-3744,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3776 : i < 3808
  · have hh := validCert_3776 ⟨i-3776,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3808 : i < 3840
  · have hh := validCert_3808 ⟨i-3808,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3840 : i < 3872
  · have hh := validCert_3840 ⟨i-3840,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3872 : i < 3904
  · have hh := validCert_3872 ⟨i-3872,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3904 : i < 3936
  · have hh := validCert_3904 ⟨i-3904,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3936 : i < 3968
  · have hh := validCert_3936 ⟨i-3936,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3968 : i < 4000
  · have hh := validCert_3968 ⟨i-3968,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4000 : i < 4032
  · have hh := validCert_4000 ⟨i-4000,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4032 : i < 4064
  · have hh := validCert_4032 ⟨i-4032,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4064 : i < 4096
  · have hh := validCert_4064 ⟨i-4064,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4096 : i < 4128
  · have hh := validCert_4096 ⟨i-4096,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4128 ⟨i-4128,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,78,6⟩
def refs0 : Array ℕ := #[0xa000900080007000700060006000500050004000300030002000200010000,0x16001600150015001400130012001100100010000f000f000e000d000c000b,0x21002100200020001f001f001f001e001d001c001b001a001a001900180017,0x28002800280027002700270027002600260026002500250024002300230022,0x2d002c002c002c002b002b002a002a002a002a002a002a0029002900290029,0x3700360035003400330033003200310030002f002f002e002d002d002d002d,0x4200420041004100400040003f003f003e003d003c003b003a003900380037,0x50004f004e004d004c004b004a004900490048004700460046004500440043,0x5d005d005c005b005b005a0059005800570056005500540053005200510050,0x6600650064006400630063006200620061006100600060005f005f005e005e,0x6d006d006d006c006b006b006b006a00690069006800680068006700670066,0x7400740073007300730072007200710071007100700070006f006f006f006e,0x7b007a007a007a007900790078007700770077007600760076007500750074,0x8200810081008000800080007f007f007f007e007d007d007c007c007b007b,0x8b008b008a008a008900890088008800870087008600860085008400820083,0x98009700960095009400930092009100910090008f008e008e008d008c008c,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc100c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc600c500c500c500c500c500c400c400c400c400c300c300c300c200c200c1,0xcb00ca00ca00c900c900c900c800c800c800c700c700c700c600c600c600c6,0xd500d400d300d200d100d100d000d000d000cf00ce00ce00cd00cc00cc00cb,0xe000df00de00de00dd00dd00dc00db00da00d900d800d800d700d700d600d6,0xea00ea00e900e900e800e800e700e600e600e500e400e300e300e200e100e1,0xf200f200f100f000f000ef00ee00ed00ec00eb00e800e800e900e900ea00ea,0xfc00fc00fb00fb00fa00fa00f900f900f800f800f700f700f600f500f400f3,0x10701060106010601050105010401030102010201010101010000ff00fe00fd,0x10d010d010c010c010c010c010c010b010a010a010901090108010801080107,0x110010f010f010e010e010e010d010d010d010d010d010d010d010d010d010d,0x11a011901180117011601160115011401140113011201120111011101100110,0x129012801270126012501240123012201210120011f011e011d011c011b011a,0x139013801370136013501340133013201310130012f012e012d012c012b012a,0x14601450144014301430142014201410140013f013e013d013c013b013a0139,0x14f014f014e014e014d014d014c014c014b014b014a01490148014801470147,0x15701560156015601550155015401530153015201510151015101500150014f,0x15f015e015e015d015d015d015c015c015c015b015a01590159015901580157,0x16601650165016401640164016301630163016201620162016101610160015f,0x16d016c016c016b016b016b016a016a016a0169016901680167016701670167,0x17501750174017401730173017201720171017101700170016f016e016d016d,0x18201810180017f017e017d017c017b017a0179017901780178017701760176,0x1900190018f018e018d018c018b018a01890188018701860185018401830182,0x199019801970197019601960195019501940194019301930192019201910191,0x1a101a001a001a0019f019f019f019e019e019e019d019c019c019b019a0199,0x1a601a501a501a401a401a401a401a301a301a301a201a201a201a201a201a1,0x1ac01ab01ab01aa01aa01aa01a901a901a801a701a701a701a601a601a601a6,0x1b701b601b501b401b401b301b201b101b101b001b001b001af01af01ae01ad,0x1c101c101c001c001bf01bf01be01bd01bc01bc01bb01bb01ba01b901b801b8,0x1ca01ca01c901c801c701c601c601c501c501c401c401c301c201c2]
def localHeights0 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs0 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0 : ∀ i : Fin 32, refOK localPhase0 refs0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32 : ∀ i : Fin 32, refOK localPhase0 refs0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64 : ∀ i : Fin 32, refOK localPhase0 refs0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96 : ∀ i : Fin 32, refOK localPhase0 refs0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128 : ∀ i : Fin 32, refOK localPhase0 refs0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160 : ∀ i : Fin 32, refOK localPhase0 refs0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192 : ∀ i : Fin 32, refOK localPhase0 refs0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224 : ∀ i : Fin 32, refOK localPhase0 refs0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256 : ∀ i : Fin 32, refOK localPhase0 refs0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288 : ∀ i : Fin 32, refOK localPhase0 refs0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320 : ∀ i : Fin 32, refOK localPhase0 refs0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352 : ∀ i : Fin 32, refOK localPhase0 refs0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384 : ∀ i : Fin 32, refOK localPhase0 refs0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416 : ∀ i : Fin 32, refOK localPhase0 refs0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448 : ∀ i : Fin 32, refOK localPhase0 refs0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480 : ∀ i : Fin 32, refOK localPhase0 refs0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512 : ∀ i : Fin 32, refOK localPhase0 refs0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544 : ∀ i : Fin 32, refOK localPhase0 refs0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576 : ∀ i : Fin 32, refOK localPhase0 refs0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608 : ∀ i : Fin 32, refOK localPhase0 refs0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640 : ∀ i : Fin 32, refOK localPhase0 refs0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672 : ∀ i : Fin 32, refOK localPhase0 refs0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704 : ∀ i : Fin 32, refOK localPhase0 refs0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736 : ∀ i : Fin 32, refOK localPhase0 refs0 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 768) : refOK localPhase0 refs0 i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,32,84,12⟩
def refs1 : Array ℕ := #[0x1d201d101d001cf01cf000600060005000501ce01cd01cd01cc01cc01cb0000,0x1600160015001501d701d601d501d401d301d3000f000f000e000d000c000c,0x1dc01dc00200020001f001f001f001e001e01db01da01d901d901d800180017,0x290029002901df01df01df002700260026002600250025002501de01de01dd,0x2d002c002c002c002c002c01e001e001e001e0002a002a0029002900290029,0x37003600350034003300330032003201e201e101e1002e002d002d002d002d,0x4200420041004100400040003f003f003e003e01e701e601e501e401e30037,0x1ec004f004e004d004c004b004a004900490048004801eb01eb01ea01e901e8,0x5d005d005c005b005b005a0059005800570056005501f001ef01ee01ed01ec,0x660065006400640063006300620062006100610060006001f201f201f1005e,0x6d006d006d006c006b006b006b006a0069006901f301f301f3006700670066,0x74007400730073007301f401f400710071007100700070006f006f006f006e,0x7b007a007a007a007900790078007700770077007600760076007500750074,0x8200810081008000800080007f007f007f007e007e007e01f5007c007b007b,0x8b008b008a008a008900890088008800870087008600860085008400820083,0x980097009601fa01f901f801f701f601f60090008f008e008e008d008c008c,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc100c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc600c500c500c500c500c500c400c400c400c400c300c300c300c200c200c1,0x1fb00ca00ca00c900c900c900c800c800c800c700c700c700c600c600c600c6,0x2050204020302020201020102000200020001ff01fe01fe01fd01fc01fc01fb,0xe000df00de00de00dd00dd00dc00db00da0209020802080207020702060206,0x20d020d020c020c020b020b020a00e600e600e500e400e300e300e200e100e1,0xf200f200f100f000f000ef00ee00ed00ed020e020b020b020c020c020d020d,0x21502150214021402130213021202120211021102100210020f00f500f400f3,0x21c021b021b021b021a021a0219010301020102010101010100021802170216,0x2200220021f021f021f010c010c010b010b010b021e021e021d021d021d021c,0x22202210221010e010e010e0220022002200220022002200220022002200220,0x22a022902280227011601160115022602260225022402240223022302220222,0x236023502340233023201240123012202310230022f022e022d022c022b022a,0x246024502440243024202410240023f023e023d023c023b023a023902380237,0x25202510250024f024f024e024e024d024c024b013e024a0249024802470246,0x25b025b025a025a025902590258025802570257025602550254025402530253,0x262026102610261026002600155025f025f025e025d025d025d025c025c025b,0x26a026902690268026802680267026702670266026502640264026402630262,0x27102700270026f026f026e026d026d026d026c026c026c026b026b026b026a,0x278027702770276027602760275027502750274027402730272027202720272,0x2800280027f027f027e027e027d027d027c027c027b027b027a027a02790279,0x28c028b028a0289028802870286028502850284028402830283028202810281,0x29a029a0299029802970296029502940293029202910290028f028e028d028c,0x2a402a302a202a202a102a102a002a0029f029f029e029d029c029c029b029b,0x1a101a001a001a0019f019f019f019e019e019e019d019c019c019b019a02a4,0x1a601a501a501a501a501a501a502a502a501a301a201a201a201a201a201a1,0x2aa02a902a902a802a801aa01a901a901a902a702a702a702a602a601a601a6,0x1b701b601b502ae02ae02ad02ac02ab02ab01b001b001b001af01af01ae01ae,0x2b402b402b302b301bf01bf01be01bd01bc01bc02b202b202b102b002af02af,0x1ca01ca01c901c902b702b602b602b502b501c401c401c301c201c2]
def localHeights1 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs1 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0 : ∀ i : Fin 32, refOK localPhase1 refs1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32 : ∀ i : Fin 32, refOK localPhase1 refs1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64 : ∀ i : Fin 32, refOK localPhase1 refs1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96 : ∀ i : Fin 32, refOK localPhase1 refs1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128 : ∀ i : Fin 32, refOK localPhase1 refs1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160 : ∀ i : Fin 32, refOK localPhase1 refs1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192 : ∀ i : Fin 32, refOK localPhase1 refs1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224 : ∀ i : Fin 32, refOK localPhase1 refs1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256 : ∀ i : Fin 32, refOK localPhase1 refs1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288 : ∀ i : Fin 32, refOK localPhase1 refs1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320 : ∀ i : Fin 32, refOK localPhase1 refs1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352 : ∀ i : Fin 32, refOK localPhase1 refs1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384 : ∀ i : Fin 32, refOK localPhase1 refs1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416 : ∀ i : Fin 32, refOK localPhase1 refs1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448 : ∀ i : Fin 32, refOK localPhase1 refs1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480 : ∀ i : Fin 32, refOK localPhase1 refs1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512 : ∀ i : Fin 32, refOK localPhase1 refs1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544 : ∀ i : Fin 32, refOK localPhase1 refs1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576 : ∀ i : Fin 32, refOK localPhase1 refs1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608 : ∀ i : Fin 32, refOK localPhase1 refs1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640 : ∀ i : Fin 32, refOK localPhase1 refs1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672 : ∀ i : Fin 32, refOK localPhase1 refs1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704 : ∀ i : Fin 32, refOK localPhase1 refs1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736 : ∀ i : Fin 32, refOK localPhase1 refs1 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 768) : refOK localPhase1 refs1 i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨32,32,78,6⟩
def refs2 : Array ℕ := #[0x2bc000a02bb02ba000702b902b902b800050004000300030002000200010000,0x2c702c702c602c602c502c502c402c402c302c202c102c002bf02bf02be02bd,0x2d002d00022002202cf02cf02ce02cd02cc02cb02ca02c902c902c802c802c7,0x2d302d302d302d300280028002800280027002702d202d202d102d102d102d0,0x2d5002c002c002c002b002b02d402d402d402d402d402d402d4002a002a002a,0x3700360035003400340033003200300030002f002f002e002d002d002d02d5,0x2da004202d9004102d8004002d7003f02d6003d003c003b003a003a00380038,0x50004f004e004d004c004b004a004900490048004700460046004500440043,0x2dd02dd02dc005b02db0059005900570057005601f000540052005200500050,0x2e602e602e502e502e402e402e302e302e202e102e002e002df02df02de02de,0x2ed02ed02ed02ec02eb02eb02ea02e902e902e902e802e802e802e702e702e6,0x77007700760076007602f202f202f102f102f102f002f002f002ef02ef02ee,0x2f802f702f702f702f602f602f502f402f402f402f302f302f3007800780077,0x30002ff02ff02fe02fe02fe02fd02fd02fd02fc02fb02fa02f902f902f902f9,0x8b030803070307030603060305030503040303030203020301030103000300,0x9800970095009500940093009200910091008f008f030a030a008d03090309,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc000c000c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc800c700c700c700c600c600c600c600c600c6030b030b030b030b030b00c0,0xcd031103100310030f030f030e030d030d030c030c030c030c00c800c800c8,0x31b031a031a0319031903180317031603160315031503140313031203120312,0x32503250324032303220322032103210320031f031e031e031d031d031c031c,0xea032c032b032b032a032a032900e600e600e500e503280328032703260326,0x33103310330032f032f00ef00ef032e00ec00eb032d032d00e900e900ea00ea,0x33e00fd033d033c033b033a033903380337033603350334033300f603320332,0x346034503450107034403430343034203420342034103400340033f033f033e,0x10d010d010d010d010d010d010d010d03490349034803480347034701090346,0x110010f010f010e010e010e010d010d010d010d010d010d010d010d010d010d,0x11a011901180117011601160115011401140113011201120111011101100110,0x129012801270126012501240123012201210120011f011e011d011c011b011a,0x1390139013701360135013401330132013201300130012e012d034a012b012b,0x1450145034d034c034c0142034b01400140013f024a013d013c013b013a0139,0x35503550354035403530353035203520351035103500350034f034f034e034e,0x35d035c035c035b035a035a0359035803580358035703570357035603560355,0x362036103610361016001600160015f015f015e0360035f035f035f035e035d,0x369036803680367036703670366036603660365036503650364036403630362,0x36f036e036e036d036d036d036c036c036c036b036b036b036a036a03690369,0x1750379037803780377037703760375037403740373037203710370036f036f,0x18201810180017f017e017d037f017b037e0179037d0178037c037b0176037a,0x1900190018f018e018d018c018b018a01890188018701870185018501830182,0x198019801970380019601960195019501940194019301930192019201910191,0x383038303830383038203820382019e019e0381019c019c019c019a019a0199,0x1a701a701a703860385038503850385038503850384038403840384038401a0,0x38d038c038c038c038b038b038a0389038803870387038701a801a801a801a8,0x397039603950394039403930392039203910390038f038f038e038e038e038d,0x3a203a103a003a0039f039f039e039e039d039c039b039b039a039903980398,0x1ca01ca01c901c801c701c601c603a603a603a503a503a403a303a3]
def localHeights2 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs2 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0 : ∀ i : Fin 32, refOK localPhase2 refs2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32 : ∀ i : Fin 32, refOK localPhase2 refs2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64 : ∀ i : Fin 32, refOK localPhase2 refs2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96 : ∀ i : Fin 32, refOK localPhase2 refs2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128 : ∀ i : Fin 32, refOK localPhase2 refs2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160 : ∀ i : Fin 32, refOK localPhase2 refs2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192 : ∀ i : Fin 32, refOK localPhase2 refs2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224 : ∀ i : Fin 32, refOK localPhase2 refs2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256 : ∀ i : Fin 32, refOK localPhase2 refs2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288 : ∀ i : Fin 32, refOK localPhase2 refs2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320 : ∀ i : Fin 32, refOK localPhase2 refs2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352 : ∀ i : Fin 32, refOK localPhase2 refs2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384 : ∀ i : Fin 32, refOK localPhase2 refs2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416 : ∀ i : Fin 32, refOK localPhase2 refs2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448 : ∀ i : Fin 32, refOK localPhase2 refs2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480 : ∀ i : Fin 32, refOK localPhase2 refs2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512 : ∀ i : Fin 32, refOK localPhase2 refs2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544 : ∀ i : Fin 32, refOK localPhase2 refs2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576 : ∀ i : Fin 32, refOK localPhase2 refs2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608 : ∀ i : Fin 32, refOK localPhase2 refs2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640 : ∀ i : Fin 32, refOK localPhase2 refs2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672 : ∀ i : Fin 32, refOK localPhase2 refs2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704 : ∀ i : Fin 32, refOK localPhase2 refs2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736 : ∀ i : Fin 32, refOK localPhase2 refs2 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 768) : refOK localPhase2 refs2 i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨32,32,84,12⟩
def refs3 : Array ℕ := #[0x3a901d203a803a701cf02b902b902b8000501ce01cd01cd01cc01cc01cb0000,0x2c702c702c602c603ad03ad03ac03ac03ab03aa02c102c002bf02bf02be02be,0x3b203b20022002202cf02cf02ce02cd02cd03b103b003af03af03ae02c802c7,0x2a002a002a002a00290029002800280027002702d202d203b303b303b303b2,0x2d5002c002c002c002c002c03b403b403b403b402d402d402d4002a002a002a,0x3700360035003400340033003201e201e201e101e1002e002d002d002d02d5,0x2da004202d9004102d8004002d7003f02d6003e01e701e601e501e501e30038,0x1ec004f004e004d004c004b004a004900490048004801eb01eb01ea01e901e8,0x2dd02dd02dc005b02db0059005900570057005601f001f001ee01ee01ec01ec,0x2e602e602e502e502e402e402e302e302e202e102e002e003b603b603b502de,0x2ed02ed02ed02ec02eb02eb02ea02e902e902e903b703b703b702e702e702e6,0x7700770076007600760075007502f102f102f102f002f002f002ef02ef02ee,0x2f802f702f702f702f602f602f502f402f402f402f302f302f3007800780077,0x30002ff02ff02fe02fe02fe02fd02fd02fd02fc02fc03b903b802f902f902f9,0x8b030803070307030603060305030503040303030203020301030103000300,0x980097009501fa01f901f801f701f601f6008f008f030a030a008d03090309,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc000c000c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc800c700c700c700c600c600c600c600c600c6030b030b030b030b030b00c0,0x1fd031103100310030f030f030e030d030d030c030c030c030c00c800c800c8,0x3c303c203c203c103c103c003bf03be03be03bd03bd03bc03bb03ba03ba03ba,0x3250325032403230322032203210321032003c703c603c603c503c503c403c4,0x20d03cb03ca03ca03c903c903c800e600e600e500e503280328032703260326,0x33103310330032f032f00ef00ef032e00ed020e03cc03cc020c020c020d020d,0x3d8021603d703d603d503d403d303d203d103d003cf03ce03cd00f603320332,0x3dd03dc03dc021c03db03da03da03420342034203410340034003d903d903d8,0x2200220022002200220010d010d010d010c010c03df03df03de03de021e03dd,0x22202210221010e010e010e0220022002200220022002200220022002200220,0x22a022902280227011601160115022602260225022402240223022302220222,0x236023502340233023201240123012202310230022f022e022d022c022b022a,0x246024602440243024202410240023f023f023d023d023b023a03e002380238,0x251025103e303e203e2024e03e1024c024c024b024a024a0249024802470246,0x3eb03eb03ea03ea03e903e903e803e803e703e703e603e603e503e503e403e4,0x3f203f103f103f003ef03ef035a03ee03ee03ee03ed03ed03ed03ec03ec03eb,0x163016201620162016101610161026a026a026903f503f403f403f403f303f2,0x3fc03fb03fb03fa03fa03f903f803f803f803f703f703f703f603f603f60163,0x4020401040104000400040003ff03ff03ff03fe03fe03fe03fd03fd03fc03fc,0x280040c040b040b040a040a0409040804070407040604050404040404030403,0x28c028b028a028902880287041202850411028404100283040f040e0281040d,0x29a029a0299029802970296029502940293029202910291028f028f028d028c,0x2a302a302a2041302a102a102a002a0029f029f029e029d029c029c029b029b,0x383038303830383038203820382019e019e0381019c019c019c019a019a02a4,0x1a701a701a701a701a601a601a601a601a603850384038403840384038401a0,0x4170416041604160415038b038a0389038904140414041401a901a901a801a8,0x39703960395041b041b041a0419041904180390038f038f038e038e038e0417,0x422042104200420039f039f039e039e039d039c041f041f041e041d041c041c,0x1ca01ca01c901c902b702b602b60423042303a503a503a403a303a3]
def localHeights3 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs3 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0 : ∀ i : Fin 32, refOK localPhase3 refs3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32 : ∀ i : Fin 32, refOK localPhase3 refs3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64 : ∀ i : Fin 32, refOK localPhase3 refs3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96 : ∀ i : Fin 32, refOK localPhase3 refs3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128 : ∀ i : Fin 32, refOK localPhase3 refs3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160 : ∀ i : Fin 32, refOK localPhase3 refs3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192 : ∀ i : Fin 32, refOK localPhase3 refs3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224 : ∀ i : Fin 32, refOK localPhase3 refs3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256 : ∀ i : Fin 32, refOK localPhase3 refs3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288 : ∀ i : Fin 32, refOK localPhase3 refs3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320 : ∀ i : Fin 32, refOK localPhase3 refs3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352 : ∀ i : Fin 32, refOK localPhase3 refs3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384 : ∀ i : Fin 32, refOK localPhase3 refs3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416 : ∀ i : Fin 32, refOK localPhase3 refs3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448 : ∀ i : Fin 32, refOK localPhase3 refs3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480 : ∀ i : Fin 32, refOK localPhase3 refs3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512 : ∀ i : Fin 32, refOK localPhase3 refs3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544 : ∀ i : Fin 32, refOK localPhase3 refs3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576 : ∀ i : Fin 32, refOK localPhase3 refs3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608 : ∀ i : Fin 32, refOK localPhase3 refs3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640 : ∀ i : Fin 32, refOK localPhase3 refs3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672 : ∀ i : Fin 32, refOK localPhase3 refs3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704 : ∀ i : Fin 32, refOK localPhase3 refs3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736 : ∀ i : Fin 32, refOK localPhase3 refs3 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 768) : refOK localPhase3 refs3 i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,32,96,12⟩
def refs4 : Array ℕ := #[0x42f042e042d042c042c042b042a042904290428042704270426042604250424,0x43a043a04390439043804370436043504340434043304330432043104300430,0x444044404430443044204420442044104410440043f043e043e043d043c043b,0x44a044a044a04490449044901df044804480448044704470447044604460445,0x44d044c044c044c044c044c044b01e001e001e001e001e0044a044a044a044a,0x45604550454045304520452045104510450044f044f044e044d044d044d044d,0x45d045d045c045c045b045b045a045a045904590458045701e501e401e30456,0x1ec04660465046404630462046104600460045f045f045e045e01ea01e901e8,0x46f046f046e046d046d046c046b046a04690468046701f001ef01ee01ed01ec,0x4720471047004700213021303d203d203d100610060006001f201f201f101f1,0x47404740474006c006b006b006b006a0069006901f301f301f3047304730472,0x74007400730073007301f401f4047804780478047704770476047604760475,0x47d047c047c047c047b047b047a047904790077007600760076007500750074,0x8200810081008000800080007f007f007f007e007e007e01f501f5047d047d,0x8b008b008a008a008900890088008800870087008600860085008400820083,0x98009700960095009400930092009100910482048104800480047f047e008c,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc100c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc600c500c500c500c500c500c400c400c400c400c300c300c300c200c200c1,0x1fb04870487048604860486048504850485048404840484048300c600c600c6,0x2050204020302020201020102000200020001ff01fe01fe01fd01fc01fc01fb,0x48900f3048800de00dd00dd00dc00db00da0209020802080207020702060206,0x20d020d020c020c020b020b020a048e048e048d00ee048c048c048b048a048a,0x494049404930492049204910490048f048f020e020b020b020c020c020d020d,0x49904990498021402130213021202120211021102100210020f049704960495,0x4a1021b021b021b021a021a021904a0049f049f049e049e049d049c049b049a,0x2200220021f021f021f021f021f04a404a404a404a304a304a204a204a204a1,0x2220221022104a604a604a604a504a504a504a504a504a504a504a504a50220,0x4ae02290228022704ad04ad04ac04ab04ab04aa04a904a904a804a804a704a7,0x4bd04bc04bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae,0x4ca04c904c804c704c604c50240023f023e04c404c304c204c104c004bf04be,0x4d704d604d504d404d404d304d304d204d104d004cf04ce04cd04cc04cb04ca,0x4de04de043904390438043804dd04dd04dc04dc04db04da04d904d904d804d8,0x4e504e404e404e404e304e3026004e204e204e104e004e004e004df04df04de,0x4ed04ec04ec04eb04eb04eb04ea04ea04ea04e904e804e704e704e704e604e5,0x4f304f204f204f104f1026f04f004f004f004ef04ef04ef04ee04ee04ee04ed,0x27904f904f904f804f804f804f704f704f704f604f604f504f404f404f404f4,0x5020502050105010500050004ff04fe04fd04fd04fc04fc04fb04fb04fa04fa,0x50e050d050c050b050a05090508050705070506050605050505050405030503,0x51c051c051b051a0519051805170516051505140513051205110510050f050e,0x2a402a302a202a202a102a102a002a0029f029f029e029e051e051e051d051d,0x521052005200520051f019f019f019e019e019e019d019c019c019b019a02a4,0x525052405240524052405240524052305230523052205220522052205220521,0x52a052905290528052802a80527052705270526052605260525052505250525,0x53405330532053105310530052f052e052e052d052d052d052c052c052b052b,0x53e053e053d053d053c053c053b053a05390539053805380537053605350535,0x4240546054505450544054405430542054200060006054105410540053f053f]
def localHeights4 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs4 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0 : ∀ i : Fin 32, refOK localPhase4 refs4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32 : ∀ i : Fin 32, refOK localPhase4 refs4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64 : ∀ i : Fin 32, refOK localPhase4 refs4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96 : ∀ i : Fin 32, refOK localPhase4 refs4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128 : ∀ i : Fin 32, refOK localPhase4 refs4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160 : ∀ i : Fin 32, refOK localPhase4 refs4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192 : ∀ i : Fin 32, refOK localPhase4 refs4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224 : ∀ i : Fin 32, refOK localPhase4 refs4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256 : ∀ i : Fin 32, refOK localPhase4 refs4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288 : ∀ i : Fin 32, refOK localPhase4 refs4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320 : ∀ i : Fin 32, refOK localPhase4 refs4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352 : ∀ i : Fin 32, refOK localPhase4 refs4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384 : ∀ i : Fin 32, refOK localPhase4 refs4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416 : ∀ i : Fin 32, refOK localPhase4 refs4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448 : ∀ i : Fin 32, refOK localPhase4 refs4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480 : ∀ i : Fin 32, refOK localPhase4 refs4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512 : ∀ i : Fin 32, refOK localPhase4 refs4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544 : ∀ i : Fin 32, refOK localPhase4 refs4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576 : ∀ i : Fin 32, refOK localPhase4 refs4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608 : ∀ i : Fin 32, refOK localPhase4 refs4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640 : ∀ i : Fin 32, refOK localPhase4 refs4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672 : ∀ i : Fin 32, refOK localPhase4 refs4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704 : ∀ i : Fin 32, refOK localPhase4 refs4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736 : ∀ i : Fin 32, refOK localPhase4 refs4 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 768) : refOK localPhase4 refs4 i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨32,32,96,12⟩
def refs5 : Array ℕ := #[0x54c042f054b054a042c05490548054704290428042704270426042604250424,0x5540554055305530552055204dd04dd04dc05510550054f054e054e054d054d,0x55c055c01dd01dd055b055b055a055905590558055705560556055503ae0554,0x1e001e001e001e0044a044a0029002901df01df055e055e055d055d055d055c,0x560044c044c044c044c044c055f03b403b403b403b403b403b401e001e001e0,0x45604550454045304530452045104500450044f044f044e044d044d044d0560,0x565045d0564045c0563045b0562045a056104590458045701e501e501e301e3,0x1ec04660465046404630462046104600460045f045f045e045e01ea01e901e8,0x56905690568046d0567046b046b046904690468056601f001ee01ee01ec01ec,0x56c056c056b056b056a056a0212021203d002e102e002e003b603b603b503b5,0x56e056e056e02ec02eb02eb02ea02e902e902e903b703b703b7056d056d056c,0x7700770076007600760075007500740074007405710571057105700570056f,0x5760575057505750574057405730572057202f402f302f302f3007800780077,0x30002ff02ff02fe02fe02fe02fd02fd02fd02fc02fc03b903b803b803b803b8,0x8b030803070307030603060305030503040303030203020301030103000300,0x98009700950095009400930092009100910481048105780578047f05770309,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc000c000c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xc800c700c700c700c600c600c600c600c600c6030b030b030b030b030b00c0,0x1fd057e057d057d057c057c057b057a057a057905790579057900c800c800c8,0x3c303c203c203c103c103c003bf03be03be03bd03bd03bc03bb03ba03ba03ba,0x5800580057f03230322032203210321032003c703c603c603c503c503c403c4,0x20d03cb03ca03ca03c903c903c8048e048e048d048d05830583058205810581,0x5870587058605850585049104910584048f020e03cc03cc020c020c020d020d,0x58a049a058903d603d503d403d303d203d103d003cf03ce03cd020f05880588,0x58f03dc03dc021c03db03da03da058e058e058e058d058c058c058b058b058a,0x2200220022002200220022002200220021f021f010f010f0590059004a3058f,0x2220221022104a604a604a604a504a504a504a504a504a504a504a504a50220,0x4ae02290228022704ad04ad04ac04ab04ab04aa04a904a904a804a804a704a7,0x4bd04bc04bb04ba04b904b804b704b604b504b404b304b204b104b004af04ae,0x4ca04ca04c804c704c604c50240023f023f04c404c404c204c1059104bf04bf,0x4d604d605940593059304d3059204d104d104d004ce04ce04cd04cc04cb04ca,0x59a059a05990599059805980435043504340434059705970596059605950595,0x5a105a005a0059f059e059e03ef059d059d059d059c059c059c059b059b059a,0x4f0026c026c026c026b026b026b05a505a504ec05a405a305a305a305a205a1,0x5ab05aa05aa05a905a903fa05a805a805a805a705a705a705a605a605a604f0,0x40305b005b005af05af05af05ae05ae05ae05ad05ad05ad05ac05ac05ab05ab,0x50205ba05b905b905b805b805b705b605b505b505b405b305b205b205b105b1,0x50e050d050c050b050a050905c0050705bf050605be050505bd05bc050305bb,0x51c051c051b051a0519051805170516051505140513051305110511050f050e,0x2a302a302a2041302a102a102a002a0029f029f029e029e051e051e051d051d,0x5c205c205c205c205c103820382019e019e0381019c019c019c019a019a02a4,0x52602a702a702a702a602a602a602a602a602a605c305c305c305c305c30520,0x5c905c805c805c805c7041505c605c505c505c405c405c40527052705270527,0x5d305d205d105d005d005cf05ce05ce05cd05cc05cb05cb05ca05ca05ca05c9,0x5df05de05dd05dd05dc05dc05db05da05d905d805d705d705d605d505d405d4,0x4240546054505450544054405430542054205e305e305e205e205e105e005e0]
def localHeights5 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs5 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0 : ∀ i : Fin 32, refOK localPhase5 refs5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32 : ∀ i : Fin 32, refOK localPhase5 refs5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64 : ∀ i : Fin 32, refOK localPhase5 refs5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96 : ∀ i : Fin 32, refOK localPhase5 refs5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128 : ∀ i : Fin 32, refOK localPhase5 refs5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160 : ∀ i : Fin 32, refOK localPhase5 refs5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192 : ∀ i : Fin 32, refOK localPhase5 refs5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224 : ∀ i : Fin 32, refOK localPhase5 refs5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256 : ∀ i : Fin 32, refOK localPhase5 refs5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288 : ∀ i : Fin 32, refOK localPhase5 refs5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320 : ∀ i : Fin 32, refOK localPhase5 refs5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352 : ∀ i : Fin 32, refOK localPhase5 refs5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384 : ∀ i : Fin 32, refOK localPhase5 refs5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416 : ∀ i : Fin 32, refOK localPhase5 refs5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448 : ∀ i : Fin 32, refOK localPhase5 refs5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480 : ∀ i : Fin 32, refOK localPhase5 refs5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512 : ∀ i : Fin 32, refOK localPhase5 refs5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544 : ∀ i : Fin 32, refOK localPhase5 refs5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576 : ∀ i : Fin 32, refOK localPhase5 refs5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608 : ∀ i : Fin 32, refOK localPhase5 refs5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640 : ∀ i : Fin 32, refOK localPhase5 refs5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672 : ∀ i : Fin 32, refOK localPhase5 refs5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704 : ∀ i : Fin 32, refOK localPhase5 refs5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736 : ∀ i : Fin 32, refOK localPhase5 refs5 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 768) : refOK localPhase5 refs5 i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,64,108,12⟩
def refs6 : Array ℕ := #[0x5ee05ed05ec05eb05eb05ea042b05e905e905e805e705e705e605e605e505e4,0x5f505f5025a025a025905f405f303e803e703e705f205f205f105f005ef05ef,0x6020601060005ff05fe05fe05fd05fc05fb05fb05fa05f905f905f805f705f6,0x608060806080607060706070607060706060606060506040604060406030602,0x60d060c060c060c060b060b060a060906090609060906090608060806080608,0x61406130612061106110610060f060f0451060e060e060e060d060d060d060d,0x61d061d061c061c061b061b061a061a06190561061804580617061606150615,0x629062806270626062506240623062204600621045f0620045e061f061e061e,0x62f062f062e062d062d046c046b046a0469046804670566062c062b062a0629,0x47104710214021403d403d403d203d203d103d1063206320631063106300630,0x474047404740638063706370637063606350635063406340634063306330471,0x63b063b063a063a063901f401f4047804780478047704770477047604760475,0x47d047c047c047c047b047b047a047904790479063d063d063d063c063c063b,0x8300810081008000800080007f007f007f007e007e007e01f5047d047d047d,0x6450644064306430642064106400640063f063f063e00860085008500830083,0x98009700960095009400930092064600910482048104800480047f047e047e,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0xc100c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0x6480648064806470647064706470647064700c400c300c300c300c200c200c1,0x64a048704870486048606490485048404840484048304830483048306480648,0x2050204020302020201020102000200064b01ff01fe01fe01fc01fc01fb01fb,0x48900f30488048806530653065206510650064f064e064e064d064d064c0206,0x6560656065506550654020b020a048e048e048d00ee048c048c048b048a048a,0x5870587058605850585049104910584048f0658065706570655065506560656,0x58a058a05890589065d065c065b065b006102e2065a02e003b603b606590588,0x58f058f06660666066506650664066306620662066106610660065f058b065e,0x4a504a504a504a504a504a504a504a504a504a504a6010f010f059005900111,0x4a70669066906680668066806670667066706670667066704a504a504a504a5,0x673067206710670066f066f066e066d066d066c066b066b066a04a804a704a7,0x67f067e04bb04ba04b9067d067c067b067a0679067806770676067506740673,0x68f068e068d068c068b068a0689068806870686068506840683068206810680,0x69b069a0699069806980697069606950695069406930693069206910690068f,0x69f069f069e069e069d069d01d401d401d301d3054f054f054e054e069c069c,0x6a806a706a706a606a506a506a506a406a406a406a306a206a206a106a106a0,0x6ae04ef04ef04ef04ee04ee04ed04ed04ed06ad06ac06ac06ab06aa06a906a8,0x6b606b506b506b406b406b406b306b206b106b106b006b006af06af06af06ae,0x6bd06bc06bc06bb06bb06bb06ba06ba06b906b806b806b806b706b706b706b6,0x6c606c606c506c406c306c306c206c106c006c006bf06bf06be06be06bd06bd,0x6d506d406d306d206d106d006cf06ce06cd06cc06cb06ca06c906c806c706c7,0x51c06dd051b051905190517051706dc06dc06db06da06d906d806d706d606d5,0x19806e40413041306e306e306e206e206e106e1029e06e0051e06df051d06de,0x6ec06ec06eb06eb06ea06ea06e906e806e806e706e606e606e606e506e50198,0x6ef05270526052605260526052605260526052506ee06ee06ee06ed06ed06ec,0x6f706f606f506f506f506f406f306f206f106f106f106f006f006f006ef06ef,0x7010700070006ff06ff06fe06fd06fd06fc06fb06fa06fa06f906f806f806f8,0x70b070a0709070907080708070705db07060706070507050704070307020702,0x5e405e40713071307120712071107100710070f070f070e070e070d070c070c]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 768) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨0,64,120,12⟩
def refs7 : Array ℕ := #[0x71e071d071c071b071b071a05ea071907190718071707170716071607150714,0x7250725014e014e014d072407230352035103510722072207210720071f071f,0x60206010601072e072d072d072c072b072a072a072907280728072705f80726,0x7340734073407330733073307330733073207320731073007300730072f0602,0x736073507350735060b060b060a060a060a060a060a060a0734073407340734,0x73c073b073a073907390610060f060f07380737073707370736073607360736,0x74407440743061c061b061b061a061a0619074207410740073f073e073d073d,0x656062806270626062506240623074c074b074a074907480747074607450745,0x62f062f062e062d062d0756075507540753075207510750074f074e074d0656,0x758075800fb00fb033a033a0338033803370337075706320631063106300630,0x759047404740638063706370637063606350635063406340634063306330758,0x63b063b063a063a063906390639075d075d075d075c075c075c075b075b075a,0x47d047c047c047c047b047b047a047904790479063d063d063d063c063c063b,0x76107600760075f075f075f075e007f007f007e007e007e01f5047d047d047d,0x6450644064306430642064106400640063f063f063e063e0762076207610761,0x98009700960095009400930092064600910482048104800480047f047e047e,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0xb700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0x765076507640764076300bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0x648064806480647064706470647064706470647076707670767076607660765,0x64a048704870486048606490485048404840484048304830483048306480648,0x758076f076e076d076c076c076b076b076a0769076801fe01fc01fc01fb01fb,0x77000f30488048806530653065206510650064f064e064e064d064d064c064c,0x656065606550655065406540776077507750774049007730773077207710771,0x77e077e077d077c077c077b077b077a07790778077706570655065506560656,0x7840784078307830782078107800780077f02e2065a02e003b603b606590659,0x78b078b078a078a078907890788066306620662066106610660078707860785,0x667066706670667066706670667066704a504a504a602210221078c078c0223,0x790078f078f078e078e078e078d078d078d0667066706670667066706670667,0x673079907980797079607960795079407940793079207920791066a07900790,0x7a707a607a507a407a307a207a107a0079f079e079d079c079b079a06740673,0x71407b607b507b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a8,0x7bf054c07be07bd07bd07bc07bb07ba07ba07b907b807b807b7071607150714,0x7c407c407c307c207c107c1001100110010001002c002c002bf02bf07c007c0,0x7ce07cd07cd07cc07cb07cb07cb07ca07ca07c907c807c707c707c607c607c5,0x7d607d507d507d507d407d407d307d307d307d207d107d107d006ab07cf07ce,0x7dd07dc07dc07db07db07db07da07d906b206b207d807d807d707d707d707d6,0x7e407e307e307e207e207e207e107e107e007df07df07df07de07de07de07dd,0x7ec07ec07eb07ea07e907e907e807e807e707e707e607e607e507e507e407e4,0x6d506d406d307f907f807f707f607f507f407f307f207f107f007ef07ee07ed,0x51c06dd051b051905190517051706dc06dc06db06da06d906d806d706d606d5,0x7ff07fe0380038007fd07fd07fc07fc07fb07fb029d07fa029c06df051d06de,0x8060806080508050804080408040803080308020801080108010800080007ff,0x80b080b080a080a08090809080908090809080808070807080706ee06ee0806,0x8120811081008100810080f080e080d06f206f206f2080c080c080c080b080b,0x7c4081c081c081b081b081a0819081908180817081608160815081408140813,0x826082508240824082308230822082208210820081f081f081e081d07c507c5,0x7140714082e082e082d082d082c082b082b082a082a08290829082808270827]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 768) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨0,64,132,12⟩
def refs8 : Array ℕ := #[0x83608350834083308330832071a083108310830082f082f069106910690068f,0x841084108400840083f083e083d083c083b083b083a083a0839083808370837,0x84a084908490848084708470846084508440844084307280728072707270842,0x73407340734084f084f084f084f084f084e084e084d084c084c084c084b084a,0x853073507350735085208520851085108510851085108510850085008500850,0x73c073b073a0739073908570856085608550854085408540853085308530853,0x74407440743074308600860085f085f085e085d085c085b085a08590858073d,0x656086c086b086a086908680867086608650864086308620861074607450745,0x87108710870086f086f086e086d07540753075207510750074f074e074d0656,0x758075800fb00fb033a033a0338033803370337075707570873087308720872,0x75907590759087708760876087608750874087403c103c103c1063306330758,0x63b063b063a063a063906390639075d075d075d075c075c075c075b075b075a,0x87908780878047c047b047b047a047904790479063d063d063d063c063c063b,0x76107600760075f075f075f075e075e075e087b087b087b087a087908790879,0x6450644064306430642064106400640063f063f063e063e0762076207610761,0x98009700960095009400930092064600910482048104800480047f047e047e,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0x87c00b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a900a8,0x76507650764076407630763088308820882088108800880087f087e087d087c,0x648064806480647064706470647064706470647076707670767076607660765,0x888088708870886088608850884048404840484048304830483048306480648,0x758076f076e076d076c076c076b076b076a076907680768088a088a08890889,0x77004950891089108900890088f088e088d088c088b088b056b064d064c064c,0x629062908940894089308930892077507750774049007730773077207710771,0x8970897089608950895077b077b077a07790778077707770894089406290629,0x89d089d089c07830782078107800780077f089b089a089902df02df08980898,0x8a608a608a508a507890789078808a408a308a308a208a208a108a0089f089e,0x78d078d078d078d078d0667066706670667066706680669066908a708a704a8,0x8ab08aa08aa08a908a908a908a808a808a8078d078d078d078d078d078d078d,0x8b308b208b108b008af08af08ae08ad08ad08ac079207920791079108ab08ab,0x8c208c108c008bf08be08bd08bc08bb08ba08b908b808b708b608b508b408b3,0x5e408d108d008cf08ce08cd08cc08cb08ca08c908c808c708c608c508c408c3,0x8da03a908d908d808d808d708d608d508d508d408d308d308d205e605e505e4,0x701070108e308e308e208e108e008e008df08df08de08de08dd08dd08dc08db,0x8eb08ea08ea08e908e808e808e808e708e707ca08e608e508e508e408e40702,0x8f408f308f308f308f208f208f108f108f108f008ef08ef08ee08ee08ed08ec,0x8fc08fb08fb08fa08fa08fa08f908f808f808f808f708f608f508f508f508f4,0x903090209020901090109010900090008ff08fe08fe08fe08fd08fd08fd08fc,0x90c090c090b090a090909090908090809070907090609050904090409030903,0x6d506d406d307f907f807f707f607f507f407f307f207f107f007ef07ee07ee,0x29a090e029902970297090d090d0515051506db06da06d906d806d706d606d5,0x9180917091609160915091409130913091209120193091101920910029b090f,0x91f091f091e091e091d091d091d091c091c091b091a091a091a091909190918,0x924092409230923080a080a080a080a080a0922092109210921092109210920,0x92b092a09290929092909280927092609260926092609250925092509240924,0x69f09340934093309330932093109310930092f092e092e092d092c092c0814,0x93d093c093b093b093a093a0939093909380938093709370936093506a006a0,0x68f068f09450945094409440943094209420941094109400940093f093e093e]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 768) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨0,64,144,12⟩
def refs9 : Array ℕ := #[0x94d094c094b094a094a094908320948094809470946094604cc04cc04cb04ca,0x956095609550955095409530952083c083b083b095109510950094f094e094e,0x96109600960095f095e095e095d095c095b095b095a09590959095809580957,0x85008500850096509650965096509650964096409630962084c084c084b0961,0x853096909690969096809680967096709670967096709670966085008500850,0x9710970096f096e096e096d096c096c096b096a096a08540853085308530853,0x97609760975097509740974097309730972085d085c085b085a085908580858,0x20d03cb03ca086a086908680867086608650864086308620861097809770977,0x87108710870086f086f086e086d0980097f097e097d097c097b097a0979020d,0x205020509840984098309830982098209810337075707570873087308720872,0x75907590759087708760876087608750874087403c103c103c1098509850205,0x63b063b063a063a063906390639075d075d075d075c075c075c075b075b075a,0x879087808780878098a098a098909880988098809870987098709860986063b,0x76107600760075f075f075f075e075e075e087b087b087b087a087908790879,0x6450644064306430642064106400640063f063f063e063e0762076207610761,0x98009700960095009400930092064600910482048104800480047f047e047e,0xa700a600a500a400a300a200a100a0009f009e009d009c009b009a00990098,0x87c0996099509940993099209910990098f098e098d098c098b00aa00a900a8,0x76507650764076407630763088308820882088108800880087f087e087d087c,0x997099709970647064706470647064706470647076707670767076607660765,0x888088708870886088608850884099909990999099809980998099809970997,0x471099f099e099d099c099c099b099b099a076907680768088a088a08890889,0x9a209a109a0089108900890088f088e088d088c088b088b056b056b04720472,0x1ec06290894089408930893089209a809a809a709a609a509a509a409a309a3,0x897089708960895089509ae09ae09ad09ac09ab09aa09aa09a909a901ec01ec,0x89d089d089c089c09b709b609b509b509b409b309b209b109b009b009af0898,0x9c108a608a508a509c009c009bf09be09bd09bd09bc09bc09bb09ba09b909b8,0x8a808a808a808a808a8078d078d078d078d078d078e078f078f09c209c2066a,0x9c509c409c409c309c309c308a808a808a808a808a808a808a808a808a808a8,0x9cf09ce09cd09cc09cb09cb09ca09c909c909c809c709c709c609c609c509c5,0x9de09dd09dc09db09da09d909d809d709d609d509d409d309d209d109d009cf,0x42409ed09ec09eb09ea09e909e809e709e609e509e409e309e209e109e009df,0x9f702bc09f609f509f509f409f309f209f209f109f009ef09ee042604250424,0x9fd09fd05370537053808e209fc09fc09fb09fb09fa09fa09f909f909f809f8,0x8ec0a050a050a040a030a030a030a020a020a020a010a0009ff09fe09fe05d4,0xa0f0a0e0a0e0a0e0a0d0a0d0a0c0a0b0a0b0a0a0a090a090a080a080a070a06,0xa170a160a150a140a140a140a130a120a120a120a1108f70a100a100a100a0f,0xa1f0a1e0a1e0a1d0a1d0a1d0a1c0a1b0a1a0a190a190a190a180a180a180a17,0x90c090c090b090a090909090908090809070907090609060a200a200a1f0a1f,0x50e050d0a2106d206d107f707f607f507f407f307f207f107f007ef07ee07ee,0xa250a24018f0a230a2302950295029302930a220513051205110510050f050e,0xa310a300a2f0a2f0a2e09150a2d0a2d0a2c0a2c0a2b0a2a0a290a280a270a26,0x92009200a380a380a370a370a370a360a360a350a340a340a330a320a320a31,0xa3d0a3d0a3c0a3c0a3c0a3c0a3c092309230a3b0a3a0a3a0a3a0a3a0a3a0a39,0xa440a430a420a420a420a410a400a3f0a3f0a3f0a3f0a3e0a3e0a3e0a3d0a3d,0x59a0a4c0a4c04e004e00a4b0a4a0a4a0a490a480a470a470a460a450a450a45,0xa560a550a540a540a530a530a520a520a510a510a500a500a4f0a4e0a4d0a4d,0x4ca04ca0a5e0a5e0a5d0a5d0a5c0a5b0a5b0a5a0a5a0a590a590a580a570a57]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 768) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨0,64,156,12⟩
def refs10 : Array ℕ := #[0xa640a630a62094a094a094909490a610a610a600a5f0a5f0248024802470246,0xa6f0a6f0a6e0a6e0a6d0a6c0a6b0a6a0a690a690a680a680a670a660a650a65,0xa780a770a770a760a750a750a740a73095b095b095a0a720a720a710a710a70,0x966096609660a7b0a7b0a7b0a7b0a7b0a7a096409630962096209620a790a78,0xa7f0a7e0a7e0a7e0a7d0a7d0a7c096709670967096709670966096609660966,0xa830a820a810a800a80096d096c096c096b096a096a096a0a7f0a7f0a7f0a7f,0x976097609750975097409740973097309720a890a880a870a860a850a840a84,0x20d03cb03ca0a950a940a930a920a910a900a8f0a8e0a8d0a8c0a8b0a8a0977,0xa980a980a970a960a96086e086d0980097f097e097d097c097b097a0979020d,0x2050205098409840983098309820982098109810a9b0a9b0a9a0a9a0a990a99,0x75907590759087708760876087608750874087403c103c103c1098509850205,0xaa00aa00a9f0a9f0a9e0a9e0a9e0a9d0a9d0a9d0a9c075c075c075b075b075a,0x879087808780878098a098a0989098809880988098709870987098609860aa0,0x76107600760075f075f075f075e075e075e087b087b087b087a087908790879,0x6450644064306430642064106400640063f063f063e063e0762076207610761,0x98009700960095009400930092064600910482048104800480047f047e047e,0xaa90aa80aa70aa60aa50aa40aa30aa20aa1009e009d009c009b009a00990098,0x87c0996099509940993099209910990098f098e098d098c098b0aac0aab0aaa,0x76507650764076407630763088308820882088108800880087f087e087d087c,0x997099709970aaf0aaf0aaf0aaf0aaf0aaf0aaf0aae0aae0aae0aad0aad0765,0x1060ab10ab10ab00ab008850884099909990999099809980998099809970997,0x471099f099e099d099c099c099b099b099a0ab50ab40ab40ab30ab30ab20ab2,0x9a209a109a009a00abb0abb0aba0ab90ab80ab70ab60ab602e502e500660472,0x1ec01ec09a909a90ac10ac10ac00abf0abf0abe0abd0abc0abc09a409a309a3,0xac90ac90ac80ac70ac70ac60ac60ac50ac40ac30ac209aa09a909a901ec01ec,0xad20ad20ad10ad10ad00acf0ace0ace0acd0acc0acb0aca09b009b009af09af,0xada09c10ad90ad90ad80ad80ad70ad60ad50ad50ad40ad40ad309ba09b909b8,0xadc0adc08a808a808a808a808a808a808a808a808a908aa08aa0adb0adb0791,0xadf0ade0ade0add0add0add0adc0adc0adc0adc0adc0adc0adc0adc0adc0adc,0xae90ae80ae70ae60ae50ae50ae40ae30ae30ae20ae10ae10ae00ae00adf0adf,0xaf80af70af60af50af40af30af20af10af00aef0aee0aed0aec0aeb0aea0ae9,0x5460b070b060b050b040b030b020b010b000aff0afe0afd0afc0afb0afa0af9,0xb110b100b0f0b0e0b0e0b0d0b0c0b0b0b0b0b0a0b090b090b0801cc01cb0546,0x5d305d302b102b102b202b20b160b160b150b150b140b140b130b130b120b12,0xb1e0b1d0b1d0b1c0b1b0b1b0b1b0b1a0b1a0b1a0b190b180a000b170b17041c,0xb260b250b250b250b240b240b230a0c0a0c0b220b210b210b200b200b1f0b1e,0xb2e0b2d0b2d0b2c0b2c0b2c0b2b0b2a0b2a0b2a0b290b290b280b280b270b26,0xa1f0a1e0a1e0a1d0a1d0a1d0a1c0a1c0b310b300b300b300b2f0b2f0b2f0b2e,0x7ec090c090b090a090909090908090809070907090609060a200a200a1f0a1f,0xb330b32050c050b050a050906cf06ce06cd06cc06cb06ca06c906c807ed07ed,0xb370b360b35018d018d018b018b018901890b34018701860185028e028d0b33,0xb430b420b410b410b400b400b3f0b3f0b3e0b3e0b3d0b3c0b3b0b3a0b390b38,0xb4b0b4b0b4a0b490b480b480b480b470b470b460b450b450a340b440b440b43,0xb4f0b4f0b4e0b4e0b4e0b4e0b4e0a3c0a3c0b4d0b4c0b4c0b4c0b4c0b4c0b4b,0xb570b560b550b550b550b540b530b520b520b520b520b510b510b500b4f0b4f,0x3eb0b5f0b5f025d025d0b5e0b5d0b5d0b5c0b5b0b5a0b5a0b590b580b580b58,0xb690b680b670b670b660b660b650b650b640b640b630b630b620b610b600b60,0x24602460b710b710b700b700b6f0b6e0b6e0b6d0b6d0b6c0b6c0b6b0b6a0b6a]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 768) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨0,32,168,12⟩
def refs11 : Array ℕ := #[0xb790b780b770b760b760b750b750b740b740b730b720b72013b013b013a0246,0xb810b810b800b800a6d0a6c0a6b0b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7a0b7a,0xb8a0b8a0b890b890b880a750a750a730a730b870b860b850b850b840b830b82,0xa7c0a7c0a7c09660966096609660a7b0a7b0a7b0b8d0b8d0b8d0b8c0b8c0b8b,0xb900b8f0b8f0b8f0b8f0b8f0b8e0b8e0b8e0b8e0b8e0b8e0a7c0a7c0a7c0a7c,0xb980a810b970b960b950b950b940b940b930b920b920b910b900b900b900b90,0xba00ba00b9f0b9f0b9e0b9e0b9d0b9d0b9c0b9c0b9b0b9a0a850b990a830b98,0xea03cb03ca0a950a940a930a920a900a900a8e0a8e0a8c0a8c0ba20a8a0ba1,0xa980a980a970a960a960aa30baa0aa10ba90ba80ba70ba60ba50ba40ba300ea,0x20602050bac0bac0bab0bab09820982098109810a9b0a9b0a9a0a9a0a990a99,0xbaf0baf0baf0bae0bad0bad0bad08750874087403c103c103c1098509850206,0xaa00aa00a9f0a9f0a9f0a9e0a9e0a9d0a9d0a9d0a9c0a9c0bb10bb10bb10bb0,0x879087808780878098a098a0989098809880988098709870987098609860aa0,0xbb207600760075f075f075f075e075e075e087b087b087b087a087a08790879,0x6440644064306430641064106400640063f063f063e063e07620bb30bb20761,0xea032c032b01fa01f900930092009100910482048104800480047f047e047e,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0x87c0996099509940993099209910990098f098e098d098c098b0aac0aab0aaa,0xbbb0bbb0bba0bba0bb90bb90bb80bb70bb70bb60bb50880087f087e087d087c,0x10a099709970997099709970aaf0aaf0aaf0aaf0aae0aae0aae0aad0aad0bbb,0xab20ab10ab10ab00ab00ab00bbd0bbd0bbd0bbc0bbc0bbc010a010a010a010a,0x650bc50bc40bc30bc20bc20bc10bc10bc10bc00bbf0ab40bbe0ab30ab30ab2,0xbcc0bcb0bca0bca0bc90bc90bc80bc70bc60ab70ab60ab602e502e500660066,0x5000500bd10bd10bd00bd00bcf0abf0abf0abe0abd0abc0abc0bce0bcd0bcd,0xbd70bd70bd60bd50bd50bd40bd30bd20ac40ac30bd00bd00bd10bd100500050,0xbe20be20be10be10be00be00bdf0bdf0bde0bdd0bdc0bdc0bdb0bda0bd90bd8,0xbed0bec0bec0bec0beb0beb0bea0be90be80be80be70be70be60be50be40be3,0xbf30bf30bf20bf20bf20bf20bf20bf10bf10bf10bf00bf00bef0bef0bee0bed,0xbf60bf50bf50bf40bf40bf40bf30bf30bf30bf30bf30bf30bf30bf30bf30bf3,0xc000bff0bfe0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf70bf60bf6,0xc0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c060c050c040c030c020c010c00,0xc1e0c1d0c1c0c1b0c1a0c190c180c170c160c150c140c130c120c110c10,0xc2a0c290c280c270c260c250c250c240c230c220c210c200c1f000200010000,0x1b701b70c320c320c310c310c300c300c2f0c2f0c2e0c2d0c2c0c2c0c2b0c2b,0xc390c380c380c370c360c360c360c350c350c340394039403940c330c3301b7,0xc410c400c400c3f0c3f0c3f0c3e0c3e0c3e0c3d0c3c0c3b0c3b0c3b0c3a0c39,0xc470c460c460c450c450c450c440c440c440c430c430c430c420c420c420c41,0xc4e0c4d0c4d0c4c0c4c0c4c0c4b0c4b0c4b0c4a0c4a0c490c480c480c480c48,0xc560c560c550c550c540c540c530c530c520c520c510c510c500c4f0c4e0c4e,0x28c028b028a028902880287028602850285050605060c590c590c580c570c57,0xc650c650c640c630c620c610c600c5f0c5e0c5d0c5c0c5b0c5a01840183028c,0xc6e0c6d0c6c0c6c0c6b0c6b0c6a0c6a0c690c690c680c680c670c670c660c66,0xc770c760c760c750c740c740c740c730c730c730c720c710c710c700c6f0c6e,0xc7c0c7b0c7b0c7b0c7b0c7b0c7b0c7a0c7a0c790c780c780c780c780c780c77,0x200c820c810c800c800c800c7f0c7f0c7f0c7e0c7e0c7e0c7d0c7d0c7c0c7c,0x14f0c8b0c8a0c890c890c880c870c860c860c850c850c850c840c840c830c83,0xc930c930c920c920c910c910c900c8f0c8e0c8e03e903e903ea0c8d0c8c0c8c,0x24602460c9a0c9a0c990c990c980c970c97094909490c960c960c950c940c94]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 768) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 6 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨32,32,168,12⟩
def refs12 : Array ℕ := #[0xc9f0b790c9e0c9d0b760c9c0c9c0c9b0b740b730b720b72013b013b013a0246,0xca90ca90ca80ca80ca70ca70ca60ca60ca50ca40ca30ca20ca10ca10ca00ca0,0xcb20cb20b8b0b8b0cb10cb00caf0cae0cae0cad0cac0cab0cab0caa0caa0ca9,0xb8e0b8e0b8e0cb4096709670967096709660966096909690cb30cb30cb30cb2,0xcb60b8f0b8f0b8f0b8f0b8f0cb50cb50cb50cb50cb50cb50cb50b8e0b8e0b8e,0xb980a810b970b960b960b950b940b930b930b920b920b910b900b900b900cb6,0xcbb0ba00cba0b9f0cb90b9e0cb80b9d0cb70b9c0b9b0b9a0a850a850a830a83,0xea03cb03ca0a950a940a930a920a900a900a8e0a8e0a8c0a8c0ba20a8a0ba1,0xcbe0cbe0cbd0a960cbc0baa0baa0ba90ba90ba80ba60ba60ba40ba400ea00ea,0x3c403c4020702070cc50cc50cc40cc40cc30cc20cc10cc10cc00cc00cbf0cbf,0xccc0ccc0ccc0ccb0cca0cca0cc90cc80cc80cc80cc70cc70cc70cc60cc603c4,0x9880988098709870987098609860aa00aa00aa00ccf0ccf0ccf0cce0cce0ccd,0xcd50cd40cd40cd40cd30cd30cd20cd10cd10cd10cd00cd00cd0098909890988,0xcdc0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd80cd70cd60cd60cd60cd6,0x6440ce40ce30ce30ce20ce20ce10ce10ce00cdf0cde0cde0cdd0cdd0cdc0cdc,0xea032c01fa01fa01f900930092009100910481048105780578047f05770577,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0x87c0996099509940993099209910990098f098e098d098c098b0aac0aab0aaa,0xbba0bba0bba0bba0bb90bb90bb80bb70bb70bb60bb50880087f087e087d087c,0xbbd0999099909990998099809980998099809980ce50ce50ce50ce50ce50bba,0xbbe0ceb0cea0cea0ce90ce90ce80ce70ce70ce60ce60ce60ce60bbd0bbd0bbd,0xcf40cf30cf3006800680cf20cf10cf00cf00cef0cef0cee0ced0cec0cec0cec,0xcfd0cfd0cfc0cfb0cfa0cfa0cf90cf90cf80cf70cf60cf60cf50cf502e602e6,0x50004f004e004e0d020d020d010abf0abf0abe0abe0d000d000cff0cfe0cfe,0xd060d060d050d040d040bd40bd40d030ac40ac30ac20ac20bd10bd100500050,0xd100be30d0f0d0e0d0d0d0c0d0b0d0a0d090acc0acb0aca0d080bdb0d070d07,0xada0d170d170bed0d160d150d150d140d140d140d130d120d120d110d110d10,0xbf30bf30adc0adc0adc0adc0adc0adc0bf20bf209c409c40d190d190d180ada,0xbf60bf50bf50bf40bf40bf40bf30bf30bf30bf30bf30bf30bf30bf30bf30bf3,0xc000bff0bfe0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf80bf70bf70bf60bf6,0xc0f0c0e0c0d0c0c0c0b0c0a0c090c080c070c060c050c040c030c020c010c00,0xc1d0c1c0c1b0c1a0c190c180c180c160c160c140c130d1a0c110c11,0xc290c290d1e0d1d0d1c0c250d1b0c230c230c220c200c200c1f000200010000,0x397039701ba01ba01bb01bb0d230d230d220d220d210d210d200d200d1f0d1f,0xd2a0d290d290d280d270d270d270d260d260d260d250d250d250d240d240397,0xd300d2f0d2f0d2f0d2e0d2e0d2e0c410c410c400d2d0d2c0d2c0d2c0d2b0d2a,0xb2e0b2d0b2d0d340d340d340d330d330d330d320d320d320d310d310d310d30,0xa1f0d360d360d350d350d350b310b310b310b300b300b300b2f0b2f0b2e0b2e,0xc5606c607eb07eb07e907e90d3807e807e707e70d37090509040a200a1f0a1f,0x28c028b028a028902880287041202850411050605be0c590d3a0d390c5706c7,0xc650c650c640c630c620c610c600c5f0c5e0c5d0c5c0c5c0c5a01850183028c,0xc6d0c6d0c6c0d3b0c6b0c6b0c6a0c6a0c690c690c680c680c670c670c660c66,0xd3e0d3e0d3e0b4b0d3d0d3d0d3d0c730c730d3c0c710c710c710c6f0c6f0c6e,0xd410d410d410d410c7c0c7c0c7c0c7c0c7c0d400d3f0d3f0d3f0d3f0d3f0c76,0xd490d480d470d470d460d460d450d440d440d430d430d430c7f0c7f0d420d42,0x3550d500150015101510d4f0d4e0d4e0d4d0d4c0d4b0d4b0d4a0d4a0d4a0d49,0xd5b0d5a0d590d590d580d580d570d570d560d550d540d540d530d520d510d51,0x24602460c9a0c9a0c990c990c980c970c970d5f0d5f0d5e0d5e0d5d0d5c0d5c]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 768) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 6 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨0,32,180,6⟩
def refs13 : Array ℕ := #[0xb790b780b770d660d660d650d650d640d640d630d620d620d610d610d600139,0xd700b810b800b800d6f0d6e0d6d0d6c0d6b0d6b0d6a0d6a0d690d680d670d67,0xd780d780b890b890b880b880b880d770d770d760d750d740d740d730d720d71,0xa7c0a7c0a7c0d7d0d7d0d7d0d7d0d7c0d7c0d7c0d7b0d7b0d7b0d7a0d7a0d79,0xb900d800d800d800d800d800d7f0d7f0d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7e,0xd880d870d860d850d840d840d830d830d820d810d810b910b900b900b900b90,0xba00ba00b9f0b9f0b9e0b9e0b9d0b9d0b9c0b9c0b9b0d8c0d8b0d8a0d890d88,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xa980a980a970a960a960aa30baa0aa10ba90ba80ba70ba60ba50ba40ba300ea,0xd600d50d950d950d940d940d930d930d920d920d910d910d900d900d8f0a99,0xbaf0baf0baf0bae0bad0bad0bad0d980d970d970319031903190d960d9600d6,0xaa00aa00a9f0a9f0a9f0a9e0a9e0a9d0a9d0a9d0a9c0a9c0bb10bb10bb10bb0,0x879087808780878098a098a0989098809880988098709870987098609860aa0,0xbb207600760075f075f075f075e075e075e087b087b087b087a087a08790879,0x6440644064306430641064106400640063f063f063e063e07620bb30bb20761,0x98009700960095009400930092009100910482048104800480047f047e047e,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba30098,0x87c0996099509940993099209910990098f098e098d098c098b0aac0aab0aaa,0xbbb0bbb0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d99087d087c,0x10a034903490997099709970aaf0aaf0aaf0aaf0aae0aae0aae0aad0aad0bbb,0xab20ab10ab10ab00ab00ab00bbd0bbd0bbd0bbc0bbc0bbc010a010a010a010a,0x650bc50bc40bc30bc20bc20bc10bc10bc10bc00bbf0bbf0d9c0d9b0ab30ab2,0xbcc0bcb0bca0bca0bc90bc90bc80bc70bc60d9e0d9d0d9d02e502e500660066,0x5000500bd10bd10bd00bd00bcf0da20da20da10da00d9f0d9f0bce0bcd0bcd,0xbd70bd70bd60bd50bd50bd40bd30bd20bd20da50da40da40da30da300500050,0xdaa0be20be10be10be00be00bdf0bdf0bde0bde0da90da90da80da70da60bd8,0xdaf0dae0dae0dae0beb0beb0bea0be90be80be80be70be70be60dad0dac0dab,0xbf30bf30db10db10db10db10db10db00bf10bf10bf00bf00bef0bef0bef0daf,0xbf60bf50bf50bf40bf40bf40db20db20db20db20db20db20bf30bf30bf30bf3,0xdb90db80db70db60bfc0bfc0bfb0bfa0bfa0bf90db50db50db40db40db30db3,0xc0f0c0e0c0d0dc00dbf0dbe0dbd0dbc0dbb0c060c050c040c030c020dba0db9,0xdc90dc80dc70c1c0c1b0c1a0c190c180c170dc60dc50dc40dc30dc20dc10c10,0xc2a0c290c280c270c270dcd0dcd0dcc0c230c220c210c200c1f0dcb0dca0dc9,0xdd40dd40dd30dd30dd20c310c300c300dd10dd10dd00dcf0dce0dce0c2b0c2b,0xc390c380c380c380dd60dd60dd60dd50dd50c340394039403940c330c330dd4,0xddd0ddc0ddc0ddb0ddb0c3f0c3e0c3e0c3e0c3d0dda0dd90dd90dd90dd80dd7,0xc470c460c460c450c450c450c440c440c440c430c430c430c420c420c420ddd,0xde10de00de00ddf0ddf0ddf0dde0dde0dde0c4a0c4a0c490c480c480c480c48,0x50205020501050105000de60de50de50de40de40de30de30de20de20de10de1,0x18201810180017f017e017d017c017b017b0284028405050505050405030503,0xdf40df40df30df20df10df00def0dee0dcc0ded0dec0deb0dea0de90de80de7,0xdfe0dfd0dfc0dfc0dfb0dfb0dfa0dfa0df90df90df80df70df60df60df50df5,0xe070e060e060e060e050e040e040e030e030e030e020e010e010e000dff0dfe,0xc7d0e0a0e0a0e0a0e0a0e0a0e0a0e090e090e090e080e080e080e080e080e07,0x4430e0f0c820e0e0e0e0e0e0e0d0e0d0e0d0e0c0e0c0e0c0e0b0e0b0c7d0c7d,0xe190e180e170e160e160e150e140e130e130e120e120e120e110e110e100e10,0xe210e210e200e200e1f0e1f0e1e0e1d0e1c0e1c0353035303540e1b0e1a0e1a,0x13901390e270e270e260e260e250e240e240b750b750e230e230c950e220e22]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 768) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 6 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨0,32,186,6⟩
def refs14 : Array ℕ := #[0xe2d0e2c0e2b0e2a0e2a0e290d650d640d640d630d620d620d610d610d600e28,0xd700d700e310e310e300e2f0e2e0d6c0d6b0d6b0d6a0d6a0d690d680d670d67,0xd780d780e340e340e330e330e330e320d770d760d750d740d740d730d720d71,0xd7e0d7e0d7e0e350e350e350d7d0d7c0d7c0d7c0d7b0d7b0d7b0d7a0d7a0d79,0xe360d800d800d800d800d800d7f0d7f0d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7e,0xd880d870d860d850d840d840d830d830d820d810d810e370e360e360e360e36,0xe3a0e3a0e390e390e380e380b9d0b9d0b9c0b9c0b9b0d8c0d8b0d8a0d890d88,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xe3d0e3d0e3c0e3b0e3b0aa30baa0aa10ba90ba80ba70ba60ba50ba40ba300ea,0xd600d50d950d950d940d940d930d930d920d920d910d910d900d900d8f0d8f,0xbaf0baf0baf0bae0bad0bad0bad0d980d970d970319031903190d960d9600d6,0xaa00aa00a9f0a9f0a9f0a9e0a9e0a9d0a9d0a9d0a9c0a9c0bb10bb10bb10bb0,0x879087808780878098a098a0989098809880988098709870987098609860aa0,0xbb207600760075f075f075f075e075e075e087b087b087b087a087a08790879,0x6440644064306430641064106400640063f063f063e063e07620bb30bb20761,0xea032c032b01fa01f900930092009100910482048104800480047f047e047e,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0xe410e400e3f0e3e0993099209910990098f098e098d098c098b0aac0aab0aaa,0xbbb0bbb0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d990e420e41,0x10a034903490349034903490e430e430e430aaf0aae0aae0aae0aad0aad0bbb,0xe460e450e450e440ab00ab00bbd0bbd0bbd0bbc0bbc0bbc010a010a010a010a,0xe480e470bc40bc30bc20bc20bc10bc10bc10bc00bbf0bbf0d9c0d9b0d9b0e46,0xe4d0e4c0e4b0bca0bc90bc90bc80bc70bc60d9e0d9d0d9d0e4a0e4a0e490e49,0xe280e280da30da30bd00bd00bcf0da20da20da10da00d9f0d9f0e4f0e4e0e4e,0xe520e520e510e500e500bd40bd30bd20bd20da50da40da40da30da30e280e28,0xdaa0daa0e560e560e550e550e540bdf0bde0bde0da90da90da80da70da60e53,0xdaf0dae0dae0dae0e5a0e5a0e590e580e570e570be70be70be60dad0dac0dab,0xdb20db20db10db10db10db10db10db00db00db00e5c0e5c0e5b0e5b0bef0daf,0xdb30e5e0e5e0e5d0e5d0e5d0db20db20db20db20db20db20db20db20db20db2,0xdb90db80db70db60e620e620e610e600e600e5f0db50db50db40db40db30db3,0xe6d0e6c0e6b0e6a0e690dbe0dbd0dbc0dbb0e680e670e660e650e640e630db9,0xdc90dc80dc70e740e730e720e710e700e6f0dc60dc50dc40dc30dc20dc10e6e,0xe7a0e790e780e770c270dcd0dcd0dcc0e760e750dec0deb0dea0de90dca0dc9,0xdd40dd40dd30dd30dd20dd20e7e0e7e0e7d0e7d0e7c0dcf0dce0dce0e7b0e7b,0xdd70e830e830e830e820e820dd60dd50dd50e810e800e800e800e7f0e7f0dd4,0xddd0ddc0ddc0ddb0ddb0ddb0e860e860e860e850e840dd90dd90dd90dd80dd7,0xc470c460c460c450c450c450c440c440c440c430c430c430c420c420c420ddd,0xe8c0e8b0e8b0e8a0ddf0ddf0dde0dde0dde0e890e890e880e870e870e870c48,0x5020502050105010500050004ff04ff0e8e0e8e0e8d0de30de20de20e8c0e8c,0xde70e940e930e920e910e90017c017b017b0e8f0e8f02830283028202810503,0xe980df40df30df20df10df00e970e960c240e950c210c200dea0de90de80de7,0xe9e0e9d0e9c0e9c0e9b0dfb0dfa0dfa0df90df90df80df80e9a0e9a0e990e99,0xe070e060e060e060e050e050e050ea00ea00ea00e9f0e010e010e000dff0e9e,0xe0b0ea30ea30ea30e0a0e0a0e0a0e090e090e090ea20ea20ea20ea20ea20ea1,0x4430e0f0e0f0ea50ea50ea50ea40ea40e0d0e0c0e0c0e0c0e0b0e0b0e0b0e0b,0xe190e180e170e160e160e150ea80ea70ea70ea60ea60ea60e110e110e100e10,0xeae0eae0ead0e200e1f0e1f0e1e0e1d0e1c0e1c0eac0eac0eab0eaa0ea90ea9,0xe280e280da30da30da40e260e250e240e240b750b750e230e230eb00eaf0eaf]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 768) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 6 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨0,32,192,6⟩
def refs15 : Array ℕ := #[0xe2d0e2c0e2b0e2a0e2a0e290e290eb10eb10d010d020d020d610d610d600e28,0xd700d700e310e310e300e2f0e2e0eb50eb40eb40eb30eb30eb20d680d670d67,0xd780d780e340e340e330e330e330e320e320eb90eb80eb70eb70eb60d720d71,0xd7e0d7e0d7e0e350e350e350e350ebb0ebb0ebb0eba0eba0d7b0d7a0d7a0d79,0xe360ebd0ebd0ebd0ebd0ebd0ebc0d7f0d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7e,0xd880d870d860d850d840d840d830d830d820d810d810e370e360e360e360e36,0xe3a0e3a0e390e390e380e380ec10ec10ec00ec00ebf0ebe0d8b0d8a0d890d88,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xe3d0e3d0e3c0e3b0e3b00a10ec4009f0ec30ec2009d0ba60ba50ba40ba300ea,0xd600d50d950d950d940d940d930d930d920d920d910d910d900d900d8f0d8f,0xbaf0baf0baf0bae0bad0bad0bad0d980d970d970319031903190d960d9600d6,0xaa00aa00a9f0a9f0a9f0a9e0a9e0a9d0a9d0a9d0a9c0a9c0bb10bb10bb10bb0,0x879087808780878098a098a0989098809880988098709870987098609860aa0,0xbb207600760075f075f075f075e075e075e087b087b087b087a087a08790879,0x6440644064306430641064106400640063f063f063e063e07620bb30bb20761,0xea032c032b01fa01f901f801f701f601f60090008f04800480047f047e047e,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0xe410e400e3f0e3e0eca0ec90ec80ec70ec60ec5098d098c098b0aac0aab0aaa,0xbbb0bbb0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d990e420e41,0x10a034903490349034903490e430e430e430e430ecb0ecb0ecb034803480bbb,0xe460e450e450e440e440e440ecd0ecd0ecd0ecc0bbc0bbc010a010a010a010a,0xe480e470ed10ed00ecf0ecf0ece0ece0bc10bc00bbf0bbf0d9c0d9b0d9b0e46,0xe4d0e4c0e4b0e4b0ed50ed50ed40ed30ed20d9e0d9d0d9d0e4a0e4a0e490e49,0xe280e280da30da30da40da40ed80ed70ed70ed60da00d9f0d9f0e4f0e4e0e4e,0xe520e520e510e500e500edc0edb0eda0eda0ed90e260da40da30da30e280e28,0xdaa0daa0e560e560e550e550e540e540edf0edf0ede0ede0edd0da70da60e53,0xee60ee50ee50ee50e5a0e5a0e590e580e570e570ee40ee40ee30ee20ee10ee0,0xdb20db20ee80ee80ee80ee80ee80ee70db00db00e5c0e5c0e5b0e5b0e5b0ee6,0xdb30e5e0e5e0e5d0e5d0e5d0ee90ee90ee90ee90ee90ee90db20db20db20db2,0xef10ef00eef0eee0eed0e620e610e600e600e5f0eec0eec0eeb0eeb0eea0eea,0xe6d0e6c0e6b0e6a0e690ef70ef60ef50ef40ef30ef20e660e650e640e630ef1,0xde70e940e930e920e730e720e710e700e6f0efd0efc0efb0efa0ef90ef80e6e,0xf010e790e780e770e770f000f000c5e0eff0efe0dec0deb0dea0de90de80de7,0xf070f070f060f060f050dd20e7e0e7e0e7d0e7d0e7c0f040f030f030f020f02,0xf0b0e830e830e830e820e820e820f0a0f0a0f090f080f080e800e7f0e7f0f07,0xddd0ddc0ddc0ddb0ddb0ddb0e860e860e860e850e840f0d0f0d0f0d0f0c0f0b,0xf100f0f0f0f0f0e0f0e0c450c440c440c440c430c430c430c420c420c420ddd,0xf130e8b0e8b0e8a0e8a0e8a0f120f120f120f110e890e880e870e870e870e87,0x2800280027f027f0f15050004ff04ff0e8e0e8e0e8d0e8d0f140f140f130f13,0xdc90dc80e930e920e910e900f16017a017a0179017901780283028202810281,0xe980e980f1b0f1a0f190f180f170e960c240e950c210c200c1f0dcb0dca0dc9,0xf1f0e9d0e9c0e9c0e9b0e9b0f1e0f1e0f1d0f1d0f1c0df80e9a0e9a0e990e99,0xea10f240f240f240f230f230e050ea00ea00ea00e9f0f220f220f210f200f1f,0xe0b0ea30ea30ea30ea30ea30ea30f250f250f250ea20ea20ea20ea20ea20ea1,0x6000f270e0f0ea50ea50ea50ea40ea40ea40f260f260f26002600260e0b0e0b,0xf2d0f2c0f2b0f2a0f2a0f290ea80ea70ea70ea60ea60ea60f280f2805ff05ff,0xeae0eae0ead0ead0f310f310f300f2f0f2e0e1c0eac0eac0eab0eaa0ea90ea9,0xe280e280da30da30da40da40ed80ed70ed70d650d650e230e230eb00eaf0eaf]
def localHeights15 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs15 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_0 : ∀ i : Fin 32, refOK localPhase15 refs15 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_32 : ∀ i : Fin 32, refOK localPhase15 refs15 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_64 : ∀ i : Fin 32, refOK localPhase15 refs15 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_96 : ∀ i : Fin 32, refOK localPhase15 refs15 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_128 : ∀ i : Fin 32, refOK localPhase15 refs15 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_160 : ∀ i : Fin 32, refOK localPhase15 refs15 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_192 : ∀ i : Fin 32, refOK localPhase15 refs15 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_224 : ∀ i : Fin 32, refOK localPhase15 refs15 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_256 : ∀ i : Fin 32, refOK localPhase15 refs15 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_288 : ∀ i : Fin 32, refOK localPhase15 refs15 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_320 : ∀ i : Fin 32, refOK localPhase15 refs15 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_352 : ∀ i : Fin 32, refOK localPhase15 refs15 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_384 : ∀ i : Fin 32, refOK localPhase15 refs15 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_416 : ∀ i : Fin 32, refOK localPhase15 refs15 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_448 : ∀ i : Fin 32, refOK localPhase15 refs15 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_480 : ∀ i : Fin 32, refOK localPhase15 refs15 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_512 : ∀ i : Fin 32, refOK localPhase15 refs15 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_544 : ∀ i : Fin 32, refOK localPhase15 refs15 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_576 : ∀ i : Fin 32, refOK localPhase15 refs15 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_608 : ∀ i : Fin 32, refOK localPhase15 refs15 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_640 : ∀ i : Fin 32, refOK localPhase15 refs15 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_672 : ∀ i : Fin 32, refOK localPhase15 refs15 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_704 : ∀ i : Fin 32, refOK localPhase15 refs15 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_736 : ∀ i : Fin 32, refOK localPhase15 refs15 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked15 (i : ℕ) (hi : i < 768) : refOK localPhase15 refs15 i := by
  by_cases h0 : i < 32
  · have hh := refChecked15_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked15_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked15_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked15_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked15_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked15_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked15_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked15_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked15_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked15_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked15_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked15_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked15_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked15_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked15_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked15_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked15_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked15_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked15_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked15_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked15_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked15_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked15_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked15_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase15 localHeights15 i := by
  have ok := refChecked15 i hi
  have eq : localGrid.bin 6 1 localPhase15 i = packedBin (refAt refs15 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights15
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

def localPhase16 : Phase := ⟨32,32,180,6⟩
def refs16 : Array ℕ := #[0xc9f0b790c9e0f340d660f330f330f320d640d630d620d620d610d610d600139,0xf3d0ca90ca80ca80f3c0f3c0f3b0f3b0f3a0f390f380f370f360f360f350f35,0xf440f440b8b0b8b0cb10cb10f430f420f420f410f400f3f0f3f0f3e0f3e0f3d,0xb8e0b8e0b8e0b8e0a7c0a7c0a7c0a7c0d7d0d7d0a7e0a7e0f450f450f450f44,0xcb60d800d800d800d800d800f460f460f460f460f460f460f460d7f0d7f0d7f,0xd880d870d860d850d850d840d830d820d820d810d810b910b900b900b900cb6,0xcbb0ba00cba0b9f0cb90b9e0cb80b9d0cb70b9c0b9b0d8c0d8b0d8b0d890d89,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xcbe0cbe0cbd0a960cbc0baa0baa0ba90ba90ba80ba60ba60ba40ba400ea00ea,0x31c031c00d700d70f4d0f4d0f4c0f4c0f4b0f4a0f490f490f480f480f470cbf,0xccc0ccc0ccc0ccb0cca0cca0cc90f500f500f500f4f0f4f0f4f0f4e0f4e031c,0x9880988098709870987098609860aa00aa00aa00ccf0ccf0ccf0cce0cce0ccd,0xcd50cd40cd40cd40cd30cd30cd20cd10cd10cd10cd00cd00cd0098909890988,0xcdc0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd80cd70cd60cd60cd60cd6,0x6440ce40ce30ce30ce20ce20ce10ce10ce00cdf0cde0cde0cdd0cdd0cdc0cdc,0x98009700950095009400930092009100910481048105780578047f05770577,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba30098,0x87c0996099509940993099209910990098f098e098d098c098b0aac0aab0aaa,0xbba0bba0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d99087d087c,0xbbd0bbc0bbc09990998099809980998099809980ce50ce50ce50ce50ce50bba,0xbbe0ceb0cea0cea0ce90ce90ce80ce70ce70ce60ce60ce60ce60bbd0bbd0bbd,0xcf40cf30cf3006800680cf20cf10cf00cf00cef0cef0f530f520f510cec0cec,0xcfd0cfd0cfc0cfb0cfa0cfa0cf90cf90cf80f550f540f540cf50cf502e602e6,0x50004f004e004e0d020d020d010da20da20da10da10f560f560cff0cfe0cfe,0xd060d060d050d040d040bd40bd40d030bd20da50f570f570da30da300500050,0xf5d0be30d0f0d0e0d0d0d0c0d0b0d0a0d090f5c0f5b0f5a0f590da80f580d07,0xf600f5f0f5f0daf0d160d150d150d140d140d140d130d120d120f5e0f5e0f5d,0xbf30bf30bf30bf30bf30bf30bf30bf30bf20bf209c409c40d190d190bf00f60,0xbf60bf50bf50bf40bf40bf40db20db20db20db20db20db20bf30bf30bf30bf3,0xdb90db80db70db60bfc0bfc0bfb0bfa0bfa0bf90db50db50db40db40db30db3,0xc0f0c0e0c0d0dc00dbf0dbe0dbd0dbc0dbb0c060c050c040c030c020dba0db9,0xdc90dc90dc70c1c0c1b0c1a0c190c180c180dc60dc60dc40dc30f610dc10c11,0xc290c290d1e0d1d0d1d0dcd0f620e760c230c220c200c200c1f0dcb0dca0dc9,0xf680f680f670f670f6601bb0d230d230f650f650f640f640f630f630d1f0d1f,0xd2a0d290d290f6b0f6a0f6a0f6a0f690f690d260d250d250d250d240d240f68,0xc440c430c430c430c420d2e0d2e0c410c410c400f6f0f6e0f6e0f6e0f6d0f6c,0xb2e0b2d0b2d0d340d340d340d330d330d330d320d320d320d310d310d310c44,0x9030f710f710f700f700f700a1a0a1a0a1a0b300b300b300b2f0b2f0b2e0b2e,0x50205ba05b905b905b806c30f7406c20f730f730f7207e607e507e509030903,0x18201810180017f017e017d037f017b0f7502840410050505bd05bc050305bb,0xdf40df40df30df20df10df00def0dee0dcc0ded0dec0dec0dea0dea0de80de7,0xdfd0dfd0dfc0f760dfb0dfb0dfa0dfa0df90df90df80df70df60df60df50df5,0xf7a0f7a0f7a0f7a0f790f780f780e030e030f770e010e010e010dff0dff0dfe,0xc7e0c7e0c7e0c7e0c7d0c7d0c7d0c7d0c7d0c7d0f7b0f7b0f7b0f7b0f7b0e06,0xf810f800d480d480f7f0f7f0f7e0f7d0f7d0f7c0f7c0f7c0e0d0e0d0c7f0c7f,0xf8b0f8a0f890f880f880f870f860f860f850f840f830f830f820f820f820f81,0xf960f950f940f940f930f930f920f920f910f900f8f0f8f0f8e0f8d0f8c0f8c,0x13901390e270e270e260e260e250e240e240f990f990f980f980d5d0f970f97]
def localHeights16 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs16 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_0 : ∀ i : Fin 32, refOK localPhase16 refs16 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_32 : ∀ i : Fin 32, refOK localPhase16 refs16 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_64 : ∀ i : Fin 32, refOK localPhase16 refs16 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_96 : ∀ i : Fin 32, refOK localPhase16 refs16 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_128 : ∀ i : Fin 32, refOK localPhase16 refs16 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_160 : ∀ i : Fin 32, refOK localPhase16 refs16 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_192 : ∀ i : Fin 32, refOK localPhase16 refs16 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_224 : ∀ i : Fin 32, refOK localPhase16 refs16 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_256 : ∀ i : Fin 32, refOK localPhase16 refs16 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_288 : ∀ i : Fin 32, refOK localPhase16 refs16 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_320 : ∀ i : Fin 32, refOK localPhase16 refs16 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_352 : ∀ i : Fin 32, refOK localPhase16 refs16 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_384 : ∀ i : Fin 32, refOK localPhase16 refs16 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_416 : ∀ i : Fin 32, refOK localPhase16 refs16 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_448 : ∀ i : Fin 32, refOK localPhase16 refs16 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_480 : ∀ i : Fin 32, refOK localPhase16 refs16 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_512 : ∀ i : Fin 32, refOK localPhase16 refs16 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_544 : ∀ i : Fin 32, refOK localPhase16 refs16 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_576 : ∀ i : Fin 32, refOK localPhase16 refs16 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_608 : ∀ i : Fin 32, refOK localPhase16 refs16 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_640 : ∀ i : Fin 32, refOK localPhase16 refs16 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_672 : ∀ i : Fin 32, refOK localPhase16 refs16 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_704 : ∀ i : Fin 32, refOK localPhase16 refs16 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked16_736 : ∀ i : Fin 32, refOK localPhase16 refs16 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked16 (i : ℕ) (hi : i < 768) : refOK localPhase16 refs16 i := by
  by_cases h0 : i < 32
  · have hh := refChecked16_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked16_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked16_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked16_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked16_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked16_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked16_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked16_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked16_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked16_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked16_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked16_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked16_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked16_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked16_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked16_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked16_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked16_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked16_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked16_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked16_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked16_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked16_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked16_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked16 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase16 localHeights16 i := by
  have ok := refChecked16 i hi
  have eq : localGrid.bin 6 1 localPhase16 i = packedBin (refAt refs16 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights16
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass16 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights16 i).1+(localHeights16 i).2) := by decide +kernel

def localPhase17 : Phase := ⟨32,32,186,6⟩
def refs17 : Array ℕ := #[0xf9d0e2d0f9c0f9b0e2a0f9a0f330f320d640d630d620d620d610d610d600e28,0xf3d0f3d0fa00fa00f9f0f9f0f9e0f3b0f3a0f390f380f370f360f360f350f35,0xf440f440d790d790fa30fa30fa20fa10f420f410f400f3f0f3f0f3e0f3e0f3d,0xd7f0d7f0d7f0d7f0d7e0d7e0a7c0a7c0d7d0d7d0a7e0a7e0f450f450f450f44,0xfa40d800d800d800d800d800f460f460f460f460f460f460f460d7f0d7f0d7f,0xd880d870d860d850d850d840d830d820d820d810d810e370e360e360e360fa4,0x3080e3a0fa60e390fa50e380cb80b9d0cb70b9c0b9b0d8c0d8b0d8b0d890d89,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xfa90fa90fa80e3b0fa70baa0baa0ba90ba90ba80ba60ba60ba40ba400ea00ea,0x31c031c00d700d70f4d0f4d0f4c0f4c0f4b0f4a0f490f490f480f480f470f47,0xccc0ccc0ccc0ccb0cca0cca0cc90f500f500f500f4f0f4f0f4f0f4e0f4e031c,0x9880988098709870987098609860aa00aa00aa00ccf0ccf0ccf0cce0cce0ccd,0xcd50cd40cd40cd40cd30cd30cd20cd10cd10cd10cd00cd00cd0098909890988,0xcdc0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd80cd70cd60cd60cd60cd6,0x6440ce40ce30ce30ce20ce20ce10ce10ce00cdf0cde0cde0cdd0cdd0cdc0cdc,0xea032c01fa01fa01f900930092009100910481048105780578047f05770577,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0xe410e400e3f0e3e0993099209910990098f098e098d098c098b0aac0aab0aaa,0xbba0bba0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d990e420e41,0xbbd0bbc0bbc0bbc010a010a010a010a010a09980ce50ce50ce50ce50ce50bba,0xd9c0fab0faa0faa0ce90ce90ce80ce70ce70ce60ce60ce60ce60bbd0bbd0bbd,0xfad0fac0cf3006800680cf20cf10cf00cf00cef0cef0f530f520f510f510f51,0xfb10fb10fb00cfb0cfa0cfa0cf90cf90cf80f550f540f540faf0faf0fae0fae,0xe280d600d610d610d020d020d010da20da20da10da10f560f560fb30fb20fb2,0xfb60fb60fb50fb40fb40bd40bd40d030bd20da50f570f570da30da30e280e28,0xf5d0dab0fbb0fba0fb90fb80fb70d0a0d090f5c0f5b0f5a0f590da80f580f58,0xf600f5f0f5f0daf0fbe0fbd0fbd0fbc0fbc0fbc0d130d120d120f5e0f5e0f5d,0xdb20db20bf30bf30bf30bf30bf30bf30db10db10ade0ade0fbf0fbf0bf00f60,0xdb30e5e0e5e0e5d0e5d0e5d0db20db20db20db20db20db20db20db20db20db2,0xdb90db80db70db60e620e620e610e600e600e5f0db50db50db40db40db30db3,0xe6d0e6c0e6b0e6a0e690dbe0dbd0dbc0dbb0e680e670e660e650e640e630db9,0xdc90dc90dc70e740e730e720e710e700e700dc60dc60dc40dc30f610dc10dc1,0xe790e790fc10fc00d1d0dcd0f620e760e760e750deb0deb0dea0de90dca0dc9,0xf680f680f670f670f660f660fc50fc50fc40fc40fc30f640f630f630fc20fc2,0xf6c0fca0fca0fc90fc80fc80f6a0f690f690f690fc70fc70fc70fc60fc60f68,0xc440c430c430c430c420c420c420ddd0ddd0ddc0fcb0f6e0f6e0f6e0f6d0f6c,0xb2e0b2d0b2d0d340d340d340d330d330d330d320d320d320d310d310d310c44,0x7e40fcd0fcd0fcc0f700f700a1a0a1a0a1a0a190a190a190a180a180a170b2e,0x50205ba05b905b905b805b805b706c106c006c00fce07e607e507e507e407e4,0xde70e940e930e920e910e90037f017b0f750e8f0fcf0283040f040e028105bb,0xe980df40df30df20df10df00e970e960c240e950c210c210dea0dea0de80de7,0xe9d0e9d0e9c0fd00e9b0dfb0dfa0dfa0df90df90df80df80e9a0e9a0e990e99,0xf7a0f7a0f7a0f7a0f790f790f790ea00ea00fd10f220e010e010dff0dff0e9e,0xe0c0e0c0e0c0e0c0c7d0c7d0c7d0c7d0c7d0c7d0fd20fd20fd20fd20fd20f24,0xf810f800f800f800fd50fd50fd40fd30f7d0f7c0f7c0f7c0e0d0e0d0e0d0e0d,0xf8b0f8a0f890f880f880f870fd90fd90fd80fd70fd60fd60f820f820f820f81,0xfe00fdf0fde0f940f930f930f920f920f910f900fdd0fdd0fdc0fdb0fda0fda,0xe280e280da30da30da40e260e250e240e240f990f990f980f980fe20fe10fe1]
def localHeights17 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs17 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_0 : ∀ i : Fin 32, refOK localPhase17 refs17 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_32 : ∀ i : Fin 32, refOK localPhase17 refs17 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_64 : ∀ i : Fin 32, refOK localPhase17 refs17 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_96 : ∀ i : Fin 32, refOK localPhase17 refs17 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_128 : ∀ i : Fin 32, refOK localPhase17 refs17 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_160 : ∀ i : Fin 32, refOK localPhase17 refs17 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_192 : ∀ i : Fin 32, refOK localPhase17 refs17 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_224 : ∀ i : Fin 32, refOK localPhase17 refs17 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_256 : ∀ i : Fin 32, refOK localPhase17 refs17 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_288 : ∀ i : Fin 32, refOK localPhase17 refs17 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_320 : ∀ i : Fin 32, refOK localPhase17 refs17 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_352 : ∀ i : Fin 32, refOK localPhase17 refs17 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_384 : ∀ i : Fin 32, refOK localPhase17 refs17 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_416 : ∀ i : Fin 32, refOK localPhase17 refs17 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_448 : ∀ i : Fin 32, refOK localPhase17 refs17 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_480 : ∀ i : Fin 32, refOK localPhase17 refs17 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_512 : ∀ i : Fin 32, refOK localPhase17 refs17 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_544 : ∀ i : Fin 32, refOK localPhase17 refs17 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_576 : ∀ i : Fin 32, refOK localPhase17 refs17 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_608 : ∀ i : Fin 32, refOK localPhase17 refs17 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_640 : ∀ i : Fin 32, refOK localPhase17 refs17 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_672 : ∀ i : Fin 32, refOK localPhase17 refs17 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_704 : ∀ i : Fin 32, refOK localPhase17 refs17 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked17_736 : ∀ i : Fin 32, refOK localPhase17 refs17 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked17 (i : ℕ) (hi : i < 768) : refOK localPhase17 refs17 i := by
  by_cases h0 : i < 32
  · have hh := refChecked17_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked17_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked17_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked17_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked17_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked17_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked17_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked17_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked17_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked17_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked17_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked17_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked17_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked17_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked17_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked17_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked17_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked17_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked17_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked17_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked17_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked17_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked17_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked17_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked17 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase17 localHeights17 i := by
  have ok := refChecked17 i hi
  have eq : localGrid.bin 6 1 localPhase17 i = packedBin (refAt refs17 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights17
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass17 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights17 i).1+(localHeights17 i).2) := by decide +kernel

def localPhase18 : Phase := ⟨32,32,192,6⟩
def refs18 : Array ℕ := #[0xf9d0e2d0f9c0f9b0e2a0f9a0f9a0fe30eb10d010d020d020d610d610d600e28,0xf3d0f3d0fa00fa00f9f0f9f0f9e0f9e0fe80fe70fe60fe50fe40f360f350f35,0xf440f440d790d790fa30fa30fa20fa10fa10fec0feb0fea0fea0fe90f3e0f3d,0xd7f0d7f0d7f0d7f0d7e0d7e0d7e0d7e0e350e350fed0fed0f450f450f450f44,0xfa40ebd0ebd0ebd0ebd0ebd0fee0f460f460f460f460f460f460d7f0d7f0d7f,0xd880d870d860d850d850d840d830d820d820d810d810e370e360e360e360fa4,0x3080e3a0fa60e390fa50e380ff00ec10fef0ec00ebf0ebe0d8b0d8b0d890d89,0xea032c032b01fa01f901f801f701f601f6008f008f030a030a0d8e03090d8d,0xfa90fa90fa80e3b0fa70ec40ec40ec30ec30ec2009c0ba60ba40ba400ea00ea,0x31c031c00d700d70f4d0f4d0f4c0f4c0f4b0f4a0f490f490f480f480f470f47,0xccc0ccc0ccc0ccb0cca0cca0cc90f500f500f500f4f0f4f0f4f0f4e0f4e031c,0x9880988098709870987098609860aa00aa00aa00ccf0ccf0ccf0cce0cce0ccd,0xcd50cd40cd40cd40cd30cd30cd20cd10cd10cd10cd00cd00cd0098909890988,0xcdc0cdb0cdb0cda0cda0cda0cd90cd90cd90cd80cd80cd70cd60cd60cd60cd6,0x6440ce40ce30ce30ce20ce20ce10ce10ce00cdf0cde0cde0cdd0cdd0cdc0cdc,0xea032c01fa01fa01f901f801f701f601f6008f008f05780578047f05770577,0xaa90aa80aa70aa60aa50aa40aa30aa20aa10bb40ba70ba60ba50ba40ba300ea,0xe410e400e3f0e3e0eca0ec90ec80ec70ec60ec5098d098c098b0aac0aab0aaa,0xbba0bba0bba0bba0bb90bb90bb80bb70bb70bb60bb50bb50d9a0d990e420e41,0xbbd0bbc0bbc0bbc010a010a010a010a010a010a034703470347034703470bba,0xd9c0fab0faa0faa0ff40ff40ff30ff20ff20ff10ce60ce60ce60bbd0bbd0bbd,0xfad0fac0fac0ff80ff80ff70ff60ff50cf00cef0cef0f530f520f510f510f51,0xfb10fb10fb00ffc0ffb0ffb0ffa0ffa0ff90f550f540f540faf0faf0fae0fae,0xe280d600d610d610d620d620d630ed70ed70ed60da10f560f560fb30fb20fb2,0xfb60fb60fb50fb40fb40edc0edc0ffe0eda0ed90ffd0f570da30da30e280e28,0xf5d0dab0fbb0fba0fb90fb80fb7100410031002100110000fff0da80f580f58,0x100a100910090ee60fbe0fbd0fbd0fbc0fbc0fbc100810071007100610061005,0xdb20db20db20db20db20db20db20db20db10db10ade0ade0fbf0fbf0e5c100a,0xdb30e5e0e5e0e5d0e5d0e5d0ee90ee90ee90ee90ee90ee90db20db20db20db2,0xef10ef00eef0eee0eed0e620e610e600e600e5f0eec0eec0eeb0eeb0eea0eea,0xe6d0e6c0e6b0e6a0e690ef70ef60ef50ef40ef30ef20e660e650e640e630ef1,0xde70de70e930e920e730e720e710e700e700efd0efd0efb0efa100b0ef80dc1,0x100d0e790fc10fc00fc00f00100c0eff0eff0efe0deb0deb0dea0de90de80de7,0x101210121011101110100f660fc50fc50fc40fc40fc30fc3100f100f100e100e,0x10150fca0fca0fc90fc80fc80fc8101410141014101310130fc70fc60fc61012,0xc440c430c430c430c420c420c420ddd0ddd0ddc0fcb10171017101710161015,0xa170a160a160b2c0b2c0d340d330d330d330d320d320d320d310d310d310c44,0x6bd0fcd0fcd0fcc0fcc0fcc08ff08ff08ff08fe0a190a190a180a180a170a17,0x280040c040b040b101805b805b706c106c006c00fce06bf06be06be06bd06bd,0xdc90dc80e930e920e910e901019017a037e0179037d0178040f040e0281040d,0xe980e980f1b0f1a0f190f180f170e960c240e950c210c210c1f0c1f0dca0dc9,0x101a0e9d0e9c0fd00e9b0e9b0f1e0f1e0f1d0f1d0f1c0df80e9a0e9a0e990e99,0x101c101c101c101c101b101b0f790ea00ea00fd10f220f220f220f200f200f1f,0xe0c0e0c0e0c0e0c0e0b0e0b0e0b0e0b0e0b0e0b0fd20fd20fd20fd20fd20f24,0x101f101e0f800f800fd50fd50fd40fd30fd3101d101d101d0ea40ea40e0d0e0d,0x1025102410231022102210210fd90fd90fd80fd70fd60fd6102010201020101f,0xfe00fdf0fde0fde102810281027102710260f900fdd0fdd0fdc0fdb0fda0fda,0xe280e280da30da30da40da40ed80ed70ed70ed60ed60f980f980fe20fe10fe1]
def localHeights18 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs18 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_0 : ∀ i : Fin 32, refOK localPhase18 refs18 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_32 : ∀ i : Fin 32, refOK localPhase18 refs18 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_64 : ∀ i : Fin 32, refOK localPhase18 refs18 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_96 : ∀ i : Fin 32, refOK localPhase18 refs18 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_128 : ∀ i : Fin 32, refOK localPhase18 refs18 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_160 : ∀ i : Fin 32, refOK localPhase18 refs18 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_192 : ∀ i : Fin 32, refOK localPhase18 refs18 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_224 : ∀ i : Fin 32, refOK localPhase18 refs18 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_256 : ∀ i : Fin 32, refOK localPhase18 refs18 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_288 : ∀ i : Fin 32, refOK localPhase18 refs18 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_320 : ∀ i : Fin 32, refOK localPhase18 refs18 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_352 : ∀ i : Fin 32, refOK localPhase18 refs18 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_384 : ∀ i : Fin 32, refOK localPhase18 refs18 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_416 : ∀ i : Fin 32, refOK localPhase18 refs18 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_448 : ∀ i : Fin 32, refOK localPhase18 refs18 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_480 : ∀ i : Fin 32, refOK localPhase18 refs18 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_512 : ∀ i : Fin 32, refOK localPhase18 refs18 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_544 : ∀ i : Fin 32, refOK localPhase18 refs18 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_576 : ∀ i : Fin 32, refOK localPhase18 refs18 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_608 : ∀ i : Fin 32, refOK localPhase18 refs18 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_640 : ∀ i : Fin 32, refOK localPhase18 refs18 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_672 : ∀ i : Fin 32, refOK localPhase18 refs18 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_704 : ∀ i : Fin 32, refOK localPhase18 refs18 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked18_736 : ∀ i : Fin 32, refOK localPhase18 refs18 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked18 (i : ℕ) (hi : i < 768) : refOK localPhase18 refs18 i := by
  by_cases h0 : i < 32
  · have hh := refChecked18_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked18_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked18_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked18_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked18_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked18_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked18_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked18_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked18_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked18_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked18_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked18_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked18_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked18_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked18_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked18_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked18_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked18_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked18_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked18_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked18_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked18_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked18_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked18_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked18 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (670/1000) (0/1000) localPhase18 localHeights18 i := by
  have ok := refChecked18 i hi
  have eq : localGrid.bin 6 1 localPhase18 i = packedBin (refAt refs18 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights18
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass18 : 91371 ≤ ∑ i ∈ range localGrid.count, ((localHeights18 i).1+(localHeights18 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((144:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((96:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase0 localHeights0
            91371 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase1 localHeights1
            91371 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((84:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((78:ℝ)*(Real.pi/768)) ((84:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase2 localHeights2
            91371 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((84:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase3 localHeights3
            91371 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((108:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((108:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase4 localHeights4
            91371 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase5 localHeights5
            91371 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((120:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((108:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase6 localHeights6
            91371 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          by_cases hcut4 : γ ≤ ((132:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((132:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase7 localHeights7
              91371 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((132:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase8,localGrid] using And.intro hφ hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase8 localHeights8
              91371 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((180:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((168:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((156:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((156:ℝ)*(Real.pi/768)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase9 localHeights9
            91371 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((156:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase10 localHeights10
            91371 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((180:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase11 localHeights11
            91371 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase12 localHeights12
            91371 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((186:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((186:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase13 localHeights13
            91371 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((186:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((192:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((186:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase14 localHeights14
              91371 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase15,localGrid] using And.intro hL2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase15 localHeights15
              91371 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : γ ≤ ((186:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((180:ℝ)*(Real.pi/768)) ((186:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut3⟩
          have hb : localPhase16.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase16,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase16 localHeights16
            91371 checked16 mass16 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((186:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR1.2⟩
          by_cases hcut4 : γ ≤ ((192:ℝ)*(Real.pi/768))
          · have hL4 : γ ∈ Icc ((186:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR3.1,hcut4⟩
            have hb : localPhase17.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase17,localGrid] using And.intro hR2 hL4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase17 localHeights17
              91371 checked17 mass17 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut4).le,hR3.2⟩
            have hb : localPhase18.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase18,localGrid] using And.intro hR2 hR4
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              5 (by decide) localCaps (670/1000) (0/1000) (by norm_num) localPhase18 localHeights18
              91371 checked18 mass18 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
