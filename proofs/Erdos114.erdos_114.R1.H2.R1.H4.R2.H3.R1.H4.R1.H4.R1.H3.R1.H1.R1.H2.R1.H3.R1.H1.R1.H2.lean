import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1e00,0x401e00,0xe000e401e01,0x1a0019401e02,0x240024401e03,0x2e002d401e04,0x380037401e05,0x410040401e06,0x4a0048401e07,0x580056411e08,0x60005d411e09,0x680064411d0a,0x74006f421d0b,0x7b0076421d0c,0x83007d421d0d,0x870081431d0d,0x8e0087431d0e,0x96008e431d0f,0x990091441d0f,0xa00097441d10,0xaa00a0451d11,0xb200a7451d12,0xbc00af461d13,0xc300b5461d14,0xc500b7471d14,0xcd00bd471d15,0xd600c5481d16,0xe000cc491d17,0xe700d2491d18,0xe900d44a1d18,0xf200db4b1d19,0xfa00e04b1d1a,0xfb00e24c1d1a,0xfa00e04c1c1a,0x10100e44c1c1b,0x10300e64d1c1b,0x10c00ec4e1c1c,0x11500f24f1c1d,0x11700f4501c1d,0x11e00f8501c1e,0x12000f9511c1e,0x12700fd511c1f,0x12800fe521c1f,0x12a0100531c1f,0x12800fd531b1f,0x12a00fe541b1f,0x12100f9531b1e,0x11a00f5531b1d,0x11100ef521b1c,0x11000ed521a1c,0x10900e9521a1b,0x10000e3511a1a,0xf800dd501a19,0xef00d74f1a18,0xe800d24f1a17,0xdf00cb4e1a16,0xd600c54d1a15,0xcf00bf4d1a14,0xcd00bd4c1a14,0xc700b84c1a13,0xc600b74c1913,0xbd00af4b1912,0xb300a84a1911,0xaa00a0491910]
  | 1 => #[0xa3009a49190f,0xa1009848190f,0x9a009248190e,0x93008d48190d,0x90008a47190d,0x8a008447190c,0x86008146190c,0x80007b46190b,0x79007546190a,0x75007145190a,0x6f006b451909,0x640061441908,0x630060441808,0x580055431807,0x51004f431806,0x440043421805,0x3d003c421804,0x2e002d411803,0x260026411802,0xe000e401801,0x401800,0x3f1800,0x3e1801,0x3e1701,0x3e1702,0x3d1703,0x3d1704,0x3c1705,0x3c1706,0x3b1707,0x3b1708,0x21001e3b1709,0x3a1709,0x2400203a170a,0x3500313a170b,0x42003d3a160c,0x45003f39160d,0x52004b39160e,0x5d005539160f,0x68005e391610,0x720067391611,0x7b006f391612,0x850077391613,0x8e007f391614,0x970086391615,0x950084391515,0xa2008f3a1516,0xab00953a1517,0xb3009c3a1518,0xb7009f3b1518,0xbf00a53b1519,0xc700ab3b151a,0xca00ae3c151a,0xd200b33c151b,0xd000b03c141b,0xd300b33d141b,0xdb00b73d141c,0xde00ba3e141c,0xe600be3e141d,0xe900c13f141d,0xf300c740141e,0xf500c941141e,0xf200c541131e,0xfa00c841131f]
  | 2 => #[0xfc00c942131f,0xfd00cb43131f,0xff00cc44131f,0x10100cd45131f,0xfe00c845121f,0x10000ca46121f,0x10200cb47121f,0xfb00c847121e,0xfd00c948121e,0xff00ca49121e,0xf800c849121d,0xf600c349111d,0xf700c44a111d,0xf100c24a111c,0xea00bf4a111b,0xe600bd4b111a,0xdd00b64b1019,0xd700b34b1018,0xd100b04b1017,0xcb00ad4b1016,0xc200a84a1015,0xbc00a44a1014,0xba00a14a0f14,0xb4009d4a0f13,0xae009a4a0f12,0xa60094490f11,0xa00090490f10,0x970089480f0f,0x910085480f0e,0x8a007f480e0d,0x810077470e0c,0x7b0073470e0b,0x780070460e0b,0x72006b460e0a,0x6c0066460e09,0x680062450e09,0x62005e450e08,0x580054440e07,0x52004f440e06,0x460044430d05,0x3a0038420d04,0x340033420d03,0x250024410d02,0x200020410d01,0x400d00,0x3f0d00,0x3f0c00,0x3e0c00,0x3e0c01,0x3d0c02,0x3c0c03,0x3c0c04,0x3b0c05,0x3a0c06,0x390c07,0x390b08,0x380b09,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350b0d,0x340b0e,0x340a0e]
  | 3 => #[0x330a0f,0x320a10,0x320a11,0x310a12,0x300a13,0x210011300a14,0x2f0a14,0x1c000d2f0915,0x2e0915,0x2500122e0916,0x2d00172d0917,0x3f00262d0918,0x4e00312d0919,0x4500292c0919,0x3b00202c0819,0x4b002b2c081a,0x5800342c081b,0x64003b2c081c,0x6f00422c081d,0x6600392c071d,0x71003e2c071e,0x7600432d071e,0x8000472d071f,0x85004b2e071f,0x7c00402e061f,0x8100432f061f,0x86004630061f,0x8b004931061f,0x81003d31051f,0x86004032051f,0x8b004233051f,0x84004033051e,0x88004334051e,0x83003835041e,0x7c003635041d,0x81003836041d,0x86003a37041d,0x7f003937041c,0x84003b38041c,0x7e003a38041b,0x83003b39041b,0x77002e3a031a,0x77002f3b0319,0x71002e3b0318,0x76002f3c0318,0x71002f3c0317,0x7600303d0317,0x6500213d0216,0x6600213e0215,0x6200213e0214,0x6800213f0214,0x6300213f0213,0x5e00213f0212,0x600022400211,0x530011400111,0x4f0011400110,0x4c001140010f,0x4d002041010e,0x49002041010d,0x46002041010c,0x42002041010b,0x20002041000b,0x20002041000a,0x200020410009]
  | 4 => #[0x200020410008,0x200020410007,0x200020410006,0x200020410005,0x200020410004,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3d0003,0x3d0004,0x3c0004,0x3c0005,0x3b0006,0x3a0007,0x3a0008,0x390009,0x39000a,0x38000a,0x38000b,0x37000c,0x36010d,0x35010d,0x35010e,0x34010f,0x330110,0x320111,0x320112,0x310112,0x310213,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0216,0x2e0217,0x2d0217,0x2d0318,0x2c0318,0x2c0319,0x2b031a,0x2a031b,0x2a041b,0x2a041c,0x29041c,0x5000029041d,0x15000328041e,0x36001228051e,0x46001a28051f,0x56002728061f,0x55002b28071e,0x50002829071d,0x4d002a29081c,0x5500302a081c,0x4700262a081b,0x4100232b081a,0x4600282d0819,0x36001c2d0818,0x49002e2e0918,0x3a00222e0917,0x44002b2f0917]
  | 5 => #[0x34001e2f0916,0x400028300916,0x2e001b300915,0x3b0025310915,0x280017310914,0x360023320914,0x2c001b320a13,0x390027330a13,0x260018330a12,0x350025340a12,0x210014340a11,0x1c0010350a10,0x17000d360a0f,0x13000a370a0e,0x370a0d,0x100009380a0d,0x380b0c,0x170010390b0c,0x390b0b,0x3a0b0a,0x3a0b09,0x3b0b08,0x3c0b07,0x3c0b06,0x3c0c06,0x3d0c05,0x3d0c04,0x3e0c03,0x3e0c02,0x3f0c01,0x400c00,0xc000c400d01,0x160016400d02,0x1f001f400d03,0x280027400d04,0x30002e400d05,0x380036400d06,0x40003d400d07,0x41003e400e07,0x490045400e08,0x4800433f0e09,0x50004a3f0e0a,0x5800513f0e0b,0x6000583f0e0c,0x68005e3f0e0d,0x6100583e0e0d,0x69005e3e0e0e,0x7100643e0e0f,0x7200673e0f0f,0x7500673d0f10,0x7d006e3d0f11,0x7700693c0f11,0x7f006f3c0f12,0x8200703b0f13,0x8a00763b0f14,0x8e00783a0f15,0x9800813a1016,0x94007d391016,0x9c0083391017,0x97007f381017,0xa00085381018,0x9b0081371018,0xa40087371019,0xa00083361019]
  | 6 => #[0xa8008936101a,0xa4008535101a,0xaf008f35111b,0xab008c34111b,0xb0008e33111c,0xac008b32111c,0xb5009032111d,0xb1008d31111d,0xb6009030111e,0xba009430121e,0xb600912f121e,0xb2008d2e121e,0xbb00942e121f,0xb700902d121f,0xb3008d2c121f,0xaf008a2b121f,0xb3008e2b131f,0xaf008a2a131f,0xa500832a131e,0xa0007f29131e,0xa3008329141e,0x99007b29141d,0x8d007229141c,0x9200772a141c,0x87006e2a141b,0x8c00722b141b,0x8000692b141a,0x83006d2b151a,0x7700632b1519,0x7d00682c1519,0x71005e2c1518,0x7700632d1518,0x6a00592d1517,0x6300532e1516,0x5500472e1515,0x5d004e2f1515,0x4e00412f1514,0x560049301514,0x4a003e301613,0x430038311612,0x3c0032321611,0x26001e321610,0x1b001433160f,0xa000634160e,0x5000335160d,0x1000035160c,0x1000036160c,0x36160b,0x37160a,0x37170a,0x381709,0x391708,0x391707,0x3a1706,0x3b1705,0x3c1704,0x3c1703,0x3d1702,0x3e1700,0x3f1700,0x200020411801,0x360036421803,0x4a0049431805,0x5c005a441807]
  | 7 => #[0x6a0066441809,0x6e006a451809,0x7c007745190b,0x8d008746190d,0x97008f47190e,0x9e009547190f,0xa5009b471910,0xac00a1471911,0xb500a9481912,0xbc00ae481913,0xc300b3481914,0xc400b5481a14,0xcc00ba481a15,0xd300c0481a16,0xda00c5481a17,0xe100ca481a18,0xe600ce471a19,0xee00d3471a1a,0xf500d8471a1b,0xf300d6461a1b,0xfb00db461a1c,0xfb00dc451b1c,0x10200e1451b1d,0x10000df441b1d,0x10800e4441b1e,0x10600e3431b1e,0x10c00e6421b1f,0x10b00e5411b1f,0x10900e3401b1f,0x10600e13f1b1f,0x10400df3e1b1f,0x10500e13e1c1f,0x10300df3d1c1f,0x10000dd3c1c1f,0xf800d73c1c1e,0xf500d43b1c1e,0xf200d23a1c1e,0xe900cc3a1c1d,0xe600c9391c1d,0xda00c0381c1c,0xd200b9381c1b,0xce00b6371c1b,0xc500af371c1a,0xbc00a8371c19,0xbe00aa371d19,0xba00a7361d19,0xb1009f361d18,0xa70097361d17,0x9e008f361d16,0x940087361d15,0x8a007e361d14,0x800075361d13,0x75006b361d12,0x690061361d11,0x5d0056361d10,0x64005d371d10,0x580051371d0f,0x4b0045371d0e,0x3c0036371d0d,0x460041381d0d,0x360032381d0c,0x2e0022381d0b,0x2a001f391d0a,0x25001b391d09]
  | 8 => #[0x1f00173a1d08,0x1e00163a1e07,0x1600113b1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x270027411e02,0x370037421e03,0x3e003d421e04,0x4b004a431e05,0x530051431e06,0x580056441e06,0x5f005d441e07,0x6a0067451e08,0x71006e451e09,0x7b0078461e0a,0x860081471e0b,0x8d0088471e0c,0x90008b481e0c,0x970091481e0d,0xa00099491e0e,0xa7009f491e0f,0xaa00a24a1e0f,0xb100a84a1e10,0xba00b04b1e11,0xc100b64b1e12,0xc300b84c1e12,0xca00be4c1e13,0xcc00c04d1e13,0xd300c54d1e14,0xdc00cd4e1e15,0xe300d24e1e16,0xe500d44f1e16,0xed00d94f1e17,0xf400de4f1e18,0xf500e0501e18,0xfd00e5501e19,0x10600ec511e1a,0x10700ee511f1a,0x10e00f3511f1b,0x11500f7511f1c,0x11700f9521f1c,0x11e00fe521f1d,0x1260102521f1e,0x12d0107521f1f,0x12c0105511f1f,0x12a0104501f1f,0x12901034f1f1f,0x11f00fd4e1f1e,0x11e00fb4d1f1e,0x11400f54c1f1d,0x11300f44b1f1d,0x10b00ee4b1f1c,0x10900ed4a1f1c,0x10200e84a1f1b,0x10000e6491f1b,0xf800e1491f1a,0xf700df481f1a,0xee00d7481e19,0xec00d6471e19,0xe400d0471e18]
  | 9 => #[0xe200ce461e18,0xdb00c8461e17,0xd800c6451e17,0xd100c0451e16,0xc700b8441e15,0xbf00b2441e14,0xbd00b0431e14,0xb500a9431e13,0xab00a0421e12,0xa3009a421e11,0x9b0093421e10,0x980090411e10,0x910089411e0f,0x890082411e0e,0x7d0077401e0d,0x750070401e0c,0x6c0068401e0b,0x640061401e0a,0x5d005a3f1e0a,0x5400513f1e09,0x4a00483f1e08,0x41003f3f1e07,0x3600353f1e06,0x2a00293f1e05,0x1d001c3f1e04,0x600053f1e03,0x3f1e02,0x3f1e01,0x3f1d00,0x401d00,0xe000e401d01,0x1a0019401d02,0x240024401d03,0x2e002d401d04,0x370036401d05,0x41003f401d06,0x4a0048401d07,0x570055411d08,0x60005d411d09,0xbb00ae461c13,0xc200b4461c14,0xc400b6471c14,0xcc00bc471c15,0xce00be481c15,0xd500c3481c16,0xde00cb491c17,0xe800d24a1c18,0xf100d94b1c19,0x10500e84e1c1b,0x10e00ee4f1c1c,0x11500f1501b1d,0x11c00f5501b1e,0x11e00f6511b1e,0x12000f8521b1e,0x12700fb521b1f,0x12800fb541a1f,0x12a00fc551a1f,0x12100f7541a1e,0x12300f8551a1e,0x11a00f3541a1d,0x11300f0541a1c,0x11200ee531a1c,0x10b00ea531a1b,0x10200e5521a1a]
  | 10 => #[0x10100e252191a,0xfa00de521919,0xf800dc511919,0xf100d8511918,0xef00d6501918,0xe900d2501917,0xe000cb4f1916,0xd900c74f1915,0xd700c54e1915,0xd100c04e1914,0xce00be4d1914,0xc800b94d1913,0xbf00b24c1912,0xbe00b04c1812,0xb500a94b1811,0xac00a14a1810,0xa5009c4a180f,0xa3009949180f,0x9c009449180e,0x96008f49180d,0x93008c48180d,0x8c008648180c,0x89008347180c,0x82007d47180b,0x78007446180a,0x670065451808,0x630060441708,0x5c005a441707,0x560054441706,0x50004f431706,0x4a0048431705,0x3d003c421704,0x2d002d411703,0x260026411702,0xe000d401701,0x401700,0x3e1601,0x3e1602,0x3d1603,0x3d1604,0x3c1605,0x3c1606,0x3b1607,0x3b1608,0x20001c3b1609,0x3a1609,0x22001e3a160a,0x34002f3a160b,0x41003b3a150c,0x4d00463a150d,0x44003d39150d,0x50004939150e,0x5c005339150f,0x66005c391510,0x700065391511,0x7a006d391512,0x830075391513,0x8c007d391514,0x8a007b391414,0x930082391415,0xa0008c3a1416,0xa900933a1417,0xb100993a1418,0xb5009c3b1418]
  | 11 => #[0xbd00a23b1419,0xc500a83b141a,0xc600a73c131a,0xce00ac3c131b,0xd100af3d131b,0xd900b43d131c,0xdc00b63e131c,0xe300bb3e131d,0xe600bd3f131d,0xee00bf40121e,0xf000c041121e,0xf700c341121f,0xf900c542121f,0xfb00c643121f,0xfd00c744121f,0xfc00c345111f,0xfe00c446111f,0xff00c547111f,0xf900c347111e,0xfa00c448111e,0xf800bf48101e,0xfa00c049101e,0xf300be49101d,0xf500bf4a101d,0xef00bd4a101c,0xe800ba4a101b,0xe800b64b0f1b,0xe100b44b0f1a,0xdb00b14b0f19,0xd500af4b0f18,0xcf00ac4b0f17,0xc900a94b0f16,0xc700a54b0e16,0xc100a24b0e15,0xbb009f4b0e14,0xb3009a4a0e13,0xad00974a0e12,0xa700934a0e11,0xa40091490e11,0x9e008d490e10,0x9d008b490d10,0x970087490d0f,0x8e0081480d0e,0x89007d480d0d,0x800076470d0c,0x7a0072470d0b,0x71006a460d0a,0x6a0064460c09,0x660060450c09,0x61005c450c08,0x5b0057450c07,0x560053440c07,0x51004e440c06,0x460044430c05,0x40003f430c04,0x340033420c03,0x250024410c02,0x200020410b01,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03]
  | 12 => #[0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x360a0b,0x36090c,0x35090c,0x35090d,0x34090e,0x33090f,0x320910,0x320911,0x310812,0x300813,0x300814,0x2f0814,0x2f0815,0x1400062e0816,0x3000192e0817,0x2800112d0718,0x3b001e2d0719,0x4a00282d071a,0x5700302d071b,0x4f002a2c071b,0x5000272c061c,0x6300332d061d,0x5c002e2c061d,0x6d00382d061e,0x62002d2d051e,0x6800312e051e,0x7100352e051f,0x7700382f051f,0x6a002b2f041f,0x70002e30041f,0x75003131041f,0x7b003332041f,0x80003533041f,0x6a002633031e,0x70002834031e,0x75002a35031e,0x6f002935031d,0x74002a36031d,0x79002c37031d,0x62001c37021c,0x68001e38021c,0x63001d38021b,0x68001e39021b,0x68001f3a021a,0x6900203b0219,0x52000f3b0119,0x4e000f3b0118,0x5400103c0118,0x5000103c0117,0x5600103d0117,0x5200103d0116,0x5500113e0115,0x3e0014,0x3f0014,0x3f0013,0x3f0012,0x400011]
  | 13 => #[0x400010,0x40000f,0x20002041000e,0x20002041000d,0x20002041000c,0x3f0001,0x3e0102,0x3d0103,0x3d0104,0x3c0105,0x3c0106,0x3b0107,0x3b0108,0x3a0108,0x3a0209,0x39020a,0x38020b,0x38020c,0x37020d,0x36020e,0x36020f,0x35030f,0x350310,0x340310,0x340311,0x330312,0x320313,0x310314,0x300415,0x2f0416,0x2e0417,0x2d0418,0x2c0419,0x2b041a,0x2b051a,0x500002a051b,0x2b000d2a051c,0x16000429051c,0x31001029051d,0x43001d29061d,0x48001f28061e,0x62003228071f,0x6c003c28081f,0x60003528081e,0x63003c29091d,0x56003329091c,0x5e00392a091c,0x5100302a091b,0x5900362b091b,0x5300352b0a1a,0x5b003b2c0a1a,0x5500382d0a19,0x5000352e0a18,0x4b00332f0a17,0x460030300a16,0x480033310b15,0x430030320b14,0x3e002d330b13,0x3a002b340b12,0x360028350b11,0x230018350b10,0x37002b360c10,0x25001b360c0f,0x340029370c0f]
  | 14 => #[0x210018370c0e,0x370c0d,0x1e0016380c0d,0x380c0c,0x1c0015390c0c,0x390c0b,0x3a0c0a,0x3b0c09,0x3b0d08,0x3c0d07,0x3c0d06,0x3d0d05,0x3d0d04,0x3e0d04,0x3e0d03,0x3e0d02,0x3e0e02,0x3f0e01,0x3f0e00,0x400e00,0xc000c400e01,0x170016400e02,0x20001f400e03,0x290027400e04,0x320030400f05,0x3a0037400f06,0x42003f400f07,0x4a0046400f08,0x51004d400f09,0x590053400f0a,0x60005a400f0b,0x680060400f0c,0x70006740100d,0x7200683f100e,0x7a006e3f100f,0x8100743f1010,0x7c006f3e1010,0x8400753e1011,0x8b007b3e1012,0x8600763d1012,0x8e007c3d1013,0x9800853d1114,0x9b00863c1115,0xa3008c3c1116,0x9f00883b1116,0xa7008e3b1117,0xa2008a3a1117,0xaa00903a1118,0xa6008c391118,0xaf0092391119,0xb10095391219,0xb5009738121a,0xb1009437121a,0xba009a37121b,0xb6009636121b,0xbe009c36121c,0xbb009935121c,0xc3009e35121d,0xc0009b34121d,0xbc009833121d,0xbf009c33131d,0xc700a233131e,0xc4009f32131e,0xc0009b31131e]
  | 15 => #[0xc900a131131f,0xc6009e30131f,0xc2009b2f131f,0xc5009f2f141f,0xc1009c2e141f,0xbe00992d141f,0xba00962c141f,0xb0008f2c141e,0xaf008f2b151e,0xa500872b151d,0x9a007f2b151c,0x8f00762b151b,0x9200792b161b,0x8b00752c161a,0x80006b2c1619,0x7300612c1618,0x7900662d1618,0x6d005c2d1617,0x6600572e1616,0x58004a2e1615,0x6000512f1615,0x5100442f1614,0x59004c301614,0x4d0041301713,0x46003b311712,0x3e0035321711,0x290022321710,0x1f001833170f,0x12000c34170e,0xe000935170d,0xa000635170c,0xa000636170c,0x5000336170b,0x8000637180a,0x30002381809,0x391808,0x391807,0x3a1806,0x3b1805,0x3c1804,0x3c1803,0x3d1802,0x3e1800,0x3f1900,0x401900,0x200020411901,0x260026411902,0x360036421903,0x3d003c421904,0x4a0049431905,0x560054441906,0x5d005b441907,0x680065451908,0x80007b461a0b,0x8a0085471a0c,0x91008a471a0d,0x980090471a0e,0x9b0093481a0e,0xa20099481a0f,0xa8009f481a10,0xb200a7491a11,0xb900ac491a12,0xc000b2491a13,0xc700b7491a14]
  | 16 => #[0xd000bf4a1a15,0xce00bd491a15,0xd700c44a1a16,0xd800c64a1b16,0xdf00cb4a1b17,0xe600d04a1b18,0xe400ce491b18,0xec00d3491b19,0xf300d8491b1a,0xfa00dd491b1b,0x10000e1481b1c,0x10800e5481b1d,0x10600e4471b1d,0x10d00e9471b1e,0x10d00ea461c1e,0x10c00e8451c1e,0x11300ed451c1f,0x11200ec441c1f,0x11000ea431c1f,0x10e00e9421c1f,0x10c00e7411c1f,0x10b00e6401c1f,0x10800e43f1c1f,0xfd00dc3e1c1e,0xfc00dc3d1d1e,0xf400d63d1d1d,0xf100d43c1d1d,0xee00d13b1d1d,0xe600cb3b1d1c,0xda00c23a1d1b,0xd100bb3a1d1a,0xce00b8391d1a,0xc500b1391d19,0xb900a6381d18,0xaf009f381d17,0xa60097381d16,0x9d008f381d15,0x930087381d14,0x8a007f381d13,0x800076381d12,0x77006e381e11,0x6c0064381e10,0x61005a381e0f,0x54004f381e0e,0x470042381e0d,0x50004b391e0d,0x42003e391e0c,0x34002f391e0b,0x2f0024391e0a,0x2a00203a1e09,0x24001b3a1e08,0x1e00163b1e07,0xd000a3c1e05,0x750072461e09,0x7f007b471e0a,0x990093491e0d,0xb300aa4b1e10,0xbc00b24c1e11,0xcd00c14d1f13,0xd600c84e1f14,0xdd00ce4e1f15,0xdf00d04f1f15,0xe600d54f1f16,0xef00dc501f17]
  | 17 => #[0xf700e2501f18,0xf800e3511f18,0x10000e9511f19,0x10100ea521f19,0x10800ef521f1a,0x11100f6531f1b,0x11900fa531f1c,0x12000ff531f1d,0x1220100541f1d,0x1290105541f1e,0x1300109541f1f,0x12f0108531f1f,0x12300ff501f1e,0x11f00fc4f1e1e,0x11800f74f1e1d,0x11600f64e1e1d,0x11500f44d1e1d,0x10d00ef4d1e1c,0x10c00ee4c1e1c,0x10400e94c1e1b,0x10200e74b1e1b,0xfb00e24b1e1a,0xf900e04a1e1a,0xf200db4a1e19,0xf000d9491e19,0xe800d4491e18,0xe600d2481e18,0xdf00cc481e17,0xdd00ca471e17,0xd500c4471e16,0xd300c2461e16,0xcb00bc461e15,0xc200b4451e14,0xba00ae451e13,0xb800ac441e13,0xb000a5441e12,0xa6009c431e11,0x9e0096431e10,0x94008c421e0f,0x8c0085421e0e,0x84007e421e0d,0x81007b411e0d,0x790074411e0c,0x70006c411e0b,0x680065411e0a,0x5b0059401e09,0x530050401e08,0x470045411d06,0x4f004d411d07,0x640061421d09,0x6c0068421d0a,0x770073431d0b,0x7f007a431d0c,0x8a0084441d0d,0x91008a441d0e,0x9c0094451d0f,0xa3009a451d10,0xa6009d461d10,0xad00a3461d11,0xb400a9461d12,0xb700ab471d12,0xbe00b1471d13,0xbd00b0471c13,0xc700b8481c14]
  | 18 => #[0xd000c0491c15,0xd700c5491c16,0xd900c74a1c16,0xe000cd4a1c17,0xe200ce4b1c17,0xea00d44b1c18,0xec00d54c1c18,0xf300db4c1c19,0xf500dc4d1c19,0xfc00e14d1c1a,0xfe00e34e1c1a,0x10700e94f1c1b,0x10f00ef501c1c,0x11800f5511c1d,0x11700f2511b1d,0x12b00ff551b1f,0xe700d04f1917,0xbc00ae4b1812,0xb200a64a1811,0x7f007a46180b,0x75007045180a,0x440042421705,0x3e1603,0x3d1605,0x3c1607,0x1f001c3c1608,0x31002e3b160a,0x3f003b3b160b,0x4a00443b150c,0x55004e3b150d,0x5800513a150e,0x63005a3a150f,0x6c00633a1510,0x76006b3a1511,0x8400783b1512,0x8d007f3b1513,0x9600863b1514,0x9400843b1414,0x9c008a3b1415,0xa400903b1416,0xa900943c1416,0xb1009a3c1417,0xb800a03c1418,0xbc00a33d1418,0xc400a83d1419,0xcf00b13e141a,0xcd00ad3e131a,0xd400b23e131b,0xd800b53f131b,0xdf00b93f131c,0xe200bb40131c,0xe900bf40131d,0xeb00c141131d,0xed00c242131d,0xf200c242121e,0xf400c343121e,0x10100c748111f,0x10300c849111f,0x10500c94a111f,0xfe00c64a111e,0xfd00c24b101e,0xf700c04b101d,0xf900c14c101d,0xf200bf4c101c]
  | 19 => #[0xec00bd4c101b,0xea00b74c0f1b,0xe300b54c0f1a,0xdf00b44d0f19,0xdd00b34c0f19,0xd700b04c0f18,0xd100ae4c0f17,0xcb00ab4c0f16,0xc900a74c0e16,0xc300a44c0e15,0xbd00a14c0e14,0xb5009c4b0e13,0xaf00994b0e12,0xa100904a0e10,0xa0008d4a0d10,0x910084490d0e,0x830079480d0c,0x4c0049440c05,0x310813,0x230011300815,0x2900152f0816,0x3c00232f0817,0x4100242f0718,0x36001b2e0718,0x4600262e0719,0x53002f2e071a,0x5e00362e071b,0x5f00322e061c,0x6a00372e061d,0x7900402f061e,0x6e00342f051e,0x74003830051e,0x7c003b30051f,0x84003734041f,0x89003935041f,0x7a002c36031e,0x7f002d37031e,0x7e002d38031d,0x83002f39031d,0x7200203a021c,0x7300203b021b,0x7700213c021b,0x7300213c021a,0x7800213d021a,0x7300213d0219,0x5e00113d0119,0x5f00113e0118,0x5c00113e0117,0x6100113f0117,0x5e00113f0116,0x600011400115,0x400014,0x200020410013,0x200020410012,0x200020410011,0x200020410010,0x2d002d42000f,0x2d002d42000e,0x2d002d42000d,0x2d002d42000c,0x2d002d42000b,0x2d002d42000a,0x2d002d420009,0x2d002d420008]
  | 20 => #[0x2d002d420007,0x200020410003,0x3c0104,0x3b0106,0x390209,0x38020a,0x37020c,0x36020d,0x35020e,0x35020f,0x34030f,0x330310,0x330311,0x320312,0x310313,0x300314,0x2f0415,0x2e0416,0x2d0417,0x2c0418,0x67003a29081e,0x6a00412a091d,0x65003f2b091c,0x60003c2c091b,0x6200412d0a1a,0x5d003f2e0a19,0x58003c2f0a18,0x600043300a18,0x54003a300a17,0x5b0041310a17,0x4f0037310a16,0x50003b320b15,0x4c0039330b14,0x480036340b13,0x450034350b12,0x410032360b11,0x330026360b10,0x420035370c10,0x3f0034380c0f,0x310027380c0e,0x2f0026390c0d,0x2e00263a0c0c,0x1c00153a0c0b,0x1c00173b0c0a,0x3c0d08,0x3d0d06,0x3f0e02,0x4900443f0f09,0x51004c3f0f0a,0x5900533f0f0b,0x6100593f0f0c,0x6a00623f100d,0x64005b3e100d,0x6c00623e100e,0x7400693e100f,0x76006a3d1010,0x7e00703d1011,0x79006b3c1011,0x8100723c1012,0x8400733b1013,0x8e007c3b1114,0x92007e3a1115,0x9a00843a1116,0x960080391116]
  | 21 => #[0x9e0086391117,0x9a0082381117,0xa20088381118,0x9e0084371118,0xa7008a371119,0xa9008e371219,0xad009036121a,0xa9008d35121a,0xb2009335121b,0xae008f34121b,0xb3009233121c,0xb8009532121d,0xb4009131121d,0xb7009531131d,0xbd009830131e,0xb900952f131e,0xbe00982e131f,0xbb00952d131f,0xb600922b141f,0xb2008f2a141f,0xa800872a141e,0xab008b2a151e,0xa000832a151d,0x95007a2a151c,0x8a00712a151b,0x8600702b161a,0x7a00662b1619,0x2e002d411903,0x51004f431906,0x870081461a0c,0x9f0096471a0f,0xa6009c471a10,0xaf00a4481a11,0xb600aa481a12,0xbd00af481a13,0xd400c2481b16,0xdb00c7481b17,0xe200cc481b18,0xea00d2481b19,0xe800d0471b19,0xef00d5471b1a,0xf700da471b1b,0xf500d8461b1b,0xfc00de461b1c,0x10a00e7441c1e,0x10800e5431c1e,0xf600d73b1d1e,0xf400d43a1d1e,0xeb00ce3a1d1d,0xe800cc391d1d,0xdf00c5391d1c,0xdc00c2381d1c,0xd300bc381d1b,0xd000b8371d1b,0xc700b1371d1a,0x6b0062361e11,0x66005e371e10,0x590053371e0f,0x4c0046371e0e,0x3d0038371e0d,0x380033381e0c,0x340027381e0b,0x2a0020391e09,0x450044431e04]
  | 22 => #[0x630061451e07,0xa3009c4a1e0e,0xac00a44b1e0f,0xc600ba4d1e12,0x11000f4521f1b,0x1270103531f1e,0x12100fe4f1f1e,0x11e00fa4e1e1e,0x11c00f94d1e1e,0x11300f34c1e1d,0x10a00ec4b1e1c,0x10800eb4a1e1c,0x10000e64a1e1b,0xff00e4491e1b,0xf700df491e1a,0xf500dd481e1a,0x670064411c0a,0x73006f421c0b,0x7b0076421c0c,0x83007d421c0d,0x860080431c0d,0x8d0086431c0e,0x95008d431c0f,0x980090441c0f,0x9f0096441c10,0xa9009f451c11,0xb100a5451c12,0xf000d74b1b19,0xf900dd4c1b1a,0x10200e44d1b1b,0x10300e54e1b1b,0x10b00ea4e1b1c,0x10c00eb4f1b1c,0x11400ef4f1b1d,0x11e00f5521a1e,0x12500f8521a1f,0x12700f9531a1f,0x12100f555191e,0x11f00f454191e,0x11900f054191d,0x11200ed54191c,0x11000eb53191c,0x10900e853191b,0xf800db521819,0xf700da511819,0xf000d6511818,0xee00d4501818,0xe700d0501817,0xdf00c94f1816,0xd800c54f1815,0xd600c34e1815,0xcf00be4e1814,0xcd00bc4d1814,0xc700b74d1813,0xbd00af4c1712,0xb400a74b1711,0xab00a04a1710,0xa5009b4a170f,0xa2009849170f,0x9b009349170e,0x95008e49170d,0x92008b48170d,0x8b008548170c,0x88008247170c]
  | 23 => #[0x82007d47170b,0x78007346170a,0x6d006a451709,0x670064451708,0x62005f441608,0x5c0059441607,0x550053441606,0x50004e431606,0x490048431605,0x3c003b421604,0x2d002d411603,0x260026411602,0xd000d401601,0x401600,0x3f1600,0x3e1501,0x3e1502,0x3d1503,0x3d1504,0x3c1505,0x3c1506,0x3b1507,0x3b1508,0x1e001a3b1509,0x3a1509,0x20001c3a150a,0x31002c3a140b,0x3f00393a140c,0x4b00453a140d,0x42003b39140d,0x4f004739140e,0x5a005139140f,0x65005a391410,0x6f0063391411,0x78006b391412,0x800071391313,0x890078391314,0x91007f391315,0x9e008a3a1316,0xa700903a1317,0xaf00963a1318,0xb3009a3b1318,0xb8009c3b1219,0xc000a13b121a,0xc400a43c121a,0xcb00a93c121b,0xcf00ac3d121b,0xd600b03d121c,0xda00b33e121c,0xe100b73e121d,0xe100b53f111d,0xec00ba40111e,0xed00bb41111e,0xf400be41111f,0xf600c042111f,0xf800c143111f,0xf500bb43101f,0xf700bd44101f,0xf900be45101f,0xfb00bf46101f,0xfd00c047101f,0xfa00b9470f1f,0xf300b8470f1e,0xf500b9480f1e]
  | 24 => #[0xf700ba490f1e,0xf000b8490f1d,0xf200b94a0f1d,0xec00b74a0f1c,0xe900b14a0e1c,0xe300af4a0e1b,0xe500b04b0e1b,0xdf00ae4b0e1a,0xd900ac4b0e19,0xd300aa4b0e18,0xd100a44b0d18,0xcb00a24b0d17,0xc500a04b0d16,0xbf009e4b0d15,0xb9009b4b0d14,0xb100974a0d13,0xaf00924a0c13,0xa900904a0c12,0xa4008d4a0c11,0xa1008b490c11,0x9b0088490c10,0x960084490c0f,0x8d007e480c0e,0x88007b480c0d,0x7f0074470c0c,0x7d0072470b0c,0x78006e470b0b,0x6f0067460b0a,0x6a0063460b09,0x65005f450b09,0x60005b450b08,0x5b0056450b07,0x560052440b07,0x50004d440b06,0x450042430a05,0x40003e430a04,0x330032420a03,0x240024410a02,0x200020410a01,0x400a00,0x3f0a00,0x3e0a00,0x3e0901,0x3d0902,0x3c0903,0x3c0904,0x3b0905,0x3a0906,0x390907,0x390808,0x380809,0x37080a,0x36080b,0x36080c,0x35080c,0x35080d,0x34080e,0x33080f,0x33070f,0x320710,0x320711,0x310712,0x300713,0x300714]
  | 25 => #[0x2f0714,0x2f0615,0x2e0616,0x2e0617,0x1100032d0618,0x2e00122d0619,0x1600042d0519,0x2f00112d051a,0x3f001a2d051b,0x3300132c051b,0x43001b2c051c,0x48001b2d041d,0x3e00152c041d,0x5300202d041e,0x5b00242e041e,0x6400282e041f,0x52001a2e031f,0x59001d2f031f,0x60002030031f,0x66002331031f,0x50001431021f,0x57001632021f,0x5d001833021f,0x56001733021e,0x5d001934021e,0x43000a35011e,0x3d000935011d,0x45000b36011d,0x4b000d37011d,0x46000c37011c,0x4d000d38011c,0x48000d38011b,0x39001b,0x3a001a,0x3b0019,0x3b0018,0x3c0018,0x3c0017,0x3d0017,0x3d0016,0x3e0015,0x320020410107,0x2e0020410106,0x2b0020410105,0x270020410104,0x14000e400103,0xe000c400102,0x80007400101,0x400200,0x3f0200,0x3f0201,0x3e0202,0x3d0203,0x3d0204,0x3c0305,0x3c0306,0x3b0307,0x3b0308,0x3a0308,0x3a0309,0x39030a,0x38030b,0x38040c,0x37040d]
  | 26 => #[0x36040e,0x36040f,0x35040f,0x350410,0x340410,0x340411,0x330412,0x320513,0x310514,0x300515,0x2f0516,0x2e0517,0x1b00082c0619,0x24000c2b061a,0x2b000f2a061b,0x3b001c2a071b,0x4b00262a071c,0x41001f29071c,0x74004628091f,0x700047280a1e,0x6b0044290a1d,0x5e003b290a1c,0x6500412a0a1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x6100422c0b1a,0x5c003f2d0b19,0x56003c2e0b18,0x5c00422e0c18,0x57003f2f0c17,0x52003c300c16,0x4d0039310c15,0x480036320c14,0x430033330c13,0x430035340d12,0x3f0032350d11,0x2f0023350d10,0x3b002f360d10,0x2a0020360d0f,0x38002d370d0f,0x26001d370d0e,0x370d0d,0x23001b380d0d,0x60002380e0c,0x24001e390e0c,0x390e0b,0x3a0e0a,0x3b0e09,0x3b0e08,0x3c0e07,0x3c0e06,0x3d0e05,0x3d0f04,0x3e0f04,0x3e0f03,0x3e0f02,0x3f0f01,0x3f0f00,0x400f00,0xd000c400f01,0x170017401002,0x210020401003]
  | 27 => #[0x290028401004,0x320030401005,0x3a0038401006,0x430040401007,0x4a0047401008,0x52004e401009,0x5a005440100a,0x5b005640110a,0x62005c40110b,0x6a006340110c,0x71006940110d,0x73006a3f110e,0x7b00703f110f,0x8300763f1110,0x7d00713e1110,0x8500773e1111,0x8700793e1211,0x8e00803e1212,0x8a007b3d1212,0x9200813d1213,0x9900873d1214,0x9d00893c1215,0xa5008f3c1216,0xa1008b3b1216,0xa900913b1217,0xa5008d3a1217,0xad00933a1218,0xab0092391318,0xb30098391319,0xb8009b38131a,0xb4009737131a,0xbc009d37131b,0xb9009a36131b,0xc100a036131c,0xbd009c35131c,0xc800a635141d,0xc500a334141d,0xc100a033141d,0xca00a533141e,0xc700a232141e,0xc3009f31141e,0xcc00a531141f,0xc900a230141f,0xc800a32f151f,0xc400a02e151f,0xc1009d2d151f,0xbd00992c151f,0xb600962c161e,0xb200922b161e,0xa7008b2b161d,0x9d00822b161c,0x94007d2b171b,0x8e00782c171a,0x82006e2c1719,0x7600642c1718,0x7c00692d1718,0x6f005f2d1717,0x6900592e1716,0x5b004d2e1715,0x6200542f1715,0x5400472f1714,0x5c004f301714,0x4f0044301813,0x48003e311812]
  | 28 => #[0x410038321811,0x2d0025321810,0x23001c33180f,0x1a001234180e,0x16000f35180d,0x12000c35180c,0x12000c36180c,0xd000936180b,0x10000b37190a,0xa0007381909,0x40003391908,0x391907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1902,0x3e1901,0x3e1900,0x401a00,0x200020411a01,0x260026411a02,0x360036421a03,0x3d003c421a04,0x4a0049431a05,0x560055441a06,0x5d005b441a07,0x680066451a08,0x6f006c451a09,0x790075461a0a,0x990091471b0e,0x9b0094481b0e,0xa2009a481b0f,0xa900a0481b10,0xb300a8491b11,0xba00ae491b12,0xc100b3491b13,0xc800b9491b14,0xd100c04a1b15,0xcf00be491b15,0xed00d5491c19,0xf400db491c1a,0xfc00e0491c1b,0x10200e3481c1c,0x10900e8481c1d,0x10700e6471c1d,0x10f00eb471c1e,0x11200ed431d1f,0x11000ec421d1f,0x10e00ea411d1f,0x10c00e9401d1f,0x10a00e63f1d1f,0xff00df3e1d1e,0xc700b3391e19,0xba00a8381e18,0xb100a1381e17,0xa80099381e16,0x9e0091381e15,0x950089381e14,0x8b0080381e13,0x810077381e12,0x7c0078461f0a,0x7f007c471f0a,0x860082471f0b]
  | 29 => #[0x90008b481f0c,0x970091481f0d,0x9a0094491f0d,0xa1009a491f0e,0xaa00a34a1f0f,0xb400ab4b1f10,0xbb00b14b1f11,0xbd00b34c1f11,0xc400b94c1f12,0x12d0105531e1f,0x12c0104521e1f,0x12a0103511e1f,0x12100fd501e1e,0x630060401d0a,0x5b0058401d09,0x520050401d08,0x1c001c3f1d04,0x400043f1d03,0x3f1d02,0x3f1d01,0x6b0068421c0a,0x770072431c0b,0x7e0079431c0c,0x890083441c0d,0x900089441c0e,0x9b0093451c0f,0xa20099451c10,0xa5009c461c10,0xac00a2461c11,0xb300a8461c12,0xb600aa471c12,0xea00d44c1b18,0xf100d94c1b19,0xf300da4d1b19,0xfa00df4d1b1a,0xfc00e14e1b1a,0x10500e74f1b1b,0x10e00ed501b1c,0x12000f6531a1e,0xe500ce4f1817,0xc400b54c1813,0xbb00ac4b1712,0xb200a54a1711,0x7e007946170b,0x74007045170a,0x430042421605,0x3e1503,0x3d1505,0x3c1507,0x1d001b3c1508,0x30002c3b150a,0x3d00383b140b,0x4900433b140c,0x54004d3b140d,0x57004f3a140e,0x6100583a140f,0x6b00613a1410,0x7400693a1411,0x8300763b1412,0x8a007b3b1313,0x9200813b1314,0x9a00883b1315,0xa3008e3b1316,0xa700923c1316]
  | 30 => #[0xaf00973c1317,0xb6009d3c1318,0xba00a03d1318,0xc000a23d1219,0xcb00aa3e121a,0xd200ae3e121b,0xd500b13f121b,0xdd00b53f121c,0xe000b840121c,0xe700bb40121d,0xe900bd41121d,0xe600b841111d,0xe800ba42111d,0xef00bd42111e,0xf100be43111e,0xfa00c244111f,0xfe00c148101f,0x10000c249101f,0xff00bc4a0f1f,0xf900bb4a0f1e,0xfa00bc4b0f1e,0xf400ba4b0f1d,0xf600bb4c0f1d,0xf000b94c0f1c,0xed00b34c0e1c,0xe700b14c0e1b,0xe100af4c0e1a,0xdd00af4d0e19,0xdb00ae4c0e19,0xd500ab4c0e18,0xd300a64c0d18,0xcd00a44c0d17,0xc700a24c0d16,0xc100a04c0d15,0xbb009d4c0d14,0xb300994b0d13,0xb100944b0c13,0xac00924b0c12,0x9e008a4a0c10,0x900081490c0e,0x820077480c0c,0x810075480b0c,0x4b0048440a05,0x310713,0x300615,0x2f0616,0x22000d2f0617,0x3600192f0618,0x2800102e0618,0x3a001b2e0619,0x2a000f2e0519,0x3b00192e051a,0x4900202e051b,0x5400272e051c,0x50001f2e041d,0x6100282f041e,0x68002b30041e,0x6c002532031f,0x71002733031f,0x63001a34021f,0x68001c35021f,0x68001c36021e,0x6d001e37021e,0x50000d37011e]
  | 31 => #[0x52000e38011d,0x57000f39011d,0x59000f3a011c,0x5a00103b011b,0x3b001b,0x3c001b,0x3c001a,0x3d001a,0x3d0019,0x3e0018,0x3e0017,0x3f0017,0x3f0016,0x400015,0x3a002d420107,0x230020410103,0x3e0201,0x3c0204,0x3b0306,0x390309,0x38030a,0x37040c,0x36040d,0x35040e,0x34040f,0x330410,0x330411,0x320412,0x310513,0x300514,0x2f0515,0x2e0516,0x2d0517,0x2c0618,0x76004c290a1e,0x7100492a0a1d,0x6c00472b0a1c,0x72004e2b0b1c,0x6d004b2c0b1b,0x6800482d0b1a,0x6300462e0b19,0x5e00432f0b18,0x6300492f0c18,0x6a004f300c18,0x5e0046300c17,0x65004c310c17,0x590043310c16,0x550040320c15,0x51003e330c14,0x4d003b340c13,0x4c003d350d12,0x49003b360d11,0x450039370d10,0x420037380d0f,0x35002b380d0e,0x32002a390d0d,0x33002c3a0e0c,0x23001d3a0e0b,0x22001d3b0e0a,0xa00073c0e08,0x3d0e06,0x3f0f02,0x4a00453f1009,0x52004d3f100a]
  | 32 => #[0x53004e3f110a,0x5c00553f110b,0x64005c3f110c,0x6c00633f110d,0x65005d3e110d,0x6d00643e110e,0x75006b3e110f,0x78006c3d1110,0x8000723d1111,0x7c00703c1211,0x8500763c1212,0x8800783b1213,0x90007f3b1214,0x9400813a1215,0x9c00873a1216,0x980083391216,0xa00089391217,0x9c0085381217,0xa5008c381218,0xa3008b371318,0xab0091371319,0xb0009436131a,0xac009035131a,0xb5009635131b,0xb1009334131b,0xb6009633131c,0xbe009c32141d,0xba009931141d,0xbf009c30141e,0xbc00992f141e,0xb900962b151f,0xb500932a151f,0xae008f2a161e,0xa300872a161d,0x98007e2a161c,0x8d00752a161b,0x8900732b171a,0x7d00692b1719,0x2e002d411a03,0x510050431a06,0x640061441a08,0x760072451a0a,0xa00097471b0f,0xa7009d471b10,0xb000a5481b11,0xb700ab481b12,0xbe00b1481b13,0xc500b7481b14,0xcd00bc481b15,0xeb00d4481c19,0xe900d2471c19,0xf100d7471c1a,0xf800dc471c1b,0xf600db461c1b,0xfe00e0461c1c,0x10400e3451c1d,0x10200e2441c1d,0x10700e43e1d1f,0x10400e23d1d1f,0x10200df3c1d1f,0xf900da3c1d1e,0xbf00ac371e19,0xb200a1361e18,0xa90099361e17]
  | 33 => #[0x9f0091361e16,0x950088361e15,0x8b0080361e14,0x810076361e13,0x76006d361e12,0xa4009d4a1f0e,0xad00a54b1f0f,0xc600bb4d1f12,0x1290101501e1f,0x12701004f1e1f,0x5d00593f1d0a,0x5300513f1d09,0x4a00483f1d08,0x40003e3f1d07,0x3600343f1d06,0x2a00293f1d05,0x3f1c00,0x401c00,0xe000e401c01,0x190019401c02,0x240023401c03,0x2e002d401c04,0x370036401c05,0x40003f401c06,0x490047401c07,0x570055411c08,0x5f005c411c09,0x9e0095441b10,0xa9009e451b11,0xb000a4451b12,0xba00ac461b13,0xc100b2461b14,0xc300b4471b14,0xca00ba471b15,0xdd00c9491b17,0xf700db4c1a1a,0x10000e14d1a1b,0x10200e34e1a1b,0x10900e74e1a1c,0x10b00e94f1a1c,0x11200ed4f1a1d,0x11400ee501a1d,0x11b00f2501a1e,0x11c00f3511a1e,0x12500f653191f,0x12600f754191f,0x12800f855191f,0x11e00f054181e,0x11700ed54181d,0x11000ea54181c,0x10e00e853181c,0x10800e553181b,0xff00df52181a,0xf700d9521719,0xf500d7511719,0xef00d3511718,0xed00d2501718,0xe600ce501717,0xde00c74f1716,0xd700c34f1715,0xd500c14e1715,0xce00bc4e1714,0xcc00ba4d1714,0xc600b64d1713]
  | 34 => #[0xbc00ad4c1612,0xb300a64b1611,0xaa009f4a1610,0xa4009a4a160f,0xa1009749160f,0x9b009249160e,0x94008d49160d,0x91008a48160d,0x8b008448160c,0x88008147160c,0x81007c47160b,0x77007346160a,0x6d0069451609,0x660063451608,0x62005f441508,0x5b0059441507,0x550053441506,0x50004e431506,0x490048431505,0x3c003b421504,0x2d002c411503,0x260026411502,0xd000d401501,0x401500,0x3f1500,0x3f1400,0x3e1401,0x3e1402,0x3d1403,0x3d1404,0x3c1405,0x3c1406,0x3b1407,0x3b1408,0x1c00183b1409,0x3a1309,0x1b00173a130a,0x2f002a3a130b,0x3d00373a130c,0x4a00433a130d,0x40003939130d,0x4d004539130e,0x58004f39130f,0x630058391310,0x6b005f391211,0x750067391212,0x7e006e391213,0x870076391214,0x8f007d391215,0xae00933b1118,0xb600983b1119,0xbe009d3b111a,0xc200a03c111a,0xc900a53c111b,0xcc00a83d111b,0xd400ac3d111c,0xd500aa3e101c,0xdc00ad3e101d,0xdf00b03f101d,0xe900b540101e,0xeb00b641101e,0xf200b941101f,0xf100b4420f1f,0xf200b5430f1f]
  | 35 => #[0xf400b6440f1f,0xf600b7450f1f,0xf800b8460f1f,0xf500b2460e1f,0xf700b3470e1f,0xf000b1470e1e,0xf200b2480e1e,0xf400b3490e1e,0xee00b1490e1d,0xeb00aa490d1d,0xed00ab4a0d1d,0xe600aa4a0d1c,0xe000a84a0d1b,0xe200a94b0d1b,0xda00a14b0c1a,0xd400a04b0c19,0xce009e4b0c18,0xc8009d4b0c17,0xc2009b4b0c16,0xbd00994b0c15,0xbb00934b0b15,0xb500914b0b14,0xad008e4a0b13,0xa7008b4a0b12,0xa200894a0b11,0x9f0087490b11,0x9a0084490b10,0x980080490a10,0x93007d490a0f,0x8a0078480a0e,0x850075480a0d,0x7c006f470a0c,0x77006c470a0b,0x6e0065460a0a,0x690061460a09,0x64005d450a09,0x5e0058450908,0x590054450907,0x54004f440907,0x4f004b440906,0x440041430905,0x3f003d430904,0x330032420903,0x240023410902,0x200020410801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3c0803,0x3c0804,0x3b0805,0x3b0705,0x3a0706,0x390707,0x390708,0x380709,0x37070a,0x36070b,0x36060c,0x35060c,0x35060d,0x34060e]
  | 36 => #[0x33060f,0x320610,0x320611,0x310512,0x300513,0x2f0514,0x2d0419,0xf00022d041a,0x2b000c2d041b,0x1800042c041b,0x2c031c,0x31000c2d031d,0x2200062c031d,0x3f00122d031e,0x1400012d021e,0x2800062e021e,0x36000a2e021f,0x40000e2f021f,0x2f011f,0xf000030011f,0x23000331011f,0x30000632011f,0x33001f,0x33001e,0x34001e,0x35001e,0x35001d,0x36001d,0x37001d,0x37001c,0x38001c,0x38001b,0x4a002241020b,0x45002241020a,0x400022410209,0x3c0022410208,0x370022410207,0x320022410206,0x2e0021410205,0x2b0026410304,0x180016400303,0x110010400302,0xa0009400301,0x400300,0x3f0300,0x3f0401,0x3e0402,0x3d0403,0x3d0404,0x3c0405,0x3c0406,0x3b0407,0x3b0408,0x3a0408,0x3a0509,0x39050a,0x38050b,0x38050c,0x37050d,0x36050e,0x36050f,0x35060f,0x350610,0x340610]
  | 37 => #[0x340611,0x330612,0x320613,0x310614,0x100004300715,0x1a00092f0716,0x21000d2e0717,0x2f00152c0719,0x5a003329081d,0x68003e28091e,0x7b004e280a1f,0x820056280b1f,0x77004e280b1e,0x770052290c1d,0x6b004a290c1c,0x72004f2a0c1c,0x6500462a0c1b,0x6c004c2b0c1b,0x6000432b0c1a,0x6700492c0c1a,0x6c004f2c0d1a,0x66004b2d0d19,0x6100482e0d18,0x5b00452f0d17,0x560041300d16,0x550043310e15,0x50003f320e14,0x4b003c330e13,0x470039340e12,0x430036350e11,0x330028350e10,0x3f0033360e10,0x2e0025360e0f,0x3e0034370f0f,0x2e0026370f0e,0x160010370f0d,0x2a0023380f0d,0x11000b380f0c,0x280021390f0c,0xc0007390f0b,0x900053a0f0a,0xa00073b0f09,0x3b0f08,0x3c1007,0x3c1006,0x3d1005,0x3d1004,0x3e1004,0x3e1003,0x3e1002,0x3f1001,0x3f1000,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x210020401103,0x2a0029401104,0x330031401105,0x3b0039401106,0x430040401107,0x440041401207,0x4c0049401208,0x540050401209]
  | 38 => #[0x5c005740120a,0x63005d40120b,0x6b006440120c,0x73006a40120d,0x75006b3f120e,0x7c00723f120f,0x8400783f1210,0x8000753e1310,0x88007b3e1311,0x9000823e1312,0x8b007d3d1312,0x9300833d1313,0x9b008a3d1314,0x9f008c3c1315,0xad00973b1417,0xad0095391418,0xb5009b391419,0xba009e38141a,0xb6009b37141a,0xbf00a137141b,0xbb009d36141b,0xc300a336141c,0xc200a335151c,0xcb00a935151d,0xc700a634151d,0xc400a333151d,0xcd00a933151e,0xc900a632151e,0xc600a331151e,0xcf00a931151f,0xcb00a630151f,0xce00aa30161f,0xcb00a72f161f,0xc700a42e161f,0xc300a02d161f,0xc0009d2c161f,0xb800992c171e,0xb400962b171e,0xaa008e2b171d,0x9f00862b171c,0x9700802b181b,0x90007b2c181a,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x520047301913,0x4b0041311912,0x43003b321911,0x300028321910,0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x15000e36190b,0x12000c381a09,0xc0008391a08,0x50003391a07]
  | 39 => #[0x3a1a06,0x3b1a05,0x3c1a04,0x3c1a03,0x3d1a02,0x3e1a01,0x3e1a00,0x3f1a00,0x370036421b03,0x3d003d421b04,0x4b004a431b05,0x570055441b06,0x5e005b441b07,0x690066451b08,0x6f006c451b09,0x7a0076461b0a,0x81007c461b0b,0x8b0085471b0c,0x92008b471b0d,0xb400a9491c11,0xbb00af491c12,0xc200b4491c13,0xc900ba491c14,0xd200c24a1c15,0xe600d0491c18,0x10300e5481d1c,0x10b00ea481d1d,0x10900e9471d1d,0x11100ee471d1e,0x10f00ec461d1e,0x10d00eb451d1e,0x11500f0451d1f,0x11300ee441d1f,0xfe00de3d1e1e,0xf500d93d1e1d,0xf300d63c1e1d,0xf000d33b1e1d,0xe700cd3b1e1c,0xdb00c43a1e1b,0xd300bd3a1e1a,0xcf00ba391e1a,0x3f1f00,0x401f00,0xe000e401f01,0x270027411f02,0x370037421f03,0x3e003e421f04,0x4c004b431f05,0x530051431f06,0x580056441f06,0x5f005d441f07,0x6a0068451f08,0x750072461f09,0x11700f8531e1c,0x11f00fd531e1d,0x12000fe541e1d,0x1270102541e1e,0x12f0106541e1f,0xc100b3451d14,0xb900ad451d13,0xb700aa441d13,0xaf00a4441d12,0xa5009b431d11,0x9d0095431d10]
  | 40 => #[0x93008b421d0f,0x8b0084421d0e,0x80007a411d0d,0x780073411d0c,0x70006c411d0b,0x40003e401b06,0x490047401b07,0x570054411b08,0x5f005b411b09,0x670063411b0a,0x72006e421b0b,0x7a0075421b0c,0x82007c421b0d,0x85007f431b0d,0x8d0086431b0e,0x94008c431b0f,0x97008f441b0f,0xb900ab461a13,0xc000b1461a14,0xc200b3471a14,0xc900b8471a15,0xdc00c7491a17,0xe500ce4a1a18,0xee00d54b1a19,0x10700e44e191c,0x10900e64f191c,0x11000ea4f191d,0x11200eb50191d,0x11900ef50191e,0x11b00f051191e,0x11c00f152191e,0x12300f552191f,0x12300f253181f,0x12400f354181f,0x12600f555181f,0x11f00f255181e,0x11c00ed54171e,0x11500ea54171d,0x10e00e654171c,0x10d00e553171c,0x10600e253171b,0xfe00dd52171a,0xf500d6521619,0xf400d5511619,0xed00d1511618,0xeb00cf501618,0xe500cb501617,0xdc00c54f1616,0xd600c14f1615,0xd400bf4e1615,0xcd00bb4e1614,0xcb00b94d1614,0xc500b44d1613,0xbb00ab4c1512,0xb200a44b1511,0xa9009d4a1510,0xa300984a150f,0xa0009649150f,0x9a009149150e,0x93008b49150d,0x90008948150d,0x8a008348150c,0x87008047150c,0x81007b47150b]
  | 41 => #[0x77007246150a,0x6c0068451409,0x660062451408,0x61005e441408,0x5b0058441407,0x540052441406,0x4f004d431406,0x490047431405,0x3c003b421404,0x2d002c411403,0x260025411402,0xd000d401401,0x401400,0x401300,0x3f1300,0x3e1301,0x3e1302,0x3d1303,0x3d1304,0x3c1305,0x3c1306,0x3b1207,0x3b1208,0x1700133b1209,0x3a1209,0x1800143a120a,0x2d00283a120b,0x3c00363a120c,0x4800413a120d,0x3e003739120d,0x4b004339120e,0x57004d39120f,0x5f0054391110,0x69005d391111,0x730064391112,0x7c006c391113,0x850073391114,0x8d007a391115,0xa000873a1017,0xa8008c3a1018,0xac00903b1018,0xb400953b1019,0xbb00993b101a,0xbf009c3c101a,0xc700a13c101b,0xc4009c3c0f1b,0xc7009f3d0f1b,0xcf00a33d0f1c,0xd200a53e0f1c,0xd900a83e0f1d,0xdc00ab3f0f1d,0xe600af400f1e,0xe300a9400e1e,0xe500ab410e1e,0xeb00ad410e1f,0xed00ae420e1f,0xef00af430e1f,0xf100b0440e1f,0xf000a9450d1f,0xf100aa460d1f,0xf300ab470d1f,0xed00aa470d1e,0xec00a3480c1e,0xed00a3490c1e]
  | 42 => #[0xe700a2490c1d,0xe900a34a0c1d,0xe300a24a0c1c,0xe000994a0b1c,0xda00994a0b1b,0xdc00994b0b1b,0xd700994b0b1a,0xd100984b0b19,0xcb00974b0b18,0xc8008e4b0a18,0xc3008e4b0a17,0xbe008d4b0a16,0xb8008c4b0a15,0xb3008b4b0a14,0xab00884a0a13,0xa500864a0a12,0xa3007f4a0912,0x9e007e4a0911,0x9b007c490911,0x96007b490910,0x91007949090f,0x89007448090e,0x83007248090d,0x7b006c47090c,0x79006947080c,0x74006647080b,0x6b006046080a,0x66005d460809,0x620059450809,0x5d0056450808,0x580053450807,0x53004e440807,0x4e004a440806,0x440041430805,0x3e003c430704,0x320031420703,0x230023410702,0x200020410701,0x400700,0x3f0700,0x3e0700,0x3e0601,0x3d0602,0x3c0603,0x3c0604,0x3b0605,0x3a0606,0x390607,0x390508,0x380509,0x37050a,0x36050b,0x36050c,0x35050c,0x35050d,0x34050e,0x34040e,0x33040f,0x320410,0x320411,0x310412,0x300413,0x300414,0x2f0414]
  | 43 => #[0x2f0315,0x2e0316,0x2e0317,0x2d0319,0x2d0219,0x2d021a,0x2d021b,0x2c021b,0x2c021c,0x2d011d,0x2c011d,0x2d011e,0x2e011e,0x2e001f,0x2f001f,0x30001f,0x31001f,0x32001f,0x5c0022400210,0x57002240020f,0x5e003140030f,0x5d003141030e,0x58003141030d,0x53003141030c,0x4e003141030b,0x49003041030a,0x440030410309,0x420036410408,0x3c0033410407,0x370030410406,0x31002c410405,0x2c0029410404,0x1a0018400403,0x120011400402,0xa000a400401,0x400500,0x3f0500,0x3f0501,0x3e0502,0x3d0503,0x3d0504,0x3c0605,0x3c0606,0x3b0607,0x3b0608,0x3a0608,0x3a0609,0x39060a,0x38060b,0x38070c,0x37070d,0x36070e,0x36070f,0x35070f,0x350710,0x340710,0x340711,0xb0003330812,0x150008320813,0x1c000c310814,0x4b002c2b091a,0x5900382a0a1b,0x88005d280c1f,0x7d0056280c1e]
  | 44 => #[0x82005c280d1e,0x7d0059290d1d,0x710050290d1c,0x7700562a0d1c,0x7c005b2a0e1c,0x7000522a0e1b,0x7600582b0e1b,0x6a004f2b0e1a,0x7000542c0e1a,0x6b00512d0e19,0x65004d2e0e18,0x64004e2f0f17,0x5e004b300f16,0x590047310f15,0x540043320f14,0x4f0040330f13,0x4a003d340f12,0x49003d351011,0x3a0030351010,0x45003a361010,0x35002c36100f,0x41003737100f,0x31002937100e,0x1c001537100d,0x2e002638100d,0x16001138100c,0x2b002439100c,0x12000d39100b,0x10000b3a100a,0x1400103a110a,0x1400103b1109,0x3b1108,0x3c1107,0x3c1106,0x3d1105,0x3d1104,0x3e1104,0x3e1103,0x3e1102,0x3e1202,0x3f1201,0x3f1200,0x401200,0xd000d401201,0x180017401202,0x210021401203,0x2a0029401204,0x330032401205,0x3c003a401206,0x3c003a401306,0x440042401307,0x4d0049401308,0x550051401309,0x5d005840130a,0x64005f40130b,0x6c006540130c,0x74006c40130d,0x77006e3f140e,0x7f00753f140f,0x87007c3f1410,0x8200773e1410,0x8a007d3e1411,0x9100843e1412,0x8d007f3d1412]
  | 45 => #[0x9500863d1413,0x9d008c3d1414,0xa1008e3c1415,0xaa00973c1516,0xa600933b1516,0xae00993b1517,0xaf0098391518,0xb7009e391519,0xbc00a138151a,0xb8009e37151a,0xc100a437151b,0xbf00a336161b,0xc800aa36161c,0xc500a735161c,0xcd00ad35161d,0xca00aa34161d,0xc600a633161d,0xcf00ad33161e,0xcc00aa32161e,0xc800a731161e,0xd100ad31161f,0xd100ad30171f,0xcd00aa2f171f,0xca00a72e171f,0xc600a42d171f,0xc200a12c171f,0xbb009d2c181e,0xb700992b181e,0xad00912b181d,0xa200892b181c,0x9900832b191b,0x93007e2c191a,0x8700742c1919,0x7b006a2c1918,0x81006f2d1918,0x7400642d1917,0x6e005f2e1916,0x6000532e1915,0x6700592f1915,0x59004d2f1914,0x600054301914,0x4d0043311a12,0x46003d321a11,0x33002b321a10,0x2b0023331a0f,0x28001c341a0e,0x24001a351a0d,0x200017351a0c,0x200017361a0c,0x1c0014361a0b,0x170010371a0a,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b02,0x3e1b01,0x3e1b00,0x3f1b00,0x401b00,0x200020411b01,0x270026411b02,0x5e005c441c07,0x690066451c08]
  | 46 => #[0x70006d451c09,0x7a0077461c0a,0x81007d461c0b,0x8b0086471c0c,0x92008c471c0d,0x990092471c0e,0x9c0095481c0e,0xa3009b481c0f,0xaa00a1481c10,0xda00c94a1d16,0xe200ce4a1d17,0xee00d7491d19,0xf600dd491d1a,0xfd00e2491d1b,0x11300f0431e1f,0x11200ee421e1f,0x11000ed411e1f,0x10e00eb401e1f,0x10c00e93f1e1f,0x10100e13e1e1e,0x350028391f0a,0x2f00243a1f09,0x2a00203a1f08,0x23001b3b1f07,0x1c00153b1f06,0x13000e3c1f05,0x800063c1f04,0x3d1f03,0x3d1f02,0x3e1f01,0xee00db501e17,0xf700e2511e18,0xfe00e7511e19,0x10000e8521e19,0x10700ed521e1a,0x11000f3531e1b,0x10100e54b1d1b,0xf800de4a1d1a,0xf000d94a1d19,0xe500d0481d18,0xde00cb481d17,0xdb00c9471d17,0xd400c3471d16,0xd200c1461d16,0xca00bb461d15,0x63005f401c0a,0x5a0057401c09,0x52004f401c08,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01,0x470045411c06,0x4f004d411c07,0x640061421c09,0xa10098451b10,0xa4009b461b10,0xab00a1461b11,0xb200a6461b12,0xb500a9471b12,0xbc00af471b13,0xd600c4491b16,0xe100cd4b1b17,0xe800d24b1b18]
  | 47 => #[0xfb00de4e1a1a,0x10400e44f1a1b,0x10c00ea501a1c,0x11500ef511a1d,0xe400cc4f1717,0xc300b44c1713,0xb900ab4b1612,0xb100a44a1611,0x7e007846160b,0x74006f45160a,0x430042421505,0x3e1403,0x3d1405,0x3c1407,0x1c00193c1408,0x1900163b1309,0x2d00293b130a,0x3b00363b130b,0x4700413b130c,0x52004b3b130d,0x55004d3a130e,0x6000563a130f,0x69005f3a1310,0x7100653a1211,0x8000713b1212,0x9900853b1215,0xad00943c1217,0xb200973c1118,0xb6009a3d1118,0xbe009f3d1119,0xc800a63e111a,0xd000aa3e111b,0xd300ad3f111b,0xda00b13f111c,0xdd00b340111c,0xdb00af40101c,0xe200b240101d,0xe400b341101d,0xe600b542101d,0xed00b842101e,0xef00b943101e,0xfb00ba480f1f,0xf800b3480e1f,0xfa00b4490e1f,0xfc00b54a0e1f,0xf600b44a0e1e,0xf700b54b0e1e,0xf100b34b0e1d,0xee00ac4b0d1d,0xf000ad4c0d1d,0xea00ac4c0d1c,0xe400aa4c0d1b,0xdc00a24c0c1a,0xd800a24d0c19,0xd600a14c0c19,0xd0009f4c0c18,0xca009e4c0c17,0xc5009c4c0c16,0xbf009a4c0c15,0xbd00944c0b15,0xb700934c0b14,0xaf008f4b0b13,0xaa008d4b0b12,0x9c00864a0b10]
  | 48 => #[0x9b00824a0a10,0x8d007b490a0e,0x800072480a0c,0x4a0047440905,0x2f0417,0x2f0418,0x2e0418,0x2e0419,0x27000b2e041a,0x3800132e041b,0x2e000c2e031c,0x3c00112e031d,0x50001a2f031e,0x35000a2f021e,0x3f000e30021e,0x48001130021f,0x3a000833011f,0x42000a34011f,0x49000b35011f,0x35001f,0x36001e,0x37001e,0x38001d,0x39001d,0x3a001c,0x570020410111,0x540020410110,0x55002d42010f,0x52002d42010e,0x4f002d42010d,0x4b002d42010c,0x48002d42010b,0x4f002d42020b,0x4b002d42020a,0x47002d420209,0x42002d420208,0x3e002d420207,0x260023410303,0x3e0401,0x3c0404,0x3b0406,0x390509,0x38050a,0x37050c,0x36050d,0x35050e,0x35050f,0x34060f,0x330610,0x330611,0x320612,0x310613,0x300614,0x2f0715,0x2e0716,0x2d0717,0x1200042c0718,0x7d0053290b1e,0x7d00572a0c1d,0x7800542b0c1c,0x7200512c0c1b,0x6d004f2d0c1a,0x7200542d0d1a,0x6d00512e0d19]
  | 49 => #[0x68004e2f0d18,0x6e0054300d18,0x63004b300d17,0x690051310d17,0x5e0048310d16,0x5d004a320e15,0x580047330e14,0x540044340e13,0x500041350e12,0x4c003f360e11,0x48003c370e10,0x3b0031370e0f,0x48003e380f0f,0x3b0032380f0e,0x380030390f0d,0x36002f3a0f0c,0x2600203a0f0b,0x2500203b0f0a,0xf000c3c0f08,0x3d1006,0x3f1002,0x4c00483f1209,0x54004f3f120a,0x5d00573f120b,0x65005e3f120c,0x6d00653f120d,0x66005f3e120d,0x6f00663e120e,0x77006c3e120f,0x79006e3d1210,0x7b00703d1310,0x8300773d1311,0x7e00723c1311,0x8600783c1312,0x9600833a1315,0x9a0086391316,0xa5008f391417,0xa0008b381417,0xa90092381418,0xa5008e371418,0xae0094371419,0xb2009736141a,0xae009435141a,0xb7009a35141b,0xb3009634141b,0xb8009933141c,0xbb009d33151c,0xc000a032151d,0xbd009d31151d,0xc200a030151e,0xbe009d2f151e,0xbc009a2b161f,0xb800962a161f,0xb000922a171e,0xa6008a2a171d,0x9b00812a171c,0x9000782a171b,0x8b00762b181a,0x80006c2b1819,0x520050431b06,0x640062441b08,0x760072451b0a,0x880082461b0c,0xb100a7481c11]
  | 50 => #[0xb800ac481c12,0xbf00b2481c13,0xdc00c9481c17,0xe400ce481c18,0xff00e2461d1c,0x10500e6451d1d,0x10400e4441d1d,0x10b00e9441d1e,0x10a00e8431d1e,0xf800d93b1e1e,0xf500d73a1e1e,0xed00d13a1e1d,0xea00ce391e1d,0xe100c7391e1c,0xde00c4381e1c,0xd500be381e1b,0xd200bb371e1b,0xc900b3371e1a,0x450044431f04,0x630061451f07,0x1260101531e1e,0xbc00ae431d14,0xb400a8431d13,0xaa009f421d12,0xa20099421d11,0x9b0092421d10,0x98008f411d10,0x900088411d0f,0x880081411d0e,0x7c0077401d0d,0x74006f401d0c,0x6c0068401d0b,0x460045411b06,0x4e004c411b07,0x630060421b09,0x6b0067421b0a,0x760072431b0b,0x7e0078431b0c,0x880082441b0d,0x900089441b0e,0x9a0092451b0f,0xbb00ad471a13,0xd500c2491a16,0xde00c94a1a17,0xe000cb4b1a17,0xe700d04b1a18,0xe900d24c1a18,0xf000d64c1a19,0xf200d84d1a19,0xf900dd4d1a1a,0x10b00e750191c,0x11400ec51191d,0x11e00f353191e,0x11d00ee55171e,0xe300c94f1617,0xc200b24c1613,0xb800a94b1512,0xb000a24a1511,0x7d007746150b,0x73006e45150a,0x430041421405,0x3e1303,0x3d1305,0x3c1207]
  | 51 => #[0x1800153c1208,0x2b00273b120a,0x3a00343b120b,0x4600403b120c,0x5100493b120d,0x53004b3a120e,0x5e00543a120f,0x66005b3a1110,0x6f00623a1111,0x7e006f3b1112,0x8600763b1113,0x9700823b1115,0xa100893c1016,0xa8008e3c1017,0xb000933c1018,0xb400963d1018,0xbb009b3d1019,0xc600a23e101a,0xcd00a63e101b,0xce00a43f0f1b,0xd500a73f0f1c,0xd800aa400f1c,0xdf00ad400f1d,0xe100ae410f1d,0xe300af420f1d,0xea00b2420f1e,0xe900ad430e1e,0xf300b1450e1f,0xf500ac480d1f,0xf700ac490d1f,0xf900ad4a0d1f,0xf300ac4a0d1e,0xef00a44a0c1e,0xf100a44b0c1e,0xeb00a44b0c1d,0xed00a44c0c1d,0xe700a44c0c1c,0xe4009b4c0b1c,0xde009a4c0b1b,0xd900994c0b1a,0xd500994d0b19,0xd300994c0b19,0xcd00984c0b18,0xcb008f4c0a18,0xc5008e4c0a17,0xc0008e4c0a16,0xba008d4c0a15,0xb5008c4c0a14,0xad00894b0a13,0xa800884b0a12,0xa600814b0912,0x99007d4a0910,0x8c007749090e,0x7e006f48090c,0x7d006b48080c,0x4a0047440805,0x310413,0x300315,0x2f0316,0x2f0317,0x2f0318,0x2e0318,0x2e0319,0x2e0219]
  | 52 => #[0x2e021a,0x2e021b,0x2e021c,0x2e011d,0x2f011e,0x30011e,0x34001f,0x6d0022400214,0x6d0022410213,0x680022410212,0x640022410211,0x600022410210,0x60002d42020f,0x67003242030f,0x62003242030e,0x5d003242030d,0x58003242030c,0x54003242030b,0x4f003242030a,0x4a0031420309,0x48003a420408,0x430038420407,0x270025410403,0x3e0501,0x3c0504,0x3b0606,0x390609,0x38060a,0x37070c,0x36070d,0x35070e,0x34070f,0x330710,0x330711,0x320812,0x1f000c2d0817,0x34001c2c0918,0x880061290d1e,0x82005e2a0d1d,0x7d005a2b0d1c,0x8100602b0e1c,0x7c005d2c0e1b,0x76005a2d0e1a,0x7100562e0e19,0x6c00532f0e18,0x720059300e18,0x6a0054300f17,0x71005a310f17,0x650051310f16,0x60004e320f15,0x5c004b330f14,0x570048340f13,0x530045350f12,0x510045361011,0x4e0043371010,0x4a004038100f,0x3d003538100e,0x3a003339100d,0x3800313a100c,0x2800233a100b,0x2700233b100a,0x2900253b110a,0x1500123c1108,0x3d1106]
  | 53 => #[0x3f1202,0x4d00493f1309,0x5500503f130a,0x5e00583f130b,0x66005f3f130c,0x6e00663f130d,0x6800603e130d,0x7100693e140e,0x7900703e140f,0x7c00723d1410,0x8500783d1411,0x7f00743c1411,0x88007b3c1412,0x8b007d3b1413,0x9800863a1415,0x9e008b391516,0xa60092391517,0xa2008e381517,0xab0094381518,0xa70091371518,0xb00097371519,0xb4009a36151a,0xb1009735151a,0xb9009d35151b,0xb6009a34151b,0xb8009d34161b,0xbd00a033161c,0xc300a332161d,0xbf00a031161d,0xc500a330161e,0xc100a02f161e,0xbf009d2b171f,0xbb009a2a171f,0xb300962a181e,0xa8008d2a181d,0x9e00852a181c,0x92007b2a181b,0x8e00792b191a,0x82006f2b1919,0x2e002e411b03,0x650062441c08,0x770073451c0a,0x880083461c0c,0xa00098471c0f,0xa7009e471c10,0xec00d6481d19,0xea00d4471d19,0xf200d9471d1a,0xfa00df471d1b,0xf800dd461d1b,0x10900e73e1e1f,0x10600e43d1e1f,0x10300e23c1e1f,0xfb00dc3c1e1e,0x2f0024391f09,0x23001b3a1f07,0x13000e3b1f05,0x3c1f03,0x10e00f2521e1b,0x11600f7521e1c,0xf400db481d1a,0xe300ce471d18,0xe100cc461d18,0xd900c7461d17]
  | 54 => #[0xd000bf451d16,0xc600b7441d15,0xbe00b1441d14,0x5c00583f1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3f1c07,0x3500343f1c06,0x2a00293f1c05]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3465 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3456 : ∀ i : Fin 9, validPacked (3456+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3465) : validPacked i := by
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
  have hh := validCert_3456 ⟨i-3456,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,73,576,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x16001600150015001400130013001200110010000f000e000d000d000c000b,0x210020001f001e001e001d001d001c001b001b001a001a0019001900180017,0x28002800280027002700270026002500250025002400240024002300230022,0x2d002c002c002c002c002c002c002b002b002b002b002a002a002a002a0029,0x31003000300030002f002f002f002f002e002e002e002e002e002e002d002c,0x38003800370037003600360035003500340034003400330033003300320032,0x46004500440043004200410040003f003e003e003d003d003c003b003a0039,0x5300520052005100500050004f004e004e004d004c004b004a004900480047,0x5e005d005d005c005b005b005a005900590058005700560055005500540054,0x6900680068006700670066006500650064006400630062006200610060005f,0x720072007200710070006f006f006f006e006e006d006c006b006b006a0069,0x7c007c007c007b007b007b007a007a00790078007800770076007500740073,0x85008500840083008300820082008100810081008000800080007f007e007d,0x8d008d008c008b008b008a0089008800880088008800870086008600850085,0x9300930092009200910091009000900090008f008f008e008e008e008d008d,0x9d009c009c009b009a009a0099009900980098009700970096009500940094,0xa900a900a800a700a700a600a500a500a400a300a200a100a0009f009e009e,0xb500b500b400b400b300b200b100b100b000af00ae00ad00ac00ac00ab00aa,0xc200c100c000c000bf00be00bd00bc00bb00ba00b900b900b800b800b700b6,0xcc00cb00cb00ca00ca00c900c900c800c700c600c500c400c400c300c300c2,0xd400d300d300d200d200d100d100d100d100d000d000d000cf00cf00ce00cd,0xda00da00da00d900d900d900d900d800d800d700d600d500d500d500d500d5,0xe300e300e300e200e100e000e000e000df00de00dd00dd00dd00dc00dc00db,0xee00ed00ec00eb00ea00ea00e900e900e900e800e800e700e600e600e500e4,0xf800f800f700f700f600f500f400f400f300f200f100f000f000ef00ef00ee,0x10401030102010201010101010000ff00fe00fe00fd00fc00fb00fa00fa00f9,0x10f010e010d010c010b010b010a010901090109010801070107010601050105,0x11b011b011a0119011801170117011601150114011301120112011101100110,0x1280127012601250125012401240123012201210120011f011e011d011c011c,0x13001300130012f012e012e012d012c012c012b012b012b012a012a01290129,0x134013301330133013301330133013301330132013201310131013101310130,0x136013501350135013501350135013401340134013401340134013401340134,0xcb013c013b00ce00cf013a013a013901390139013801380137013601360136,0x14b014b014a0149014801470146014501440143014201410140013f013e013d,0x1580157015601550155015401530153015201510150014f014e014d014c014c,0x16101610160015f015f015e00ae00ae00ae015d015c015c015b015a015a0159,0x16e016d016c016b016a016a0169016901680167016601650164016401630162,0x17a01790178017701770176017601750174017401730172017101710170016f,0x186018501840184018301830182018101800180017f017e017d017c017b017b,0x18e018d018d018d018c018c018c018b018a018a018901880187018701870186,0x194019301930193019201910191019101910191019001900190018f018e018e,0x19d019c019b019a019901980198019701970196019601950195019501950194,0x1a801a701a701a601a601a501a401a301a201a101a101a001a0019f019e019d,0x1b401b301b201b201b101b001af01ae01ad01ac01ab01ab01aa01aa01a901a8,0x5201bc00540054005501bb01ba005701b901b901b801b701b601b601b501b5,0x460046004701c2004901c101c0004c01bf01bf004e01be004f005001bd0051,0x1cc01cc01cb01ca01c901c901c801c801c701c701c601c601c501c401c401c3,0x1d401d401d301d301d201d101d101d001d001d001cf01cf01ce01ce01cd01cd,0x1db01db01da01da01d901d901d901d901d801d801d701d601d601d601d501d4,0x1e301e201e101e101e001e001df01df01df01de01dd01dd01dc01dc01dc01db,0x1ea01ea01e901e801e801e701e701e701e601e601e601e501e501e401e301e3,0x1f401f301f201f201f101f101f001f001ef01ef01ef01ee01ee01ed01ec01eb,0x1ff01ff01fe01fd01fd01fc01fb01fa01f901f901f801f701f601f501f501f4,0x1000100000000020802080207020602050204020302030202020102010200,0x21302120212021102100210020f020e020d020c020b020b020a020902090002,0x2200220021f021e021d021c021b021b021a0219021802170216021602150214,0x22a022a02290228022802270227022702260225022402240223022202210221,0x22f022f022e022e022e022e022e022e022d022d022d022d022c022c022c022b,0x2320232023202320231023102310231023002300230023002300230022f022f,0x23a023a02390238023702370236023502350235023402340234023302330233,0x246024502440244024302430242024102400240023f023e023d023c023c023b,0x2510250024f024f024e024e024d024c024c024b024a02490248024802470247,0x25b025b025a02590258025802570256025602550254025402530252]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,36,592,16⟩
def refs1 : Array ℕ := #[0xb0266026502650264026302630262026102610260025f025e025e025d025c,0x267001600150015001400130013001200110010000f000e000d000d000c000b,0x2100210021026f026f026e026e026e026d026d026c026c026b026a02690268,0x275027502740274027402730272002600250025027100240024027000230023,0x277002d002d002d002d002d002d002d002d002c002c002c002c002c02760276,0x27d027d027c027c027b027b027b027b0279027902790279027a027902780277,0x288028702860286028502850284028302820282028102800280027f027e027e,0x296029502940293029202910290028f028e028e028d028c028b028b028a0289,0x2a202a102a102a0029f029f029e029d029c029b029a029901c1029802980297,0x2ab02aa02aa02a902a802a802a702a602a602a502a4005701bb01bb02a302a3,0x2b702b602b602b502b502b402b302b302b202b102b002af02af02ae02ad02ac,0x2c002c002c002bf02be02bd02bd02bd02bc02bc02bb02bb02ba02b902b802b7,0x2c902c902c902c802c802c702c702c702c602c502c502c402c302c302c202c1,0x2d002d002cf02cf02cf02ce02ce02cd02cd02cd02cc02cc02cc02cb02ca02ca,0x2d802d802d702d602d602d602d502d502d402d302d302d202d102d102d102d0,0x2e002df02de02de02dd02dd02dc02dc02dc02db02db02da02da02d902d802d8,0x2eb02ea02ea02e902e802e702e602e502e402e402e302e302e202e202e102e1,0x2f702f702f602f502f502f402f302f202f102f002ef02ee02ed02ed02ec02ec,0x302030203010301030002ff02fe02fe02fd02fc02fb02fb02fa02fa02f902f8,0x30e030d030c030c030b030b030a030903080307030603060305030503040303,0x317031603160315031503140314031303130312031103100310030f030f030e,0x31e031c031c031d031c031b031b031b031b031a031903190318031803170317,0x32503240324032403230322032203220321032103210320031f031f031f031e,0x32c032c032c032b032a03290329032903280327032703260326032503250325,0x33803370336033503340333033203320332033103310330032f032f032e032d,0x341034103400340033f033f033e033e033d033c033b033a033a033903390338,0x10401030102010201010101010000ff00fe00fe00fd00fd0344034303430342,0x3490348034803470346010b0345010901090109010801070107010601050105,0x3550354035303520352035103510350034f034f034e034d034c034b034a034a,0x35f035e035e035d035d035c035c035b035b035a035a03590359035803570356,0x3670366036603650364036403630363036303620362036103600360035f035f,0x369036903690369036903690369013401340368036803680368036803680367,0x36c036b036b036b036b036b036b036a036a036a036a036a036a036903690369,0x37403740373037303720372037103700370036f036e036e036d036c036c036c,0x37d037c037b037a037a03790379037803780377037703760376037503750374,0x38a038a038903880388038703860386038503840383038203810380037f037e,0x3960396039503940394039303920392039203910390038f038e038d038c038b,0x3a103a003a0039f039e039e039d039d039c039b039a039a0399039903980397,0x3ad03ac03ab03aa03aa03a903a903a803a703a603a503a503a403a303a203a2,0x3b903b803b803b703b603b503b503b403b303b303b203b103b003af03ae03ad,0x3c303c203c203c103c103c103c003bf03bf03be03be03bd03bc03bb03ba03ba,0x3c803c803c803c703c703c603c603c603c503c503c503c503c403c403c403c3,0x3ce03ce03cd03cd03cc03cb03cb03ca03ca03ca03ca03c903c903c903c903c8,0x3d903d803d803d703d703d603d503d403d303d203d203d103d103d003cf03ce,0x3e403e303e203e203e101b103e003df03de03dd03dc03dc03db03db03da03d9,0x3ee03ed03ec03ec03eb005503ea005603e903e903e803e703e603e603e503e5,0x3f603f603f500470048004a004a03f403f303f303f203f103f103f003ef03ef,0x401040003ff03ff03fe03fe03fd03fd03fc03fc03fb03fb03fa03f903f803f7,0x40a040a04090409040904080408040704070407040604050404040404030402,0x411041104110410040f040f040e040e040e040d040c040c040c040b040a040a,0x417041704160416041604150415041404140414041304130413041204120412,0x41f041e041d041d041d041c041c041c041b041a041a041a0419041804180417,0x427042604250425042404240423042304220422042204210421042004200420,0x43104310430042f042f042e042d042c042b042b042a04290429042804280427,0x1000100000000020802080207020602060204043404340202043304330432,0x21304360212043502100210020f020e020d020c020b020b020a020902090002,0x43b043b043a021f021d021d0439021b04380219021902170437021602150215,0x445044504440444044404430442044204410440043f043f043e043e043d043c,0x44a044a04490449044904490449044904480448044704470446044604460446,0x23002300230022f022f022f022f022f044b044b044b044b044b044b044b044a,0x454045304530452045104510450044f044f044e044d044d044d044c044c044c,0x4600460045f045f045e045d045c045b045a045a045904580457045604560455,0x46c046b046a046a046904680467046604660465046504640463046304620461,0x25c0000025b025b025a0259025802580006000700070008046e046e046d0251]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨36,37,592,16⟩
def refs2 : Array ℕ := #[0x4720471026502650470046f046f0262026102610260025f025e025e025d025c,0x47e047d047c047b047a047904780477001204760475000f0474047404730472,0x48a048a048904880487048604860485048404830482048104800480047f047f,0x2e002e002e027502750275048e048d048d0026048c048c0271048b048b0270,0x278048f048f048f048f048f048f048f048f002d002d002d002d002d002d002c,0x27d027d027c027c027b027b027b027b027a027a027a027a027a027a02780278,0x288028802860286049002850284028402820282028202800280027f027e027e,0x296029602940294029202910291028f0492028e0491028c003c003c028a028a,0x2a202a102a102a0029f029f0495029d029d029b029a004c01c1049402980493,0x4990498049802a902a8049702a702a6049602a502a4005701bb01bb02a302a3,0x4a204a104a104a004a0049f049e049e049d049d049c049b049b049a02ac02ac,0x4ac04ac04ac04ab04aa04a904a904a904a804a704a604a604a504a404a304a2,0x4b704b604b604b504b404b404b404b304b204b204b104b004b004af04ae04ad,0x4b804b804b802d102d1008600850085008500840084008402ce02ce04b704b7,0x4bf04bf04be04bd04bd04bd04bc04bc04bc04bb04bb04bb04ba04b904b904b9,0x4c804c704c604c604c504c504c304c404c304c204c204c104c104c004bf04bf,0x2eb04cf04cf02e904ce04cd02e502e504cc04cc04cb04cb04ca04ca04c904c9,0x2f702f702f602f504d102f402f302f202f102ef02ef02ee02ed02ed04d004d0,0x302030203010301030002ff02fe02fe02fd02fc02fb02fb02fa02fa02f902f8,0x30e030d030c030c030b030b030a030903080307030603060305030503040303,0x4d804d704d604d504d504d404d4031304d303110311031004d2030f030f030e,0x4dd04dc04dc04dc04dc04db04db04db04db04da04da04da04d904d904d804d8,0x327032703260326032600dc00dc00dc04e004e004e004df04de04de04de04dd,0x4e604e504e504e504e404e404e304e304e304e204e204e204e104e104e10327,0x4f004ef04ee04ee04ed04ec04eb04ea04ea04e904e804e804e704e704e704e6,0x4f804f804f704f704f604f604f504f504f404f304f304f204f204f104f104f0,0x1040103010201020500050004ff04fe04fd04fd04fc04fc04fb04fa04fa04f9,0x3490502034803470346010b010a010901090109010801070107010605010501,0x50a05090508050705070506050603500505034f0504034d034d034b05030503,0x35f0512035e0511051105100510050f050f050e050e050d050d050c050b0357,0x367036603660365036403640363036303630362036203610360036005130513,0x369036903690369036903690369013401340368036803680368036803680367,0x36c0514036b036b036b036b036b036a036a036a036a036a036a036903690369,0x51a051a0519051905180518051805170517037005160516036e05150515036c,0x52505240523052205220521052105200520051f051f051e051e051d051c051b,0x52d052d0389052c052c0387052b052b052a052903840528038205270526037f,0x396039603950394039403930392039203920391052e038f038e038d038d038b,0x5350534053305320531053105300530052f039b039a039a0399039903980397,0x540053f053e053d053d053c053c053b053a053a053905380537053705360536,0x54b054a054a054a054905490548054705460546054505440543054205410541,0x3c5055105510551055005500550054f054f054f054e054e054d054c054b054b,0x5550555055505540554055305530552055205520552055203c603c603c603c6,0x3ce055a0559055903cc05580558055705570557055705560556055605560555,0x3d903d803d803d703d703d603d503d403d303d203d203d103d103d003cf03ce,0x3e403e303e203e203e101b103e003df03de03dd03dc03dc03db03db03da03d9,0x3ee03ed03ec03ec03eb005503ea005603e903e903e803e703e603e603e503e5,0x55d055d03f500470049004a004a004b03f303f3055c03f103f103f003ef055b,0x1cc01cc01cb01cb056205620561056105600560055f055f055e03f803f803f7,0x56b056b056a05690569056805680567056605660565056505640564056301cd,0x414041404130413056d056d056d056d056c01d801d701d601d601d6056b056b,0x1e301e201e101e101e001e001df01df01df01df041604160415041504150414,0x576057605750574057405730573057205710571057105700570056f056e01e3,0x1f401f301f201f201f101f101f001f001ef01ef01ef01ee01ee01ec01ec01ec,0x57e057e0430057d057d057c042c057b057a057a0579057805780577057701f4,0x1000100000000020802080207020602050204043402030202020102010432,0x213043602120435021002100580020e020e020c057f020b020a020902090002,0x43b043b043a021f0583021d0439021b04380582021905810437043702150215,0x584058404440444044404420442044204410440043f043f043e043e043d043c,0x22f022f058505850585058505850585044704470447044704460446022c022c,0x232023202310231023102310230023002300230022f022f022f022f022f022f,0x58d058c058c058b058a058a0589058905890450058805880587023302330586,0x24602450244024402430243024102410240023f023f023e023d058f058e058e,0x2510250024f024f024e024e024d024c024c024b024a02490248024802470247,0x25c0000025b025b025a02590258025802570256025602550254025402530252]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨0,36,608,16⟩
def refs3 : Array ℕ := #[0x5900266026502650264026302630262026102610260025f025e025e025d025c,0x2670267059a059a059905980598059705960595059405930592059205910590,0x59c059c059c059b059b04050405026e026d026d026c026c026b026a02690268,0x5a2027502740274027402730272027205a105a105a0059f059f059e059d059d,0x2770277027702770277027702770277027705a405a405a405a405a405a305a3,0x5a905a905a805a805a705a705a705a705a605a605a605a605a5027902780277,0x5b205b105b005b005af05af05ae05ad05ac05ac05ab02800280028005aa05aa,0x5bf05be05bd05bc05bb05ba05b905b805b705b705b6028d05b505b505b405b3,0x5cc05cb05cb05ca05c905c905c805c705c605c505c405c305c205c105c105c0,0x5d605d505d505d405d305d305d205d105d105d005cf02a405ce05ce05cd05cd,0x5e205e105e105e005e005df05de05de05dd05dc05db05da05da05d905d805d7,0x5ea05ea05ea05e905e805e705e705e705e605e605e505e505e405e405e305e2,0x5f305f305f305f205f205f105f105f105f005ef05ef05ee05ed05ed05ec05eb,0x5fb05fb05fa05fa05fa05f905f905f805f805f705f605f605f605f505f405f4,0x604060306020601060106010600060005ff05ff05ff05fe05fd05fc05fc05fb,0x60c060c060b060b060a06090608060806080607060706060606060506040604,0x6170616061606150614061406130612061106110610060f060e060e060d060d,0x624062406230622062206210620061f061e061d061c061b061a061a06190618,0x62f062f062e062e062d062c062b062b062a0629062806280627062706260625,0x63c063b063a0639063806380637063606350634063306330632063206310630,0x645064406440643064306420642064106410640063f063e063e063d063d063c,0x64d064b064b064c064b064a064a064a064a0649064806480647064706460645,0x65306520652065206510651065106510650064f064f064e064d064d064d064d,0x65b065b065b065a065906580658065806570656065606550655065406540653,0x6660665066406630662066206610661066106600660065f065e065e065d065c,0x341034103400340033f033f033e033e033d033c033b06680668066706670666,0x66c066b066a066a06690101010000ff00fe00fe00fd00fd0344034303430342,0x6760675067506740673067306720671067106710670066f066f066e066d066d,0x68206810680067f067f067e067e067d067c067c067b067a0679067806770677,0x644068b068b068a068a06890689068806880687068706860686068506840683,0x13601360136069106900690068f068e068e068d068d068d068c068c06440644,0x692036a036a036a036a036a036a036a036a036b036b036b036b013501350136,0x694069306930693069306930693069206920692069206920692069206920692,0x69e069d069c069c069b069b069a069906990698069706960695069406940694,0x6a706a606a506a406a406a306a306a206a206a106a106a006a0069f069f069e,0x6b406b406b306b206b206b106b006b006af06ae06ad06ac06ab06aa06a906a8,0x6bf06bf06be06bd06bd06bc06bb06bb06bb06ba06b906b906b806b706b606b5,0x6cb06ca06ca06c906c806c806c706c606c506c406c306c306c206c206c106c0,0x6d806d706d606d506d506d406d406d306d206d106d006cf06ce06cd06cc06cc,0x6e306e206e206e106e006df06df06de06dd06dd06dc06dc06db06da06d906d8,0x6eb06eb06eb06ea06ea06ea06e906e806e806e706e706e606e506e506e406e4,0x6f006f006f006ef06ef06ee06ee06ee06ed06ed06ed06ed06ec06ec06ec06eb,0x6f506f506f406f406f303cc03cc06f206f206f206f206f106f106f106f106f0,0x70006ff06ff06fe06fe06fd06fc06fb06fa06f906f906f806f806f706f606f5,0x70b070a07090709070803e10707070607050704070307030702070207010700,0x7150714071303ec03eb03eb0712071107100710070f070e070d070d070c070c,0x3f603f603f503f5071d071c071c071b071a071a071907180718071707160716,0x727072607250725072407240723072307220722072107210720071f071e03f7,0x72b072b072a072a072a07290729072807280407040604050404040404030403,0x411041104110410040f040f040e040e040e072e072d072d072d072c072b072b,0x734073407330733073307320732073107310731073007300730072f072f0412,0x41f041e041d041d041d041c041c041c041b041a041a041a0419041804180734,0x73c073b073a073a073907390738073807370737073707360736073507350420,0x43104310430042f042f042e042d042c042b042b042a0429042904280428073c,0x1000100000000020802080207020602060204043404340202043304330432,0x73f073e073d043502100210020f020e020d020c020b020b020a020902090002,0x43b043b043a043a074807480747074607450744074407430742074107400740,0x445044504440444044404430442044204410440043f043f043e043e043d043c,0x44a044a04490449044904490449044904480448044704470446044604460446,0x74b074b074b074a074a074a074a074a07490749074907490749044b044b044a,0x454045304530452045104510450044f044f044e044d044d044d074c074c074c,0x4600460045f045f045e045d045c045b045a045a045904580457045604560455,0xb046b046a046a046904680467046604660465046504640463046304620461,0x25c025c0753075307520751075007500262026302630264074f074f074e074d]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨36,37,608,16⟩
def refs4 : Array ℕ := #[0x7540471026502650470046f046f0262026102610260025f025e025e025d025c,0x47e047e075e075d075c075b075a075905970758075705940756075607550754,0x7630763076207610760075f075f0485048404830482048104800480047f047f,0x766002e002e027502750275048e048e048e02720765076505a007640764059e,0x2780278027802780278027802780278027802770277027702770277027705a4,0x5a905a905a805a805a705a705a705a705a505a505a505a505a5027a02780278,0x5b205b205b005b0076705af05ae05ae05ac05ac05ac02800280028005aa05aa,0x5bf05bf05bd05bd05bb05ba05ba05b8076a05b70769028d0768076805b405b4,0x5cc05cb05cb05ca05c905c9076d05c705c705c505c4029a05c2076c05c1076b,0x7710770077005d405d3076f05d205d1076e05d005cf02a405ce05ce05cd05cd,0x77a077907790778077807770776077607750775077407730773077205d705d7,0x7830783078307820781078007800780077f077e077d077d077c077c077b077a,0x78e078d078d078c078b078a078a078907880788078707860786078507840784,0x7900790079005fc05fc05fc05fb05fb05fb02cf02cf02cf078f078f078e078e,0x798079707960795079507950794079407940793079307930792079107910791,0x7a007a0079f079f079e079d079b079c079b079a079a07990799079907980798,0x61707a707a7061507a607a60612061207a507a507a407a307a207a207a107a1,0x62406240623062207aa06210620061f061e061c061c061b061a061a07a907a8,0x62f062f062e062e062d062c062b062b062a0629062806280627062706260625,0x63c063b063a0639063806380637063606350634063306330632063206310630,0x7b107b007af07ae07ae07ad07ad064107ac063f063f063e07ab063d063d063c,0x7b707b607b607b607b607b507b507b507b507b407b407b407b307b307b207b1,0x7ba07ba07b907b907b906530653065306520324032407b807b707b707b707b7,0x7c107c007c007c007bf07be07bd07bd07bd07bc07bc07bc07bb07bb07bb07ba,0x7cb07ca07c907c907c807c807c707c607c607c507c407c307c207c207c207c1,0x4f804f804f704f704f604f604f504f504f404f304f307cd07cd07cc07cc07cb,0x66c066b066a066a07ce050004ff04fe04fd04fd04fc04fc04fb04fa04fa04f9,0x67607d1067506740673067307d00671067106710670066f066f066e07cf07cf,0x7d8068207d707d607d607d507d5067d07d4067c07d3067a067a067807d207d2,0x64407e0068b07df07df07de07de07dd07dd07dc07dc07db07db07da07d90684,0x13601360136069106900690068f068e068e068d068d068d068c068c07e107e1,0x692036a036a036a036a036a036a036a036a036b036b036b036b013501350136,0x69407e206930693069306930693069206920692069206920692069206920692,0x7ea07e907e807e807e707e707e707e607e6069907e507e4069607e307e30694,0x7f406a707f307f207f207f107f107f007f007ef07ef07ee07ee07ed07ec07eb,0x7fc07fc06b307fb07fb06b107fa07fa07f907f806ae07f706ac07f607f506a9,0x6bf06bf06be06bd06bd06bc06bb06bb06bb06ba07fd06b906b806b706b706b5,0x80508040803080208010801080007ff07fe06c406c306c306c206c206c106c0,0x810080f080e080d080d080c080c080b080a080a080908080807080708060806,0x81a081908190819081808180817081608150815081408140813081208110811,0x6ed06ed06ed03c503c403c403c4081d081d081d081c081c081b081b081a081a,0x8200820082008200820081f081f081e081e081e081e081e06ee06ee06ee06ee,0x6f508250824082406f308230823082208220822082208210821082108210820,0x70006ff06ff06fe06fe06fd06fc06fb06fa06f906f906f806f806f706f606f5,0x70b070a07090709070803e10707070607050704070307030702070207010700,0x7150714071303ec03eb03eb0712071107100710070f070e070d070d070c070c,0x55d055d03f503f50829071c071c0828071a071a082707180718071707160826,0x8300830082f082f082e082e082d082d082c082c082b082b082a071e071e03f7,0x836083608350834083408330833083208310566056505650564056405630563,0x414041404130413056d056d056d056d056c056c083808370837083708360836,0x56e083c083b083b083a083a0839083908390839073307330732073207320414,0x576057605750574057405730573057205710571057105700570056f056e056e,0x8440843084208420841084108400840083f083f083f083e083e083d083d01ec,0x57e057e0430057d057d057c042c057b057a057a057905780578057705770844,0x1000100000000020802080207020602050204043402030202020102010432,0x73f073e073d0435021002100580020e020e020c057f020b020a020902090002,0x43b043b043a043a084707480747074607450846074408450742074207400740,0x584058404440444044404420442044204410440043f043f043e043e043d043c,0x22f022f058505850585058505850585044704470447044704460446022c022c,0x84908490848084808480848074b074b074b074b074a074a074a022f022f022f,0x58d058c058c058b058a058a058905890589045005880588058705870587044d,0x24602450244024402430243024102410240023f023f023e023d058f058e058e,0x74d0250024f024f024e024e024d024c024c024b024a02490248024802470247,0x25c025c075307530752075107500750084f084e084e084d084c084c084b084a]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨0,36,624,16⟩
def refs5 : Array ℕ := #[0x590085a08590859085808570857085608550855085408530852085208510850,0x85e085e085d085d085c085b085b059705960595059405930592059205910590,0x863059c059c059b059b0405040504050862086205630563083008610860085f,0x5a205a2086b086b086b086a0869086908680868086708660866086508640864,0x86d086d086d086d086d086d086d086d086d086c086c086c086c05a405a305a3,0x8720872087108710870087008700870086f086f086f05a605a505a6086e086d,0x87c087b087a087a087908790878087708760876087508740874087408730873,0x889088808870886088508840883088208810881088005b6087f087f087e087d,0x89608950895089408930893089208910890088f088e088d088c088b088b088a,0x8a108a008a0089f089e089e089d089c089c089b089a089a0899089808970897,0x8ad08ac08ac08ab08ab08aa08a908a908a808a708a608a508a508a408a308a2,0x8b208b208b208b103af06d906d906d9080e080e08b008b008af08af08ae08ad,0x8bb08bb08bb08ba08ba08b908b908b908b808b708b708b608b508b508b408b3,0x8c308c208c108c108c108c008c008bf08bf08bf08be08be08be08bd08bc08bc,0x8cb08cb08ca08c908c908c808c708c708c608c608c608c508c408c408c408c3,0x8d208d208d108d108d008d008cf08cf08cf08ce08ce08cd08cd08cc08cb08cb,0x8de08dd08dd08dc08db08da08d908d808d708d708d608d608d508d508d408d3,0x8ea08ea08e908e808e808e708e608e508e408e308e208e108e008e008df08df,0x8f608f608f508f408f308f208f108f108f008ef08ee08ee08ed08ed08ec08eb,0x90209010900090008ff08ff08fe08fd08fc08fb08fa08fa08f908f908f808f7,0x906035f035f035e035e07df07df07de07de090507dd09040904090309030902,0x90d090b090b090c090b090a090a090a090a0909090809080907090709060906,0x9140913091309130912091109110911091009100910090f090e090e090e090d,0x91b091b091b091a091909180918091809170916091609150915091409140914,0x6660665066406630662066206610661066106600660091f091e091e091d091c,0xf800f800f700f700f6033f033e033e033d033c033b06680668066706670666,0x927092609250925092409240923092209210921092000fc00fb00fa00fa00f9,0x93109300930092f092e092e092d092c092c092c092b092a092a092909280928,0x93d093c093b093a093a09390939093809370937093609350934093309320932,0x3160946094609450945094409440943094309420942094109410940093f093e,0x36c09480948013701380138013901390139013a013a013a00ce094703160316,0x94a094a094a094a094a094a094a06920692094909490949094909490949036c,0x94d094c094c094c094c094c094c094b094b094b094b094a094a094a094a094a,0x956095609550955095409530952095109510950094f094f094e094d094d094d,0x95f095e095d095c095c095b095b095a095a0959095909580958095709570956,0x96c096c096b096a096a09690968096809670966096509640963096209610960,0x978097809770976097609750974097309730972097109710970096f096e096d,0x9840983098309820981098109800980097f097e097d097c097b097b097a0979,0x98e077e077f098d098d098c098c098b098a0989098809880987098609850985,0x99709960996099509940993099309920991099109900990098f02be02bd098e,0x9a009a009a0099f099f099e099d099c099c099b099b099a0999099909980998,0x9a509a509a509a409a409a309a309a309a209a209a209a209a109a109a109a0,0x9aa09aa09a909a909a806f306f309a709a709a709a709a609a609a609a609a5,0x9b509b409b409b309b309b209b109b009af09ae09ae09ad09ad09ac09ab09aa,0x9bf09be09bd07090708070809bc09bb09ba09b909b809b809b709b709b609b5,0x71507140713071309c709c709c609c509c409c409c309c209c109c109c009c0,0x9d109d109d009d009cf09ce09ce09cd09cc09cc09cb09ca09ca09c909c80716,0x48009d709d609d609d509d509d409d409d30722072107210720071f071e09d2,0x72b072b072a072a072a0729072907280728072809d8026e0483048304820482,0x9e009e009e009df09de09de09dd09dd09dd09dc09db09db09db09da09d9072b,0x734073407330733073307320732073107310731073007300730072f072f072f,0x9e809e709e609e609e609e509e509e509e409e309e309e309e209e109e10734,0x73c073b073a073a073907390738073807370737073707360736073507350735,0x43104310430042f042f042e042d042c042b042b042a0429042904280428073c,0x9ea09ea09e90000020802080207020602060204043404340202043304330432,0x73f073e073d09f409f309f309f209f109f009ef09ee09ee09ed09ec09ec09eb,0x43b043b043a043a074807480747074607450744074407430742074107400740,0x445044504440444044404430442044204410440043f043f043e043e043d043c,0x9f909f909f809f809f809f809f809f809f709f709f609f609f5044604460446,0x74b074b074b074a074a074a074a074a074907490749074907490749074909f9,0x454045304530452045104510450044f044f044e044d044d044d074c074c074c,0x9fa0460045f045f045e045d045c045b045a045a045904580457045604560455,0xb0a040a030a030a02000e0a010a000a0009ff09ff09fe09fd09fd09fc09fb,0x850025c0753075307520751075007500262026302630264074f074f074e074d]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,36,640,16⟩
def refs6 : Array ℕ := #[0xa090a080a070a070a060a050a05085608550855085408530852085208510850,0xa11085e085d085d085c085b085b0a100a0f0a0e0a0d0a0c0a0b0a0b0a0a0a09,0x863086308630a170a170a160a160a160a150a1501cd01cd01cc0a140a130a12,0xa1e0a1e0a1d0a1d0a1d0a1c0a1b0a1b0a1a0a1a0a190a180a18086508640864,0xa210a210a210a210a210a210a210a210a210a200a20086c086c086c0a1f0a1f,0xa270a270a260a260a250a250a250a250a240a240a24086f0a23086f0a220a21,0xa310a300a2f0a2f0a2e0a2e0a2d0a2c0a2b0a2b0a2a0a290a290a290a280a28,0xa3e0a3d0a3c0a3b0a3a0a390a380a370a360a360a3508800a340a340a330a32,0xa4b0a4a0a4a0a490a480a480a470a460a450a440a430a420a410a400a400a3f,0xa560a550a550a540a530a530a520a510a510a500a4f0a4f0a4e0a4e0a4d0a4c,0xa620a610a610a600a600a5f0a5e0a5e0a5d0a5c0a5b0a5a0a5a0a590a580a57,0xa690a690a690a680a670a660a660a660178053e0a650a650a640a640a630a62,0xa740a730a730a720a720a710a710a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a,0xa7b0a7b0a7a0a7a0a7a0a790a790a780a780a780a770a770a770a760a750a75,0xa820a820a810a800a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7c0a7c0a7c0a7b,0xa8b0a8b0a8a0a8a0a890a880a870a870a870a860a860a850a850a840a830a82,0xa960a950a950a940a930a930a920a910a900a8f0a8e0a8e0a8d0a8d0a8c0a8c,0xaa30aa30aa20aa10aa10aa00a9f0a9e0a9d0a9c0a9b0a9a0a990a990a980a97,0xaae0aae0aad0aad0aac0aab0aaa0aaa0aa90aa80aa70aa70aa60aa60aa50aa4,0xabb0aba0ab90ab90ab80ab70ab60ab50ab40ab30ab20ab20ab10ab10ab00aaf,0xac3012801280ac20ac20ac10ac10ac00ac00abf0abe0abd0abd0abc0abc0abb,0xacb0ac90ac90aca0ac90ac80ac80ac80ac80ac70ac60ac60ac50ac50ac40ac3,0xad00acf0acf0acf0ace0ace0ace0ace0acd0acd0acd0acc0acb0acb0acb0acb,0x91b091b091b091a09190918091809180917091609160ad10ad10ad00ad00ad0,0x3380337033603350334066206610661066106600660091f091e091e091d091c,0xad40ad30ad20ad200f500f500f400f400f300f200f1033a033a033903390338,0xadf0ade0add0add0adc0adc0adb0ada0ad90ad90ad80ad80ad70ad60ad60ad5,0xae90ae80ae80ae70ae60ae60ae50ae40ae40ae40ae30ae20ae20ae10ae00ae0,0xaf50af40af30af20af20af10af10af00aef0aef0aee0aed0aec0aeb0aea0aea,0xcb0315031504d404d404d304d30afb0afb0afa0afa0af90af90af80af70af6,0x694069406940695069606960afd036f036f0afc0afc0afc00cd00cd00cb00cb,0xafe094b094b094b094b094b094b094b094b094c094c06930693069306930694,0xb010b000b000b000b000aff0aff0afe0afe0afe0afe0afe0afe0afe0afe0afe,0xb0a0b0a0b090b090b080b080b070b060b060b050b040b030b020b010b010b01,0xb130b120b110b100b100b0f0b0f0b0e0b0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a,0xb210b210b200b1f0b1f0b1e0b1d0b1c0b1b0b1a0b190b180b170b160b150b14,0xb2d0b2d0b2c0b2b0b2b0b2a0b290b290b290b280b270b260b250b240b230b22,0xb390b380b380b370b360b360b350b350b340b330b320b320b310b300b2f0b2e,0xb450b440b430b420b420b410b410b400b3f0b3e0b3d0b3d0b3c0b3b0b3a0b3a,0xb4e0b4d0b4d0b4c0b4b0b4a0b4a0b490b480b480b470b470b460070006f0b45,0xb560b560b560b550b55099f0b540b530b530b520b520b510b500b500b4f0b4f,0xb5b0b5b0b5b0b5a0b5a0b590b590b590b580b580b580b580b570b570b570b56,0xb600b600b5f0b5f0b5e09a809a80b5d0b5d0b5d0b5d0b5c0b5c0b5c0b5c0b5b,0xb6a0b690b6909b309b30b680b670b660b650b640b640b630b630b620b610b60,0x9bf09be09bd09bd0b720b720b710b700b6f0b6e0b6d0b6d0b6c0b6c0b6b0b6a,0xb7d0b7c0b7b0b7b0b7a0b7a0b790b780b770b770b760b750b740b740b7309c0,0xb830b830b820b820b810b800b800b7f0b7e09cc09cb09ca09ca09c909c809c8,0x48009d709d609d609d509d509d409d409d309d30b880b880b870b860b850b84,0x9d909d90b8d0b8d0b8d0b8c0b8c0b8b0b8b0b8b001c001d0b8a0b8a0b890482,0x9e009e009e009df09de09de09dd09dd09dd09dc09db09db09db09da09d909d9,0xb930b930b920b920b920b910b910b900b900b900b8f0b8f0b8f0b8e0b8e072f,0x9e809e709e609e609e609e509e509e509e409e309e309e309e209e109e10b93,0x73c073b073a073a073907390738073807370737073707360736073507350735,0xb950b950b94042f042f042e042d042c042b042b042a0429042904280428073c,0x9ea09ea09e909e90b9d0b9d0b9c0b9b0b9b0b9a0b990b990b980b970b970b96,0x73f073e073d09f409f309f309f209f109f009ef09ee09ee09ed09ec09ec09eb,0x43b043b043a043a074807480747074607450744074407430742074107400740,0xba30ba30ba20ba20ba20ba10ba00ba00b9f02260b9e0b9e0223043e043d043c,0x9f909f909f809f809f809f809f809f809f709f709f609f609f509f509f509f5,0x74b074b074b074a074a074a074a074a074907490749074907490749074909f9,0xba4045304530452045104510450044f044f044e044d044d044d074c074c074c,0x9fa09fa0bac0bac0bab0baa0ba90ba80ba70ba7001c0b8b0ba60ba50ba5001f,0x5900a040a030a030a02000e0a010a000a0009ff09ff09fe09fd09fd09fc09fb,0x85008500bb30bb30bb20bb10bb00bb008560857085708580baf0baf0bae0bad]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨36,37,624,16⟩
def refs7 : Array ℕ := #[0x7540bb6085908590bb50bb40bb4085608550855085408530852085208510850,0xbbc0bbc0bbb0bba0bb90bb80bb7075905970758075705940756075607550754,0xbc00763076207610760075f075f0bbf0bbe040404030bbd07270727082f082f,0x7660766076605a205a205a20bc30bc30bc308690bc20bc208670bc10bc10865,0x86e086e086e086e086e086e086e086e086e086d086d086d086d0277027705a4,0x87208720871087108700870087008700a230a230a2305a505a505a5086e086e,0x87c087c087a087a0bc408790878087808760876087608740874087408730873,0x88908890887088708850884088408820bc708810bc605b60bc50bc5087e087e,0x896089508950894089308930bca08910891088f088e05c4088c0bc9088b0bc8,0xbce0bcd0bcd089f089e0bcc089d089c0bcb089b089a089a0899089808970897,0xbd80bd70bd70bd60bd60bd50bd40bd40bd30bd30bd20bd10bd10bd00bcf08a2,0xbdd0bdd0bdd0bdc0bdb0bda0bda0bda06d606d70bd90bd9080c080c080b0bd8,0xbe80be70be70be60be50be50be50be40be30be20be10be00be00bdf0bde0bde,0xbea0be90be905fd05fd05fd08c208c208c208c108c108c108c005f90be80be8,0xbf20bf20bf10bf00bf00bef0bee0bee0bee0bed0bed0bed0bec0beb0beb0beb,0xbf90bf90bf80bf80bf70bf70bf50bf60bf50bf40bf40bf30bf30bf30bf20bf2,0x8de0c010c0108dc0c000bff08d808d80bfe0bfe0bfd0bfd0bfc0bfc0bfb0bfa,0x8ea08ea08e908e80c0308e708e608e508e408e208e208e108e008e00c020c02,0x8f608f608f508f408f308f208f108f108f008ef08ee08ee08ed08ed08ec08eb,0x90209010900090008ff08ff08fe08fd08fc08fb08fa08fa08f908f908f808f7,0xc070c060c050c040c04068a068a07de068907dd07dd090407dc090309030902,0xc0c0c0b0c0b0c0b0c0b0c0a0c0a0c0a0c0a0c090c090c090c080c080c070c07,0xc100c100915091509150654065406540c0f0c0f0c0f0c0e0c0d0c0d0c0d0c0c,0xc170c160c160c160c150c150c140c140c140c130c130c120c110c110c110c10,0x7cb07ca07c907c907c807c807c707c607c607c507c407c40c180c180c180c17,0xc1b0c1b0c1a0c1a0c1904f604f504f504f404f304f307cd07cd07cc07cc07cb,0x9270926092509250c240c240c230c220c210c210c200c1f0c1e0c1d0c1d0c1c,0x9310c270930092f092e092e0c26092c092c092c092b092a092a09290c250c25,0xc2f0c2e0c2d0c2c0c2c0c2b0c2b09380c2a09370c290935093509330c280c28,0x3160c3709460c360c360c350c350c340c340c330c330c320c320c310c30093f,0x36c09480948013701380138013901390139013a013a013a00ce09470c380c38,0x94a094a094a094a094a094a094a06920692094909490949094909490949036c,0x94d0c39094c094c094c094c094c094b094b094b094b094a094a094a094a094a,0xc400c400c3f0c3f0c3e0c3d0c3d0c3c0c3c09510c3b0c3b094f0c3a0c3a094d,0xc4a095f0c490c480c480c470c470c460c460c450c450c440c440c430c420c41,0xc530c53096b0c520c5209690c510c510c500c4f09660c4e09640c4d0c4c0c4b,0x9780978097709760976097509740973097309720c5409710970096f096f096d,0xc5b0c5a0c590c580c570c570c560c560c55097e097d097c097b097b097a0979,0xc640c6305e60c620c62077c077c077b0c610c610c600c5f0c5e0c5d0c5c0c5c,0xc6f0c6e0c6e0c6d0c6c0c6c0c6b0c6a0c690c690c680c680c670c660c650c65,0x9a209a209a209a209a106ec06ec0c720c720c720c710c710c700c700c6f0c6f,0xc750c750c750c750c750c740c740c730c730c730c730c7309a309a309a309a3,0x9aa0c7a0c790c7909a80c780c780c770c770c770c770c760c760c760c760c75,0x9b509b409b409b309b309b209b109b009af09ae09ae09ad09ad09ac09ab09aa,0x9bf09be09bd07090708070809bc09bb09ba09b909b809b809b709b709b609b5,0x71507140713071309c709c709c609c509c409c409c309c209c109c109c009c0,0xc7e0c7e09d009d00c7d09ce09ce0c7c09cc09cc0c7b09ca09ca09c909c80826,0x26b026b047f047f0c810c810c800c800c7f082c082b082b082a071e071e09d2,0x8360836083508340834083308330832083108310c830c830c820c82026c026c,0x7310731073007300c880c880c880c880c870c870c860c850c850c850c840836,0x56e083c083b083b083a083a0839083908390839073307330732073207320731,0xc910c910c900c8f0c8f0c8e0c8e0c8d0c8c0c8c0c8c0c8b0c8b0c8a0c89056e,0x8440843084208420841084108400840083f083f083f083e083e083d083d083d,0x57e057e0430057d057d057c042c057b057a057a057905780578057705770844,0x9ea09ea09e90000020802080207020602050204043402030202020102010432,0x73f073e073d09f409f309f30c9309f109f109ef0c9209ee09ed09ec09ec09eb,0x43b043b043a043a084707480747074607450846074408450742074207400740,0x584058404440444044404420442044204410440043f043f043e043e043d043c,0x74a074a0c940c940c940c940c940c9409f609f609f609f609f50446022c022c,0x84908490848084808480848074b074b074b074b074a074a074a074a074a074a,0x58d058c058c058b058a058a058905890589045005880588058705870587044d,0xc9502450244024402430243024102410240023f023f023e023d058f058e058e,0x74d0c9f0c9e0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c990c980c970c970c960c96,0x850025c075307530752075107500750084f084e084e084d084c084c084b084a]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨36,37,640,16⟩
def refs8 : Array ℕ := #[0xca30ca20a070a070ca10ca00ca0085608550855085408530852085208510850,0xca90bbc0bbb0bba0bb90bb80bb70ca80a100ca70ca60a0d0ca50ca50ca40ca3,0xbc00bc00cb10cb00caf0cae0cae0cad0cac0cab04020caa0401040101cb01cb,0xcb40cb40cb40a1e0a1e0a1e0cb30cb30cb30a1b0cb20cb20a190bc10bc10865,0xa220a220a220a220a220a220a220a220a220a210a21086d086d086d086d086c,0xa270a270a260a260a250a250a250a250cb50cb50cb50a230a230a230a220a22,0xa310a310a2f0a2f0cb60a2e0a2d0a2d0a2b0a2b0a2b0a290a290a290a280a28,0xa3e0a3e0a3c0a3c0a3a0a390a390a370cb90a360cb808800cb70cb70a330a33,0xa4b0a4a0a4a0a490a480a480cbc0a460a460a440a430a430a410cbb0a400cba,0xcc00cbf0cbf0a540a530cbe0a520a510cbd0a500a4f0a4f0a4e0a4e0a4d0a4c,0xcc90cc80cc80cc70cc70cc60cc50cc50cc40cc40cc30cc20cc20cc10a570a57,0xcd00cd00cd00ccf0cce0ccd0ccd0ccd0ccc03ac0ccb0ccb053c053c0cca0cc9,0xcda0cd90cd90cd80cd70cd70cd70cd60cd50cd50cd40cd30cd30cd20cd10cd1,0xcdc0cdc0cdc0a7c0a7c08c408c308c308c30cdb0cdb0cdb0a790a790cda0cda,0xce40ce40ce30ce20ce20ce20ce10ce10ce10ce00ce00cdf0cde0cdd0cdd0cdd,0xced0ced0cec0cec0ceb0cea0ce80ce90ce80ce70ce70ce60ce60ce60ce50ce4,0xa960cf40cf40a940cf30cf30a910a910cf20cf10cf00cf00cef0cef0cee0cee,0xaa30aa30aa20aa10cf70aa00a9f0a9e0a9d0a9b0a9b0a9a0a990a990cf60cf5,0xaae0aae0aad0aad0aac0aab0aaa0aaa0aa90aa80aa70aa70aa60aa60aa50aa4,0xabb0aba0ab90ab90ab80ab70ab60ab50ab40ab30ab20ab20ab10ab10ab00aaf,0xcfe0cfd0cfc0cfb0cfb0cfa0cfa0ac00cf90abe0abe0abd0cf80abc0abc0abb,0xd040d030d030d030d030d020d020d020d020d010d010d010d000d000cff0cfe,0x91609160ad10ad10ad10ad00ad00ad00acf0acf0acf0d050d040d040d040d04,0xc170c160c160c160c150c150c140c140c140c130c130c130d060d060d060916,0x4f004ef04ee04ee04ed07c807c707c607c607c507c407c40c180c180c180c17,0xd0d0d0c0d0b0d0b0d0a0d0a0d090d090d080d070d0704f204f204f104f104f0,0xadf0ade0add0add0d150d150d140d130d120d120d110d110d100d0f0d0f0d0e,0xae90d180ae80ae70ae60ae60d170ae40ae40ae40ae30ae20ae20ae10d160d16,0xd1f0af50d1e0d1d0d1d0d1c0d1c0af00d1b0aef0d1a0aed0aed0aeb0d190d19,0xcb0d23031503140314031303130311031104d204d20d220d220d210d200af7,0x694069406940695069606960afd036f036f0afc0afc0afc00cd00cd0d240d24,0xafe094b094b094b094b094b094b094b094b094c094c06930693069306930694,0xb010d250b000b000b000aff0aff0afe0afe0afe0afe0afe0afe0afe0afe0afe,0xd2c0d2c0d2b0d2b0d2a0d2a0d2a0d290d290b060d280d270b030d260d260b01,0xd360b130d350d340d340d330d330d320d320d310d310d300d300d2f0d2e0d2d,0xd3f0d3f0b200d3e0d3e0b1e0d3d0d3c0d3b0d3a0b1a0d390b180d380d370b15,0xb2d0b2d0b2c0b2b0b2b0b2a0b290b290b290b280d400b260b250b240b240b22,0xd470d460d450d440d430d430d420d420d410b330b320b320b310b300b2f0b2e,0xd500d4f006e0d4e0d4e04a504a50d4d0d4c0d4c0d4b0d4a0d490d490d480d48,0xd5b0d5a0d5a0d5a0d590d580d570d560d550d550d540d540d530d520d510d51,0xb580b580b580b580b5709a109a10d5e0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5b,0xd610d610d610d610d610d600d600d5f0d5f0d5f0d5f0d5f0b590b590b590b59,0xb600d660d650d650b5e0d640d640d630d630d630d630d620d620d620d620d61,0xb6a0b690b6909b309b30b680b670b660b650b640b640b630b630b620b610b60,0x9bf09be09bd09bd0b720b720b710b700b6f0b6e0b6d0b6d0b6c0b6c0b6b0b6a,0xb7d0b7c0b7b0b7b0b7a0b7a0b790b780b770b770b760b750b740b740b7309c0,0xd6a0d6a0b820b820d690b800b800d680b7e09cc0c7b09ca09ca09c909c80d67,0x26b026b047f047f0c810c810c800c800c7f0c7f0d6c0d6c0d6b0b850b850b84,0xc840c840d710d700d700d6f0d6f0d6e0d6d0d6d0ba70ba70ba80ba8001a026c,0x7310731073007300c880c880c880c880c870c870c860c850c850c850c840c84,0xc890d750d740d740d730d730d720d720d720d720b920b920b910b910b910731,0xc910c910c900c8f0c8f0c8e0c8e0c8d0c8c0c8c0c8c0c8b0c8b0c8a0c890c89,0x8440843084208420841084108400840083f083f083f083e083e083d083d083d,0xd760d760b94057d057d057c042c057b057a057a057905780578057705770844,0x9ea09ea09e909e90b9d0b9d0b9c0b9b0d790b9a0b990d780b980d770d770b96,0x73f073e073d09f409f309f30c9309f109f109ef0c9209ee09ed09ec09ec09eb,0x43b043b043a043a084707480747074607450846074408450742074207400740,0xd7a0d7a0ba20ba20ba20ba00ba00ba00b9f02260b9e0b9e0223043e043d043c,0x74a074a0c940c940c940c940c940c9409f609f609f609f609f509f50d7b0d7b,0x84908490848084808480848074b074b074b074b074a074a074a074a074a074a,0xb8d058c058c058b058a058a058905890589045005880588058705870587044d,0xc950d820d810d810d800d800d7f0d7f0d7e0d7d0d7d0d6e0d6d0d7c0b8c0b8c,0xbad0c9f0c9e0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c990c980c970c970c960c96,0x85008500bb30bb30bb20bb10bb00bb00d880d870d870d860d850d850d840d83]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((624:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((608:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((592:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((592:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((592:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((36:ℝ)*(Real.pi/1024))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((36:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((36:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((36:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((640:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((36:ℝ)*(Real.pi/1024)) ((73:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((640:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
          244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
