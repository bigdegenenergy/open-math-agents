import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def localGrid : Grid := ⟨768,32,32,32,1024⟩
def localCaps : ℕ → ℚ
| 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x400005,0x24000b400106,0x300024410106,0x330024410107,0x370024410108,0x3a0024410109,0x44003342010a,0x47003342010b,0x59003e43020c,0x5c003e43020d,0x64004844020e,0x67004844020f,0x6b005045020f,0x6e0050450210,0x740058460211,0x84005f470312,0x8a0066480313,0x8d0066480314,0x90006c490314,0x92006c490315,0x9500724a0315,0xa100724a0416,0xa700784b0417,0xa9007d4c0417,0xac007d4c0418,0xae00824d0418,0xb000824d0419,0xb300874e0419,0xb5008c4f0419,0xc1008c4f051a,0xc3009050051a,0xc6009050051b,0xc8009551051b,0xca009551051c,0xcc009952051c,0xda009d53061d,0xdc00a154061d,0xe000a555061e,0xe200a956061e,0xed00ad57071e,0xf000ad57071f,0xf100b158071f,0xf300b559071f,0xfd00b85a081f,0xfc00bc5b081e,0x10300bc5b091e,0x10100b85a091e,0xfd00b85a091d,0x10300b85a0a1d,0xff00b85a0a1c,0xfd00b5590a1c,0xf900b5590a1b,0xf300b1580a1a,0xf100ad570b19,0xeb00a9560b18,0xe400a5550b17,0xdd00a1540b16,0xd900a1540b15]
  | 1 => #[0xd9009d530c15,0xd4009d530c14,0xd20099520c14,0xcb0095510c13,0xc60095510c12,0xc30090500c12,0xbe0090500c11,0xbc008c4f0c11,0xb400874e0c10,0xb100874e0d0f,0xae00824d0d0f,0xa6007f4c0d0e,0xa0007e4c0d0d,0x98007c4b0d0c,0x95007a4a0d0c,0x8c0076490d0b,0x860074490d0a,0x820070480d0a,0x7a006d470e09,0x74006a470e08,0x6a0062460e07,0x600059450e06,0x540050440e05,0x480045430e04,0x420040430e03,0x3a0038420e03,0x2a0029410f02,0x240024410f01,0x400f00,0x3f0f00,0x3e0f00,0x3d0f01,0x3d0f02,0x3c0f03,0x3b1003,0x3b1004,0x3a1005,0x3a1006,0x391006,0x391007,0x381008,0x381009,0x37100a,0x36110b,0xc000536110c,0x19000e35110d,0x32002335110e,0x43003135110f,0x38002734110f,0x480035341110,0x56003f341111,0x620048341112,0x65004c341212,0x700054341213,0x7b005b341214,0x80005e331215,0x850062341215,0x8e0068341216,0x98006e341217,0xa10073341218,0xa40077341318,0xad007c341319,0xb0007f351319,0xb9008335131a]
  | 2 => #[0xc1008735131b,0xc5008a36131b,0xcd008e36131c,0xd0009037131c,0xdc009837141d,0xdf009a38141d,0xea009e39141e,0xec00a03a141e,0xef00a23b141e,0xf700a43b141f,0xfa00a63c141f,0x10000ac3d151f,0x10200ae3e151f,0x10500af3f151f,0x10700b140151f,0x10a00b241151f,0x10c00b342151f,0x10e00b443151f,0x11100b943161f,0x10900b743161e,0x10b00b844161e,0x10d00b945161e,0x10800b946161d,0x10a00ba47161d,0x10300b847161c,0x10500b948161c,0x10800be48171c,0x10000bc48171b,0x10200bd49171b,0xfb00bb49171a,0xf400b9491719,0xf700bb4a1719,0xf000b84a1718,0xe900b64a1717,0xe200b34a1716,0xdb00b14a1715,0xd600b04a1814,0xcf00ad4a1813,0xc800aa4a1812,0xc100a64a1811,0xb800a0491810,0xb1009c49180f,0xaa009749180e,0xa0009048180d,0x99008b48180c,0x8f008347180b,0x89007f47190a,0x7e0076461909,0x770071461908,0x6c0067451907,0x650061451906,0x60005c441906,0x590056441905,0x4c004a431904,0x450044431903,0x3d003c421903,0x2b002b411902,0x240024411901,0x401900,0x3f1900,0x3e1900,0x3d1901,0x3c1a02,0x3c1a03]
  | 3 => #[0x3b1a03,0x3a1a04,0x391a05,0x381a06,0x371a07,0x361a08,0x351a09,0x351a0a,0x341a0a,0x331a0b,0x321a0c,0x311a0d,0x301a0e,0x26001a301a0f,0xd00052f1a0f,0x2400172e1a10,0x3e002e2e1a11,0x3600272d1b11,0x4200302c1b12,0x4c00392b1b13,0x5e00472b1b14,0x5600402a1b14,0x600047291b15,0x69004e281b16,0x77005a281b17,0x710054271b17,0x7f0060271b18,0x7a005b261b18,0x870065261b19,0x820060251b19,0x8b0066241b1a,0x93006b231b1b,0x9f0074231b1c,0x9b0070221b1c,0xa70079221b1d,0xa30075211b1d,0xb20082211c1e,0xae007e201c1e,0xbe0089211c1f,0xc2008c221c1f,0xc5008f231c1f,0xc90092241c1f,0xcc0095251c1f,0xc2008e251c1e,0xc50091261c1e,0xc90094271c1e,0xc20091281c1d,0xc50094291c1d,0xc900972a1c1d,0xbe00902a1c1c,0xc200932b1c1c,0xc500962c1c1c,0xbb008f2c1c1b,0xbf00922d1c1b,0xb8008f2e1c1a,0xb1008b2f1c19,0xb5008f301c19,0xaf008b311c18,0xa90088321c17,0xad008b331c17,0xa30084331c16,0x9d0080341c15,0x97007d351c14,0x9b0081361c14]
  | 4 => #[0x910079361c13,0x8b0076371c12,0x860073381c11,0x8b0077391c11,0x81006f391c10,0x7c006c3a1c0f,0x7700693b1c0e,0x6d00613b1c0d,0x6200573b1c0c,0x68005e3c1c0c,0x5e00553c1c0b,0x5a00523d1c0a,0x4f00483d1c09,0x4c00473e1c08,0x40003c3e1c07,0x3400303e1c06,0x3300313f1c05,0x2600243f1c04,0x1500143f1c03,0x3f1c02,0x3f1c01,0x3f1c00,0x3e1c03,0xd000b3e1c04,0x2500223e1c05,0x2500223d1c06,0x3500313d1c07,0x3800333c1c08,0x4600403c1c09,0x52004b3c1c0a,0x4a00423b1c0a,0x57004d3b1c0b,0x5b00513a1c0c,0x600054391c0d,0x6c005e391c0e,0x710061381c0f,0x760065371c10,0x7c0069361c11,0x82006d351c12,0x880071341c13,0x8e0074331c14,0x8c0072331b14,0x920076321b15,0x8d0071311b15,0x98007a311b16,0x9e007d301b17,0x9a00792f1b17,0xa500812f1b18,0xa0007d2e1b18,0xa700812d1b19,0xa3007e2c1b19,0xaa00822b1b1a,0xb100852a1b1b,0xad0082291b1b,0xb80089291b1c,0xb40086281b1c,0xbb008a271b1d,0xb70087261b1d,0xb30083251b1d,0xbe008b251b1e,0xbb0088241b1e,0xb70084231b1e,0xbb0084221a1f,0xb70081211a1f]
  | 5 => #[0xb3007e201a1f,0xa80076201a1e,0xac007a211a1e,0x9c006d21191d,0xa0007122191d,0x94006922191c,0x99006d23191c,0x8c006423191b,0x84005e24191a,0x7c0059251919,0x81005e261919,0x730053261918,0x790058271918,0x6b004d271917,0x710053281917,0x5e0043281816,0x55003c291815,0x4c00352a1814,0x54003d2b1814,0x41002d2b1813,0x3600242c1812,0x29001a2d1811,0x3700262e1811,0x17000b2e1810,0x2f180f,0x1c001030180f,0x30180e,0x31180d,0x32170c,0x33170b,0x34170a,0x35170a,0x351709,0x361708,0x371707,0x381706,0x391706,0x391705,0x3a1704,0x3b1703,0x3c1703,0x3d1702,0x3d1601,0x3e1600,0x3f1600,0x401600,0x240024411601,0x2b002a411602,0x3c003b421603,0x4b0049431604,0x52004f431605,0x5f005a441606,0x5e005a441506,0x6a0064451507,0x710069451508,0x77006e451509,0x82007746150a,0x89007c46150b,0x93008447150c,0x9a008847150d,0xa0008c47150e,0xa7009047150f,0xa9009148140f,0xb00094481410]
  | 6 => #[0xb60097481411,0xbd009a481412,0xc3009d481413,0xca00a0481414,0xd100a2481415,0xd700a5481416,0xd900a1471317,0xe000a3471318,0xe700a4471319,0xe400a3461319,0xeb00a546131a,0xe900a445131a,0xf000a545131b,0xf100a044121c,0xf600a043121d,0xf4009f42121d,0xf9009f41121e,0xf7009f40121e,0xf3009940111e,0xf000973f111e,0xf700993f111f,0xf500973e111f,0xf200963d111f,0xef00953c111f,0xec00933b111f,0xe5008c3a101f,0xe3008b39101f,0xe0008938101f,0xdd008737101f,0xd5008537101e,0xd2008436101e,0xcb007c350f1e,0xbf0077340f1d,0xbc0075330f1d,0xb40072330f1c,0xb0006f320f1c,0xa40066320e1b,0x9b0062320e1a,0x8e005b310e19,0x840056310e18,0x76004b310d17,0x6c0044310d16,0x61003d310d15,0x550035310d14,0x47002c310d13,0x420029320d12,0x3c0023320c12,0x2a0015320c11,0x230011330c10,0x330c0f,0x340c0e,0x340c0d,0x340c0c,0x350b0c,0x350b0b,0x360b0a,0x370b09,0x370b08,0x380b07,0x390b06,0x3a0a05,0x3a0a04,0x3b0a03,0x3c0a03]
  | 7 => #[0x3d0a02,0x3d0a01,0x3e0a00,0x3f0a00,0x3f0900,0x400900,0x240024410901,0x280027410902,0x380036420903,0x41003e430903,0x4d0048440904,0x510049440805,0x5b0050450806,0x610058460806,0x650058460807,0x6e005f470808,0x770066480809,0x7c006648080a,0x80006c49080a,0x8800724a080b,0x8e00784b070c,0x95007d4c070d,0x9d00824d070e,0xa100824d070f,0xa400874e070f,0xaa008c4f0710,0xae008c4f0711,0xb10090500711,0xb10090500612,0xb30095510612,0xb90099520613,0xbd0099520614,0xbf009d530614,0xc2009d530615,0xc500a1540615,0xc800a1540616,0xc600a5550517,0xca00a9560518,0xcc00a9560519,0xce00ad570519,0xc400ad57041a,0xc500b158041a,0xc600b158041b,0xc700b158041c,0xc800b559041c,0xc900b559041d,0xb500b559031d,0xb500b559031e,0xb500b559021e,0xb500b559021f,0xb100b158021f,0xad00ad57021f,0xad00ad57011f,0xa900a956011f,0xa500a555011f,0xa100a154001e,0x9d009d53001e,0x99009952001e,0x99009952001d,0x95009551001d,0x90009050001d,0x90009050001c,0x8c008c4f001c,0x8700874e001b]
  | 8 => #[0x8200824d001a,0x7d007d4c001a,0x7d007d4c0019,0x7800784b0019,0x7200724a0018,0x6c006c490017,0x660066480017,0x660066480016,0x5f005f470015,0x580058460014,0x500050450013,0x500050450012,0x480048440012,0x480048440011,0x3e003e430010,0x3e003e43000f,0x33003342000f,0x33003342000e,0x33003342000d,0x24002441000c,0x24002441000b,0x24002441000a,0x40000a,0x400009,0x400008,0x400007,0x400006,0x3f0006,0x3f0005,0x3f0004,0x3f0003,0x3f0002,0x3f0001,0x240024410004,0x240024410005,0x3c0033420107,0x3f0033420108,0x410033420109,0x4a003e43010a,0x52004844010b,0x5e004844020c,0x63005045020c,0x66005045020d,0x6d005846020e,0x6f005846020f,0x75005f470210,0x7b0066480211,0x8a006c490312,0x9000724a0313,0x9200724a0314,0x9500784b0314,0x9a007d4c0315,0xa900824d0416,0xac00824d0417,0xae00874e0417,0xb2008c4f0418,0xb70090500419,0xb80095510419,0xc7009952051a,0xcc009d53051b,0xcf00a154051c,0xd100a555051c,0xde00a555061d,0xe000a956061d]
  | 9 => #[0xe100ad57061d,0xe400ad57061e,0xe500b158061e,0xf000b559071e,0xf400b85a071f,0xf600bc5b071f,0xff00bc5b081f,0x10000bf5c081f,0xfd00bf5c081e,0x10400bf5c091e,0xff00bc5b091d,0xf300b1580b19,0xd6009d530b15,0xb900874e0c11,0xab007f4c0d0f,0x9d007d4b0d0d,0x700065460e08,0x5a0054440e06,0x3e0f01,0x3c1003,0x3b1005,0x391008,0x391009,0x38100a,0x20001638110b,0x26001a37110c,0x39002b37110d,0x47003737110e,0x54004137110f,0x4c003a36110f,0x590043361110,0x64004c361111,0x6f0054361112,0x710057361212,0x7b005e361213,0x850064361214,0x8e006a361215,0x970070361216,0xa40078371217,0xad007c371218,0xb00081371318,0xb80085371319,0xbb0088381319,0xc4008b38131a,0xc7008e39131a,0xcf009139131b,0xda00963a131c,0xdd00983b131c,0xe800a03b141d,0xeb00a13c141d,0xf500a53d141e,0xf800a73e141e,0xfa00a83f141e,0x10200aa3f141f,0x10400ab40141f,0x11000b544151f,0x11200b545151f,0x11400b646151f,0x11800bd47161f,0x11100bb47161e,0x11300bc48161e,0x11500bd49161e,0x10e00bc49161d,0x11000bd4a161d]
  | 10 => #[0x10b00bc4b161c,0x10e00c14b171c,0x10700c04b171b,0x10900c14c171b,0x10200bf4c171a,0xfb00bd4c1719,0xf400bb4c1718,0xf600bd4d1718,0xef00bb4d1717,0xed00b94c1717,0xe900b84d1716,0xe000b44c1715,0xdb00b44c1814,0xd400b14c1813,0xcd00ae4c1812,0xc400a84b1811,0xbd00a54b1810,0xb700a14b180f,0xb4009e4a180f,0xad009a4a180e,0xa3009349180d,0x9d008f49180c,0x93008748180b,0x8d008348190a,0x82007a471909,0x71006b461907,0xb60085221c1e,0xba0088231c1e,0xd00098261c1f,0xd3009b271c1f,0xd7009e281c1f,0xcc0097281c1e,0xd0009a291c1e,0xd3009d2a1c1e,0xd600a02b1c1e,0xcc00992b1c1d,0xcf009c2c1c1d,0xd3009f2d1c1d,0xcc009c2e1c1c,0xd0009f2f1c1c,0xc600992f1c1b,0xc9009c301c1b,0xc30098311c1a,0xbd0095321c19,0xc00098331c19,0xba0095341c18,0xb40092351c17,0xb80095361c17,0xaf008f361c16,0xa9008c371c15,0xa40089381c14,0x9e0086391c13,0x95007f391c12,0x9900833a1c12,0x90007c3a1c11,0x9400803b1c11,0x8b00793b1c10,0x8600763c1c0f,0x8200733d1c0e,0x78006c3d1c0d,0x6f00643d1c0c,0x7400693e1c0c,0x6b00613e1c0b,0x6100593e1c0a]
  | 11 => #[0x5e00573f1c09,0x54004f3f1c08,0x4a00453f1c07,0x3f003c3f1c06,0x340033401c04,0x290028401c03,0x1e001d401c02,0x110011401c01,0x401c00,0x3e1c02,0x3d1c04,0x700053d1c05,0xa00073c1c06,0x2700233c1c07,0x2b00263b1c08,0x3c00363b1c09,0x4100393a1c0a,0x46003d391c0b,0x540049391c0c,0x4b0041381c0c,0x59004d381c0d,0x5e0051371c0e,0x640055361c0f,0x6a005a351c10,0x71005e341c11,0x770063331c12,0x71005d321c12,0x7d0067321c13,0x84006b311c14,0x7c0064301b14,0x88006d301b15,0x8300682f1b15,0x8a006d2e1b16,0x9500752e1b17,0x9100712d1b17,0x9800762c1b18,0x9f007a2b1b19,0x9a00762a1b19,0xa1007a291b1a,0x9d0076281b1a,0xa9007f281b1b,0xa4007b271b1b,0xac007f261b1c,0xa8007c251b1c,0xaf0080241b1d,0xab007d231b1d,0xb30081221b1e,0xaf007e211b1e,0x33170c,0x34170b,0x361709,0x371708,0x381707,0x3a1705,0x3b1704,0x330032411603,0x440041421604,0x590055431606,0x580054431506,0x65005f441507,0x6c0064441508,0x73006a441509,0x7e007345150a,0x85007845150b]
  | 12 => #[0x8c007d45150c,0x96008546150d,0x9d008946150e,0xa4008d46150f,0xa3008b46140f,0xa9008f461410,0xb00092461411,0xb70096461412,0xbe0099461413,0xc5009c461414,0xc2009a451414,0xc9009d451415,0xd000a0451416,0xd4009e451317,0xd2009c441317,0xd9009e441318,0xe000a0441319,0xdd009f431319,0xe200a042131a,0xe900a242131b,0xe700a041131b,0xeb009d41121c,0xe8009c40121c,0xed009c3f121d,0xea009a3e121d,0xee009a3d121e,0xeb00993c121e,0xe800933c111e,0xe500923b111e,0xe900923a111f,0xe7009139111f,0xe4008f38111f,0xe1008d37111f,0xda008636101f,0xd6008435101f,0xd3008234101f,0xd0008033101f,0xc8007e33101e,0xc5007b32101e,0xbd0073310f1e,0xb50070310f1d,0xb1006e300f1d,0xa9006a300f1c,0xa500672f0f1c,0x97005d2f0e1b,0x8e00592f0e1a,0x8900552e0e1a,0x7f004f2e0e19,0x7500492e0e18,0x64003d2e0d17,0x5f003a2f0d16,0x5300322f0d15,0x4400272f0d14,0x32001a2f0d13,0x2a0015300d12,0x21000e300c12,0x300c11,0x160007310c11,0x310c10,0x310c0f,0x320c0f,0x320c0e,0x330c0d,0x330c0c]
  | 13 => #[0x340b0c,0x340b0b,0x350b0a,0x360b09,0x370b07,0x380b06,0x390a05,0x3c0a02,0x330033420902,0x6a005f470807,0xc400a1540517,0xc800a5550518,0xc200a956041a,0xc500ad57041b,0xc600ad57041c,0xc700ad57041d,0xb100b158031d,0xb100ad57031d,0xb100ad57031e,0xad00ad57021e,0xa900a956021f,0xa500a555021f,0xa100a154011f,0x9d009d53011f,0x99009952011f,0x95009551001e,0x90009050001e,0x8c008c4f001e,0x8c008c4f001d,0x8700874e001d,0x8200824d001d,0x8200824d001c,0x7d007d4c001c,0x7800784b001b,0x7200724a001b,0x7200724a001a,0x6c006c49001a,0x6c006c490019,0x660066480019,0x5f005f470018,0x580058460017,0x500050450016,0x500050450015,0x480048440015,0x480048440014,0x3e003e430014,0x3e003e430013,0x3e003e430012,0x330033420012,0x330033420011,0x240024410011,0x240024410010,0x24002441000f,0x40000f,0x40000e,0x40000d,0x40000c,0x3f000c,0x3f000b,0x3f000a,0x3f0009,0x3f0008,0x3f0007,0x240024410003]
  | 14 => #[0x390033420106,0x43003e430107,0x46003e430108,0x4e0048440109,0x50004844010a,0x57005045010b,0x67005846020c,0x6e005f47020d,0x71005f47020e,0x76006648020f,0x7c006c490210,0x7e006c490211,0x8100724a0211,0x9000784b0312,0x96007d4c0313,0x98007d4c0314,0x9a00824d0314,0x9f00874e0315,0xa900874e0415,0xae008c4f0416,0xb0008c4f0417,0xb20090500417,0xb60095510418,0xba0099520419,0xbc009d530419,0xcb00a154051a,0xcf00a555051b,0xd300a956051c,0xd400ad57051c,0xe300b158061d,0xe400b559061d,0xe600b559061e,0xe800b85a061e,0xf200b85a071e,0xf700bf5c071f,0x10800bf5c091f,0x10500bc5b0a1d,0xf700b1580a1b,0xf100ad570a1a,0xef00a9560b19,0xe900a5550b18,0xe200a1540b17,0xdb009d530b16,0xd70099520c15,0xd00095510c14,0xc80090500c13,0xc1008c4f0c12,0xb800824d0d11,0xb300824d0d10,0xa8007e4b0d0f,0xa2007e4b0d0e,0x9a007b4a0d0d,0x910077490d0c,0x880073480d0b,0x840073480e0a,0x80006f470e0a,0x760069460e09,0x65005d450e07,0x4e004a430e05,0x3a0039420f03,0x31002f410f03,0xf000f400f01,0x3d1002,0x3d1003]
  | 15 => #[0x3c1004,0x3c1005,0x3b1006,0x3a1007,0x3a1008,0x16000f3a1109,0x2d00233a110a,0x1b001239110a,0x30002539110b,0x3f003239110c,0x4c003d39110d,0x50003f38110e,0x5c004838110f,0x660050381110,0x73005a381211,0x7c0061381212,0x8a006b391213,0x930070391214,0x9c0075391215,0xa7007e391316,0xb300853a1317,0xbb00893a1318,0xbe008c3b1318,0xc6008f3b1319,0xc900923c1319,0xd100953c131a,0xde009e3d141b,0xe600a13d141c,0xe900a23e141c,0xec00a43f141c,0xf300a63f141d,0xf600a840141d,0xff00ab41141e,0x10400b142151e,0x10600b243151e,0x11a00bd48161f,0x11c00be49161f,0x11e00bf4a161f,0x12000c04b161f,0x11900bf4b161e,0x11b00bf4c161e,0x11e00c54c171e,0x12000c64d171e,0x11900c44d171d,0x11b00c54e171d,0x11400c44e171c,0x10d00c34e171b,0x10f00c44f171b,0x10800c24f171a,0x10100c14f1719,0x10300c54f1819,0xfc00c34f1818,0xf600c14f1817,0xef00bf4f1816,0xe800bc4f1815,0xe600bb4e1815,0xdf00b84e1814,0xd900b54e1813,0xd100b34d1912,0xca00af4d1911,0xc800ad4c1911,0xc100a94c1910,0xbb00a54c190f,0xb800a34b190f]
  | 16 => #[0xb1009e4b190e,0xa800974a190d,0xa100934a190c,0x97008b49190b,0x7c0076471a08,0x71006c461a07,0x6b0067461a06,0x660062451a06,0x590056441a05,0x530051441a04,0x450044431a03,0x3d003c421a03,0x360036421a02,0x240024411a01,0x401a00,0x3f1a00,0x3e1a00,0x3d1a01,0x3c1b02,0x3c1b03,0x3b1b03,0x3a1b04,0x391b05,0x381b06,0x371b07,0x361b08,0x351b09,0x351b0a,0x341b0a,0x331b0b,0x321b0c,0x311b0d,0x301b0e,0x2b001e301b0f,0x1d00122f1c0f,0x2d00202e1c10,0x4500342e1c11,0x3a002b2d1c11,0x4500342c1c12,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x820063271c18,0x7d005e261c18,0x8a0068261c19,0x850064251c19,0x92006e251c1a,0x9f0077251c1b,0xab007f251c1c,0xaa007f241d1c,0xb50087241d1d,0xc1008f241d1e,0xc50092251d1e,0xcf0099251d1f,0xd3009c261d1f,0xd6009e271d1f,0xda00a1281d1f,0xdd00a4291d1f,0xe000a62a1d1f,0xe300a92b1d1f]
  | 17 => #[0xdc00a62c1d1e,0xdf00a82d1d1e,0xe300ab2e1d1e,0xdc00a82f1d1d,0xdf00aa301d1d,0xdb00ab311e1c,0xde00ad321e1c,0xd800aa331e1b,0xd200a7341e1a,0xcb00a4351e19,0xcf00a7361e19,0xc900a4371e18,0xc300a1381e17,0xc600a4391e17,0xbd009e391e16,0xb40097391e15,0xb8009b3a1e15,0xb300983b1e14,0xad00953c1e13,0xa4008e3c1e12,0xa0008c3d1e11,0x9700853d1e10,0x9200823e1e0f,0x89007b3e1e0e,0x8500783f1e0d,0x7c00713f1e0c,0x7300693f1e0b,0x6f0067401e0a,0x660060401e09,0x5d0057401e08,0x53004f401e07,0x4a0046401e06,0x40003d401e05,0x350033401e04,0x2a0029401e03,0x1e001e401e02,0x110011401e01,0x401e00,0x3f1e00,0x3e1e01,0x3e1e02,0x3e1e03,0x3d1e03,0x3d1e04,0x3c1e05,0xf000c3c1e06,0x3b1e06,0x1500123b1e07,0x1d00183a1e08,0x33002d3a1e09,0x390032391e0a,0x2c0025381e0a,0x3f0037381e0b,0x45003c371e0c,0x4c0041361e0d,0x530047351e0e,0x610053351e0f,0x5a004c341e0f,0x610051331e10,0x6c005b331d11,0x660055321d11,0x6d005a311d12,0x670054301d12,0x74005f301d13]
  | 18 => #[0x7b00642f1d14,0x76005f2e1d14,0x7d00642d1d15,0x8500692c1d16,0x8c006e2b1d17,0x9400732a1d18,0x8f006f291d18,0x9b0078291d19,0x970074281d19,0x920070271d19,0x9e0079271d1a,0x9a0075261d1a,0xa2007a251d1b,0xa6007b231d1c,0xb20084231d1d,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e,0xb20082201d1e,0xbe008a201d1f,0xba0086201c1f,0xa60079211c1d,0xaa007d221c1d,0x9e0074221c1c,0x3e002d2c1a12,0x4800362d1a12,0x3200232d1a11,0x3300252f1a10,0x350027311a0f,0x15000b311a0e,0x321a0d,0x331a0c,0x341a0c,0x341a0b,0x361a0a,0x371a09,0x371908,0x381907,0x391906,0x3a1906,0x3a1905,0x3b1904,0x3c1903,0x3d1902,0x3e1901,0x110010401901,0x2b002b411802,0x330032411803,0x3d003b421803,0x440042421804,0x4c0049421805,0x540050421806,0x5a0056431806,0x61005c431807,0x690062431808,0x700068431809,0x7c007344180a,0x83007744170b,0x8a007c44170c,0x91008244170d,0x99008744170e,0xa0008b44170f,0xa70090441710,0xaf0095441711]
  | 19 => #[0xb60099441712,0xb30096431712,0xba009b431713,0xc2009f431714,0xc0009c431614,0xc700a0431615,0xc5009d421615,0xcc00a1421616,0xd300a4421617,0xd100a2411617,0xd800a6411618,0xdd00a7401619,0xda00a53f1619,0xe200a83f161a,0xdf00a43f151a,0xe400a53e151b,0xe900a53d151c,0xe600a33c151c,0xee00a63c151d,0xeb00a43b151d,0xe800a23a151d,0xe7009d38141e,0xe4009b37141e,0xec009e37141f,0xe9009c36141f,0xe6009a35141f,0xe3009834141f,0xdf009334131f,0xdc009133131f,0xd9008f32131f,0xd6008d31131f,0xd3008a30131f,0xcf00882f131f,0xc3007f2f121e,0xbf007d2e121e,0xbc007a2d121e,0xb300762d121d,0xa100692c111c,0x9700632c111b,0x8d005d2c111a,0x8200572c1119,0x77004f2c1118,0x73004a2c1018,0x6600422c1017,0x5900392c1016,0x5200342d1015,0x4200282d1014,0x3a00232e1013,0x1700082e0f12,0x2f0f11,0x300f10,0x300f0f,0x310f0f,0x310f0e,0x320f0d,0x320e0c,0x330e0c,0x340e0b,0x340e0a,0x350e0a,0x350e09,0x360e08,0x370e07,0x380e06]
  | 20 => #[0x380d06,0x390d05,0x3a0d04,0x3b0d03,0x3c0d03,0x3c0d02,0x3d0d01,0x3e0d00,0x3f0d00,0x3f0c00,0x400c00,0x240024410c01,0x340033420c02,0x390037420c03,0x420040430c03,0x4e004a440c04,0x590053450b05,0x5e0056450b06,0x63005b460b06,0x6d0061470b07,0x720063470b08,0x7b0068480b09,0x84006c490b0a,0x8d00724a0b0b,0x9400784b0a0c,0x9c007d4c0a0d,0xa300824d0a0e,0xa800824d0a0f,0xab00874e0a0f,0xb000874e0a10,0xb7008c4f0a11,0xba0090500a11,0xbb0090500912,0xbe0095510912,0xc20095510913,0xc70095510914,0xc90099520914,0xcd0099520915,0xd0009d530915,0xd4009d530916,0xd4009d530817,0xd600a1540817,0xda00a1540818,0xe000a5550819,0xdd00a555071a,0xe000a555071b,0xe200a956071b,0xe400a555071c,0xe500a956071c,0xe800a956071d,0xe100a154061f,0xd500a154051f,0xd4009d53051f,0xd3009952051f,0xc4009952041f,0xc3009551041f,0xc1009050041f,0xc0008c4f041f,0xbd00874e041e,0xab00874e031e,0xaa00824d031e,0xa9007d4c031e,0xa600784b031d,0x8e00784b021d]
  | 21 => #[0x8d00724a021d,0x8c006c49021c,0x8a006648021c,0x89006648021b,0x88005f47021b,0x87005f47021a,0x85005846021a,0x650058460119,0x640050450119,0x620048440118,0x60003e430117,0x5c0033420116,0x330033420015,0x240024410014,0x400013,0x400012,0x3f0011,0x3f0010,0x3f000f,0x3e000f,0x3e000e,0x3e000d,0x3e000c,0x3e000b,0x3e000a,0x3e0009,0x3d0008,0x3e0007,0x3e0006,0x3e0005,0x3e0004,0x3e0003,0x3e0002,0x3f0200,0x400300,0xb000a400301,0x130010400302,0x1a0015400303,0x290024410303,0x2e0024410304,0x350029410405,0x420033420406,0x4e003e430407,0x52003e430408,0x5c0048440409,0x60004844040a,0x69005045040b,0x71005045050c,0x75005846050c,0x7d005f47050d,0x81005f47050e,0x89006648050f,0x90006c490510,0x99006c490611,0x9c00724a0611,0xa300784b0612,0xa9007d4c0613,0xad007d4c0614,0xb000824d0614,0xb600874e0615,0xbb00874e0715,0xc2008c4f0716,0xc5008c4f0717,0xc80090500717]
  | 22 => #[0xce0095510718,0xd40099520719,0xd6009d530719,0xe100a154081a,0xe700a555081b,0xec00a956081c,0xee00ad57081c,0xf800ad57091d,0xfa00b158091d,0xfc00b559091d,0xff00b559091e,0x10700b85a0a1e,0x10d00bc5b0a1f,0x10e00bf5c0a1f,0x11400bf5c0b1f,0x11000bf5c0b1e,0x11500bf5c0c1e,0x11300bc5b0c1e,0x10f00bc5b0c1d,0x11100b85a0d1d,0x10d00b85a0d1c,0x10b00b5590d1c,0x10600b5590d1b,0x10400b1580d1b,0xff00b1580d1a,0xfd00ad570d1a,0xf800ad570d19,0xfc00ad570e19,0xfa00a9560e19,0xf200a5550e18,0xeb00a1540e17,0xe4009d530e16,0xde009d530e15,0xdc0099520e15,0xd70095510f14,0xcf0091500f13,0xc700904f0f12,0xbf008f4e0f11,0xbc008e4d0f11,0xb6008d4d0f10,0xae008a4c0f0f,0xad008c4b100f,0xa7008a4b100e,0x9e00864a100d,0x95008049100c,0x8b007a48100b,0x86007748100a,0x82007347100a,0x78006c461009,0x720069461108,0x670060451107,0x5c0057441106,0x4f004c431105,0x490046431104,0x3b0039421103,0x310030411103,0x2a0029411102,0xf000f401101,0x401100,0x3f1200,0x3e1200,0x3e1201,0x3d1202,0x3d1203]
  | 23 => #[0x3c1203,0x3c1204,0x3c1205,0x3b1306,0x3a1307,0x3a1308,0x1d00163a1309,0x3100283a130a,0x22001a39130a,0x35002b39130b,0x44003839130c,0x53004539140d,0x57004738140e,0x62005038140f,0x6d0058381410,0x770060381411,0x810067381412,0x8f0071391413,0x980077391414,0x9a007a391514,0xa30080391515,0xab0085391516,0xb8008d3a1517,0xc000913a1518,0xc300943b1518,0xcb00973b1519,0xd1009e3c1619,0xd900a13c161a,0xe400a73d161b,0xeb00aa3d161c,0xee00ac3e161c,0xf100ae3f161c,0xf900b03f161d,0xfb00b240161d,0x10800ba41171e,0x10a00bb42171e,0x10c00bc43171e,0x11300be43171f,0x11500bf44171f,0x11700c045171f,0x11900c146171f,0x11b00c247171f,0x11d00c348171f,0x12000c848181f,0x12200c949181f,0x12400ca4a181f,0x12600ca4b181f,0x11e00c94b181e,0x12000ca4c181e,0x12200cb4d181e,0x11d00ce4d191d,0x11f00cf4e191d,0x11800ce4e191c,0x11100cc4e191b,0x11300cd4f191b,0x10c00cb4f191a,0x10500c94f1919,0xfe00c74f1918,0x10000cb4f1a18,0xf900c84f1a17,0xf200c54f1a16,0xeb00c34f1a15,0xe900c14e1a15,0xe200be4e1a14]
  | 24 => #[0xdc00ba4e1a13,0xd200b54d1a12,0xcc00b14d1a11,0xc900af4c1a11,0xc200ab4c1a10,0xbc00a74c1a0f,0xba00a64b1b0f,0xb300a24b1b0e,0xa9009a4a1b0d,0xa300954a1b0c,0x98008d491b0b,0x8e0085481b0a,0x84007c471b09,0x7d0076471b08,0x72006d461b07,0x6b0067461b06,0x660062451b06,0x5a0057441b05,0x530051441b04,0x450044431b03,0x3d003c421b03,0x360036421b02,0x240024411c01,0x3e1c00,0x3d1c01,0x3c1c02,0x3c1c03,0x3b1c03,0x3a1c04,0x391c05,0x381c06,0x371c07,0x361c08,0x351c09,0x351c0a,0x341c0a,0x331c0b,0x321c0c,0x311c0d,0x301c0e,0x2e0022301c0f,0x2200172f1d0f,0x3100242e1d10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x66004e291d15,0x6f0055281d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0x8d006c261d19,0x880067251d19,0x950071251d1a,0xae0083251d1c,0xd6009f261e1f,0xd900a2271e1f,0xdc00a5281e1f,0xe000a7291e1f,0xe300aa2a1e1f]
  | 25 => #[0xe600ac2b1e1f,0xdf00a92c1e1e,0xe200ac2d1e1e,0xe500ae2e1e1e,0xde00ab2f1e1d,0xe100ae301e1d,0x3f1d00,0x3e1d01,0x3e1d02,0x3e1d03,0x3d1d03,0x3d1d04,0x3c1d05,0xd000a3c1d06,0x3b1d06,0x13000f3b1d07,0x1a00163a1d08,0x32002c3a1d09,0x370030391d0a,0x2a0023381d0a,0x3d0035381d0b,0x44003a371d0c,0x4a003f361d0d,0x510045351d0e,0x5f0051351d0f,0x58004a341d0f,0x5f004f331d10,0x9100702a1c18,0x8c006c291c18,0x990075291c19,0x940071281c19,0x8f006d271c19,0x9c0076271c1a,0x970072261c1a,0xa7007c241c1c,0xa20078231c1c,0xae0080231c1d,0xb70082201b1f,0xab007a201b1e,0xa00071211a1d,0xa40075221a1d,0x97006d221a1c,0x9c0070231a1c,0x8f0067231a1b,0x870062241a1a,0x7f005d251a19,0x840061261a19,0x770057261a18,0x620047281916,0x590040291915,0x4f00392a1914,0x5700402b1914,0x4500312b1913,0x3a00292c1912,0x4500322d1912,0x2e001e2d1911,0x3b002a2e1911,0x2f00212f1910,0x22001530190f,0x2e002031180f,0x31180e,0x32180d,0x33180c,0x34180c]
  | 26 => #[0x34180b,0x35180a,0x36180a,0x371809,0x371808,0x381807,0x391806,0x3a1706,0x3e1701,0x3e1700,0x3f1700,0x401700,0x100010401701,0x2b002a411702,0x330032411703,0x4b0048421605,0x53004f421606,0x60005b431607,0x680061431608,0x6f0066431609,0x7b007044160a,0x82007644160b,0x89007b44160c,0x88007944150c,0x8f007e44150d,0x96008344150e,0x9d008744150f,0xa5008c441510,0xac0090441511,0xb30094441512,0xb00091431512,0xb50092431413,0xbc0096431414,0xc40099431415,0xc10097421415,0xc8009a421416,0xcf009d421417,0xcd009b411417,0xd4009e411418,0xd9009f401419,0xd6009a401319,0xd300983f1319,0xda009b3f131a,0xde009b3e131b,0xe3009c3d131c,0xe0009a3c131c,0xe7009c3c131d,0xe100953b121d,0xde00943a121d,0xe3009439121e,0xe0009238121e,0xdd009137121e,0xe5009337121f,0xde008c36111f,0xdb008a35111f,0xd8008834111f,0xd4008633111f,0xd1008432111f,0xce008231111f,0xca007c31101f,0xc6007a30101f,0xc300782f101f,0xba00752f101e,0xb700722e101e]
  | 27 => #[0xb300702d101e,0xa600662d0f1d,0x98005e2c0f1c,0x8e00592c0f1b,0x7f004d2c0e1a,0x7400472c0e19,0x6900402c0e18,0x5c00372c0e17,0x4800272c0d16,0x4100232d0d15,0x2d00152d0d14,0x23000f2e0d13,0x2e0d12,0x2f0d11,0x2f0c11,0x300c10,0x300c0f,0x310c0e,0x320c0d,0x320c0c,0x330b0c,0x340b0a,0x350b09,0x360b08,0x570050450905,0x5c0052450906,0xa800874e0710,0xb70095510613,0xba0095510614,0xc00099520615,0xc6009d530616,0xc2009d530517,0xc600a1540518,0xcb00a5550519,0xc100a555041a,0xc200a555041b,0xc400a956041b,0xc400a555041c,0xc500a956041c,0xc600a956041d,0xb000a956031d,0xb000a555031d,0xb000a555031e,0xa500a555021e,0xa100a154021f,0x9d009d53021f,0x99009952021f,0x95009551011f,0x90009050011f,0x8c008c4f011f,0x8700874e001e,0x8200824d001e,0x7d007d4c001e,0x7800784b001d,0x7200724a001d,0x6c006c49001c,0x66006648001c,0x66006648001b,0x5f005f47001b,0x5f005f47001a,0x58005846001a,0x580058460019,0x500050450019,0x480048440018]
  | 28 => #[0x3e003e430017,0x330033420016,0x1f00063e010b,0x1600043e010a,0x800003e0109,0x3d0108,0x3e0107,0x3e0106,0x3e0205,0x3e0204,0x3e0203,0x3e0202,0x3f0201,0x330033420004,0x330033420005,0x41003e430106,0x4c0048440108,0x540050450109,0x55005045010a,0x5a005846010a,0x5b005846010b,0x6c005f47020c,0x72006648020d,0x74006648020e,0x7a006c49020f,0x7d00724a020f,0x7f00724a0210,0x8300784b0211,0x86007d4c0211,0x93007d4c0312,0x9600824d0312,0x9b00874e0313,0x9d00874e0314,0x9f008c4f0314,0xa1008c4f0315,0xae0090500415,0xb20095510416,0xb40095510417,0xb60099520417,0xb80099520418,0xba009d530418,0xbe00a1540419,0xbf00a5550419,0xcd00a555051a,0xcf00a956051a,0xd100a956051b,0xd200ad57051b,0xd600b158051c,0xe600b85a061d,0xe900bc5b061e,0xf300bc5b071e,0xf900c25d071f,0x10200c25d081f,0xed00a5550b19,0xe600a1540b18,0xe0009d530b17,0xd90099520b16,0xd20095510b15,0xd40095510c15,0xcd0090500c14,0xc6008c4f0c13,0xbe00874e0c12,0xb600824d0c11,0xb500804c0d11]
  | 29 => #[0xb000804c0d10,0xa5007d4a0d0f,0x9f007c4a0d0e,0x960079490d0d,0x8d0075480d0c,0x840070470d0b,0x7b006c460e0a,0x710065450e09,0x6b0061450e08,0x600058440e07,0x54004e430e06,0x40003d420e04,0x3e1002,0x3d1004,0x3c1006,0x3b1007,0xe00093b1008,0x2a00223b1109,0x39002f3b110a,0x46003a3b110b,0x49003b3a110c,0x5400453a110d,0x5f004d3a110e,0x6900543a110f,0x72005b3a1110,0x8300683b1211,0x8b006e3b1212,0x9400733b1213,0x9c00783b1214,0xa0007b3c1214,0xa8007f3c1215,0xb200873c1316,0xbd008e3d1317,0xc500913d1318,0xc800933e1318,0xd000963e1319,0xdd009d40131a,0xe700a440141b,0xe900a541141b,0xf100a741141c,0xf300a842141c,0xfc00ab43141d,0xfe00ac44141d,0x10700af45141e,0x10c00b546151e,0x10e00b647151e,0x11500b747151f,0x11700b848151f,0x11900b949151f,0x11b00b94a151f,0x12200c04c161f,0x12400c14d161f,0x12600c24e161f,0x11f00c14e161e,0x12100c14f161e,0x12300c74f171e,0x12500c850171e,0x11e00c750171d,0x12000c851171d,0x11900c751171c,0x11300c651171b,0x10c00c451171a,0x10500c3511719,0x10700c8511819]
  | 30 => #[0x10100c6511818,0xfa00c4511817,0xf100c0501816,0xeb00be501815,0xe400bc501814,0xe200ba4f1814,0xdb00b74f1813,0xd600b74f1912,0xd400b54e1912,0xcd00b14e1911,0xc400ab4d1910,0xbd00a84d190f,0xb400a14c190e,0xab009a4b190d,0xa400964b190c,0x9a008e4a190b,0x91008649190a,0x86007e481909,0x6900512a1c15,0x720057291c16,0x7f0062291c17,0x870068281c18,0xa7007e271c1b,0xb30086271c1c,0xb6008a271d1c,0xc10091271d1d,0xcc0098271d1e,0xcf009b281d1e,0xe600ab2c1d1f,0xe900ae2d1d1f,0xec00b02e1d1f,0xef00b32f1d1f,0xe600ad2f1d1e,0xe900b0301d1e,0xec00b2311d1e,0xef00b5321d1e,0xe500af321d1d,0xe800b2331d1d,0xeb00b4341d1d,0xe700b5351e1c,0xea00b7361e1c,0xe100b2361e1b,0xe400b5371e1b,0xdb00af371e1a,0xde00b2381e1a,0xd500ac381e19,0xd800af391e19,0xdc00b23a1e19,0xd300ac3a1e18,0xd600af3b1e18,0xcd00aa3b1e17,0xd100ad3c1e17,0xc800a73c1e16,0xc300a43d1e15,0xba009f3d1e14,0xbe00a23e1e14,0xb5009c3e1e13,0xb000993f1e12,0xa800933f1e11,0xa30091401e10,0x9b008a401e0f,0x920084401e0e,0x8d0081411e0d,0x85007a411e0c]
  | 31 => #[0x7c0073411e0b,0x74006c411e0a,0x6b0064411e09,0x62005d411e08,0x590055411e07,0x50004d411e06,0x470045411e05,0x3e003c411e04,0x350034411e03,0x3c1e04,0x3a1e06,0x3a1e07,0x391e08,0x24001e391e09,0x190013371e0a,0x34002c371e0b,0x3b0032361e0c,0x2f0026351e0c,0x38002e341e0d,0x4b003f341e0e,0x520045331e0f,0x4a003d321e0f,0x5a004b321e10,0x5f004e311d11,0x580047301d11,0x60004d2f1d12,0x6800532e1d13,0x7000592d1d14,0x6a00542c1d14,0x78005f2c1d15,0x72005a2b1d15,0x7a005f2a1d16,0x87006a2a1d17,0x820065291d17,0x8a006b281d18,0x91006d241d1a,0x9d0076241d1b,0x990072231d1b,0xa10078221d1c,0x6f0054291b16,0x66004e2a1b15,0x65004e2c1b14,0x5500402c1b13,0x51003e2e1a12,0x4800372f1a11,0x3f0030301a10,0x400032321a0f,0x2a001e321a0e,0x1c0013331a0d,0x24001b351a0c,0x351a0b,0x371a0a,0x381a09,0x381908,0x391907,0x3b1905,0x3c1904,0x3d1903,0x3c003a411804,0x5c0057421807,0x64005d421808,0x6c0064421809,0x74006a42180a,0x7b006f42170b]
  | 32 => #[0x82007542170c,0x8a007b42170d,0x92008042170e,0x99008542170f,0xa1008a421710,0xa9008f421711,0xad0091411712,0xb50096411713,0xb90098401714,0xb80095401614,0xbf0099401615,0xbc00963f1615,0xc3009a3f1616,0xcb009e3f1617,0xc8009b3e1617,0xd0009f3e1618,0xcc009c3d1618,0xd400a03d1619,0xd6009f3b161a,0xd3009b3b151a,0xd8009c3a151b,0xdd009d39151c,0xda009b38151c,0xe2009e38151d,0xdf009c37151d,0xdc009a36151d,0xde009735141e,0xdb009534141e,0xd7009233141e,0xe0009633141f,0xdd009432141f,0xda009231141f,0xd6008f30141f,0xcc00862e131f,0xc900842d131f,0xc500812c131f,0xb400752b121e,0xb100722a121e,0xa7006d2a121d,0xa3006a29121d,0x94005f29111c,0x89005829111b,0x7e005129111a,0x720049291119,0x6b00452a1118,0x6600402a1018,0x5900372a1017,0x49002b2a1016,0x4000252b1015,0x2a00142b1014,0x37001f2c1014,0x1c000b2c1013,0x2d0f12,0x2e0f11,0x2f0f10,0x2f0f0f,0x300f0e,0x310f0d,0x330e0b,0xa0007d4c0a0e,0xb400874e0a11,0xb9008c4f0912,0xc00090500913,0xcb0095510915]
  | 33 => #[0xd20099520916,0xd10099520817,0xd7009d530818,0xdb009d530819,0xd9009d53071a,0xdc009d53071b,0xde00a154071b,0xe200a154071c,0xe0009d53071c,0xe3009d53071d,0xdd009d53061e,0xdc009952061e,0xde009952061f,0xd1009551051f,0xd0009050051f,0xce008c4f051f,0xbf00874e041f,0xbd00824d041f,0xbc007d4c041f,0xba00784b041f,0xb800784b041e,0xa600724a031e,0xa4006c49031e,0xa1006648031d,0x9f005f47031d,0x8a005f47021d,0x88005846021d,0x87005846021c,0x86005045021c,0x82004844021b,0x7e003e43021a,0x5f0033420119,0x5d0024410119,0x5c0024410118,0x58000b400117,0x52000b3f0116,0x3f0015,0x3e0014,0x3e0013,0x3e0012,0x3d0012,0x3d0011,0x3d0010,0x3d000f,0x3c000f,0x3c000e,0x3c000d,0x3c000c,0x3c000b,0x3c000a,0x3c0009,0x3c0008,0x3c0007,0x3d0006,0x3d0005,0x3d0004,0x3d0003,0x3e0001,0x380033420304,0x3e0033420405,0x4a003e430406,0x580048440408,0x620050450409,0x65005045040a]
  | 34 => #[0x6a005846040a,0x6e005846040b,0x79005f47050c,0x81006648050d,0x85006648050e,0x8d006c49050f,0x9000724a050f,0x9400724a0510,0x9f00784b0611,0xa2007d4c0611,0xa6007d4c0612,0xa900824d0612,0xaf00874e0613,0xb300874e0614,0xb5008c4f0614,0xb9008c4f0615,0xc00090500715,0xc60095510716,0xca0095510717,0xcc0099520717,0xd00099520718,0xd2009d530718,0xd800a1540719,0xda00a5550719,0xe300a555081a,0xe500a956081a,0xe900a956081b,0xeb00ad57081b,0xf000b158081c,0x10900bc5b0a1e,0x11000c25d0a1f,0x11600c25d0b1f,0x10d00b85a0c1d,0xf600a9560d19,0xf700a5550e19,0xf000a1540e18,0xe9009d530e17,0xe10099520e16,0xda0095510e15,0xd40091500f14,0xcc00904f0f13,0xc4008f4e0f12,0xb9008c4c0f11,0xb4008b4c0f10,0xab00884b0f0f,0xaa008a4a100f,0xa400884a100e,0x9b008349100d,0x91007d48100c,0x88007747100b,0x7e007046100a,0x730068451009,0x6e0065451108,0x62005b441107,0x560051431106,0x42003f421104,0x3e1202,0x3d1204,0x3c1306,0x3b1307,0x1a00143b1308,0x2e00273b1309,0x3d00343b130a,0x4a003f3b130b]
  | 35 => #[0x4d00403a130c,0x5a004c3a140d,0x6500543a140e,0x6f005c3a140f,0x7900633a1410,0x87006e3b1411,0x9000743b1412,0x9800793b1413,0xa0007e3b1414,0xa700853c1514,0xaf008a3c1515,0xb7008e3c1516,0xc200953d1517,0xca00993d1518,0xcd009b3e1518,0xd5009f3e1519,0xd800a13f1519,0xe500aa40161a,0xec00ad40161b,0xef00ae41161b,0xf600b141161c,0xf800b242161c,0x10200b543161d,0x10400b744161d,0x11000be45171e,0x11200bf46171e,0x11400c047171e,0x11f00c449171f,0x12100c44a171f,0x12300c54b171f,0x12700cb4c181f,0x12900cc4d181f,0x12b00cd4e181f,0x12400cc4e181e,0x12600cc4f181e,0x12800cd50181e,0x12300d150191d,0x12500d251191d,0x11e00d051191c,0x11700cf51191b,0x11000cd51191a,0x10900cc511919,0x10200ca511918,0x10400cd511a18,0xfd00cb511a17,0xf400c7501a16,0xee00c4501a15,0xe700c1501a14,0xe500c04f1a14,0xde00bc4f1a13,0xd700b94f1a12,0xd500b74e1a12,0xce00b34e1a11,0xc500ad4d1a10,0xbe00a94d1a0f,0xbd00a94c1b0f,0xb600a44c1b0e,0xac009d4b1b0d,0xa600984b1b0c,0x9c00914a1b0b,0x920088491b0a,0x870080481b09,0x6c00542a1d15,0x74005a291d16]
  | 36 => #[0xaa0082271d1b,0xe900af2c1e1f,0xec00b12d1e1f,0xef00b42e1e1f,0xf200b62f1e1f,0xe800b12f1e1e,0xeb00b3301e1e,0xee00b6311e1e,0xf100b8321e1e,0xe800b3321e1d,0xeb00b5331e1d,0xee00b8341e1d,0x3c1d04,0x3a1d06,0x3a1d07,0x391d08,0x22001c391d09,0x15000f371d0a,0x32002a371d0b,0x390030361d0c,0x2c0023351d0c,0x36002c341d0d,0x49003c341d0e,0x500042331d0f,0x48003a321d0f,0x580048321d10,0x8e0069241c1a,0x9a0073241c1b,0x96006f231c1b,0x69004d291916,0x6000472a1915,0x5f00472c1914,0x4e003a2c1913,0x4e003b2e1912,0x4500342f1911,0x3c002c301910,0x31002431190f,0x3a002c32180f,0x21001632180e,0x10000833180d,0x1c001335180c,0x35180b,0x37180a,0x381809,0x381808,0x391807,0x3a1806,0x3b1705,0x3c1704,0x3d1703,0x3b0039411604,0x5b0055421607,0x62005c421608,0x6a0062421609,0x72006842160a,0x7a006e42160b,0x81007342160c,0x80007242150c,0x88007742150d,0x8f007c42150e,0x97008142150f,0x9e0086421510,0xa5008a421511,0xaa008c411512]
  | 37 => #[0xaf008d411413,0xb4008f401414,0xbb0092401415,0xb800903f1415,0xbf00933f1416,0xc700973f1417,0xc300943e1417,0xcb00973e1418,0xc800953d1418,0xcf00983d1419,0xce00923b131a,0xd200933a131b,0xd7009439131c,0xd4009238131c,0xdb009538131d,0xd5008e37121d,0xd2008c36121d,0xd7008d35121e,0xd3008b34121e,0xd0008833121e,0xd8008c33121f,0xcb008030111f,0xc7007e2f111f,0xc4007b2e111f,0xc000792d111f,0xbc00732d101f,0xb800712c101f,0xab006a2b101e,0xa800672a101e,0x99005d2a0f1d,0x950059290f1d,0x8a0054290f1c,0x80004d290f1b,0x6e0041290e1a,0x620038290e19,0x5b00352a0e18,0x4d002b2a0e17,0x3300172a0d16,0x2800112b0d15,0x2b0d14,0x1b00092c0d14,0x2c0d13,0x2d0d12,0x2e0d11,0x2e0c11,0x2f0c10,0x2f0c0f,0x300c0e,0x310c0d,0x320b0c,0x330b0b,0x99007d4c070e,0xab00874e0711,0xae008c4f0612,0xb40090500613,0xbe0095510615,0xc30099520616,0xbf0099520517,0xc4009d530518,0xc7009d530519,0xbe009d53041a,0xbf009d53041b,0xc100a154041b,0xc200a154041c]
  | 38 => #[0xc1009d53041c,0xc2009d53041d,0xaf009d53031d,0xaf009d53031e,0xaf009952031e,0x99009952021e,0x95009551021f,0x90009050021f,0x90008c4f021f,0x8700874e011f,0x8200824d011f,0x7d007d4c011f,0x7800784b011f,0x7800784b001e,0x7200724a001e,0x6c006c49001e,0x66006648001d,0x5f005f47001d,0x58005846001d,0x58005846001c,0x50005045001c,0x48004844001b,0x3e003e43001a,0x330033420019,0x240024410019,0x240024410018,0x400017,0x3f0016,0x3c010b,0x3c010a,0x3c0109,0x3c0108,0x3c0107,0x3d0106,0x3d0205,0x3d0204,0x3d0203,0x3e0201,0x3f0600,0x400600,0xc000c400601,0x160014400602,0x1e001b400603,0x260021400604,0x2f0029400705,0x37002e400706,0x3f0036410706,0x460039410707,0x4c003c410708,0x52003f410709,0x5e004542070a,0x63004642070b,0x70005043080c,0x76005143080d,0x7f005344080e,0x85005344080f,0x88005445080f,0x8e0054450810,0x99005d460911,0x9e005d460912,0xa2005f470912,0xaa0066480913,0xaf0066480914,0xb2006c490914]
  | 39 => #[0xb6006c490915,0xbd00724a0a15,0xc200724a0a16,0xc900784b0a17,0xd1007d4c0a18,0xd800824d0a19,0xda00874e0a19,0xe5008c4f0b1a,0xec0090500b1b,0xf30095510b1c,0xf50099520b1c,0xfa0099520b1d,0xfc009d530b1d,0x100009d530c1d,0x10200a1540c1d,0x10700a1540c1e,0x10900a5550c1e,0x10b00a9560c1e,0x11400a9560d1f,0x11600ad570d1f,0x11800b1580d1f,0x11e00b5590e1f,0x11900b5590e1e,0x11d00b5590f1e,0x11700b5590f1d,0x11600b1580f1d,0x11000b1580f1c,0x11400b158101c,0x10c00ad57101b,0x10700ad57101a,0x10500a956101a,0xff00a9561019,0xfd00a5551019,0xf800a5551018,0xf800a1541118,0xf300a1541117,0xf000a1531117,0xeb00a1531116,0xe300a0521115,0xdb009f511114,0xd8009e501114,0xd3009e501113,0xca009c4f1112,0xc4009d4e1211,0xbb009a4d1210,0xb200954c120f,0xa900904b120e,0xa0008b4a120d,0x9a00884a120c,0x97008549120c,0x8e008048130b,0x88007c48130a,0x84007847130a,0x7e0074471309,0x74006c461308,0x690062451307,0x62005e451306,0x5d0058441306,0x50004d431305,0x4a0047431304,0x3c003a421403,0x2b002a411402,0x240024411401,0x401400]
  | 40 => #[0x3f1400,0x3e1400,0x3d1401,0x3d1402,0x3c1403,0x3b1503,0x3b1504,0x3a1505,0x3a1506,0x391506,0x391507,0x381508,0x381509,0x37150a,0x36160b,0x28001d36160c,0x11000935160c,0x30002435160d,0x42003435160e,0x51004135160f,0x49003934160f,0x570045341610,0x64004f341611,0x700059341612,0x6a0053331612,0x78005f331713,0x830067331714,0x8d006f331715,0x970076331716,0xa50080341717,0xaf0086341718,0xb8008b341719,0xbc008e351719,0xc4009335171a,0xc7009735181a,0xd0009c35181b,0xd3009e36181b,0xdc00a336181c,0xdf00a537181c,0xe700a937181d,0xea00ab38181d,0xf600b139181e,0xfb00b73a191e,0xfe00b93b191e,0x10600bc3b191f,0x10900bd3c191f,0x10b00bf3d191f,0x10e00c13e191f,0x11000c23f191f,0x11300c440191f,0x11500c541191f,0x11800c9411a1f,0x11a00cb421a1f,0x11c00cc431a1f,0x11400c9431a1e,0x11600cb441a1e,0x11800cc451a1e,0x11200cb461a1d,0x11400cc471a1d,0x10c00ca471a1c,0x11100cf481b1c,0x10900cc481b1b,0x10400cb491b1a,0xfc00c8491b19]
  | 41 => #[0xf700c64a1b18,0xf000c34a1b17,0xe800c04a1b16,0xe100bc4a1b15,0xda00b84a1b14,0xd300b44a1b13,0xcd00b24a1c12,0xc300ab491c11,0xbc00a7491c10,0xb500a2491c0f,0xab009a481c0e,0xa40095481c0d,0x9d0090481c0c,0x99008d471c0c,0x920088471c0b,0x8b0082471c0a,0x87007e461c0a,0x800079461c09,0x75006f451c08,0x6d0069451c07,0x61005d441c06,0x540051431c05,0x4d004b431c04,0x3e003c421c03,0x2c002b411c02,0x240024411d01,0x401d00,0x3e1d00,0x3d1d01,0x3c1d02,0x3c1d03,0x3b1d03,0x3a1d04,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c,0x311d0d,0x70001301d0e,0x320025301d0f,0x800063281e17,0x7a005e271e17,0x880069271e18,0x830064261e18,0x90006f261e19,0x8b006a251e19,0x940070241e1a,0x9c0076231e1b,0xa8007f231e1c,0xa4007b221e1c,0xb10084221e1d,0xad0080211e1d,0xb90089211e1e,0xb50085201e1e,0xc1008e201e1f,0xc40091211e1f,0xc80094221e1f,0xcc0097231e1f,0xcf009a241e1f]
  | 42 => #[0xc70095251e1e,0xcb0098261e1e,0xce009b271e1e,0xc70097281e1d,0xcb009a291e1d,0xc300962a1e1c,0xc700992b1e1c,0xc000962c1e1b,0xc300992d1e1b,0xb900922d1e1a,0xbd00952e1e1a,0xb600912f1e19,0xba0094301e19,0xb30091311e18,0xad008d321e17,0xb10090331e17,0xa70089331e16,0xa00085341e15,0x9a0081351e14,0x9f0085361e14,0x94007e361e13,0x8f007a371e12,0x880075381d11,0x8c0079391d11,0x820071391d10,0x7d006e3a1d0f,0x78006b3b1d0e,0x6e00623b1d0d,0x6300593b1d0c,0x6a005f3c1d0c,0x5f00563c1d0b,0x5b00533d1d0a,0x5000493d1d09,0x4d00473e1d08,0x41003d3e1d07,0x3400313e1d06,0x3400313f1d05,0x2600253f1d04,0x1500143f1d03,0x3f1d02,0x3f1d01,0xa00083d1d05,0x2600233d1d06,0x2900253c1d07,0x510046371c0d,0x5e004f351c0f,0x6a0058331c11,0x780062311c13,0x7f0066301c14,0x85006b2f1c15,0x8c00702e1c16,0x9300742d1c17,0x8f00702c1c17,0x9300712b1b18,0x960072291b19,0xa00077261b1b,0xa40078241b1c,0xb0007a20191f,0xa4007220191e,0xa8007621191e,0x95006823181c,0x88006023181b,0x80005a24181a,0x780055251819]
  | 43 => #[0x7d005a261819,0x70004f261818,0x760055271818,0x670049271817,0x6d004f281817,0x5a003f281716,0x510038291715,0x4700312a1714,0x5000392b1714,0x3d00292b1713,0x3100202c1712,0x2300142d1711,0x3200222e1711,0xb00032e1710,0x2f170f,0x14000a30170f,0x30170e,0x31160d,0x32160c,0x33160b,0x34160a,0x35160a,0x351609,0x361608,0x371607,0x381606,0x391605,0x3a1504,0x3c1503,0x3c1502,0x3d1501,0x3e1500,0x3f1500,0x401500,0x100010401501,0x320031411403,0x430041421404,0x51004d431405,0x580053431406,0x64005e441407,0x6b0064441408,0x720069441409,0x79006e44140a,0x7c007145130a,0x83007545130b,0x8a007a45130c,0x90007e45130d,0x9b008546130e,0xa1008946130f,0xa8008c461310,0xaf0090461311,0xad008c461211,0xb4008f461212,0xba0092461213,0xbe0093451214,0xc50095451215,0xcb0097451216,0xd00094451117,0xcd0093441117,0xd40095441118,0xd80095431119,0xdc009542111a,0xe3009742111b,0xe1009641111b]
  | 44 => #[0xe4009141101c,0xe2009040101c,0xe600903f101d,0xe3008f3e101d,0xe7008f3d101e,0xe000873c0f1e,0xdd00863b0f1e,0xe400873b0f1f,0xe100863a0f1f,0xde0084390f1f,0xdb0083380f1f,0xd7007c380e1f,0xd4007b370e1f,0xd10079360e1f,0xcd0078350e1f,0xca0076340e1f,0xc70074330e1f,0xc2006e330d1f,0xba006b330d1e,0xb70069320d1e,0xb30067310d1e,0xab0064310d1d,0xa80062300d1d,0xa2005b300c1d,0x9600552f0c1c,0x8d00512f0c1b,0x88004e2e0c1b,0x7f00492e0c1a,0x7900432e0b1a,0x6f003d2e0b19,0x6400372e0b18,0x5800302e0b17,0x4b00282e0b16,0x3300162e0a15,0x2c00122f0a14,0xa00012f0a13,0x2f0a12,0x300a12,0x300a11,0x310910,0x31090f,0x32090e,0x32090d,0x33090c,0x34090b,0x35080a,0x360809,0x360808,0x370807,0x380806,0x390705,0x3a0704,0x3b0703,0x3c0703,0x3c0702,0x3d0701,0x3e0700,0x3f0700,0x240024410601,0x270025410602,0x370033420603,0x3f003e430603,0x43003e430604,0x4f0048440605]
  | 45 => #[0x590050450606,0x580050450506,0x610058460507,0x6a005f470508,0x6e005f470509,0x76006648050a,0x7a006c49050a,0x7e006c49050b,0x8200724a040c,0x8600784b040c,0x8900784b040d,0x8f007d4c040e,0x92007d4c040f,0x9500824d040f,0x9b00874e0410,0x9e00874e0411,0xa1008c4f0411,0x9b008c4f0312,0x9e0090500312,0xa00090500313,0xa30095510314,0xa70099520315,0x990099520215,0x9d009d530216,0x9d009d530217,0xa100a1540218,0xa100a1540219,0xa500a5550219,0xa500a555011a,0xa900a956011b,0xa900a956011c,0xa900a956011d,0xa900a956001d,0xa900a956001e,0xa900a956001f,0xa500a555001f,0xa100a154001f,0x9d009d53001f,0x99009952001f,0x95009551001f,0x7800784b001c,0x6c006c490119,0x660066480119,0x65005f470118,0x640058460117,0x630050450116,0x7a0050450215,0x770048440215,0x740048440214,0x71003e430214,0x6e003e430213,0x680033420212,0x650033420211,0x600024410211,0x660024410310,0x62002441030f,0x5d002140030f,0x58002140030e,0x53002140030d,0x4f002140030c,0x4c00283f040c,0x4600273f040b,0x4000253f040a,0x3900233f0409]
  | 46 => #[0x3200203f0408,0x2a001c3f0407,0x2100173f0406,0x1a00133f0505,0x900053f0504,0x3f0503,0x3f0502,0x3f0501,0x3f0500,0x2c0029410603,0x32002c410604,0x390032410705,0x47003d420706,0x530044430707,0x580045430708,0x630049440709,0x68004a44070a,0x72005045070b,0x79005345080c,0x7d005846080c,0x86005f47080d,0x8b005f47080e,0x93006648080f,0x9b006c490810,0xa3006c490911,0xa600724a0911,0xae00784b0912,0xb5007d4c0913,0xba007d4c0914,0xbc00824d0914,0xc300874e0915,0xc700874e0a15,0xce008c4f0a16,0xd3008c4f0a17,0xd50090500a17,0xdc0095510a18,0xe30099520a19,0xe5009d530a19,0xf000a1540b1a,0xf600a5550b1b,0xfd00a9560b1c,0xff00ad570b1c,0x10300ad570b1d,0x10500b1580b1d,0x10a00b1580c1d,0x10b00b5590c1d,0x11000b5590c1e,0x11200b85a0c1e,0x11d00bc5b0d1f,0x11e00bf5c0d1f,0x12300bf5c0e1f,0x11e00bf5c0e1e,0x12200bf5c0f1e,0x12000bc5b0f1e,0x11b00bc5b0f1d,0x11900b85a0f1d,0x11400b85a0f1c,0x11500b559101c,0x11000b559101b,0x10e00b158101b,0x10900b158101a,0x10100ad571019,0xfa00a5551118,0xe500a1531115]
  | 47 => #[0xc1009b4d1211,0xaf00934b120f,0x7a0070461309,0x100010401401,0x3e1401,0x3d1403,0x3c1504,0x3c1505,0x3b1506,0x3a1507,0x3a1508,0x23001c3a1509,0x36002d3a150a,0x28001f39150a,0x3c003239160b,0x4a003e39160c,0x57004939160d,0x5b004c38160e,0x66005538160f,0x71005e381610,0x7b0065381611,0x85006c381612,0x95007a391713,0x9e0080391714,0xa70086391715,0xb0008b391716,0xbc00933a1717,0xc500983a1718,0xc8009b3b1718,0xd0009f3b1719,0xd300a13c1719,0xdb00a53c171a,0xde00a93c181a,0xe900af3d181b,0xf100b23d181c,0xf300b43e181c,0xf600b63f181c,0xfe00b93f181d,0x10100bb40181d,0x10b00be41181e,0x10f00c442191e,0x11100c543191e,0x11900c743191f,0x11b00c844191f,0x11d00ca45191f,0x11f00cb46191f,0x12100cc47191f,0x12300cd48191f,0x12400ce49191f,0x12700d2491a1f,0x12900d34a1a1f,0x12b00d44b1a1f,0x12300d24b1a1e,0x12500d34c1a1e,0x12700d44d1a1e,0x12000d34d1a1d,0x12200d44e1a1d,0x11a00d24e1a1c,0x11c00d64e1b1c,0x11500d44e1b1b,0x11700d54f1b1b,0x11000d34f1b1a,0x10900d14f1b19,0x10200ce4f1b18]
  | 48 => #[0xfb00cb4f1b17,0xf400c84f1b16,0xed00c54f1b15,0xeb00c34e1b15,0xe400c04e1b14,0xdd00bd4e1b13,0xd500b94d1c12,0xce00b54d1c11,0xcb00b34c1c11,0xc400ae4c1c10,0xbe00aa4c1c0f,0xbb00a74b1c0f,0xb400a34b1c0e,0xaa009b4a1c0d,0xa300974a1c0c,0x99008e491c0b,0x8f0086481c0a,0x84007d471c09,0x7d0077471c08,0x72006d461c07,0x6b0068461c06,0x660063451c06,0x5a0057441c05,0x530051441c04,0x460044431c03,0x360036421c02,0x980074251e1a,0xa5007e251e1b,0xb10086251e1c,0xad0083241e1c,0xb8008b241e1d,0xc40092241e1e,0xd2009c251e1f,0x9e008a3d1d11,0x9500833d1d10,0x9100803e1d0f,0x8800793e1d0e,0x8400773f1d0d,0x7b00703f1d0c,0x7200683f1d0b,0x6e0066401d0a,0x65005f401d09,0x5c0057401d08,0x53004e401d07,0x490046401d06,0x3f003d401d05,0x350033401d04,0x2a0029401d03,0x1e001d401d02,0x110011401d01,0x1800133a1c08,0x30002a3a1c09,0x36002e391c0a,0x280021381c0a,0x3c0033381c0b,0x420038371c0c,0x49003d361c0d,0x4f0043351c0e,0x560048341c0f,0x5d004d331c10,0x640052321c11,0x6b0057311c12,0x650051301c12,0x72005c301c13]
  | 49 => #[0x7900612f1c14,0x74005c2e1c14,0x7b00612d1c15,0x8200662c1c16,0x8a006b2b1c17,0x8e006d2a1b18,0x8a0069291b18,0x91006e281b19,0x8c0069271b19,0x990073271b1a,0x94006e261b1a,0x9c0073251b1b,0x3d002a2d1712,0x2600182f1710,0x29001c31170f,0x31170e,0x32160d,0x33160c,0x34160c,0x34160b,0x36160a,0x371609,0x371608,0x381607,0x391606,0x3a1606,0x3a1605,0x3d1502,0x3e1501,0x4a0047421405,0x52004d421406,0x5f0059431407,0x66005f431408,0x6d0064431409,0x78006d44130a,0x7f007144130b,0x86007644130c,0x8d007a44130d,0x94007f44130e,0x9b008344130f,0xa20087441310,0xa9008a441311,0xa70087441211,0xae008b441212,0xab0088431212,0xb2008c431213,0xb8008e431214,0xbf0091431215,0xbd008f421215,0xc30092421216,0xc80090421117,0xc5008e411117,0xcc0090411118,0xd10091401119,0xcd008f3f1119,0xd400913f111a,0xd800913e111b,0xd9008c3d101c,0xd6008a3c101c,0xdd008c3c101d,0xda008a3b101d,0xd700883a101d,0xdb008939101e,0xd40081380f1e]
  | 50 => #[0xd1007f370f1e,0xd80081370f1f,0xd50080360f1f,0xd2007e350f1f,0xcf007c340f1f,0xc40072320e1f,0xc00070310e1f,0xbd006e300e1f,0xb400662f0d1f,0xac00632f0d1e,0xa800602e0d1e,0xa4005e2d0d1e,0x9b005a2d0d1d,0x9600532d0c1d,0x88004c2c0c1c,0x7e00472c0c1b,0x7400412c0c1a,0x6e003b2c0b1a,0x6200342c0b19,0x56002d2c0b18,0x4800242c0b17,0x3800192c0b16,0x24000c2d0a15,0x2d0a14,0x2e0a13,0x2e0a12,0x2f0a11,0x300910,0x30090f,0x31090e,0x32090c,0x34080a,0x350809,0x330033420602,0x4b0048440604,0x550050450605,0x5e0058460506,0x66005f470507,0x720066480509,0x8200724a050b,0x8c007d4c040d,0x9200824d040e,0x9800874e040f,0xa40090500411,0xa00095510312,0xa20095510313,0xa50099520314,0x9d009d530215,0xa100a1540217,0xa500a555011b,0xa500a555011c,0xa500a555001d,0xa500a555001e,0x90009050001f,0x8c008c4f001f,0x700033420215,0x6a0024410214,0x630016400213,0x5f0016400212,0x5500163f0211,0x5b00213f0310,0x5600203f030f,0x4f001e3e030f,0x49001e3e030e]
  | 51 => #[0x43001d3e030d,0x3d001b3e030c,0x4300243e040c,0x3c00213e040b,0x35001e3e040a,0x2c001a3e0409,0x3d0408,0x16000c3e0407,0x3e0406,0x3e0505,0x3e0504,0x3e0503,0x3e0502,0x3b0035420604,0x41003a420705,0x4e0042430706,0x5e0049440708,0x680050450709,0x6d005045070a,0x71005846070a,0x76005846070b,0x81005f47080c,0x8a006648080d,0x8e006648080e,0x96006c49080f,0x9a00724a080f,0x9e00724a0810,0xa900784b0911,0xac007d4c0911,0xb0007d4c0912,0xb300824d0912,0xbb00874e0913,0xbf00874e0914,0xc2008c4f0914,0xc6008c4f0915,0xcc0090500a15,0xd30095510a16,0xd70095510a17,0xda0099520a17,0xde0099520a18,0xe0009d530a18,0xe700a1540a19,0xe900a5550a19,0xf200a5550b1a,0xf400a9560b1a,0xf800a9560b1b,0xfa00ad570b1b,0x10000b1580b1c,0x10700b5590b1d,0x12000c25d0d1f,0x12500c25d0e1f,0x11200b5590f1c,0xf600a1541018,0xe800a0521116,0xe000a0511115,0xd0009d4f1113,0xc8009a4e1112,0xbe009a4c1211,0xb800974c1210,0xac00904a120f,0xa6008e4a120e,0x9d008849120d,0x94008248120c,0x8b007c47130b]
  | 52 => #[0x80007446130a,0x76006c451309,0x6f0067451308,0x64005d441307,0x570053431306,0x420040421304,0x3e1402,0x3d1503,0x3d1504,0x3c1506,0x3b1507,0x1f00193b1508,0x32002b3b1509,0x4100383b150a,0x4f00443b160b,0x5200463a160c,0x5e00503a160d,0x6800593a160e,0x7300603a160f,0x7c00683a1610,0x8b00733b1611,0x9300793b1612,0x9e00823b1713,0xa700873b1714,0xaa008b3c1714,0xb300903c1715,0xbb00953c1716,0xc7009c3d1717,0xcf00a03d1718,0xd200a33e1718,0xda00a63e1719,0xdd00a93f1719,0xe400ac3f171a,0xea00b240181a,0xf100b540181b,0xf400b641181b,0xfb00b941181c,0xfd00bb42181c,0x10700be43181d,0x10900c044181d,0x11300c345181e,0x11700c946191e,0x11900ca47191e,0x12600ce4a191f,0x12800cf4b191f,0x12a00d04c191f,0x12c00d14d191f,0x12e00d64d1a1f,0x13000d74e1a1f,0x12900d54e1a1e,0x12b00d64f1a1e,0x12d00d7501a1e,0x12500d6501a1d,0x12700d6511a1d,0x12000d5511a1c,0x12200d9511b1c,0x11b00d7511b1b,0x11400d5511b1a,0x10d00d3511b19,0x10600d1511b18,0xff00ce511b17,0xf600ca501b16,0xef00c7501b15,0xe800c4501b14]
  | 53 => #[0xe600c24f1b14,0xdf00bf4f1b13,0xda00bd4f1c12,0xd700bb4e1c12,0xd000b74e1c11,0xc700b14d1c10,0xc000ad4d1c0f,0xb700a64c1c0e,0xad009e4b1c0d,0xa6009a4b1c0c,0x9d00924a1c0b,0x920089491c0a,0x880080481c09,0x850068291e17,0x8d006e281e18,0x950073271e19,0xa1007c271e1a,0xad0085271e1b,0xb8008d271e1c,0xc30094271e1d,0xd2009e281e1e,0xa600923f1d11,0xa2008f401d10,0x9a0089401d0f,0x910082401d0e,0x8c007f411d0d,0x840079411d0c,0x7c0072411d0b,0x73006b411d0a,0x6a0064411d09,0x62005c411d08,0x590054411d07,0x50004c411d06,0x470044411d05,0x3e003c411d04,0x350034411d03,0x391c08,0x20001a391c09,0x11000b371c0a,0x300027371c0b,0x37002e361c0c,0x2a0021351c0c,0x340029341c0d,0x47003a341c0e,0x4e0040331c0f,0x450038321c0f,0x560046321c10,0x5d004c311c11,0x560045301c11,0x5e004b2f1c12,0x6600512e1c13,0x6e00572d1c14,0x6700512c1c14,0x75005c2c1c15,0x6f00572b1c15,0x77005c2a1c16,0x8500672a1c17,0x850064281b18,0x8f006a251b1a,0x97006f241b1b,0x620045291716,0x59003f2a1715,0x5800402c1714,0x4700322c1713]
  | 54 => #[0x4700342e1712,0x3e002c2f1711,0x340025301710,0x37002932170f,0x1c001132170e,0x33160d,0x35160b,0x37160a,0x381609,0x381608,0x391607,0x3b1605,0x3b0038411404,0x590053421407,0x61005a421408,0x680060421409,0x70006542140a,0x6f006442130a,0x76006942130b,0x7e006e42130c,0x85007342130d,0x8c007842130e,0x94007d42130f,0x9b0081421310,0xa20085421311,0xa00082421211,0xa40083411212,0xab0087411213,0xb00088401214,0xb7008b401215,0xb300883f1215,0xbb008c3f1216,0xbf008a3f1117,0xbc00883e1117,0xc3008a3e1118,0xc000883d1118,0xc7008b3d1119,0xc300883c1119,0xc800893b111a,0xcc00893a111b,0xcc008539101c,0xc9008338101c,0xd1008538101d,0xce008337101d,0xca008136101d,0xcf008235101e,0xc7007a340f1e,0xc40078330f1e,0xcc007a330f1f,0xc80078320f1f,0xc50076310f1f,0xc20074300f1f,0xb9006c2f0e1f,0xb6006a2e0e1f,0xb200672d0e1f,0xae00652c0e1f,0xa9005f2c0d1f,0x9c00582b0d1e,0x9800552a0d1e,0x8e00512a0d1d,0x830047290c1d,0x790041290c1c,0x6e003b290c1b,0x620034290c1a]
  | 55 => #[0x5a002d290b1a,0x4c0024290b19,0x4600212a0b18,0x3400152a0b17,0x1700052a0b16,0x2b0a15,0x2b0a14,0x2c0a14,0x2c0a13,0x2d0a12,0x2e0a11,0x2f0910,0x2f090f,0x30090e,0x31090d,0x33090b,0xa50095510315,0x990099520216,0x990099520217,0x9d009d530218,0x9d009d530219,0x9d009d53011a,0x9d009d53011b,0xa100a154011b,0xa100a154011c,0x9d009d53011c,0x9d009d53011d,0x9d009d53001d,0x8700874e001f,0x8200824d001f,0x7d007d4c001f,0x7800784b001f,0x6400163f0215,0x5b00163e0214,0x5700163e0213,0x5300153e0212,0x4c00143d0212,0x4700133d0211,0x4d001d3d0310,0x47001c3d030f,0x3e00183c030f,0x3600153c030e,0x2e00123c030d,0x24000d3c030c,0x2d00163c040c,0x22000f3c040b,0x1100053c040a,0x3c0409,0x3c0408,0x3c0407,0x3d0406,0x3d0505,0x3d0504,0x3d0503,0x3e0501,0xd000d400901,0x180017400902,0x21001f400903,0x2a0026400904,0x33002e400a05,0x3b0034400a06,0x43003c410a06,0x4a0041410a07,0x510045410a08]
  | 56 => #[0x570049410a09,0x630051420a0a,0x6a0054420a0b,0x76005e430b0c,0x7c0061430b0d,0x860065440b0e,0x8c0067440b0f,0x900069450b0f,0x96006a450b10,0x9f006c460b11,0xa70074460c12,0xaa0075470c12,0xb30077480c13,0xb80077480c14,0xbb0077490c14,0xc00078490c15,0xc300784a0c15,0xcb00804a0d16,0xd300814b0d17,0xdb00814c0d18,0xe300824d0d19,0xe500874e0d19,0xed008c4f0d1a,0xf0008c4f0e1a,0xf80090500e1b,0xff0095510e1c,0x1010099520e1c,0x1070099520e1d,0x109009d530e1d,0x10e00a1540f1d,0x11400a1540f1e,0x11600a5550f1e,0x11700a9560f1e,0x11d00a9560f1f,0x11f00ad570f1f,0x12200ad57101f,0x12400b158101f,0x12600b559101f,0x12a00b559111f,0x12400b559111e,0x11e00b559111d,0x12000b158121d,0x11a00b158121c,0x11200ad57121b,0x10c00ad57121a,0x10a00a956121a,0x10700b0561319,0x10500b0551319,0xff00af551318,0xfd00af541318,0xf700af541317,0xf500ae531317,0xef00ae531316,0xe700ac521315,0xe000af511414,0xde00ad501414,0xd800ac501413,0xcf00a84f1412,0xc700a44e1411,0xbe00a04d1410,0xb5009b4c140f,0xac00954b140e,0xa400914a150d,0x9d008d4a150c]
  | 57 => #[0x9a008a49150c,0x90008348150b,0x8a007f48150a,0x86007b47150a,0x800076471509,0x75006e461508,0x63005f451506,0x391707,0x381708,0x381709,0x37170a,0x36170b,0x2b002136170c,0x35002a35180d,0x47003935180e,0x56004635180f,0x4e003e34180f,0x5c004a341810,0x680055341811,0x74005e341812,0x6e0059331812,0x7a0062331813,0x85006a331814,0x87006d331914,0x920075331915,0x9c007c331916,0xaa0086341917,0xb4008c341918,0xbd0092341919,0xc00095351919,0xca009a35191a,0xd2009f35191b,0xd600a236191b,0xe100aa361a1c,0xe400ac371a1c,0xed00b1371a1d,0xf000b3381a1d,0xfb00b9391a1e,0xfe00bb3a1a1e,0x10000bd3b1a1e,0x10900c03b1a1f,0x10b00c23c1a1f,0x11100c73d1b1f,0x11300c93e1b1f,0x11600cb3f1b1f,0x11800cc401b1f,0x11a00ce411b1f,0x11c00cf421b1f,0x11e00d0431b1f,0x11600cd431b1e,0x11800cf441b1e,0x11a00d0451b1e,0x11600d3461c1d,0x11800d4471c1d,0x11100d1471c1c,0x11300d2481c1c,0x10b00d0481c1b,0x10600ce491c1a,0xfe00cb491c19,0xf900c94a1c18,0xf100c64a1c17,0xea00c24a1c16,0xe300be4a1c15,0xdb00bb4a1c14]
  | 58 => #[0xd400b64a1c13,0xce00b44a1d12,0xc400ad491d11,0xbd00a8491d10,0xb600a4491d0f,0xac009c481d0e,0xa50097481d0d,0x9e0091481d0c,0x9a008e471d0c,0x930089471d0b,0x8c0083471d0a,0x88007f461d0a,0x810079461d09,0x75006f451d08,0x6e0069451d07,0x62005e441d06,0x540052431d05,0x4d004b431d04,0x3e003d421d03,0x2c002b411d02,0x381e06,0x371e07,0x361e08,0x351e09,0x351e0a,0x341e0a,0x331e0b,0x321e0c,0x311e0d,0x120009301e0e,0x350029301e0f,0x27001b2f1e0f,0x3500272e1e10,0x4a003a2e1e11,0x4100312d1e11,0x4b003a2c1e12,0x5600422b1e13,0x6600502b1e14,0x5f004a2a1e14,0x680051291e15,0x710058281e16,0xc80097291d1d,0xc100932a1d1c,0xc400962b1d1c,0xbd00932c1d1b,0xc100962d1d1b,0xb7008f2d1d1a,0xba00922e1d1a,0xb4008e2f1d19,0xb80092301d19,0xb1008e311d18,0xab008a321d17,0xaf008e331d17,0xa50087331d16,0x9f0083341d15,0x99007f351d14,0x9d0083361d14,0x93007c361d13,0x8d0078371d12,0x2a00253b1b08,0x3b00343b1b09,0x3f00383a1b0a,0x44003b391b0b,0x520048391b0c]
  | 59 => #[0x4a003f381b0c,0x4f0044371b0d,0x5d004f371b0e,0x630053361b0f,0x5c004d351b0f,0x690058351b10,0x6f005c341b11,0x680056331b11,0x750060331b12,0x6f005b321b12,0x76005f311b13,0x820069311b14,0x7a0061301a14,0x8100662f1a15,0x87006a2e1a16,0x8e006e2d1a17,0x89006a2c1a17,0x9500722c1a18,0x90006e2b1a18,0x9700732a1a19,0x93006f291a19,0x9a0073281a1a,0xa10077271a1b,0x9d0074261a1b,0xa6007826191c,0xa1007425191c,0x9d007024191c,0xa9007824191d,0xa5007523191d,0xac007922191e,0xac007620181f,0xa8007120171f,0x9c006920171e,0xa0006d21171e,0x94006521171d,0x99006922171d,0x8c006022171c,0x91006423171c,0x84005b23171b,0x80005723161b,0x78005224161a,0x70004d251619,0x760052261619,0x680047261618,0x6e004d271618,0x5f0041271617,0x660047281617,0x56003b281616,0x4d0034291615,0x48002f291515,0x3e00282a1514,0x4800302b1514,0x33001f2b1513,0x2500152c1512,0x1100062d1511,0x2800182e1511,0x2e1510,0x2f150f,0x30140f,0x30140e,0x31140d,0x32140c,0x33140b,0x34140a]
  | 60 => #[0x35140a,0x351409,0x361408,0x371407,0x381306,0x391305,0x3a1304,0x3b1303,0x3c1303,0x3c1302,0x3d1301,0x3e1300,0x3f1300,0x401200,0xf000f401201,0x2a0029411202,0x320030411203,0x3b003a421203,0x420040421204,0x50004c431205,0x570052431206,0x690060441108,0x6f0065441109,0x76006944110a,0x7a006e45110a,0x81007245110b,0x87007645110c,0x8e007945110d,0x98008046110e,0x9d008046100f,0xa30083461010,0xa90086461011,0xb00088461012,0xb6008a461013,0xba008a451014,0xb70085450f14,0xbe0087450f15,0xc40088450f16,0xca008a450f17,0xc80088440f17,0xce008a440f18,0xd2008a430f19,0xcf0083430e19,0xd30083420e1a,0xd90084420e1b,0xd70083410e1b,0xdd0084410e1c,0xdb0083400e1c,0xda007c3f0d1d,0xd7007b3e0d1d,0xda007b3d0d1e,0xd700793c0d1e,0xd400783b0d1e,0xd600723b0c1f,0xd300713a0c1f,0xd00070390c1f,0xcd006e380c1f,0xc40066370b1f,0xc10064360b1f,0xbe0063350b1f,0xba0061340b1f,0xb70060330b1f,0xa90056330a1e,0xa60054320a1e]
  | 61 => #[0xa20052310a1e,0x9a0050310a1d,0x96004d300a1d,0x8300402f091c,0x7a003d2f091b,0x7500392e091b,0x6b00352e091a,0x61002f2e0919,0x5800282e0819,0x4d00212e0818,0x3f001a2e0817,0x2f00102e0816,0x2e0715,0x2f0714,0x2f0713,0x2f0712,0x300712,0x300711,0x310610,0x31060f,0x32060e,0x32060d,0x33060c,0x34060b,0x35050a,0x360509,0x360508,0x370507,0x380506,0x390405,0x3a0404,0x3b0403,0x3c0403,0x3c0402,0x3d0401,0x3e0400,0x3f0400,0x240024410301,0x250024410302,0x340033420303,0x3e003e430303,0x41003e430304,0x490048440205,0x520050450206,0x5b0058460207,0x62005f470208,0x65005f470209,0x6b006648020a,0x70006c49020a,0x72006c49020b,0x7200724a010c,0x7800784b010c,0x7800784b010d,0x7d007d4c010e,0x7d007d4c010f,0x8200824d010f,0x8700874e0110,0x8700874e0111,0x8c008c4f0011,0x8c008c4f0012,0x900090500012,0x900090500013,0x950095510014,0x990099520015]
  | 62 => #[0x9d009d530016,0x9d009d530017,0xa100a1540018,0xa100a1540019,0xa500a5550019,0xa500a555001a,0xa900a956001b,0xa900a956001c,0x95009551021e,0x90009050021e,0x90008c4f021e,0x9000874e021d,0x8f00824d021d,0xa6007d4c031c,0xa400784b031c,0xa300784b031b,0xa100724a031b,0x9f00724a031a,0xaa006c49041a,0xa8006c490419,0xa50066480419,0xa0005f470418,0x9a0058460417,0x930050450416,0x970050450515,0x940048440515,0x900048440514,0x8d003e430514,0x88003e430513,0x800036420512,0x800040420611,0x7c0040410611,0x77003f410610,0x72003f41060f,0x6d003e40060f,0x67003d40060e,0x62003c40060d,0x5c003b40060c,0x58003c3f070c,0x5100393f070b,0x4a00363f070a,0x4200323f0709,0x3b002d3f0708,0x3200283f0707,0x2900213f0706,0x21001b3f0805,0x1300103f0804,0x3f0803,0x3f0802,0x3f0801,0x3f0800,0x2e002c410903,0x350031410904,0x3c0037410a05,0x4a0043420a06,0x57004c430a07,0x5d0050430a08,0x680057440a09,0x6d0059440a0a,0x77005e450a0b,0x7f0064450b0c,0x830067460b0c,0x8c006b470b0d,0x91006c470b0e]
  | 63 => #[0x9a006e480b0f,0xa3006f490b10,0xa8006f490b11,0xab00724a0b11,0xb600784b0c12,0xbe007d4c0c13,0xc3007d4c0c14,0xc500824d0c14,0xcd00874e0c15,0xd8008c4f0d16,0xdd008c4f0d17,0xdf0090500d17,0xe70095510d18,0xee0099520d19,0xf0009d530d19,0xf700a1540d1a,0xfb00a1540e1a,0x10200a5550e1b,0x10900a9560e1c,0x10b00ad570e1c,0x11000ad570e1d,0x11200b1580e1d,0x11e00b85a0f1e,0x12500bc5b0f1f,0x12900bc5b101f,0x12b00bf5c101f,0x12f00bf5c111f,0x12900bf5c111e,0x12700bc5b111e,0x12200bc5b111d,0x12500bc5b121d,0x12300b85a121d,0x11d00b85a121c,0x11c00b559121c,0x11600b559121b,0x11400b158121b,0x10e00b158121a,0x10900b0571319,0xe900ad531315,0xc400a24d1411,0xb200984b140f,0x7c0072461509,0x100010401601,0x3e1601,0x3c1705,0x3b1706,0x3a1707,0x3a1708,0x2700213a1709,0x3900313a170a,0x2c002439170a,0x3e003439170b,0x4c004039170c,0x4d004239180c,0x5a004d39180d,0x5f005038180e,0x6a005a38180f,0x750062381810,0x7f006a381811,0x890071381812,0x97007c391813,0xa00083391814,0xa20085391914,0xab008b391915]
  | 64 => #[0xb40091391916,0xc000993a1917,0xc9009e3a1918,0xcc00a13b1918,0xd500a63b1919,0xd800a83c1919,0xe000ac3c191a,0xeb00b23d191b,0xf500ba3d1a1c,0xf800bc3e1a1c,0xfb00be3f1a1c,0x10300c13f1a1d,0x10600c3401a1d,0x11000c7411a1e,0x11200c8421a1e,0x11d00cd441a1f,0x11f00ce451a1f,0x12200d2451b1f,0x12400d3461b1f,0x12600d5471b1f,0x12800d6481b1f,0x12900d7491b1f,0x12b00d84a1b1f,0x12d00d94b1b1f,0x12600d74b1b1e,0x12700d84c1b1e,0x12900d94d1b1e,0x12400db4d1c1d,0x12600dc4e1c1d,0x11e00da4e1c1c,0x11700d84e1c1b,0x11900d94f1c1b,0x11200d64f1c1a,0x10b00d44f1c19,0x10300d14f1c18,0xfc00ce4f1c17,0xf500cb4f1c16,0xee00c84f1c15,0xec00c64e1c15,0xe500c34e1c14,0xde00bf4e1c13,0xd600bb4d1d12,0xcf00b74d1d11,0xcc00b44c1d11,0xc500b04c1d10,0xbf00ac4c1d0f,0xbc00a94b1d0f,0xb500a44b1d0e,0xab009d4a1d0d,0xa400984a1d0c,0x9a008f491d0b,0x8f0087481d0a,0x85007d471d09,0x7e0078471d08,0x73006e461d07,0x6c0068461d06,0x670063451d06,0x5a0058441d05,0x530051441d04,0x460045431d03,0x370036421d02,0xd900a7311d1c,0xdc00aa321d1c,0xd600a7331d1b]
  | 65 => #[0xcf00a4341d1a,0xc900a1351d19,0xcd00a4361d19,0xc700a1371d18,0xc1009e381d17,0xc500a1391d17,0xbc009b391d16,0xb30095391d15,0xb600993a1d15,0xb100963b1d14,0xac00933c1d13,0xa3008d3c1d12,0x65005e401c09,0x5c0056401c08,0x52004e401c07,0x490045401c06,0x3f003c401c05,0x3e1c01,0x3d1c03,0x3c1c05,0x3b1c06,0x10000d3b1c07,0x1500113a1b08,0x2f00283a1b09,0x34002d391b0a,0x25001e381b0a,0x3a0031381b0b,0x400036371b0c,0x47003b361b0d,0x4d0040351b0e,0x540046341b0f,0x5b004b331b10,0x620050321b11,0x690055311b12,0x62004f301b12,0x70005a301b13,0x77005f2f1b14,0x6f00562e1a14,0x76005c2d1a15,0x7d00602c1a16,0x8400652b1a17,0x8c006a2a1a18,0x870065291a18,0x8e006a281a19,0x890066271a19,0x96006f271a1a,0x91006b261a1a,0x990070251a1b,0x3400212d1512,0x18000b2f1510,0x30150f,0x18000c31140f,0x31140e,0x32140d,0x33140c,0x34140c,0x34140b,0x36140a,0x371409,0x371408,0x381407,0x391306,0x3a1306,0x3a1305]
  | 66 => #[0x3b1304,0x3d1302,0x3e1301,0x490046421205,0x50004c421206,0x5d0056431107,0x64005b431108,0x6b0060431109,0x7d006e44110b,0x83007244110c,0x8a007644110d,0x91007a44110e,0x96007b44100f,0x9d007e441010,0xa30081441011,0xaa0084441012,0xa70081431012,0xad0084431013,0xb40086431014,0xb20082430f14,0xb80084430f15,0xb50082420f15,0xbc0084420f16,0xc20086420f17,0xc00084410f17,0xc60086410f18,0xca0086400f19,0xc70080400e19,0xc4007e3f0e19,0xca00803f0e1a,0xce007f3e0e1b,0xd1007f3d0e1c,0xce007e3c0e1c,0xd100783c0d1d,0xce00773b0d1d,0xcb00763a0d1d,0xce0076390d1e,0xcb0074380d1e,0xc80073370d1e,0xca006d370c1f,0xc7006c360c1f,0xc3006a350c1f,0xc00068340c1f,0xb3005e320b1f,0xb0005c310b1f,0xac005a300b1f,0xa800582f0b1f,0x9a004e2f0a1e,0x96004b2e0a1e,0x9100492d0a1e,0x8900452d0a1d,0x7300372c091c,0x6900322c091b,0x5f002c2c091a,0x5300262c0919,0x49001e2c0819,0x3a00162c0818,0x27000b2c0817,0x2c0816,0x2d0715,0x2d0714,0x2e0713,0x2e0712,0x2f0711]
  | 67 => #[0x300610,0x30060f,0x31060e,0x32060c,0x34050a,0x350509,0x330033420302,0x480048440304,0x500050450205,0x580058460206,0x60005f470207,0x690066480209,0x7600724a020b,0x7d007d4c010d,0x8200824d010e,0x8700874e010f,0x8c008c4f0111,0x900090500011,0x950095510012,0x950095510013,0x990099520014,0x9d009d530015,0xa100a1540017,0xa500a555001b,0xa500a555001c,0x9000874e021e,0x9000824d021e,0x8f007d4c021e,0xa1006c49031c,0x9f006648031c,0x9d006648031b,0x9b005f47031b,0x99005f47031a,0xa3005846041a,0xa00058460419,0x9e0050450419,0x980048440418,0x91003e430417,0x8a0033420416,0x8e0036420515,0x860036410514,0x7d0036400513,0x780036400512,0x73003d3f0611,0x6d003c3f0610,0x67003b3f060f,0x6100383e060f,0x5a00363e060e,0x5400343e060d,0x4d00313e060c,0x5000373e070c,0x4900333e070b,0x41002f3e070a,0x3800293e0709,0x1e00143d0708,0x23001a3e0707,0x15000e3e0706,0x3e0805,0x3e0804,0x3e0803,0x3e0802,0x3e0039420904,0x44003f420a05,0x510049430a06]
  | 68 => #[0x620054440a08,0x6d005b450a09,0x72005d450a0a,0x760060460a0a,0x7c0061460a0b,0x87006a470b0c,0x90006d480b0d,0x95006d480b0e,0x9e006f490b0f,0xa100724a0b0f,0xa600724a0b10,0xae00784b0b11,0xb1007d4c0b11,0xb8007d4c0c12,0xbb00824d0c12,0xc300874e0c13,0xc800874e0c14,0xcb008c4f0c14,0xd0008c4f0c15,0xd20090500c15,0xdc0095510d16,0xe10095510d17,0xe40099520d17,0xe90099520d18,0xeb009d530d18,0xf200a1540d19,0xf400a5550d19,0xf900a5550d1a,0xff00a9560e1a,0x10400a9560e1b,0x10600ad570e1b,0x10d00b1580e1c,0x11400b5590e1d,0x11600b85a0e1d,0x12700bf5c0f1f,0x12d00c25d101f,0x13000c25d111f,0x12000b85a111d,0xed00ad521316,0xe400ab511315,0xd500aa4f1413,0xcd00a64e1412,0xc100a04c1411,0xbb009e4c1410,0xaf00964a140f,0xa900924a140e,0xa0008e49150d,0x97008748150c,0x8d007f47150b,0x3e1702,0x3d1704,0x3c1706,0x3b1707,0x23001e3b1708,0x35002e3b1709,0x44003b3b170a,0x5000463b170b,0x5400483a170c,0x55004a3a180c,0x6100543a180d,0x6c005d3a180e,0x7600653a180f,0x80006c3a1810,0x8e00783b1811]
  | 69 => #[0x97007e3b1812,0xa000843b1813,0xa8008a3b1814,0xae00903c1914,0xb700953c1915,0xbf009a3c1916,0xcb00a23d1917,0xd300a73d1918,0xd600a93e1918,0xde00ad3e1919,0xe100b03f1919,0xe900b33f191a,0xec00b540191a,0xf400b940191b,0xf600ba41191b,0x10000c1411a1c,0x10200c3421a1c,0x10c00c7431a1d,0x10e00c8441a1d,0x11a00cd461a1e,0x11c00ce471a1e,0x12300d0471a1f,0x12500d1481a1f,0x12f00da4c1b1f,0x13100db4d1b1f,0x13300db4e1b1f,0x12b00da4e1b1e,0x12d00db4f1b1e,0x12f00dc501b1e,0x12a00de501c1d,0x12c00df511c1d,0x12400dd511c1c,0x11d00db511c1b,0x11600d9511c1a,0x10f00d7511c19,0x10800d4511c18,0x10100d1511c17,0xf700cd501c16,0xf100ca501c15,0xea00c6501c14,0xe700c54f1c14,0xe000c14f1c13,0xdb00bf4f1d12,0xd800bd4e1d12,0xd200b94e1d11,0xc800b24d1d10,0xc100ae4d1d0f,0xb800a74c1d0e,0xae009f4b1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x93008a491d0a,0x890081481d09,0x6f00572a1e15,0x77005d291e16,0xe500b2351d1c,0xe800b4361d1c,0xdf00af361d1b,0xe200b2371d1b,0xd900ac371d1a,0xdc00af381d1a,0xd300aa381d19,0xd700ac391d19,0xda00af3a1d19]
  | 70 => #[0xd100aa3a1d18,0xd400ad3b1d18,0xcb00a73b1d17,0xcf00aa3c1d17,0xc600a53c1d16,0xc100a23d1d15,0xb8009c3d1d14,0xbc00a03e1d14,0xb4009a3e1d13,0xaf00983f1d12,0x6a0063411c09,0x61005b411c08,0x580054411c07,0x4f004c411c06,0x460044411c05,0x3d003c411c04,0x350033411c03,0x3c1c04,0x3a1c06,0x3a1c07,0x391b08,0x1e0018391b09,0xb0006371b0a,0x2d0025371b0b,0x35002b361b0c,0x27001e351b0c,0x310026341b0d,0x440038341b0e,0x4c003e331b0f,0x430035321b0f,0x530044321b10,0x5b0049311b11,0x530042301b11,0x5b00482f1b12,0x63004e2e1b13,0x6b00542d1b14,0x62004b2c1a14,0x7000562c1a15,0x6a00502b1a15,0x7200562a1a16,0x7f00612a1a17,0x7a005c291a17,0x820061281a18,0x8c0067251a1a,0x94006c241a1b,0x5e0041291616,0x55003b2a1615,0x5100372a1515,0x5100382c1514,0x3e00292c1513,0x3f002c2e1512,0x3600242f1511,0x2b001c301510,0x1f001231150f,0x2b001d32140f,0x32140e,0x33140d,0x35140c,0x35140b,0x37140a,0x381409,0x381408,0x391407,0x3b1305]
  | 71 => #[0x3c1304,0x3d1303,0x3a0037411204,0x50004b421106,0x570051421107,0x5e0056421108,0x66005c421109,0x6d006142110a,0x74006642110b,0x7b006b42110c,0x82006f42110d,0x8a007442110e,0x8f007542100f,0x960078421010,0x9d007c421011,0xa0007c411012,0xa7007f411013,0xab0080401014,0xa9007c400f14,0xaf007e400f15,0xac007c3f0f15,0xb3007e3f0f16,0xba00803f0f17,0xb6007e3e0f17,0xbd00803e0f18,0xb9007e3d0f18,0xc100803d0f19,0xba00793c0e19,0xbd00793b0e1a,0xc100793a0e1b,0xc50079390e1c,0xc10077380e1c,0xc40072380d1d,0xc10071370d1d,0xbd006f360d1d,0xc1006f350d1e,0xbe006d340d1e,0xbd0067330c1f,0xb90065320c1f,0xb60063310c1f,0xb20061300c1f,0xa400562e0b1f,0xa000532d0b1f,0x9c00512c0b1f,0x8800432b0a1e,0x8400402a0a1e,0x7a003c2a0a1d,0x750038290a1d,0x61002b29091c,0x55002529091b,0x48001d29091a,0x370014290919,0x27000a290819,0x1d00062a0818,0x2a0817,0x2a0816,0x2b0715,0x2b0714,0x2c0714,0x2c0713,0x2d0712,0x2e0711,0x2f0610,0x2f060f]
  | 72 => #[0x30060e,0x31060d,0x33060b,0x950095510015,0x990099520016,0x990099520017,0x9d009d530018,0x9d009d530019,0x9d009d53001a,0x9d009d53001b,0xa100a154001b,0xa100a154001c,0x9d009d53001c,0x8f00784b021e,0x8e00724a021e,0x8d006c49021e,0x8b006648021d,0x9b005846031c,0x99005045031c,0x95004844031b,0x8f003e43031a,0x9c003e43041a,0x960033420419,0x93002c410419,0x8f002c410418,0x88002c400417,0x7f002c3f0416,0x8200353f0515,0x7900343e0514,0x7300343e0513,0x6e00333e0512,0x6800313d0512,0x6800383d0611,0x6100363d0610,0x5a00343d060f,0x5300303c060f,0x4b002c3c060e,0x4300283c060d,0x3a00233c060c,0x3e00293c070c,0x3400223c070b,0x28001a3c070a,0x18000e3c0709,0x3c0708,0x3c0707,0x3d0706,0x3d0805,0x3d0804,0x3d0803,0x3e0801]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (575/1000) (600/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 4658 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4128 : ∀ i : Fin 32, validPacked (4128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4160 : ∀ i : Fin 32, validPacked (4160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4192 : ∀ i : Fin 32, validPacked (4192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4224 : ∀ i : Fin 32, validPacked (4224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4256 : ∀ i : Fin 32, validPacked (4256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4288 : ∀ i : Fin 32, validPacked (4288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4320 : ∀ i : Fin 32, validPacked (4320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4352 : ∀ i : Fin 32, validPacked (4352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4384 : ∀ i : Fin 32, validPacked (4384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4416 : ∀ i : Fin 32, validPacked (4416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4448 : ∀ i : Fin 32, validPacked (4448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4480 : ∀ i : Fin 32, validPacked (4480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4512 : ∀ i : Fin 32, validPacked (4512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4544 : ∀ i : Fin 32, validPacked (4544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4576 : ∀ i : Fin 32, validPacked (4576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4608 : ∀ i : Fin 32, validPacked (4608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4640 : ∀ i : Fin 18, validPacked (4640+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4658) : validPacked i := by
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
  by_cases h4128 : i < 4160
  · have hh := validCert_4128 ⟨i-4128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4160 : i < 4192
  · have hh := validCert_4160 ⟨i-4160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4192 : i < 4224
  · have hh := validCert_4192 ⟨i-4192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4224 : i < 4256
  · have hh := validCert_4224 ⟨i-4224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4256 : i < 4288
  · have hh := validCert_4256 ⟨i-4256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4288 : i < 4320
  · have hh := validCert_4288 ⟨i-4288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4320 : i < 4352
  · have hh := validCert_4320 ⟨i-4320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4352 : i < 4384
  · have hh := validCert_4352 ⟨i-4352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4384 : i < 4416
  · have hh := validCert_4384 ⟨i-4384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4416 : i < 4448
  · have hh := validCert_4416 ⟨i-4416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4448 : i < 4480
  · have hh := validCert_4448 ⟨i-4448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4480 : i < 4512
  · have hh := validCert_4480 ⟨i-4480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4512 : i < 4544
  · have hh := validCert_4512 ⟨i-4512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4544 : i < 4576
  · have hh := validCert_4544 ⟨i-4544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4576 : i < 4608
  · have hh := validCert_4576 ⟨i-4576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4608 : i < 4640
  · have hh := validCert_4608 ⟨i-4608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4640 ⟨i-4640,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,0,48⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x30003000300030002f002f002f002e002d002c002c002b002b002a002a002a,0x35003500350034003300340033003200310031003100310031003100310031,0x3e003d003d003c003c003b003b003b003a003a003900390038003800370036,0x4e004d004c004b004a0049004800470046004500440043004200410040003f,0x5d005c005b005a00590058005700560055005500540053005200510050004f,0x6b006a006a0069006800670066006500640063006200610060005f005e005d,0x780077007600760075007400730072007200710070006f006e006d006c006c,0x8400830082008200810080007f007f007e007d007d007c007b007a007a0079,0x8d008c008c008b008b008a008a008900880087008700860086008500850085,0x9700960096009500950094009400930092009100900090008f008e008e008d,0xa200a100a100a000a0009f009e009e009d009d009c009b009a009900980097,0xac00ac00ab00aa00a900a900a800a700a700a600a600a500a400a400a300a3,0xbb00ba00b900b800b700b600b500b400b300b200b100b000af00ae00ae00ad,0xc900c800c700c600c500c400c300c300c200c100c000bf00be00bd00bc00bb,0xd600d600d500d400d300d200d200d100d000cf00ce00cd00cc00cb00ca00ca,0xe200e100e100e000df00df00de00de00dd00dd00dc00db00da00d900d800d7,0xe700e700e700e700e600e600e600e600e400e400e400e500e400e300e300e3,0xef00ef00ee00ed00ed00ec00ec00eb00ea00e900e900e900e800e800e800e8,0xfc00fb00fa00f900f900f800f700f700f600f600f500f400f300f200f100f0,0x1090108010701060105010501040103010201010101010000ff00fe00fd00fd,0x1150115011401130112011201110110010f010f010e010d010c010b010b010a,0x11f011e011d011c011b011a0119010f01180117011601120113011401150115,0x12b012a01290128012701260126012501250124012301230122012101200120,0x13801370137013601350134013301330132013101310130012f012e012d012c,0x13f013f013f013f013e013e013e013e013d013d013c013c013b013a01390139,0x143014301430142014101410141014101400140014001400140014001400140,0x14f014e014d014c014b014a0149014901480148014701470146014501450144,0x15c015c015b015a015901580157015601550154015401530152015101500150,0x16c016b016a0169016801670166016501640163016201610160015f015e015d,0x17901780178017701760175017401730172017101700170016f016e016d016c,0x18401840183018301820181018101800180017f017e017d017c017b017a017a,0x18e018d018d018d018c018c018b018a01890189018801870187018601860185,0x198019701970196019601950195019401930192019101900190018f018f018e,0x1a001a001a0019f019f019e019e019d019c019b019b019a019a019901990198,0x1a901a801a801a701a701a601a601a601a501a501a401a401a301a201a201a1,0x1b501b401b301b201b101b101b001af01af01ae01ad01ac01ab01ab01aa01aa,0x1c301c201c101c001bf01be01bd01bc01bb01bb01ba01b901b801b701b701b6,0x1d301d201d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c4,0x1e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d4,0x1ed01ec01ec01eb01ea01ea01e901e801e701e701e601e501e501e401e401e3,0x1f301f201f201f201f101f101f101f101f001ef01ef01ef01ef01ee01ee01ee,0x1fb01fb01fa01f901f801f801f701f701f601f601f601f501f501f401f401f4,0x20702060205020402040203020302020201020001ff01ff01fe01fe01fd01fc,0x2130213021202110210020f020e020d020d020c020b020a0209020902080208,0x220021f021e021e021d021c021b021a021902180217021602150214]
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

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨32,32,0,48⟩
def refs1 : Array ℕ := #[0x227022602260225022402230008000802220221000400040003000200010000,0x2330233023202310230022f022f022e022e022d022c022c022b022a02290228,0x23e023d023c023c023b023b023a023a02390238023802370237023602350234,0x2450245024502440244024400300030024302420242024202410240023f023f,0x24a024a024a0033003300330249024802470247024702470247024602460246,0x3e003d003d003c003c003b003b024b003a003a003900390038003700370036,0x4e004e024f004b024e004a0048024d0047004500450043004200420040024c,0x5d005c005b005a00590059005700560251005500540250005200510051004f,0x2580257025702560255006700650065025400630253006100600252005e005d,0x264026402630263026202610260025f025f025e025d025c025b025a02590259,0x270026f026e026e026d026d026c026b026a026a026902680267026602660265,0x91009100900090008f02760276027502740273027302720272027102710271,0x27f027f027e027d027d027c027c027b027a0279027902790278027802770091,0x28a02890288028702860285028502850284028402830282028102800280027f,0x295029502940293029202910290028f028f028e028e028d028c028c028b028b,0xbb00ba00b900b800b700b600b500b400b200b2029900b0029800ae02970296,0xc900c800c700c600c500c400c300c300c200c100c000bf00be00bd00bc00bb,0xd600d600d500d400d300d200d200d100d000cf00ce00cd00cc00cb00ca00ca,0xe200e000e000e000df00df00de00de00dd00dd00dc00db00da00d900d800d7,0xea00e900e900e900e800e800e800e8029b029b029a029a029a00e200e200e2,0x2a402a402a302a202a102a002a0029f029e029d029d029d029c029c00ea00ea,0x2b002af02ae02ad02ad02ac02ab02ab02aa02aa02a902a802a702a602a602a5,0x2bd02bc02bb02ba02b902b902b802b702b602b502b402b302b202b202b102b1,0x11502c802c702c602c502c502c4011002c302c302c202c102c002bf02bf02be,0x2d102d002d002cf02ce02cd02cc011902cb02ca0116011602c9011401150115,0x2df02de02dd02dc02db02da02d902d802d802d702d602d602d502d402d302d2,0x13a02eb02ea02ea02e902e802e702e602e502e502e402e302e302e202e102e0,0x140014001400140014001400140014002ef02ef02ee02ee013d02ed02ec02ec,0x143014301430142014101410141014101400140014001400140014001400140,0x14f014e014d014c014b014a0149014901480148014701470146014501450144,0x2f0015c015b015a015901580157015601550154015401530152015101500150,0x16c016b016a01690168016702f602f50164016302f402f302f2015f015e02f1,0x2ff02fe02fe02fd02fc02fb02fa02f9017202f8017002f7016f016e016d016c,0x30b030b030a0309030803070307030603060305030403030302030103000300,0x3170316031603150314031303120312031103110310030f030f030e030d030c,0x320031f031f031e031e031d031d0198031c031b031a03190319031803170317,0x329032903280327032703260326032503240323032303220322032203210320,0x3320331033103300330032f032f032f032e032d032c032c032b032b032a0329,0x340033f033e033d033c033b033a033903380337033603350334033403330333,0x1c301c201c1034701bf01be01bd034601bb0345034401b90343034203420341,0x1d301d201d201d001cf034901cd01cc01cb01ca01c901c8034801c601c501c4,0x1e101e101df01df01de01dd01dc01db01da01d901d801d701d601d501d401d4,0x34f034e034e034e034d034d01e8034c01e601e601e6034b034b01e4034a01e3,0x3550355035403540354035401f301f303530352035203520352035103510350,0x35d035d035c035b035a035a03590359035803580357035703560356035601f6,0x3690368036803670367036603660365036403630362036103600360035f035e,0x379037803770376037503740373037203710370036f036e036d036c036b036a,0x220021f021e021e021d021c021b021b037e037d037c037b037b037a]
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

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨64,32,0,24⟩
def refs2 : Array ℕ := #[0x385038403840383038203810380038002220221037f00040003000200010000,0x39203910390038f038e038d038d038c038b038a038903890388038703860229,0x240039c039b039b039a039a0399039903980397039703960396039503940393,0x3a203a203a203a2024502450245024503a103a003a0039f039f039e039d039d,0x3a4024a024a0033024902490249024903a30247024702470247024702470247,0x3aa03a903a903a803a803a7003b003b03a6003a03a500390038003700370036,0x3b403b403b303b203b1024e03b003af024d03ae03ae03ad03ac03ac03ab024c,0x5d005c03bd005a03bc03bb005703ba0251025103b9025003b803b703b603b5,0x3c803c703c603c503c403c303c203c203c103c0025303bf03be0252005e005d,0x3d203d203d103d103d003cf03cf03ce03ce03cd03cc03cc03cb03ca03c903c9,0x3de03dd03dc03db03da03da03d903d903d803d703d703d603d503d403d403d3,0x27a027902790279027802780277009103e203e103e103e003e003df03df03de,0x3eb03eb03eb03ea03e903e803e703e703e603e503e503e403e403e403e303e3,0x3f503f403f403f303f303f203f203f103f003f003ef03ee03ed03ed03ed03ec,0x40204020401040003ff03fe03fd03fc03fb03fa03fa03f903f803f803f703f6,0x40f040e040d040c040b040a0409040804070406040504040298029702970403,0x41d041c041b041a04190418041704170416041504140413041204110410040f,0x42a042a04290428042704260426042504240423042204210420041f041e041e,0x4360435043504340433043304320432043104300430042f042e042d042c042b,0x43c043b043b043b043a043a043a043904380438043804380437043604360436,0x4440443044304420441044104400440043f043f043e043e043d043d043d043c,0x44e044d044c044b044b044a044a044904480448044704470446044604450444,0x45904590458045704560456045504540454045304530452045104510450044f,0x4660465046404630462046204610460045f045f045e045d045c045b045b045a,0x4740473047204710470046f046e046d046c046b046a04690468046704660466,0x482048204810480047f047e047d047c047b047a047904780477047604750475,0x48e048d04350435048c048c048b048a04890488048704860485048404840483,0x4940494049404940494049304930493049204920492049204910490048f048f,0x4950495049500e400e500e500e500e504940494049404940494049404940494,0xd700d800d900da00db00dc00dd00dd00de00de00df00df00e0049704970496,0x4a0049f049e049d049c00cd049b00d0049a0499049800d300d400d500d600d6,0xbb00bc04ac04ab04aa04aa04a904a804a704a604a504a404a304a200c704a1,0x4b904b804b804b704b604b504b404b304b204b104b004af04ae04ad00ba00bb,0x4c604c504c404c304c204c104c004bf04bf04be04bd04bd04bc04bb04ba04ba,0x4d204d104d004d004cf04cf04ce04cd04cc04cb04cb04ca04ca04c904c804c7,0x4dc04db04da04d904d904d904d804d704d604d504d50086008604d404d404d3,0x4e404e404e404e304e204e204e204e104e004df04df04de04de04dd04dd04dd,0x4ec04eb04eb04ea04e904e804e804e804e704e704e604e604e504e504e504e4,0x4f804f704f604f504f404f304f204f104f104f004f004ef04ee04ee04ed04ed,0x5080507050605050504050305020501050004ff04fe04fd04fc04fb04fa04f9,0x51705160516051505140513051205110510050f050e050d050c050b050a0509,0x526052505240523052205210520051f051e051d051c051b051a051905180518,0x53105300530052f052e052d052c052c052b052b052b052a052a052905280527,0x5350535053405340534053305330532002b002b002b002b002b023e023f0531,0x53f053e053e053d053c053c053b053a05390539053805380537053705370536,0x54b054a054a0549054905480548054705460545054405430542054105410540,0x55605560555055405530552055105500550054f054f054e054d054d054c054c,0x2200560055f055f055e055d055c055c055b055a0559055805580557]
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

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨64,32,24,24⟩
def refs3 : Array ℕ := #[0x56e056d056d056c056b056a0569056905680567056605650564056305620561,0x57c057b057a057905780577057705760575057405730573057205710570056f,0x587058605850585058405840583058305820581058105800580057f057e057d,0x58d058d058d058d058c058c058c058c058b00340034058a058a058905880588,0x592059205920591059005900590058f058e058e058e058e058e058e058e058e,0x59f059e059e059d059d059c059b059a05990598059705960595059405940593,0x5ac05ac05ab05aa05a905a805a705a605a505a405a405a305a205a205a105a0,0x5bb05ba05b905b805b705b605b505b405b305b305b205b105b005af05ae05ad,0x5c905c805c705c605c505c405c305c305c205c105c005bf05be05bd05bc05bb,0x5d405d405d305d205d105d005d005cf05cf05ce05cd05cd05cc05cb05ca05ca,0x5e005df05de05dd05dc05dc05db05db05da05d905d905d805d705d605d605d5,0x5e905e805e805e805e705e705e605e505e405e305e305e205e205e105e105e0,0x5f205f205f205f105f005f005ef05ef05ee05ed05ed05ec05ec05ec05eb05ea,0x5fc05fb05fb05fa05f905f805f805f805f705f705f605f505f405f405f405f3,0x6090609060806070606060506040603060206010601060005ff05ff05fe05fd,0x11502c80616061506140613061206110610060f060e060d060c060b060b060a,0x6240623062206210620061f061e061e061d061c061b061a0619061806170115,0x63106310630062f062e062d062d062c062b062a062906280627062606250625,0x43604350435063a048c048c0639063906380637063706360635063406330632,0x63d063c063c063c063b063b063b043904380438043804380437043604360436,0x645064406440643064206420641064106400640063f063f063e063e063e063d,0x44e044d044c044b044b044a044a044904480448044704470446044604450645,0x45904590458045704560456045504540454045304530452045104510450044f,0x6460465046404630462046204610460045f045f045e045d045c045b045b045a,0x6540653065206510650064f064e064d064c064b064a06490648064706460646,0x482048204810480047f047e047d047c047b065a065906580657065606550655,0x6640663066206620433043306610660065f065e065d065c065b048404840483,0x665066506650665066504940494049400e500e500e500e500e4049504960496,0x6670667066702ef066606660666066606650665066506650665066506650665,0x670014e014d014c066f066e066d066d066c066c066b066b066a066906690668,0x67f067e067d067c067b067a0679067806770676067506740673067206710671,0x68a0689068801690168016802f602f506870686068506840683068206810680,0x6950694069406930692069102f90690068f02f80170068e068d068c068b068a,0x6a206a106a006a0069f069e069d069c069c069b069a069a0699069806970696,0x6ae06ad06ac06ac06ab06ab06aa06aa06a906a806a706a606a606a506a406a3,0x6b806b706b706b606b606b606b506b406b306b206b206b106b106b006b006af,0x6c106c106c106c006bf06bf06bf06be06bd06bc06bc06bb06ba06b906b906b9,0x6c806c706c706c606c606c506c506c506c406c406c306c306c206c206c206c1,0x6d406d306d206d1033b06d006cf06ce06cd06cc06cc06cb06ca06ca06c906c9,0x1c301c201c1034701bf01be01bd034603450345034406d706d6034206d50341,0x1d301d201d201d001cf034901cd06d906d801ca01c901c8034801c601c501c3,0x1e106dd01df06dc06db01dd01dc01db01da06da01d801d701d601d501d401d4,0x6e706e606e606e506e406e306e206e206e106e106e106e006e0034a06df06de,0x6ee06ee06ed06ed06ed06ec06ec06ec06eb06ea06ea06ea06ea06e906e806e7,0x6f506f506f506f406f306f306f206f206f106f106f006f006ef06ef06ef0358,0x7010700070006ff06ff06fe06fe06fd06fc06fb06fa06f906f806f706f706f6,0x55605560555055405530552055105500550054f054f054e054d054d054c054c,0x5610561070c070b070a070a0709070807070707070607050704070307030702]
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

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨96,32,0,24⟩
def refs4 : Array ℕ := #[0x71407130712071107100381070f070f070e070d037f037f0003000200010000,0x723072207210720071f071e071d071c071b071a071907180717071607150715,0x39e072f072f039c072e072d072c072b072a0729072907280727072607250724,0x733073303a203a203a203a203a203a2073207310731073103a007300730039e,0x360035024a0033003302490249024903a30247024707340734073407340734,0x7380737073707360736073503a703a703a603a603a503a50038003800380036,0x744074407430742074103b10740073f073e073d073d073c073b073b073a0739,0x5d005c03bd005a03bc03bb074b03ba074a0251074907480747074603b70745,0x7530752075207510750074f074e074e03c1074d03bf03bf074c0252005d005d,0x75e075e075d075c075b075a075a075907590758075707570756075507540754,0x76907680768076707660765076406aa06a906a907630762076107600760075f,0x3e60771077107700770076f076f076e076d076c076c076b076b076a076a0769,0x7790779077907780777077607760775077407740773077307730772077203e6,0x7820781078107800780077f077f077e077d077d077c077c077b077b077b077a,0x402078e078d078c03fe078b078a078907890788078707860785078407830783,0x40f040e040d040c040b040a040904080407040604050404079102970790078f,0x41d041c041b041a04190418041704170416041504140413041204110410040f,0x42a079204290428042704260426042504240423042204210420041f041e041e,0x7990798079807970796079606600660065f065f065f07950795042c07940793,0x43f043f043e043e043d043d043d043c079b079b079b079a079a079907990799,0x7a507a507a407a307a207a107a107a0079f079e079e079d079d079c079c043f,0x7b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a807a707a707a6,0x7bf07bf07be07bd07bc07bc07bb07ba07ba07b907b907b807b707b607b507b5,0x466046504640463046207c807c707c607c507c507c407c307c207c107c107c0,0x7cf07ce047307cd07cc07cb07ca046e046c07c9046a046a0468046704660466,0x7de07dd07dc07db07da07d907d907d807d707d607d507d407d307d207d107d0,0x48f07e607e6048d07e507e407e3063906370637048907e207e207e107e007df,0x494049404940494049404930493049304920492049204920491049004900490,0x4950495049500e400e500e500e500e504940494049404940494049404940494,0x7e700d800d900da00db00dc00dd00dd00de00de00df00df00e0049704970496,0x7f104a007f007ef07ee049c07ed07ec07ec07eb049907ea07e900d407e807e8,0xbb00bc04ac04ab07f904aa07f807f704a704a707f607f507f407f304a207f2,0x7ff07fe07fe07fd07fc07fb04b304b304b207fa04af04af04ae04ad00ba00bb,0x80b080a08090808080708060806080508050804080308030802080108000800,0x817081608150815081408140813081205da05da08110810080f080e080d080c,0x4e004df0820081f081f081e081e081d081c081b081b081a081a081908180818,0x8260826082608250825082408240824082308230823082208220821082104e0,0x82f082e082e082d082c082b082b082b082a082a082908290828082808280827,0x4f704f70839083804f308370836083508350834083408330832083108300830,0x5080507050605050504050305020501050004ff04fe04fd04fc04fb04fa083a,0x51705160516051505140513051205110510050f050e050d050c050b050a0509,0x525083f05230523083e0520083d051e083c051d051b051b083b051905180518,0x849084808480847084608450844084408430843084308420842084108410840,0x84f084f084e084e084d084d084d084c084b084b084b084a084a002900290849,0x859085808570856085608550855085408530852085208510851085108500539,0x86308620862086108610860085f085f085e085e085d085d085c085c085b085a,0x86f086f086e086d086c086b086a086908690868086708660865086508640864,0x8790560055f08780877087608750875087408730872087108710870]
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

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨96,32,24,24⟩
def refs5 : Array ℕ := #[0x8810880087f087e087d056a087c087c087b087a056605660564056305620561,0x890088f088e088d088c088b088a088908880887088608850884088308820882,0x589089c089c0586089b089a0899089808970896089608950894089308920891,0x89e089e058d058d058d058d058d058d089d0033003300330034003500350589,0x8a008a005920591059105900590058f058e058e058e089f089f089f089f089f,0x8a508a408a408a308a308a2059c08a105990599059705970595059505950593,0x8b008b008af08ae08ad08ac08ab08aa05a608a908a908a808a708a708a608a6,0x5bb05ba05b905b805b705b608b705b408b605b308b508b408b308b205af08b1,0x8bf08be08be08bd08bc08bb08ba08ba05c208b905bf05bf08b805bd05bb05bb,0x8ca08ca08c908c808c708c608c608c508c508c408c308c308c208c108c008c0,0x8d608d508d508d408d308d208d104cd04cc08d008cf08ce08cd08cc08cc08cb,0x8dd08dc08dc08db08db05ea05ea05e908da08d908d908d808d808d708d708d6,0x8e408e408e408e308e208e208e208e108e008e008df08df08df08de08de08dd,0x8ed08ec08ec08eb08ea08e908e908e908e808e808e708e708e608e608e608e5,0x60908fa08f908f808f708f608f508f408f408f308f208f108f008ef08ee08ee,0x11502c80616061506140613061206110610060f060e060d08fd060b08fc08fb,0x6240623062206210620061f061e061e061d061c061b061a0619061806170115,0x63108fe0630062f062e062d062d062c062b062a062906280627062606250625,0x79907980798079809000900048a048a04890489048907e207e2063307e108ff,0x6400640063f063f063e063e063e043c079b079b079b079a079a079907990799,0x90a090a09090908090709060906090509040903090309020902090109010640,0x7b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a807a707a7090b,0x7bf07bf07be07bd07bc07bc07bb07ba07ba07b907b907b807b707b607b507b5,0x646046504640463046207c807c707c607c507c507c407c307c207c107c107c0,0x912091106530910090f090e090d064e064c090c064a064a0648064706460646,0x7de07dd07dc07db07da07d907d907d807d70919091809170916091509140913,0x496049704970663091c091b091a043204300430065f0795079507e107e007df,0x665066506650665066504940494049400e500e500e500e500e4049504950495,0x6670667066702ef066606660666066606650665066506650665066506650665,0x91d014e014d014c066f066e066d066d066c066c066b066b066a066906690668,0x928067f0927092609250924092309220922092106760920091f0673091e091e,0x68a068906880169093101680930092f0687092e092d092c092b092a06820929,0x9370936093609350934093306900690068f093202f7068e068d068c068b068a,0x9430942094109410940093f093f093e093e093d093c093c093b093a09390938,0x94e094d094c094c094b094b094a094a03d803d8094909480947094609450944,0x9560955095506ba06ba06b906b90954095309520952095109510950094f094f,0x95d095d095d095c095c095b095b095b095a095a095a09590958095709570956,0x96509640964096309630962096209620961096109600960095f095f095f095e,0x97106d30970096f06d0096e096d096c096b096a096a09690968096709660966,0x1c301c201c1034701bf01be01bd034603450345034406d706d6034206d50972,0x1d301d201d201d001cf034901cd06d906d801ca01c901c8034801c601c501c3,0x6dd097706dc06dc097601dc097501da097406da01d701d7097301d501d401d4,0x98109800980097f097e097d097c097c097b097b097b097a097a097909790978,0x98809880987098709860986098606ee09850984098409830983098209820981,0x99109910990098f098f098e098e098d098c098b098b098a098a098a098906f1,0x99b099a099a0999099909980997099709960996099509950994099409930992,0x86f086f086e086d086c086b086a086908690868086708660865086508640864,0x561056109a5070b070a09a409a309a209a109a109a0099f099e099d099d099c]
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

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨0,64,48,24⟩
def refs6 : Array ℕ := #[0x9b309b209b209b109b009af09ae09ad09ac09ab09aa09aa09a909a809a709a6,0x9c109c009bf09be09bd09bc09bb09ba09ba09b909b809b709b609b509b409b4,0x9cb09ca09c909c909c809c809c709c709c609c609c509c409c409c309c309c2,0x9d409d409d409d309d309d309d309d209d109d009d009d009cf09ce09cd09cc,0x9d909d809d809d709d709d709d609d609d509d509d509d509d509d509d509d4,0x9e509e409e309e209e109e009e009df09de09dd09dc09dc09db09da09da09d9,0x9f109f009ef09ee09ed09ed09ec09eb09eb09ea09ea09e909e809e709e609e6,0xa0009ff09fe09fd09fc09fc09fb09fa09f909f809f709f609f509f409f309f2,0xa0e0a0d0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a030a020a010a00,0xa1b0a1b0a1a0a1a0a190a180a170a160a160a150a140a130a120a110a100a0f,0xa270a260a250a250a240a230a220a210a200a1f0a1f0a1e0a1e0a1d0a1d0a1c,0xa300a2f0a2f0a2e0a2e0a2d0a2d0a2c0a2b0a2a0a2a0a290a290a280a280a28,0xa390a390a390a380a380a370a370a360a350a340a340a330a320a320a310a30,0xa420a410a410a400a400a3f0a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3b0a3b0a3a,0xa4d0a4c0a4b0a4a0a490a490a480a470a470a460a460a450a440a440a430a43,0x6460a5a0a590a580a570a570a560a550a540a540a530a520a510a500a4f0a4e,0xa680a670a660a650a640a630a620a620a610a600a5f0a5e0a5d0a5c0a5b0646,0x63106310630062f062e062d062d062c062b062a06290a6c0a6b0a6a0a690a69,0xa770a760a760a750a740a740a730a730a720a720a710a700a6f0a6e0a6d0632,0xa7c0a7c0a7c0a7b0a7b0a7b0a7b0a7b0a7a0a7a0a7a0a7a0a790a780a780a78,0xa840a830a830a820a810a810a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7d,0xa900a8f0a8e0a8d0a8d0a8c0a8b0a8b0a8a0a890a880a870a860a860a850a84,0xa9d0a9c0a9b0a9a0a990a990a980a970a960a950a950a940a930a920a910a91,0x64606460aa80aa70aa60aa60aa50aa40aa30aa30aa20aa10aa00a9f0a9f0a9e,0x2d102d002d002cf02ce0aab064d0aaa0aa9064b0649064906480aa806460646,0xab10ab10ab002dc0aaf02da02d90aae02d802d70aad02d602d50aac02d302d2,0x2ec0ab802eb02ea0ab702e902e702e70ab602e502e50ab502e30ab40ab30ab2,0x140014001400140014001400140014001410141014202ef02ee00e202ed02ed,0x143014301430abb0aba0aba0aba0aba0ab90ab90ab90ab90140014001400140,0xac50ac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abd0abc014501450144,0xad20ad20ad10ad00acf0ace0acd0acc0acb0aca0aca0ac90ac80ac70ac60ac6,0xae00adf0ade0add0adc0a050adb0ada0ad90ad90ad80ad70ad60ad50ad40ad3,0xaec0aeb0aea0ae90ae80ae70ae60ae60ae50ae409fc0ae309fd0ae20ae10ae0,0xaf70af70af60af60af50af40af40af30af20af10af00af00aef0aee0aed0aed,0xb020b010b010b000aff0afe0afd0afd0afc0afc0afc0afb0afb0afa0af90af8,0xb0c0b0b0b0a0b090b090b080b080b070b060b050b050b040b040b030b030b02,0xb160b160b150b140b140b130b130b120b110b100b0f0b0e0b0e0b0d0b0d0b0d,0xb200b1f0b1f0b1e0b1e0b1d0b1d0b1d0b1c0b1b0b1a0b190b180b180b180b17,0xb2b0b2b0b2a0b290b280b280b270b260b260b250b240b230b220b220b210b21,0xb390b380b370b360b350b340b330b320b310b310b300b2f0b2e0b2d0b2d0b2c,0xb470b460b450b440b430b420b410b400b3f0b3e0b3d0b3c0b3b0b3a09a70b39,0xb560b550b540b540b530b520b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b48,0xb5f0b5e0b5e0b5e0b5d0b5d0b5c0b5c0b5b0b5b0b5a0b590b590b580b580b57,0xb640b630b630b630b630b620b620b620b610b610b610b610b610b600b600b60,0x35e035d035d035b035b035a035a03590b670b660b660b660b650b650b640b64,0xb6d0b6c0b6c0b6b0b6b0b6a0b6a0b6903640363036203610b6803600360035e,0xb7c0b7b0b7a0b790b780b770b760b750b740b730b730b720b710b700b6f0b6e,0x9a60b880b870b860b850b850b840b830b820b820b810b800b7f0b7e0b7e0b7d]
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

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨64,32,48,24⟩
def refs7 : Array ℕ := #[0xb910b900b900b8f0b8e0b8d0b8c0b8c0b8b0b8a0b8909aa09a909a809a709a6,0xb9f0b9e0b9d0b9c0b9b0b9a0b9a0b990b980b970b960b960b950b940b930b92,0xbaa0ba90ba80ba80ba70ba70ba60ba60ba50ba40ba40ba30ba30ba20ba10ba0,0xbb10bb10bb10bb10bb00bb00bb00bb00baf0baf0baf0bae0bae0bad0bac0bab,0xbb60bb60bb60bb50bb40bb40bb30bb30bb20bb20bb20bb20bb20bb20bb20bb1,0x9e509e309e30bbe09e109df0bbd0bbd09dd0bbc0bbb0bba0bb90bb80bb80bb7,0x9f109f109ef09ee0bc109ed09ec0bc009eb09ea09ea09e909e709e709e60bbf,0xa0009ff0bc309fd0ae309fc09fb09fa09f909f909f709f60bc209f409f309f2,0xbce0bcd0bcc0bcb0bca0bc90bc80bc80bc70bc60adc0bc50a030bc40a010a00,0xbd80bd80bd70bd70bd60bd50bd50bd40bd40bd30bd20bd20bd10bd00bcf0bcf,0xbe50be40be30be20be10be10be00bdf0bde0bdd0bdd0bdc0bdb0bda0bda0bd9,0xbee0bed0bed0bed0bec0bec0beb0bea0be90be80be80be70be70be60be60be5,0xbf70bf70bf70bf60bf50bf50bf40bf40bf30bf20bf20bf10bf00bf00bef0bef,0xc010c000c000bff0bff0bfe0bfe0bfe0bfd0bfd0bfc0bfb0bfa0bf90bf90bf8,0xc0e0c0e0c0d0c0c0c0b0c0a0c090c080c070c060c060c050c040c040c030c02,0x6460a5a0a590c190a570c180c170c160c150c140c130c120c110c100c100c0f,0xa680a670a660a650a640a630a620a620a610a600a5f0a5e0a5d0a5c0a5b0646,0x63106310630062f062e062d062d062c062b062a06290a6c0a6b0a6a0a690a69,0xc1e0c1d0c1d0c1c0c1b0c1b0c1a0c1a0a720a710a710a700a6f0a6e0a6d0632,0x63d063c063c063c063b063b063b0c200a800a800a800a800c1f0c1e0c1e0c1e,0x645064406440643064206420641064106400640063f063f063e063e063e063d,0x44e044d044c044b044b044a044a044904480448044704470446044604450645,0xc260c260c250c240c230c230c220c210c21045304530452045104510450044f,0x6460a5a0c310c300c2f0c2f0c2e0c2d0c2c0c2c0c2b0c2a0c290c280c280c27,0xc360c350c340c330c32064f064e064d064c064b064a06490648064706460646,0xc420c420c410c400c3f0c3e0c3d0c3c0aae0c3b0c3a0aad0c390c380c370c37,0x2ed00e00ab80ab80c4b0c4b0c4a0c490c480c470ab60c460c450c440c440c43,0x1400140014001400140014001400140014101410141066602ef00e300e200e2,0x143014301430abb0aba0aba0aba0aba0ab90ab90ab90ab90140014001400140,0xac50ac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abd0abc014501450144,0xc520c510c500c4f0c4e0acf0c4d0acc0acb0c4c0aca0ac90ac80ac70ac60ac6,0xae00adf0c5c0c5b0adc0adc0a060c5a0c590c580c570c560c550c540ad50c53,0xc630c620aea0c610c600c5f0ae60c5e0c5d0ae409fc0ae309fd0ae20ae10ae0,0xc700c6f0c6e0c6e0c6d0c6c0c6b0c6a0c690c680c670c670c660c650c640c64,0xc7b0c7a0c790c790c780c780c770c770c760c750c750c740c740c730c720c71,0xb100b0f0c840c830c830c830c820c810c800c7f0c7f0c7e0c7e0c7d0c7d0c7c,0xc8c0c8c0c8c0c8b0c8a0c8a0c8a0c890c880c870c870c860c860c850c850c85,0xc950c940c940c930c930c920c920c920c910c900c8f0c8f0c8e0c8e0c8e0c8d,0xb2b0c9e0b2a0c9d0b280c9c0c9b0c9a0c9a0c990c990c980c970c970c960c96,0xb390b380b370b360b350b340b330b320b310b310b300b2f0ca00b2d0c9f0b2c,0xca70b460b460ca60b430ca50ca40b400ca30ca20b3d0b3c0ca10b3a09a70b39,0xcaf0b550cae0b540cad0cac0b520cab0b500b4e0caa0b4d0ca90ca80b490b49,0xb5f0b5e0b5e0cb20b5d0cb10b5c0b5c0b5b0b5b0b5b0b590b590cb00b580b57,0xb660b660b650b650b650b640b640b640cb40cb40cb40cb40cb40cb30b600b60,0x6f506f506f506f406f306f306f206f20cb60cb60cb50cb50b670b670b670b66,0x54b054a054a0549054905480548054706fc06fb06fa06f906f806f706f706f6,0xcc20cc10cc00cbf0cbe0cbd0cbc0cbb0cbb0cba0cba0cb90cb80cb80cb70cb7,0x9a60b880b870ccc0ccb0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc40cc3]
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

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨96,32,48,24⟩
def refs8 : Array ℕ := #[0xcd40cd30cd20cd10cd00b8d0ccf0ccf0cce0ccd0b890b8909a909a809a709a6,0xce30ce20ce10ce00cdf0cde0cdd0cdc0cdb0cda0cd90cd80cd70cd60cd50cd5,0xcf00cef0cef0ba90cee0ced0cec0ceb0cea0ce90ce90ce80ce70ce60ce50ce4,0xcf10cf10bb10bb10bb10bb10bb10bb105910591059105910baf08a008a00cf0,0xbb70bb70bb60bb50bb50bb40bb30bb30bb20bb20bb20cf20cf20cf20cf20cf1,0xcf509e409e409e20cf409e009df09df09dd09dd0bbb0bbb0bb90cf30cf30bb7,0xcfe0cfe0cfd0cfc0cfb0bc10cfa0cf90bc00cf80cf80cf709e809e80cf60cf6,0xa0009ff0bc309fd0ae309fc0d0509fa0d0409f90d030d020d010d0009f40cff,0xd0e0d0d0d0d0d0c0d0b0d0a0d090d090bc70d080d070bc50d060bc40a000a00,0xd190d190d180d170d160d150d150d140d140d130d120d120d110d100d0f0d0f,0xd260d250d250d240d230d220d210d200d1f0d1f0d1e0d1d0d1c0d1b0d1b0d1a,0xd2c0d2b0d2b0bf00bf00bef0bef0bee0d2a0d290d290d280d280d270d270d26,0xd340d340d340d330d320d320d320d310d300d300d2f0d2f0d2e0d2d0d2d0d2c,0xd3d0d3c0d3c0d3b0d3b0d3a0d3a0d3a0d390d390d380d380d370d360d360d35,0xc0e0d490d480d470c0a0d460d450d440d440d430d420d410d400d3f0d3e0d3e,0x6460a5a0a590c190a570c180c170c160c150c140c130c120d4c0c100d4b0d4a,0xa680a670a660a650a640a630a620a620a610a600a5f0a5e0a5d0a5c0a5b0646,0x63108fe0630062f062e062d062d062c062b062a06290a6c0a6b0a6a0a690a69,0xd530d520d520d520d510d510d500d500d4f0d4f0d4f0d4e0d4e0a6d0d4d08ff,0x6400640063f063f063e063e063e063d0d540d540d540a820a820d530d530d53,0x90a090a09090908090709060906090509040903090309020902090109010640,0x7b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a807a707a7090b,0xd5a0d5a0d590d580d570d570d560d550d5507b907b907b807b707b607b507b5,0x6460a5a0c310c300c2f0d630d620d610d600d600d5f0d5e0d5d0d5c0d5c0d5b,0xd670d660c350d650d64090e090d064e064c090c064a064a0648064706460646,0xd760d750d740d730d720d710d710d700d6f0d6e0d6d0d6c0d6b0d6a0d690d68,0xe200e100e100e000df0d7b00de0d7a00dc00dc0c480d790d7907940d780d77,0x1400140014001400140014001400140014101410141066602ef00e300e300e3,0x143014301430abb0aba0aba0aba0aba0ab90ab90ab90ab90140014001400140,0xd7c0ac40ac30ac20ac10ac00abf0abf0abe0abe0abd0abd0abc014501450144,0xa100c520d850d840d830c4e0d820d810d810d800c4c0d7f0d7e0ac80d7d0d7d,0xae00adf0c5c0c5b0d070adc0bc60d8b0c590c590d8a0d890d880d870c540d86,0xd920d910d900d8f0d8e0d8d0c5e0c5e0c5d0d8c0ae30ae309fd0ae20ae10ae0,0xd9e0d9d0d9c0d9c0d9b0d9a0d9a0d990d980d970d960d960d950d940d930d93,0xdaa0da90da80da80da70da70da60da60da50da50da40da30da20da10da00d9f,0xdb40c870db30db20db20db10db10db00daf0dae0dae0dad0dad0dac0dab0dab,0xdbb0dbb0dbb0dba0dba0db90db90db90db80db70db70db60db60db50db50db4,0xdc40dc30dc30dc20dc20dc10dc10dc10dc00dbf0dbe0dbe0dbd0dbd0dbd0dbc,0xc9e0c9e0dce0dcd0c9c0dcc0dcb0dca0dca0dc90dc90dc80dc70dc60dc50dc5,0xb390b380b370b360b350b340b330b320b310b310b300b2f0ca00b2d0c9f0dcf,0xca70b460b460ca60b430ca50ca40b400ca30ca20b3d0b3c0ca10b3a09a70b39,0xb560dd00b540b540b530b520b510b500b4f0b4e0b4d0b4d0b4b0ca80b490b49,0xdda0dd90dd90dd80dd70dd60dd50dd50dd40dd40dd40dd30dd30dd20dd20dd1,0xcb60cb60cb50cb50b670b670b670b6601f901f901f901f801f80ddb0ddb0ddb,0x99109910990098f098f098e098e098d0ddf0dde0dde0ddd0ddd0ddd0ddc0cb6,0x86308620862086108610860085f085f09960996099509950994099409930992,0xdec0deb0dea0de90de80de70de60de50de50de40de30de20de10de10de00de0,0x9a60b880df60ccc0ccb0df50df40df30df20df20df10df00def0dee0dee0ded]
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

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨0,64,72,24⟩
def refs9 : Array ℕ := #[0xe020e010e010e000dff0dfe0dfd0dfc0dfb0dfa0df90df90df80df701c501c4,0xe100e0f0e0e0e0d0e0c0e0b0e0a0e090e090e080e070e060e050e040e030e03,0xe1b0e1a0e190e190e180e180e170e160e150e150e140e130e130e120e120e11,0xe240e240e240e230e230e220e220e210e200e1f0e1f0e1f0e1e0e1d0e1c0e1c,0xe290e280e280e270e270e270e270e270e260e260e260e260e250e250e250e24,0xe340e330e320e310e300e2f0e2f0e2e0e2d0e2c0e2b0e2b0e2a0e2a0e2a0e29,0xe400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e3a0e390e390e380e370e360e350e35,0x16c016d016e016f017001700171017201730e4601750e450e440e430e420e41,0xe4b0e4a0e4a0e490e480e470164068702f502f6016701680169016a016b016c,0xe580e580e570e560e550e540e530e520e520e510e500e4f0e4e0e4d09280e4c,0xe630e620e610e610e600e5f0e5e0e5e0e5d0e5c0e5c0e5b0e5b0e5a0e5a0e59,0xe6c0e6b0e6b0e6a0e6a0e690e690e680e670e660e660e650e650e640e640e64,0xe740e740e740e730e730e720e720e710e700e6f0e6f0e6e0e6e0e6e0e6d0e6c,0xe7d0e7c0e7c0e7b0e7b0e7a0e7a0e7a0e790e790e780e780e770e760e760e75,0xe880e870e860e850e840e840e830e820e820e810e810e800e7f0e7f0e7e0e7e,0x6460a5a0a590e930e920e920e910e900e8f0e8f0e8e0e8d0e8c0e8b0e8a0e89,0xe9a0e990e980e970e960e950e940a620a610a600a5f0a5e0a5d0a5c0a5b0646,0xea70ea70ea60ea50ea40ea30ea30ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9b,0xa770a760a760a750a740a740a730a730a720a720a710a700a6f0a6e0a6d0ea8,0xa7c0a7c0a7c0a7b0a7b0a7b0a7b0a7b0a7a0a7a0a7a0a7a0a790a780a780a78,0xea90a830a830a820a810a810a800a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7d,0xeb50eb40eb30eb20eb20eb10eb00eb00eaf0eae0ead0eac0eab0eab0eaa0ea9,0xa9d0a9c0a9b0a9a0a990a990a980a970a960eba0eba0eb90eb80eb70eb60eb6,0x1150115011401130112011201110110010f010f010e010d010c0a9f0a9f0a9e,0xebe0ebd0ebd0ebc0ebb02cd02cc011902cb02ca0116011602c9011401150115,0xecd0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec50ec40ec30ec20ec10ec00ebf,0xedb0eda0ed90ed80ed70ed60ed50ed50ed40ed30ed30ed20ed10ed00ecf0ece,0xede0ede0ede0ede0ede0ab90ab90ab90aba0aba0abb0abb0edd01440edc0edc,0xee20ee20ee20ee10ee00ee00ee00ee00edf0ede0ede0ede0ede0ede0ede0ede,0xeef0eee0eed0eec0eeb0eea0ee90ee90ee80ee80ee70ee60ee50ee40ee40ee3,0xefd0efd0efc0efb0efa0ef90ef80ef70ef60ef50ef50ef40ef30ef20ef10ef0,0xf0c0f0b0f0a0f090f080f070f060f050f040f040f030f020f010f000eff0efe,0xf190f180f170f160f1508b508b60f140f130f120f110f100f0f0f0e0f0d05bb,0xf240f240f230f220f210f200f200f1f0f1f0f1e0f1d0f1d0f1c0f1b0f1a0f1a,0xf300f2f0f2f0f2e0f2d0f2c0f2b0f2b0f2a0f2a0f290f280f280f270f260f25,0xf390f380f380f370f370f360f360f350f340f330f330f320f320f310f310f30,0xf420f420f410f400f400f3f0f3f0f3e0f3d0f3d0f3c0f3b0f3b0f3a0f3a0f3a,0xf4b0f4a0f4a0f490f490f480f480f470f460f460f450f440f430f430f430f42,0xf560f560f550f540f530f530f520f510f510f500f4f0f4e0f4d0f4d0f4c0f4c,0xf640f630f620f610f600f5f0f5e0f5d0f5c0f5c0f5b0f5a0f590f580f580f57,0xf710f700f6f0f6e0f6d0f6c0f6b0f6b0f6a0f690f680f670f660f6505620f64,0xf7f0f7f0f7e0f7e0f7d0f7c0f7b0f7a0f790f780f770f760f750f740f730f72,0xb600f870f870f870f860f860f850f850f840f840f830f820f820f810f810f80,0xb640b630b630b630b630b620b620b620b610b610b610b610b610b600b600b60,0xf8c0f8b0f8b0f8a0f8a0f890f890f8806ef0358035803580357035703560356,0xf970f960f960f950f950f940f940f930f920f910f900f8f0f8e0f8d0f8d0f8c,0xfa60fa50fa40fa30fa20fa10fa00f9f0f9e0f9d0f9d0f9c0f9b0f9a0f990f98,0x1c40fb20fb10fb00faf0faf0fae0fad0fac0fac0fab0faa0fa90fa80fa80fa7]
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

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨64,32,72,24⟩
def refs10 : Array ℕ := #[0xfbb0fba0fba0fb90fb80fb70fb60fb60fb50fb40fb30df90df80df701c501c4,0xfc80fc80fc70fc60fc50fc40fc40fc30fc20fc10fc00fc00fbf0fbe0fbd0fbc,0xfd40fd30fd20fd20fd10fd10fd00fcf0fce0fcd0fcd0fcc0fcc0fcb0fca0fc9,0xfd90fd90fd90fd90fd80fd70fd70fd70fd60fd60fd609d709d709d80fd50fd5,0xfde0fdd0fdd0fdc0fdb0fdb0fdb0fdb0fda0fda0fda0fda0fd90fd90fd90fd9,0xe340e320e320e300e300e2e0fe50fe50e2c0fe40fe30fe20fe10fe00fe00fdf,0xe400e400e3e0e3d0fe80e3c0e3b0fe70e3a0e390e390e380e360e360e350fe6,0x16c016d0fea016f02f70170017101720173017401750e450fe90e430e420e41,0xff30ff20ff10ff00fef0fee0fed0fed0fec09300168093101690feb016b016c,0xfff0fff0ffe0ffd0ffc0ffb0ffb0ffa0ffa0ff90ff80ff80ff70ff60ff50ff4,0x100b100a10091008100710071006100610051004100410031002100110011000,0x101310121012101210111010100f0a350a36100e100e100d100d100c100c100b,0x101b101b101b101a101910191018101810171016101610151015101510141014,0x1024102310231022102210211021102110201020101f101e101d101d101d101c,0x103110311030102f102e102d102c102b102a1029102910281027102710261025,0x6460a5a0a59103c0e92103b103a103910381037103610351034103310331032,0xe9a0e990e980e970e960e950e940a620a610a600a5f0a5e0a5d0a5c0a5b0646,0xea70ea70ea60ea50ea40ea30ea30ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9b,0xc1e0c1d0c1d0c1c0c1b0c1b0c1a0c1a0a720a710a710a700a6f0a6e0a6d0ea8,0x63d063c063c063c063b063b063b0c200a800a800a800a800c1f0c1e0c1e0c1e,0x444064406440643064206420641064106400640063f063f063e063e063e063d,0x1046104510441043104310421042104110401040103f103f103e103e103d0444,0xc260c260c250c240c230c230c220c210c21104b104b104a1049104910481047,0x11502c802c702c602c502c502c41050104f104f104e104d104c0c280c280c27,0x105a10591058105710561055105402cc105302ca1052011602c9105101150115,0x106610661065106410631062106110600ec7105f105e0ec4105d105c105b105b,0xedc01460eda0eda106f106f106e106d106c106b0ed4106a1069106810681067,0xede0ede0ede0ede0ede0ab90ab90ab90aba0aba0aba0aba0abb014301440144,0xee20ee20ee20ee10ee00ee00ee00ee00edf0ede0ede0ede0ede0ede0ede0ede,0xeef0eee0eed0eec0eeb0eea0ee90ee90ee80ee80ee70ee60ee50ee40ee40ee3,0x10771076107510741073107210710ef70ef610700ef50ef40ef30ef20ef10ef0,0xf0c0f0b108210810f080f081080107f107e107d107c107b107a10790f001078,0x10880f170f1710871086108508b6108410830f120f110f100f0f0f0e0f0d05bb,0x109510941093109210911090108f108e108e108d108c108c108b108a10891089,0x10a110a0109f109f109e109e109d109d109c109b109a10991099109810971096,0xf3d10aa10aa10a910a910a910a810a710a610a510a510a410a410a310a310a2,0x10b210b210b210b110b010b010b010af10ae10ad10ad10ac10ac10ab10ab10ab,0x10ba10b910b910b810b810b710b710b610b510b510b410b410b310b310b310b2,0xf5610c30f5510c20f5310c110c010bf10bf10be10be10bd10bc10bc10bb10bb,0xf640f630f620f610f600f5f0f5e0f5d0f5c0f5c0f5b0f5a10c50f5810c40f57,0x10cc0f700f7010cb0f6d10ca10c90f6b10c810c70f680f6710c60f6505620f64,0x10d50f7f10d40f7e10d310d20f7c10d110d00f7810cf0f7710ce10cd0f730f73,0xb600f870f8710d80f8610d70f850f850f840f840f840f820f8210d60f810f80,0xb660b660b650b650b650b640b640b640cb40cb40cb40cb40cb40cb30b600b60,0x53f053f053f10db10da10da10d910d906f106f106f006f006ef06ef06ef0358,0x10e610e510e510e410e410e310e310e210e110e010df10de10dd10dc10dc0540,0x10f210f110f010ef10ee10ed10ec10eb10eb10ea10ea10e910e810e810e710e7,0x1c40fb20fb110fc10fb10fb10fa10f910f810f810f710f610f510f410f410f3]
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

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨96,32,72,24⟩
def refs11 : Array ℕ := #[0x110411031102110111000fb710ff10ff10fe10fd0fb30fb30df80df701c501c4,0x1113111211111110110f110e110d110c110b110a110911081107110611051105,0x1120111f111f0fd3111e111d111c111b111a1119111911181117111611151114,0x112311230fd90fd90fd91122112211220bb50bb50bb50bb50fd60bb711211120,0xfdf11250fdd0fdc0fdc0fdb0fdb0fdb0fda0fda0fda11241123112311231123,0x11260e330e330e310e310e2f0e2e0e2e0e2c0e2c0fe30fe30fe10fe10fe10fdf,0x112f112f112e112d112c0fe8112b112a0fe71129112911280e370e3711271127,0x16c016d0fea016f02f7017002f8017202f9017402fb0176017701780e431130,0x113811371137113611351134113311330fec11320931093111310feb016c016c,0x1144114411431142114111401140113f113f113e113d113d113c113b113a1139,0x115111501150114f114e114d114c114b114a114a114911481147114611461145,0x101710161016101510151156115611551154115311530a380a38115211521151,0x115d115d115d115c115b115b115b115a11591159115811581158115711571017,0x116511641164116311631162116211621161116111601160115f115f115f115e,0x103111711170116f102d116e116d116c116c116b116a11691168116711661166,0x6460a5a0a59103c0e92103b103a103910381037103610351174103311731172,0xe9a0e990e980e970e960e950e940a620a610a600a5f0a5e0a5d0a5c0a5b0646,0xea711750ea60ea50ea40ea30ea30ea20ea10ea00e9f0e9e0e9d0e9c0e9b0e9b,0xd530d520d520d520d510d510d500d500d4f0d4f0d4f0d4e0d4e0a6d0d4d1176,0x6400640063f063f063e063e063e063d0d540d540d540a820a820d530d530d53,0x7a5090a09090908090709060906090509040903090309020902090109010640,0x11841183118211811180117f117e117d117c117b117a117911781177117707a6,0xd5a0d5a0d590d580d570d570d560d550d551189118911881187118611851185,0x11502c802c702c602c51190118f118e118d118d118c118b118a0d5c0d5c0d5b,0x11971196105911951194119311921054105311911052105202c9105101150115,0x11a611a511a411a311a211a111a111a0119f119e119d119c119b119a11991198,0x144014501450146066b11ac066c11ab066e066e106c11aa11aa11a911a811a7,0xede0ede0ede0ede0ede0ab90ab90ab90aba0aba0aba0aba0abb014301430143,0xee20ee20ee20ee10ee00ee00ee00ee00edf0ede0ede0ede0ede0ede0ede0ede,0x11ad0eee0eed0eec0eeb0eea0ee90ee90ee80ee80ee70ee60ee50ee40ee40ee3,0x11b9107711b811b711b611b511b411b311b311b2107011b111b00ef311af11ae,0xf0c0f0b1082108111c10f0811c011bf107e107e11be11bd11bc11bb107911ba,0x11c811c711c711c611c511c411c31084108311c20f100f100f0f0f0e0f0d05bb,0x11d411d311d211d111d011cf11cf11ce11ce11cd11cc11cc11cb11ca11c911c9,0x11e011df11de11de11dd11dd11dc11dc11db11db11da11d911d811d711d611d5,0x10ae11e811e811e711e711e611e611e50b1211e411e411e311e311e211e111e1,0x11ee11ee11ee11ed11ed11ec11ec11ec11eb11eb11eb11ea11ea11e911e910ae,0x11f711f611f611f511f511f411f411f311f211f211f111f111f011f011f011ef,0x10c310c31201120010c111ff11fe11fd11fd11fc11fc11fb11fa11f911f811f8,0xf640f630f620f610f600f5f0f5e0f5d0f5c0f5c0f5b0f5a10c50f5810c41202,0x10cc0f700f7010cb0f6d10ca10c90f6b10c810c70f680f6710c60f6505620f64,0xf7f12030f7e0f7e0f7d0f7c0f7b0f7a0f790f780f770f770f7510cd0f730f73,0xddb120c120c120b120a12091208120812071207120712061206120512051204,0xcb60cb60cb50cb50b670b670b670b6601f901f901f901f801f80ddb0ddb0ddb,0x85908591210120f120f120e120e120d098c098b098b098a098a098a098906f1,0x121a12191219121812181217121612161215121412131213121212121211085a,0x122712261225122412231222122112201220121f121e121d121c121c121b121b,0x1c40fb2123110fc10fb1230122f122e122d122d122c122b122a122912291228]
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

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 6 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c3]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((575/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c4]
  have hsmall : ((600/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> linarith only [c2]
  by_cases hcut0 : γ ≤ ((48:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((64:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL0
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2 hL0
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : φ ≤ ((96:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((24:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((24:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((24:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((24:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((72:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((72:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((64:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((72:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : φ ≤ ((64:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
          182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : φ ≤ ((96:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hL3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase11 localHeights11
            182741 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
