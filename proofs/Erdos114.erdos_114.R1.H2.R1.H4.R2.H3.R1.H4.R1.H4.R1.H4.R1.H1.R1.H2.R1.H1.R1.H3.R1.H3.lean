import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
def localGrid : Grid := ⟨2048,64,64,48,2048⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f3c00,0x403b00,0x10000f403c01,0x1c001c403c02,0x280027403c03,0x320032403c04,0x3d003c403c05,0x470046403c06,0x51004f403c07,0x5a0059403c08,0x640062403c09,0x6d006b403c0a,0x81007e413c0b,0x890086413c0c,0x91008d413c0d,0x990095413c0e,0xa900a5423c0f,0xb100ac423c10,0xb900b3423c11,0xc100ba423c12,0xcf00c8433c13,0xd600cf433c14,0xde00d5433c15,0xeb00e2443c16,0xf300e8443c17,0xfa00ef443c18,0xff00f4453c18,0x10600fa453c19,0x10e0101453c1a,0x11a010c463c1b,0x1210112463c1c,0x12d011c473c1d,0x1340122473c1e,0x1380127483c1e,0x13f012c483c1f,0x1460132483c20,0x14a0136493c20,0x151013c493c21,0x15c01464a3c22,0x163014b4a3c23,0x16e01544b3c24,0x178015d4c3c25,0x17f01634c3c26,0x189016b4d3c27,0x19401744e3c28,0x19b01794e3c29,0x19e017c4f3c29,0x1a501814f3c2a,0x1af0189503c2b,0x1b6018e503c2c,0x1b90191513c2c,0x1c00196513c2d,0x1c30199523c2d,0x1c9019e523c2e,0x1cc01a0533c2e,0x1d301a5533c2f,0x1d601a8543c2f,0x1dd01ac543c30,0x1e001af553c30,0x1e701b3553c31,0x1f001ba563c32,0x1f301bc573c32,0x1fa01c1573c33,0x20301c7583c34]
  | 1 => #[0x20601ca593c34,0x20d01ce593c35,0x20f01d05a3c35,0x21601d45a3c36,0x21901d65b3c36,0x21f01da5b3c37,0x22201dc5c3c37,0x22901df5c3c38,0x22b01e15d3c38,0x23401e75e3c39,0x23e01ec5f3c3a,0x24001ee603c3a,0x24701f1603c3b,0x24901f3613c3b,0x25201f8623c3c,0x25401fa633c3c,0x25b01fd633c3d,0x25d01fe643c3d,0x25f0200653c3d,0x2660202653c3e,0x2680204663c3e,0x26b0205673c3e,0x2710208673c3f,0x2730209683c3f,0x275020b693c3f,0x278020c6a3c3f,0x27a020e6b3c3f,0x273020b6b3c3e,0x26d02096b3c3d,0x26402056a3c3c,0x26602066b3c3c,0x25e02026a3c3b,0x25701ff6a3c3a,0x25501fe693c3a,0x24e01fb693c39,0x24601f6683c38,0x24401f3683b38,0x23f01f3683c37,0x23e01f0683b37,0x23c01ee673b37,0x23601ee673c36,0x22f01e8673b35,0x22c01e6663b35,0x22601e3663b34,0x22301e1653b34,0x21d01dd653b33,0x21401d8643b32,0x20e01d4643b31,0x20b01d2633b31,0x20501ce633b30,0x20201cc623b30,0x1fc01c8623b2f,0x1f301c2613b2e,0x1ea01bb603b2d,0x1e401b7603b2c,0x1e101b55f3b2c,0x1db01b15f3b2b,0x1d801ae5e3b2b,0x1d201aa5e3b2a,0x1c801a35d3b29,0x1bf019c5c3b28,0x1b601955b3b27,0x1b001905b3b26,0x1ad018d5a3b26]
  | 2 => #[0x1a601895a3b25,0x19d0181593b24,0x197017d593b23,0x1940179583b23,0x18e0175583b22,0x18a0172573b22,0x184016d573b21,0x17a0165563b20,0x171015c553b1f,0x1670154543b1e,0x1660153543a1e,0x15d014b533b1d,0x1570146533b1c,0x14c013d523a1b,0x1460138523a1a,0x1420134513a1a,0x138012b503a19,0x1320126503a18,0x128011c4f3a17,0x12201174f3a16,0x11d01134e3a16,0x117010d4e3a15,0x11201094d3a15,0x10c01034d3a14,0x10100f94c3a13,0xf600ef4b3a12,0xf000e94b3a11,0xea00e44a3a11,0xe400de4a3a10,0xde00d94a3a0f,0xd800d3493a0f,0xd200ce493a0e,0xcc00c7483a0e,0xc600c2483a0d,0xb900b6473a0c,0xb300b0473a0b,0xac00a9463a0b,0xa600a3463a0a,0x970095453a09,0x910090453a08,0x820081443a07,0x7c007b443a06,0x710070433a06,0x6b006a433a05,0x5e005d423a05,0x580057423a04,0x520052423903,0x400040413a03,0x3a003a413a02,0xf000f403901,0x403900,0x3f3900,0x3e3901,0x3e3902,0x3d3903,0x3d3904,0x3c3905,0x3c3906,0x3b3907,0x3a3908,0x3a3909,0x39390a,0x39390b,0x39390c]
  | 3 => #[0x38390d,0x38390e,0x37390f,0x373910,0x373810,0x40003363911,0x290023363912,0x42003c363813,0x56004f363814,0x580050353815,0x690060353816,0x78006e353817,0x7a006f343818,0x88007d343819,0x95008934381a,0xa1009434381b,0xad009f34381c,0xb000a133381d,0xbb00ab33381e,0xc600b533381f,0xd100bf333820,0xdb00c8333821,0xe500d1333822,0xe400d0333722,0xef00da333823,0xf800e1333724,0x10100e9333725,0x10b00f1333726,0x11400f9333727,0x11e0101333728,0x1270109333729,0x130011033372a,0x13e011c34372b,0x146012334372c,0x14f012a34372d,0x158013134372e,0x15c013535372e,0x165013c35372f,0x16d0142353730,0x16c0140353630,0x178014a363631,0x1800151363632,0x1890157363633,0x18d015a373633,0x1950160373634,0x1a10169383635,0x1a9016f383636,0x1ac0172393636,0x1b40178393637,0x1b8017b3a3637,0x1c001803a3638,0x1c301833b3638,0x1cb01883b3639,0x1cd01883c3539,0x1d5018d3c353a,0x1d801903d353a,0x1e001953d353b,0x1e301983e353b,0x1e6019a3f353b,0x1ee019f3f353c,0x1f101a140353c,0x1f901a640353d,0x1fb01a841353d,0x1fe01aa42353d]
  | 4 => #[0x1fc01a742343d,0x20801b043353e,0x20601ad43343e,0x20901af44343e,0x20c01b145343e,0x21601b746343f,0x21801b947343f,0x21b01bb48343f,0x21d01bd49343f,0x21e01bb4a333f,0x22001bf4a343f,0x22101bd4b333f,0x22301bf4c333f,0x22601c14d333f,0x22801c24e333f,0x22101bf4e333e,0x22401c14f333e,0x22601c350333e,0x22401bf50323e,0x22901c551333e,0x22201c251333d,0x22001be51323d,0x22201c052323d,0x21c01bd52323c,0x21e01bf53323c,0x21701bc53323b,0x21a01be54323b,0x21301bb54323a,0x21601bc55323a,0x20e01b6553139,0x20701b3553138,0x20a01b5563138,0x20301b2563137,0x1fc01af563136,0x1f901ae573135,0x1f201aa573134,0x1f101a7573034,0x1ec01a7573133,0x1ea01a4573033,0x1e401a1573032,0x1dd019d573031,0x1d7019a573030,0x1d1019657302f,0x1ca019357302e,0x1c4018f57302d,0x1be018c57302c,0x1b8018857302b,0x1b70186572f2b,0x1ad017f562f2a,0x1a7017b562f29,0x1a10177562f28,0x19b0173562f27,0x192016c552f26,0x18c0168552f25,0x1860164552f24,0x1820161542f24,0x17c015d542f23,0x17b015b542e23,0x1750157542e22,0x16f0153542e21,0x16c0150532e21,0x166014b532e20,0x1600147532e1f,0x156013f522e1e]
  | 5 => #[0x150013b522e1d,0x1470133512e1c,0x141012e512e1b,0x1370126502e1a,0x1310121502e19,0x1300120502d19,0x12601174f2d18,0x11c010e4e2d17,0x116010a4e2d16,0x11101054e2d15,0x10600fc4d2d14,0xfb00f24c2d13,0xf600ed4c2d12,0xf000e84b2d12,0xeb00e34b2d11,0xdf00d84a2d10,0xda00d44a2d0f,0xda00d34a2c0f,0xce00c8492c0e,0xc800c3492c0d,0xbc00b8482c0c,0xb700b3482c0b,0xaa00a7472c0a,0xa2009f462c0a,0x9d009a462c09,0x980096462c08,0x8f008d452c08,0x8a0088452c07,0x7a0079442c06,0x6a0069432c05,0x640064432c04,0x560056422b04,0x510051422b03,0x390039412b02,0x380038412b01,0x402b00,0x3f2b00,0x3e2b01,0x3d2b01,0x3d2b02,0x3c2b03,0x3b2b04,0x3b2b05,0x3a2a05,0x3a2a06,0x392a07,0x392a08,0x382a08,0x382a09,0x372a0a,0x362a0b,0x362a0c,0x352a0c,0x352a0d,0x34290d,0x342a0e,0x332a0f,0x332910,0x322910,0x322911,0x312912,0x302913,0x302914,0x2f2914]
  | 6 => #[0x2f2915,0x2e2915,0x2e2916,0x2d2917,0x2c2818,0x2c2819,0x2b2819,0x2b281a,0x2a281b,0x2a281c,0x29281c,0x29281d,0x28281e,0x27281f,0x27271f,0x272820,0x262821,0x252721,0x252722,0x1a000b242723,0x45002f242724,0x2a0017232724,0x4d0036232725,0x55003c222726,0x6b0051222727,0x5c0042212727,0x720056212728,0x6e0051212628,0x740056202629,0x87006720262a,0x7b005b1f262a,0x8c006b1f262b,0x9d00791f262c,0x9200701e262c,0xa2007d1e262d,0xa800811d262e,0xa4007d1d252e,0xb3008a1d252f,0xc100951d2530,0xc600991c2531,0xd300a31c2532,0xd800a71b2533,0xd500a31b2433,0xe500b01b2534,0xed00b61b2435,0xf900bf1b2436,0xf200b91a2436,0xfe00c21a2437,0x10900ca1a2438,0x11400d21a2439,0x11000ce1a2339,0x11b00d51a233a,0x12600dd1a233b,0x12b00e21b233b,0x13500e81b233c,0x13200e41b223c,0x13b00eb1b223d,0x14000ef1c223d,0x14a00f51c223e,0x14b00f41d213e,0x15000f81e213e,0x15900fe1e213f,0x15e01011f213f,0x15f010020203f]
  | 7 => #[0x163010421203f,0x168010722203f,0x16c010a23203f,0x1680105231f3f,0x16d0109241f3f,0x171010c251f3f,0x1680107251f3e,0x16d010b261f3e,0x171010e271f3e,0x16e0109271e3e,0x172010c281e3e,0x16a0108281e3d,0x16e010b291e3d,0x172010e2a1e3d,0x16a010a2a1e3c,0x16e010d2b1e3c,0x16f010b2c1d3c,0x16701072c1d3b,0x16c010a2d1d3b,0x170010d2e1d3b,0x168010a2e1d3a,0x16c010d2f1d3a,0x169010c301d39,0x1620106311c38,0x15f0106321c37,0x1640109331c37,0x15c0105331c36,0x1600109341c36,0x1590105341c35,0x15d0108351c35,0x1560105351c34,0x1530100351b34,0x1580103361b34,0x15000ff361b33,0x1550103371b33,0x14e00ff371b32,0x14b00ff381b31,0x1500103391b31,0x14900ff391b30,0x14100fb391b2f,0x14300fa3a1a2f,0x13c00f73a1a2e,0x13a00f73b1a2d,0x13300f33b1a2c,0x13800f73c1a2c,0x13100f33c1a2b,0x12f00f33d1a2a,0x12600ec3d1929,0x12b00f03e1929,0x12500ec3e1928,0x11e00e83e1927,0x12300ed3f1927,0x11c00e93f1926,0x11600e53f1925,0x11500e6401924,0x10e00e2401923,0x10c00de401823,0x10500da401822,0xff00d6401821,0x10400db411821,0xfe00d7411820,0xf700d341181f,0xf100cf41181e,0xf600d342181e]
  | 8 => #[0xf000cf42181d,0xe900cb42181c,0xe800c842171c,0xe100c442171b,0xdb00c042171a,0xd500bc421719,0xce00b7421718,0xc800b3421717,0xcd00b7431617,0xc800b4431716,0xc200b0431715,0xc100ae431615,0xbb00a9431614,0xb500a5431613,0xaf00a0431612,0xa9009c431611,0xa30097431610,0x94008a42160f,0x9c009143150f,0x8d008442150e,0x87007f42150d,0x81007942150c,0x7a007442150b,0x74006f42150a,0x6e006a421509,0x690065421508,0x550052411507,0x540051411407,0x4e004c411406,0x480046411405,0x420041411404,0x3d003c411403,0x210020401403,0x170017401402,0xd000d401401,0x401400,0x3f1400,0x3f1300,0x3f1301,0x3e1302,0x3e1303,0x3d1304,0x3d1205,0x3d1306,0x3c1307,0x3c1207,0x3c1208,0x3b1208,0x3b1209,0x3a120a,0x3a120b,0x39120c,0x39120d,0x39110d,0x38110e,0x38110f,0x37110f,0x371110,0x371111,0x361111,0x361112,0x351112,0x351113,0x351114]
  | 9 => #[0x341115,0x341015,0x331016,0x331017,0x321017,0x321018,0x311019,0x31101a,0x300f1a,0x30101b,0x2f101c,0x2f0f1c,0x2e0f1c,0x2e0f1d,0x2d0f1e,0x2d0f1f,0x2c0f1f,0x2c0f20,0x2b0f20,0x2b0f21,0x2a0e21,0x2a0e22,0x2a0e23,0x290e23,0x290e24,0x280e24,0x280e25,0x270e25,0x270e26,0x260e26,0x260e27,0x250e28,0x250d28,0x240d29,0x230d2a,0x220d2b,0x210d2c,0x210c2c,0x210d2d,0x200d2d,0x200c2e,0x1f0c2e,0x1f0c2f,0x1e0c2f,0x1d0c30,0x1d0c31,0x1c0c31,0x1c0b31,0x1b0b32,0x1b0b33,0x1a0b33,0x1a0b34,0x190b34,0x180b35,0x180b36,0x170b36,0x170a36,0x170a37,0x160a37,0x150a38,0x140a39,0x140939,0x13093a,0x13093b]
  | 10 => #[0x12093b,0x12093c,0x12083c,0x11083c,0x11083d,0x10083d,0x10073d,0x10083e,0x10073e,0x10073f,0x10063f,0x10053f,0x10043f,0x10043e,0x10043d,0x10033d,0x11033d,0x11033c,0x12033c,0x12023c,0x12033b,0x13023b,0x14023a,0x140239,0x150239,0x150139,0x160138,0x160137,0x170137,0x180137,0x180136,0x180036,0x190136,0x190135,0x190035,0x1a0034,0x1b0034,0x1b0033,0x1c0033,0x1c0032,0x1d0031,0x1e0031,0x1e0030,0x1f002f,0x20002f,0x20002e,0x21002e,0x21002d,0x22002d,0x22002c,0x23002b,0x24002a,0x250029,0x260028,0x270027,0x270026,0x280026,0x280025,0x290025,0x290024,0x2a0024,0x2a0023,0x2b0023,0x2b0022]
  | 11 => #[0x2b0021,0x2c0021,0x2c0020,0x2d0020,0x2d001f,0x2e001f,0x2e001e,0x2f001d,0x2f001c,0x30001c,0x31001b,0x31001a,0x320019,0x320018,0x330017,0x340017,0x340016,0x340015,0x350015,0x350014,0x360013,0x360012,0x370011,0x380010,0x38000f,0x39000e,0x39000d,0x3a000c,0x3a000b,0x3b000a,0x3b0009,0x3c0008,0x3c0007,0x3d0006,0x3d0005,0x3d0004,0x3e0104,0x3e0103,0x3e0002,0x3e0102,0x3f0101,0x3f0100,0x400100,0x80007400101,0x10000e400202,0x160013400203,0x3a0038410204,0x3d0038410205,0x410038410206,0x440038410207,0x4a0038410308,0x4f0038410309,0x5e004f42020a,0x61004f42030a,0x65004f42030b,0x68004f42030c,0x6c004f42030d,0x70004f42030e,0x74004f42030f,0x78004f42040f,0x7c004f420410,0x80004f420411,0x85004f420412,0x89004f420413]
  | 12 => #[0x8d004f420414,0x91004f420415,0x96004f420416,0x9a004f420417,0x970048410517,0x9c0048410518,0xa00048410519,0xa5004841051a,0xaa004841051b,0xae004841051c,0xad005540061c,0xb2005540061d,0xb7005540061e,0xbc005540061f,0xc10055400620,0xbe00553f0621,0xc300553f0622,0xc800553f0623,0xc800603e0723,0xcd00613e0724,0xd200613e0725,0xcb00603d0725,0xd100603d0726,0xd600613d0727,0xd5005f3c0728,0xdc006b3c0828,0xe1006c3c0829,0xd3005e3b0729,0xe0006b3b082a,0xe6006b3b082b,0xe0006a3a082b,0xe5006a3a082c,0xe5006939082d,0xec007438092e,0xf2007438092f,0xec007237092f,0xf20073370930,0xf80074370931,0xf20072360931,0xfa007c350a32,0xf80072350933,0xfa007b340a33,0x101007c340a34,0xfb007a330a34,0xfc0079320a35,0x102007b320a36,0x1040083310b36,0x1050082300b37,0x100007f2f0b37,0x10700812f0b38,0x101007f2e0b38,0x10800802e0b39,0x102007e2d0b39,0x10900802d0b3a,0x10c00872c0c3a,0x10d00872b0c3b,0x10800842a0c3b,0x10f00862a0c3c,0x10a0083290c3c,0x112008d290d3c,0x1040081280c3c,0x10c008a280d3c,0x10e008a270d3d,0x1090087260d3d]
  | 13 => #[0x10b0087250d3e,0x1130090250e3e,0x10d008d240e3e,0x108008a230e3e,0x110008d230e3f,0x10a008a220e3f,0x1050086210e3f,0x10c0090210f3f,0x107008c200f3f,0x10100891f0f3f,0xfb00851e0f3f,0x103008e1e103f,0xfd008a1d103f,0xf700861c103f,0xee00811c103e,0xef00851b113e,0xe800811a113e,0xde007b1a113d,0xdf007e19123d,0xd4007819123c,0xc9007119123b,0xd0007919133b,0xc5007219133a,0xbd006a19123a,0xb9006a191339,0xac0062191338,0xa60061191437,0x980057191436,0x9400541a1435,0x8400491a1434,0x73003d1a1433,0x7c00451a1533,0x88004f1b1533,0x7700421b1532,0x6300341b1531,0x72003f1c1531,0x5d00301c1530,0x44001e1c152f,0x3c00191d152e,0x4900231d162e,0x25000b1d162d,0x1500041e162c,0x1f162b,0x1f162a,0x1f1729,0x201729,0x201628,0x201728,0x211727,0x221726,0x231725,0x231724,0x241824,0x241823,0x251822,0x251821,0x261821,0x271820,0x27181f,0x28181e,0x29181d,0x29191c,0x2a191c,0x2a191b]
  | 14 => #[0x2b191a,0x2b1919,0x2c1919,0x2c1918,0x2d1917,0x2e1916,0x2e1915,0x2f1a15,0x2f1a14,0x301a14,0x301a13,0x311a12,0x321a11,0x321a10,0x331a10,0x331a0f,0x341a0e,0x341a0d,0x351b0d,0x351b0c,0x361b0c,0x361b0b,0x371b0a,0x381b09,0x381b08,0x391b08,0x391b07,0x3a1b06,0x3a1b05,0x3b1c05,0x3b1c04,0x3c1c03,0x3d1c02,0x3d1c01,0x3e1c01,0x3f1c00,0x401c00,0x380038411c01,0x380038411d01,0x390038411d02,0x500050421d03,0x550054421d04,0x630062431d04,0x670066431d05,0x780076441d06,0x7d007a441d07,0x8b0089451d08,0x940092461d08,0x990096461d09,0x9e009a461e0a,0xa600a2471e0a,0xab00a6471e0b,0xb700b2481e0c,0xc300bc491e0d,0xc800c0491e0e,0xcd00c4491e0f,0xd300cb4a1e0f,0xd800cf4a1e10,0xe300d84b1e11,0xe900dd4b1f12,0xef00e24c1f12,0xf400e64c1f13,0xf900ea4c1f14,0xfe00ef4d1f14]
  | 15 => #[0x10300f34d1f15,0x10d00fb4e1f16,0x11200ff4e1f17,0x11801034e1f18,0x11c01074f1f18,0x122010a4f1f19,0x122010c4f2019,0x12c011450201a,0x131011750201b,0x137011b50201c,0x140012251201d,0x146012551201e,0x14f012c52201f,0x154012f522020,0x15b0134522121,0x15f0138532121,0x164013b532122,0x16a013e532123,0x1730144542124,0x1780146542125,0x17e0149542126,0x187014e552127,0x185014f542227,0x18e0154552228,0x1940157552229,0x199015955222a,0x19f015c55222b,0x1a5015e55222c,0x1ad016256222d,0x1ac016455232d,0x1b5016956232e,0x1bb016b56232f,0x1b8016955232f,0x1c0016d562330,0x1c6016f562331,0x1c3016d552331,0x1cc0170562332,0x1d10175552433,0x1d70177552434,0x1dd0179552435,0x1e3017b552436,0x1e6017b542437,0x1ee0182542538,0x1ec017c542438,0x1ec0180532538,0x1f20182532539,0x1f8018353253a,0x1f5018252253a,0x1fc018452253b,0x1f9018251253b,0x201018951263c,0x1ff018850263c,0x205018950263d,0x20301884f263d,0x20001874e263d,0x20601884e263e,0x206018c4d273e,0x203018b4c273e,0x20a018d4c273f,0x207018b4b273f,0x205018a4a273f,0x202018849273f,0x205018d49283f,0x202018b48283f]
  | 16 => #[0x1ff018a47283f,0x1fd018846283f,0x1fa018645283f,0x1f7018544283f,0x1fa018944293f,0x1f7018743293f,0x1f0018543293e,0x1ed018342293e,0x1ea018141293e,0x1e8017f40293e,0x1e1017c40293d,0x1dd01793f293d,0x1e0017d3f2a3d,0x1da01773e293d,0x1dc017b3e2a3d,0x1d201753d2a3c,0x1ce01733c2a3c,0x1c7016f3c2a3b,0x1c4016c3b2a3b,0x1b901653a2a3a,0x1bb01693a2b3a,0x1b00162392b39,0x1a4015a382b38,0x1990153372b37,0x191014e372b36,0x18d014a362b36,0x1860145362b35,0x1830145352c35,0x17b0140352c34,0x173013a352c33,0x16f0136342c33,0x1670131342c32,0x15f012b342c31,0x1520121332c30,0x14a011b332c2f,0x1410115332c2e,0x13e0113322d2e,0x136010c322d2d,0x12d0105322d2c,0x12400fe322d2b,0x11b00f7322d2a,0x11200f0322d29,0x10300e3312d28,0x10900e9322d28,0x10000e1322d27,0xf700da322d26,0xf200d6312e26,0xef00d4322e25,0xe500cb322e24,0xde00c5312e24,0xdb00c3322e23,0xd100ba322e22,0xc600b1322e21,0xbc00a8322e20,0xb1009e322e1f,0xa50093322e1e,0x990088322e1d,0x9a008a322f1d,0x8e007f322f1c,0x980089332f1c,0x8b007d332f1b,0x7e0071332f1a,0x6f0063332f19,0x5f0053332f18]
  | 17 => #[0x5d0053342f17,0x4a0041342f16,0x310029342f15,0x490040352f15,0x310029352f14,0x352f13,0x353013,0x363012,0x363011,0x363010,0x37300f,0x37300e,0x37300d,0x38300d,0x38300c,0x39300b,0x39300a,0x3a3009,0x3a3008,0x3b3107,0x3b3006,0x3b3105,0x3c3105,0x3c3104,0x3d3103,0x3e3102,0x3e3101,0x3e3100,0x3f3100,0x403100,0xf000f403101,0x3a0039413102,0x40003f413103,0x520051423103,0x570057423204,0x6a0069433205,0x70006f433206,0x7b007a443206,0x81007f443207,0x90008e453208,0x960093453209,0x9e009c463209,0xa400a146320a,0xb100ae47320b,0xb700b347320c,0xc400bf48320d,0xc900c448320e,0xd000cb49320e,0xd600d049320f,0xdc00d64a330f,0xe200db4a3310,0xed00e64b3211,0xed00e64b3311,0xf800f14c3312,0xfe00f54c3313,0x10300fb4d3313,0x10900ff4d3314,0x11401094e3315,0x11e01134f3316,0x129011c503317,0x12e0121503318,0x1340125503319,0x138012a513319,0x13e012e51331a]
  | 18 => #[0x142013252331a,0x148013752331b,0x14c013b53331b,0x153014053341c,0x15c014954341d,0x162014c54331e,0x166015155341e,0x16c015555341f,0x170015956341f,0x175015d563420,0x17f0165573421,0x188016d583422,0x18e0171583423,0x1920174593423,0x1980178593424,0x19b017b5a3424,0x1a1017f5a3425,0x1aa01865b3426,0x1b0018a5b3427,0x1b3018d5c3427,0x1ba01935c3528,0x1bd01965d3528,0x1c201985d3429,0x1c3019a5d3529,0x1cc01a05e352a,0x1d501a65f352b,0x1de01ad60352c,0x1e401b060352d,0x1ed01b661352e,0x1f601bc62352f,0x1fc01bf623530,0x1fe01c1633530,0x20401c5633531,0x20701c7643531,0x20d01ca643532,0x20e01cc643632,0x21701d1653633,0x21d01d4653634,0x22601d9663635,0x22f01de673636,0x23501e0673637,0x23701e2683637,0x23e01e5683638,0x24401e7683639,0x24601e9693639,0x24c01eb69363a,0x24e01ee69373a,0x25601f26a373b,0x25d01f46a373c,0x26301f66a373d,0x26901f86a373e,0x27001fa6a373f,0x27101fe6a383f,0x26e01f969373f,0x26f01fd69383f,0x26d01fc68383f,0x26b01fa67383f,0x26901f966383f,0x26201f766383e,0x26001f565383e,0x25e01f464383e,0x25f01f764393e,0x25601f363393d,0x25401f262393d]
  | 19 => #[0x24e01ef62393c,0x24b01ed61393c,0x24901ec60393c,0x24201e960393b,0x24001e75f393b,0x23701e25e393a,0x23401e05d393a,0x22e01dd5d3939,0x22b01db5c3939,0x22501d85c3938,0x22201d65b3938,0x21901d05a3937,0x21001cb593936,0x21101cd593a36,0x20601c5583935,0x20801c7583a35,0x20501c5573a35,0x1fe01c1573a34,0x1fb01be563a34,0x1f501ba563a33,0x1f201b8553a33,0x1eb01b4553a32,0x1e801b1543a32,0x1e201ad543a31,0x1d801a6533a30,0x1d501a3523a30,0x1ce019f523a2f,0x1c40197513a2e,0x1ba0190503a2d,0x1b001884f3a2c,0x1a601804e3a2b,0x1a0017b4e3a2a,0x19501734d3a29,0x19201704c3a29,0x18b016b4c3a28,0x18401654c3a27,0x18101624b3a27,0x17a015d4b3a26,0x16f01544a3a25,0x168014e4a3a24,0x165014c493b24,0x15e0146493b23,0x1560140493a22,0x153013d483b22,0x14c0137483b21,0x141012d473b20,0x13a0127473b1f,0x12f011d463b1e,0x1270117463b1d,0x11c010c453b1c,0x1140106453b1b,0x10800fb443b1a,0x10100f5443b19,0xf900ee443b18,0xf400e9433b18,0xec00e2433b17,0xe500db433b16,0xdd00d5433b15,0xd000c8423b14,0xc800c1423b13,0xc000ba423b12,0xb100ab413b11,0xa900a4413b10,0xa1009c413b0f]
  | 20 => #[0x990095413b0e,0x870084403b0d,0x7f007b403b0c,0x760073403b0b,0x6d006a403b0a,0x630061403b09,0x5a0058403b08,0x50004f403b07,0x470046403b06,0x3d003c403b05,0x3f3b04,0x3f3b03,0x3f3c02,0x3f3c01,0x3f3b01,0x3f3b00,0x680066413c08,0x70006e413c09,0x780076413c0a,0x9a0096423c0d,0xa2009d423c0e,0xb800b3433c10,0xc000ba433c11,0xc700c1433c12,0xd500ce443c13,0xdd00d5443c14,0xe400db443c15,0xf100e7453c16,0xf800ee453c17,0x10400f9463c18,0x10b00ff463c19,0x1130105463c1a,0x11e0110473c1b,0x1250116473c1c,0x1310121483c1d,0x13c012b493c1e,0x1430131493c1f,0x14e013a4a3c20,0x15501404a3c21,0x16001494b3c22,0x16a01524c3c23,0x17101584c3c24,0x175015b4d3c24,0x17c01614d3c25,0x18301664d3c26,0x18601694e3c26,0x18d016f4e3c27,0x19001724f3c27,0x19701774f3c28,0x1a1017f503c29,0x1ab0187513c2a,0x1b2018c513c2b,0x1bc0194523c2c,0x1c6019c533c2d,0x1c9019e543c2d,0x1cf01a3543c2e,0x1d901aa553c2f,0x1e301b1563c30,0x1ec01b8573c31,0x1f601bf583c32,0x1ff01c5593c33,0x20901cc5a3c34,0x21201d25b3c35,0x21b01d85c3c36]
  | 21 => #[0x21e01da5d3c36,0x22401de5d3c37,0x22e01e35e3c38,0x23001e55f3c38,0x23701e95f3c39,0x23901eb603c39,0x24201f0613c3a,0x24b01f5623c3b,0x24e01f7633c3b,0x25701fb643c3c,0x25901fd653c3c,0x2620201663c3d,0x26d0207683c3e,0x275020d6c3c3e,0x26f020a6c3c3d,0x26002046b3c3b,0x1f901c6613b2f,0x1f001c0603b2e,0x1cf01a75d3b2a,0x1c501a05c3b29,0x1a30186593b25,0x1900176573b23,0x181016a563b21,0x1770161553b20,0x16d0159543b1f,0x1630150533a1e,0x1530143523b1c,0x12e01214f3a18,0x10700ff4c3a14,0xfc00f44b3a13,0xbf00bb473a0d,0x880086443a08,0x3b3908,0x3a390a,0x39390d,0x38390f,0x2a0025373911,0x44003e373912,0x56004f373813,0x67005f363815,0x76006d363816,0x84007a363817,0x85007b353818,0x920087353819,0x9e009235381a,0xaa009d35381b,0xb500a735381c,0xb800a934381d,0xc000b135381d,0xc300b334381e,0xce00bd34381f,0xd800c6343820,0xe200cf343821,0xec00d8343822,0xeb00d6343722,0xf600e0343823,0xfe00e7343724,0x10700ef343725,0x11100f7343726,0x11600fc353726,0x11f0104353727,0x128010b353728,0x1310112353729,0x13a011a35372a]
  | 22 => #[0x142012135372b,0x147012536372b,0x150012c36372c,0x158013336372d,0x161013936372e,0x165013d37372e,0x16d014437372f,0x176014a373730,0x1740148373630,0x1800152383631,0x1880158383632,0x1940161393633,0x19c0167393634,0x1a0016a3a3634,0x1a801703a3635,0x1b401793b3636,0x1b7017c3c3636,0x1bf01813c3637,0x1c701863c3638,0x1ca01893d3638,0x1d2018e3d3639,0x1d501913e3639,0x1d4018e3e3539,0x1df01963f353a,0x1ea019d40353b,0x1ec019f41353b,0x1f401a441353c,0x1f701a642353c,0x20101ac43353d,0x20401ae44353d,0x20601b145353d,0x20401ad45343d,0x20e01b445353e,0x21001b646353e,0x20e01b346343e,0x21101b547343e,0x21401b748343e,0x22201c04b343f,0x22501c24c343f,0x22701c44d343f,0x22b01c44f333f,0x22d01c650333f,0x23001c851333f,0x22b01c652333e,0x22c01c553323e,0x22e01c853333e,0x22701c553333d,0x22501c253323d,0x22701c354323d,0x22101c154323c,0x22301c255323c,0x21f01c156323b,0x21801be56323a,0x21b01c057323a,0x21301ba573139,0x20c01b7573138,0x20f01b9583138,0x20801b6583137,0x20201b3583136,0x1fb01b0583135,0x1f501ac583134,0x1f601ac593034,0x1f801af593134,0x1f101ab593133]
  | 23 => #[0x1f001a9593033,0x1e901a5593032,0x1e301a2593031,0x1dd019f593030,0x1d4019958302f,0x1d7019b59302f,0x1cd019558302e,0x1c7019258302d,0x1c1018e58302c,0x1bb018a58302b,0x1ba0188582f2b,0x1b10182572f2a,0x1aa017e572f29,0x1a4017a572f28,0x19e0176572f27,0x1950170562f26,0x18f016c562f25,0x1890167562f24,0x1800160552f23,0x17f015f552e23,0x179015b552e22,0x16a014f542e20,0x15a0143532e1e,0x14b0136522e1c,0x1450132522e1b,0x13b012a512e1a,0x12b011c502d18,0x12101134f2d17,0x11b010e4f2d16,0x10100f74d2d13,0xf000e84c2d11,0xe500de4b2d10,0x65004c232726,0x810062212629,0x97007520262b,0xac00861f262d,0xb1008a1e262e,0xad00861e252e,0xbb00911e252f,0xce00a01d2531,0xda00aa1d2532,0xdf00ad1c2533,0xdc00a91c2433,0xeb00b71c2534,0xf400bc1c2435,0xff00c41c2436,0x10a00cc1c2437,0x11500d41c2438,0x11f00dc1c2439,0x11c00d81c2339,0x12600df1c233a,0x13000e61c233b,0x13a00ed1c233c,0x13c00ed1d223c,0x14500f31d223d,0x14a00f71e223d,0x15400fd1e223e,0x15500fc1f213e,0x162010520213f,0x167010921213f,0x170010e24203f,0x174011125203f,0x175010f261f3f,0x1790112271f3f]
  | 24 => #[0x1750111281f3e,0x1790114291f3e,0x17a01122a1e3e,0x17601112b1e3d,0x17a01142c1e3d,0x17301102c1e3c,0x17701132d1e3c,0x17b01162e1e3c,0x17701112e1d3c,0x17401102f1d3b,0x1780113301d3b,0x1700110301d3a,0x1750113311d3a,0x1710112321d39,0x1750115331d39,0x16b010d331c38,0x16f0110341c38,0x168010c341c37,0x16c010f351c37,0x165010c351c36,0x169010f361c36,0x162010c361c35,0x166010f371c35,0x15f010b371c34,0x15c0106371b34,0x1600109381b34,0x1590106381b33,0x15e0109391b33,0x1570106391b32,0x15b01093a1b32,0x15401063a1b31,0x15801093b1b31,0x15201063b1b30,0x14b01023b1b2f,0x14d01013c1a2f,0x14600fe3c1a2e,0x14a01013d1a2e,0x14400fe3d1a2d,0x13d00fb3d1a2c,0x14200fe3e1a2c,0x13b00fb3e1a2b,0x13400f73e1a2a,0x13900fb3f1a2a,0x13000f43f1929,0x12a00f03f1928,0x12f00f4401928,0x12800f1401927,0x12200ed401926,0x12000ed411925,0x11900ea411924,0x11300e6411923,0x11600e6421823,0x10f00e3421822,0x10900df421821,0x10300db421820,0xfc00d742181f,0x10200dc43181f,0xfb00d843181e,0xf500d443181d,0xef00d043181c,0xed00cd43171c,0xe700ca43171b,0xe100c543171a,0xdb00c1431719]
  | 25 => #[0xd500bd431718,0xce00b9431717,0x9d009243160f,0x96008c43150e,0x90008843150d,0x8a008343150c,0x85007e43150b,0x630060421507,0x630060421407,0x5d005b421406,0x3c1306,0x3b1207,0x3a1209,0x39120b,0x38120d,0x38110d,0x341113,0x341114,0x331115,0x331015,0x311017,0x311018,0x301019,0x30101a,0x2f0f1a,0x2f101b,0x2e101c,0x2d0f1c,0x2d0f1d,0x2c0f1e,0x2a0f21,0x290e22,0x280e23,0x270e24,0x260e25,0x250e26,0x250e27,0x240e28,0x240d28,0x230d29,0x220d2a,0x210d2b,0x200d2c,0x200c2c,0x1f0d2d,0x1e0c2e,0x1d0c2f,0x1c0c30,0x1b0c31,0x1b0b31,0x190b33,0x180b34,0x170b35,0x160b36,0x160a36,0x150a37,0x140a38,0x130a39,0x13033b,0x14023b,0x15023a,0x160239,0x160139,0x170138]
  | 26 => #[0x190036,0x1a0136,0x1a0135,0x1a0035,0x1c0034,0x1d0033,0x1d0032,0x1f0031,0x1f0030,0x200030,0x21002f,0x22002e,0x23002d,0x23002c,0x24002c,0x24002b,0x25002b,0x25002a,0x260029,0x270028,0x280027,0x290026,0x2a0025,0x2b0024,0x2c0023,0x2c0022,0x2d0021,0x2e0020,0x2f001f,0x2f001e,0x30001d,0x31001c,0x32001a,0x330019,0x330018,0x350016,0x360015,0x360014,0x370012,0x380011,0x39000f,0x3a000d,0x3b000b,0x3c0009,0x3d0007,0x3e0004,0x1c0016400204,0x4f003841020a,0x53003841030a,0x57003841030b,0x5b003841030c,0x60003841030d,0x64003841030e,0x68003841030f,0x6d003a41040f,0x71003a410410,0x76003a410411,0x7b003a410412,0x7f003a410413,0x84003a410414,0x88003a410415,0x8d003a410416,0x89003a400417,0x8e0047400517]
  | 27 => #[0x930047400518,0x980047400519,0x9d004840051a,0xa2004840051b,0x9e00473f051c,0xa400533f061c,0xaa00543f061d,0xaf00543f061e,0xb400543f061f,0xac00533e061f,0xb100533e0620,0xb700533e0621,0xbc00543e0622,0xb400523d0622,0xba00523d0623,0xc0005f3d0723,0xc6005f3d0724,0xc4005e3c0725,0xc3005c3b0726,0xc8005d3b0727,0xc7005c3a0728,0xce00673a0828,0xd400683a0829,0xc6005a390729,0xd3006739082a,0xd9006839082b,0xd3006538082b,0xd9006638082c,0xd8006537082d,0xe6007137092e,0xe0006f36092e,0xe6007036092f,0xe0006d35092f,0xe6006f350930,0xe6006e340931,0xee0077330a32,0xe7006b320933,0xef0076320a33,0xef0075310a34,0xf00074300a35,0xf100732f0a36,0xf9007d2f0b36,0xfa007d2e0b37,0xf4007a2d0b37,0xfb007c2d0b38,0xf600792c0b38,0xfd007b2c0b39,0xf700782b0b39,0xf800772a0b3a,0x10100822a0c3a,0xfb007f290c3a,0x1020081290c3b,0xfd007e280c3b,0xfe007d270c3c,0x1070087270d3c,0x1010084260d3c,0xf9007a260c3c,0xfb0081250d3c,0x1030084250d3d,0xfd0081240d3d,0x1000080230d3e,0x1020087220e3e,0xfc0083210e3e,0xff0083200e3f]
  | 28 => #[0xf9007f1f0e3f,0xf500811d0f3f,0xef007d1c0f3f,0xe900791b0f3f,0xf100821b103f,0xea007d1a103f,0xe000781a103e,0xe2007c19113e,0xd0007118113d,0xd8007918123d,0xcd007318123c,0xc1006b18123b,0xb9006517123b,0xc9007418133b,0xbd006c18133a,0xac005d17123a,0xb5006517133a,0xb00064181339,0xa7005d171339,0xa3005b181338,0x9d0059181437,0x8e004e181436,0x89004c191435,0x780040191434,0x650032191433,0x6f003a191533,0x6900371a1532,0x5200271a1531,0x4b00221b1530,0x1900051c152e,0x3000111c162e,0x1d162c,0x1e162b,0xbc00b6481e0d,0xde00d34a1e11,0x10800f74d1f16,0x10e00fa4d1f17,0x11d01064e1f19,0x12801104f201a,0x12d01134f201b,0x13c011e50201d,0x14b012851201f,0x151012c512020,0x1610138522122,0x166013b522123,0x16f0141532124,0x1750143532125,0x17a0146532126,0x1800149532127,0x181014c532227,0x18b0152542228,0x1900154542229,0x196015754222a,0x19c015954222b,0x1a1015c54222c,0x1a7015e54222d,0x1a9016254232d,0x1af016454232e,0x1b5016754232f,0x1bb0169542330,0x1c0016b542331,0x1c6016d542332,0x1ce0173542433,0x1d40175542434]
  | 29 => #[0x1d10174532434,0x1d70176532435,0x1dd0177532436,0x1e10178522437,0x1e9017e522538,0x1e40178512438,0x1e6017d512538,0x1ec017f512539,0x1f0017f50253a,0x1f4017f4f253b,0x1fa01854e263c,0x1f701834d263c,0x1fd01854d263d,0x1fb01844c263d,0x20101864c263e,0x1ff01844b263e,0x20101894b273e,0x1fe01884a273e,0x1fc018649273e,0x200018748273f,0x1fd018547273f,0x1fa018346273f,0x1f5018343283f,0x1f2018142283f,0x1ef017f41283f,0x1f1018441293f,0x1e4017d3f293e,0x1e1017a3e293e,0x1d701753d293d,0x1d901793d2a3d,0x1d601763c2a3d,0x1d301723c293d,0x1d201743b2a3d,0x1cb01703b2a3c,0x1c8016d3a2a3c,0x1bd0167392a3b,0x1b90164382a3b,0x1b20160382a3a,0x1b00160372b3a,0x1a8015c372b39,0x1a50159362b39,0x19d0154362b38,0x1990151352b38,0x191014c352b37,0x1850144342b36,0x179013b332b35,0x17b013e332c35,0x1730138332c34,0x167012f322c33,0x15e0129322c32,0x1560123322c31,0x1490119312c30,0x1400112312c2f,0x138010c312c2e,0x139010e312d2e,0x1310107312d2d,0x12c0103302d2d,0x12300fc302d2c,0x11900f4302d2b,0x11000ed302d2a,0x10700e5302d29,0xfd00de302d28,0xf400d6302d27,0xea00cd302d26]
  | 30 => #[0xec00d0302e26,0xe200c7302e25,0xd700be302e24,0xcd00b5302e23,0xc200ac302e22,0xbf00a9312e21,0xb300a0312e20,0xa80095312e1f,0x9c008a312e1e,0x8f007e312e1d,0x900080312f1d,0x830074312f1c,0x800072322f1b,0x710064322f1a,0x610055322f19,0x4d0042322f18,0x4b0041332f17,0x320029332f16,0x342f14,0x342f13,0x353012,0x353011,0x36300f,0x38300b,0x393009,0x3a3107,0xbe00ba48320c,0xe800e14b3310,0x157014454341c,0x165015055331e,0x1790161573420,0x1c6019c5e3529,0x1cf01a35f352a,0x1e701b361352d,0x25401f169373b,0x25a01f369373c,0x26101f569373d,0x26701f769373e,0x26b01f868373f,0x26601f865383f,0x25b01f363383e,0x25d01f663393e,0x25b01f462393e,0x25901f162383e,0x25201f061393d,0x25001ef60393d,0x24701ea5f393c,0x24401e85e393c,0x23e01e55e393b,0x23b01e45d393b,0x23201df5c393a,0x23001dd5b393a,0x22901d95b3939,0x22601d75a3939,0x22001d45a3938,0x21d01d2593938,0x21401cc583937,0x20a01c6573936,0x20c01c9573a36,0x20101c0563935,0x20201c3563a35,0x1f901bc553a34,0x1f601ba543a34,0x1ef01b6543a33]
  | 31 => #[0x1e601af533a32,0x1e301ac523a32,0x1dc01a8523a31,0x1d201a1513a30,0x1c80199503a2f,0x1be01924f3a2e,0x1b7018d4f3a2d,0x1b4018a4e3a2d,0x1ad01854e3a2c,0x1aa01824d3a2c,0x1a3017d4d3a2b,0x1a0017a4c3a2b,0x19901754c3a2a,0x18f016d4b3a29,0x18801684b3a28,0x17d015f4a3a27,0x17601594a3a26,0x1730156493a26,0x16c0150493a25,0x1610147483a24,0x1620148483b24,0x15a0143483b23,0x14f0138473a22,0x14f0139473b22,0x1480133473b21,0x144012f463b21,0x13d0129463b20,0x131011f453b1f,0x12a0119453b1e,0x1230113453b1d,0x11e010e443b1d,0x1170108443b1c,0x10f0101443b1b,0x10300f6433b1a,0xfb00ef433b19,0xef00e3423b18,0xe700dd423b17,0xdf00d6423b16,0xd700cf423b15,0xc900c1413b14,0xc100ba413b13,0xb900b3413b12,0xa1009c403b10,0x990094403b0f,0x90008c403b0e,0x5300513f3b09,0x4800463f3b08,0x3c003a3f3b07,0x2d002d3f3b06,0x1b001b3f3b05,0x403c00,0x23201e55d3c39,0x23b01ea5e3c3a,0x25001f6613c3c,0x26201fe643b3e,0x26501ff653b3e,0x2670201663b3e,0x2700205673b3f,0x2720206683b3f,0x2740207693b3f,0x27602096a3b3f,0x27002066a3b3e,0x26902046a3b3d,0x26302026a3b3c]
  | 32 => #[0x2600200693b3c,0x25a01fd693b3b,0x25301fb693b3a,0x25201f8693a3a,0x25101f9683b3a,0x24901f3683a39,0x24101ef673a38,0x23a01ec673a37,0x23801ea663a37,0x23101e7663a36,0x22b01e4663a35,0x22901e2653a35,0x22001dc643a34,0x21901d9643a33,0x21101d3633a32,0x20801ce623a31,0x20101ca623a30,0x1ff01c8613a30,0x1f801c4613a2f,0x1f601c2603a2f,0x1ef01be603a2e,0x1e601b75f3a2d,0x1e001b35f3a2c,0x1dd01b15e3a2c,0x1d701ad5e3a2b,0x1d301a85d392b,0x1ce01a65d3a2a,0x1c4019d5c3929,0x1ba01965b3928,0x1b1018f5a3927,0x1ab018b5a3926,0x1a80188593926,0x1a20183593925,0x198017c583924,0x1920177583923,0x18f0174573923,0x189016f573922,0x185016c563922,0x17f0167563921,0x175015f553920,0x16c015754391f,0x162014f53391e,0x15c014a53391d,0x152014152391c,0x14c013c52391b,0x148013851391b,0x142013351391a,0x13e012f50391a,0x137012a503919,0x13301254f3819,0x12d01214f3918,0x12301174e3917,0x11c01114e3816,0x11101084d3815,0x10600fd4c3814,0x10000f84c3813,0xfb00f34b3813,0xf500ee4b3812,0xea00e34a3811,0xde00d8493810,0xd800d249380f,0xd100cc48380f,0xcb00c748380e,0xbf00bb47380d]
  | 33 => #[0xb900b547380c,0xab00a846380b,0xa500a346380a,0x970095453809,0x880086443808,0x820080443807,0x710070433806,0x710070433706,0x6b006a433805,0x5e005d423805,0x580057423704,0x520052423703,0x400040413703,0x3a003a413702,0xf000f403701,0x403700,0x3f3700,0x3e3700,0x3e3701,0x3e3702,0x3d3703,0x3d3704,0x3c3705,0x3b3706,0x3b3707,0x3a3708,0x3a3709,0x39370a,0x39370b,0x39360b,0x39360c,0x38360d,0x38360e,0x37360f,0x373610,0x363611,0x21001c363612,0x3f0039363613,0x400038353614,0x55004d353615,0x66005d353616,0x75006b353617,0x77006d343618,0x85007a343619,0x92008634361a,0x9d009034351b,0xa9009b34351c,0xa0009233351c,0xac009d33351d,0xb700a733351e,0xc200b133351f,0xcd00bb333520,0xd700c4333521,0xe200cd333522,0xec00d5333523,0xf500de333524,0xff00e6333525,0x10800ee333526,0x10700ec333426,0x11200f6333527,0x11b00fe333528,0x11900fc333428,0x1220103333429,0x12b010b33342a]
  | 34 => #[0x134011233342b,0x139011734342b,0x142011d34342c,0x14b012434342d,0x153012b34342e,0x158012f35342e,0x160013635342f,0x169013c353430,0x167013a353330,0x1750146363431,0x17c014a363332,0x1840150363333,0x1880153373333,0x1900159373334,0x19c0162383335,0x1a40167383336,0x1a7016b393336,0x1af0170393337,0x1b301733a3337,0x1bb01783a3338,0x1b901753a3238,0x1be017b3b3338,0x1c601803b3339,0x1c4017d3b3239,0x1c801803c3239,0x1cf01853c323a,0x1d301883d323a,0x1da018c3d323b,0x1de018f3e323b,0x1e101923f323b,0x1e801963f323c,0x1ec019840323c,0x1f3019c40323d,0x1f6019f41323d,0x1f4019b41313d,0x1f7019d42313d,0x20101a343313e,0x20301a544313e,0x20601a745313e,0x21001ad46313f,0x21101ab47303f,0x21301af47313f,0x21501b148313f,0x21301ad48303f,0x21601af49303f,0x21801b04a303f,0x21b01b24b303f,0x21d01b44c303f,0x22001b64d303f,0x22001b44e2f3f,0x21a01b14e2f3e,0x21c01b34f2f3e,0x21f01b4502f3e,0x21a01b3512f3d,0x21d01b5522f3d,0x21601b2522f3c,0x21401ae522e3c,0x21701b0532e3c,0x21001ae532e3b,0x21301af542e3b,0x20c01ad542e3a,0x20f01ae552e3a,0x20801ac552e39,0x20201a9552e38]
  | 35 => #[0x20001a5552d38,0x20301a7562d38,0x1fc01a5562d37,0x1f601a2562d36,0x1f0019f562d35,0x1f201a1572d35,0x1ec019e572d34,0x1e6019b572d33,0x1de0195572c32,0x1d80192572c31,0x1d2018f572c30,0x1cb018c572c2f,0x1c50189572c2e,0x1bf0185572c2d,0x1b60180562c2c,0x1b0017c562c2b,0x1af017a562b2b,0x1a90176562b2a,0x1a30173562b29,0x19d016f562b28,0x1930169552b27,0x18e0165552b26,0x1880161552b25,0x17e015a542b24,0x1780156542b23,0x1770155542a23,0x1720151542a22,0x168014a532a21,0x1620146532a20,0x159013e522a1f,0x153013a522a1e,0x14d0136522a1d,0x1490132512a1d,0x144012e512a1c,0x13d012851291b,0x13a0126502a1b,0x1340121502a1a,0x12e011c502919,0x12901184f2919,0x12401134f2918,0x11a010b4e2917,0x11401064e2916,0x10a00fd4d2915,0x10400f94d2914,0xf900ef4c2913,0xf400eb4c2912,0xef00e54b2912,0xe900e04b2811,0xdd00d64a2810,0xd800d14a280f,0xd200cb49280f,0xcc00c649280e,0xc700c249280d,0xbb00b648280c,0xae00ab47280b,0xa900a647280a,0xa1009e46280a,0x9c0099462709,0x970095462808,0x8e008c452808,0x7f007d442707,0x7a0078442706,0x690068432705,0x640063432704]
  | 36 => #[0x560055422704,0x510050422703,0x390039412702,0x380038412701,0x402700,0x3f2700,0x3f2600,0x3e2601,0x3d2601,0x3d2602,0x3c2603,0x3b2604,0x3b2605,0x3a2605,0x3a2606,0x392607,0x392608,0x382508,0x382509,0x37250a,0x36250b,0x36250c,0x35250c,0x35250d,0x34250d,0x34250e,0x33250f,0x332510,0x322410,0x322511,0x312512,0x312412,0x302413,0x302414,0x2f2414,0x2f2415,0x2e2415,0x2e2416,0x2d2417,0x2c2418,0x2c2419,0x2b2419,0x2b241a,0x2b231a,0x2a231b,0x2a231c,0x29231c,0x29231d,0x28231e,0x27231f,0x272320,0x262321,0x252321,0x252222,0x242223,0x1c000b242224,0x232224,0x2a0015232225,0x35001e222226,0x3e0025212227,0x47002d202228,0x400026202128,0x5b003d202129,0x49002d1f2129]
  | 37 => #[0x6200431f212a,0x7700541f212b,0x7d00591e212c,0x83005d1d212d,0x94006b1d212e,0x8f00661d202e,0x9f00731d202f,0x95006a1c202f,0xa400771c2030,0xb300831c2031,0xaa007b1b2031,0xb800861b2032,0xc500911b2033,0xc1008c1b1f33,0xce00961b1f34,0xc6008f1a1f34,0xd300991a1f35,0xdf00a21a1f36,0xeb00ab1a1f37,0xf200ae1a1e38,0xfd00b61a1e39,0x10800be1a1e3a,0x11200c51a1e3b,0x10e00bf1a1d3b,0x11800c61a1d3c,0x11e00cb1b1d3c,0x12800d11b1d3d,0x12400cc1b1c3d,0x13200d61c1c3e,0x13800da1d1c3e,0x14100df1d1c3f,0x14600e31e1c3f,0x14100dd1e1b3f,0x14600e11f1b3f,0x14b00e5201b3f,0x15000e8211b3f,0x15000e6221a3f,0x15500e9231a3f,0x15900ec241a3f,0x15e00ef251a3f,0x15500eb251a3e,0x15600e926193e,0x15a00ec27193e,0x15e00ef28193e,0x15700eb28193d,0x15b00ee29193d,0x15f00f12a193d,0x15800ee2a193c,0x15300e82a183c,0x15800eb2b183c,0x15c00ee2c183c,0x15500ea2c183b,0x15900ed2d183b,0x15600ed2e183a,0x15b00f02f183a,0x15700ea2f173a,0x14f00e72f1739,0x15400ea301739,0x15100ea311738,0x14e00ea321737,0x14a00e3321637,0x15300ed331737,0x14b00ea331736,0x14800e3331636]
  | 38 => #[0x14c00e6341636,0x14500e3341635,0x14a00e7351635,0x14300e4351634,0x14700e7361634,0x14000e4361633,0x14200e1371533,0x13b00de371532,0x13f00e1381532,0x13900de381531,0x13d00e2391531,0x13700df391530,0x13000dc39152f,0x13500e03a152f,0x12e00dd3a152e,0x13300e03b152e,0x12900d73b142d,0x12800d83c142c,0x12100d53c142b,0x12000d63d142a,0x11900d43d1429,0x11f00d73e1429,0x11800d53e1428,0x10f00cc3e1327,0x11400d03f1327,0x10e00cd3f1326,0x10800cb3f1325,0x10700cc401324,0x10100c9401323,0xff00c4401223,0xfb00c6401322,0xf800c3411221,0xf100c0411220,0xeb00bd41121f,0xe500ba41121e,0xeb00be42121e,0xe500bb42121d,0xdf00b842121c,0xdd00b442111c,0xd700b142111b,0xd100ae42111a,0xcb00aa421119,0xc500a7421118,0xbf00a3421117,0xc000a6431116,0xba00a2431115,0xb3009c431014,0xad0098431013,0xa80095431012,0xa20091431011,0x9d008d431010,0x97008943100f,0x8d007f420f0f,0x88007d42100e,0x810077420f0d,0x7c0072420f0c,0x76006e420f0b,0x70006a420f0a,0x6b0065420f09,0x660061420f08,0x52004e410f07,0x51004d410e07,0x4b0049410e06,0x460044410e05]
  | 39 => #[0x40003f410e04,0x3c003b410e03,0x1f001e400e03,0x160016400e02,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d00,0x3f0d01,0x3e0d02,0x3e0d03,0x3d0d04,0x3d0c05,0x3c0d06,0x3c0d07,0x3b0c07,0x3b0c08,0x3a0c09,0x3a0c0a,0x390c0b,0x390c0c,0x380c0d,0x380b0d,0x380b0e,0x370b0f,0x360b10,0x360b11,0x350b12,0x340b13,0x340b14,0x330b15,0x330a15,0x320a16,0x320a17,0x310a17,0x310a18,0x300a19,0x300a1a,0x2f091a,0x2f0a1b,0x2e0a1c,0x2e091c,0x2d091c,0x2d091d,0x2c091e,0x2c091f,0x2b091f,0x2b0920,0x2a0920,0x2a0921,0x290821,0x290822,0x280823,0x270824,0x260825,0x250726,0x250826,0x240827,0x240728,0x230728,0x230729,0x220729,0x22072a,0x21072b]
  | 40 => #[0x20072b,0x20072c,0x20062c,0x1f062d,0x1e062e,0x1d062f,0x1c062f,0x1c0630,0x1b0630,0x1b0631,0x1a0531,0x1a0532,0x190533,0x180534,0x170534,0x170435,0x160436,0x160437,0x150437,0x150438,0x140438,0x140439,0x140339,0x130339,0x13033a,0x12023b,0x11023c,0x11023d,0x10023d,0x10013d,0x10013e,0x10003e,0x10013f,0x10003f,0x10003d,0x11003d,0x11003c,0x12003c,0x12003b,0x13003b,0x13003a,0x140039,0x150038,0x160037,0x170037,0x170036,0x180035,0x190034,0x1a0033,0x1c0031,0x1e002f,0x23012b,0x24012a,0x240129,0x250129,0x260128,0x260127,0x270126,0x280225,0x290224,0x2a0223,0x2b0222,0x2b0221,0x2c0221]
  | 41 => #[0x2c0320,0x2d0320,0x2d021f,0x2d031f,0x2e031e,0x2f031d,0x2f031c,0x30031c,0x30031b,0x31031a,0x31041a,0x320419,0x320418,0x330417,0x340416,0x340415,0x350415,0x350414,0x360413,0x360412,0x360512,0x370511,0x380510,0x38050f,0x39050e,0x39050d,0x39060d,0x3a060c,0x3a060b,0x3b060a,0x3b0609,0x3c0608,0x3c0607,0x3d0606,0x3d0605,0x3d0704,0x3e0704,0x3e0703,0x3e0702,0x3f0701,0x3f0700,0x400800,0xb000b400801,0xb000b400701,0x140013400802,0x1c001b400803,0x240022400804,0x430040410805,0x480043410806,0x4d0047410807,0x4e0048410907,0x53004c410908,0x580050410909,0x5e005441090a,0x64005841090b,0x69005b41090c,0x6f005e41090d,0x760065410a0e,0x7a006441090f,0x7c0068410a0f,0x82006c410a10,0x87006f410a11,0x8d0071410a12,0x930074410a13]
  | 42 => #[0x980076410a14,0xa0007e410b15,0xa60081410b16,0xac0083410b17,0xa4007d400b17,0xaa0080400b18,0xb00082400b19,0xb60084400b1a,0xbb0086400b1b,0xc10088400b1c,0xbd008a3f0c1c,0xc3008c3f0c1d,0xc9008f3f0c1e,0xcf00913f0c1f,0xc7008c3e0c1f,0xce008e3e0c20,0xd400903e0c21,0xd600953d0d22,0xd900903d0c23,0xdd00983d0d23,0xdc00963c0d24,0xe300983c0d25,0xe300963b0d26,0xe900983b0d27,0xf300a23b0e28,0xed009e3a0e28,0xf400a13a0e29,0xf4009f390e2a,0xfb00a2390e2b,0xf5009e380e2b,0xfc00a0380e2c,0xf6009d370e2c,0xfc009f370e2d,0x10800a9370f2e,0x10200a6360f2e,0x10900a8360f2f,0x10300a5350f2f,0x10a00a7350f30,0x10b00a7340f31,0x11200ae331032,0x10e00a5320f33,0x11400ad321033,0x11500ac311034,0x11700ac301035,0x11900ab2f1036,0x11e00b32f1136,0x11900b02e1136,0x12000b32e1137,0x11b00af2d1137,0x12300b22d1138,0x11d00af2c1138,0x12500b22c1139,0x12000af2b1139,0x12200af2a113a,0x12800b72a123a,0x12300b329123a,0x12a00b729123b,0x12500b328123b,0x12800b327123c,0x12800b826133c,0x12300b026123c,0x12300b425133c,0x12b00b825133d,0x12600b424133d]
  | 43 => #[0x12100b123133d,0x12900b523133e,0x12a00b922143e,0x12500b521143e,0x12000b220143e,0x12800b620143f,0x12300b21f143f,0x12300b61e153f,0x11e00b21d153f,0x11900ae1c153f,0x11300aa1b153f,0x11900b11b163f,0x11300ad1a163f,0x10e00a919163f,0x10400a319163e,0x10900aa19173e,0x10400a518173e,0xf9009f18173d,0xf900a117183d,0xee009a17183c,0xe2009217183b,0xd7008a17183a,0xdc009117193a,0xd00088171939,0xc4007f171938,0xb70076171937,0xb20073181936,0xb70079181a36,0xa9006f181a35,0x9a0063181a34,0x950060191a33,0x840053191a32,0x8500551a1b31,0x7200471a1b30,0x7f00521b1b30,0x6c00421b1b2f,0x66003e1c1b2e,0x4d002a1c1b2d,0x5f00391d1b2d,0x4500241d1b2c,0x4e002c1d1c2c,0x60003b1e1c2c,0x4600261e1c2b,0x3d00201f1c2a,0x1f1c29,0x340019201c29,0x201c28,0x211c27,0x221c26,0x221d26,0x231d25,0x231d24,0x241d24,0x241d23,0x251d22,0x251d21,0x261d21,0x271d20,0x271d1f,0x271e1f,0x281e1e,0x291e1d,0x291e1c,0x2a1e1c]
  | 44 => #[0x2a1e1b,0x2b1e1a,0x2b1e19,0x2c1e19,0x2c1e18,0x2d1f17,0x2e1f16,0x2e1f15,0x2f1f15,0x2f1f14,0x301f14,0x301f13,0x311f12,0x321f11,0x321f10,0x332010,0x33200f,0x34200e,0x34200d,0x35200d,0x35200c,0x36200c,0x36200b,0x37200a,0x382009,0x382008,0x392108,0x392107,0x3a2106,0x3a2105,0x3b2105,0x3b2104,0x3c2103,0x3d2102,0x3d2101,0x3e2101,0x3f2100,0x3f2200,0x402200,0xe000e402201,0x380038412201,0x390039412202,0x510050422203,0x550055422204,0x640063432204,0x680067432205,0x790077442206,0x7e007c442307,0x8d008a452308,0x9b0098462309,0xa0009c46230a,0xad00a947230b,0xb200ad47230c,0xb900b448230c,0xbe00b948230d,0xca00c449230e,0xd000c849230f,0xd000c949240f,0xdc00d34a2410,0xe100d84a2411,0xec00e14b2412,0xf100e64b2413,0xfc00ef4c2414,0x10200f44c2415]
  | 45 => #[0x10c00fd4d2416,0x11101014d2417,0x11c010b4e2518,0x121010d4e2419,0x122010f4e2519,0x12c01174f251a,0x132011b4f251b,0x13b012350251c,0x141012750251d,0x147012b50251e,0x14b012f51251e,0x150013251251f,0x1560136512520,0x15d013c512621,0x160013f522621,0x1660143522622,0x16c0146522623,0x172014a522624,0x17b0151532625,0x1810154532626,0x1870157532627,0x188015a532727,0x18e015d532728,0x1940161532729,0x1970163542729,0x19d016754272a,0x1a3016a54272b,0x1a9016d54272c,0x1af017054272d,0x1b7017654282e,0x1bd017954282f,0x1bb017554272f,0x1c3017c542830,0x1c9017e542831,0x1cf0181542832,0x1d20182532833,0x1d90184532834,0x1da0188532934,0x1e1018b532935,0x1e7018d532936,0x1e4018b522936,0x1eb018e522937,0x1f10190522938,0x1ee018f512938,0x1f70195512a39,0x1f50191512939,0x1fa0196502a3a,0x1fe01974f2a3b,0x20201974e2a3c,0x202019a4d2b3c,0x208019c4d2b3d,0x206019b4c2b3d,0x20c019d4c2b3e,0x20a019b4b2b3e,0x207019a4a2b3e,0x2050198492b3e,0x20b019b492b3f,0x20b019d482c3f,0x208019b472c3f,0x206019a462c3f,0x2030198452c3f,0x2000196442c3f,0x1fe0194432c3f,0x2000198432d3f]
  | 46 => #[0x1fd0196422d3f,0x1fa0194412d3f,0x1f80192402d3f,0x1f0018f402d3e,0x1ed018d3f2d3e,0x1ea018a3e2d3e,0x1e701883d2d3e,0x1e001843d2d3d,0x1e201883d2e3d,0x1de01853c2e3d,0x1db01823b2e3d,0x1d4017e3b2e3c,0x1d0017c3a2e3c,0x1c50175392e3b,0x1c20172382e3b,0x1ba016d382e3a,0x1bc0170382f3a,0x1b8016d372f3a,0x1b10169372f39,0x1ad0165362f39,0x1a50160362f38,0x1a1015d352f38,0x1990158352f37,0x1910153352f36,0x18d014f342f36,0x185014a342f35,0x1830149333035,0x17b0143333034,0x172013d333033,0x16e0139323033,0x1660133323032,0x1590129313031,0x1500123313030,0x147011c31302f,0x13f011531302e,0x13c011330312e,0x133010c30312d,0x131010a30302d,0x129010530312c,0x12000fd30312b,0x11700f630312a,0x10e00ee303129,0x10400e6303128,0xfa00de303127,0xf000d5303126,0xe600cd303125,0xdc00c4303124,0xde00c6303224,0xd300bc303223,0xc800b3303222,0xbd00a9303221,0xb1009f303220,0xba00a7313220,0xae009c31321f,0xa2009131321e,0x95008631321d,0x88007931321c,0x92008432321c,0x85007732321b,0x76006a32321a,0x78006b32331a,0x68005c323319,0x530049323218,0x65005b333318]
  | 47 => #[0x530049333317,0x3c0034333316,0x16000f333315,0x3b0033343315,0x14000e343314,0x343313,0x353312,0x353311,0x353310,0x363310,0x36330f,0x37330e,0x37330d,0x37340d,0x38340c,0x38330b,0x38340b,0x39340a,0x393409,0x3a3408,0x3a3407,0x3b3407,0x3b3406,0x3b3405,0x3c3405,0x3c3404,0x3d3403,0x3d3402,0x3e3401,0x3e3400,0x3f3400,0x3f3500,0x403500,0xf000f403401,0xf000f403501,0x3a003a413502,0x400040413503,0x520051423503,0x570057423504,0x6b006a433505,0x70006f433506,0x7b007a443506,0x810080443507,0x90008f453508,0x960094453509,0xa400a246350a,0xaa00a746350b,0xb200af47350b,0xb800b447350c,0xc500c048350d,0xca00c648350e,0xd100cc49350e,0xd700d249360f,0xdd00d84a360f,0xe300dd4a3610,0xee00e84b3611,0xf400ed4b3612,0xff00f74c3613,0x10a01014d3614,0x11001064d3615,0x115010b4e3615,0x11b01104e3616,0x12001154f3616,0x126011a4f3617]
  | 48 => #[0x1300123503618,0x1360128503619,0x140013151361a,0x144013552361a,0x14a013a52361b,0x154014253361c,0x15a014753361d,0x164014f54361e,0x164015054371e,0x16e015955371f,0x1780161563720,0x17e0165563721,0x187016d573722,0x1910175583723,0x19a017c593724,0x1a00181593725,0x1a901885a3726,0x1b3018f5b3727,0x1bc01965c3728,0x1c2019a5c3729,0x1c5019d5d3729,0x1cb01a15d372a,0x1ce01a45e372a,0x1d401a85e372b,0x1de01b05f382c,0x1e301b25f372d,0x1e701b660382d,0x1ed01ba60382e,0x1f601c061382f,0x1fc01c4613830,0x1ff01c6623830,0x20501c9623831,0x20e01cf633832,0x21701d4643833,0x21d01d8643834,0x22601dd653835,0x22c01e0653836,0x22f01e2663836,0x23501e5663837,0x23701e7663937,0x23f01ec673938,0x23e01e9673838,0x24601ef673939,0x24c01f267393a,0x24e01f368393a,0x25501f668393b,0x25b01f868393c,0x26201fb68393d,0x26801fd68393e,0x26a0200683a3e,0x2700203683a3f,0x26e0201673a3f,0x26c0200663a3f,0x26a01ff653a3f,0x26701fd643a3f,0x26101fb643a3e,0x25f01f9633a3e,0x25c01f8623a3e,0x25301f3613a3d,0x25101f2603a3d,0x25301f5603b3d,0x24a01f05f3b3c,0x24801ed5f3a3c,0x24701ee5e3b3c]
  | 49 => #[0x24001eb5e3b3b,0x23e01e95d3b3b,0x23501e45c3b3a,0x23201e25b3b3a,0x22c01df5b3b39,0x22901dd5a3b39,0x22201d95a3b38,0x22001d7593b38,0x21d01d5583b38,0x21601d1583b37,0x20d01cb573b36,0x20a01c9563b36,0x20401c5563b35,0x20101c2553b35,0x1fa01be553b34,0x1f701bc543b34,0x1f001b8543b33,0x1ee01b5533b33,0x1e701b1533b32,0x1e401ae523b32,0x1dd01aa523b31,0x1d301a3513b30,0x1d001a0503b30,0x1c9019b503b2f,0x1bf01944f3b2e,0x1b8018f4f3b2d,0x1b5018c4e3b2d,0x1ab01844d3b2c,0x1a4017f4d3b2b,0x1a1017c4c3b2b,0x19b01784c3c2a,0x19401734c3c29,0x190016e4b3b29,0x18601674a3c28,0x17f01624a3c27,0x17e01604a3b27,0x178015c4a3c26,0x1740159493c26,0x16d0153493c25,0x162014a483c24,0x1570140473c23,0x150013a473c22,0x1450130463c21,0x13e012a463c20,0x1320120453c1f,0x12b011a453c1e,0x1240114453c1d,0x11f010f443c1d,0x1180109443c1c,0x1100102443c1b,0x10400f7433c1a,0xfc00f0433c19,0xf500ea433c18,0xef00e4423c18,0xe700dd423c17,0xe000d6423c16,0xd800cf423c15,0xca00c2413c14,0xc200bb413c13,0xba00b3413c12,0xb200ac413c11,0xaa00a4413c10,0xa2009c403c10,0x990094403c0f]
  | 50 => #[0x90008c403c0e,0x880084403c0d,0x7f007c403c0c,0x760073403c0b,0x5e005c3f3c0a,0x5400523f3c09,0x4800473f3c08,0x3c003b3f3c07,0x2e002d3f3c06,0x1c001b3f3c05,0x3f3c04,0x3f3c03,0x60005e413c07,0x8a0088423c0b,0x92008f423c0c,0xaa00a5433c0e,0xb100ac433c0f,0xce00c7443c12,0xe200da453c14,0xea00e1453c15,0xf600ed463c16,0xfd00f3463c17,0x10900fe473c18,0x1100104473c19,0x117010a473c1a,0x1230115483c1b,0x12a011b483c1c,0x1350125493c1d,0x140012f4a3c1e,0x14701354a3c1f,0x152013e4b3c20,0x15901444b3c21,0x15d01474c3c21,0x164014d4c3c22,0x16e01564d3c23,0x178015f4e3c24,0x17f01644e3c25,0x18a016d4f3c26,0x1940175503c27,0x19a017a503c28,0x1a40182513c29,0x1a80185523c29,0x1ae018a523c2a,0x1b80192533c2b,0x1bf0197533c2c,0x1c2019a543c2c,0x1cc01a1553c2d,0x1d201a6553c2e,0x1d501a8563c2e,0x1dc01ad563c2f,0x1df01af573c2f,0x1e601b4573c30,0x1e801b6583c30,0x1ef01bb583c31,0x1f801c1593c32,0x1fb01c45a3c32,0x20201c85a3c33,0x20b01ce5b3c34,0x20e01d05c3c34,0x21401d45c3c35,0x21701d65d3c35,0x22001dc5e3c36,0x22701e05e3c37,0x22901e25f3c37]
  | 51 => #[0x23301e7603c38,0x23c01ed613c39,0x24501f2623c3a,0x24701f3633c3a,0x25001f8643c3b,0x25b01fe663c3c,0x2640203673c3d,0x26f0208693c3e,0x271020a6a3c3e,0x27c020f6c3c3f,0x24801f8693c38,0x21b01db643b33,0x1e701b95f3b2d,0x1bc01995b3b28,0x1b301925a3b27,0x1aa018a593b26,0x19a017e583b24,0x187016e563b22,0x1630150533b1e,0x1480139513a1b,0x13e0130503a1a,0x13401274f3a19,0x12301184e3a17,0x118010e4d3a16,0x10d01044c3a15,0xde00d9493a10,0xd200cd483a0f,0xb200ae463a0c,0x9d009b453a0a,0x400040413903,0x3d3905,0x3c3907,0x3a390b,0x39390e,0x30002c39390f,0x2d0028383910,0x2b0026383810,0x45003f383911,0x66005f373814,0x75006c373815,0x820079373816,0x8e0085373817,0x900086363818,0x9c0091363819,0xa8009b36381a,0xb300a636381b,0xbd00af36381c,0xc800b936381d,0xd200c236381e,0xdc00cb36381f,0xe500d3363820,0xef00dc363821,0xf800e4363822,0xf700e2363722,0x10200ec363823,0x10a00f2363724,0x11300fa363725,0x11c0101363726,0x1240109363727,0x12d0110363728,0x13b011c373729,0x143012337372a,0x14c012a37372b,0x154013037372c]
  | 52 => #[0x159013538372c,0x161013b38372d,0x169014138372e,0x16d014539372e,0x176014c39372f,0x17e0152393730,0x18001533a3630,0x18801593a3631,0x190015f3a3632,0x19c01683b3633,0x1a801713c3634,0x1af01763c3635,0x1b3017a3d3635,0x1bb017f3d3636,0x1be01823e3636,0x1c601873e3637,0x1d1018f3f3638,0x1dc0197403639,0x1da0194403539,0x1dd0196413539,0x1e5019b41353a,0x1e8019d42353a,0x1ef01a242353b,0x1f201a443353b,0x1f501a644353b,0x1fc01aa44353c,0x1ff01ac45353c,0x20901b346353d,0x20c01b547353d,0x20c01b448343d,0x21501ba48353e,0x21601b949343e,0x21901bb4a343e,0x21b01bd4b343e,0x22a01c64e343f,0x22c01c84f343f,0x23201c952333f,0x23401cb53333f,0x23001ca54333e,0x23201cb55333e,0x23101c855323e,0x22c01c955333d,0x22c01c756323d,0x22801c657323c,0x22401c558323b,0x21d01c258323a,0x22001c459323a,0x21801bd593139,0x21101bb593138,0x21401bd5a3138,0x20d01ba5a3137,0x20701b75a3136,0x20101b45a3135,0x1fa01b15a3134,0x1f901ae5a3034,0x1f401ad5a3133,0x1f201ab5a3033,0x1ec01a75a3032,0x1e601a45a3031,0x1e001a15a3030,0x1d9019e5a302f,0x1d3019a5a302e,0x1ca019459302d,0x1c4019159302c]
  | 53 => #[0x1be018d59302b,0x1bd018b592f2b,0x1b70187592f2a,0x1ae0181582f29,0x1a8017d582f28,0x1a20179582f27,0x1980172572f26,0x192016f572f25,0x1830163562f23,0x1820162562e23,0x1730156552e21,0x16d0152552e20,0x164014b542e1f,0x154013f532e1d,0x1350125512e19,0x1350124512d19,0x10b01004e2d14,0xfb00f24d2d12,0xd400ce4a2c0e,0x640064432b04,0x262721,0x340021262722,0x3d0028252723,0x5f0047242725,0x79005d232727,0x7f0062222728,0x7b005e222628,0x8c006d222629,0x92007121262a,0xa1007e21262b,0xa6008220262c,0xb4008e20262d,0xb900921f262e,0xb6008e1f252e,0xc300991f252f,0xc9009c1e2530,0xd500a71e2531,0xe100b01e2532,0xed00ba1e2533,0xea00b61e2433,0xf200bd1d2534,0xfa00c11d2435,0x10500ca1d2436,0x11000d21d2437,0x11a00d91d2438,0x12500e11d2439,0x12100dd1d2339,0x12b00e41d233a,0x13100e81e233a,0x13a00ef1e233b,0x14400f51e233c,0x14100f11e223c,0x14600f51f223c,0x14f00fb1f223d,0x15400ff20223d,0x15d010420223e,0x15e010321213e,0x162010722213e,0x16b010c22213f,0x16f010f23213f,0x174011324213f,0x179011426203f,0x17d011727203f,0x181011b28203f]
  | 54 => #[0x17d0115281f3f,0x1810118291f3f,0x17d01172a1f3e,0x182011a2b1f3e,0x186011d2c1f3e,0x18201182c1e3e,0x17e01172d1e3d,0x182011a2e1e3d,0x17f01192f1e3c,0x183011c301e3c,0x184011a311d3c,0x17c0116311d3b,0x1800119321d3b,0x17d0119331d3a,0x181011c341d3a,0x1790118341d39,0x17e011b351d39,0x1730113351c38,0x1770116361c38,0x1740115371c37,0x16d0112371c36,0x1710115381c36,0x16e0115391c35,0x1670112391c34,0x16901103a1b34,0x162010d3a1b33,0x16601103b1b33,0x15f010d3b1b32,0x16401103c1b32,0x15d010d3c1b31,0x16101103d1b31,0x15a010d3d1b30,0x15401093d1b2f,0x15601083e1a2f,0x14f01053e1a2e,0x15301083f1a2e,0x14d01053f1a2d,0x14601023f1a2c,0x14b0106401a2c,0x1440102401a2b,0x13e00ff401a2a,0x1420102411a2a,0x13900fb411929,0x13300f8411928,0x13100f8421927,0x12b00f5421926,0x12400f1421925,0x12900f5431925,0x12300f1431924,0x11c00ee431923,0x11a00ea431823,0x11400e7431822,0x10e00e3431821,0x11300e8441821,0x10d00e4441820,0x10700e044181f,0x10100dd44181e,0xfa00d944181d,0xf400d544181c,0xf300d244171c,0xed00cf44171b,0xe700cb44171a,0xe100c7441719,0xdb00c3441718]
  | 55 => #[0xd500bf441717,0xd300bc441617,0xcf00ba441716,0xc900b6441715,0xc800b4441615,0xc200b0441614,0xbc00ac441613,0xb600a7441612,0xb000a3441611,0xaa009f441610,0xa5009a44160f,0xa4009944150f,0x9e009544150e,0x7f007a43150a,0x7a0075431509,0x580056421405,0x3e1301,0x3d1303,0x3c1205,0x39120a,0x37110e,0x36110f,0x361110,0x351111,0x341112,0x331114,0x321015,0x321016,0x301018,0x2f101a,0x2e101b,0x2c0f1d,0x2b0f1f,0x2a0f20,0x290f21,0x290e21,0x280e22,0x270e23,0x260e24,0x250e25,0x240e26,0x240e27,0x230e28,0x230d28,0x220d29,0x210d2a,0x200d2b,0x1f0c2c,0x1e0d2d,0x1c0c2f,0x1b0c30,0x1a0c31,0x1a0b31,0x1a0b32,0x170b34,0x11043e,0x11043d,0x12033d,0x13033c,0x13023c,0x14033b,0x15023b,0x16023a,0x170239]
  | 56 => #[0x170139,0x180138,0x190137,0x1a0036,0x1b0136,0x1b0135,0x1c0035,0x1d0034,0x1e0033,0x1e0032,0x200031,0x210030,0x22002f,0x23002e,0x24002d,0x25002c,0x26002b,0x26002a,0x27002a,0x270029,0x280029,0x280028,0x290027,0x2a0026,0x2b0025,0x2c0024,0x2d0023,0x2d0022,0x2e0021,0x2f0020,0x30001f,0x30001e,0x31001d,0x32001c,0x32001b,0x33001a,0x340019,0x340018,0x350017,0x360016,0x370014,0x370013,0x380012,0x390011,0x390010,0x3a000f,0x3a000e,0x3b000c,0x3c000a,0x3d0008,0x3e0005,0x3f0102,0x220019400205,0x28001b400206,0x6b0039400411,0x700039400412,0x750039400413,0x7a0039400414,0x7f003a400415,0x84003a400416,0x8400453f0517,0x8900453f0518,0x8f00463f0519,0x9400463f051a]
  | 57 => #[0x9900463f051b,0x9500453e051c,0x9b00513e061c,0xa100513e061d,0xa700523e061e,0x9e004f3d061e,0xa300503d061f,0xa900513d0620,0xa6004f3c0621,0xac00503c0622,0xaa004e3b0623,0xb100593b0723,0xb7005a3b0724,0xbd005b3b0725,0xb500583a0725,0xbb005a3a0726,0xc1005b3a0727,0xba0058390727,0xc00059390728,0xc70064390828,0xc60062380829,0xbe0057380729,0xcc006438082a,0xc5006137082a,0xcc006237082b,0xc5005f36082b,0xcb006136082c,0xcb005f35082d,0xd9006c35092e,0xd2006934092e,0xd9006a34092f,0xd2006733092f,0xd90069330930,0xe0006b330931,0xd90068320931,0xe20071310a32,0xda0065300933,0xe20070300a33,0xe3006f2f0a34,0xdd006c2e0a34,0xe4006e2e0a35,0xe5006d2d0a36,0xed00772d0b36,0xee00772c0b37,0xe800732b0b37,0xf000762b0b38,0xe900722a0b38,0xf100752a0b39,0xeb0072290b39,0xec0071280b3a,0xf5007b280c3a,0xef0078270c3a,0xf7007b270c3b,0xf10077260c3b,0xf30077250c3c,0xf5007d240d3c,0xe60070230c3c,0xef007a230d3c,0xf7007d230d3d,0xf10079220d3d,0xeb0076210d3d,0xf40079210d3e,0xf6007f200e3e,0xf0007b1f0e3e]
  | 58 => #[0xf3007c1e0e3f,0xed00781d0e3f,0xe200741a0f3f,0xe4007919103f,0xdd007418103f,0xd2006e18103e,0xdb007718113e,0xd4007217113e,0xc8006b17113d,0xd1007417123d,0xc5006d17123c,0xbd006716123c,0xb0005f16123b,0xb9006716133b,0xac005f16133a,0xa3005616123a,0x9e0055161339,0x990053171338,0x930051171437,0x830045171436,0x7d0043181435,0x6a0035181434,0x59002b191532,0x3300121a1530,0x28000c1b152f,0x1c162d,0x3d1c03,0xe000e401c01,0xb000aa471e0c,0xc100ba481e0e,0xe300d84a1f12,0xee00e14b1f13,0xfe00ee4c1f15,0x11300fe4d1f18,0x11e01084e2019,0x123010b4e201a,0x13301174f201c,0x138011a4f201d,0x142012150201e,0x147012550201f,0x14d0128502020,0x1570131512121,0x15d0134512122,0x1620137512123,0x16c013e522124,0x1710141522125,0x1770143522126,0x17d0146522127,0x17e0149522227,0x184014c522228,0x18a014f522229,0x193015453222a,0x198015753222b,0x19e015953222c,0x1a4015c53222d,0x1a6016053232d,0x1ac016253232e,0x1b2016453232f,0x1ae016252232f,0x1b40165522330,0x1ba0167522331,0x1c00169522332,0x1c80170522433,0x1ce0172522434]
  | 59 => #[0x1cc0170512434,0x1d20172512435,0x1d80174512436,0x1db0174502437,0x1e3017b502538,0x1df01754f2438,0x1e101794f2538,0x1e7017c4f2539,0x1e4017a4e2539,0x1eb017c4e253a,0x1e8017a4d253a,0x1ee017c4d253b,0x1eb017b4c253b,0x1f401824c263c,0x1f201804b263c,0x1f801824b263d,0x1f501814a263d,0x1f9018149263e,0x1f9018448273e,0x1f6018347273e,0x1f8018245273f,0x1f5018044273f,0x1f2017e43273f,0x1ec017d40283f,0x1e9017b3f283f,0x1ec01803f293f,0x1e8017e3e293f,0x1de01783d293e,0x1db01763c293e,0x1d701733b293e,0x1cd016d3a293d,0x1cf01713a2a3d,0x1c9016b39293d,0x1cc016f392a3d,0x1c10168382a3c,0x1bd0165372a3c,0x1b60161372a3b,0x1b2015e362a3b,0x1a70157352a3a,0x1a9015a352b3a,0x1a10156352b39,0x19d0153342b39,0x195014e342b38,0x191014a332b38,0x1890145332b37,0x17d013d322b36,0x1710133312b35,0x1730136312c35,0x16b0131312c34,0x15e0127302c33,0x1550121302c32,0x14d011b302c31,0x13f01102f2c30,0x13701092f2c2f,0x12e01022f2c2e,0x12f01052f2d2e,0x12600fe2f2d2d,0x11d00f72f2d2c,0x11400ef2f2d2b,0x10e00ea2e2d2b,0x10500e22e2d2a,0x10b00e82f2d2a,0x10100e02f2d29,0xfb00da2e2d29]
  | 60 => #[0xf100d22e2d28,0xf700d82f2d28,0xed00d02f2d27,0xdd00c12e2d26,0xe500c92f2e26,0xdb00c02f2e25,0xd000b72f2e24,0xc500ae2f2e23,0xba00a42f2e22,0xae00992f2e21,0xa2008e2f2e20,0xab0097302e20,0x9f008c302e1f,0x920080302e1e,0x840074302e1d,0x860076302f1d,0x740066312f1b,0x630056312f1a,0x34002a322f17,0x332f15,0x343013,0x343012,0x353010,0x36300e,0x37300c,0x38300a,0x393008,0x3d3102,0x8a0089453207,0xb800b548320b,0xdc00d64a320f,0xf300ec4c3311,0x10e01044e3314,0x118010e4f3315,0x1230117503316,0x1330125513318,0x146013653331a,0x1820168583421,0x21501cf643633,0x22401d7653635,0x22c01dc663636,0x23301df663637,0x23b01e3673638,0x24101e6673639,0x24a01ea68363a,0x24c01ed68373a,0x25201ef68373b,0x25801f268373c,0x25f01f468373d,0x26501f668373e,0x26301f567373e,0x26901f767373f,0x26401f664383f,0x26201f563383f,0x25701f061383e,0x25901f361393e,0x25501ee60383e,0x24d01ed5f393d,0x24b01eb5e393d,0x24201e75d393c,0x23901e25c393b,0x23601e05b393b,0x22d01db5a393a,0x22401d6593939]
  | 61 => #[0x21b01d0583938,0x21801ce573938,0x21101ca573937,0x20f01c8563937,0x20801c4563936,0x20601c4553a36,0x1fc01bc543935,0x1fd01be543a35,0x1f301b7533a34,0x1ea01b1523a33,0x1e001aa513a32,0x1d601a3503a31,0x1cf019e503a30,0x1cc019b4f3a30,0x1c501974f3a2f,0x1c201944e3a2f,0x1bb018f4e3a2e,0x1b8018c4d3a2e,0x1b101874d3a2d,0x1ae01844c3a2d,0x1a7017f4c3a2c,0x19d01774b3a2b,0x19601724b3a2a,0x18b016a4a3a29,0x1880166493a29,0x1810161493a28,0x17a015b493a27,0x1760158483a27,0x16f0152483a26,0x1640149473a25,0x15d0144473a24,0x15a0141463b24,0x153013b463b23,0x14b0134463a22,0x14b0135463b22,0x140012b453b21,0x1390125453b20,0x1340121443b20,0x12d011b443b1f,0x1260114443b1e,0x11a010a433b1d,0x1120103433b1c,0x10b00fd433b1b,0x10500f8423b1b,0xfe00f1423b1a,0xf600ea423b19,0xe900de413b18,0xe100d7413b17,0xd900d0413b16,0xd100c9413b15,0xba00b3403b13,0xb200ac403b12,0xaa00a4403b11,0x8500813f3b0e,0x7c00783f3b0d,0x72006f3f3b0c,0x6800663f3b0b,0x5e005c3f3b0a,0x570056413c06,0x830080423c0a,0xa2009e433c0d,0xbf00ba443c10,0xc700c1443c11,0xd400ce453c12]
  | 62 => #[0xdb00d4453c13,0xe800e0463c14,0xef00e6463c15,0x10200f8473c17,0x10e0103483c18,0x1150109483c19,0x1210113493c1a,0x1280119493c1b,0x12e011f493c1c,0x13a01294a3c1d,0x14501334b3c1e,0x14b01384b3c1f,0x15601424c3c20,0x161014b4d3c21,0x16701514d3c22,0x16b01544e3c22,0x17201594e3c23,0x17c01624f3c24,0x186016b503c25,0x18d0170503c26,0x1900173513c26,0x1970178513c27,0x1a10180523c28,0x1ab0188533c29,0x1b50190543c2a,0x1bb0195543c2b,0x1c5019c553c2c,0x1cf01a4563c2d,0x1d801ab573c2e,0x1e201b2583c2f,0x1eb01b9593c30,0x1f401bf5a3c31,0x1fe01c65b3c32,0x20401ca5b3c33,0x20701cc5c3c33,0x21001d25d3c34,0x21a01d85e3c35,0x22301de5f3c36,0x22501e0603c36,0x22c01e4603c37,0x23501e9613c38,0x23701eb623c38,0x23e01ee623c39,0x24001f0633c39,0x24901f5643c3a,0x25201fa653c3b,0x25d0200673c3c,0x2660204683c3d,0x2680206693c3d,0x27e02106d3c3f,0x278020e6d3c3e,0x22a01e4653b35,0x21201d6633b32,0x20901d0623b31,0x20001ca613b30,0x1f701c3603b2f,0x1de01b25e3b2c,0x1d501ac5d3b2b,0x1cc01a55c3b2a,0x1c3019e5b3b29,0x1b901965a3b28,0x1a00183583b25,0x197017b573b24,0x18d0173563b23]
  | 63 => #[0x17d0166553b21,0x173015e543b20,0x1690155533b1f,0x15f014c523a1e,0x1590148523b1d,0x14f013f513b1c,0x13a012c4f3a1a,0x129011d4e3a18,0x10200fa4b3a14,0xf000e94a3a12,0xe500de493a11,0xc500c1473a0e,0x8e008c443a09,0x770076433a07,0x3e3903,0x3b3909,0x3b390a,0x3a390c,0x1400113a390d,0x460041393910,0x450040393810,0x570051383912,0x66005f383813,0x74006c383814,0x810078383815,0x8d0084383816,0x9a0090373818,0xa5009a373819,0xb000a437381a,0xbb00ae37381b,0xc500b737381c,0xcf00c037381d,0xd900c937381e,0xe300d137381f,0xec00da373820,0xf500e2373821,0xfe00ea373822,0xfd00e8373722,0x10800f1373823,0x10f00f8373724,0x11800ff373725,0x126010c383726,0x12f0113383727,0x137011a383728,0x1400121383729,0x14d012c39372a,0x155013239372b,0x15d013939372c,0x162013d3a372c,0x16a01433a372d,0x17201493a372e,0x176014d3b372e,0x17e01533b372f,0x18601593b3730,0x188015b3c3630,0x19001603c3631,0x19801663c3632,0x19c016a3d3632,0x1a4016f3d3633,0x1af01783e3634,0x1b7017d3e3635,0x1ba01803f3635,0x1c201853f3636,0x1c50188403636]
  | 64 => #[0x1cd018d403637,0x1d00190413637,0x1d70194413638,0x1da0197423638,0x1e2019b423639,0x1e5019e433639,0x1e3019b433539,0x1ed01a244353a,0x1f701a845353b,0x1fa01ab46353b,0x20201af46353c,0x20401b147353c,0x20e01b748353d,0x21101b949353d,0x21301bb4a353d,0x21201b84a343d,0x21b01be4a353e,0x21d01c04b353e,0x21e01bf4c343e,0x22001c14d343e,0x22f01c950343f,0x23101cb51343f,0x23401cd52343f,0x23701cd54333f,0x23901ce55333f,0x23501cd56333e,0x23701cf57333e,0x23501cb57323e,0x23301ce58333d,0x23101ca58323d,0x23401cc59323d,0x22d01c959323c,0x22901c85a323b,0x22201c55a323a,0x22501c75b323a,0x21d01c15b3139,0x21601be5b3138,0x21001bc5b3137,0x21301bd5c3137,0x20c01bb5c3136,0x20601b85c3135,0x20001b55c3134,0x1fe01b25c3034,0x1f901b25c3133,0x1f801af5c3033,0x1f201ac5c3032,0x1ef01aa5b3032,0x1e901a65b3031,0x1e201a35b3030,0x1dc01a05b302f,0x1d6019d5b302e,0x1d001995b302d,0x1cd01975a302d,0x1c701935a302c,0x1c101905a302b,0x1c0018d5a2f2b,0x1ba018a5a2f2a,0x1b10184592f29,0x1ab0180592f28,0x19c0175582f26,0x1960172582f25,0x18c016b572f24,0x17c015e562e22,0x177015a562e21]
  | 65 => #[0x15e0146542e1e,0x14f013a532e1c,0x13f012e522e1a,0x12f0120512d18,0x1250117502d17,0xc300bf492c0c,0x850083452c06,0x2d2818,0x29281e,0x28281f,0x28271f,0x310020272821,0x580041252724,0x6e0055252725,0x730059242726,0x8a006d232728,0x870069232628,0x9c007b22262a,0xaf008b21262c,0xbd009621262d,0xc2009920262e,0xbe009620252e,0xcb00a020252f,0xd700aa202530,0xdc00ad1f2531,0xe800b71f2532,0xf300bf1f2533,0xf000bc1f2433,0xff00c81f2534,0x10600cc1f2435,0x11100d41f2436,0x11b00dc1f2437,0x12500e31f2438,0x12f00ea1f2439,0x12c00e61f2339,0x13600ed1f233a,0x14400f720233b,0x14e00fd20233c,0x14a00f920223c,0x14f00fd21223c,0x158010321223d,0x15d010622223d,0x166010c22223e,0x16a010f23223e,0x167010a23213e,0x16b010e24213e,0x178011625213f,0x17c011926213f,0x185011e29203f,0x18901212a203f,0x185011b2a1f3f,0x189011e2b1f3f,0x18d01212c1f3f,0x18a01202d1f3e,0x18d01232e1f3e,0x18e01202f1e3e,0x186011d2f1e3d,0x18a0120301e3d,0x18e0123311e3d,0x187011f311e3c,0x18b0122321e3c,0x18f0125331e3c,0x18b011f331d3c,0x184011c331d3b]
  | 66 => #[0x188011f341d3b,0x18c0121351d3b,0x185011e351d3a,0x1890121361d3a,0x1850121371d39,0x17f011b381c38,0x17c011b391c37,0x179011b3a1c36,0x17d011e3b1c36,0x177011b3b1c35,0x174011b3c1c34,0x17101153c1b34,0x16f01163d1b33,0x16801133d1b32,0x16c01163e1b32,0x16501133e1b31,0x16a01163f1b31,0x16301133f1b30,0x15c01103f1b2f,0x15e010e401a2f,0x158010b401a2e,0x155010b411a2d,0x14f0109411a2c,0x14c0109421a2b,0x1460106421a2a,0x1420101431929,0x13c00fe431928,0x13500fb431927,0x13300fc441926,0x12d00f8441925,0x12700f5441924,0x12100f2441923,0x11f00ee441823,0x11900eb441822,0x11e00ef451822,0x11800ec451821,0x11200e8451820,0x10c00e545181f,0x10600e145181e,0x10000de45181d,0xfa00da45181c,0xf800d745171c,0xf200d445171b,0xec00d045171a,0xe600cc451719,0xe100c8451718,0xdb00c4451717,0xda00c2451617,0xd500c0451716,0xcf00bc451715,0xce00ba451615,0xc800b6451614,0xc300b2451613,0xbd00ae451612,0xb700aa451611,0xb200a6451610,0x99009044150d,0x93008c44150c,0x740071431508,0x3c1304,0x3b1307,0x3a1208,0x38120c,0x37110d]
  | 67 => #[0x331113,0x321115,0x311016,0x301017,0x2f1018,0x2f1019,0x2e101a,0x2e0f1a,0x2d101b,0x2d101c,0x2c0f1c,0x2b0f1e,0x2a0f1f,0x290f20,0x280f21,0x280e21,0x260e23,0x240e25,0x230e27,0x220d28,0x210d29,0x200d2a,0x1f0d2b,0x1f0d2c,0x1d0c2e,0x1b0c2f,0x190b32,0x180b33,0x12043e,0x12043d,0x13033d,0x14033c,0x14023c,0x15033b,0x16023b,0x17023a,0x180239,0x180139,0x190138,0x1a0137,0x1b0137,0x1b0036,0x1c0136,0x1c0135,0x1d0035,0x1e0034,0x1f0033,0x200032,0x210031,0x220030,0x23002f,0x24002e,0x25002d,0x26002c,0x27002b,0x28002a,0x290029,0x290028,0x2a0028,0x2a0027,0x2b0026,0x2c0025,0x2d0024,0x2e0023]
  | 68 => #[0x2e0022,0x2f0021,0x300020,0x31001f,0x31001e,0x32001d,0x33001c,0x33001b,0x34001a,0x350018,0x360017,0x370015,0x380013,0x3a0010,0x3b000d,0x3c000b,0x3e0006,0x3f0002,0x2d001c400207,0x360026400308,0x3c0028400309,0x3d001d40020a,0x41002940030a,0x47002a40030b,0x4c002a40030c,0x51002b40030d,0x56002b40030e,0x5c002b40030f,0x60003840040f,0x660038400410,0x6800363f0413,0x6e00373f0414,0x7300373f0415,0x7800383f0416,0x7e00383f0417,0x7900403e0517,0x7e00423e0518,0x8400433e0519,0x8a00433e051a,0x8500413d051b,0x8b00423d051c,0x92004d3d061c,0x98004e3d061d,0x94004b3c061e,0x9a004d3c061f,0x97004a3b0620,0x9e004b3b0621,0xa4004d3b0622,0x9b00493a0622,0xa1004a3a0623,0xa900563a0723,0xa70053390724,0xad0055390725,0xab0053380726,0xb20054380727,0xaa0051370727,0xb00053370728,0xb8005d370828,0xb7005b360829,0xaf0051360729,0xbe005d36082a,0xb6005a35082a,0xbd005c35082b,0xbd005a34082c]
  | 69 => #[0xbc005833082d,0xcb006533092e,0xc4006132092e,0xcb006432092f,0xc4006031092f,0xcc0062310930,0xcc0061300931,0xd5006a2f0a32,0xcc005f2e0933,0xd500692e0a33,0xd600682d0a34,0xcf00642c0a34,0xd700672c0a35,0xd000632b0a35,0xd800662b0a36,0xe100702b0b36,0xda006d2a0b36,0xe200702a0b37,0xdb006c290b37,0xe3006f290b38,0xdd006b280b38,0xe5006e280b39,0xde006b270b39,0xd80067260b39,0xe0006a260b3a,0xe90074260c3a,0xe20070250c3a,0xe40070240c3b,0xde006c230c3b,0xe90076220d3c,0xd90068210c3c,0xe20072210d3c,0xe50072200d3d,0xde006e1f0d3d,0xe700721f0d3e,0xea00771e0e3e,0xe300731d0e3e,0xe600741c0e3f,0xe0006f1b0e3f,0xdb0070190f3f,0xd4006b180f3f,0xd6006f17103f,0xcf006a16103f,0xc3006416103e,0xcc006d16113e,0xb8006015113d,0xc1006915123d,0xb5006115123c,0xa8005815123b,0xb0006115133b,0xa3005815133a,0x99004f15123a,0x94004e151339,0x8f004b161338,0x880048161437,0x76003c161436,0x700038171435,0x540025181433,0x60002f181533,0x3d0017191531,0x3b1b05,0x3c1c04,0x6c006b431d06,0x90008d451d09]
  | 70 => #[0xc700be481e0f,0xd200c9491e10,0xd800cd491e11,0xf300e54b1f14,0x10300f24c1f16,0x10900f64c1f17,0x11801024d1f19,0x11901034d2019,0x129010f4e201b,0x12e01134e201c,0x13d011e4f201e,0x14301214f201f,0x14901254f2020,0x153012e502121,0x1590131502122,0x15f0134502123,0x1640137502124,0x16e013e512125,0x1730141512126,0x1790143512127,0x17b0147512227,0x1800149512228,0x186014c512229,0x18c014f51222a,0x192015251222b,0x198015551222c,0x19e015751222d,0x19f015b51232d,0x1a5015d51232e,0x1ab016051232f,0x1b10162512330,0x1ae0160502330,0x1b40163502331,0x1ba0165502332,0x1c2016c502433,0x1c6016c4f2434,0x1cc016e4f2435,0x1d201714f2436,0x1d501714e2437,0x1de01784e2538,0x1db01764d2538,0x1d901714d2438,0x1e101784d2539,0x1df01764c2539,0x1e501794c253a,0x1e201774b253a,0x1e901794b253b,0x1e601774a253b,0x1ef017e4a263c,0x1ec017d49263c,0x1f0017d48263d,0x1ed017c47263d,0x1f1017c46263e,0x1f4018146273e,0x1f1017f45273e,0x1ee017e44273e,0x1ef017d42273f,0x1ed017b41273f,0x1e601793e283f,0x1e301773d283f,0x1e001753c283f,0x1e201793c293f,0x1df01773b293f,0x1d401713a293e]
  | 71 => #[0x1d1016e39293e,0x1cd016c38293e,0x1c6016838293d,0x1c50169372a3d,0x1c3016537293d,0x1c10167362a3d,0x1b60160352a3c,0x1ab0158342a3b,0x1a70155332a3b,0x19f0151332a3a,0x1a10154332b3a,0x19e0151322b3a,0x196014c322b39,0x1920149312b39,0x18a0144312b38,0x17d013b302b37,0x1750135302b36,0x17101322f2b36,0x168012c2f2b35,0x16b012f2f2c35,0x16201292f2c34,0x15e01252e2c34,0x155011f2e2c33,0x14c01182e2c32,0x14301122e2c31,0x13f010e2d2c31,0x13601072d2c30,0x12c01002d2c2f,0x12300f92d2c2e,0x12500fb2d2d2e,0x11c00f42d2d2d,0x11200ec2d2d2c,0x10900e42d2d2b,0xff00dc2d2d2a,0xf500d42d2d29,0xeb00cc2d2d28,0xe000c32d2d27,0xd500ba2d2d26,0xd700bc2d2e26,0xcc00b22d2e25,0xc100a92d2e24,0xc900b02e2e24,0xbd00a62e2e23,0xb1009c2e2e22,0xa500912e2e21,0x9800852e2e20,0x9500832f2e1f,0x8700762f2e1e,0x7800682f2e1d,0x7a006a2f2f1d,0x770068302f1c,0x660058302f1b,0x530046302f1a,0x500044312f19,0x37002c312f18,0x312f17,0x322f16,0x322f15,0x332f14,0x332f13,0x333013,0x343011,0x35300f,0x36300d]
  | 72 => #[0x37300b,0xac00a947320a,0xca00c649320d,0xd600d14a320e,0xe200dc4b330f,0xf200eb4c3211,0x10801004e3313,0x13d012e523319,0x150013f54331b,0x160014c55341d,0x18c0170593422,0x1a401825b3425,0x1f301ba61352f,0x20b01c8633532,0x21b01d2643634,0x23901e1663638,0x24801e867363a,0x24901eb67373a,0x25001ee67373b,0x25601f067373c,0x25c01f267373d,0x26101f366373e,0x26701f566373f,0x26001f462383f,0x25e01f261383f,0x25401f05f393e,0x25001eb5e383e,0x24901ea5d393d,0x24001e55c393c,0x23d01e35b393c,0x23401de5a393b,0x23201dc59393b,0x22b01d959393a,0x22801d758393a,0x22601d557393a,0x21f01d2573939,0x21501cc563938,0x21301ca553938,0x20901c4543937,0x20301c0543936,0x20101c0533a36,0x1f601b7523935,0x1f801b9523a35,0x1ee01b3513a34,0x1e401ac503a33,0x1da01a54f3a32,0x1d0019e4e3a31,0x1c901994e3a30,0x1c601964d3a30,0x1bf01914d3a2f,0x1bc018e4c3a2f,0x1b501894c3a2e,0x1ab01824b3a2d,0x1a001794a3a2c,0x1960171493a2b,0x18f016c493a2a,0x1840163483a29,0x17a015a473a28,0x1720155473a27,0x16b014f473a26,0x167014b463a26,0x1600146463a25,0x155013c453a24,0x156013d453b24]
  | 73 => #[0x14f0137453b23,0x142012c443a22,0x143012d443b22,0x13c0127443b21,0x1380123433b21,0x130011d433b20,0x1290116433b1f,0x11c010b423b1e,0x1150105423b1d,0x10d00fe423b1c,0x10000f3413b1b,0xf900ec413b1a,0xf100e5413b19,0xe300d8403b18,0xdb00d1403b17,0xd300ca403b16,0xcb00c2403b15,0xc300bb403b14,0xb200ab3f3b13,0xa900a33f3b12,0xa1009b3f3b11,0x9800923f3b10,0x8f008a3f3b0f,0x1b5018f523c2b,0x2690202673b3e,0x26b0204683b3e,0x26d0205693b3e,0x278020a6b3b3f,0x27202086b3b3e,0x26b02056b3b3d,0x25c01ff6a3b3b,0x21701d7633a33,0x20e01d1623a32,0x20501cb613a31,0x1fc01c5603a30,0x1ed01bb5f3a2e,0x1e301b55e3a2d,0x1da01ae5d3a2c,0x1d401aa5d3a2b,0x1d001a65c392b,0x1cb01a35c3a2a,0x1c1019b5b3929,0x1b701945a3928,0x1ae018c593927,0x1a50185583926,0x19e0180583925,0x1950179573924,0x18b0171563923,0x1820169553922,0x17c0164553921,0x172015c543920,0x168015353391f,0x15e014b52391e,0x158014652391d,0x14e013d51391c,0x144013450391b,0x139012b4f391a,0x13301264f3919,0x12e01214e3819,0x129011c4e3918,0x11e01134d3917,0x117010d4d3816,0x10c01034c3815,0x10100f84b3814]
  | 74 => #[0xf600ee4a3813,0xf000e84a3812,0xe400dd493811,0xc500c047380e,0xb100ae46380c,0xa300a045380b,0x9d009a45380a,0x8e008c443809,0x770076433807,0x3c3706,0x3c3707,0x3b3708,0x3a370a,0x3a370b,0x3a360b,0x39360d,0x39360e,0x38360f,0x270022383610,0x41003b383611,0x40003a373612,0x53004d373613,0x64005c373614,0x73006a373615,0x800077373616,0x810077363617,0x8e0083363618,0x9a008e363619,0xa6009936361a,0xaf00a236351b,0xba00ac36351c,0xc400b536351d,0xcf00be36351e,0xd800c736351f,0xd100c035351f,0xe200cf363520,0xec00d7363521,0xef00d9353522,0xf500df363522,0xfe00e7363523,0x10700ef363524,0x11000f7363525,0x11900fe363526,0x11800fd363426,0x1220106363527,0x12b010d363528,0x129010b363428,0x1370117373429,0x13f011e37342a,0x148012437342b,0x150012b37342c,0x155012f38342c,0x15d013538342d,0x165013c38342e,0x169014039342e,0x171014639342f,0x179014c393430,0x1780149393330,0x18501553a3431,0x18c01583a3332,0x19701613b3333,0x1a3016a3c3334,0x1ab016f3c3335,0x1ae01723d3335]
  | 75 => #[0x1b601773d3336,0x1ba017b3e3336,0x1c1017f3e3337,0x1c501823f3337,0x1cc01873f3338,0x1ca01843f3238,0x1d7018e403339,0x1d5018c403239,0x1d8018e413239,0x1e0019241323a,0x1e3019542323a,0x1ea019942323b,0x1ed019b43323b,0x1ef019d44323b,0x1f701a144323c,0x1fa01a345323c,0x20101a745323d,0x20301a946323d,0x20201a646313d,0x20401a847313d,0x20701aa48313d,0x20e01ad48313e,0x21101af49313e,0x21301b14a313e,0x21601b34b313e,0x21d01b64b313f,0x21f01b84c313f,0x22201b94d313f,0x22201b74e303f,0x22501b94f303f,0x22701bb50303f,0x22a01bc51303f,0x22c01be52303f,0x22d01bc532f3f,0x22601b9532f3e,0x22901bb542f3e,0x22b01bc552f3e,0x22401ba552f3d,0x22701bb562f3d,0x22001b9562f3c,0x22101b7572e3c,0x21b01b4572e3b,0x21d01b6582e3b,0x21701b4582e3a,0x21301b3592e39,0x20c01b0592e38,0x20b01ad592d38,0x20401aa592d37,0x20701ac5a2d37,0x20101a95a2d36,0x1fa01a75a2d35,0x1f401a45a2d34,0x1ee01a15a2d33,0x1e6019b5a2c32,0x1e001995a2c31,0x1da01965a2c30,0x1d10191592c2f,0x1cb018d592c2e,0x1c5018a592c2d,0x1bf0187592c2c,0x1b90184592c2b,0x1b80181592b2b,0x1b5017f582b2b,0x1af017c582b2a]
  | 76 => #[0x1a90178582b29,0x1a30175582b28,0x19a016e572b27,0x194016b572b26,0x18b0164562b25,0x1850161562b24,0x17c015a552b23,0x17b0158552a23,0x1750154552a22,0x16f0150552a21,0x16c014d542a21,0x1660149542a20,0x1600145542a1f,0x157013e532a1e,0x151013a532a1d,0x1480132522a1c,0x141012c52291b,0x13e012a512a1b,0x1380125512a1a,0x1280118502918,0x11e010f4f2917,0x119010b4f2916,0x10f01024e2915,0xff00f44d2913,0xee00e54c2811,0xe300db4b2810,0xb600b248280b,0x890087452707,0x45002d242225,0x4c0033232226,0x530038222227,0x5a003e212228,0x540038212128,0x6b004b212129,0x71005020212a,0x83005f20212b,0x93006d20212c,0x8900631f212c,0x9900711f212d,0xa7007d1f212e,0xa300791f202e,0xa8007c1e202f,0xb600871e2030,0xc300921e2031,0xbb008a1d2031,0xc800951d2032,0xd4009e1d2033,0xd0009a1d1f33,0xdc00a31d1f34,0xe800ab1d1f35,0xf300b41d1f36,0xfe00bc1d1f37,0x10500be1d1e38,0x10f00c51d1e39,0x11900cc1d1e3a,0x12300d31d1e3b,0x12400d21e1d3b,0x12e00d81e1d3c,0x13700de1e1d3d,0x13c00e21f1d3d,0x13d00e0201c3d,0x14600e5201c3e,0x14b00e9211c3e,0x15800f1221c3f]
  | 77 => #[0x15900ef231b3f,0x15d00f2241b3f,0x16200f6251b3f,0x16600f9261b3f,0x16200f3261a3f,0x16600f6271a3f,0x16b00f9281a3f,0x16f00fc291a3f,0x16b00fb2a1a3e,0x16700f52a193e,0x16b00f82b193e,0x17000fb2c193e,0x16c00fa2d193d,0x17000fd2e193d,0x16d00fd2f193c,0x16900f62f183c,0x16d00f930183c,0x17200fc31183c,0x16a00f931183b,0x16f00fc32183b,0x16c00fb33183a,0x16c00f734173a,0x16500f5341739,0x16900f8351739,0x16200f5351738,0x16700f8361738,0x16000f5361737,0x16000f1371637,0x16400f8371737,0x16100f8381736,0x15e00f2381636,0x15c00f2391635,0x15500f0391634,0x15900f23a1634,0x15300f03a1633,0x15700f33b1633,0x15400ec3b1533,0x14d00ea3b1532,0x15200ed3c1532,0x14b00eb3c1531,0x15000ed3d1531,0x14900eb3d1530,0x14300e93d152f,0x14800ec3e152f,0x14100ea3e152e,0x13d00e43f142d,0x13600e23f142c,0x13500e340142b,0x12f00e140142a,0x12d00e1411429,0x12700df411428,0x12300da421327,0x11d00d8421326,0x11700d6421325,0x11c00d9431325,0x11600d7431324,0x11000d4431323,0x10e00cf431223,0x10a00d2431322,0x10200ca431221,0x10700ce441221,0x10100cc441220,0xfb00c944121f,0xf600c744121e]
  | 78 => #[0xf000c444121d,0xea00c144121c,0xe800bd44111c,0xe300ba44111b,0xdd00b844111a,0xd800b5441119,0xd200b2441118,0xcc00af441117,0xc700ac441116,0xc100a8441115,0xba00a2441014,0xb5009f441013,0xaf009c441012,0xaa0098441011,0xa50095441010,0x9f009144100f,0x9e008f440f0f,0x9a008e44100e,0x91008543100e,0x8b0080430f0d,0x86007c430f0c,0x810078430f0b,0x7b0074430f0a,0x60005d420f07,0x60005c420e07,0x5b0058420e06,0x560054420e05,0x3e0d01,0x3d0d03,0x3c0d04,0x3c0c05,0x3b0d07,0x3a0c08,0x390c0a,0x380c0c,0x370c0d,0x370b0d,0x370b0e,0x360b0f,0x350b10,0x350b11,0x340b11,0x340b12,0x330b12,0x330b13,0x330b14,0x320b15,0x320a15,0x310a16,0x300a17,0x2f0a18,0x2f0a19,0x2e0a1a,0x2e091a,0x2d0a1b,0x2d0a1c,0x2c091c,0x2b091d,0x2b091e,0x2a091f,0x290920,0x280921,0x280821,0x270822]
  | 79 => #[0x270823,0x260823,0x260824,0x250824,0x250825,0x240825,0x240726,0x230826,0x230827,0x220728,0x210729,0x20072a,0x1f072b,0x1e072c,0x1e062c,0x1d062d,0x1c062e,0x1b062f,0x1a0630,0x1a0631,0x190631,0x190531,0x190532,0x180533,0x14003b,0x15003a,0x160039,0x170039,0x170038,0x180037,0x190037,0x1b0035,0x25012b,0x26012b,0x26012a,0x270129,0x280128,0x290127,0x290126,0x2a0126,0x2a0225,0x2b0225,0x2b0224,0x2c0224,0x2c0223,0x2d0222,0x2d0221,0x2e0221,0x2e0320,0x2f0320,0x2f021f,0x30031f,0x30031e,0x31031d,0x31031c,0x32031c,0x32031b,0x33031a,0x33041a,0x340419,0x340418,0x340417,0x350417,0x360416]
  | 80 => #[0x360415,0x370414,0x370413,0x370412,0x380512,0x380511,0x390511,0x390510,0x39050f,0x3a050f,0x3a050e,0x3a050d,0x3a060d,0x3b060c,0x3b060b,0x3c060a,0x3c0609,0x3d0608,0x3d0607,0x3e0605,0x3f0702,0x2b0028400805,0x32002e400806,0x390034400807,0x3b0036400907,0x42003b400908,0x480041400909,0x4f004640090a,0x56004a40090b,0x5c004f40090c,0x62005340090d,0x6b005b400a0e,0x6f005b40090f,0x71005f400a0f,0x770063400a10,0x7d0066400a11,0x83006a400a12,0x7800603f0a12,0x7e00643f0a13,0x8500673f0a14,0x8e00703f0b15,0x9400733f0b16,0x9b00763f0b17,0x91006e3e0b17,0x9800723e0b18,0x9e00753e0b19,0xa500783e0b1a,0x9c00713d0b1a,0xa200753d0b1b,0xa900783d0b1c,0xac007e3d0c1c,0xb300813d0c1d,0xb1007e3c0c1e,0xb800823c0c1f,0xb7007f3b0c20,0xbe00823b0c21,0xc8008c3b0d22,0xc100863a0d22,0xc400823a0c23,0xc8008a3a0d23,0xc70088390d24,0xce008b390d25,0xc70086380d25,0xce0089380d26]
  | 81 => #[0xd5008c380d27,0xce0087370d27,0xda0092370e28,0xda0090360e29,0xe20093360e2a,0xdb008f350e2a,0xe20092350e2b,0xe30091340e2c,0xea0094340e2d,0xe40090330e2d,0xf0009a330f2e,0xea0096320f2e,0xf20099320f2f,0xeb0095310f2f,0xf30099310f30,0xf40098300f31,0xee00942f0f31,0xfb009f2f1032,0xf800972e0f33,0xfd009e2e1033,0xf7009a2d1033,0xff009e2d1034,0xf9009a2c1034,0x101009d2c1035,0x103009d2b1036,0x10300a12a1136,0x10b00a52a1137,0x10500a1291137,0x10800a1281138,0x10a00a1271139,0x10d00a126113a,0x10d00a525123a,0x11000a524123b,0x10a00a123123b,0x11300a523123c,0x10d00a122123c,0x11300a922133c,0x108009d21123c,0x10e00a521133c,0x11100a620133d,0x10b00a21f133d,0x11400a61f133e,0x10f00a21e133e,0x11500aa1e143e,0x10f00a61d143e,0x10900a21c143e,0x11300a71c143f,0x10d00a31b143f,0x10d00a61a153f,0x10800a119153f,0x102009d18153f,0x10200a017163f,0xfc009b16163f,0xf1009516163e,0xf7009c16173e,0xeb008f15163e,0xf1009715173e,0xe6008f15173d,0xe5009114183d,0xd9008914183c,0xe0008f15183c,0xd4008615183b,0xcd008014183b,0xc8007e15183a]
  | 82 => #[0xc6007e14193a,0xce008415193a,0xc1007b151939,0xb30071151938,0xa50066151937,0xae006e161937,0x9f0063161936,0xa6006a161a36,0x96005e161a35,0xa00066171a35,0x90005a171a34,0x8a0056181a33,0x79004b191b31,0x6d006c432206,0x92008f452309,0xc400bd48230e,0xc900c248230f,0xca00c248240f,0xd500cd492410,0xdb00d2492411,0xe600dc4a2412,0xf700ea4b2414,0xfc00ef4b2415,0x10700f84c2416,0x10d00fc4c2417,0x11301024c2518,0x11801064d2518,0x11d01094d2419,0x11d010a4d2519,0x123010f4d251a,0x12d01174e251b,0x133011b4e251c,0x139011f4e251d,0x13d01234f251d,0x14301274f251e,0x148012b4f251f,0x14e012f4f2520,0x15501354f2621,0x1590138502621,0x15f013c502622,0x1650140502623,0x16a0144502624,0x1700147502625,0x17a014e512626,0x1800151512627,0x1810154512727,0x1870157512728,0x18d015b512729,0x193015e51272a,0x199016251272b,0x19f016551272c,0x1a6016851272d,0x1ad016e51282e,0x1b4017251282f,0x1b2016e51272f,0x1b0016f50282f,0x1b70172502830,0x1ba0175512830,0x1bd0175502831,0x1c30178502832,0x1ca017b502833,0x1d0017e502834,0x1cd017c4f2834,0x1cf01804f2934]
  | 83 => #[0x1d501834f2935,0x1d901834e2936,0x1df01864e2937,0x1e301874d2938,0x1ec018e4d2a39,0x1e9018c4c2a39,0x1e701884c2939,0x1f0018f4c2a3a,0x1ed018d4b2a3a,0x1f4018f4b2a3b,0x1f1018e4a2a3b,0x1f5018e492a3c,0x1f40191482b3c,0x1fb0193482b3d,0x1f80192472b3d,0x1ff0194472b3e,0x1fd0193462b3e,0x1fa0191452b3e,0x1f7018f442b3e,0x1fe0192442b3f,0x1fb0192422c3f,0x1f80190412c3f,0x1f6018e402c3f,0x1f2018c3f2c3f,0x1ef018a3e2c3f,0x1ee018b3d2d3f,0x1eb01893c2d3f,0x1e801873b2d3f,0x1e001833b2d3e,0x1dd01803a2d3e,0x1da017e392d3e,0x1d7017b382d3e,0x1cf0177382d3d,0x1ce0178372e3d,0x1ca0175362e3d,0x1c20171362e3c,0x1bf016e352e3c,0x1b30166342e3b,0x1b00163332e3b,0x1a8015e332e3a,0x1a6015e322f3a,0x19e0159322f39,0x19a0155312f39,0x1920150312f38,0x18e014d302f38,0x1860147302f37,0x17d0141302f36,0x179013d2f2f36,0x17101372f2f35,0x172013a2f3035,0x16a01342f3034,0x15d012a2e3033,0x15401232e3032,0x14b011c2e3031,0x13d01112d3030,0x134010a2d302f,0x12b01022d302e,0x12c01052d312e,0x12300fd2d312d,0x12100fb2d302d,0x11900f52d312c,0x11000ed2d312b,0x10600e52d312a,0xfc00dd2d3129]
  | 84 => #[0xf200d42d3128,0xe700cb2d3127,0xdd00c22d3126,0xd200b92d3125,0xc600af2d3124,0xc800b12d3224,0xbc00a62d3223,0xc400ae2e3223,0xb800a42e3222,0xac00992e3221,0x9f008d2e3220,0x9200802e321f,0x9c008a2f321f,0x8e007e2f321e,0x7f00702f321d,0x6f00612f321c,0x7c006e30321c,0x6c005f30321b,0x59004d30321a,0x5b004f30331a,0x58004d313319,0x3f0035313218,0x420038313318,0x1f0016313317,0x3f0035323317,0x1a0012323316,0x323315,0x333314,0x333313,0x343312,0x343311,0x343310,0x35330f,0x36330e,0x36330d,0x37340c,0x37330b,0x38340a,0x393408,0x3c3403,0x8b0089453507,0x9f009d463509,0xbf00bb48350c,0xe900e24b3610,0xfa00f24c3612,0x10500fc4d3613,0x12a011e503617,0x13a012c513619,0x14e013d53361b,0x15e014b54361d,0x168015455371e,0x172015c56371f,0x1810169573721,0x18b0170583722,0x1940178593723,0x1a301845a3725,0x1ac018b5b3726,0x1e401b45f382d,0x21501d2633833,0x22401db643835,0x23301e3653837,0x23401e6653937,0x23d01ea663938,0x23c01e7663838]
  | 85 => #[0x24301ed663939,0x24a01f066393a,0x25001f366393b,0x25301f467393b,0x25901f767393c,0x25701f566393c,0x25f01f967393d,0x25d01f866393d,0x26401fa66393e,0x26501fe663a3e,0x26501fc633a3f,0x26301fa623a3f,0x26101f9613a3f,0x25a01f6613a3e,0x25801f5603a3e,0x25601f35f3a3e,0x25301f15e3a3e,0x24d01ee5e3a3d,0x24a01ed5d3a3d,0x24801eb5c3a3d,0x24901ee5c3b3d,0x24301eb5c3b3c,0x23f01e65b3a3c,0x24001e95b3b3c,0x23e01e75a3b3c,0x23701e45a3b3b,0x23401e2593b3b,0x22e01de593b3a,0x22b01dc583b3a,0x22901da573b3a,0x22201d7573b39,0x21f01d5563b39,0x21801d1563b38,0x21601cf553b38,0x20c01c9543b37,0x20201c2533b36,0x1f901bc523b35,0x1ef01b5513b34,0x1ec01b2503b34,0x1e501ae503b33,0x1db01a74f3b32,0x1d801a44e3b32,0x1d1019f4e3b31,0x1ca019b4e3b30,0x1c701984d3b30,0x1c001934d3b2f,0x1bd01904c3b2f,0x1b6018b4c3b2e,0x1b301884b3b2e,0x1ac01834b3b2d,0x1a901804a3b2d,0x1a2017b4a3b2c,0x1970173493b2b,0x191016f493c2a,0x1860166483c29,0x1850165483b29,0x17c015d473c28,0x1740157473c27,0x1730156473b27,0x169014e463c26,0x1620148463c25,0x15b0142463c24,0x157013e453c24,0x14f0138453c23]
  | 86 => #[0x144012e443c22,0x13d0128443c21,0x131011e433c20,0x1290117433c1f,0x1220111433c1e,0x11d010c423c1e,0x1150106423c1d,0x10e00ff423c1c,0x10600f8423c1b,0x10100f3413c1b,0xf900ed413c1a,0xf100e6413c19,0xe400d9403c18,0xdc00d2403c17,0xd400ca403c16,0xcb00c3403c15,0xc300bb403c14,0xbb00b4403c13,0xb300ac3f3c13,0xaa00a43f3c12,0xa1009b3f3c11,0x9800933f3c10,0x8f008a3f3c0f,0x8600823f3c0e,0x7c00793f3c0d,0x7300703f3c0c,0x6900663f3c0b]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (2/5) (151/200) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 5531 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4640 : ∀ i : Fin 32, validPacked (4640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4672 : ∀ i : Fin 32, validPacked (4672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4704 : ∀ i : Fin 32, validPacked (4704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4736 : ∀ i : Fin 32, validPacked (4736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4768 : ∀ i : Fin 32, validPacked (4768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4800 : ∀ i : Fin 32, validPacked (4800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4832 : ∀ i : Fin 32, validPacked (4832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4864 : ∀ i : Fin 32, validPacked (4864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4896 : ∀ i : Fin 32, validPacked (4896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4928 : ∀ i : Fin 32, validPacked (4928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4960 : ∀ i : Fin 32, validPacked (4960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4992 : ∀ i : Fin 32, validPacked (4992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5024 : ∀ i : Fin 32, validPacked (5024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5056 : ∀ i : Fin 32, validPacked (5056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5088 : ∀ i : Fin 32, validPacked (5088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5120 : ∀ i : Fin 32, validPacked (5120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5152 : ∀ i : Fin 32, validPacked (5152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5184 : ∀ i : Fin 32, validPacked (5184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5216 : ∀ i : Fin 32, validPacked (5216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5248 : ∀ i : Fin 32, validPacked (5248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5280 : ∀ i : Fin 32, validPacked (5280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5312 : ∀ i : Fin 32, validPacked (5312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5344 : ∀ i : Fin 32, validPacked (5344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5376 : ∀ i : Fin 32, validPacked (5376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5408 : ∀ i : Fin 32, validPacked (5408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5440 : ∀ i : Fin 32, validPacked (5440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5472 : ∀ i : Fin 32, validPacked (5472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5504 : ∀ i : Fin 27, validPacked (5504+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5531) : validPacked i := by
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
  by_cases h4640 : i < 4672
  · have hh := validCert_4640 ⟨i-4640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4672 : i < 4704
  · have hh := validCert_4672 ⟨i-4672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4704 : i < 4736
  · have hh := validCert_4704 ⟨i-4704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4736 : i < 4768
  · have hh := validCert_4736 ⟨i-4736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4768 : i < 4800
  · have hh := validCert_4768 ⟨i-4768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4800 : i < 4832
  · have hh := validCert_4800 ⟨i-4800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4832 : i < 4864
  · have hh := validCert_4832 ⟨i-4832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4864 : i < 4896
  · have hh := validCert_4864 ⟨i-4864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4896 : i < 4928
  · have hh := validCert_4896 ⟨i-4896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4928 : i < 4960
  · have hh := validCert_4928 ⟨i-4928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4960 : i < 4992
  · have hh := validCert_4960 ⟨i-4960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4992 : i < 5024
  · have hh := validCert_4992 ⟨i-4992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5024 : i < 5056
  · have hh := validCert_5024 ⟨i-5024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5056 : i < 5088
  · have hh := validCert_5056 ⟨i-5056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5088 : i < 5120
  · have hh := validCert_5088 ⟨i-5088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5120 : i < 5152
  · have hh := validCert_5120 ⟨i-5120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5152 : i < 5184
  · have hh := validCert_5152 ⟨i-5152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5184 : i < 5216
  · have hh := validCert_5184 ⟨i-5184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5216 : i < 5248
  · have hh := validCert_5216 ⟨i-5216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5248 : i < 5280
  · have hh := validCert_5248 ⟨i-5248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5280 : i < 5312
  · have hh := validCert_5280 ⟨i-5280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5312 : i < 5344
  · have hh := validCert_5312 ⟨i-5312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5344 : i < 5376
  · have hh := validCert_5344 ⟨i-5344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5376 : i < 5408
  · have hh := validCert_5376 ⟨i-5376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5408 : i < 5440
  · have hh := validCert_5408 ⟨i-5408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5440 : i < 5472
  · have hh := validCert_5440 ⟨i-5440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5472 : i < 5504
  · have hh := validCert_5472 ⟨i-5472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_5504 ⟨i-5504,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,36,896,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x210020001f001f001e001d001d001c001b001b001a00190018001700170016,0x2b002b002a002a002900280028002800270026002600250025002400230022,0x380037003600350034003400330032003100300030002f002e002d002d002c,0x430042004100410040003f003f003e003e003d003c003c003b003a00390039,0x4c004b004a004a004a00490049004900480048004700470046004500440044,0x530053005200520051005100510050004f004f004e004e004e004d004d004d,0x58005800580057005700570057005700560055005500550055005400540054,0x5b005b005a005a005a00590059005900590059005900590059005800580058,0x5e005e005d005c005c005c005c005c005c005b005b005b005b005b005b005b,0x630064006300620062006200620061006000600060005f005f005f005f005d,0x6e006e006e006d006d006c006b006a006a006a006900680068006700660065,0x7a00790078007700760075007500740074007300730072007100710070006f,0x85008400830082008100810080007f007e007d007d007c007c007b007b007a,0x9100900090008f008e008d008d008c008b008a008900880088008700870086,0xa0009f009e009d009c009b009a009900980098009700960095009400930092,0xaf00ae00ad00ac00ab00aa00a900a800a700a600a600a500a400a300a200a1,0xba00b900b800b800b700b600b600b500b400b300b300b300b200b100b100b0,0xc500c400c300c200c200c100c000c000bf00be00be00bd00bc00bb00bb00ba,0xd000cf00ce00ce00cd00cc00cc00cb00cb00ca00c900c900c800c700c700c6,0xda00d900d900d800d800d700d600d500d400d400d300d300d200d100d100d0,0xe200e200e100e100e000e000df00df00de00de00dd00dd00dc00db00db00db,0xec00ec00eb00eb00ea00e900e900e800e800e700e600e600e500e400e300e3,0xf500f500f400f400f300f200f200f100f000ef00ef00ef00ee00ed00ed00ed,0xfe00fe00fd00fd00fc00fc00fb00fb00fa00f900f900f800f800f700f600f6,0x106010601050105010501040104010401030103010201010101010000ff00ff,0x10d010d010c010c010c010b010b010a010a0109010801080108010701070107,0x1160115011501140113011201110111011001100110010f010e010e010d010d,0x11d011d011c011c011b011b011a011a011a0119011801180118011701170116,0x1230124012301220122012201210121012001200120011f011f011f011e011d,0x12c012c012c012b012a012a012a012901290128012801270127012701260125,0x13601350135013401340133013301320131013101310130012f012f012e012d,0x1420142014101400140013f013f013e013d013d013c013b013a013901380137,0x14e014e014d014c014b014a014a014901480148014701460146014501440143,0x15c015c015b015a01590158015701560155015401540153015201510150014f,0x168016801670166016501640164016401630162016201610160015f015e015d,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x185018401830183018201810180017f017e017d017c017c017b017a01790178,0x192019201910190018f018e018d018c018c018b018a01890188018701870186,0x19f019e019d019c019c019b019a019901980197019701960196019501940193,0x1a801a801a701a701a701a601a601a501a501a401a301a201a201a101a101a0,0x1b001b001af01af01af01ae01ae01ad01ac01ac01ac01ab01ab01aa01a901a9,0x1b701b701b601b601b501b501b401b401b301b301b301b301b201b201b101b0,0x1bd01bc01bb01bb01bb01bb01ba01ba01ba01b901b901b901b901b801b801b7,0x1c101c101c101c001c001c001bf01bf01bf01bf01be01be01be01be01bd01bd,0x1ca01c901c801c801c701c701c601c601c501c401c401c401c401c301c201c2,0x1d401d301d201d201d101d001cf01cf01cf01ce01ce01cd01cc01cc01cb01cb,0x1dc01db01da01da01d901d801d801d701d701d701d601d601d601d501d501d4,0x1e801e801e701e601e501e401e401e301e301e201e101e101e001df01de01dd,0x1f301f201f101f101f001ef01ee01ee01ed01ed01ec01eb01ea01ea01e901e9,0x1ff01fe01fd01fd01fc01fb01fa01f901f901f801f701f601f501f501f501f4,0x20c020c020b020a020902080207020602050205020402040203020202010200,0x21802170217021602150215021402130213021202110210020f020e020e020d,0x2250225022402230222022202210220021f021e021e021d021c021b021a0219,0x232023102310230022f022e022d022c022b022a022902290228022702270226,0x24202410240023f023e023d023c023b023a0239023802370236023502340233,0x2510250024f024e024d024c024b024a02490248024702460245024402440243,0x2610260025f025e025d025c025b025a02590258025702560255025402530252,0x26c026c026b026b026a02690268026702660265026402630263026202620261,0x279027802770276027502750274027402730272027202710270026f026e026d,0x28002800280027f027e027e027e027c027c027d027c027b027b027a027a027a,0x288028802880287028702860285028402840284028302830283028202810280,0x28a028a028a028a028a028a028a028a028a028a028902890289028802880288,0x28d028d028d028c028c028c028b028b028b028b028b028b028b028b028a028a,0x29402930292029102910291029002900290028f028e028d028d028d028d028d,0x29c029c029b029a029a02990298029802970296029602960295029502950294,0x2a902a802a802a702a602a502a502a402a302a302a202a102a0029f029e029d,0x2b402b302b302b202b202b102b102b002af02ae02ad02ac02ab02ab02aa02aa,0x2c202c102c002bf02be02bd02bc02bb02ba02b902b802b702b602b502b502b4,0x2cf02ce02ce02cd02cc02cb02cb02ca02c902c902c802c702c602c502c402c3,0x2db02da02da02d902d802d802d702d602d602d502d502d402d302d202d102d0,0x2e802e702e602e502e402e302e202e102e002e002df02df02de02dd02dd02dc,0x2f202f102f102f002ef02ee02ee02ed02ed02ec02eb02eb02ea02e902e902e9,0x2ff02fe02fe02fd02fc02fb02fa02f902f902f802f702f702f602f502f402f3,0x30b030a03090308030703070306030603050304030303020301030103000300,0x31603150314031403130312031103100310030f030f030e030d030d030c030c,0x321032103200320031f031f031e031d031c031c031b031a0319031803170317,0x32c032b032b032a032903290328032703270326032603250324032303220322,0x336033603350334033303330332033103310330032f032f032e032e032d032c,0x33f033f033e033e033e033d033c033b033b033a033903380338033703370336,0x348034703460346034503450345034403430343034203420342034103400340,0x34d034d034c034c034c034c034a034b034b034a034903490349034903480348,0x3530352035103510351035103510350034f034f034f034f034f034f034e034d,0x359035803580358035603560357035603550354035403540353035303530353,0x360035f035e035d035d035c035c035c035b035b035b035a035a035a03590359,0x369036903690368036803670366036503650364036403630362036203610361,0x37503740373037203720371037103700370036f036e036d036c036b036b036a,0x38103800380037f037e037d037c037b037b037a037a03790378037703760376,0x38f038e038d038c038b038b038a038903880387038603850384038403830382,0x39e039d039c039b039a03990398039703960396039503940393039203910390,0x3ab03aa03a903a803a703a603a503a403a303a303a303a203a103a0039f039f,0x3b903b803b703b603b503b403b403b303b203b103b003af03ae03ad03ac03ac,0x3c703c603c503c403c303c203c103c103c003bf03be03bd03bc03bb03ba03ba,0x3d203d103d103d003cf03ce03cd03cd03cc03cb03cb03ca03ca03c903c803c8,0x3db03da03da03da03d903d803d803d803d703d603d503d403d403d303d303d2,0x3e503e503e403e403e403e303e203e103e103e003df03df03de03dd03dc03dc,0x3ed03ec03eb03ea03ea03e903e903e903e803e803e703e703e703e603e603e6,0x3f403f303f303f303f203f203f103f103f003f003ef03ef03ee03ee03ed03ed,0x3fb03fb03fb03fa03f903f903f803f803f803f803f703f703f603f503f503f5,0x40204020401040104010400040003ff03ff03ff03fd03fe03fe03fd03fc03fc,0x40c040b040a0409040804080408040704070407040604050405040404030402,0x41404140413041204120412041104110410040f040f040f040e040e040d040c,0x41b041b041a0419041904190418041704170416041604160415041504150415,0x42404240423042204210421042104200420041f041f041e041e041d041c041c,0x42e042e042d042c042b042a0429042904280428042704270426042604250425,0x43a04390438043704360436043504350434043304330432043204310430042f,0x44704460445044404430442044104400440043f043f043e043d043d043c043b,0x4530452045204510450044f044f044e044d044c044b044a044a044904490448,0x45f045e045e045d045c045c045b045a04590458045804570456045504540453,0x46d046c046b046b046a04690468046704660465046404630463046204610460,0x47b047a047a04790479047804770476047504740473047204710470046f046e,0x48a04890489048804870486048504840483048204810480047f047e047d047c,0x498049704960495049404930492049104910490048f048e048d048c048b048b,0x4a104a0049f049f049e049d049d049c049c049b049b049a049a049904990498,0x4a904a804a804a704a704a604a604a604a604a504a504a404a404a304a204a2,0x4b004af04af04af04af04ae04ad04ad04ad04ac04ac04ac04ab04aa04aa04aa,0x4b204b204b204b204b204b204b204b104b104b104b104b104b104b004b004b0,0x4b704b704b704b604b604b604b604b604b604b604b504b404b404b304b204b2,0x4bd04bc04bb04bb04bb04bb04ba04b904b904b904b804b804b804b804b704b7,0x4c404c404c304c204c104c104c104c004bf04bf04bf04be04be04be04bc04bd,0x4cd04cc04cb04cb04ca04ca04ca04c904c804c804c704c604c504c504c504c4,0x4d904d804d804d704d604d604d504d404d304d204d204d104d004cf04ce04cd,0x4e204e104e004e004df04de04de04dd04dd04dc04dc04dc04db04db04da04da,0x4ee04ed04ed04ec04ec04eb04ea04e904e804e704e704e604e504e504e404e3,0x4f904f804f804f704f604f504f404f404f304f204f204f104f004f004ef04ef,0x50405030503050205010500050004ff04fe04fe04fd04fc04fc04fb04fb04fa,0x50f050e050d050c050b050b050a05090508050805070506050605050504]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1024 : ∀ i : Fin 32, refOK localPhase0 refs0 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1056 : ∀ i : Fin 32, refOK localPhase0 refs0 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1088 : ∀ i : Fin 32, refOK localPhase0 refs0 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1120 : ∀ i : Fin 32, refOK localPhase0 refs0 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1152 : ∀ i : Fin 32, refOK localPhase0 refs0 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1184 : ∀ i : Fin 32, refOK localPhase0 refs0 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1216 : ∀ i : Fin 32, refOK localPhase0 refs0 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1248 : ∀ i : Fin 32, refOK localPhase0 refs0 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1280 : ∀ i : Fin 32, refOK localPhase0 refs0 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1312 : ∀ i : Fin 32, refOK localPhase0 refs0 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1344 : ∀ i : Fin 32, refOK localPhase0 refs0 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1376 : ∀ i : Fin 32, refOK localPhase0 refs0 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1408 : ∀ i : Fin 32, refOK localPhase0 refs0 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1440 : ∀ i : Fin 32, refOK localPhase0 refs0 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1472 : ∀ i : Fin 32, refOK localPhase0 refs0 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1504 : ∀ i : Fin 32, refOK localPhase0 refs0 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1536 : ∀ i : Fin 32, refOK localPhase0 refs0 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1568 : ∀ i : Fin 32, refOK localPhase0 refs0 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1600 : ∀ i : Fin 32, refOK localPhase0 refs0 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1632 : ∀ i : Fin 32, refOK localPhase0 refs0 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1664 : ∀ i : Fin 32, refOK localPhase0 refs0 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1696 : ∀ i : Fin 32, refOK localPhase0 refs0 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1728 : ∀ i : Fin 32, refOK localPhase0 refs0 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1760 : ∀ i : Fin 32, refOK localPhase0 refs0 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1792 : ∀ i : Fin 32, refOK localPhase0 refs0 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1824 : ∀ i : Fin 32, refOK localPhase0 refs0 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1856 : ∀ i : Fin 32, refOK localPhase0 refs0 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1888 : ∀ i : Fin 32, refOK localPhase0 refs0 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1920 : ∀ i : Fin 32, refOK localPhase0 refs0 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1952 : ∀ i : Fin 32, refOK localPhase0 refs0 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1984 : ∀ i : Fin 32, refOK localPhase0 refs0 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_2016 : ∀ i : Fin 32, refOK localPhase0 refs0 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 2048) : refOK localPhase0 refs0 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked0_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked0_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked0_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked0_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked0_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked0_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked0_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked0_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked0_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked0_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked0_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked0_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked0_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked0_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked0_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked0_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked0_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked0_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked0_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked0_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked0_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked0_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked0_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked0_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked0_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked0_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked0_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked0_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked0_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked0_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked0_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked0_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨36,37,896,64⟩
def refs1 : Array ℕ := #[0x512051105100009000800070007000600050004000400030002000200010000,0x51905180518051705170516051500110010051405140513000d000c000c0512,0x523002105220522052105200520051f051e051e051d001a051c051b051b051a,0x52f052e052d052c052b052a0529052905280527052705260526052500240524,0x538053805370537053605350535053405340533053305320531053105310530,0x53f053e053e053e053d053d0040053c053c053b053b003d053a053905390539,0x547054605460546004b0545054505440543054205420542054105410540053f,0x550054054b054b054b005200520052054a05490549004f004f054805470547,0x5900590059005900580058005800580058054c054c054c054c005500550055,0x54d005b005a005a005a005a005a005a005a005a005a005a005a005900590059,0x5e005e005e005c005c005c005c005c054e005b005b005b054d005b005b005b,0x630064006300620062006200620060006000600060005f005f054f005f005e,0x6e006e006e006d006d006c006c006a006a006a006900680068006700660065,0x7a007900790077007700750075055100740550055000720072007100700070,0x85008505550083008100810554007f007f007d007d007c007c0553007b0552,0x55b00900090008f008f008d008d055a008b0559008905580088055700870556,0xa000a0009e009e009c009b009b0099055d0098055c00960096009400940092,0xaf00ae00ad00ac00ab00aa00aa00a8055f00a600a600a500a400a300a2055e,0xba00b900b800b800b700b600b600b500b400b300b300b300b200b100b100b0,0x56400c400c30563056300c100c0056200bf00be00be056100bc00bb056000ba,0x56e056d056c056c056b056a056a00cb056905680567056700c800c705660565,0x5790578057805770577057605750574057305730572057205710570056f056e,0x58305830582058205810580057f057f057e057e057d057d057c057b057a057a,0x58d058c058b058b058b058a058a058905890588058705870586058505840584,0x596059605950594059305930592059105910590058f058f058f058e058e058e,0x59d059d059c059c059b059b059b059a05990599059805980598059705970597,0x10a010801080108010705a405a405a305a305a205a205a105a0059f059e059d,0x5a805a805a8010e010e010e010d05a705a7010c05a605a505a505a505a5010a,0x5b005b005af05ae05ad05ac05ab05ab05ab01130113011305aa05a905a905a9,0x5b605b605b505b505b505b405b305b305b305b305b205b205b205b205b105b0,0x5be05bd05bc05bb05bb05bb05ba05ba05b905b905b905b805b805b805b705b6,0x5c705c705c705c605c405c505c405c305c305c205c205c105c105c105c005bf,0x5d105d005d005cf05cf05ce05ce05cd05cc05cc05cc05cb05ca05ca05c905c8,0x14205d805d70140014005d605d6013e05d505d5013b013b05d405d305d20136,0x14e05de014c014c05dd014a014a0149014805dc05db014605da0145014405d9,0x15c015c015b015a0159015801560156015501540154015301520151015005df,0x168016801670166016501640164016401630162016201610160015f015e015d,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x185018401830183018201810180017f017e017d017c017c017b017a01790178,0x192019201910190018f018e018d018c018c018b018a01890188018701870186,0x5e2019d019d05e105e1019b019a01980198019705e001960196019401940193,0x5e805e805e705e705e701a601a605e605e605e505e405e305e301a001a001a0,0x5ef05ef05ee05ee05ee05ed05ed05ed05ec05ec05ec05eb05eb05ea05e905e9,0x5f505f505f405f405f305f305f305f305f205f205f205f205f105f105f005ef,0x5fa05f905f905f905f905f905f805f805f805f705f705f605f605f605f605f5,0x5fd05fc05fc01c201c201c201c201c101c101c105fb05fb05fb05fb05fa05fa,0x60206020601060106010600060001c805ff05ff05fe05fe05fe01c505fd05fd,0x60b060a060906090609060806070606060606060605060406040603060301cd,0x6150614061406130612061206110610060f060f060e060d060d060c060c060c,0x622062206210620061f061e061e061d061c061b061b061a0619061806170616,0x62e062e062d062c062b062b062a062906280628062706260625062506240623,0x63906390638063706360635063506340634063306320631063006300630062f,0x20c020c020b020a0209020806410640063f063f063e063e063d063c063b063a,0x21802170217064606450645064406430643021206420210020f020e020e020d,0x225022502240223022202220221021f021f021e021e021d0649064806470219,0x64d02310231064c022f022f064b022c064a022a022902290228022702270226,0x2420653065206510650023d023d023b023b0239023802380236064f064e0233,0x25202500250065d065c065b024c065a06590658065706560655065406540244,0x6670666066506640663025d0662025b0661025906600257065f0254065e0252,0x66f026c066e066e026b066d066d066c0267066b066a06690263066806680667,0x27a06760675027706740275067306730274067206720272027006710670026e,0x28002800280027f027e027e027e0679027c027d027c0678027b06770677027a,0x288028802880287028702860285028402840284028302830283028202810280,0x28a028a028a028a028a028a028a028a028a028a028902890289028802880288,0x28d028d028d028c028c028c028b028b028b028b028b028b028b028b028a028a,0x67a02930292029202920291029002900290028f028e028d028d028d028d028d,0x29d029d029c067f067f067e067d067d0298067c067c0296067b067b0295067a,0x68702a902a90686068502a602a6068402a402a4068306820681068002a0029d,0x692069106910690068f068e068d068c02b0068b02ae068a02ac02ac06890688,0x2c3069a069a0699069802be069702bc069602ba069502b80694069306930692,0x2cf02cf02cf06a206a106a006a002ca069f02c902c9069e069d069c02c5069b,0x2db06a906a902d906a806a802d706a706a706a606a602d406a506a402d206a3,0x2e802e702e602e502e406ad02e202e106ac02e002df02df06ab02dd02dd06aa,0x2f202f102f102f002ef06ae06ae02ed02ed02ec02eb02eb02ea02e902e902e9,0x6ba06b906b906b806b706b606b506b406b406b306b206b206b106b006af02f3,0x6c606c506c406c306c206c206c106c106c006bf06be06bd06bc06bc06bb06bb,0x6d206d106d106d106d006cf06ce06cd06cc06cb06cb06ca06c906c806c706c7,0x6de06dd06dc06dc06db06db06da06d906d806d806d706d606d506d406d306d3,0x6e706e606e606e606e506e506e406e306e306e206e206e206e106e006e006df,0x6f106f106f006ef06ef06ee06ed06ec06ec06eb06ea06ea06e906e906e806e7,0x6fb06fb06fb06fa06fa06f906f806f706f606f506f506f406f406f406f306f2,0x34a03490700070006ff06ff06ff06ff06fe06fe06fe06fd06fd06fd06fc06fc,0x705070507050704070407040703034d034d07020702070107010701034a034a,0x70a070907080708070807080708070707070707070707070707070707060705,0x713071107120711070e0710070f070e070d070c070c070b070a070a070a070a,0x35f071907180717071707160716071607150715071507140714071407130713,0x369071f071f03680368071e071d03650365071c071c03620362071b071a071a,0x37503740373037203720371037103700370036f036e036d036c036b036b0720,0x38103800380037f037e037d037c037b037b037a037a03790378037703760376,0x38f038e038d038c038b038b038a038903880387038603850384038403830382,0x39e039d039c039b039a03990398039703960396039503940393039203910390,0x3ab03aa03a903a803a703a603a503a403a303a303a303a203a103a0039f039f,0x3b903b703b703b6072103b403b403b303b203b103b003ae03ae03ad03ac03ac,0x72603c6072503c303c307240723072303c003be03be03bd03bb03bb03ba0722,0x72d072c072c072b03ce03ce072a072a072903cb03cb0728072803c903c80727,0x7360735073507350734073307330733073207310730072f072f072e072e072d,0x73e073e073d073d073d073c073c073b073b073a073a073a0739073807370737,0x74707460745074407440743074307430742074207410741074107400740073f,0x74c074b074a074a074a074a0749074907490749074807480748074807470747,0x7530753075303fd075207510751075107500750074f074e074d074d074d074c,0x757075607560756040304030403040204020402075504010400075407540753,0x75d075c075c075b075b075b075b075a075a0409040907590759075907580757,0x7660766076507640763076307630763076207620762076107600760075f075e,0x76e076e076d076c076c076c076c076b076b076a076a07690768076807680767,0x7760776077507740773077307730772077207710771077007700770076f076f,0x7800780077f077e077d077d077c077c077b077b077a077a0779077907780777,0x78b078a07890788078707870786078607850784078407830783078207820781,0x79404460793079204420442079107900790043f078f078e078d078d078c043a,0x799045204520798045007970797044e044c044c044b07960796044904490795,0x45f045e045e045d045c045c045b045a04590458045804570456045504540453,0x46d079a046b046b046a04690468046704660465046504630463046204610460,0x47b047a047a04790479047804770477047504740473079b04710470046f046f,0x48a079e0489048804880486079d0484079c0482048204800480047e047e047c,0x498079f04960495049504930493049104910490048f048f048d048d048b048b,0x4a104a0049f049f049e049d049d049c049c07a1049b049a049a0499049907a0,0x4a804a804a804a704a704a604a604a604a604a504a504a404a404a304a204a2,0x7a307a207a207a207a204ae04ad04ad04ad04ab04ab04ab04ab04aa04aa04aa,0x7a507a507a507a507a507a507a507a407a407a407a407a407a407a307a307a3,0x4b804b804b804b804b804b804b704b704b704b707a604b704b604b507a507a5,0x7a907a807a804bc04bc04bc04bc07a707a707a707a704b904b904b904b904b9,0x7b107b007b007af07ae07ae07ae04c207ad07ad07ac07ac04bf04bf07ab07aa,0x7ba07b907b807b807b707b707b707b607b507b407b407b307b207b207b207b1,0x7c307c307c307c207c107c007c007bf07bf07be07be07bd07bc07bc07bb07ba,0x7ce07cd07cd04e107cc07cb07ca07c907c807c707c707c607c507c507c407c4,0x7db07da07da07d907d807d707d607d507d407d307d307d207d107d007cf07cf,0x7e607e507e507e407e304f607e207e207e107e007e007df07de07dd07dc07dc,0x504050305030502050107ec07ec07eb07ea07ea04fd07e907e907e807e807e7,0x50f050e050d050c050b050b050a07f107f007f007ef07ee07ee07ed0504]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1024 : ∀ i : Fin 32, refOK localPhase1 refs1 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1056 : ∀ i : Fin 32, refOK localPhase1 refs1 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1088 : ∀ i : Fin 32, refOK localPhase1 refs1 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1120 : ∀ i : Fin 32, refOK localPhase1 refs1 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1152 : ∀ i : Fin 32, refOK localPhase1 refs1 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1184 : ∀ i : Fin 32, refOK localPhase1 refs1 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1216 : ∀ i : Fin 32, refOK localPhase1 refs1 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1248 : ∀ i : Fin 32, refOK localPhase1 refs1 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1280 : ∀ i : Fin 32, refOK localPhase1 refs1 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1312 : ∀ i : Fin 32, refOK localPhase1 refs1 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1344 : ∀ i : Fin 32, refOK localPhase1 refs1 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1376 : ∀ i : Fin 32, refOK localPhase1 refs1 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1408 : ∀ i : Fin 32, refOK localPhase1 refs1 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1440 : ∀ i : Fin 32, refOK localPhase1 refs1 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1472 : ∀ i : Fin 32, refOK localPhase1 refs1 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1504 : ∀ i : Fin 32, refOK localPhase1 refs1 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1536 : ∀ i : Fin 32, refOK localPhase1 refs1 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1568 : ∀ i : Fin 32, refOK localPhase1 refs1 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1600 : ∀ i : Fin 32, refOK localPhase1 refs1 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1632 : ∀ i : Fin 32, refOK localPhase1 refs1 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1664 : ∀ i : Fin 32, refOK localPhase1 refs1 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1696 : ∀ i : Fin 32, refOK localPhase1 refs1 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1728 : ∀ i : Fin 32, refOK localPhase1 refs1 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1760 : ∀ i : Fin 32, refOK localPhase1 refs1 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1792 : ∀ i : Fin 32, refOK localPhase1 refs1 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1824 : ∀ i : Fin 32, refOK localPhase1 refs1 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1856 : ∀ i : Fin 32, refOK localPhase1 refs1 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1888 : ∀ i : Fin 32, refOK localPhase1 refs1 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1920 : ∀ i : Fin 32, refOK localPhase1 refs1 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1952 : ∀ i : Fin 32, refOK localPhase1 refs1 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1984 : ∀ i : Fin 32, refOK localPhase1 refs1 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_2016 : ∀ i : Fin 32, refOK localPhase1 refs1 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 2048) : refOK localPhase1 refs1 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked1_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked1_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked1_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked1_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked1_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked1_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked1_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked1_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked1_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked1_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked1_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked1_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked1_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked1_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked1_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked1_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked1_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked1_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked1_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked1_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked1_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked1_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked1_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked1_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked1_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked1_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked1_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked1_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked1_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked1_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked1_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked1_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,73,960,64⟩
def refs2 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000207f20000,0x1500140014001300130012001100110010000f000f000e000d000c000c000b,0x210020001f001f001e001d001d001c001b001b001a00190018001700170016,0x2b002b002a002a002900280028002800270026002600250025002300230022,0x370037003600350034003300330032003100300030002f002e002d002d002c,0x43004100410041003f003f003f003e003e003c003c003c003b003a00390039,0x4c004a004a004a07f40049004907f300480047004700470045004500440043,0x5307f6005100510051005000500050004e004e004e004e07f5004d004d004c,0x7fa07fa07fa07fa07fa07f907f907f907f907f807f80054005407f707f70053,0x7fd07fd07fc07fc07fc07fb07fb07fb07fb07fb07fb07fb07fb07fb07fb07fa,0x800080007ff07fe07fe07fe07fe07fe07fe07fd07fd07fd07fd07fd07fd07fd,0x806080608060805080508050805080408040803080208010801080108010800,0x80e080e080e080d080d080c080c080b080b080b080a08090809080808070807,0x81a0819081808170816081508150814081408130812081108110810080f080f,0x825082408230822082108210820081f081e081d081d081c081c081b081b081a,0x83208310830082f082e082d082c082b082a0829082908280828082708270826,0x83e083e083d083c083b083a083a083908380837083608350835083408340833,0x84c084b084a084908480847084608450844084308430842084108410840083f,0x85808570856085608550854085408530852085108500850084f084e084e084d,0x86308620862086108610860085f085f085e085d085c085b085a085908590858,0x86e086d086c086c086b086a086a086908690868086708670866086508650864,0x87808770877087608760875087508740873087308720872087108700870086f,0x88308830882088208810880087f087f087e087e087d087c087b087a08790879,0x88d088d088c088c088b088a088a088908890888088708870886088508840884,0x89808970897089608950894089308920891089008900890088f088e088e088e,0x8a208a208a108a0089f089e089e089e089d089c089c089c089b089a089a0899,0x8a908a808a708a708a708a608a608a608a508a508a508a408a408a308a308a3,0x8b008af08af08af08ae08ae08ae08ad08ad08ad08ac08ac08ac08ab08ab08aa,0x8b608b508b508b508b408b408b408b408b308b308b308b208b108b108b008b0,0x8be08be08bd08bc08bc08bc08bb08bb08ba08ba08b908b908b908b808b708b6,0x8c608c608c608c508c508c408c308c308c208c208c208c108c108c008bf08be,0x8cd08cd08cd08cc08cb08cb08cb08ca08ca08c908c908c808c808c808c708c7,0x8d708d608d608d508d508d408d408d308d208d208d208d108d008d008cf08ce,0x8e308e208e108e008df08de08de08dd08dc08dc08db08db08da08d908d808d7,0x8ef08ef08ee08ed08ec08eb08eb08ea08e908e908e808e708e708e608e508e4,0x8fd08fd08fc08fb08fa08f908f808f708f608f508f508f408f308f208f108f0,0x90a090a09090908090709060905090509040903090309020901090008ff08fe,0x9190918091709160915091409130913091209110910090f090e090d090c090b,0x928092709260926092509240923092209210920091f091e091d091c091b091a,0x93509350934093309320931093109300930092f092e092d092c092b092a0929,0x94109400940093f093e093d093c093b093b093a093a09390939093809370936,0x94b094b094a0949094909480948094709460945094409430943094209420942,0x9530953095209520952095109510951095009500950094f094e094d094c094c,0x959095809580958095709570956095609550955095509550954095409540953,0x95e095d095d095d095d095c095c095c095c095b095a095a095a095a095a0959,0x9640964096309630963096209620962096209610961096109600960095f095f,0x96b096a096a0969096909690968096809670966096609660965096509650964,0x975097409740974097309720971097109710970096f096e096d096d096c096c,0x9810980097f097e097d097c097b097a097a097a097909790978097709760975,0x98d098c098c098b098a09890989098809870986098509850984098309830982,0x9980997099609960995099409930993099209920991099109900990098f098e,0x9a309a209a109a109a0099f099f099e099e099d099c099b099a099a099a0999,0x9ae09ae09ad09ad09ac09ab09ab09aa09a909a909a809a809a709a609a509a4,0x9ba09b909b909b809b709b709b609b509b509b409b309b209b109b009b009af,0x9c709c709c609c509c409c409c309c209c109c009c009bf09be09bd09bc09bb,0x9d309d209d209d109d009d009cf09ce09cd09cc09cb09cb09ca09c909c909c8,0x9e009df09de09dd09dc09db09db09da09da09d909d809d809d709d609d509d4,0x9ef09ee09ed09ec09eb09ea09e909e809e709e609e509e409e309e209e209e1,0x9fc09fb09fa09f909f809f709f609f609f509f509f409f409f309f209f109f0,0xa080a070a060a050a050a040a040a030a030a020a010a0009ff09fe09fe09fd,0xa110a100a100a100a0f0a0f0a0e0a0d0a0d0a0c0a0c0a0c0a0b0a0a0a090a09,0x2940a190294067a0a180a180a180a170a160a160a150a140a130a120a120a12,0xa1e0a1e0a1e0a1e0a1e0a1d0a1c0a1b0a1b0a1b0a1a0a1a0a1a029302930294,0xa210a210a210a210a210a210a210a210a210a210a210a200a200a1f0a1e0a1e,0xa1f0a1f0a1f0a210a210a210a210a210a210a210a210a210a210a210a210a21,0xa260a250a250a240a240a240a230a230a230a220a220a1f0a1f0a1f0a1f0a1f,0xa2b0a2b0a2b0a2a0a2a0a290a290a290a290a280a280a280a270a260a260a26,0x2a80a310a3102a702a502a50a3002a302a30a2f02a20a2e029f0a2d0a2d0a2c,0xa350a3402b30a330a3302b102b102af02af02ad02ad02ab02ab0a3202aa02aa,0xa400a3f0a3e0a3d0a3c0a3c0a3b0a3b0a3a0a3a0a390a390a380a370a370a36,0xa4d0a4d0a4d0a4c0a4b0a4a0a490a480a470a460a460a450a440a430a420a41,0xa5b0a5a0a590a580a570a570a560a550a550a540a530a520a510a500a4f0a4e,0xa670a660a660a650a640a630a620a610a600a600a5f0a5f0a5e0a5d0a5d0a5c,0xa730a720a710a700a6f0a6e0a6e0a6d0a6d0a6c0a6b0a6a0a690a680a680a68,0xa7f0a7e0a7e0a7d0a7c0a7b0a7a0a790a790a780a770a770a760a750a750a74,0xa8b0a8a0a890a880a870a870a860a860a850a840a830a820a810a810a800a80,0xa960a950a950a950a940a930a920a910a910a900a900a8f0a8e0a8d0a8c0a8c,0xaa20aa10aa00aa00a9f0a9e0a9d0a9c0a9b0a9b0a9a0a9a0a990a980a970a97,0xaab0aaa0aaa0aaa0aa90aa90aa80aa70aa70aa60aa60aa60aa50aa40aa30aa3,0xab70ab60ab50ab40ab40ab30ab20ab20ab10ab00aaf0aaf0aae0aad0aac0aab,0xac00abf0abf0abf0abe0abd0abc0abb0abb0aba0aba0ab90ab90ab90ab80ab7,0xac70ac70ac60ac60ac60ac60ac50ac50ac40ac30ac30ac30ac20ac20ac10ac1,0xacc0acc0acc0acc0acb0acb0aca0aca0ac90ac90ac90ac80ac80ac80ac80ac7,0xad30ad20ad10ad10ad10ad10ad10ad00ad00ad00ace0acf0acf0ace0ace0acd,0xad80ad70ad70ad70ad60ad60ad50ad50ad40ad40ad40ad40ad30ad30ad30ad3,0xade0ade0ade0add0add0adc0adc0adc0adb0adb0ada0ad90ad90ad90ad80ad8,0xae90ae80ae70ae60ae50ae40ae40ae30ae30ae20ae10ae00ae00ae00adf0adf,0xaf50af40af30af20af20af10af00aef0aef0aee0aee0aed0aec0aeb0aeb0aea,0xb020b010b010b000aff0afe0afd0afc0afc0afb0afa0af90af80af70af60af6,0xb100b0f0b0e0b0d0b0c0b0c0b0b0b0a0b090b080b070b060b050b050b040b03,0xb1f0b1e0b1d0b1c0b1b0b1a0b190b180b170b170b160b150b140b130b120b11,0xb2d0b2c0b2b0b2a0b290b280b270b260b250b250b240b230b220b210b200b20,0xb3a0b390b380b370b360b350b340b330b320b320b310b300b300b2f0b2e0b2e,0xb450b440b430b420b420b410b400b400b3f0b3e0b3e0b3d0b3c0b3c0b3b0b3b,0xb510b500b500b4f0b4e0b4d0b4c0b4c0b4b0b4a0b490b480b480b470b460b46,0xb5b0b5a0b5a0b5a0b590b580b580b570b560b550b540b530b530b520b520b51,0xb630b630b620b620b620b610b610b600b600b5e0b5f0b5e0b5d0b5c0b5c0b5c,0xb6c0b6b0b6b0b6a0b6a0b690b690b690b680b670b660b660b660b650b640b64,0xb720b710b700b700b700b700b6f0b6f0b6f0b6f0b6e0b6e0b6e0b6e0b6d0b6c,0xb790b790b780b780b770b760b760b760b760b750b750b740b730b730b720b72,0xb800b7f0b7e0b7e0b7e0b7d0b7c0b7c0b7c0b7b0b7b0b7b0b7b0b7a0b7a0b79,0xb890b880b870b860b850b850b840b840b840b830b830b820b810b810b800b80,0xb910b900b8f0b8e0b8e0b8d0b8d0b8d0b8c0b8c0b8c0b8b0b8a0b8a0b890b89,0xb9a0b9a0b990b980b980b980b970b960b960b950b940b940b930b930b920b92,0xba30ba20ba20ba10ba00ba00ba00b9f0b9f0b9e0b9e0b9d0b9d0b9c0b9b0b9b,0xbac0bac0bac0bab0baa0baa0ba90ba90ba80ba80ba70ba70ba60ba60ba50ba4,0xbb80bb70bb70bb60bb50bb50bb40bb30bb20bb10bb10bb00bb00baf0bae0bad,0xbc60bc50bc50bc40bc30bc20bc10bc00bc00bbf0bbe0bbd0bbc0bbb0bba0bb9,0xbd40bd30bd30bd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bca0bc90bc80bc7,0xbe30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bda0bd90bd80bd70bd60bd5,0xbf10bf00bef0bee0bed0bec0bec0beb0bea0be90be80be70be70be60be50be4,0xbff0bfe0bfd0bfc0bfb0bfa0bf90bf90bf80bf70bf70bf60bf50bf40bf30bf2,0xc0b0c0a0c0a0c090c090c080c070c060c050c040c040c030c020c010c010c00,0xc150c140c130c120c120c110c110c100c100c0f0c0e0c0e0c0d0c0d0c0c0c0c,0xc1f0c1f0c1e0c1e0c1d0c1c0c1c0c1b0c1b0c1a0c190c180c180c170c170c16,0xc270c260c260c250c240c230c230c230c230c220c220c210c210c200c200c20,0xc2e0c2d0c2d0c2d0c2d0c2c0c2c0c2c0c2b0c2a0c2a0c2a0c2a0c280c290c28,0xc310c300c300c300c300c300c300c2f0c2f0c2f0c2f0c2f0c2f0c2e0c2e0c2e,0xc340c340c340c340c330c330c330c330c330c330c320c320c320c320c300c31,0xc390c390c380c380c380c370c370c360c360c360c350c350c350c350c340c34,0xc410c410c400c3f0c3f0c3d0c3e0c3d0c3c0c3b0c3b0c3a0c3a0c3a0c390c39,0xc4a0c4a0c490c490c480c470c470c460c450c450c440c430c430c420c420c41,0xc560c550c550c540c530c520c520c510c500c4f0c4e0c4e0c4d0c4c0c4c0c4b,0xc610c600c600c5f0c5e0c5d0c5c0c5b0c5b0c5a0c5a0c590c580c580c570c57,0xc6c0c6b0c6b0c6a0c6a0c690c690c680c670c670c670c660c650c640c630c62,0xc780c770c770c760c750c740c730c730c720c710c710c700c6f0c6e0c6d0c6d,0xb0c830c830c820c810c800c800c7f0c7e0c7d0c7c0c7b0c7b0c7a0c7a0c79,0x50d050d050c0c8b0c8b0c8a0c890c880c880c870c860c860c850c84]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1024 : ∀ i : Fin 32, refOK localPhase2 refs2 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1056 : ∀ i : Fin 32, refOK localPhase2 refs2 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1088 : ∀ i : Fin 32, refOK localPhase2 refs2 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1120 : ∀ i : Fin 32, refOK localPhase2 refs2 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1152 : ∀ i : Fin 32, refOK localPhase2 refs2 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1184 : ∀ i : Fin 32, refOK localPhase2 refs2 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1216 : ∀ i : Fin 32, refOK localPhase2 refs2 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1248 : ∀ i : Fin 32, refOK localPhase2 refs2 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1280 : ∀ i : Fin 32, refOK localPhase2 refs2 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1312 : ∀ i : Fin 32, refOK localPhase2 refs2 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1344 : ∀ i : Fin 32, refOK localPhase2 refs2 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1376 : ∀ i : Fin 32, refOK localPhase2 refs2 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1408 : ∀ i : Fin 32, refOK localPhase2 refs2 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1440 : ∀ i : Fin 32, refOK localPhase2 refs2 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1472 : ∀ i : Fin 32, refOK localPhase2 refs2 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1504 : ∀ i : Fin 32, refOK localPhase2 refs2 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1536 : ∀ i : Fin 32, refOK localPhase2 refs2 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1568 : ∀ i : Fin 32, refOK localPhase2 refs2 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1600 : ∀ i : Fin 32, refOK localPhase2 refs2 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1632 : ∀ i : Fin 32, refOK localPhase2 refs2 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1664 : ∀ i : Fin 32, refOK localPhase2 refs2 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1696 : ∀ i : Fin 32, refOK localPhase2 refs2 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1728 : ∀ i : Fin 32, refOK localPhase2 refs2 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1760 : ∀ i : Fin 32, refOK localPhase2 refs2 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1792 : ∀ i : Fin 32, refOK localPhase2 refs2 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1824 : ∀ i : Fin 32, refOK localPhase2 refs2 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1856 : ∀ i : Fin 32, refOK localPhase2 refs2 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1888 : ∀ i : Fin 32, refOK localPhase2 refs2 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1920 : ∀ i : Fin 32, refOK localPhase2 refs2 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1952 : ∀ i : Fin 32, refOK localPhase2 refs2 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1984 : ∀ i : Fin 32, refOK localPhase2 refs2 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_2016 : ∀ i : Fin 32, refOK localPhase2 refs2 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 2048) : refOK localPhase2 refs2 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked2_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked2_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked2_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked2_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked2_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked2_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked2_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked2_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked2_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked2_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked2_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked2_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked2_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked2_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked2_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked2_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked2_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked2_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked2_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked2_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked2_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked2_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked2_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked2_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked2_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked2_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked2_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked2_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked2_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked2_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked2_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked2_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨73,36,896,64⟩
def refs3 : Array ℕ := #[0x5120511051005100c8c00070007000600050004000400030002000200010000,0xc92051805180c910c910516051505150c900c8f051405130c8e0c8d0c8d0512,0xc9c0c9c0c9b0c9b0c9a0c990c990c980c970c970c96051d0c950c94051b0c93,0xca60ca60ca50ca50ca40ca30ca3052a0ca20ca10ca10ca00c9f0c9e0c9e0c9d,0xcb20cb10cb00caf0cae0cae05360cad0cac0cab0cab0caa0ca90ca80ca80ca7,0x5400cbc0cbc0cbb0cba0cb90cb90cb80cb80cb70cb60cb60cb50cb40cb40cb3,0x5480cc30cc30cc20cc20cc10cc10cc10cc00cc00cc005430cbf0cbe0cbd0cbd,0x54c054c0cc60cc60cc60cc6054b054b0cc5054a054a054a054a0cc40cc40cc4,0x5a005a005a005a005900590059005900590cc80cc70cc70cc70cc7054c054c,0x54d054d0cc90cc90cc90cc90cc90cc90cc90cc90cc90cc90cc9005a005a005a,0x5e005e005e005c054e054e054e054e054e054d054d054d054d054d054d054d,0x6300640cca00620062006200620060006000600060005f054f054f054f005e,0x6e006e006e0ccb006d006c006c006a006a006a006a00680068006700660065,0x55200790079007700770ccc0075055100740550055000720072007200700070,0xcd10085055500830cd00cd005540ccf007f0cce007d0ccd007c055305530552,0x55b0cd50cd50cd4008f0cd30cd3055a008b05590cd205580558055705570556,0xa000a00cda009e0cd9009b009b0099055d0098055c0cd800960cd700940cd6,0xaf0cdd00ad00ac00ab00aa00aa00a8055f00a600a60cdc00a400a40cdb055e,0xcdf00b900b80cde00b700b600b600b500b400b300b300b300b200b100b100b0,0xce50ce40ce305630ce20ce10562056200bf0ce00ce0056100bc0560056000ba,0xcee0ced0cec0cec0ceb0cea0cea05690ce90ce80ce70ce70ce6056605660565,0xcf80cf70cf70cf60cf60cf50cf40cf30cf20cf20cf10cf10cf00cef0cef0cee,0xd010d010d000cff0cfe0cfe0cfd0cfd0cfc0cfc0cfb0cfb0cfa0cf90cf90cf9,0xd0a0d0a0d090d090d090d080d080d070d070d060d050d050d040d030d020d02,0xd130d120d110d110d100d100d100d0f0d0f0d0e0d0e0d0d0d0d0d0c0d0b0d0b,0xd1b0d1b0d1b059e0d1a0d1a0d190d190d180d170d170d160d160d150d150d14,0x5a605a605a605a505a50d210d200d200d1f0d1f0d1f0d1e0d1e0d1d0d1c0d1c,0xd2405aa05aa05aa05a905a905a90d230d2305a80d220d220d2205a705a705a7,0xd2a0d2a0d2a0d290d270d280d270d260d260d260d2605ad0d250d250d240d24,0xd2f0d2f0d2e0d2e0d2e0d2d0d2c0d2c0d2c0d2c0d2b0d2b0d2b0d2b0d2b0d2a,0xd350d360d350d340d340d340d330d330d320d320d320d310d310d300d300d2f,0xd3e0d3e0d3e0d3d0d3c0d3c0d3c0d3b0d3b0d3a0d3a0d390d390d390d380d37,0x5d10d470d470d460d460d450d450d440d430d430d430d420d410d410d400d3f,0x5d805d805d70d4d0d4d05d605d60d4c05d50d4b0d4a0d4a05d40d490d4805d1,0x14e05de014c0d5105dd014a0d50014905dc05dc05db05da05da0d4f0d4e05d9,0x15c015c015b015a015901580156015601550154015401530d520151015005df,0x1680168016701660165016401640164016301620162016101600d53015e015d,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x185018401830183018201810180017f017e017d017c017c017b017a01790178,0x1920d550d540190018f018e018d018c018c018b018a01890188018701870186,0xd5d0d5c0d5c05e10d5b0d5a0d5901980d5805e005e00d570d57019401940d56,0xd650d650d640d640d640d630d630d620d620d610d6005e30d5f0d5e0d5e0d5e,0xd6c0d6c0d6b0d6b0d6b0d6a0d6a0d6a0d690d690d690d680d680d670d660d66,0xd740d730d720d720d710d710d710d710d700d700d6f0d6f0d6e0d6e0d6d0d6c,0xd7a0d790d780d780d780d780d770d770d770d760d760d750d750d750d750d74,0xd7e0d7e0d7d0d7d0d7d05fd05fd05fc05fc05fc0d7c0d7b0d7b0d7b0d7a0d7a,0xd850d850d840d830d830d830d820d820d810d810d810d800d800d800d7f0d7e,0xd8d0d8c0d8c0d8b0d8b0d8a0d890d890d890d880d880d870d870d870d860d86,0xd960d950d950d940d930d930d930d920d920d910d900d8f0d8f0d8e0d8d0d8d,0xda10da10da00d9f0d9e0d9d0d9d0d9c0d9b0d9a0d9a0d990d980d980d970d96,0xdac0dac0dab0dab0daa0daa0da90da80da70da70da60da50da40da40da30da2,0xdb80db80db70db70db60db50db40db30db30db20db10db00daf0dae0dae0dad,0xdc50dc50dc40dc30dc20dc10dc00dbf0dbe0dbe0dbd0dbd0dbc0dbb0dba0db9,0xdce0dcd0dcd064606450645064406430dcc0dcb0dca0dc90dc80dc70dc70dc6,0x225022502240223022202220221021f021f021e021e0dcf0649064806470219,0x64d0dd30231064c022f022f064b022c064a0dd2022902290dd1022702270dd0,0xddb0dda06520dd906500dd8023d0dd7023b0dd60dd502380dd4064f064e0233,0xde10de00de0065d0ddf065b065b065a0dde06580ddd06560ddc065406540654,0x6670deb0dea0de90de806630de706620de606610de506600de40de30de20de1,0xdf2066f0df1066e066e066d066d0df0066c0def066a0dee06690ded0ded0dec,0x27a067606750675067406740df6067306730672067206720df50df40df30670,0x28002800280027f027e027e027e0679027c027d027c0678027b067706770677,0x288028802880287028702860285028402840284028302830283028202810280,0x28a028a028a028a028a028a028a028a028a028a028902890289028802880288,0x28d028d028d028c028c028c028b028b028b028b028b028b028b028b028a028a,0xdfc0dfb0dfa0dfa0dfa02920df90df90df902900df80df70df7028d028d028d,0xe020e02029d0e010e010e000dff0dff067d0dfe0dfe067c0dfd0dfd067b0dfc,0xe0a068706870e090e080e0806850e07068406840e060e050e040e0306810e02,0xe130e120e110e1006900e0f068e0e0e068c0e0d0e0d0e0c0e0c068a0e0b0689,0x69b0e1c0e1c0e1b0e1a06980e1906970e1806960e1706950e160e150e150e14,0xe260e2602cf0e250e240e230e230e220e21069f069f0e200e1f0e1e069c0e1d,0xe2f06a906a90e2e0e2d06a80e2c0e2b06a70e2a0e2a0e290e2806a406a40e27,0x2e80e3302e602e502e406ad0e3202e106ac06ac0e3102df06ab0e3002dd06aa,0x2f202f102f10e350e3406ae06ae02ed02ed02ec02eb02eb02ea02e902e902e9,0xe380e370e370e3606b706b606b506b406b406b306b206b206b106b006af02f3,0xe430e420e410e400e3f0e3f0e3e0e3e0e3d0e3c06be0e3b0e3a0e3a0e390e39,0xe4f0e4e0e4e0e4d0e4c0e4b0e4a0e490e490e480e480e470e460e460e450e44,0xe5d0e5c0e5b0e5b0e5a0e5a0e590e580e570e560e550e540e530e520e510e50,0xe680e670e660e660e650e650e640e630e630e620e620e610e600e5f0e5f0e5e,0xe720e720e710e700e700e6f0e6e0e6e0e6d0e6c0e6c0e6b0e6a0e6a0e690e68,0xe7c0e7b0e7b0e7a0e7a0e790e780e770e770e760e760e750e750e750e740e73,0x70207010e810e810e810e800e800e800e7f0e7f0e7f0e7e0e7e0e7e0e7d0e7d,0xe840e830e830e830e8307050e82070507050703070307030703070207020702,0xe8a0e890e880e880e880e880e880e870e870e870e870e860e860e860e850e84,0xe9107120e9007120e8e0e8e0e8f0e8e0e8d0e8c0e8c0e8c0e8b0e8b0e8b0e8a,0x719071907180e950e950e940e940e9407150e930e930e920e920e920e910e91,0x369071f071f03680e99071e071d0e980e98071c0e97071b071b071b0e960e96,0x37503740373037203720371037103700370036f036e036d036c036b036b0720,0x38103800380037f037e037d037c037b037b037a037a03790378037703760376,0x38f038e038d038c038b038b038a038903880387038603850384038403830382,0x39e039d039c039b039a03990398039703960396039503940393039203910390,0x3ab03aa03a903a803a703a60e9b03a403a303a303a303a203a103a00e9a039f,0x3b903b703b70e9d072103b40e9c03b303b103b103b003ae03ae03ad03ac03ac,0xea30ea2072503c30ea10724072307230ea003be03be0e9f03bb0e9e07220722,0xeac0eab0eab0eaa0ea90ea9072a0ea80ea70ea60ea607280ea50ea407270727,0xeb50eb40eb40eb40eb30eb20eb20eb20eb10eb00eaf0eae0eae0ead0ead0eac,0xebe0ebe0ebd0ebd0ebd0ebc0ebc0ebb0ebb0eba0eba0eb90eb80eb70eb60eb6,0xec70ec60ec50ec40ec40ec30ec30ec30ec20ec20ec10ec10ec10ec00ec00ebf,0xecf0ece0ece0ecd0ecd0ecd0ecc0ecb0ecb0ecb0eca0ec90ec90ec90ec80ec7,0x7550755075507540ed30ed30ed30ed20ed20ed20ed10ed10ed00ed00ed00ed0,0xed70ed70ed707580758075807570757075607560ed6040304030ed50ed40ed4,0xedf0ede0ede0edd0edd0edc0edc0edc0edb0edb0edb0eda0eda0ed90ed80ed8,0xee70ee70ee60ee50ee50ee50ee50ee40ee30ee20ee20ee20ee10ee10ee00edf,0xeef0eef0eee0eed0eed0eed0eed0eec0eec0eeb0eeb0eea0ee90ee90ee90ee8,0xef70ef70ef60ef50ef40ef40ef40ef30ef30ef20ef20ef10ef10ef10ef00ef0,0xf040f040f030f020f010f000eff0efe0efd0efc0efb0efa0ef90ef90ef80ef8,0x78b0f0f0f0e0f0d0f0c0f0c0f0b0f0a0f090f080f080f070f070f060f060f05,0xf150f14079307920f130f13079107900f12078f078f078e0f110f110f10078b,0x79904520f1a07980f19079707970f18044c044c0f17079607960f160f160795,0x45f045e045e045d045c045c045b045a0f1b0458045804570456045504540453,0x46d079a0f1d046b046a0469046904670f1c0465046504630463046204610460,0x47b0f22047a0f2104790f200477047704750f1f0473079b04710f1e046f046f,0xf25079e079e048804880486079d0484079c048204820f240480047e047e0f23,0x498079f04960495049504930493049104910490048f048f048d048d048b048b,0x4a004a0049f049f049e049d049d049c049c07a1049b049a049a0499049907a0,0x4a804a80f290f280f2804a604a604a60f2704a504a504a40f2604a304a204a2,0xf2f0f2e0f2e0f2e0f2e0f2d0f2c0f2c0f2c04ab04ab04ab0f2b0f2a0f2a0f2a,0xf310f310f310f310f310f310f310f300f300f300f300f300f300f2f0f2f0f2f,0x7a707a707a704b904b904b904b904b804b804b80f3304b804b80f330f320f31,0xf370f360f3607ab07ab07ab07a80f350f350f340f340f340f3407a707a707a7,0xf3c0f3c0f3c0f3b0f3b0f3b07af07af0f3a0f390f390f3907ad07ad0f380f37,0xf450f440f430f420f410f410f400f400f3f0f3f0f3f0f3e0f3e0f3e07b30f3d,0xf4d0f4d0f4c0f4b0f4a0f4a0f4a0f490f490f480f480f480f470f470f460f45,0xf590f580f570f570f560f550f550f540f540f530f520f520f510f500f4f0f4e,0xf660f650f640f630f630f620f610f600f5f0f5e0f5e0f5d0f5c0f5c0f5b0f5a,0xf710f700f700f6f0f6e07e30f6d0f6d0f6c0f6b0f6a0f690f680f680f670f67,0xf790f780f780f770f760f750f7507eb07ea07ea0f740f730f730f720f7207e7,0x50f050e050d050c050b050b050a07f107f007f007ef07ee07ee07ed0f79]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1024 : ∀ i : Fin 32, refOK localPhase3 refs3 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1056 : ∀ i : Fin 32, refOK localPhase3 refs3 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1088 : ∀ i : Fin 32, refOK localPhase3 refs3 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1120 : ∀ i : Fin 32, refOK localPhase3 refs3 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1152 : ∀ i : Fin 32, refOK localPhase3 refs3 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1184 : ∀ i : Fin 32, refOK localPhase3 refs3 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1216 : ∀ i : Fin 32, refOK localPhase3 refs3 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1248 : ∀ i : Fin 32, refOK localPhase3 refs3 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1280 : ∀ i : Fin 32, refOK localPhase3 refs3 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1312 : ∀ i : Fin 32, refOK localPhase3 refs3 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1344 : ∀ i : Fin 32, refOK localPhase3 refs3 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1376 : ∀ i : Fin 32, refOK localPhase3 refs3 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1408 : ∀ i : Fin 32, refOK localPhase3 refs3 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1440 : ∀ i : Fin 32, refOK localPhase3 refs3 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1472 : ∀ i : Fin 32, refOK localPhase3 refs3 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1504 : ∀ i : Fin 32, refOK localPhase3 refs3 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1536 : ∀ i : Fin 32, refOK localPhase3 refs3 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1568 : ∀ i : Fin 32, refOK localPhase3 refs3 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1600 : ∀ i : Fin 32, refOK localPhase3 refs3 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1632 : ∀ i : Fin 32, refOK localPhase3 refs3 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1664 : ∀ i : Fin 32, refOK localPhase3 refs3 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1696 : ∀ i : Fin 32, refOK localPhase3 refs3 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1728 : ∀ i : Fin 32, refOK localPhase3 refs3 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1760 : ∀ i : Fin 32, refOK localPhase3 refs3 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1792 : ∀ i : Fin 32, refOK localPhase3 refs3 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1824 : ∀ i : Fin 32, refOK localPhase3 refs3 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1856 : ∀ i : Fin 32, refOK localPhase3 refs3 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1888 : ∀ i : Fin 32, refOK localPhase3 refs3 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1920 : ∀ i : Fin 32, refOK localPhase3 refs3 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1952 : ∀ i : Fin 32, refOK localPhase3 refs3 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_1984 : ∀ i : Fin 32, refOK localPhase3 refs3 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_2016 : ∀ i : Fin 32, refOK localPhase3 refs3 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 2048) : refOK localPhase3 refs3 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked3_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked3_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked3_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked3_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked3_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked3_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked3_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked3_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked3_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked3_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked3_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked3_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked3_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked3_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked3_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked3_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked3_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked3_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked3_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked3_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked3_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked3_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked3_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked3_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked3_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked3_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked3_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked3_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked3_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked3_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked3_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked3_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨109,37,896,64⟩
def refs4 : Array ℕ := #[0xf7b0511051005100c8c0f7a0f7a000600050004000400030002000200010000,0xf810f800f800f7f0c910f7e0f7d0f7d0c900c8f0c8f0f7c0c8e0c8d0c8d0f7b,0xf8a0f8a0f890f890f880f870f870f860f850f850f840c960f830c940c940f82,0xf950f950f940f930f920f910f910f910f900f8f0f8e0f8d0ca00f8c0f8c0f8b,0xf9d0f9d0f9c0f9c0f9b0f9b0f9b0f9a0f9a0f990f990f980f970f970ca90f96,0xfa50fa40fa40fa40fa30fa30cba0fa20fa10fa00fa00cb70f9f0f9e0f9e0f9e,0xcc40fac0fac0fac0cc30fab0faa0faa0fa90fa80fa80fa80fa70fa70fa60fa5,0xcc70cc70fb00faf0faf0faf0faf0cc60fae0fae0cc50cc50cc50fad0fad0fad,0xcc90cc9005a005a005a005a005a005a005a0cc80cc80cc80cc80cc80cc70cc7,0xfb20fb20fb10fb10fb10fb10cc90cc90cc90cc90cc90cc90cc90cc90cc90cc9,0x5e005e005e054e054e054e054e054e054e054d054d054d054d0fb2054d0fb2,0x630064006300620062006200620060006000600060005f054f054f054f005e,0xfb40fb4006e0ccb0ccb006c006c0fb3006a006a006a00680068006700670065,0x5520fb90fb90fb80fb80ccc0ccc055105510fb705500fb6007200720fb50070,0xcd10cd10fbf05550fbe0cd00fbd0ccf0ccf0cce0cce0fbc0ccd0fbb05530fba,0xfc70cd50cd50fc60cd40cd30cd30fc50fc40fc30cd20fc205580fc10fc10fc0,0xfcb00a00cda0cda0cd90fca009b0fc9055d055d0fc80cd80cd80cd70cd70cd6,0xaf0cdd00ad00ac00ac00aa00aa0fcd055f0fcc00a60cdc00a400a40cdb055e,0xcdf00b900b80cde00b700b60fce00b500b400b300b300b300b200b100b100b0,0xce50fd40fd30ce20ce20ce105620fd20fd10ce00ce00fd00fcf056005600cdf,0xfde0fdd0fdc0fdc0fdb0fda0fda0ce90ce90fd90fd80fd80fd70fd60fd60fd5,0xfe80fe70fe70fe60fe60fe50fe40fe30fe20fe20fe10fe10fe00fdf0fdf0fde,0xff10ff10ff00fef0fee0fee0fed0fed0fec0fec0feb0feb0fea0fe90fe90fe9,0xffb0ffb0ffa0ffa0ffa0ff90ff80ff70ff70ff60ff50ff50ff40ff30ff20ff2,0x1006100610051004100310031002100110000fff0fff0fff0ffe0ffd0ffd0ffc,0x100d100d100c100c100b100b100b100a10091009100810080d18100710071007,0xd230d220d220d2205a7101310131012101210120d2110111010100f100e100d,0x1017101710170d250d250d250d241016101505aa101510151014101410140d23,0x101d101d101d101c101a101b101a101a10191019101910191018101810181017,0x1023102310221022102110211020102010201020101f101f101f101f101f101e,0x1029102a10291028102810281027102710261026102510241024102410241023,0x103410331033103210311031103110301030102f102f102e102d102d102c102b,0x103d0d47103c103b103b0d450d45103a10391039103910381037103710361035,0x5d805d810410d4d0d4d104010400d4c0d4b0d4b0d4a103f103e0d490d48103d,0x5de05de014c0d5105dd0d500d50014905dc05dc104405da10430d4f0d4e1042,0x15c1046015b015a015901580156015601550154104501530d520151015005df,0x1680168016701660165016401640164016301620162016101600d53015e015d,0x17701760175017401730172017101710170016f016e016d016c016b016a0169,0x185104701830183018201810180017f017e017d017c017c017b017a01790178,0xd550d550d54104b018f104a1049018c1048018b018a01890188018701870185,0xd5d105110510d5b0d5b1050104f0d580d58104e104e0d57104d104c104c0d56,0x105910591058105810581057105710561056105510540d5f1053105210521052,0x10601060105f105f105f105e105e105e105d105d105d105c105c105b105a105a,0x1066106610651065106410641064106410631063106310631062106210611060,0xd7c106d106d106c106c106c106b106a106a1069106910681068106810681067,0x1070107010700d7f0d7f0d7f0d7e0d7e0d7d0d7d106f106f106e106e106e0d7c,0x10771077107610761075107510750d8410741074107310731072107210711071,0x1082108110801080107f107e107d107c107c107c107b107a1079107910791078,0x1089108810871087108610861086108510851085108410841084108310831083,0x109310931092109110901090108f108e108d108c108c108c108b108b108a1089,0x109b109b109a109a109910991098109810971097109610961095109510941094,0x10a610a610a510a510a410a310a310a210a110a0109f109e109d109d109d109c,0x10b310b310b210b110b010af10ae10ad10ac10ac10ab10ab10aa10a910a810a7,0xdce0dcd0dcd064610b910b910b80dcc0dcc0dcb0dca10b710b610b510b510b4,0x225022502240223022202220221021f021f021e021e0dcf06490648064710ba,0x64d0dd30dd3064c10bd022f064b10bc064a0dd210bb02290dd1022702270dd0,0x10c20dda10c10dd910c00dd80dd80dd70dd70dd60dd50dd50dd410bf064e10be,0xde110cc10cc10cb0ddf10ca10ca10c910c810c710c610c510c410c310c30654,0xdec10d30dea10d20de80de810d10de70de60de610d00de50de410cf10ce10cd,0xdf20df210d90df10df110d810d80df00df00def10d710d60dee10d50ded10d4,0x27a067606750675067406740df60df6067310db10db067210da0df40df30df3,0x28002800280027f027e027e027e0679027c027d027c0678027b067706770677,0x288028802880287028702860285028402840284028302830283028202810280,0x28a028a028a028a028a028a028a028a028a028a028902890289028802880288,0xdf7028d028d028c028c028c028b028b028b028b028b028b028b028b028a028a,0x10e110e010df10df0dfa0dfa10de10de0df90df910dd10dc0df70df70df70df7,0x10e710e710e710e610e610e510e410e40dff10e310e30dfe10e210e20dfd10e1,0x10f010f00e0a10ef10ee10ee0e0810ed10ed0e0710ec10eb10ea10e90e0410e8,0xe1410f70e1210f60e1010f510f510f410f410f310f310f210f20e0c10f110f1,0xe1d11011101110010ff0e1a10fe0e1910fd0e1810fc10fc10fb10fa10f910f8,0x110a110a0e2611090e2411081108110711060e210e211105110411030e1e1102,0xe2f110e110e0e2e0e2d0e2d110d0e2b0e2b0e2a0e2a110c0e28110b110b0e27,0x2e80e33111102e502e406ad0e32111006ac06ac0e310e3106ab0e300e30110f,0x1113111211120e350e3406ae06ae02ed02ed02ec02eb02eb02ea02e902e902e9,0x111e0e370e370e36111d111c111b111a111a1119111811181117111611151114,0x112a1129112811271126112611251125112411231122112111201120111f111f,0x11351134113411341133113211311130112f112e112e112d112c112c112b112b,0x1142114111401140113f113f113e113e113d113c113b113a1139113811371136,0x114c114b114a114a114911491148114711471146114611461145114411431143,0x115a115911581157115611551154115411531152115211511150114f114e114d,0x11611160116011600e7c115f115e115d115d0e780e78115c115b115b115b115a,0x703070311661166116511651165116511641164116411641163116311621162,0x11691169116911690e840e8411680e840e831167116711670e820e820e820e82,0x116f116e116d116d116d116d116d116c116c116c116c116c116c116c116b116a,0x11750e901174117411721172117311721171117011701170116f116f116f116f,0x117a117a11790e950e951178117811780e930e93117711761176117611751175,0x369071f071f03680e99071e071d0e980e98071c0e97071b071b117b0e960e96,0x37503740373037203720371037103700370036f036e036d036c036b036b0720,0x38103800380037f037e037d037c037b037b037a037a03790378037703760376,0x38f038e038d038c038b038b038a038903880387038603850384038403830382,0x117d039d117c039b039a03990398039703960396039503940393039203910390,0x3ab03a903a903a803a703a60e9b03a403a303a303a303a203a203a00e9a039f,0x118103b711800e9d07210e9c0e9c03b303b103b1117f03ae03ae03ad03ac117e,0xea3118711860ea10ea11185118411840ea0118311830e9f0e9e0e9e07221182,0x1190118f118f118e118d118d0ea8118c118b118a118a0ea50ea5118911881188,0x1199119811981198119711961196119611951194119311921192119111911190,0x11a211a211a111a111a111a011a0119f119e119d119d119d119c119b119a119a,0x11aa11a811a911a811a711a611a611a611a511a511a411a411a411a311a311a3,0x11b211b111b111b111b011b011af11af11ae11ae11ad11ad11ac11ac11ab11ab,0xed60ed60ed60ed511b711b611b611b611b511b511b411b411b311b311b311b2,0x11bb11bb11ba11ba11ba0ed80ed80ed80ed70ed711b90758075811b811b811b8,0x11c311c211c211c111c011c011c011c011bf11bf0edd11be11bd11bd11bc11bc,0x11cb11ca11c911c811c711c711c711c711c611c611c611c611c511c511c411c3,0x11d311d311d211d111d011d011d011cf11cf11ce11ce11ce11cd11cc11cc11cc,0x11dd11dd11dc11db11da11da11da11d911d811d711d711d611d611d611d511d4,0x11e611e611e511e411e311e311e211e211e111e111e011e011df11df11de11de,0x11f211f111f011ef11ee11ee11ed11ed11ec11eb11eb11ea11ea11e911e811e7,0xf1511fc11fb11fa0f1311f911f80f1211f711f611f611f511f411f411f311f2,0x7990f1a0f1a07980f19079712000f18044c11ff0f17079611fe0f160f1611fd,0x45f045e045e045d045c045c045b045a0f1b0458045804570456045504540799,0x1202079a0f1d046b12010469046904670f1c0465046504630463046204610461,0x47b0f22047a0f2104790f201206047704750f1f1205079b12040f1e1203046f,0xf25079e079e048804880486079d1209079c120804820f2404801207047e0f23,0x498079f0496049504950493049304910491120b048f048f048d048d120a048b,0x4a004a0049f049e049e049d120c049c049c049b049b049a049a049904990498,0xf290f290f290f280f280f270f270f270f2704a5120e0f260f2604a304a2120d,0x1213121212121212121212111210121012100f2b0f2b0f2b0f2b0f2a120f120f,0x12150f320f320f320f320f320f32121412141214121412141214121312131213,0xf340f340f340f3407a707a707a707a707a707a7121604b904b9121612151215,0x12190f380f380f380f380f360f36121812171217121712170f350f350f350f35,0x121e121e121e121d121d121d121c121c121b121b121b121b0f3a0f3a121a1219,0x122812271226122612251225122412241223122312231222122112211220121f,0x1230122f122f122e122d122d122d122c122c122b122b122b122a122a12291228,0x1239123812381238123712361236123512351234123412341233123312321231,0x12461245124512441243124212411240123f123e123e123d123c123b123a123a,0x1250124f124f124e124d0f6e124c124c124b124a124a12491248124812471247,0xf790f780f780f770f760f750f7512561255125512541253125312520f721251,0x50f050e050d050c050b050b050a07f107f007f007ef07ee07ee07ed0f79]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1024 : ∀ i : Fin 32, refOK localPhase4 refs4 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1056 : ∀ i : Fin 32, refOK localPhase4 refs4 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1088 : ∀ i : Fin 32, refOK localPhase4 refs4 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1120 : ∀ i : Fin 32, refOK localPhase4 refs4 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1152 : ∀ i : Fin 32, refOK localPhase4 refs4 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1184 : ∀ i : Fin 32, refOK localPhase4 refs4 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1216 : ∀ i : Fin 32, refOK localPhase4 refs4 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1248 : ∀ i : Fin 32, refOK localPhase4 refs4 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1280 : ∀ i : Fin 32, refOK localPhase4 refs4 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1312 : ∀ i : Fin 32, refOK localPhase4 refs4 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1344 : ∀ i : Fin 32, refOK localPhase4 refs4 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1376 : ∀ i : Fin 32, refOK localPhase4 refs4 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1408 : ∀ i : Fin 32, refOK localPhase4 refs4 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1440 : ∀ i : Fin 32, refOK localPhase4 refs4 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1472 : ∀ i : Fin 32, refOK localPhase4 refs4 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1504 : ∀ i : Fin 32, refOK localPhase4 refs4 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1536 : ∀ i : Fin 32, refOK localPhase4 refs4 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1568 : ∀ i : Fin 32, refOK localPhase4 refs4 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1600 : ∀ i : Fin 32, refOK localPhase4 refs4 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1632 : ∀ i : Fin 32, refOK localPhase4 refs4 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1664 : ∀ i : Fin 32, refOK localPhase4 refs4 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1696 : ∀ i : Fin 32, refOK localPhase4 refs4 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1728 : ∀ i : Fin 32, refOK localPhase4 refs4 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1760 : ∀ i : Fin 32, refOK localPhase4 refs4 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1792 : ∀ i : Fin 32, refOK localPhase4 refs4 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1824 : ∀ i : Fin 32, refOK localPhase4 refs4 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1856 : ∀ i : Fin 32, refOK localPhase4 refs4 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1888 : ∀ i : Fin 32, refOK localPhase4 refs4 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1920 : ∀ i : Fin 32, refOK localPhase4 refs4 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1952 : ∀ i : Fin 32, refOK localPhase4 refs4 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_1984 : ∀ i : Fin 32, refOK localPhase4 refs4 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_2016 : ∀ i : Fin 32, refOK localPhase4 refs4 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 2048) : refOK localPhase4 refs4 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked4_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked4_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked4_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked4_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked4_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked4_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked4_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked4_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked4_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked4_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked4_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked4_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked4_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked4_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked4_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked4_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked4_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked4_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked4_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked4_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked4_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked4_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked4_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked4_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked4_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked4_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked4_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked4_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked4_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked4_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked4_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked4_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨73,73,960,64⟩
def refs5 : Array ℕ := #[0x5120511051005100c8c00070007000600050004000400030002000207f20000,0xc92051805180c910c910516051505150c900c8f051405130c8e0c8d0c8d0512,0xc9c05230c9b0c9b0c9a0c990c990c980c970c97051d051d0c950c94051b0c93,0xca6052f0ca50ca50ca40ca30ca3052a0ca20ca10ca10ca00c9f0c9e0c9e0c9d,0xcb10cb10cb00caf0cae053605360cad0cac0cab12570caa0ca90ca80ca80ca7,0x5400cbb0cbb0cbb0cb90cb90cb90cb80cb80cb60cb60cb60cb50cb40cb30cb3,0x5480cc20cc20cc205460cc10cc105450cc00543054305430cbe0cbe0cbd0540,0x5512580cc60cc6054b054b054b0052054a054a0549054905490cc405480548,0x7fc07fc07fc07fc07fc07fb07fb07fb07fb125a1259054c054c12591259054c,0x125c125c125b125b125b125b125b125b125b125b125b125b125b07fc07fc07fc,0x7ff07ff07ff07fe07fe07fe125d125d125d125c125c125c125c125c125c125c,0x8060806080608050805080508050802080208030802080108010801125e07ff,0x12601260080e125f080d080c080c080b080b080b080b08090809080808080807,0x126812671266126508171264126412631263081308131262081108111261080f,0x12700825126f0823126e126e126d126c081f126b126b126a126a126912691268,0x127b127a12791278082f1277082d127612751274127412731273127212721271,0x12831283083d083d083b12821282128112800838127f127e127e127d127d127c,0x84c084c084a084908490847084612880844128712871286128508411284083f,0x128a12890856085608550854085408530852085008500850084f084e084e084d,0x129312921292129112911290128f128f085e128e128d128c085a128b128b0858,0x129e129d129c129c129b129a129a129912991298129712971296129512951294,0x12a912a812a812a712a712a612a512a412a312a312a212a112a0129f129f129e,0x12b412b412b312b212b112b112b012b012af12af12ae12ad12ac12ab12aa12aa,0x12bd12bd12bc12bc12bc12bb12bb12ba12ba12b912b812b812b712b612b512b5,0x12c812c712c712c612c412c512c412c312c212c112c012c012c012bf12be12be,0x12d312d212d112d012cf12cf12ce12ce12cd12cc12cc12cc12cb12ca12c912c9,0x12da08af12d912d912d912d812d712d712d612d612d612d512d512d412d312d3,0x12e012df12df12df12de12de12de12dd12dd12dd12dc12dc12dc08b008b012db,0x12e612e612e512e512e412e412e312e312e312e312e212e212e112e112e012e0,0x12ec12ec12eb12eb12eb12eb12ea12ea12ea12e912e812e812e812e812e712e6,0x12f312f312f312f212f212f212f112f112f012f012ef12ee12ee12ee12ed12ec,0x12fa12fa12fa12f912f812f812f812f712f712f612f612f512f512f512f412f4,0x1305130413041303130313021302130113001300130012ff12fe12fd12fc12fb,0x13111310130f08df130e130d130d130c130b130b130a13091308130713061305,0x8ef131808ed08ed131708eb08eb131608e91315131408e7131308e508e51312,0x8fd08fd131b08fb08fa08f908f808f7131a08f508f508f408f308f108f11319,0x90a090a09090908090709060905090509040903090309020901090008ff08fe,0x9190918091709160915091409130913091209110910090f090e090d090c090b,0x928092709260926092509240923092209210920091f091e091d091c091b091a,0x93509350934093309320931093109300930092f092e092d092c092b092a0929,0x132313221322132113211320131f131e131e131d131d0939131c093709370936,0x132d132d132c132b132b132a132a132913291328132713261326132513251324,0x1334133413331333133313321332133213311331133113301330132f132e132e,0x1339133913391339133813381337133713361336133613361335133513351334,0x133f133e133e133e133e133d133d133d133d133c133b133b133b133b133a1339,0x13451344134313431342134213421341134113411340134013401340133f133f,0x134b134b134b134a134a13491348134813471347134713461346134613451345,0x135413531353135313521351135013501350134f134e134d134d134d134c134c,0x135f135e135e135d135c135b135a135913591358135713571356135513541354,0x136b136b136a136913681367136713661365136413631362136113611360135f,0x13731373137213721371137113701370136f136f136e136e136d136d136c136c,0x137f137f137e137e137d137c137b137a137a1379137813771376137513751374,0x138a138a13891389138813871387138613851385138413841383138213811380,0x9ba139613961395139413941393139213911390138f138e138d138c138c138b,0x9c709c709c609c509c409c409c309c109c109c009c0139a13991398139709bb,0x9d313a113a109d113a009d009cf139f09cd139e139d09cb139c09c909c9139b,0x13b013af13ae13ad13ac13ab13aa13a913a813a713a613a613a513a413a313a2,0x13bc13bb13bb13ba13b913b813b813b713b613b513b413b313b213b113b109e2,0x13ca13c913c913c813c713c613c513c413c313c213c113c013bf13be13bd13bc,0x13d20a0813d113d10a0613d013d013cf13cf13ce13cd13cc13cc13cb13cb13ca,0xa110a100a100a100a0f0a0f0a0e0a0e0a0d13d713d70a0c13d613d513d413d3,0x2940a190294067a0a180a180a180a170a160a160a150a140a130a120a120a12,0xa1e0a1e0a1e0a1e0a1e0a1d0a1c0a1b0a1b0a1b0a1a0a1a0a1a029302930294,0xa210a210a210a210a210a210a210a210a210a210a210a200a200a1f0a1e0a1e,0xa1f0a1f0a1f0a210a210a210a210a210a210a210a210a210a210a210a210a21,0xa270a250a250a250a250a240a230a230a230a220a220a1f0a1f0a1f0a1f0a1f,0x13de13dd13dd13dc13dc13db13da13da13da13d913d913d913d813d80a270a27,0x687068702a90e090e08068506850684068402a413df13df0e030e03068013de,0x13e313e20e1113e113e0068e068e0e0e068c0e0d068b0e0c068a068a06890689,0x13f013ef13ee13ed13ec13ec13eb13ea13e913e813e713e613e513e413e413e3,0x13fe13fe13fd13fc13fb13fa13f913f813f713f613f613f513f413f313f213f1,0x140d140c140b140a1409140814071406140514041403140214011400140013ff,0xa6714140a660a650a640a6414130a611412141214110a5f1410140f0a5d140e,0x141914181417141614150a6e0a6e0a6d0a6d0a6c0a6b0a6a0a690a680a680a68,0x1426142514241423142214211420141f141f141e141d141d141c141b141b141a,0x1433143214311430142f142e142d142d142c142b142a14291428142814271427,0x143f143e143d143d143c143b143a143914381437143714361435143514341434,0x144b144a14491448144714471446144614451444144314431442144214411440,0x1457145614551455145414531452145114511450144f144f144e144d144c144c,0x145f145f145e145d145d145d145c145c145c145b145b145a1459145914581457,0x146814681467146714671466146514641464146314621461146014601460145f,0x14701470146f146f146f146f146e146e146d146d146c146c146b146b146a1469,0x1474147414731473147314731472147214721472147114711471147114701470,0x147b147a14791479147914791479147814781478147714761476147514751474,0x148314821482148214811480147f147f147e147e147e147d147b147b147b147c,0x148b148b148b0add148a14891489148814871487148614851484148414831483,0xae90ae80ae70ae60ae50ae40ae40ae30ae30ae20ae10ae00ae0148c0adf0adf,0xaf50af40af30af20af20af10af00aef0aef0aee0aee0aed0aec0aeb0aeb0aea,0xb020b010b010b000aff0afe0afd0afc0afc0afb0afa0af90af80af70af60af6,0xb100b0f0b0e0b0d0b0c0b0c0b0b0b0a0b090b080b070b060b050b050b040b03,0xb1f0b1e0b1d0b1c0b1b0b1a0b190b180b170b170b160b150b140b130b120b11,0xb2d0b2b0b2b0b2a0b290b280b270b260b250b250b240b230b220b210b200b20,0x149214911490148f0b360b340b340b330b320b32148e0b300b300b2f0b2e148d,0x149d149c149b149a14991498149714971496149514950b3d149414940b3b1493,0x14a914a814a814a714a614a514a414a414a314a214a214a114a0149f149e149e,0x14b214b114b114b114b014af14af14af14ae14ad14ac14ab14ab14aa14aa14a9,0x14bc14bc14bb14bb14bb14ba14ba14b914b814b714b614b514b414b314b314b3,0x14c414c314c314c314c314c214c214c214c114c114c014c014c014bf14be14bd,0x14cd14cc14cb14cb14cb14cb14ca14ca14ca14c914c814c814c714c714c614c5,0xb7e0b7e14d314d314d214d214d114d114d114d014d014cf14ce14ce14cd14cd,0x14d914d914d814d814d814d714d714d614d614d614d514d514d514d514d414d4,0x14e114e114e014df14de14de14de14dd14dd14dd14dc14db14db14da14da14d9,0x14e814e814e714e614e614e514e514e514e414e414e414e314e214e214e114e1,0x14f114f114f014ef14ef14ef14ee14ed14ed14ec14eb14eb14ea14ea14e914e9,0x14f914f814f814f714f614f614f614f514f514f414f414f314f314f314f214f2,0x15021502150215011500150014ff14ff14fe14fe14fd14fd14fc14fc14fb14fa,0x150f150e150e150d150c150b150a150a15091508150815071506150515041503,0x151d151c151c151b151a151a1519151815171516151515141513151215111510,0xbd4152615260bd215250bd0152415230bcd15221521152015200bc8151f151e,0xbe30be20be10be00bdf0bde0bdd0bdc0bdb0bda15270bd90bd70bd70bd60bd4,0xbf1152a0bef0bef0bed15290bec0beb15280be90be90be70be70be60be50be4,0x152e0bfe0bfe0bfc0bfc0bfa152d152d152c0bf70bf7152b0bf50bf40bf30bf3,0x15340c0a0c0a15330c0915320c0715310c05153015300c030c03152f152f0c00,0xc150c140c140c120c120c110c1115380c1015370c0e0c0e15360c0d15350c0c,0xc1f0c1f0c1e0c1e0c1d0c1c0c1c0c1b0c1b15390c190c180c180c170c170c16,0x153d153c153c0c240c24153b153b153b153b0c220c22153a153a0c200c200c20,0x1544154215431543154215411541154115411540154015401540153e153f153e,0x1549154815481548154815481548154715471547154615461546154515441544,0x154a154a0c360c360c360c360c360c350c350c350c350c350c350c3515481549,0x154f154f154f154e154e154e154d154c154c154c154b154b154b154b154a154a,0x155a155a1559155815571557155615551554155315521552155215511550154f,0x15631563156215621561156115601560155f155f155e155d155c155c155b155a,0x156c156c156b156a156915681568156715671566156515651564156415641563,0x1578157715771576157515741574157315731572157115711570156f156e156d,0x1583158215821581158115801580157f157e157e157d157c157b157b157a1579,0x158f158e158e158d158c158c158b158b158a1589158815871586158615851584,0xc84159a159a1599159815971597159615951595159415931593159215911590,0x50d050d050c0c8b0c8b0c8a0c890c880c880c870c860c860c850c84]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1024 : ∀ i : Fin 32, refOK localPhase5 refs5 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1056 : ∀ i : Fin 32, refOK localPhase5 refs5 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1088 : ∀ i : Fin 32, refOK localPhase5 refs5 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1120 : ∀ i : Fin 32, refOK localPhase5 refs5 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1152 : ∀ i : Fin 32, refOK localPhase5 refs5 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1184 : ∀ i : Fin 32, refOK localPhase5 refs5 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1216 : ∀ i : Fin 32, refOK localPhase5 refs5 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1248 : ∀ i : Fin 32, refOK localPhase5 refs5 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1280 : ∀ i : Fin 32, refOK localPhase5 refs5 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1312 : ∀ i : Fin 32, refOK localPhase5 refs5 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1344 : ∀ i : Fin 32, refOK localPhase5 refs5 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1376 : ∀ i : Fin 32, refOK localPhase5 refs5 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1408 : ∀ i : Fin 32, refOK localPhase5 refs5 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1440 : ∀ i : Fin 32, refOK localPhase5 refs5 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1472 : ∀ i : Fin 32, refOK localPhase5 refs5 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1504 : ∀ i : Fin 32, refOK localPhase5 refs5 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1536 : ∀ i : Fin 32, refOK localPhase5 refs5 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1568 : ∀ i : Fin 32, refOK localPhase5 refs5 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1600 : ∀ i : Fin 32, refOK localPhase5 refs5 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1632 : ∀ i : Fin 32, refOK localPhase5 refs5 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1664 : ∀ i : Fin 32, refOK localPhase5 refs5 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1696 : ∀ i : Fin 32, refOK localPhase5 refs5 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1728 : ∀ i : Fin 32, refOK localPhase5 refs5 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1760 : ∀ i : Fin 32, refOK localPhase5 refs5 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1792 : ∀ i : Fin 32, refOK localPhase5 refs5 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1824 : ∀ i : Fin 32, refOK localPhase5 refs5 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1856 : ∀ i : Fin 32, refOK localPhase5 refs5 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1888 : ∀ i : Fin 32, refOK localPhase5 refs5 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1920 : ∀ i : Fin 32, refOK localPhase5 refs5 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1952 : ∀ i : Fin 32, refOK localPhase5 refs5 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_1984 : ∀ i : Fin 32, refOK localPhase5 refs5 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_2016 : ∀ i : Fin 32, refOK localPhase5 refs5 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 2048) : refOK localPhase5 refs5 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked5_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked5_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked5_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked5_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked5_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked5_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked5_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked5_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked5_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked5_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked5_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked5_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked5_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked5_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked5_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked5_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked5_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked5_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked5_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked5_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked5_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked5_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked5_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked5_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked5_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked5_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked5_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked5_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked5_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked5_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked5_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked5_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have hlin : ((2/5:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((151/200:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((73:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((960:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((36:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((36:ℝ)*(Real.pi/2048)) := ⟨hL0_p.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase0 localHeights0
          979956 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_p : φ ∈ Icc ((36:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_p.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase1 localHeights1
          979956 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
    · have hR1_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase2 localHeights2
        979956 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
  · have hR0_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((960:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((896:ℝ)*(Real.pi/2048)) ((960:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((109:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase3 localHeights3
          979956 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
      · have hR2_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2_p hL1_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase4 localHeights4
          979956 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        rcases w with ⟨A, C, hw1, hw2, hw3⟩
        have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
          dsimp [localGrid]; norm_num
        refine ⟨A, C, ?_, ?_, ?_⟩
        · simpa [localGrid] using hw1
        · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
        · simpa [localGrid] using htarget.trans hw3
    · have hR1_g : γ ∈ Icc ((960:ℝ)*(Real.pi/2048)) ((1024:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0_p hR1_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase5 localHeights5
        979956 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
