import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x380038410003,0x380038410004,0x380038410005,0x4f004f420006,0x52004f420107,0x620061430108,0x610061430008,0x640061430109,0x66006143010a,0x72007044010a,0x74007044010b,0x80007d45010c,0x81007d45010d,0x83007d45010e,0x93008946020e,0x95008946020f,0xa00094470210,0xa20094470211,0xac009e480212,0xae009e480213,0xb400a8490213,0xbd00a8490314,0xc600b14a0315,0xc100b14a0216,0xc900b14a0316,0xd100b94b0317,0xd400b94b0318,0xd900c24c0318,0xdb00c24c0319,0xe300ca4d031a,0xe500ca4d031b,0xf200d14e041b,0xf400d14e041c,0xfc00d94f041d,0xfe00d94f041e,0x10300e050041e,0x10500e050041f,0x10c00e7510420,0x10e00e7510421,0x11200ed520421,0x11500ed520422,0x12100f4530522,0x12400f4530523,0x12a00fa540524,0x1300100550525,0x1330100550526,0x1360106560526,0x1410106560627,0x144010c570627,0x147010c570628,0x14d0112580629,0x153011859062a,0x155011859062b,0x158011d5a062b,0x15a011d5a062c,0x15d01235b062c,0x16001235b062d,0x16901235b072d,0x16c01285c072d,0x16e01285c072e]
  | 1 => #[0x171012d5d072e,0x174012d5d072f,0x17601325e072f,0x17901325e0730,0x17b01385f0730,0x18701385f0831,0x18c013d600832,0x182013d600732,0x1910141610833,0x1930141610834,0x1950146620834,0x19a014b630835,0x1a3014b630935,0x1a80150640936,0x1aa0150640937,0x1ad0154650937,0x1af0154650938,0x1b10159660938,0x1b30159660939,0x1b5015e670939,0x1bf015e670a39,0x1c1015e670a3a,0x1c30162680a3a,0x1c50162680a3b,0x1c70166690a3b,0x1d30166690b3c,0x1c90166690a3c,0x1d5016b6a0b3c,0x1d7016b6a0b3d,0x1d9016f6b0b3d,0x1e4016f6b0c3e,0x1e601736c0c3e,0x1e801736c0c3f,0x1f001736c0d3f,0x1f801736c0e3f,0x1f6016f6b0e3f,0x1fa016f6b0f3e,0x1f8016b6a0f3e,0x1f4016b6a0f3d,0x1f8016669103d,0x1f5016669103c,0x1f2016268103c,0x1ef016268103b,0x1ed015e67103b,0x1f1015e67113b,0x1e9015e67103a,0x1eb015966113a,0x1e80159661139,0x1e50154651139,0x1df0150641138,0x1e30150641238,0x1dc014b631237,0x1d60146621236,0x1d10146621235,0x1cf0141611235,0x1c8013d601234,0x1cb013d601334,0x1c401385f1333,0x1bd01325e1332,0x1b6012d5d1331,0x1ae01285c1330,0x1a701235b132f,0x1aa01235b142f,0x1a501235b142e]
  | 2 => #[0x1a2011d5a142e,0x19d011d5a142d,0x19a011859142d,0x195011859142c,0x192011258142c,0x18e011258142b,0x18a010c57142b,0x186010c57142a,0x17d0106561429,0x1800109561529,0x1770109551528,0x16f0109541527,0x16a0108541526,0x1670108531526,0x1620107531525,0x1590106521524,0x15b010e521624,0x156010d521623,0x1500104511523,0x14d010a511622,0x1490108501622,0x1440107501621,0x13b01034f1620,0x13601014f161f,0x13200fe4e161f,0x12d00fc4e161e,0x12800f94d161e,0x12500fb4d171d,0x11f00f94d171c,0x11400ef4c161b,0x11600f24c171b,0x10c00eb4b171a,0x10600e94b1719,0x10100e44a1719,0xfc00e14a1718,0xf200d9491717,0xec00d6491716,0xed00d8491816,0xe200cf481815,0xdd00cb481814,0xd200c2471813,0xcc00be471812,0xc000b3461811,0xbb00af461810,0xae00a445180f,0xa900a145190e,0xa1009944190e,0x9b009444190d,0x96008f44190c,0x87008143190b,0x81007c43190a,0x7b0078431909,0x70006d421909,0x6a0067421908,0x640062421907,0x5f005d421906,0x50004e411a06,0x490048411a05,0x430042411a04,0x3d003d411a03,0x220022401a03,0x180018401a02,0xd000d401a01,0x401a00]
  | 3 => #[0x3f1a00,0x3f1b00,0x3f1b01,0x3f1b02,0x3e1b03,0x3e1b04,0x3e1b05,0x3e1b06,0x3d1b07,0x3d1b08,0x3d1c08,0x3d1c09,0x1300103d1c0a,0x2c00283d1c0b,0x1a00163c1c0c,0x32002c3c1c0d,0x42003b3c1c0e,0x4f00483c1c0f,0x5c00533c1c10,0x5d00553c1d10,0x68005f3c1d11,0x7200683c1d12,0x7c00713c1d13,0x8600793c1d14,0x8f00813c1d15,0x9800893c1d16,0xa100903c1d17,0xa900983c1d18,0xaa00993c1e18,0xb300a03c1e19,0xc300af3d1e1a,0xcb00b53d1e1b,0xd200bb3d1e1c,0xda00c13d1e1d,0xe100c73d1e1e,0xe900cc3d1e1f,0xef00d23e1e1f,0xf800da3e1f20,0xff00df3e1f21,0x10600e43e1f22,0x11300ee3f1f23,0x11a00f33f1f24,0x12100f83f1f25,0x12d0101401f26,0x1360108402027,0x1410110412028,0x13f010d411f28,0x1470115412029,0x152011c42202a,0x159012042202b,0x163012743202c,0x16a012a43202d,0x16d012d44202d,0x174013144202e,0x17a013745212e,0x180013b45212f,0x187013e452130,0x18a0140462130,0x1900143462131,0x1940146472131,0x19a0149472132,0x1a4014e482133,0x1af0157492234,0x1b60159492235]
  | 4 => #[0x1b9015b4a2235,0x1bf015e4a2236,0x1c201604b2236,0x1c501624c2236,0x1cb01644c2237,0x1d401674d2238,0x1d7016c4d2338,0x1e001704e2339,0x1e301714f2339,0x1e901734f233a,0x1ec017550233a,0x1f2017650233b,0x1f4017751233b,0x1f7017952233b,0x1f9017e52243b,0x1ff018052243c,0x200017b53233c,0x202018153243c,0x20b018354243d,0x20d018455243d,0x210018556243d,0x216018656243e,0x218018757243e,0x21b018e57253e,0x21d018e58253e,0x220018f59253e,0x226019059253f,0x22801915a253f,0x22a01925b253f,0x22d01985b263f,0x22f01995c263f,0x22d01935c253f,0x231019a5d263f,0x234019a5e263f,0x236019b5f263f,0x23801a15f273f,0x23501a160273e,0x23701a261273e,0x23101a161273d,0x22b01a161273c,0x23001a762283c,0x22a01a662283b,0x22401a562283a,0x21e01a4622839,0x22001aa622939,0x21901a3622838,0x21a01a8622938,0x21501a7622937,0x20f01a6622936,0x20901a4622935,0x20601a3612935,0x20001a1612934,0x20201a5612a34,0x1fc01a4612a33,0x1fb019f612933,0x1f601a2612a32,0x1f401a0602a32,0x1ee019e602a31,0x1e8019b602a30,0x1e001975f2a2f,0x1da01955f2a2e,0x1d101905e2a2d,0x1d201935e2b2d,0x1cd01905e2b2c]
  | 5 => #[0x1c301885d2a2b,0x1c4018b5d2b2b,0x1be01885d2b2a,0x1b501835c2b29,0x1ad017d5b2b28,0x1a7017a5b2b27,0x19e01745a2b26,0x19801705a2b25,0x195016d592b25,0x190016c592c24,0x1860163582b23,0x1870165582c23,0x1820161582c22,0x178015a572c21,0x16f0153562c20,0x16a014f562c1f,0x1600147552c1e,0x1570140542c1d,0x14d0138532c1c,0x1480134532c1b,0x1480135532d1b,0x13f012d522d1a,0x1380127522c19,0x1350124512d19,0x12f0120512d18,0x12b011c502d18,0x1250117502d17,0x1200113502d16,0x11b010e4f2d16,0x116010a4f2d15,0x10b01004e2d14,0x10100f74d2d13,0xfb00f24d2d12,0xf600ed4c2d12,0xf000e84c2d11,0xeb00e34b2d11,0xe500de4b2d10,0xda00d44a2d0f,0xda00d44a2e0f,0xd500cf4a2e0e,0xc900c4492e0d,0xbd00b9482e0c,0xb700b4482e0b,0xab00a8472e0a,0xa300a0462e0a,0x9d009b462e09,0x980096462e08,0x8f008d452e08,0x8a0088452e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422f03,0x3a0039412f02,0x380038412e01,0xf000f402f01,0x402f00,0x3f2f00,0x3e2f01,0x3d2f01,0x3d2f02,0x3c2f03,0x3b2f04]
  | 6 => #[0x3b2f05,0x3a2f05,0x3a2f06,0x392f07,0x392f08,0x383008,0x383009,0x37300a,0x37300b,0x36300c,0x35300d,0x34300e,0x34300f,0x333010,0x333011,0x323012,0x313013,0x313014,0x303014,0x303015,0x303115,0x2f3116,0x2f3117,0x2e3117,0x2e3118,0x2e3119,0x2d311a,0x2f00242d311b,0x36002a2c311c,0x5200442c311d,0x5700482b311e,0x6c005b2b311f,0x71005f2a3120,0x82006f2a3121,0x92007e2a3122,0x890076293222,0x980084293223,0xa5008e293124,0xa70090293224,0xb4009c293225,0xab0094283225,0xb900a0283226,0xc500ab283227,0xca00af273228,0xd600b9273229,0xe200c327322a,0xed00cd27322b,0xf800d627322c,0x10300df27322d,0xfd00da26322d,0x10800e326322e,0x10a00e526332e,0x11400ee26332f,0x11f00f6263330,0x12900ff263331,0x1330107263332,0x13d010e263333,0x1420113273333,0x14b011a273334,0x1550122273335,0x15e0129273336,0x16c0134283337,0x177013d283438,0x1800144283439]
  | 7 => #[0x1850148293439,0x18e014e29343a,0x19201522a343a,0x19a01582a343b,0x19e015b2b343b,0x1a701612b343c,0x1ab01642c343c,0x1b3016a2c343d,0x1b7016d2d343d,0x1c501792e353e,0x1c301762e343e,0x1c9017c2f353e,0x1cc017f30353e,0x1d4018430353f,0x1d8018731353f,0x1db018a32353f,0x1df018d33353f,0x1e2018f34353f,0x1e5019235353f,0x1e8019536353f,0x1ec019737353f,0x1f1019d38363f,0x1ef019a38353f,0x1f401a039363f,0x1ec019b39363e,0x1ef019e3a363e,0x1f201a03b363e,0x1f601a33c363e,0x1ee019e3c363d,0x1f101a13d363d,0x1f401a43e363d,0x1ec019f3e363c,0x1f001a23f363c,0x1f301a440363c,0x1eb01a040363b,0x1ee01a241363b,0x1e901a042363a,0x1ec01a243363a,0x1e5019e433639,0x1e0019c443638,0x1e2019e443738,0x1dc019a453637,0x1dd019c453737,0x1d9019a463736,0x1d10195463735,0x1d40198473735,0x1cd0193473734,0x1c90191483733,0x1c2018c483732,0x1ba0187483731,0x1bd018a493731,0x1b60185493730,0x1af018049372f,0x1b201834a372f,0x1ab017e4a372e,0x1a401794a372d,0x19d01744a372c,0x19901724b372b,0x193016d4b372a,0x18c01684b3729,0x18501634b3728,0x17e015e4b3727,0x17f015f4b3827,0x178015a4b3826]
  | 8 => #[0x17001544b3725,0x17101554b3825,0x16a01504b3824,0x163014a4b3823,0x15d01454b3822,0x156013f4b3821,0x14f013a4b3820,0x14801354b381f,0x142012f4b381e,0x13b012a4b381d,0x13401244b381c,0x129011a4a381b,0x12301154a381a,0x11c010f4a3819,0x116010a4a3818,0x10a00ff493817,0x10400f9493816,0xfd00f4493815,0xf700ee493814,0xeb00e3483813,0xe400dd483812,0xde00d8483811,0xd200cc473810,0xcb00c647380f,0xc500c047380e,0xbe00ba46380e,0xb800b446380d,0xb100ae46380c,0xa300a045380b,0x9d009a45380a,0x8e008c443809,0x880086443808,0x820080443807,0x770076433807,0x710070433806,0x6b006a433805,0x580057423804,0x520052423903,0x400040413903,0x3a003a413802,0x380038413801,0xf000f403901,0x403900,0x3f3800,0x3f3900,0x3e3900,0x3e3901,0x3d3902,0x3d3903,0x3c3904,0x3b3904,0x3b3905,0x3b3906,0x3a3907,0x393907,0x393908,0x383909,0x37390a,0x37390b,0x36390c,0x35390d,0x35390e,0x34390f,0x33390f]
  | 9 => #[0x333910,0x40003323911,0xa0007313912,0x10000b303913,0x15000e303914,0x1a00122f3915,0x1f00152e3916,0x2300182e3917,0x2300182d3917,0x28001b2c3918,0x2c001e2c3919,0x3000212b391a,0x3400242a391b,0x3700262a391c,0x37002629391c,0x3b002929391d,0x3e002b28391e,0x41002d27391f,0x580049273920,0x450036263920,0x60004f263921,0x4e003f253921,0x670056253922,0x7c0069253923,0x6f005c243923,0x82006f243924,0x760063233924,0x890074233925,0x7d0069223925,0x8f007a223926,0x96007f213927,0xa6008e213928,0x9d0085203928,0xad0094203929,0xb300991f392a,0xc200a61f392b,0xba009e1e392b,0xc800ab1e392c,0xc000a31d392c,0xce00b01d392d,0xd500b51c392e,0xe200c11c392f,0xdb00ba1b392f,0xe900c61b3930,0xe200bf1a3930,0xef00cb1a3931,0xe800c4193931,0xf500d0193932,0x10200da193933,0xfc00d4183933,0x10800df183934,0x10200d9173934,0x10f00e4173935,0x11500e9163936,0x12100f3163937,0x11c00ed153937,0x12800f7153938,0x12200f2143938,0x12e00fc143939,0x12900f7133939,0x134010113393a,0x140010a13393b,0x13b010512393b,0x147010e12393c]
  | 10 => #[0x142010a11393c,0x14d011311393d,0x148010e10393d,0x154011810393e,0x158011c11393e,0x164012511393f,0x168012912393f,0x16d012d13393f,0x171013114393f,0x176013515393f,0x16b012d15393e,0x16f013116393e,0x171013217383e,0x174013517393e,0x178013918393e,0x16b012e18383d,0x16e013118393d,0x172013519393d,0x170013219383d,0x165012a19383c,0x16a012e1a383c,0x16e01321b383c,0x164012a1b383b,0x169012f1c383b,0x16d01331d383b,0x163012b1d383a,0x167012f1e383a,0x15d01271e3839,0x162012b1f3839,0x166012f203839,0x15c0128203838,0x161012c213838,0x1570124213837,0x15b0128223837,0x1510120223836,0x1560125233836,0x1510121243835,0x14b011e253834,0x1500122263834,0x146011a263833,0x14b011f273833,0x1410117273832,0x13c0114283831,0x1410118293831,0x1370110293830,0x133010d2a382f,0x13801122b382f,0x12e010a2b382e,0x133010f2c382e,0x12901072c382d,0x12e010c2d382d,0x12501042d382c,0x12001012e382b,0x11c00fe2f382a,0x11b00fc2f372a,0x11800fb303829,0x10d00f1303728,0x11300f6313728,0x10900ee313727,0x10500ec323726,0xfb00e3323725,0x10100e9333725,0xf800e1333724,0xf400df343723]
  | 11 => #[0xf100dc353722,0xe700d4353721,0xe400d2363720,0xdb00c936371f,0xe100d037371f,0xd800c737371e,0xce00bf37371d,0xcc00bd38371c,0xc900bc39371b,0xc000b339371a,0xbe00b23a3719,0xb400a93a3718,0xaa00a03a3717,0xb300a83b3717,0xa900a03b3716,0x9f00963b3715,0x9e00963c3714,0x94008d3c3713,0x8a00843c3712,0x8900833c3612,0x8b00853d3711,0x80007a3d3610,0x7500703d360f,0x7700733e360e,0x6d00693e360d,0x62005f3e360c,0x5700543e360b,0x4b00483e360a,0x52004f3f3609,0x4600453f3608,0x3a00393f3607,0x2c002b3f3606,0x1900193f3605,0x3f3604,0x3f3603,0x3f3602,0x3f3601,0x3f3600,0x3f3504,0x3e3606,0x1400123e3507,0x2c002a3e3508,0x3c003a3e3509,0x4a00483e350a,0x3200303d350a,0x4300403d350b,0x51004e3d350c,0x5e005a3d350d,0x5b00563c350e,0x6700623c350f,0x6500603b3510,0x72006c3b3511,0x7d00773b3512,0x7d00763a3513,0x8900813a3514,0x890080393515,0x94008b393516,0x9f0095393517,0x95008a383417,0xa10096383518,0xab009f383519,0xa10095373419,0xac009f37341a,0xae00a136341b]
  | 12 => #[0xb900aa36341c,0xb100a235341c,0xbb00ac35341d,0xc600b535341e,0xbe00ae34341e,0xc900b734341f,0xcc00b9333420,0xd600c2333421,0xcf00bb323421,0xd900c4323422,0xdd00c7313423,0xe000c9303424,0xeb00d2303425,0xe400cc2f3425,0xef00d52f3426,0xf300d82e3427,0xf500d82d3328,0xff00e12d3329,0xf900db2c3329,0x10300e42c332a,0xfd00de2b332a,0x10800e72b332b,0x10200e12a332b,0x10c00ea2a332c,0x11100ed29332d,0x11500f028332e,0x11a00f327332f,0x12400fa253331,0x11e00f4243331,0x12900fd243332,0x12e0100233333,0x12b00fe233233,0x12600f9223233,0x1310101223234,0x12b00fc213234,0x1360104213235,0x1310100203235,0x13b0108203236,0x13601031f3236,0x140010b1f3237,0x13b01061e3237,0x13601021d3237,0x141010a1d3238,0x13c01051c3238,0x146010e1c3239,0x14101091b3239,0x14c01111b323a,0x145010a1a313a,0x147010d1a323a,0x14a010d19313b,0x145010918313b,0x150011118313c,0x14b010c17313c,0x146010816313c,0x151011016313d,0x14c010c15313d,0x152011014313e,0x14d010b13313e,0x146010312303e,0x151010b12303f,0x14c010711303f,0x147010310303f,0x14400ff102f3f,0x13900f7102f3e]
  | 13 => #[0x12d00ee102f3d,0x12a00ea102e3d,0x13200f2112f3d,0x12f00ef112e3d,0x12400e6112e3c,0x12900eb122e3c,0x11d00e2122e3b,0x12300e7132e3b,0x11700de132e3a,0x11100d9142e39,0x10e00d6142d39,0x10200cc142d38,0x10800d2152d38,0xfc00c8152d37,0xf600c4162d36,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xea00bb182d34,0xdd00b0182d33,0xda00ad182c33,0xd600ac192d32,0xd300a9192c32,0xc6009d192c31,0xcd00a41a2c31,0xbf00981a2c30,0xc700a01b2c30,0xb900941b2c2f,0xb3008f1c2c2e,0xa400821c2c2d,0xad008b1d2c2d,0x9d007d1d2c2c,0x9a00791d2b2c,0xa700861e2c2c,0x9700781e2c2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x54003e242a24,0x3b0028242b23,0x30001f252b22,0x290018252a22,0x252a21,0x1a000c262a21,0x272a20,0x272a1f,0x282a1e,0x292a1e,0x292a1d,0x292a1c,0x2a2a1c,0x2b2a1b,0x2b2a1a,0x2b291a,0x2c2a19,0x2d2a19,0x2d2918,0x2d2917,0x2e2917]
  | 14 => #[0x2f2916,0x2f2915,0x302915,0x302914,0x312914,0x312913,0x322912,0x332911,0x332910,0x342810,0x34290f,0x35290e,0x35280d,0x36280d,0x36280c,0x37280c,0x37280b,0x38280a,0x392809,0x392808,0x3a2808,0x3a2807,0x3b2806,0x3b2805,0x3b2705,0x3c2704,0x3d2703,0x3d2702,0x3e2701,0x3f2700,0x402700,0xe000e402701,0x390039412702,0x3f003e412703,0x560055422704,0x560055422604,0x5c005b422605,0x620060422606,0x6e006d432606,0x740072432607,0x7a0077432608,0x840082442608,0x8a0087442609,0x90008c44260a,0x9e009a45260b,0xa4009f45260c,0xa4009f45250c,0xaa00a545260d,0xb700b146260e,0xbd00b646250f,0xc300bb462510,0xc900c0462511,0xcf00c6472511,0xd500cb472512,0xdb00d0472513,0xe100d5472514,0xe700da472515,0xf300e5482516,0xf800e8482417,0xfe00ed482418,0x10400f2482419,0x10b00f748241a,0x11100fb48241b,0x115010049241b]
  | 15 => #[0x117010048241c,0x122010949241d,0x128010d49241e,0x127010c49231e,0x12e011249241f,0x1340116492420,0x1330114492320,0x1390118492321,0x13f011d492322,0x1460121492323,0x142011d482323,0x14c0125492324,0x14e0125482325,0x1550129482326,0x15b012d482327,0x159012b482227,0x160012e482228,0x1660132482229,0x162012f472229,0x169013347222a,0x16f013647222b,0x176013a47222c,0x17c013d47222d,0x177013746212d,0x17d013a46212e,0x184013d46212f,0x18d0141452131,0x18a013e442131,0x1900141442132,0x191013e432033,0x1980140432034,0x194013e422034,0x19b0141422035,0x19e0141412036,0x1a50144412037,0x19f013d401f37,0x1a90145402038,0x1a2013d3f1f38,0x1a5013d3e1f39,0x1a9013d3d1f3a,0x1a5013b3c1f3a,0x1ac013e3c1f3b,0x1a8013b3b1f3b,0x1a901363a1e3c,0x1a50134391e3c,0x1ac0136391e3d,0x1a80134381e3d,0x1a50132371e3d,0x1ac0134371e3e,0x1a5012c361d3e,0x1a1012a351d3e,0x19e0128341d3e,0x1a5012a341d3f,0x1a10128331d3f,0x19d0126321d3f,0x196011d311c3f,0x192011b301c3f,0x18f01182f1c3f,0x18b01162e1c3f,0x183010d2d1b3f,0x17f010a2c1b3f,0x17b01072b1b3f,0x17301042b1b3e,0x16f01012a1b3e]
  | 16 => #[0x16700f8291a3e,0x15f00f4291a3d,0x15b00f1281a3d,0x15600ee271a3d,0x14e00ea271a3c,0x14500e026193c,0x13d00dc26193b,0x13800d825193b,0x12f00d425193a,0x12700cf251939,0x12100cb241939,0x11d00c5241839,0x11400bf241838,0x10e00bb231838,0x10b00ba241837,0xfc00af231836,0xf200a9231835,0xed00a3231735,0xe3009d231734,0xd90096231733,0xce008e231732,0xc90089231632,0xc30087231731,0xb30078231630,0xa7007023162f,0x9a006623162e,0x96006424162d,0x82005324152c,0x88005a24162c,0x79004e24162b,0x73004724152b,0x61003924152a,0x6f004525152a,0x5d0037251529,0x470026251528,0x430023261527,0x1f000a261526,0x261426,0x261425,0x271424,0x271423,0x281422,0x281421,0x291420,0x29131f,0x2a131e,0x2a131d,0x2b131c,0x2c131b,0x2c131a,0x2d1319,0x2d1318,0x2d1218,0x2e1217,0x2f1216,0x2f1215,0x301214,0x301213,0x311213,0x311212,0x321211,0x321210,0x321110,0x33110f]
  | 17 => #[0x34110f,0x34110e,0x34110d,0x35110d,0x36110c,0x36110b,0x36100b,0x37110a,0x381109,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1005,0x3b1005,0x3c1004,0x3c1003,0x3c0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0xc000c400f01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x520051420e04,0x640062430e05,0x710070440e05,0x740071440e06,0x82007e450e07,0x90008a460e08,0x93008c460e09,0x93008b460d09,0xa00097470e0a,0xa40099470e0b,0xab009e480d0b,0xae00a0480d0c,0xb900a8490d0d,0xbd00a8490d0e,0xc400b14a0d0e,0xc800b14a0d0f,0xce00b94b0d0f,0xd200b94b0d10,0xdc00c24c0d11,0xdb00c24c0c11,0xe400ca4d0c12,0xe800ca4d0c13,0xee00d14e0c13,0xf100d14e0c14,0xf500d14e0c15,0xfa00d94f0c15,0xfe00d94f0c16,0x10300e0500c16,0x10700e0500c17,0x11000e7510c18,0x11300e7510c19,0x11100e7510b19,0x11a00ed520b1a,0x12200f4530b1b,0x12600f4530b1c,0x12e00fa540b1d,0x13100fa540b1e]
  | 18 => #[0x12f00fa540a1e,0x1390100550b1f,0x13e0106560a20,0x1410106560a21,0x149010c570a22,0x14c010c570a23,0x1500112580a23,0x1530112580a24,0x1560118590925,0x15a0118590926,0x160011d5a0927,0x164011d5a0928,0x16701235b0928,0x16a01235b0929,0x16d01235b092a,0x17001285c092a,0x17401285c092b,0x16e01285c082b,0x17001285c082c,0x173012d5d082c,0x176012d5d082d,0x179012d5d082e,0x17f01325e082f,0x18101325e0830,0x17b01325e0731,0x18001385f0732,0x18201385f0733,0x18401385f0734,0x17701385f0634,0x17901385f0635,0x17a01385f0636,0x17c013d600636,0x17d013d600637,0x17c01385f0637,0x17f013d600638,0x16a01385f0538,0x16a01385f0539,0x16b013d600539,0x16b01385f053a,0x14e01385f043a,0x14e01385f043b,0x14e01385f043c,0x14e01325e043c,0x14e01325e043d,0x12d012d5d033d,0x12d012d5d033e,0x12801285c033e,0x12801285c023e,0x12301235b023e,0x12301235b023f,0x11d011d5a023f,0x118011859023f,0x118011859013f,0x112011258013f,0x10c010c57013f,0x106010656003f,0x106010656013f,0x100010055003f,0xfa00fa54003e,0xf400f453003e,0xed00ed52003e,0xe700e751003d,0xe000e050003d,0xd900d94f003d]
  | 19 => #[0xd900d94f003c,0xd100d14e003c,0xca00ca4d003b,0xc200c24c003b,0xc200c24c003a,0xb900b94b003a,0xb100b14a0039,0xa800a8490039,0xa800a8490038,0x9e009e480038,0x9e009e480037,0x940094470037,0x940094470036,0x890089460036,0x890089460035,0x7d007d450035,0x7d007d450034,0x700070440034,0x700070440033,0x610061430032,0x4f004f420032,0x4f004f420031,0x4f004f420030,0x380038410030,0x38003841002f,0x40002e,0x40002d,0x3f002d,0x3f002c,0x3f002b,0x3e002b,0x3e002a,0x3e0029,0x3d0029,0x3d0028,0x3d0027,0x3d0026,0x3c0026,0x3c0025,0x3c0024,0x3c0023,0x3c0022,0x3b0022,0x3b0021,0x3b0020,0x3b001f,0x3b001e,0x3a001d,0x3a001c,0x3a001b,0x3a001a,0x3a0019,0x3a0018,0x3a0017,0x3a0016,0x3a0015,0x3a0014,0x3a0013,0x3a0012,0x3b0012,0x3b0011,0x3b0010,0x3b000f,0x3b000e]
  | 20 => #[0x3b000d,0x3b000c,0x3b000b,0x3c000a,0x3c0009,0x3c0008,0x3d0007,0x3d0006,0x3d0005,0x3d0004,0x3e0003,0x3e0002,0x3e0001,0x3f0001,0x380038410002,0x4f004f420005,0x610061430107,0x700070440008,0x700070440109,0x7d007d45010a,0x7e007d45010b,0x89008946010c,0x8a008946010d,0x8c008946010e,0x9b009447020e,0x9d009447020f,0xa7009e480210,0xa9009e480211,0xb200a8490212,0xbb00b14a0213,0xc400b14a0314,0xcc00b94b0315,0xc700b94b0216,0xd400c24c0316,0xd700c24c0317,0xdf00ca4d0318,0xe100ca4d0319,0xe600d14e0319,0xe800d14e031a,0xef00d94f031b,0xf700d94f041b,0xfe00e050041c,0x10000e050041d,0x10700e751041e,0x10e00ed52041f,0x11000ed520420,0x11400f4530420,0x11600f4530421,0x11a00fa540421,0x11c00fa540422,0x12500fa540522,0x12b0100550523,0x12e0100550524,0x1310106560524,0x137010c570525,0x13a010c570526,0x13d0112580526,0x1480112580627,0x14e0118590628,0x1500118590629,0x153011d5a0629,0x15901235b062a,0x15b01235b062b,0x16001285c062c]
  | 21 => #[0x165012d5d062d,0x16f012d5d072d,0x17101325e072d,0x17401325e072e,0x17901385f072f,0x17e013d600730,0x18c0141610831,0x18e0141610832,0x1840141610732,0x1910146620832,0x1930146620833,0x198014b630834,0x19c0150640835,0x1a60150640935,0x1aa0154650936,0x1af0159660937,0x1b3015e670938,0x1bc015e670a38,0x1b70162680939,0x1c10162680a39,0x1c50166690a3a,0x1d00166690b3b,0x1ef016f6b0d3f,0x1f4016b6a0e3f,0x1f50166690f3e,0x1f6016268103d,0x1f00162680f3d,0x1f4015e67103d,0x1f0015e67103c,0x1ee015966103c,0x1ea015966103b,0x1ef015966113b,0x1ed015465113b,0x1e9015465113a,0x1e7015064113a,0x1e0014b631139,0x1da0146621138,0x1de0146621238,0x1d70141611237,0x1d5013d601237,0x1d0013d601236,0x1ca01385f1235,0x1cd01385f1335,0x1ca01325e1335,0x1c201325e1234,0x1c3012d5d1334,0x1bf012d5d1333,0x1b701285c1332,0x1b001235b1331,0x1ad011d5a1331,0x1ab011d5a1430,0x1a80118591430,0x1a4011859142f,0x19c011258142e,0x194010c57142d,0x18f010c57142c,0x18c010656142c,0x184010055142b,0x186010955152b,0x181010955152a,0x17e010954152a,0x1790109541529,0x1700108531528,0x1680107521527]
  | 22 => #[0x1630107521526,0x15f0106511526,0x1560104501525,0x153010a501624,0x14a01074f1623,0x14501064f1622,0x14101034e1622,0x13c01024e1621,0x13300fd4d1620,0x12f00ff4d171f,0x12b00fc4c171f,0x12400f64c161e,0x12100f64b171e,0x11b00f44b171d,0x11600f14b171c,0x10c00ea4a171b,0x10700e74a171a,0x10200e349171a,0xfc00e0491719,0xfd00e2491819,0xf300da481818,0xed00d6481817,0xe200cd471816,0xdc00c9471815,0xd100c0461814,0xcb00bc461813,0xbf00b1451812,0xb900ad451811,0xba00ae451911,0xad00a2441910,0xa7009e44190f,0x99009143190e,0x93008c43190d,0x8d008743190c,0x7d007842190b,0x77007242190a,0x71006d421a09,0x6b0068421a08,0x570054411a07,0x2c002b401a04,0xe000d401b01,0x401b00,0x3f1b03,0x3e1c06,0x3e1c07,0x1500133e1c08,0x2b00283e1c09,0x3900363e1c0a,0x4600413e1c0b,0x51004c3e1c0c,0x5b00553e1c0d,0x4a00443d1c0d,0x66005f3e1d0e,0x6f00683e1d0f,0x7900703e1d10,0x8100783e1d11,0x8a007f3e1d12,0x9200863e1d13,0x9a008e3e1d14,0xa200943e1d15,0xab009d3e1e16,0xb300a33e1e17,0xbb00a93e1e18,0xc300b13f1e18]
  | 23 => #[0xca00b73f1e19,0xd200bd3f1e1a,0xd900c23f1e1b,0xe000c83f1e1c,0xee00d3401e1d,0xef00d5401f1d,0xf600db401f1e,0xfd00e0401f1f,0x10900ea411f20,0x11000ee411f21,0x11600f3411f22,0x12200fc421f23,0x1280100421f24,0x12a0103422024,0x135010b432025,0x13c010f432026,0x1460117442027,0x14d011b442028,0x1570122452029,0x15e012645202a,0x16a013046212b,0x170013346212c,0x174013647212c,0x17a013a47212d,0x184013f48212e,0x18e014549212f,0x1940148492130,0x199014e4a2230,0x1a001514a2231,0x1a901564b2232,0x1b2015b4c2233,0x1bc015f4d2234,0x1c201614d2235,0x1c501634e2235,0x1c701684e2335,0x1d0016c4f2336,0x1d3016e502336,0x1d9016f502337,0x1e20173512338,0x1e50174522338,0x1eb0176522339,0x1f0017d532439,0x1f8017f54243a,0x201018255243b,0x204018356243b,0x20c018557243c,0x211018c58253c,0x217018d58253d,0x215018758243d,0x21a018e59253d,0x21c018f5a253d,0x22401915b253e,0x22701925c253e,0x22b01995d263e,0x238019c60263f,0x23b01a260273f,0x23d01a361273f,0x23f01a362273f,0x24101a463273f,0x24401aa63283f,0x23e01aa63283e,0x23c01a363273e,0x24001aa64283e,0x23a01aa64283d]
  | 24 => #[0x23501a964283c,0x23701af64293c,0x23101ae64293b,0x23301af65293b,0x22d01ae65293a,0x22b01ad64293a,0x22501ac642939,0x22701b1642a39,0x21f01ab642938,0x22101b0642a38,0x21b01ae642a37,0x21501ad642a36,0x21301ac632a36,0x20d01aa632a35,0x20701a8632a34,0x20901ad632b34,0x20001a9622b33,0x1fb01a7622b32,0x1f801a5612b32,0x1f201a3612b31,0x1ec01a1612b30,0x1e4019d602b2f,0x1de019a602b2e,0x1d501955f2b2d,0x1d701985f2c2d,0x1ce01935e2c2c,0x1c801905e2c2b,0x1bf018b5d2c2a,0x1ba01885d2c29,0x1b701855c2c29,0x1b101825c2c28,0x1a8017c5b2c27,0x1a201785b2c26,0x19f01765a2c26,0x19901725a2c25,0x19a01745a2d25,0x191016d592d24,0x1880167582d23,0x1820163582d22,0x179015c572d21,0x1740158572d20,0x1700154562d20,0x16a0150562d1f,0x1610149552d1e,0x1580141542d1d,0x14e0139532d1c,0x1490136532e1b,0x13f012e522e1a,0x13a0129522e19,0x1350125512e19,0x1300121512e18,0x12b011c502e18,0x1260118502e17,0x11c010f4f2e16,0x11101064e2e15,0x10c01014e2e14,0x10100f84d2e13,0xfc00f34d2e12,0xf600ee4c2e12,0xf100ea4c2f11,0xec00e44b2f11,0xe600df4b2f10,0xdb00d54a2f0f,0xcf00ca492f0e]
  | 25 => #[0xc900c5492f0d,0xbd00b9482f0c,0xb000ad472f0b,0xab00a8472f0a,0xa300a0462f0a,0x9e009b462f09,0x980096462f08,0x8f008d452f08,0x80007f442f07,0x7b007a443006,0x6a0069433005,0x650064433004,0x570056423004,0x520051423003,0x3a0039413002,0x380038413001,0xf000f403001,0x403000,0x3f3000,0x3e3001,0x3d3001,0x3d3002,0x3d3003,0x3c3103,0x3c3104,0x3b3005,0x3b3105,0x3a3106,0x3a3107,0x393108,0x383109,0x38310a,0x37310a,0x37310b,0x37310c,0x36310c,0x36310d,0x35310d,0x35310e,0x34310f,0x343110,0x343210,0x333211,0x333212,0x323212,0x323213,0x323214,0x313214,0x313215,0x313216,0x303217,0x200017303218,0x26001c2f3219,0x47003b2f321a,0x2d00222e321a,0x4e00412e331b,0x6300552e331c,0x5000432d321c,0x6700592d331d,0x7900692d331e,0x7d006d2c331f,0x8d007b2c3320,0x9b00882c3321,0xa900952c3322]
  | 26 => #[0xa0008c2b3322,0xad00982b3323,0xba00a32b3324,0xc600ae2b3325,0xca00b12a3326,0xd800be2a3427,0xe100c62a3328,0xe300c82a3428,0xee00d12a3429,0xf900da2a342a,0x10300e32a342b,0x10e00ec2a342c,0x11800f42a342d,0x12200fd2a342e,0x12c01052a342f,0x135010c2a3430,0x14101162a3531,0x13f01142a3431,0x14a011e2a3532,0x15401252a3533,0x16101302b3534,0x16b01372b3535,0x174013e2b3536,0x17801422c3536,0x18101482c3537,0x18a014f2c3538,0x18e01522d3538,0x19601592d3539,0x198015b2d3639,0x1a101612d363a,0x1a501652e363a,0x1ad016b2e363b,0x1b1016e2f363b,0x1ba01742f363c,0x1bd017730363c,0x1c1017a31363c,0x1c9017f31363d,0x1cd018232363d,0x1d0018533363d,0x1d8018a33363e,0x1dc018d34363e,0x1de019034373e,0x1e1019335373e,0x1ec019b36373f,0x1ef019d37373f,0x1f301a038373f,0x1f601a339373f,0x1f901a53a373f,0x1fc01a83b373f,0x1ff01aa3c373f,0x20201ad3d373f,0x20401b03d383f,0x20501af3e373f,0x20701b23e383f,0x20201b03f383e,0x20601b340383e,0x20801b541383e,0x20101b141383d,0x20301b342383d,0x20601b543383d,0x1fe01b143383c,0x20101b344383c,0x20401b545383c,0x1fc01b145383b]
  | 27 => #[0x1ff01b346383b,0x1fc01b347393a,0x1fa01b147383a,0x1f701b1483939,0x1f301af493938,0x1eb01ab493937,0x1ee01ad4a3937,0x1e701a94a3936,0x1e301a64b3935,0x1db01a24b3934,0x1de01a44c3934,0x1d701a04c3933,0x1d0019b4c3932,0x1c901964c3931,0x1cc01994d3931,0x1c501944d3930,0x1be018f4d392f,0x1bf01914d3a2f,0x1b8018c4d3a2e,0x1b7018b4d392e,0x1b4018a4e3a2d,0x1ad01854e3a2c,0x1a601804e3a2b,0x1a0017b4e3a2a,0x19901764e3a29,0x19201714e3a28,0x18b016c4e3a27,0x18401674e3a26,0x17e01624e3a25,0x177015c4e3a24,0x17001574e3a23,0x16a01524e3a22,0x15f01494d3a21,0x15801444d3a20,0x152013e4d3a1f,0x14b01394d3a1e,0x14501344d3a1d,0x13a012a4c3a1c,0x13401254c3a1b,0x12d011f4c3a1a,0x127011a4c3a19,0x127011a4c3b19,0x11c01104b3b18,0x115010a4b3a17,0x116010b4b3b17,0x10f01054b3b16,0x10400fb4a3b15,0xfd00f54a3b14,0xf200ea493b13,0xeb00e4493b12,0xe500df493b11,0xd900d3483b10,0xd200cd483b0f,0xc600c1473b0e,0xbf00bc473b0d,0xb900b6473b0c,0xb200af463b0c,0xac00a9463b0b,0x9e009b453b0a,0x970095453b09,0x880087443b08,0x820081443b07,0x710070433b06,0x6b006a433b05]
  | 28 => #[0x580057423b04,0x520052423b03,0x400040413b03,0x3a003a413b02,0x380038413b01,0xf000f403b01,0x403b00,0x3f3b00,0x3e3b00,0x3e3b01,0x3d3b02,0x3c3b03,0x3c3b04,0x3b3b04,0x3b3b05,0x3a3b06,0x3a3b07,0x393b07,0x393b08,0x383c08,0x383c09,0x373b0a,0x363c0b,0x363c0c,0x353b0d,0x353c0d,0x30002343c0e,0xa0007343c0f,0xa0007333c0f,0x11000c333c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14,0x2d00202f3c15,0x3100232e3c16,0x3600262e3c17,0x3600262d3c17,0x3a00292c3c18,0x3e002c2c3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x500039283c1e,0x53003b273c1f,0x600051273c20,0x560040263c20,0x670057263c21,0x590048253c21,0x6f005e253c22,0x820070253c23,0x760064243c23,0x890076243c24,0x7d006a233c24,0x8f007b233c25,0x840071223c25,0x960081223c26,0x9d0087213c27,0xad0095213c28,0xa4008c203c28,0xb3009b203c29,0xba00a01f3c2a]
  | 29 => #[0xc800ad1f3c2b,0xc000a51e3c2b,0xce00b21e3c2c,0xc700ab1d3c2c,0xd500b71d3c2d,0xdb00bc1c3c2e,0xe900c81c3c2f,0xe200c11b3c2f,0xef00cd1b3c30,0xe800c71a3c30,0xf500d21a3c31,0xef00cc193c31,0xfc00d7193c32,0x10800e2193c33,0x10200dc183c33,0x10f00e7183c34,0x10900e1173c34,0x11500ec173c35,0x11c00f0163c36,0x12800fb163c37,0x12200f5153c37,0x12e00ff153c38,0x12900fa143c38,0x1350104143c39,0x13000ff133c39,0x13b0109133c3a,0x1470112133c3b,0x142010e123c3b,0x14e0117123c3c,0x1590120123c3d,0x1640129123c3e,0x169012d133c3e,0x1740135133c3f,0x1780139143c3f,0x17c013d153c3f,0x1810141163c3f,0x1850145173c3f,0x1890149183c3f,0x1830145193c3e,0x18701491a3c3e,0x18b014c1b3c3e,0x18101451b3c3d,0x18501491c3c3d,0x189014c1d3c3d,0x17f01451d3c3c,0x18301491e3c3c,0x188014c1f3c3c,0x17e01451f3c3b,0x1820149203c3b,0x186014c213c3b,0x17c0145213c3a,0x1800149223c3a,0x1770141223c39,0x17b0145233c39,0x1750142243c38,0x170013e253c37,0x1740142263c37,0x16b013b263c36,0x16f013f273c36,0x16a013b283c35,0x1600134283c34,0x1650138293c34,0x16001342a3c33,0x16401392b3c33]
  | 30 => #[0x15b01312b3c32,0x15101292b3c31,0x154012c2c3b31,0x156012e2c3c31,0x151012b2d3c30,0x14f01292d3b30,0x14b01262e3b2f,0x14c01272e3c2f,0x14601222f3b2e,0x142011f303b2d,0x1380118303b2c,0x13d011d313b2c,0x1340115313b2b,0x139011a323b2b,0x1300112323b2a,0x12c010f333b29,0x128010d343b28,0x11f0105343b27,0x11b0102353b26,0x11200fa353b25,0x1170100363b25,0x10e00f8363b24,0x11400fd373b24,0x10b00f6373b23,0x10200ee373b22,0xfe00eb383b21,0xf500e3383b20,0xfb00e9393b20,0xf200e1393b1f,0xf000e03a3b1e,0xe700d83a3b1d,0xde00cf3a3b1c,0xe400d63b3b1c,0xdb00ce3b3b1b,0xd200c63b3b1a,0xd900cd3c3b1a,0xd000c53c3b19,0xc700bc3c3b18,0xbe00b43c3b17,0xc600bc3d3b17,0xbd00b33d3b16,0xb300ab3d3b15,0xaa00a23d3b14,0xaa00a33e3b13,0xa0009a3e3b12,0xa000993e3a12,0x9700913e3b11,0x8d00883e3a10,0x8e00893f3a0f,0x8500813f3a0e,0x7c00783f3a0d,0x72006f3f3a0c,0x6800653f3a0b,0x5e005b3f3a0a,0x5300513f3a09,0x4800463f3a08,0x5a0058403a08,0x50004f403a07,0x470046403a06,0x3d003c403a05,0x320032403a04,0x270027403a03,0x1c001c403a02,0xf000f403a01]
  | 31 => #[0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x1800173e3a07,0x3d3907,0x3d3a08,0x20001e3d3a09,0x3500333d390a,0x3c390a,0x2c00293c390b,0x3f003c3c390c,0x3a00363b390d,0x4c00483b390e,0x5b00563b390f,0x4900443a390f,0x5900543a3910,0x6700623a3911,0x670060393912,0x74006d393913,0x75006d383914,0x820079383915,0x76006e373915,0x83007a373916,0x8f0086373917,0x85007b363917,0x910087363918,0x9d0092363919,0x930088353919,0xa0009435391a,0xa2009534391b,0xae00a034391c,0xa4009633381c,0xb100a233391d,0xbc00ad33391e,0xb300a332381e,0xbe00ae32381f,0xb600a631381f,0xc200b0313820,0xc500b3303821,0xd100bd303822,0xc900b62f3822,0xcd00b92e3823,0xd800c32e3824,0xdd00c62d3825,0xd500bf2c3825,0xe100c92c3826,0xec00d22c3827,0xe500cc2b3827,0xf000d62b3828,0xea00cf2a3828,0xf500d92a3829,0xee00d3293829,0xf900dc29382a,0xf300d628382a,0xfe00e028382b,0xf800da27382b,0x10100e127372c,0x10300e327382c,0x10800e726382d]
  | 32 => #[0x10000df25372d,0x10b00e925372e,0x11000ec24372f,0x10b00e723372f,0x11600f0233730,0x11b00f4223731,0x11500ee213731,0x12000f7213732,0x12600fb203733,0x12000f61f3733,0x12b00ff1f3734,0x12600fa1e3734,0x13101031e3735,0x12c00fe1d3735,0x13101021c3736,0x13701061b3737,0x13501031b3637,0x13b01071a3638,0x1360103193638,0x141010c193639,0x13c0107183639,0x147011018363a,0x142010b17363a,0x148010f16363b,0x143010b15363b,0x14e011315363c,0x149010f14363c,0x144010a13363c,0x14f011313363d,0x14b010e12363d,0x148010b12353d,0x153011412353e,0x14e011011353e,0x14a010b10353e,0x155011410353f,0x152011110343f,0x147010810343e,0x144010510333e,0x13900fc10333d,0x13e010011333d,0x13200f711333c,0x13700fc12333c,0x12c00f312333b,0x13100f813333b,0x12500ef13333a,0x12300eb13323a,0x11f00ea143339,0x11c00e7143239,0x11000dd143238,0x11600e3153238,0x10a00d9153237,0x10400d4163236,0xf700ca163235,0xfe00d0173235,0xf100c5173234,0xf700cb183234,0xeb00c1183233,0xe800be183133,0xe200b9193132,0xd400ae193131,0xdc00b41a3131,0xce00a91a3130,0xd500b01b3130,0xc800a41b312f]
  | 33 => #[0xc1009f1c312e,0xb300921c312d,0xbb009a1d312d,0xac008d1d312c,0xaa008a1d302c,0xb500961e312c,0xa600881e312b,0x9d00801f302a,0x8c00711f3029,0x96007b203029,0x85006b203028,0x7e0066213027,0x8a0071223027,0x770060223026,0x71005b233025,0x7d0067243025,0x6a0055243024,0x63004f253023,0x5c0049263022,0x3d002c262f21,0x520040272f21,0x4b003a282f20,0x28001a282f1f,0x1a000e292f1e,0x3d002e2a2f1e,0x2a2f1d,0x2a2f1c,0x2b2f1c,0x2c2f1b,0x2c2f1a,0x2d2f19,0x2e2f19,0x2e2f18,0x2f2e17,0x302e16,0x302e15,0x312e15,0x312e14,0x322e14,0x322e13,0x332e12,0x342e11,0x342e10,0x352e10,0x352e0f,0x362e0e,0x362e0d,0x362d0d,0x372d0c,0x382d0c,0x382d0b,0x382d0a,0x392d0a,0x392d09,0x3a2d08,0x3b2d07,0x3b2d06,0x3c2d05,0x3c2d04,0x3d2d03,0x3d2c02,0x3e2c01,0x3f2c00,0x402c00]
  | 34 => #[0xf000f402c01,0x390039412c02,0x3f003f412c03,0x460045412c04,0x5c005b422c05,0x630061422c06,0x690067422b07,0x7b0079432b08,0x81007f432b09,0x880085432b0a,0x91008e442b0a,0x970094442b0b,0x9e0099442b0c,0xa4009f442b0d,0xb200ad452b0e,0xb900b2452b0f,0xbf00b8452b10,0xc500be452b11,0xcb00c3452a12,0xd200c9462a12,0xd800ce462a13,0xdf00d4462a14,0xe500d9462a15,0xeb00df462a16,0xf200e4462a17,0xf900ea462a18,0xff00ef462a19,0xfe00ee462919,0x10600f4462a1a,0x10c00fa462a1b,0x10b00f946291b,0x11200fe46291c,0x119010346291d,0x11f010846291e,0x126010d46291f,0x12d0112462920,0x1330117462921,0x13a011c462922,0x1410121462923,0x13f0120462823,0x1460124462824,0x1490125452825,0x150012a452826,0x156012f452827,0x15d0133452828,0x1640138452829,0x1600135442829,0x15f0132442729,0x167013944282a,0x16e013e44282b,0x169013843272b,0x16f013c43272c,0x176014143272d,0x173013d42272d,0x17a014242272e,0x181014642272f,0x17d014341272f,0x1840147412730,0x18b014b412731,0x1860145402631,0x18d0149402632,0x18901463f2632,0x190014a3f2633,0x197014e3f2634]
  | 35 => #[0x193014b3e2634,0x19a014f3e2635,0x197014c3d2635,0x19c014c3d2536,0x19801493c2536,0x19f014d3c2537,0x19b014a3b2537,0x1a2014e3b2538,0x19f014b3a2538,0x1a6014e3a2539,0x1a2014c392539,0x1a4014838243a,0x1a6014d38253a,0x1a0014637243a,0x1a7014937243b,0x1a4014636243b,0x1a7014735243c,0x1a4014534243c,0x1ab014834243d,0x1a8014633243d,0x1a1013e32233d,0x1a9014232233e,0x1a5013f31233e,0x1a1013d30233e,0x19e013a2f233e,0x1a5013e2f233f,0x1a2013b2e233f,0x19f01362e223f,0x19b01332d223f,0x19701302c223f,0x193012d2b223f,0x18f012a2a223f,0x18c01262a213f,0x188012329213f,0x184012028213f,0x180011c27213f,0x17c011926213f,0x174011526213e,0x170011026203e,0x16c010c25203e,0x168010924203e,0x15f010424203d,0x15b010023203d,0x15700fb231f3d,0x14e00f6231f3c,0x14900f2221f3c,0x14000ed221f3b,0x13c00e9211f3b,0x13200e3211f3a,0x12f00de211e3a,0x12500d8211e39,0x12000d4201e39,0x11600cd201e38,0x10c00c6201e37,0x10200bf201e36,0xfe00ba201d36,0xf400b3201d35,0xe900ab201d34,0xde00a3201d33,0xd3009b201d32,0xcf0096201c32,0xc3008d201c31,0xb60083201c30,0xbe008b211c30]
  | 36 => #[0xb20081211c2f,0xa50076211c2e,0x97006b211c2d,0x820059211b2c,0x8d0063221b2c,0x7e0056221b2b,0x6c0047221b2a,0x670044231b29,0x510032231b28,0x4c002e241b27,0x2b0014241b26,0x1d000a241a26,0xc0002251a25,0x251a24,0x261a23,0x261a22,0x271a21,0x271a20,0x28191f,0x29191e,0x29191d,0x2a191c,0x2a191b,0x2b191a,0x2c1919,0x2c1918,0x2c1818,0x2d1817,0x2e1817,0x2e1816,0x2e1815,0x2f1815,0x301814,0x301813,0x311812,0x321811,0x321810,0x321710,0x33170f,0x34170f,0x34170e,0x34170d,0x35170d,0x36170c,0x36170b,0x36160b,0x37170a,0x381709,0x381608,0x391607,0x3a1607,0x3a1606,0x3a1605,0x3b1605,0x3c1604,0x3c1603,0x3c1503,0x3d1502,0x3e1501,0x3e1500,0x3f1500,0x401500,0xd000d401501,0x380038411501]
  | 37 => #[0x380038411502,0x4f004f421503,0x530052421404,0x660064431405,0x720070441405,0x760074441406,0x840081451407,0x92008e461408,0x960091461409,0xa3009d47140a,0xa700a047140b,0xaf00a748140b,0xb200a948130c,0xbe00b349130d,0xc200b649130e,0xc900bc4a130e,0xcd00bf4a130f,0xd300c54b130f,0xd700c74b1310,0xe200cf4c1311,0xe100cd4c1211,0xe600d14c1312,0xf000d84d1313,0xef00d54d1213,0xf900db4e1214,0xfd00dc4e1215,0x10200e04f1215,0x10600e14f1216,0x10f00e5501217,0x11400e5501218,0x11d00e8511219,0x11b00e7511119,0x12000e751111a,0x12400ed52111a,0x12800ed52111b,0x13100f453111c,0x13500f453111d,0x13e00fa54111e,0x14200fa54111f,0x146010055111f,0x14a0100551120,0x1490100551020,0x1510106561021,0x1550106561022,0x1590106561023,0x15d010c571023,0x161010c571024,0x1660112580f25,0x16d0112581026,0x16f0112580f27,0x1720118590f27,0x1760118590f28,0x17a0118590f29,0x17e011d5a0f29,0x182011d5a0f2a,0x186011d5a0f2b,0x183011d5a0e2b,0x18a01235b0e2c,0x18e01235b0e2d,0x19201235b0e2e,0x19501285c0e2e,0x19901285c0e2f,0x19d01285c0e30,0x19c01285c0d31]
  | 38 => #[0x1a001285c0d32,0x1a7012d5d0d33,0x1ab012d5d0d34,0x1a5012d5d0c34,0x1ae012d5d0d35,0x1a9012d5d0c35,0x1ac012d5d0c36,0x1b0012d5d0c37,0x1b3012d5d0c38,0x1b101285c0c38,0x1aa01285c0b38,0x1ad01285c0b39,0x1b101285c0b3a,0x1b401285c0b3b,0x1b101235b0b3b,0x1a901235b0a3b,0x1ac01235b0a3c,0x1aa011d5a0a3c,0x1ad011d5a0a3d,0x1a3011d5a093d,0x1aa0118590a3d,0x1a4011859093e,0x1a1011258093e,0x19f010c57093e,0x197010c57083f,0x194010656083f,0x192010055083f,0x185010055073f,0x19000fa54083f,0x18100f453073f,0x17f00ed52073f,0x17d00e751073f,0x16e00e751063f,0x16b00e050063f,0x16700d94f063e,0x16500d14e063e,0x16200ca4d063e,0x14d00c24c053d,0x14b00b94b053d,0x14600b14a053c,0x13000a849043c,0x12c009e48043b,0x129009447043b,0x127009447043a,0x124008946043a,0x11f007d450439,0x108007d450339,0x1030070440338,0x1000061430338,0xfe0061430337,0xfb004f420337,0xdc004f420236,0xf8004f420336,0xd70038410235,0xd1001d400234,0xcf001d400233,0xcb001d3f0233,0xc9001d3f0232,0x9f000e3f0132,0x9a000e3e0132,0x99000e3e0131,0x97000e3e0130,0x92000e3d0130,0x90000e3d012f]
  | 39 => #[0x3c002e,0x88000e3c012e,0x85000e3c012d,0x3c002d,0x3b002d,0x3b002c,0x3b002b,0x3b002a,0x3a0029,0x3a0028,0x3a0027,0x390027,0x390026,0x390025,0x390024,0x390023,0x380022,0x380021,0x380020,0x38001f,0x38001e,0x38001d,0x38001c,0x38001b,0x38001a,0x380019,0x380018,0x380017,0x380016,0x380015,0x390014,0x390013,0x390012,0x390011,0x390010,0x3a000f,0x3a000e,0x3a000d,0x3a000c,0x3a000b,0x3b000a,0x3b0009,0x3b0008,0x3c0007,0x3c0006,0x3d0003,0x3f0600,0x400600,0xa000a400601,0x380038410602,0x390038410603,0x3d003a410604,0x53004f420605,0x57004f420606,0x570051420706,0x690061430707,0x6c0061430708,0x780070440708,0x7b0070440709,0x7f007044070a,0x89007d45070a,0x8c007d45070b,0x9a008946080c,0x9e008946080d]
  | 40 => #[0xa0008946070e,0xa9009447080e,0xad009447080f,0xb8009e480810,0xbc009e480811,0xc600a8490812,0xd000b14a0813,0xd200b14a0913,0xd600b14a0914,0xdf00b94b0915,0xe300b94b0916,0xe900c24c0916,0xec00c24c0917,0xf000c24c0918,0xf600ca4d0918,0xf900ca4d0919,0x10100d14e0a19,0x10500d14e0a1a,0x10b00d94f091b,0x10d00d94f0a1b,0x11600e0500a1c,0x11900e0500a1d,0x12200e7510a1e,0x12a00ed520a1f,0x12d00ed520a20,0x13500f4530b20,0x13800f4530b21,0x13c00fa540b21,0x14000fa540b22,0x1480100550b23,0x14c0100550b24,0x14f0106560b24,0x157010c570b25,0x15b010c570b26,0x15e0112580b26,0x1650112580c27,0x16d0118590c28,0x1700118590c29,0x174011d5a0c29,0x17b01235b0c2a,0x17f01235b0c2b,0x18901285c0d2c,0x18c012d5d0c2d,0x190012d5d0d2d,0x19301325e0d2d,0x19701325e0d2e,0x19e01385f0d2f,0x1a101385f0d30,0x1a4013d600d30,0x1a8013d600e30,0x1af0141610e31,0x1b30141610e32,0x1b50146620e32,0x1b90146620e33,0x1bf014b630e34,0x1c60150640e35,0x1ca0150640f35,0x1d10154650f36,0x1d70159660f37,0x1da0159660f38,0x1dd015e670f38,0x1e2015e671038,0x1e5015e671039,0x1e20162680f39]
  | 41 => #[0x1e80162681039,0x1eb016268103a,0x1ed016669103a,0x1f1016669103b,0x1f6016669113b,0x1fc016b6a113c,0x202016f6b113d,0x20a016f6b123e,0x20c01736c123e,0x21501736c133f,0x21001736c123f,0x213016f6b133f,0x21a01736c143f,0x218016f6b143f,0x216016b6a143f,0x216016b6a153e,0x214016669153e,0x210016669153d,0x20d016268153d,0x211016268163d,0x20f015e67163d,0x20b015e67163c,0x208015966163c,0x204015966163b,0x207015966173b,0x205015465173b,0x1fd015465163a,0x201015465173a,0x1fe015064173a,0x1f7014b631739,0x1f00146621738,0x1f30146621838,0x1ec0141611837,0x1e9013d601837,0x1e4013d601836,0x1dd01385f1835,0x1da01325e1835,0x1d501325e1834,0x1d501325d1934,0x1d001325d1933,0x1c801315c1932,0x1c001315b1931,0x1bd01315a1931,0x1b801315a1930,0x1b50131591930,0x1b0013159192f,0x1b20139591a2f,0x1aa0138581a2e,0x1a20137571a2d,0x19d0136571a2c,0x1990135561a2c,0x1910133551a2b,0x18c0132551a2a,0x1880131541a2a,0x1830130541a29,0x1850136541b29,0x17c0132531b28,0x173012f521b27,0x16e012d521b26,0x16a012a511b26,0x1610126501b25,0x15c0124501b24,0x152011e4f1b23,0x14e011f4f1c22]
  | 42 => #[0x14b011c4e1c22,0x14501194e1c21,0x13b01134d1c20,0x13601104d1c1f,0x132010c4c1c1f,0x12c01094c1c1e,0x12801054b1c1e,0x12201024b1c1d,0x11c00fe4b1c1c,0x11200f64a1c1b,0x11300f94a1d1b,0x10e00f54a1d1a,0x10900f0491d1a,0x10300ec491d19,0xf800e3481d18,0xf200df481d17,0xe700d5471d16,0xe100d1471d15,0xd500c7461d14,0xd000c3461e13,0xc400b8451e12,0xbe00b3451e11,0xb000a7441e10,0xaa00a2441e0f,0xa4009d441e0e,0x9c0095431e0e,0x960090431e0d,0x8f008a431e0c,0x8a0085431f0b,0x80007b421f0b,0x790076421f0a,0x730070421f09,0x6c006a421f08,0x580056411f07,0x510050411f06,0x4b0049411f05,0x2d002c401f04,0x240023402003,0x190019402002,0xe000e402001,0x402000,0x3f2000,0x3f2001,0x3f2002,0x3f2003,0x3f2103,0x3e2104,0x3e2105,0x3e2106,0x3e2107,0x1c001a3e2108,0x2f002d3e2109,0x3e003a3e210a,0x4a00463e210b,0x4b00473e220b,0x5600523e220c,0x61005b3e220d,0x50004b3d220d,0x6a00643e220e,0x74006d3e220f,0x7d00753e2210,0x86007e3e2211,0x8f00853e2212,0x97008d3e2213]
  | 43 => #[0x98008e3e2313,0xa100953e2314,0xa9009d3e2315,0xb100a43e2316,0xb900aa3e2317,0xc100b13e2318,0xc800b93f2318,0xd000bf3f2319,0xd800c53f231a,0xe000cd3f241b,0xe800d33f241c,0xf500de40241d,0xfc00e440241e,0x10400ea40241f,0x11000f4412420,0x11700f9412421,0x11e00fe412422,0x12a010a422523,0x130010c422424,0x131010f422524,0x13d0117432525,0x143011c432526,0x14e0124442527,0x1550129442528,0x15f0131452529,0x166013545252a,0x172013f46262b,0x179014346262c,0x17c014647262c,0x183014a47262d,0x18d015048262e,0x197015749262f,0x19d015a492630,0x1a201604a2730,0x1a901644a2731,0x1b201694b2732,0x1bc016f4c2733,0x1c501744d2734,0x1cc01774d2735,0x1cf01794e2735,0x1da01824f2836,0x1d8017e4f2736,0x1dd0184502836,0x1e30186502837,0x1ec018a512838,0x1ef018c522838,0x1f5018e522839,0x1f80190532839,0x201019454283a,0x203019854293a,0x20c019c55293b,0x20e019d56293b,0x21701a057293c,0x21a01a258293c,0x22001a358293d,0x22201a559293d,0x22401aa592a3d,0x22501a65a293d,0x22701ab5a2a3d,0x22f01ad5b2a3e,0x23201af5c2a3e,0x23401b05d2a3e,0x23a01b15d2a3f,0x23d01b25e2a3f]
  | 44 => #[0x23f01b75e2b3f,0x24101b85f2b3f,0x24301b9602b3f,0x24601ba612b3f,0x24801bb622b3f,0x24a01c0622c3f,0x24c01c1632c3f,0x24601c0632c3e,0x24801c1642c3e,0x24201c0642c3d,0x24401c5642d3d,0x23e01c4642d3c,0x23801c2642d3b,0x23b01c3652d3b,0x23501c2652d3a,0x23201c1642d3a,0x22e01c4642e39,0x22801c2642e38,0x22201c0642e37,0x21c01be642e36,0x21901bc632e36,0x21301ba632e35,0x20d01b8632e34,0x20f01bc632f34,0x20601b7622f33,0x20001b5622f32,0x1fe01b3612f32,0x1f801b0612f31,0x1f201ad612f30,0x1e901a9602f2f,0x1e301a6602f2e,0x1da01a05f2f2d,0x1db01a35f302d,0x1d3019d5e302c,0x1cd019a5e302b,0x1c401945d302a,0x1be01905d3029,0x1bb018e5c3029,0x1b5018a5c3028,0x1ac01845b3027,0x1a601805b3026,0x1a3017d5a3026,0x19d01795a3025,0x1950174593124,0x18b016b583023,0x18c016d583123,0x1860169583122,0x17d0161573121,0x177015d573120,0x173015a563120,0x16d015556311f,0x164014e55311e,0x15a014654311d,0x151013d53311c,0x14b013953311b,0x141013052311a,0x13b012c523119,0x1380129513219,0x1320124513218,0x12e0120503218,0x128011b503217,0x11e01124f3216,0x11301094e3215,0x10e01044e3214]
  | 45 => #[0x10300fa4d3213,0xfd00f54d3212,0xf800f04c3212,0xf200eb4c3211,0xed00e64b3211,0xe700e14b3210,0xdc00d64a320f,0xd000cb49330e,0xcb00c649330d,0xbe00ba48320c,0xbe00ba48330c,0xb100ae47330b,0xac00a947330a,0xa400a146330a,0x9e009c463309,0x990097463308,0x90008e453308,0x81007f443307,0x7b007a443306,0x6a006a433305,0x650064433304,0x570057423304,0x520051423303,0x3a003a413302,0x380038413301,0xf000f403301,0x403400,0x3f3400,0x3f3300,0x3e3401,0x3d3401,0x3d3402,0x3d3403,0x3c3403,0x3c3404,0x3b3405,0x3a3406,0x3a3407,0x393408,0x383409,0x38340a,0x37340a,0x37340b,0x37350c,0x36350c,0x36340d,0x35350d,0x35350e,0x34350f,0x343510,0x333511,0x333512,0x323512,0x323513,0x323514,0x313514,0x313515,0x30002313516,0x80005303517,0x2c0023303518,0x3200282f3519,0x4e00432f351a,0x3b00302e361a,0x5500492e361b]
  | 46 => #[0x69005c2e361c,0x5a004d2d361c,0x6d005f2d361d,0x7f006f2d361e,0x8300732c361f,0x9200812c3620,0xa0008e2c3621,0xae009a2c3622,0xa500922b3622,0xb2009e2b3623,0xbf00a92b3624,0xcb00b42b3625,0xcf00b72a3626,0xdb00c22a3627,0xe700cc2a3628,0xe800cd2a3728,0xf300d72a3729,0xfe00e02a372a,0x10800e92a372b,0x11300f22a372c,0x11d00fb2a372d,0x12701032a372e,0x131010b2a372f,0x13b01132a3730,0x144011b2a3731,0x14e01222a3732,0x157012a2a3733,0x16701372b3834,0x16e013c2b3735,0x170013e2b3835,0x17901452b3836,0x17d01492c3836,0x18601502c3837,0x18f01562c3838,0x193015a2d3838,0x19c01602d3839,0x1a501672d383a,0x1a8016a2e383a,0x1b101702e383b,0x1b501732f383b,0x1bd01792f383c,0x1c1017c30383c,0x1c3017f30393c,0x1c6018231393c,0x1cd018531383d,0x1cf018831393d,0x1d2018b32393d,0x1d6018d33393d,0x1de019333393e,0x1e1019634393e,0x1e5019935393e,0x1f001a036393f,0x1f301a337393f,0x1f601a638393f,0x1f901a839393f,0x1fd01ab3a393f,0x20001ae3b393f,0x20201b03b3a3f,0x20501b33c3a3f,0x20301b03c393f,0x20801b53d3a3f,0x20b01b83e3a3f,0x20601b63f3a3e,0x20901b8403a3e]
  | 47 => #[0x20c01ba413a3e,0x20401b6413a3d,0x20701b8423a3d,0x20901ba433a3d,0x20201b6433a3c,0x20401b8443a3c,0x20701ba453a3c,0x20001b6453a3b,0x20201b8463a3b,0x1fe01b6473a3a,0x1f901b4483a39,0x1f401b2493a38,0x1f601b4493b38,0x1ed01ad493a37,0x1f101b24a3b37,0x1ea01ad4a3b36,0x1e501ab4b3b35,0x1de01a64b3b34,0x1e101a94c3b34,0x1da01a44c3b33,0x1d3019f4c3b32,0x1cb019a4c3b31,0x1ce019d4d3b31,0x1c701984d3b30,0x1c001934d3b2f,0x1b9018e4d3b2e,0x1b5018c4e3b2d,0x1ae01874e3b2c,0x1a701824e3b2b,0x1a1017d4e3b2a,0x19a01784e3b29,0x19301734e3b28,0x18c016d4e3b27,0x18501684e3b26,0x17e01634e3b25,0x178015e4e3b24,0x17101584e3b23,0x16a01534e3b22,0x160014a4d3b21,0x15a01464d3c20,0x15301404d3c1f,0x153013f4d3b1f,0x14c013a4d3b1e,0x14d013b4d3c1e,0x14601354d3c1d,0x13b012b4c3b1c,0x13b012c4c3c1c,0x13501264c3c1b,0x12e01214c3c1a,0x128011b4c3c19,0x11d01114b3c18,0x116010b4b3c17,0x11001064b3c16,0x10400fb4a3c15,0xfe00f64a3c14,0xf200eb493c13,0xec00e5493c12,0xe500df493c11,0xd900d4483c10,0xd300ce483c0f,0xc600c2473c0e,0xc000bc473c0d,0xba00b6473c0c,0xb200af463c0c]
  | 48 => #[0xac00a9463c0b,0x9e009b453c0a,0x980096453c09,0x880087443c08,0x820081443c07,0x710070433c06,0x6b006b433c05,0x580057423c04,0x520052423c03,0x400040413c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c00,0x3e3c01,0x3d3c02,0x3c3c03,0x3c3c04,0x3b3c04,0x3b3c05,0x3a3c06,0x3a3c07,0x393c07,0x393c08,0x373c0a,0x17a013b153b3f,0x17e013f163b3f,0x1830142173b3f,0x1870146183b3f,0x1810142193b3e,0x18501461a3b3e,0x189014a1b3b3e,0x17f01421b3b3d,0x18301461c3b3d,0x187014a1d3b3d,0x17d01421d3b3c,0x18101461e3b3c,0x186014a1f3b3c,0x17c01421f3b3b,0x1800146203b3b,0x184014a213b3b,0x17a0143213b3a,0x17f0146223b3a,0x175013f223b39,0x1790143233b39,0x174013f243b38,0x16e013c253b37,0x1720140263b37,0x1690138263b36,0x16d013c273b36,0x1680139283b35,0x15d012f283a34,0x1630136293b34,0x15c01302a3a33,0x16101342b3a33,0x157012d2b3a32,0x14e01252b3a31,0x153012a2c3a31,0x14e01272d3a30,0x14901242e3a2f,0x14501212f3a2e,0x140011e303a2d]
  | 49 => #[0x1370116303a2c,0x13c011b313a2c,0x1330113313a2b,0x1380118323a2b,0x12f0110323a2a,0x12b010e333a29,0x127010b343a28,0x11e0103343a27,0x11a0101353a26,0x11100f9353a25,0x11600fe363a25,0x10d00f6363a24,0x11300fc373a24,0x10a00f4373a23,0x10100ec373a22,0xfd00ea383a21,0xfc00e9383921,0xf400e2383a20,0xfa00e8393a20,0xf000df39391f,0xee00dd3a391e,0xe500d53a391d,0xdc00cd3a391c,0xe200d43b391c,0xda00cc3b391b,0xd000c43b391a,0xd800cb3c391a,0xcf00c33c3919,0xc600bb3c3918,0xbc00b23c3917,0xc400ba3d3917,0xbb00b23d3916,0xb200a93d3915,0xa900a13d3914,0xa800a13e3913,0x9f00993e3912,0x9600903e3911,0x8d00873e3910,0x8e00893f390f,0x8500803f390e,0x7b00773f390d,0x7b00773f380d,0x71006e3f390c,0x6800653f390b,0x5d005b3f380a,0x5200503f3809,0x4700453f3808,0x590058403808,0x50004e403807,0x460045403806,0x3c003b403805,0x320031403804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3801,0x3f3802,0x3f3803,0x3e3804,0x3e3704,0x3e3805,0x3e3806,0x1600143e3707]
  | 50 => #[0x3d3707,0x3d3708,0x1d001b3d3709,0x3400313d370a,0x3c370a,0x2a00273c370b,0x3e003b3c370c,0x3800343b370d,0x4a00463b370e,0x5900553b370f,0x4700423a370f,0x5700523a3710,0x6600603a3711,0x65005e393712,0x72006b393713,0x73006b383714,0x800077383715,0x74006b373715,0x810078373716,0x8d0084373717,0x810077363617,0x8e0083363618,0x9a008e363619,0x900085353619,0x9c009035361a,0x9f009134361b,0xaa009c34361c,0xa1009333361c,0xad009e33361d,0xb900a933361e,0xb000a032361e,0xbc00ab32361f,0xb400a331361f,0xbf00ad313620,0xc300b0303621,0xce00ba303622,0xc600b22f3622,0xca00b52e3623,0xd500bf2e3624,0xda00c22d3625,0xd100b92c3525,0xdc00c32c3526,0xe700cd2c3527,0xe000c62b3527,0xeb00d02b3528,0xe500ca2a3528,0xf000d32a3529,0xe900cd293529,0xf400d629352a,0xee00d028352a,0xf900da28352b,0xf300d427352b,0xfe00dd27352c,0x10300e126352d,0xfd00db25352d,0x10800e425352e,0x10d00e824352f,0x10500e023342f,0x11200eb233530,0x11700ef223531,0x11500ec223431,0x10f00e7213431,0x11a00f0213432,0x12000f4203433]
  | 51 => #[0x11a00ef1f3433,0x12500f71f3434,0x12000f21e3434,0x12b00fb1e3435,0x12500f61d3435,0x12b00fa1c3436,0x13100fe1b3437,0x12e00fb1b3337,0x13601021a3438,0x12f00fa193338,0x13a0103193339,0x13500fe183339,0x140010718333a,0x13b010217333a,0x141010616333b,0x13b010115333b,0x147010a15333c,0x142010514333c,0x13a00fd13323c,0x148010913333d,0x140010212323d,0x14b010a12323e,0x146010611323e,0x141010110323e,0x14d010a10323f,0x14a010610313f,0x13c00fa10303e,0x13000f110303d,0x13500f611303d,0x12a00ed11303c,0x12c00ee122f3c,0x12000e5122f3b,0x12600ea132f3b,0x11a00e1132f3a,0x11400dd142f39,0x10800d3142f38,0x10e00d9152f38,0xff00cc152e37,0xf900c7162e36,0xec00bd162e35,0xf300c3172e35,0xe600b8172e34,0xec00bf182e34,0xe000b4182e33,0xd900af192e32,0xc900a0192d31,0xd000a81a2d31,0xc3009c1a2d30,0xca00a31b2d30,0xbc00971b2d2f,0xb600931c2d2e,0xa700851c2d2d,0xb0008e1d2d2d,0xa100801d2d2c,0xaa00891e2d2c,0x9a007b1e2d2b,0x9400761f2d2a,0x9100731f2c2a,0x7f00631f2c29,0x8a006e202c29,0x78005d202c28,0x710058212c27,0x7e0064222c27,0x6a0052222c26]
  | 52 => #[0x63004c232c25,0x71005a242c25,0x5c0046242c24,0x550040252c23,0x4d003a262c22,0x240015262b21,0x410030272b21,0x3a0029282b20,0x282b1f,0x292b1e,0x28001a2a2b1e,0x2a2b1d,0x2a2b1c,0x2b2b1c,0x2c2b1b,0x2c2b1a,0x2d2b19,0x2e2b19,0x2e2b18,0x2f2a17,0x302a16,0x302a15,0x312a15,0x312a14,0x322a14,0x322a13,0x332a12,0x342a11,0x342a10,0x352910,0x352a0f,0x362a0e,0x36290d,0x37290c,0x38290c,0x38290b,0x38290a,0x39290a,0x392909,0x3a2908,0x3b2907,0x3b2906,0x3c2905,0x3c2805,0x3c2804,0x3d2803,0x3d2802,0x3e2801,0x3f2800,0x402800,0xe000e402801,0x390039412802,0x3f003f412803,0x450045412704,0x5c005b422705,0x620060422706,0x680066422707,0x7a0078432708,0x80007d432709,0x86008343270a,0x90008d44270a,0x96009244270b,0x9c009844270c,0x9c009744260c]
  | 53 => #[0xa2009d44260d,0xb000aa45260e,0xb600af45260f,0xbc00b5452610,0xc300ba452611,0xc900c0452612,0xcf00c6462612,0xd600cb462613,0xdc00d0462614,0xdb00d0462514,0xe200d5462515,0xe800da462516,0xee00df462517,0xf500e4462518,0xfb00e9462519,0x10100ee46251a,0x10800f346251b,0x10d00f746241c,0x11500fd46251d,0x11a010046241e,0x121010546241f,0x127010a462420,0x12e010e462421,0x1340113462422,0x13b0118462423,0x141011c462424,0x143011d452425,0x142011a452325,0x149011f452326,0x14f0123452327,0x1560127452328,0x15c012b452329,0x1580128442329,0x15f012c44232a,0x166013044232b,0x162012d43232b,0x160012a43222b,0x167012d43222c,0x16e013143222d,0x16a012e42222d,0x171013242222e,0x177013642222f,0x174013341222f,0x17b0136412230,0x181013a412231,0x17c0133402131,0x1830137402132,0x17f01343f2132,0x18501373f2133,0x18c013b3f2134,0x18801383e2134,0x18f013b3e2135,0x18b01383d2135,0x19001373d2036,0x18c01343c2036,0x19301373c2037,0x18f01353b2037,0x19601383b2038,0x19201353a2038,0x19901383a2039,0x1960135392039,0x1960131381f3a,0x192012e371f3a,0x19a0131371f3b]
  | 54 => #[0x196012f361f3b,0x199012f351f3c,0x196012d341f3c,0x1920127341e3c,0x19a012a341e3d,0x1960128331e3d,0x1920125321e3d,0x1990128321e3e,0x1960126311e3e,0x1920123301e3e,0x18e01202f1e3e,0x18b011b2f1d3e,0x192011e2f1d3f,0x18e011b2e1d3f,0x18a01192d1d3f,0x18601162c1d3f,0x18201132b1d3f,0x17f010d2b1c3f,0x17b010b2a1c3f,0x1770108291c3f,0x1720105281c3f,0x16e0102271c3f,0x16a00fc271b3f,0x16600f9261b3f,0x15e00f5261b3e,0x15900f1251b3e,0x15500ee241b3e,0x14c00ea241b3d,0x14800e4241a3d,0x14400e0231a3d,0x13b00db231a3c,0x13600d8221a3c,0x12d00d2221a3b,0x12800ce211a3b,0x12300c821193b,0x11a00c321193a,0x11100bd211939,0x10b00b9201939,0x10100b3201938,0xfd00ad201838,0xf300a6201837,0xe900a0201836,0xde0098201835,0xd30091201834,0xc30083201733,0xb7007a201732,0xaa0071201731,0x9d0067201730,0x970061201630,0xa6006f211730,0x99006521172f,0x84005421162e,0x74004721162d,0x62003821162c,0x70004522162c,0x5d003622162b,0x3a001a22152a,0x330016231529,0x231528,0x241527,0x241526,0x251525,0x251524,0x251424]
  | 55 => #[0x261423,0x261422,0x271421,0x271420,0x28141f,0x29141e,0x29141d,0x29131d,0x2a131c,0x2a131b,0x2b131a,0x2c1319,0x2c1318,0x2c1218,0x2d1317,0x2e1317,0x2e1216,0x2e1215,0x381108,0x3d1002,0x3e1001,0xab00a0480e0b,0xe000c24c0d12,0xe900ca4d0d13,0x10b00e0500c18,0x11500e7510b1a,0x11d00ed520b1b,0x12900f4530b1d,0x13500fa540b1f,0x13d0100550b20,0x13a0100550a20,0x1450106560a22,0x1480106560a23,0x150010c570a24,0x1530112580925,0x15a0112580a26,0x1590112580927,0x15d0118590927,0x1600118590928,0x1630118590929,0x167011d5a0929,0x16a011d5a092a,0x16d011d5a092b,0x167011d5a082b,0x16d01235b082c,0x17001235b082d,0x17301235b082e,0x17601285c082e,0x17901285c082f,0x17101285c072f,0x17c01285c0830,0x17301285c0730,0x17601285c0731,0x17801285c0732,0x17d012d5d0733,0x17f012d5d0734,0x173012d5d0634,0x175012d5d0635,0x176012d5d0636,0x178012d5d0637,0x179012d5d0638,0x17701285c0638,0x16501285c0538,0x16601285c0539]
  | 56 => #[0x16701285c053a,0x14d01285c043a,0x14d01285c043b,0x14c01235b043b,0x14d01235b043c,0x14c011d5a043c,0x14c011d5a043d,0x126011d5a033d,0x126011859033d,0x126011859033e,0x126011258033e,0x112011258023e,0x10c010c57023e,0x10c010c57023f,0x106010656023f,0x100010055023f,0x100010055013f,0xfa00fa54013f,0xf400f453013f,0xed00ed52013f,0xed00ed52003f,0xe700e751013f,0xe700e751003f,0xe000e050003f,0xd900d94f003e,0xd100d14e003e,0xca00ca4d003e,0xc200c24c003d,0xb900b94b003d,0xb100b14a003c,0xa800a849003c,0x9e009e48003b,0x94009447003b,0x94009447003a,0x89008946003a,0x7d007d450039,0x700070440038,0x610061430038,0x610061430037,0x4f004f420037,0x4f004f420036,0x380038410035,0x400034,0x400033,0x3f0033,0x3f0032,0x3e0032,0x3e0031,0x3e0030,0x3d0030,0x3d002f,0x380121,0x380120,0x38011f,0x38011e,0x38011d,0x38011c,0x38011b,0x38021b,0x38021a,0x380219,0x380218,0x380217,0x380216]
  | 57 => #[0x380315,0x390314,0x390213,0x390313,0x390312,0x390311,0x390310,0x3a030f,0x3a030e,0x3a040e,0x3a040d,0x3a040c,0x3a040b,0x3b040b,0x3b040a,0x3b0409,0x3b0408,0x3c0408,0x3c0407,0x3c0406,0x3c0506,0x3d0505,0x3d0504,0x3d0503,0x3e0502,0x3e0501,0x3f0501,0x3f0c00,0x400c00,0xc000c400c01,0x150015400c02,0x3b003a410c03,0x40003e410c04,0x450043410c05,0x5a0057420c06,0x5b0057420d06,0x5f005b420d07,0x71006b430d08,0x75006f430d09,0x7a0072430d0a,0x84007c440d0a,0x89007f440d0b,0x97008c450e0c,0x9c008f450e0d,0x9f008f450d0e,0xa80099460e0e,0xad009b460e0f,0xb900a4470e10,0xbd00a6470e11,0xc900ad480e12,0xcd00af480e13,0xd500b8490f13,0xd900b9490f14,0xe400bf4a0f15,0xe800c04a0f16,0xf200c34b0f17,0xf700c44b0f18,0xfc00c64c0f18,0x10000c64c0f19,0x10a00ca4d0f1a,0x10e00ca4d0f1b,0x11500d24e101b,0x11900d34e101c,0x12200d94f101d]
  | 58 => #[0x12700d94f101e,0x12b00e050101e,0x13000e050101f,0x13800e7511020,0x13f00e7511121,0x14300ed521121,0x14500ed521022,0x14b00f4531122,0x15000f4531123,0x15800fa541124,0x1600100551125,0x1650100551126,0x1690106561126,0x16f0106561227,0x173010c571227,0x177010c571228,0x17f0112581229,0x187011859122a,0x18c011859122b,0x18f011d5a122b,0x193011d5a122c,0x19601235b122c,0x19b01235b122d,0x19e01235b132d,0x1a101285c132d,0x1a501285c132e,0x1a8012d5d132e,0x1ad012d5d132f,0x1b001325e132f,0x1b401325e1330,0x1b701385f1330,0x1bb01385f1331,0x1c3013d601332,0x1c6013d601432,0x1cd0141611433,0x1d10141611434,0x1d40146621434,0x1db014b631435,0x1e20150641436,0x1ea0150641537,0x1ec0154651537,0x1f10154651538,0x1f30159661538,0x1f80159661539,0x1fa015e671539,0x202015e67163a,0x204016268163a,0x201016268153a,0x209016268163b,0x20b016669163b,0x20f016669163c,0x211016b6a163c,0x215016b6a173c,0x219016b6a173d,0x216016b6a163d,0x21c016f6b173d,0x220016f6b173e,0x224016f6b183e,0x22601736c183e,0x22a01736c183f,0x22e01736c193f,0x23101736c1a3f,0x22f016f6b1a3f,0x22b016f6b1a3e]
  | 59 => #[0x228016b6a1a3e,0x22c016b6a1b3e,0x227016b6a1b3d,0x2250166691b3d,0x2200166691b3c,0x21e0162681b3c,0x2190162681b3b,0x219015e671c3b,0x214015e671c3a,0x2120159661c3a,0x20d0159661c39,0x20b0154651c39,0x2030150641c38,0x2060157641d38,0x1fe0157631d37,0x1f60157621d36,0x1f10156621d35,0x1ef0156611d35,0x1e70156601d34,0x1e9015e601e34,0x1e1015e5f1e33,0x1d9015d5e1e32,0x1d1015c5d1e31,0x1c9015a5c1e30,0x1c101585b1e2f,0x1c2015f5b1f2f,0x1bd015e5b1f2e,0x1ba015c5a1f2e,0x1b5015b5a1f2d,0x1b2015a591f2d,0x1ac0158591f2c,0x1a90157581f2c,0x1a40155581f2b,0x1a00153571f2b,0x19b0151571f2a,0x192014e561f29,0x18b014d552028,0x1810145541f27,0x1820148542027,0x17d0146542026,0x1790143532026,0x1740140532025,0x16a013b522024,0x1650138522023,0x1610135512023,0x15c0132512022,0x158012e502022,0x152012b502021,0x14901254f2020,0x14a01274f2120,0x14401234f211f,0x14001204e211f,0x13a011c4e211e,0x13601184d211e,0x13001144d211d,0x12b01114d211c,0x12101084c211b,0x11601004b211a,0x11100fc4b2119,0x10d00f94a2219,0x10700f44a2218,0xfc00eb492217,0xf600e7492216,0xeb00dd482215]
  | 60 => #[0xe500d8482214,0xd900ce472213,0xd300c9472212,0xc700be462211,0xc800be462311,0xc200b9462310,0xb500ad45230f,0xaf00a845230e,0xa700a144230e,0xa1009b44230d,0x9b009644230c,0x8b008743230b,0x85008243230a,0x7f007c432309,0x740071422309,0x6e006c422408,0x670066422407,0x610060422306,0x530051412406,0x4c004b412405,0x450044412404,0x3f003e412403,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2500,0x3f2501,0x3f2502,0x3e2503,0x3e2504,0x3e2505,0x3e2506,0x3d2507,0x3d2508,0x3d2609,0x2500223d260a,0x3700333d250b,0x3800343d260b,0x2d00293c260c,0x3f003b3c260d,0x4e00493c260e,0x5b00553c260f,0x6700603c2610,0x72006a3c2611,0x7c00743c2612,0x86007d3c2613,0x87007e3c2713,0x9100873c2714,0x9a008f3c2715,0xa400973c2716,0xad009f3c2717,0xb500a73c2718,0xbe00af3c2719,0xce00bd3d271a,0xd600c43d271b,0xde00cb3d271c,0xe600d13d271d,0xe700d33d281d,0xef00d93d281e,0xf700e03d281f,0xfd00e53e281f,0x10400eb3e2820]
  | 61 => #[0x10c00f13e2821,0x11300f73e2822,0x12001023f2823,0x12801083f2824,0x130010f3f2925,0x13c0119402926,0x13b0117402826,0x144011e402927,0x14f0127412928,0x156012c412929,0x161013542292a,0x168013942292b,0x173014143292c,0x17a014643292d,0x17f014c442a2d,0x1860150442a2e,0x184014d44292e,0x1890153452a2e,0x1900157452a2f,0x197015b452a30,0x19a015e462a30,0x1a10162462a31,0x1a40165472a31,0x1ab0169472a32,0x1b5016f482a33,0x1bf0175492a34,0x1c00178492b34,0x1c7017c492b35,0x1c8017b4a2a35,0x1ca017e4a2b35,0x1d101824a2b36,0x1d401844b2b36,0x1d701864c2b36,0x1dd01894c2b37,0x1e7018f4d2b38,0x1f001934e2b39,0x1f301954f2b39,0x1f501994f2c39,0x1fc019c4f2c3a,0x1fc019a502b3a,0x1fe019e502c3a,0x20501a1502c3b,0x20701a2512c3b,0x20a01a4522c3b,0x21101a6522c3c,0x21301a8532c3c,0x21c01ac542c3d,0x22101b2552d3d,0x21f01ad552c3d,0x22301b3562d3d,0x22a01b5562d3e,0x22c01b7572d3e,0x22e01b8582d3e,0x23101b9592d3e,0x23701bb592d3f,0x23a01bc5a2d3f,0x23c01be5b2d3f,0x23e01c25b2e3f,0x24001c45c2e3f,0x24301c55d2e3f,0x24501c65e2e3f,0x24701c75f2e3f,0x24901cc5f2f3f,0x24501cb602f3e]
  | 62 => #[0x24301c7602e3e,0x24701cd612f3e,0x24101cb612f3d,0x23b01c9612f3c,0x23d01ca622f3c,0x23901cd62303b,0x23301cb62303a,0x22c01c9623039,0x22601c7623038,0x22001c4623037,0x21a01c2623036,0x21501c3623135,0x21301c1613135,0x20d01be613134,0x20601bc613133,0x20001b9613132,0x1fe01b7603132,0x1f801b4603131,0x1f101b1603130,0x1e901ac5f312f,0x1e301a85f312e,0x1da01a35e312d,0x1db01a55e322d,0x1d501a25e322c,0x1cb01995d312b,0x1cc019b5d322b,0x1c601985d322a,0x1bd01925c3229,0x1b4018b5b3228,0x1ae01875b3227,0x1a501805a3226,0x19f017c5a3225,0x19c0179593225,0x1960175593224,0x18d016e583223,0x187016a583222,0x17d0163573221,0x175015c563320,0x16f015856331f,0x165015055331e,0x15c014854331d,0x152013f53331c,0x14c013b53331b,0x142013252331a,0x13d012e523319,0x138012a513319,0x1330125513318,0x12e0121503318,0x129011c503317,0x1230117503316,0x11e01134f3316,0x118010e4f3315,0x10e01044e3314,0x10300fb4d3313,0xfe00f64d3312,0xf800f14c3312,0xf300ec4c3411,0xee00e74b3411,0xe800e24b3410,0xdc00d74a340f,0xd700d24a340e,0xcb00c649340d,0xbe00bb48340c,0xb900b648340b]
  | 63 => #[0xac00a947340a,0xa400a246340a,0x9f009c463409,0x990097463408,0x90008e453408,0x8b0089453407,0x7b007a443406,0x6a006a433405,0x650065433404,0x570057423404,0x520051423403,0x3a003a413402,0x380038413401,0xf000f403401,0x403500,0x3f3500,0x3e3501,0x3d3501,0x3d3502,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x37350b,0x34350e,0x333510,0x333611,0x323612,0x313613,0x313614,0x303614,0x50004303615,0xa00072f3616,0xf000a2f3617,0xf000a2e3617,0x14000d2e3618,0x1800102e3619,0x1c00132d361a,0x4100352d361b,0x47003a2c361c,0x5f00512c361d,0x6400552b361e,0x7700672b361f,0x7c006b2a3620,0x8c007b2a3621,0x9b00882a3622,0x91007f293622,0xa0008c293623,0xae0099293624,0xbb00a5293625,0xb3009d283625,0xc000a8283626,0xce00b6283727,0xd200b7273628,0xd300b9273728,0xdf00c4273729,0xeb00ce27372a,0xf600d827372b]
  | 64 => #[0x10c00eb27372d,0x10600e526372d,0x11100ee26372e,0x11c00f726372f,0x12600ff263730,0x1300108263731,0x13a0110263732,0x1440118263733,0x149011d273733,0x1530124273734,0x15d012c273735,0x1660133273736,0x174013e283737,0x17d0145283738,0x17f0148283838,0x186014c283739,0x18c0152293839,0x195015929383a,0x199015c2a383a,0x1a201632a383b,0x1a601662b383b,0x1af016c2b383c,0x1b201702c383c,0x1bb01762c383d,0x1bf01792d383d,0x1cb01812e383e,0x1ce01842f383e,0x1d2018730383e,0x1da018d30383f,0x1de019031383f,0x1e1019332383f,0x1e4019533383f,0x1e8019834383f,0x1eb019b35383f,0x1ee019e36383f,0x1f101a037383f,0x1f501a338383f,0x1f801a639383f,0x1f101a339393e,0x1f301a33a383e,0x1f801a93b393e,0x1f601a63b383e,0x1fb01ab3c393e,0x1f301a73c393d,0x1f601a93d393d,0x1f901ac3e393d,0x1f201a73e393c,0x1f501aa3f393c,0x1f801ac40393c,0x1f001a840393b,0x1f301aa41393b,0x1ee01a842393a,0x1f101aa43393a,0x1e901a5433939,0x1e501a3443938,0x1e001a1453937,0x1dc019f463936,0x1d4019a463935,0x1d7019c473935,0x1d00197473934,0x1cb0195483933,0x1c40190483932,0x1bd018b483931,0x1c0018e493931]
  | 65 => #[0x1b90189493930,0x1b2018449392f,0x1b501874a392f,0x1ae01824a392e,0x1a6017d4a392d,0x19f01784a392c,0x19c01764b392b,0x19501714b392a,0x18e016b4b3929,0x18701664b3928,0x18001614b3927,0x179015b4b3926,0x17201564b3925,0x16b01514b3924,0x164014b4b3923,0x15d01464b3922,0x15701414b3921,0x150013b4b3920,0x14901364b391f,0x14201304b391e,0x13c012b4b391d,0x13501254b391c,0x12a011b4a391b,0x12301164a391a,0x11d01104a3919,0x116010a4a3918,0x10b0100493917,0x10400fa493916,0xfe00f4493915,0xf700ef493914,0xeb00e4483913,0xe500de483912,0xde00d8483911,0xd200cc473910,0xcb00c647390f,0xc500c147390e,0xbe00ba46390e,0xb800b446390d,0xb200ae46390c,0xa400a145390b,0x9d009b45390a,0x8e008c443909,0x880086443908,0x820080443907,0x770076433907,0x710070433906,0x6b006a433905,0x580057423904,0x3a003a413902,0x380038413901,0x1d00142d3817,0x29001c2b381a,0x31002229381c,0x34002429381d,0x38002628381e,0x3b002927381f,0x550046273820,0x410033263820,0x5d004d263821,0x4b003b253821,0x640053253822,0x790067253823,0x6c005a243823,0x80006c243824]
  | 66 => #[0x730060233824,0x860072233825,0x7b0066223825,0x8d0077223826,0x94007d213827,0xa4008c213828,0x9b0083203828,0xab0091203829,0xb100961f382a,0xc000a41f382b,0xb7009c1e382b,0xc600a91e382c,0xbe00a11d382c,0xcc00ae1d382d,0xd300b31c382e,0xe000be1c382f,0xd900b81b382f,0xe600c31b3830,0xdf00bd1a3830,0xed00c81a3831,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11000e3163736,0x11f00f0163837,0x11900eb153837,0x11700e8153737,0x12300f2153738,0x11d00ec143738,0x12900f6143739,0x12400f1133739,0x13000fb13373a,0x13b010413373b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x154011611373e,0x15f011e11373f,0x15c011b11363f,0x161012012363f,0x165012413363f,0x16a012814363f,0x16e012c15363f,0x164012415363e,0x168012816363e,0x16d012c17363e,0x171013018363e,0x167012818363d,0x16b012c19363d,0x15f012119353c,0x16501291a363c,0x16301261a353c,0x168012a1b353c,0x15d01221b353b,0x16201261c353b,0x166012a1d353b]
  | 67 => #[0x15c01231d353a,0x16101271e353a,0x157011f1e3539,0x15b01231f3539,0x1600127203539,0x1560120203538,0x15b0124213538,0x151011c213537,0x1550121223537,0x14b0119223536,0x150011d233536,0x14b011a243535,0x1440114253434,0x1460117253534,0x14a011b263534,0x13f0111263433,0x1440115273433,0x13a010e273432,0x135010b283431,0x13a010f293431,0x1300108293430,0x13101092b342f,0x12701022b342e,0x12c01062c342e,0x12300ff2c342d,0x12801042d342d,0x11e00fc2d342c,0x11a00f92e342b,0x11600f62f342a,0x11200f4303429,0x10900ec303428,0x10d00ef313328,0x10300e7313327,0x10000e5323326,0xf600dd323325,0xfc00e3333325,0xf300da333324,0xef00d8343323,0xec00d6353322,0xe300ce353321,0xe000cc363320,0xd600c436331f,0xdd00cb37331f,0xd400c237331e,0xca00ba37331d,0xc800b838331c,0xc500b739331b,0xbc00ae39331a,0xbb00ad39321a,0xb900ad3a3219,0xb000a43a3218,0xa6009b3a3217,0xae00a43b3217,0xa5009b3b3216,0x9b00923b3215,0x9b00923c3214,0x9100893c3213,0x87007f3c3212,0x8700813d3211,0x7d00773d3210,0x73006e3d320f,0x7500713e320e,0x6b00673e320d,0x6a00663e310d]
  | 68 => #[0x60005d3e320c,0x5500523e320b,0x4800453e310a,0x50004d3f3109,0x4400433f3108,0x3800373f3107,0x2a00293f3106,0x1700163f3105,0x3f3104,0x3f3103,0x3f3102,0x3f3101,0x3f3100,0x3f3002,0x3f3003,0x3f3004,0x1700163f3005,0x3e3006,0xe000c3e3007,0x2900273e3008,0x3a00383e3009,0x4700453e300a,0x2f002c3d300a,0x40003d3d300b,0x4e004b3d300c,0x5b00573d300d,0x5700523c300e,0x64005e3c300f,0x63005d3c2f0f,0x60005a3b2f10,0x6d00663b2f11,0x7800713b2f12,0x7800703a2f13,0x83007b3a2f14,0x83007a392f15,0x8f0084392f16,0x99008e392f17,0x8f0084382f17,0x9a008e382f18,0xa50098382f19,0x9c008f372f19,0xa50097372e1a,0xa70099372f1a,0xa8009a362f1b,0xb200a2362e1c,0xa90099352e1c,0xb400a3352e1d,0xbe00ac352e1e,0xb600a4342e1e,0xc100ae342e1f,0xc400af332e20,0xce00b8332e21,0xc600b1322e21,0xd100ba322e22,0xd400bc312e23,0xd700be302e24,0xe200c7302e25,0xd900be2f2d25,0xe300c72f2d26,0xe700c92e2d27,0xeb00cc2d2d28,0xf500d42d2d29,0xee00ce2c2d29,0xf900d72c2d2a]
  | 69 => #[0xf200d12b2d2a,0xfd00d92b2d2b,0xf700d32a2d2b,0x10100dc2a2d2c,0x10500de292d2d,0x10700df282c2e,0x10900e1282d2e,0x10e00e4272d2f,0x10c00e1272c2f,0x10600dc262c2f,0x11000e4262c30,0x11a00ec262c31,0x11500e7252c31,0x10f00e2242c31,0x11900ea242c32,0x11e00ed232c33,0x11900e8222c33,0x12300f0222c34,0x11d00eb212c34,0x11b00e8212b34,0x12800f3212c35,0x12200ee202c35,0x12a00f2202b36,0x12500ee1f2b36,0x12f00f51f2b37,0x12a00f11e2b37,0x12500ec1d2b37,0x12f00f41d2b38,0x12a00ef1c2b38,0x13400f71c2b39,0x12f00f21b2b39,0x13a00fa1b2b3a,0x13200f21a2a3a,0x13500f51a2b3a,0x13700f5192a3b,0x13200f0182a3b,0x13c00f8182a3c,0x13700f4172a3c,0x13200ef162a3c,0x13d00f7162a3d,0x13800f2152a3d,0x13500ee15293d,0x13e00f6142a3e,0x13a00f214293e,0x13500ed13293e,0x13000e812293e,0x13b00f112293f,0x13600ec11293f,0x13200e811283f,0x12d00e310283f,0x12900df10273f,0x11e00d610273e,0x11200ce10273d,0x11800d311273d,0x11400ce11263d,0x10800c511263c,0x10e00cb12263c,0x10200c212263b,0x10900c713263b,0xfd00be13263a,0xf900ba13253a,0xf700ba142639,0xf300b6142539,0xe600ac142538]
  | 70 => #[0xed00b2152538,0xe000a8152537,0xdb00a4162536,0xcd009a162535,0xd500a1172535,0xd1009c172435,0xc30091172434,0xcb0098182434,0xbd008d182433,0xb80089192432,0xa9007d192431,0xb200851a2431,0xa300781a2430,0xa8007d1b2330,0x9d00741b242f,0x92006b1c232e,0x81005c1c232d,0x8c00671d232d,0x7a00571d232c,0x8600621e232c,0x7400521e232b,0x6d004d1f232a,0x5600391f2329,0x660048202329,0x4e0033202328,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252121,0x262121,0x272120,0x27211f,0x28211e,0x29211e,0x29211d,0x29211c,0x2a211c,0x2b211b,0x2b211a,0x2b201a,0x2c2019,0x2d2019,0x2d2018,0x2d2017,0x2e2017,0x2f2016,0x2f2015,0x302015,0x302014,0x312014,0x312013,0x321f12,0x322012,0x332011,0x331f10,0x341f10,0x341f0f,0x351f0e,0x351f0d]
  | 71 => #[0x361f0d,0x361f0c,0x371f0c,0x371f0b,0x381f0a,0x391f09,0x391f08,0x3a1e08,0x3a1e07,0x3b1e06,0x3b1e05,0x3c1e04,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x3f1d00,0x401d00,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x550054421d04,0x5a0059421d05,0x60005e421d06,0x6c006b431d06,0x71006f431c07,0x770074431c08,0x81007e441c08,0x870083441c09,0x8c0088441c0a,0x9a0095451c0b,0xa0009a451c0c,0xa5009e451c0d,0xb200ab461c0e,0xb800af461c0f,0xb700ae461b0f,0xbd00b3461b10,0xc200b7461b11,0xc900bd471b11,0xce00c2471b12,0xd400c6471b13,0xda00ca471b14,0xdf00ce471b15,0xeb00d8481b16,0xef00da481a17,0xf500de481a18,0xfb00e2481a19,0x10000e5481a1a,0x10600e9481a1b,0x10b00ee491a1b,0x10c00ed481a1c,0x11600f5491a1d,0x11c00f8491a1e,0x11a00f549191e,0x12000f849191f,0x12600fb491920,0x12b00fe491921,0x1310101491922,0x1370104491923,0x1330100481923,0x13d0107491924,0x13e0106481925,0x13c0102481825,0x1420104481826]
  | 72 => #[0x1480106481827,0x14e0109481828,0x154010b481829,0x1500108471829,0x156010a47182a,0x15b010c47182b,0x159010747172b,0x15f010847172c,0x165010a47172d,0x161010846172d,0x167010a46172e,0x16d010b46172f,0x166010245162f,0x16f010b451730,0x1720105451631,0x16f0103441631,0x1740105441632,0x1770104431633,0x17d0106431634,0x17600fc421534,0x17f0105421635,0x17c00fd421535,0x17e00fd411536,0x18400fe411537,0x18100fd401537,0x18700fe401538,0x18300fc3f1538,0x17f00f43f1438,0x18200f33e1439,0x18400f33d143a,0x18000f13c143a,0x18600f23c143b,0x18200f13b143b,0x18000e83a133c,0x17c00e639133c,0x18200e739133d,0x17f00e638133d,0x17b00e437133d,0x18100e537133e,0x17800db36123e,0x17400d935123e,0x17000d834123e,0x17700d934123f,0x17300d733123f,0x16f00d632123f,0x16500cb31113f,0x16100c930113f,0x15d00c72f113f,0x15700be2f103f,0x15900c52e113f,0x15300bc2e103f,0x14e00ba2d103f,0x14a00b72c103f,0x14500b52b103f,0x13e00b32b103e,0x13300a82a0f3e,0x12e00a5290f3e,0x12700a3290f3d,0x12200a0280f3d,0x1160094270e3d,0x10e0091270e3c,0x109008e260e3c,0x101008b260e3b,0xf3007e250d3b]
  | 73 => #[0xfb0087250e3b,0xeb007a250d3a,0xe20076250d39,0xdc0072240d39,0xd3006e240d38,0xc30060230c38,0xc10060240c37,0xaf0055230c36,0xa40050230c35,0x990049230c34,0x810038230b33,0x740031230b32,0x650028230b31,0x53001e230b30,0x3f0011230a30,0x3d0012230b2f,0x230a2e,0x240a2d,0x240a2c,0x240a2b,0x24092a,0x25092a,0x250929,0x250928,0x260927,0x260926,0x260925,0x270924,0x270824,0x270823,0x280822,0x280821,0x290820,0x29071f,0x29081f,0x2a081e,0x2a071d,0x2b071c,0x2c071b,0x2c071a,0x2d0719,0x2d0718,0x2d0618,0x2e0617,0x2f0616,0x2f0615,0x300614,0x300613,0x310613,0x310612,0x320611,0x320610,0x320510,0x33050f,0x34050f,0x34050e,0x34050d,0x35050d,0x36050c,0x36050b,0x36040b,0x37040a,0x380409,0x380408]
  | 74 => #[0x390407,0x3a0407,0x3a0406,0x3a0405,0x3b0405,0x3c0404,0x3c0403,0x3c0303,0x3d0302,0x3e0301,0x3e0300,0x3f0300,0x400300,0x90009400301,0x380038410201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420204,0x610061430205,0x700070440205,0x700070440206,0x7d007d450207,0x890089460208,0x890089460209,0x890089460109,0x94009447010a,0x94009447010b,0x9e009e48010b,0x9e009e48010c,0xa800a849010d,0xa800a849010e,0xb100b14a010e,0xb100b14a000f,0xb900b94b010f,0xb900b94b0110,0xc200c24c0011,0xca00ca4d0012,0xca00ca4d0013,0xd100d14e0013,0xd100d14e0014,0xd100d14e0015,0xd900d94f0015,0xd900d94f0016,0xe000e0500016,0xe000e0500017,0xe700e7510018,0xe700e7510019,0xed00ed52001a,0xf400f453001b,0xf400f453001c,0xfa00fa54001d,0xfa00fa54001e,0x100010055001f,0x1060106560020,0x1060106560021,0x10c010c570022,0x10c010c570023,0x1120112580023,0x1120112580024,0x1180118590025,0x1180118590026,0x11d011d5a0027,0x11d011d5a0028]
  | 75 => #[0x12301235b0028,0x12301235b0029,0x12301235b002a,0x12801285c002a,0x12801285c002b,0x12801285c002c,0x12d012d5d002c,0x12d012d5d002d,0x12d012d5d002e,0x13201325e002f,0x12d012d5d002f,0x13201325e0030,0x13201325e0031,0x13801385f0032,0x13801385f0033,0x13801385f0034,0x13801385f0035,0x13801385f0036,0x13d013d600036,0x13d013d600037,0x13801385f0037,0x13d013d600038,0x13801385f0038,0x13801385f0039,0x13d013d600039,0x13801385f003a,0x13801385f003b,0x13801385f003c,0x13201325e003c,0x13201325e003d,0x12d012d5d003d,0x12d012d5d003e,0x12801285c003e,0x12301235b003e,0x12301235b003f,0x11d011d5a003f,0x118011859003f,0x112011258003f,0x10c010c57003f,0xd100d14e013c,0xca00ca4d013b,0xc200c24c013b,0xc200c24c013a,0xb900b94b013a,0xb100b14a0139,0xf000b14a0239,0xee00a8490239,0xee00a8490238,0xec009e480238,0xeb009e480237,0xe90094470237,0xe90094470236,0x1050089460336,0xe50089460235,0x100007d450335,0xfe007d450334,0xfb0070440334,0xf80070440333,0xf20061430332,0x1040061430432,0x100004f420432,0xfd004f420431,0xfa004f420430,0xf6003a410430]
  | 76 => #[0xf2003a41042f,0xea003a40042e,0xe6003a40042d,0xed00483f052d,0xe900483f052c,0xe500483f052b,0xdf00483e052b,0xda00483e052a,0xd600483e0529,0xd800543d0629,0xd300543d0628,0xce00543d0627,0xc900543d0626,0xc200523c0626,0xbd00523c0625,0xb700513c0624,0xb200503c0623,0xac00503c0622,0xab00583b0722,0xa500563b0721,0x9e00553b0720,0x9800533b071f,0x9100513b071e,0x7f00483a071d,0x8600503a081d,0x7e004d3a081c,0x7000403a071b,0x7600493a081b,0x6e00443a081a,0x65003f3a0819,0x5b00393a0818,0x5100323a0817,0x46002a3a0816,0x4c00313a0916,0x3f00283a0915,0x30001c3a0914,0x1b000c3a0913,0x3a0912,0x2d001c3b0912,0x18000b3b0911,0x3b0910,0x3b090f,0x3b090e,0x3b0a0e,0x3b0a0d,0x3b0a0c,0x3b0a0b,0x3c0a0a,0x3c0a09,0x3c0a08,0x3c0b08,0x3d0b07,0x3d0a06,0x3d0b06,0x3d0b05,0x3d0b04,0x3e0b03,0x3e0b02,0x3e0b01,0x3f0b01,0x380038410c02,0x40003f410d04,0x560054420d05,0x6c0068430d07]
  | 77 => #[0x7c0076440d08,0x800079440d09,0x8e0085450d0a,0x920087450d0b,0x930089450e0b,0xa00094460e0c,0xa40096460e0d,0xb000a0470e0e,0xb400a2470e0f,0xc000aa480e10,0xc400ab480e11,0xcf00b2490e12,0xd900b74a0e13,0xdb00bc4a0f13,0xdf00bd4a0f14,0xe900c24b0f15,0xee00c34b0f16,0xf300c54c0f16,0xf700c64c0f17,0x10100ca4d0f18,0x10500ca4d0f19,0x10c00d24e1019,0x11000d24e101a,0x11800d94f0f1b,0x11900d94f101b,0x12200e050101c,0x12700e050101d,0x13000e751101e,0x13800ed52101f,0x13c00ed521020,0x14300f4531120,0x14700f4531121,0x14b00fa541121,0x14f00fa541122,0x1580100551123,0x15c0100551124,0x1600106561124,0x168010c571125,0x16c010c571126,0x1700112581126,0x1760112581227,0x17e0118591228,0x1830118591229,0x186011d5a1229,0x18e01235b122a,0x19201235b122b,0x19c01285c132c,0x1a1012d5d122d,0x1a4012d5d132d,0x1a701325e132d,0x1ab01325e132e,0x1b301385f132f,0x1ba013d601330,0x1bd013d601430,0x1c40141611431,0x1c90141611432,0x1cb0146621432,0x1d00146621433,0x1d7014b631434,0x1de0150641435,0x1e10150641535,0x1e80154651536,0x1ef0159661537,0x1f6015e671538]
  | 78 => #[0x1fc0162681539,0x2000162681639,0x207016669163a,0x22c016f6b193f,0x22d016b6a1a3f,0x22a0166691b3e,0x2230162681b3d,0x220015e671b3d,0x21b015e671b3c,0x21e015e671c3c,0x21c0159661c3c,0x2170159661c3b,0x2150154651c3b,0x2100154651c3a,0x20d0150641c3a,0x206014e631c39,0x2080157631d39,0x2010157621d38,0x1f90156611d37,0x1f70156601d37,0x1f10156601d36,0x1e901565f1d35,0x1ec015e5f1e35,0x1e9015e5e1e35,0x1e4015d5e1e34,0x1e1015d5d1e34,0x1dc015c5d1e33,0x1d3015b5c1e32,0x1cb015a5b1e31,0x1c801595a1e31,0x1c5015e5a1f30,0x1c2015d591f30,0x1bd015c591f2f,0x1b40159581f2e,0x1ab0156571f2d,0x1a60155571f2c,0x1a30153561f2c,0x19a014f551f2b,0x19c015455202b,0x196015155202a,0x193014f54202a,0x18d014d542029,0x1840148532028,0x17b0143522027,0x1760140522026,0x172013d512026,0x1690138502025,0x1640137502124,0x15b01314f2123,0x155012e4f2122,0x151012a4e2122,0x14b01274e2121,0x142011f4d2120,0x13c011c4d211f,0x13801184c211f,0x13201144c211e,0x12f01124b221e,0x129010e4b221d,0x123010a4b221c,0x11801014a221b,0x11200fd4a221a,0x10e00f849221a,0x10800f4492219,0xfd00eb482218]
  | 79 => #[0xf700e6482217,0xeb00dc472216,0xec00dd472316,0xe600d8472315,0xda00ce462314,0xd400c9462313,0xc700bd452312,0xc100b8452311,0xb400ac442310,0xad00a644230f,0xa700a144240e,0x9f009943240e,0x99009343240d,0x92008e43240c,0x8c008843240b,0x82007e42240b,0x7b007842240a,0x750072422409,0x5a0058412407,0x4c004b412505,0x2e002e402404,0x240024402503,0x1a001a402502,0xe000e402501,0x402500,0x3f2503,0x3f2603,0x3e2604,0x3e2605,0x3e2606,0x3e2607,0x22001f3e2608,0x3300313e2609,0x41003e3e260a,0x4e004a3e260b,0x4e004b3e270b,0x5a00553e270c,0x64005f3e270d,0x54004f3d270d,0x6e00693e270e,0x7800723e270f,0x81007a3e2710,0x8a00823e2711,0x93008a3e2712,0x9c00923e2713,0xa5009b3e2814,0xad00a23e2815,0xad00a13e2715,0xb600aa3e2816,0xbe00b13e2817,0xc600b83e2818,0xcd00bf3f2818,0xd500c63f2819,0xdd00cc3f281a,0xe400d23f281b,0xec00d93f281c,0xfa00e540281d,0xfb00e640291d,0x10200ec40291e,0x10900f240291f,0x11600fd412920,0x11d0102412921,0x1240108412922,0x1300111422923]
  | 80 => #[0x1370117422924,0x1430122432a25,0x14a0127432a26,0x1490125432926,0x155012f442a27,0x15c0134442a28,0x167013c452a29,0x16e0141452a2a,0x1780149462a2b,0x17f014d462a2c,0x1820150472a2c,0x18b0157472b2d,0x195015e482b2e,0x19f0165492b2f,0x1a50169492b30,0x1a9016c4a2b30,0x1af01704a2b31,0x1b901764b2b32,0x1c3017c4c2b33,0x1ce01854d2c34,0x1d501894d2c35,0x1d8018b4e2c35,0x1e101904f2c36,0x1e40192502c36,0x1ea0195502c37,0x1f4019a512c38,0x1f6019c522c38,0x1fd019f522c39,0x20101a4532d39,0x20b01a9542d3a,0x21401ad552d3b,0x21601af562d3b,0x21f01b3572d3c,0x22201b4582d3c,0x22801b6582d3d,0x22c01bc592e3d,0x22f01bd5a2e3d,0x23801c15b2e3e,0x23a01c25c2e3e,0x23c01c35d2e3e,0x24701cb5e2f3f,0x24b01cd602f3f,0x24e01ce612f3f,0x25001cf622f3f,0x25201d462303f,0x25401d563303f,0x24e01d363303e,0x25001d464303e,0x24a01d364303d,0x24c01d764313d,0x24401d164303c,0x24501d564313c,0x23f01d464313b,0x24201d565313b,0x23b01d365313a,0x23901d264313a,0x23301d0643139,0x22d01cd643138,0x22e01d1643238,0x22801cf643237,0x22201cc643236,0x21f01ca633236,0x21901c8633235,0x21301c5633234]
  | 81 => #[0x20a01c1623233,0x20401be623232,0x20601c0623332,0x20301be613332,0x1fb01b9613231,0x1fd01bb613331,0x1f701b8613330,0x1ee01b360332f,0x1e801af60332e,0x1df01aa5f332d,0x1d601a45e332c,0x1d001a05e332b,0x1c7019a5d332a,0x1c101965d3329,0x1bf01955c3429,0x1b901915c3428,0x1af01895b3327,0x1b0018a5b3427,0x1aa01865b3426,0x1a701845a3426,0x1a1017f5a3425,0x1980178593424,0x18e0171583423,0x188016d583422,0x17f0165573421,0x1790161573420,0x175015d563420,0x170015956341f,0x166015155341e,0x15d014a54351d,0x153014053341c,0x14d013d53351b,0x144013452351a,0x13e012f523519,0x13a012b513519,0x1340126513518,0x12f0122503518,0x12a011d503517,0x11f01144f3516,0x115010a4e3515,0x10f01064e3514,0x10400fc4d3513,0xfe00f74d3512,0xf900f24c3512,0xf300ed4c3511,0xee00e74b3511,0xe800e24b3510,0xdd00d74a350f,0xdd00d84a360f,0xd100cc49360e,0xcb00c749360d,0xbf00bb48360c,0xb200af47360b,0xac00aa47360a,0xa500a246360a,0x9f009d463609,0x990098463608,0x91008f453608,0x810080443607,0x7c007b443606,0x6b006a433605,0x650065433604,0x570057423604,0x520052423603]
  | 82 => #[0x3a003a413602,0x380038413601,0xf000f403601,0x403600,0x3f3700,0x3e3701,0x3d3701,0x3d3702,0x3d3703,0x3c3703,0x3c3704,0x3b3705,0x3a3706,0x3a3707,0x393708,0x383709,0x38370a,0x37370a,0x37370b,0x37370c,0x36370c,0x36370d,0x35370d,0x35370e,0x34370f,0x343710,0x333811,0x30002333812,0x323712,0x90006323813,0xe000a323814,0xe000a313814,0x13000d313815,0x180011313816,0x1d0014303817,0x36002c303818,0x3b00312f3819,0x5500492f381a,0x4000362e381a,0x59004d2e381b,0x6d00602e381c,0x5e00512d381c,0x7100632d381d,0x8200732d381e,0x8700772c381f,0x9600852c3820,0xa400922c3821,0xb1009e2c3822,0xaa00972b3922,0xb700a32b3923,0xc200ad2b3824,0xc400af2b3924,0xd000b92b3925,0xd400bd2a3926,0xe000c72a3927,0xeb00d12a3928,0xf600db2a3929,0x10100e42a392a,0x10c00ed2a392b,0x11600f62a392c,0x12000ff2a392d,0x12a01072a392e,0x134010f2a392f,0x13e01172a3930]
  | 83 => #[0x148011f2a3931,0x15101272a3932,0x15301292a3a32,0x15b012e2a3933,0x16a013c2b3a34,0x17301432b3a35,0x17d014a2b3a36,0x181014e2c3a36,0x18a01542c3a37,0x193015b2c3a38,0x197015f2d3a38,0x19f01652d3a39,0x1a8016c2d3a3a,0x1ac016f2e3a3a,0x1b501752e3a3b,0x1b801782f3a3b,0x1c1017e2f3a3c,0x1c50181303a3c,0x1c80184313a3c,0x1d1018a313a3d,0x1d4018d323a3d,0x1d70190333a3d,0x1e10198333b3e,0x1e30198343a3e,0x1e5019b343b3e,0x1e8019e353b3e,0x1f401a6363b3f,0x1f701a9373b3f,0x1fa01ab383b3f,0x1fd01ae393b3f,0x20001b03a3b3f,0x20301b33b3b3f,0x20601b63c3b3f,0x20901b83d3b3f,0x20c01bb3e3b3f,0x20801b83f3b3e,0x20b01bb403b3e,0x20d01bd413b3e,0x20601b9413b3d,0x20801bb423b3d,0x20b01bd433b3d,0x20301b8433b3c,0x20601bb443b3c,0x20901bd453b3c,0x20301bb453c3b,0x20401bb463b3b,0x20101bb473c3a,0x1ff01b8473b3a,0x1fc01b8483c39,0x1f701b6493c38,0x1f001b1493c37,0x1f201b44a3c37,0x1eb01af4a3c36,0x1e701ad4b3c35,0x1df01a84b3c34,0x1e201ab4c3c34,0x1db01a64c3c33,0x1d401a14c3c32,0x1cd019c4c3c31,0x1d0019f4d3c31,0x1c9019a4d3c30,0x1c101954d3c2f,0x1ba01904d3c2e,0x1b6018e4e3c2d]
  | 84 => #[0x1af01884e3c2c,0x1a801834e3c2b,0x1a2017e4e3c2a,0x19b01794e3c29,0x19401744e3c28,0x18d016f4e3c27,0x18601694e3c26,0x17f01644e3c25,0x178015f4e3c24,0x17201594e3c23,0x16b01544e3c22,0x161014b4d3c21,0xed00cb1b3b30,0xed00c9193b31,0x10000da183b33,0x10d00e4183b34,0x10700df173b34,0x11300e9173b35,0x11a00ee163b36,0x12600f8163b37,0x12000f3153b37,0x12c00fd153b38,0x12700f8143b38,0x1330101143b39,0x12d00fc133b39,0x1390106133b3a,0x1450110133b3b,0x140010b123b3b,0x14b0114123b3c,0x157011d123b3d,0x1620126123b3e,0x166012a133b3e,0x1710133133b3f,0x1740134143a3f,0x1760137143b3f,0x1780138153a3f,0x17c013c163a3f,0x1800140173a3f,0x1850143183a3f,0x17f013f193a3e,0x18301431a3a3e,0x18701471b3a3e,0x17d013f1b3a3d,0x18101431c3a3d,0x18501471d3a3d,0x17b01401d3a3c,0x17f01431e3a3c,0x18201451f393c,0x17a01401f3a3b,0x17c014120393b,0x180014521393b,0x176013e21393a,0x17b014122393a,0x171013a223939,0x175013e233939,0x170013b243938,0x16b0137253937,0x16f013b263937,0x1650134263936,0x16a0138273936,0x1650135283935,0x15b012d283934,0x1600131293934,0x15f01322b3933]
  | 85 => #[0x156012b2b3932,0x14c01232b3931,0x14f01262c3831,0x15101282c3931,0x14c01252d3930,0x14b01232d3830,0x14601202e382f,0x142011d2f382e,0x13d011a30382d,0x134011230382c,0x139011731382c,0x130011031382b,0x135011432382b,0x12c010d32382a,0x128010a333829,0x1240108343828,0x11b0100343827,0x11700fe353826,0x10e00f6353825,0x11400fb363825,0x10b00f4363824,0x11000f9373824,0x10600f0373723,0x10800f1373823,0xfe00ea373822,0xfa00e6383721,0xf100de383720,0xf700e4393720,0xee00dd39371f,0xec00db3a371e,0xe300d33a371d,0xda00cb3a371c,0xe100d23b371c,0xd800ca3b371b,0xcf00c23b371a,0xd600c93c371a,0xcd00c13c3719,0xc400b93c3718,0xbb00b13c3717,0xc300b83d3717,0xba00b03d3716,0xb100a83d3715,0xa7009f3d3714,0xa700a03e3713,0x9e00973e3712,0x9e00973e3612,0x94008e3e3611,0x8b00853e3610,0x8c00873f360f,0x83007f3f360e,0x7a00763f360d,0x70006d3f360c,0x6600633f360b,0x5c005a3f360a,0x590057403608,0x4f004e403607,0x460045403606,0x3c003b403605,0x320031403604,0x270027403603,0x1c001b403602,0x1b001b403502,0xf000f403501,0x3f3501]
  | 86 => #[0x3f3502,0x3f3503,0x3e3504,0x3e3505,0x3e3506,0x3d3507,0x3d3508,0x1b00193d3509,0x3c340a,0x2800253c350b,0x3c00393c350c,0x3c00383c340c,0x3500313b340d,0x4800433b340e,0x5700523b340f,0x44003f3a340f,0x54004f3a3410,0x63005d3a3411,0x62005b393412,0x700068393413,0x700068383414,0x7d0074383415,0x700068373415,0x7e0074373416,0x8a0080373417,0x7e0074363317,0x8c0081363418,0x98008c363419,0x8c0081353319,0x99008c35331a,0x9b008d34331b,0xa7009834331c,0x9d008f33331c,0xa9009a33331d,0xb500a433331e,0xac009c32331e,0xb800a632331f,0xaf009e31331f,0xbb00a8313320,0xbe00ab303321,0xca00b5303322,0xc200ad2f3322,0xc600b02e3323,0xc400ae2e3223,0xd100ba2e3324,0xd500bd2d3325,0xd300bb2d3225,0xcc00b42c3225,0xd700bd2c3226,0xe200c72c3227,0xdb00c02b3227,0xe600ca2b3228,0xe000c32a3228,0xeb00cd2a3229,0xe400c7293229,0xef00d029322a,0xe900ca28322a,0xf400d328322b,0xf700d425322d,0x10000db25312e,0x10500de24312f,0xff00d823312f,0x10a00e1233130,0x10f00e5223131]
  | 87 => #[0x10900df213131,0x11400e8213132,0x11900ec203133,0x11300e61f3133,0x11e00ef1f3134,0x11900ea1e3134,0x11600e71e3034,0x12400f31e3135,0x11e00ee1d3135,0x12100ee1c3036,0x12700f21b3037,0x12d00f61a3038,0x12700f1193038,0x13200f9193039,0x12d00f5183039,0x13800fd18303a,0x13300f817303a,0x13900fc16303b,0x13600f9162f3b,0x13100f4152f3b,0x13c00fd152f3c,0x13700f8142f3c,0x13100f3132f3c,0x13d00fc132f3d,0x13800f7122f3d,0x1430100122f3e,0x13e00fb112f3e,0x13b00f7112e3e,0x13600f3102e3e,0x14100fb102e3f,0x13e00f8102d3f,0x13200ef102d3e,0x12f00eb102c3e,0x12400e2102c3d,0x12900e7112c3d,0x11d00de112c3c,0x12000e0122b3c,0x11400d6122b3b,0x11a00dc132b3b,0x10e00d2132b3a,0x10800cf142b39,0xfc00c5142b38,0x10200cb152b38,0xf200bd152a37,0xec00b9162a36,0xdf00ae162a35,0xe600b5172a35,0xd900aa172a34,0xe000b1182a34,0xd300a6182a33,0xd000a2182933,0xcd00a1192a32,0xca009e192932,0xbc0092192931,0xc400991a2931,0xb6008d1a2930,0xbe00951b2930,0xaf00891b292f,0xa900841c292e,0x9a00771c292d,0xa300801d292d,0x9300721d292c,0x8f006e1d282c,0x9a00781e282c]
  | 88 => #[0x8900691e282b,0x8300641f282a,0x6f00531f2829,0x7c005f202829,0x68004d202828,0x610047212827,0x6f0055222827,0x590041222826,0x55003c222726,0x52003b232825,0x63004b242825,0x45002f242724,0x3d0028252723,0x340021262722,0x262721,0x2a0019272721,0x1e0010282720,0x28271f,0x29271e,0x2a271e,0x2a271d,0x2a261c,0x2b261c,0x2c261b,0x2c261a,0x2d2619,0x2e2619,0x2e2618,0x2f2617,0x302616,0x302615,0x312515,0x312514,0x322514,0x322513,0x332512,0x342511,0x342510,0x352510,0x35250f,0x36250e,0x36250d,0x36240d,0x37250c,0x38250c,0x38240b,0x38240a,0x39240a,0x392409,0x3a2408,0x3b2407,0x3b2406,0x3c2405,0x3c2404,0x3d2403,0x3d2302,0x3e2301,0x3f2300,0x402300,0xe000e402301,0x390039412302,0x3e003e412303,0x450044412304,0x450044412204]
  | 89 => #[0x5b005a422205,0x61005f422206,0x670065422207,0x790076432208,0x7f007c432209,0x85008143220a,0x8e008b44220a,0x94009044220b,0x9a009544220c,0x9a009544210c,0xa0009a44210d,0xae00a745210e,0xb400ac45210f,0xba00b1452110,0xc000b6452111,0xc600bb452112,0xcc00c2462112,0xd200c7462113,0xd800cc462114,0xd800ca462014,0xde00cf462015,0xe400d4462016,0xea00d9462017,0xf000de462018,0xf600e2462019,0xfc00e746201a,0x10300ec46201b,0x10800ee461f1c,0x10e00f3461f1d,0x11400f7461f1e,0x11b00fb461f1f,0x1210100461f20,0x1270104461f21,0x12d0108461f22,0x134010c461f23,0x1320109461e23,0x138010d461e24,0x13a010d451e25,0x1410111451e26,0x1470114451e27,0x14d0118451e28,0x154011b451e29,0x1500118441e29,0x14e0115441d29,0x1540118441d2a,0x15b011b441d2b,0x1570118431d2b,0x15d011b431d2c,0x164011f431d2d,0x160011c421d2d,0x166011f421d2e,0x16d0122421d2f,0x167011b411c2f,0x16d011e411c30,0x1740120411c31,0x170011e401c31,0x1770120401c32,0x173011e3f1c32,0x17901203f1c33,0x18001233f1c34,0x17c01203e1c34,0x179011b3e1b34,0x180011e3e1b35,0x17c011b3d1b35]
  | 90 => #[0x183011d3d1b36,0x17f011b3c1b36,0x185011d3c1b37,0x181011b3b1b37,0x188011d3b1b38,0x184011b3a1b38,0x18101153a1a38,0x18801173a1a39,0x1840115391a39,0x1870115381a3a,0x1830112371a3a,0x18a0115371a3b,0x1860112361a3b,0x185010c35193c,0x181010a34193c,0x188010c34193d,0x185010a33193d,0x181010732193d,0x188010a32193e,0x184010731193e,0x180010131183e,0x17c00fe30183e,0x17800fc2f183e,0x17f00fe2f183f,0x17b00fc2e183f,0x17700f92d183f,0x16f00f02c173f,0x16a00ed2b173f,0x16600eb2a173f,0x16200e42a163f,0x16200e829173f,0x15900de28163f,0x15400db27163f,0x15000d826163f,0x14800d526163e,0x14300ce26153e,0x13e00ca25153e,0x13900c724153e,0x13100c324153d,0x12c00c023153d,0x12700b823143d,0x11e00b423143c,0x11900b022143c,0x11000ac22143b,0x10a00a821143b,0x10100a321143a,0xfc009b21133a,0xf20096211339,0xec0091201339,0xe2008c201338,0xdc0084201238,0xd80086201337,0xc70078201236,0xbc0071201235,0xb00069201234,0x9c0059201133,0x8f0050201132,0x810046201131,0x71003b201130,0x7e0045211130,0x6d003921112f,0x5b002c21112e,0x4f002221102e,0x33001121102d]
  | 91 => #[0x21102c,0x2e000e22102c,0x22102b,0x220f2a,0x22102a,0x231029,0x230f29,0x230f28,0x240f27,0x240f26,0x250f25,0x250f24,0x250e24,0x260e23,0x260e22,0x270e21,0x270e20,0x280e1f,0x290e1e,0x290e1d,0x290d1d,0x2a0d1c,0x2a0d1b,0x2b0d1a,0x2c0d19,0x2c0d18,0x2c0c18,0x2d0d17,0x2e0d17,0x2e0c16,0x2e0c15,0x2f0c15,0x300c14,0x300c13,0x310c12,0x320c11,0x320c10,0x320b10,0x330b0f,0x340b0f,0x340b0e,0x340b0d,0x350b0d,0x360b0c,0x360b0b,0x370b0a,0x380b09,0x380b08,0x380a08,0x390a07,0x3a0a07,0x3a0a06,0x3a0a05,0x3b0a05,0x3c0a04,0x3c0a03,0x3c0903,0x3d0a02,0x3e0a01,0x3e0900,0x3f0900,0x400900,0xb000b400901,0x380038410901]
  | 92 => #[0x380038410902,0x4f004f420903,0x50004f420804,0x620061430805,0x700070440805,0x720070440806,0x80007d450807,0x8c0089460808,0x900089460809,0x8f0089460709,0x9b009447080a,0x9f009447080b,0xa6009e48070b,0xa9009e48070c,0xb300a849070d,0xb700a849070e,0xbd00b14a070e,0xc100b14a070f,0xc700b94b070f,0xca00b94b0710,0xd400c24c0711,0xd200c24c0611,0xd500c24c0612,0xde00ca4d0613,0xe600d14e0614,0xe900d14e0615,0xee00d94f0615,0xf100d94f0616,0xf900e0500617,0xfc00e0500618,0x10400e7510619,0x10000e7510519,0x10300e751051a,0x10800ed52051a,0x10a00ed52051b,0x11100f453051c,0x11400f453051d,0x11b00fa54051e,0x11400fa54041e,0x11600fa54041f,0x11a010055041f,0x11c0100550420,0x1220106560421,0x1240106560422,0x1260106560423,0x129010c570423,0x12b010c570424,0x11f0112580325,0x11f0112580326,0x1200112580327,0x1220118590327,0x1220118590328,0x1230118590329,0x11d011d5a0229,0x124011d5a032a,0x11d011d5a022b,0x12301235b022c,0x12301235b022d,0x12301235b022e,0x12801285c022e,0x12801285c022f,0x12801285c012f,0x12801285c0130,0x12801285c0131]
  | 93 => #[0x12801285c0132,0x12801285c0032,0x12d012d5d0133,0x12d012d5d0034,0x12d012d5d0035,0x12d012d5d0036,0x12d012d5d0037,0x12d012d5d0038,0x12801285c0038,0x12801285c0039,0x12801285c003a,0x12801285c003b,0x12301235b003b,0x12301235b003c,0x11d011d5a003c,0x11d011d5a003d,0x118011859003d,0x118011859003e,0x112011258003e,0x10c010c57003e,0xfa00fa54003f,0xf400f453003f,0xb000a849013c,0xb0009e48013b,0xaf009447013b,0xaf009447013a,0xaf008946013a,0xae007d450139,0xe7007d450239,0xe40070440238,0xe10061430238,0xe00061430237,0xdd004f420237,0xf20038410335,0xec002c400334,0xe9002c400333,0xe5002c3f0333,0xe2002c3f0332,0xf3003a3f0432,0xee003a3e0432,0xeb003a3e0431,0xe7003a3e0430,0xe1003a3d0430,0xdd003a3d042f,0xd300393c042e,0xcf00393c042d,0xd500463b052d,0xd100463b052c,0xcc00463b052b,0xc700453b052a,0xba00433a0529,0xc400503a0629,0xbf00503a0628,0xb9004f3a0627,0xb1004c390627,0xab004b390626,0xa5004a390625,0x9f0048390624,0x980046390623,0x87003f380622,0x8f004a380722,0x880047380721,0x800043380720,0x78004038071f]
  | 94 => #[0x6f003b38071e,0x66003738071d,0x6e003f38081d,0x64003a38081c,0x52002b38071b,0x5a003338081b,0x4f002c38081a,0x420023380819,0x320018380818,0x1c0009380817,0x380816,0x380916,0x380915,0x390914,0x390913,0x390912,0x390911,0x390910,0x390a10,0x3a0a0f,0x3a090e,0x3a0a0e,0x3a0a0d,0x3a0a0c,0x3a0a0b,0x3b0a0a,0x3b0a09,0x3b0b08,0x3c0b07,0x3c0b06,0x3d0b03,0x3f1200,0x401200,0xd000d401201,0x380038411202,0x3c003c411203,0x420041411304,0x580056421305,0x5c005a421206,0x5d005b421306,0x6f006c431307,0x740070431308,0x7e007a441308,0x83007e441309,0x88008244130a,0x91008b45130a,0x96008f45130b,0x96009045140b,0xa4009c46140c,0xa8009f46140d,0xad00a346140e,0xb500aa47140e,0xba00ad47140f,0xc500b7481410,0xca00ba481411,0xd500c3491412,0xe000cc4a1413,0xe100ce4a1513,0xe600d14a1514,0xf000d84b1515,0xf500db4b1516,0xfa00e04c1516,0xff00e24c1517,0x10400e54c1518]
  | 95 => #[0x10900e94d1518,0x10e00eb4d1519,0x11300ef4e1519,0x11700f14e151a,0x12100f64f151b,0x12200fa4f161b,0x12b00ff50161c,0x130010150161d,0x139010551161e,0x142010952161f,0x147010a521620,0x14b010c531620,0x1520113531721,0x1550115541721,0x159010f541622,0x15a0116541722,0x1630119551723,0x1680119551724,0x16b011a561724,0x174011c571725,0x179011c571726,0x17c011d581726,0x1830126581827,0x18b0127591828,0x1900127591829,0x19301275a1829,0x19b01285b182a,0x1a001285b182b,0x1a801285c182c,0x1b0012d5d182d,0x1b201315d192d,0x1b501325e192d,0x1ba01325e192e,0x1c201385f192f,0x1c701385f1930,0x1ca013d601930,0x1d10141611931,0x1d60141611932,0x1db0146621a32,0x1e00146621a33,0x1e8014b631a34,0x1ef0150641a35,0x1f70154651a36,0x2010159661b37,0x2060159661b38,0x208015e671b38,0x20d015e671b39,0x20f0162681b39,0x2140162681b3a,0x2190166691c3a,0x21e0166691c3b,0x225016b6a1c3c,0x22c016f6b1c3d,0x22f016f6b1d3d,0x234016f6b1d3e,0x23601736c1d3e,0x23901736c1e3e,0x23e01736c1e3f,0x23c016f6b1e3f,0x24101736c1f3f,0x23f016f6b1f3f,0x23d016b6a1f3f,0x23a01716a203e,0x238017169203e]
  | 96 => #[0x233017169203d,0x231017168203d,0x233017968213d,0x231017967213d,0x22c017967213c,0x229017966213c,0x224017966213b,0x222017965213b,0x21c017965213a,0x21f018065223a,0x21c018064223a,0x214017f632239,0x20c017e622238,0x204017d612237,0x2040183602337,0x1fe0183602336,0x1f601815f2335,0x1f401805e2335,0x1ee017f5e2334,0x1eb017e5d2334,0x1e6017d5d2333,0x1dd017a5c2332,0x1df017f5c2432,0x1d6017c5b2431,0x1d4017a5a2431,0x1ce01785a2430,0x1cb0177592430,0x1c5017559242f,0x1bd017158242e,0x1b4016c57242d,0x1b0016e57252c,0x1ac016b56252c,0x1a2016355242b,0x1a3016655252b,0x19e016355252a,0x19a016154252a,0x195015e542529,0x18b0158532528,0x1820152522527,0x17c014f522526,0x179014c512526,0x16f0145502525,0x16a0144502624,0x161013c4f2623,0x15b01394f2622,0x15701354e2622,0x15101314e2621,0x14701294d2620,0x14101254d261f,0x13d01214c261f,0x137011d4c261e,0x134011a4b271e,0x12e01164b271d,0x12801114b271c,0x11d01084a271b,0x11701044a271a,0x11200ff49271a,0x10c00fa492719,0x10100f1482718,0xfb00ec482717,0xef00e1472716,0xe900dd472815,0xdd00d1462714,0xd700cd462813]
  | 97 => #[0xca00c1452812,0xc400bc452811,0xb600af442810,0xb000a944280f,0xa900a444280e,0xa1009c43280e,0x9b009643280d,0x94009043280c,0x8e008a43290b,0x84008142290b,0x7d007a42290a,0x760074422909,0x6f006d422908,0x5b005a412907,0x540053412906,0x4d004c412905,0x2f002f402904,0x250025402903,0x250025402a03,0x1a001a402a02,0xf000e402901,0xf000f402a01,0x402a00,0x3f2a00,0x3f2a01,0x3f2a02,0x3f2a03,0x3e2a04,0x3e2a05,0x3e2b06,0x3e2b07,0x2600243e2b08,0x3700343e2b09,0x4500423e2b0a,0x51004e3e2b0b,0x5c00583e2b0c,0x6700623e2b0d,0x5700533d2b0d,0x71006c3e2b0e,0x7b00753e2b0f,0x84007e3e2b10,0x85007e3e2c10,0x8e00873e2c11,0x97008f3e2c12,0xa000973e2c13,0xa8009f3e2c14,0xb100a63e2c15,0xb900ae3e2c16,0xc200b53e2c17,0xca00bc3e2c18,0xd100c43f2c18,0xd900ca3f2c19,0xe100d13f2c1a,0xe900d93f2d1b,0xf100df3f2d1c,0xff00ec402d1d,0x10600f2402d1e,0x10e00f8402d1f,0x11a0103412d20,0x1210108412d21,0x129010e412d22,0x1340118422d23,0x13b011e422d24,0x13d011f422e24]
  | 98 => #[0x1480129432e25,0x14f012e432e26,0x15a0137442e27,0x161013c442e28,0x16c0145452e29,0x173014a452e2a,0x17e0152462e2b,0x1840157462e2c,0x188015a472e2c,0x1900161472f2d,0x19a0168482f2e,0x1a5016f492f2f,0x1ab0174492f30,0x1af01764a2f30,0x1b5017b4a2f31,0x1bf01814b2f32,0x1c901884c2f33,0x1d401914d3034,0x1db01954d3035,0x1de01974e3035,0x1e8019d4f3036,0x1ea019f503036,0x1f101a2503037,0x1fb01a8513038,0x1fd01aa523038,0x20401ad523039,0x20701af533039,0x20801b2533139,0x21201b754313a,0x21001b454303a,0x21b01bc55313b,0x21d01be56313b,0x22601c257313c,0x22901c458313c,0x22f01c658313d,0x23201c859313d,0x23401c95a313d,0x23601cd5a323d,0x23f01d15b323e,0x24101d35c323e,0x24401d45d323e,0x24a01d65d323f,0x24c01d75e323f,0x24f01d95f323f,0x25101dd5f333f,0x25301de60333f,0x25101da60323f,0x25501df61333f,0x25701e162333f,0x25a01e263333f,0x25301e063333e,0x25501e463343e,0x25501e164333e,0x25701e564343e,0x25101e364343d,0x24a01e164343c,0x24401df64343b,0x24601e065343b,0x24001de65343a,0x24201e265353a,0x23f01e064353a,0x23e01dd64343a,0x23901de643539,0x23301db643538]
  | 99 => #[0x22c01d8643537,0x22601d6643536,0x22401d4633536,0x21d01d1633535,0x21701ce633534,0x20e01c9623533,0x20901c8623632,0x20701c6613632,0x20001c3613631,0x1fa01bf613630,0x1f101b960362f,0x1eb01b660362e,0x1e201b05f362d,0x1d901aa5e362c,0x1d301a65e362b,0x1ca019f5d362a,0x1c4019b5d3629,0x1c101995c3629,0x1bb01955c3628,0x1b2018e5b3627,0x1b3018f5b3727,0x1ac018b5b3726,0x1a901885a3726,0x1a301845a3725,0x19a017c593724,0x1910175583723,0x18b0170583722,0x1810169573721,0x17b0164573720,0x1780161563720,0x172015c56371f,0x168015455371e,0x15e014c54371d,0x155014353371c,0x14f013e53371b,0x145013652371a,0x13f0131523719,0x13b012d513719,0x1350129513818,0x1310124503818,0x12b011f503717,0x12101164f3816,0x116010c4e3815,0x11001074e3814,0x10500fd4d3813,0x10000f84d3812,0xfa00f34c3812,0xf500ee4c3811,0xef00e94b3811,0xe900e34b3810,0xde00d84a380f,0xd200cd49380e,0xcc00c849380d,0xc000bc48380c,0xb300b047380b,0xad00aa47380a,0xa500a346380a,0x9f009d463809,0x9a0098463808,0x91008f453808,0x7c007b443806,0x7c007b443906,0x650065433804,0x3d3901]
  | 100 => #[0x3c3903,0x3a3906,0x38390a,0x37390c,0x36390d,0x353a0e,0x343a0f,0x343910,0x40003343a10,0xb0007333a11,0x11000b333a12,0x11000b323a12,0x16000f323a13,0x1b0013323a14,0x1b0013313a14,0x200017313a15,0x25001a313a16,0x2a001d303a17,0x3b0032303a18,0x4000362f3a19,0x58004e2f3a1a,0x46003b2e3a1a,0x5d00512e3a1b,0x7000642e3a1c,0x6200562d3a1c,0x7500672d3a1d,0x8500772d3a1e,0x8a007b2c3a1f,0x9900892c3a20,0xa700952c3a21,0xb400a12c3a22,0xab00992b3a22,0xb900a52b3a23,0xc500b02b3a24,0xd100bb2b3a25,0xd600bf2a3a26,0xe300cb2a3b27,0xed00d32a3a28,0xee00d52a3b28,0xf900de2a3b29,0x10400e82a3b2a,0x10f00f12a3b2b,0x11900fa2a3b2c,0x12301022a3b2d,0x12d010b2a3b2e,0x13701132a3b2f,0x141011b2a3b30,0x14b01232a3b31,0x154012b2a3b32,0x15e01322a3b33,0x16c013e2b3b34,0x17501452b3b35,0x17e014c2b3b36,0x18201502c3b36,0x18b01572c3b37,0x194015d2c3b38,0x19801612d3b38,0x1a101682d3b39,0x1aa016e2d3b3a,0x1ae01712e3b3a,0x1b601782e3b3b,0x1ba017b2f3b3b,0x1bc017d2f3c3b,0x1c501832f3c3c]
  | 101 => #[0x1c60184303b3c,0x1c80186303c3c,0x1cc0189313c3c,0x1d2018d313b3d,0x1d4018f313c3d,0x1d70192323c3d,0x1db0195333c3d,0x1e3019b333c3e,0x1e7019e343c3e,0x1ea01a0353c3e,0x1f501a9363c3f,0x1f801ab373c3f,0x1fc01ae383c3f,0x1ff01b0393c3f,0x20201b33a3c3f,0x20501b63b3c3f,0x20801b83c3c3f,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x20901bb3f3c3e,0x20c01be403c3e,0x20f01c0413c3e,0x20701bb413c3d,0x20a01bd423c3d,0x20d01c0433c3d,0x20501bb433c3c,0x20801bd443c3c,0x20a01bf453c3c,0x20501bd463c3b,0x40003333b0f,0xb0007333b10,0x11000c323b11,0x170010313b12,0x1c0014303b13,0x220018303b14,0x27001b2f3b15,0x2b001e2e3b16,0x3000222e3b17,0x3000222d3b17,0x3400252c3b18,0x3800282c3b19,0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x470032293b1d,0x4a0034283b1e,0x4d0037273b1f,0x5d004e273b20,0x50003d263b20,0x650055263b21,0x550045253b21,0x6c005b253b22,0x80006e253b23,0x740062243b23,0x870073243b24,0x7b0068233b24,0x8d0079233b25,0x82006e223b25,0x94007f223b26,0x9b0084213b27,0xab0093213b28,0xa1008a203b28,0xb10098203b29]
  | 102 => #[0xb8009e1f3b2a,0xc600ab1f3b2b,0xbe00a31e3b2b,0xcc00b01e3b2c,0xc200a61d3a2c,0xd300b51d3b2d,0xd700b81c3a2e,0xe400c31c3a2f,0xdd00bd1b3a2f,0xeb00c81b3a30,0xe400c21a3a30,0xf100cd1a3a31,0xea00c7193a31,0xf800d2193a32,0x10400dd193a33,0xfe00d7183a33,0x10a00e2183a34,0x10400dc173a34,0x11100e6173a35,0x11700eb163a36,0x12300f5163a37,0x11e00f0153a37,0x12a00fa153a38,0x12400f5143a38,0x13000ff143a39,0x12b00fa133a39,0x1370103133a3a,0x142010d133a3b,0x13d0108123a3b,0x152011712393d,0x15d012012393e,0x162012413393e,0x173013215383f,0x178013616383f,0x17c013a17383f,0x180013e18383f,0x17a013a19383e,0x17e013e1a383e,0x18301411b383e,0x179013a1b383d,0x17d013e1c383d,0x18101421d383d,0x17501371d373c,0x177013a1d383c,0x17b013e1e383c,0x179013b1e373c,0x17d013f1f373c,0x17401381f373b,0x178013c20373b,0x17c014021373b,0x172013821373a,0x177013c22373a,0x16d0135223739,0x1710139233739,0x16c0136243738,0x1670132253737,0x16b0136263737,0x162012f263736,0x1610130283735,0x1560126283634,0x15a012a293634,0x15501272a3633,0x15a012c2b3633,0x15101242b3632]
  | 103 => #[0x147011d2b3631,0x14c01212c3631,0x148011f2d3630,0x143011c2e362f,0x13f01192f362e,0x13a011630362d,0x131010f30362c,0x136011331362c,0x12d010c31362b,0x132011132362b,0x129010932362a,0x128010832352a,0x1240105333529,0x1200103343528,0x11700fb343527,0x11400f9353526,0x10b00f1353525,0x11000f7363525,0x10700ef363524,0x10d00f5373524,0x10400ed373523,0xfb00e5373522,0xf800e4383521,0xef00dc383520,0xf500e2393520,0xec00da39351f,0xeb00d939341f,0xea00d93a351e,0xe100d13a351d,0xd700c83a341c,0xde00ce3b341c,0xd500c73b341b,0xcc00bf3b341a,0xd300c63c341a,0xca00be3c3419,0xc200b63c3418,0xb800ae3c3417,0xc000b63d3417,0xb800ae3d3416,0xaf00a53d3415,0xa5009d3d3414,0xa5009e3e3413,0x9c00953e3412,0x9c00953e3312,0x93008d3e3411,0x8900833e3310,0x8b00853f330f,0x82007d3f330e,0x7800743f330d,0x6f006b3f330c,0x6500623f330b,0x5b00583f330a,0x50004e3f3309,0x4500433f3308,0x580056403308,0x4f004d403307,0x450044403306,0x3b003a403305,0x310030403204,0x310031403304,0x270026403303,0x1b001b403202,0xf000f403201,0x403200]
  | 104 => #[0x3f3200,0x3f3201,0x3f3202,0x3f3203,0x3e3204,0x3e3205,0x3e3206,0x10000f3e3207,0x3d3107,0x3d3108,0x1600143d3109,0x2f002d3d310a,0x3c310a,0x2300203c310b,0x3900363c310c,0x32002e3b310d,0x4500403b310e,0x54004f3b310f,0x40003c3a310f,0x52004c3a3110,0x60005a3a3111,0x5f0058393112,0x5e0057393012,0x6d0065393113,0x6d0064383114,0x6b0063383014,0x79006f383015,0x6c0063373015,0x79006f373016,0x86007b373017,0x7a0070363017,0x87007b363018,0x930087363019,0x89007c353019,0x95008835301a,0x97008934301b,0xa3009434301c,0x99008a33301c,0xa5009533301d,0xb1009f33301e,0xa8009732301e,0xb2009f322f1f,0xa90097312f1f,0xb500a1312f20,0xb800a3302f21,0xc300ad302f22,0xbb00a62f2f22,0xbf00a82e2f23,0xca00b22e2f24,0xce00b52d2f25,0xc700ad2c2f25,0xd200b72c2f26,0xdd00c12c2f27,0xd600ba2b2f27,0xdf00c12b2e28,0xd800bb2a2e28,0xe300c42a2e29,0xdc00bd292e29,0xe700c7292e2a,0xe100c0282e2a,0xec00ca282e2b,0xe500c3272e2b,0xf000cd272e2c,0xf500d0262e2d]
  | 105 => #[0xee00ca252e2d,0xf900d3252e2e,0xfe00d6242e2f,0xf600cd232d2f,0x10100d6232d30,0x10600da222d31,0x10000d4212d31,0x10b00dd212d32,0x11000e0202d33,0x10a00db1f2d33,0x11500e31f2d34,0x10f00de1e2d34,0x11a00e71e2d35,0x11400e21d2d35,0x11a00e51c2d36,0x11700e21c2c36,0x11c00e51b2c37,0x12200e91a2c38,0x11c00e4192c38,0x12700ec192c39,0x12200e7182c39,0x12d00f0182c3a,0x12800eb172c3a,0x12d00ee162c3b,0x12a00eb162b3b,0x12500e6152b3b,0x13000ee152b3c,0x12b00e9142b3c,0x12500e4132b3c,0x13100ed132b3d,0x12b00e8122b3d,0x13700f1122b3e,0x13100ec112b3e,0x12e00e8112a3e,0x12900e3102a3e,0x13400ec102a3f,0x13100e710293f,0x12200db10283e,0x11600d210283d,0x11c00d711283d,0x10c00ca11273c,0x11200cf12273c,0x10600c612273b,0x10c00cb13273b,0x10000c213273a,0xea00b1142638,0xf100b7152638,0xe400ad152637,0xde00a9162636,0xc70096172534,0xcf009d182534,0xc10092182533,0xbb008e192532,0xb600891a2531,0xac00811b2430,0x9600701c242e,0x8500611c242d,0x90006b1d242d,0x7f005c1d242c,0x8a00671e242c,0x7800571e242b,0x7200521f242a,0x46002c212327,0x59003e222327]
  | 106 => #[0x3d0025222326,0x33001d232325,0x4b0033242325,0x280015242324,0x252223,0x262222,0x262221,0x272221,0x282220,0x28221f,0x29221e,0x2a221e,0x2a221d,0x2b211c,0x2c211b,0x2c211a,0x2d2119,0x2e2119,0x2e2118,0x2f2117,0x302116,0x302115,0x312015,0x322014,0x322013,0x332012,0x342011,0x342010,0x352010,0x35200f,0x36200e,0x36200d,0x381f0c,0x381f0b,0x391f0a,0x3a1f08,0x3b1f07,0x3b1f06,0x3c1f05,0x3c1e05,0x401e00,0xe000e401e01,0x440043411d04,0x660063421d07,0x770074431d08,0x7d007a431d09,0x82007e431c0a,0x92008d441c0b,0x970092441c0c,0x9d0096441c0d,0xab00a3451c0e,0xb100a8451c0f,0xb600ad451c10,0xbc00b1451c11,0xc100b5451b12,0xc800bb461b12,0xce00c0461b13,0xd400c4461b14,0xd900c9461b15,0xdf00cd461b16,0xe500d1461b17,0xeb00d6461b18,0xf100da461b19,0xf000d8461a19]
  | 107 => #[0xf600dc461a1a,0xfc00e0461a1b,0x10200e4461a1c,0x10800e8461a1d,0x10e00eb461a1e,0x11400ef461a1f,0x11a00f3461a20,0x11e00f3461921,0x12400f6461922,0x12a00f9461923,0x13000fc461924,0x13200fc451925,0x13800ff451926,0x13e0102451927,0x13c00fd451827,0x1420100451828,0x1480103451829,0x1440100441829,0x14a010244182a,0x150010544182b,0x14c010243182b,0x152010443182c,0x158010743182d,0x15200fe42172d,0x158010142172e,0x15e010342172f,0x15a010041172f,0x1600102411730,0x1670104411731,0x16000fc401631,0x1690104401732,0x16200fb3f1632,0x16800fd3f1633,0x16e00fe3f1634,0x16a00fc3e1634,0x17000fe3e1635,0x16c00fc3d1635,0x16f00f63d1536,0x16b00f43c1536,0x17100f53c1537,0x16d00f33b1537,0x17400f53b1538,0x17000f33a1538,0x17600f53a1539,0x17200f3391539,0x17000ea38143a,0x16c00e837143a,0x17300ea37143b,0x16f00e836143b,0x17100e835143c,0x16d00e634143c,0x16800dd34133c,0x16f00df34133d,0x16b00dd33133d,0x16700db32133d,0x16d00dd32133e,0x16900db31133e,0x16400d231123e,0x16500d930133e,0x15c00ce2f123e,0x16200d02f123f,0x15e00ce2e123f,0x15a00cb2d123f,0x15000c12c113f]
  | 108 => #[0x14b00be2b113f,0x14700bc2a113f,0x14200b929113f,0x13e00b728113f,0x13700ae28103f,0x13300ab27103f,0x12e00a826103f,0x12600a626103e,0x11f009d260f3e,0x12100a325103e,0x11a009a250f3e,0x1150096240f3e,0x10d0093240f3d,0x1070090230f3d,0x1000087230e3d,0xf70083230e3c,0xf1007f220e3c,0xe8007b220e3b,0xe20077210e3b,0xd90072210e3a,0xd00069210d3a,0xc60064210d39,0xbf005f200d39,0xb4005a200d38,0xaa0050200c38,0xa90054200d37,0x930043200c36,0x86003c200c35,0x780033200c34,0x59001f200b33,0x430013200b32,0x230006200b31,0x200b30,0x1f0005210b30,0x210b2f,0x210b2e,0x210a2e,0x210a2d,0x210a2c,0x220a2c,0x220a2b,0x22092a,0x220a2a,0x230a29,0x230929,0x230928,0x240927,0x240926,0x250925,0x250924,0x250824,0x260823,0x260822,0x270821,0x270820,0x28071f,0x28081f,0x29081e,0x29071d,0x2a071c,0x2a071b,0x2b071a,0x2c0719,0x2c0718]
  | 109 => #[0x2c0618,0x2d0617,0x2e0616,0x2e0615,0xc200c24c0012,0xe000e0500018,0xe700e751001a,0xed00ed52001b,0xf400f453001d,0xfa00fa54001f,0x1000100550020,0x1060106560022,0x1060106560023,0x10c010c570024,0x1120112580025,0x1120112580026,0x1120112580027,0x1180118590027,0x1180118590028,0x1180118590029,0x11d011d5a0029,0x11d011d5a002a,0x11d011d5a002b,0x12301235b002c,0x12301235b002d,0x12301235b002e,0x12801285c002e,0x12801285c002f,0x12801285c0030,0x12801285c0031,0x12d012d5d0033,0x12801285c013b,0x12301235b013b,0x12301235b013c,0x11d011d5a013c,0x11d011d5a013d,0x11d011d5a023d,0x118011859023d,0x118011859023e,0x126010c57033f,0x126010656033f,0x126010055033f,0x149010055043f,0x14800fa54043f,0x14600f453043f,0x14500ed52043f,0x14400e751043f,0x15b00e751053f,0x15900e050053f,0x15600d94f053e,0x15400d14e053e,0x15e00c24c063d,0x15b00b94b063d,0x15600b14a063c,0x16000a849073c,0x15a009e48073b,0x157009447073b,0x153009447073a,0x150008946073a,0x15a008946083a,0x149007d450739,0x153007d450839,0x14c0071440838,0x1490071430838]
  | 110 => #[0x1450071430837,0x1410071420837,0x145007e420936,0x13d007e410935,0x134007e400934,0x137008a400a33,0x132008a3f0a33,0x126007d3f0932,0x12d008a3f0a32,0x12800893e0a32,0x12300893e0a31,0x11e00893e0a30,0x11900883d0a30,0x11400873d0a2f,0x10f00913c0b2e,0x10900903c0b2d,0x104008e3b0b2d,0xfe008d3b0b2c,0xf8008c3b0b2b,0xf2008b3b0b2a,0xe600873a0b29,0xeb00903a0c29,0xe5008e3a0c28,0xde008c3a0c27,0xd80088390c27,0xd10086390c26,0xca0083390c25,0xc30080390c24,0xc70088390d24,0xc00084390d23,0xad0074380c22,0xb1007a380d22,0xa90076380d21,0xa10072380d20,0x99006d380d1f,0x910067380d1e,0x8c0067380e1d,0x830061380e1c,0x79005a380e1b,0x6f0052380e1a,0x65004a380e19,0x590041380e18,0x4c0036380e17,0x3c0029380e16,0x41002f380f16,0x2f001f380f15,0x380028390f14,0x230016390f13,0x390f12,0x390f11,0x390f10,0x391010,0x3a100f,0x3a0f0e,0x3a100e,0x3a100d,0x3a100c,0x3a100b,0x3b100b,0x3b100a,0x3b1009,0x3b1108,0x3c1108,0x3c1107]
  | 111 => #[0x3c1106,0x3d1105,0x3d1104,0x3d1103,0x3e1102,0x3e1101,0x3f1101]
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
  k < 7111 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5504 : ∀ i : Fin 32, validPacked (5504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5536 : ∀ i : Fin 32, validPacked (5536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5568 : ∀ i : Fin 32, validPacked (5568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5600 : ∀ i : Fin 32, validPacked (5600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5632 : ∀ i : Fin 32, validPacked (5632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5664 : ∀ i : Fin 32, validPacked (5664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5696 : ∀ i : Fin 32, validPacked (5696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5728 : ∀ i : Fin 32, validPacked (5728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5760 : ∀ i : Fin 32, validPacked (5760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5792 : ∀ i : Fin 32, validPacked (5792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5824 : ∀ i : Fin 32, validPacked (5824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5856 : ∀ i : Fin 32, validPacked (5856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5888 : ∀ i : Fin 32, validPacked (5888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5920 : ∀ i : Fin 32, validPacked (5920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5952 : ∀ i : Fin 32, validPacked (5952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5984 : ∀ i : Fin 32, validPacked (5984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6016 : ∀ i : Fin 32, validPacked (6016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6048 : ∀ i : Fin 32, validPacked (6048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6080 : ∀ i : Fin 32, validPacked (6080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6112 : ∀ i : Fin 32, validPacked (6112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6144 : ∀ i : Fin 32, validPacked (6144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6176 : ∀ i : Fin 32, validPacked (6176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6208 : ∀ i : Fin 32, validPacked (6208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6240 : ∀ i : Fin 32, validPacked (6240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6272 : ∀ i : Fin 32, validPacked (6272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6304 : ∀ i : Fin 32, validPacked (6304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6336 : ∀ i : Fin 32, validPacked (6336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6368 : ∀ i : Fin 32, validPacked (6368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6400 : ∀ i : Fin 32, validPacked (6400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6432 : ∀ i : Fin 32, validPacked (6432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6464 : ∀ i : Fin 32, validPacked (6464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6496 : ∀ i : Fin 32, validPacked (6496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6528 : ∀ i : Fin 32, validPacked (6528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6560 : ∀ i : Fin 32, validPacked (6560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6592 : ∀ i : Fin 32, validPacked (6592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6624 : ∀ i : Fin 32, validPacked (6624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6656 : ∀ i : Fin 32, validPacked (6656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6688 : ∀ i : Fin 32, validPacked (6688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6720 : ∀ i : Fin 32, validPacked (6720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6752 : ∀ i : Fin 32, validPacked (6752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6784 : ∀ i : Fin 32, validPacked (6784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6816 : ∀ i : Fin 32, validPacked (6816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6848 : ∀ i : Fin 32, validPacked (6848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6880 : ∀ i : Fin 32, validPacked (6880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6912 : ∀ i : Fin 32, validPacked (6912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6944 : ∀ i : Fin 32, validPacked (6944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_6976 : ∀ i : Fin 32, validPacked (6976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7008 : ∀ i : Fin 32, validPacked (7008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7040 : ∀ i : Fin 32, validPacked (7040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7072 : ∀ i : Fin 32, validPacked (7072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_7104 : ∀ i : Fin 7, validPacked (7104+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 7111) : validPacked i := by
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
  by_cases h5504 : i < 5536
  · have hh := validCert_5504 ⟨i-5504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5536 : i < 5568
  · have hh := validCert_5536 ⟨i-5536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5568 : i < 5600
  · have hh := validCert_5568 ⟨i-5568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5600 : i < 5632
  · have hh := validCert_5600 ⟨i-5600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5632 : i < 5664
  · have hh := validCert_5632 ⟨i-5632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5664 : i < 5696
  · have hh := validCert_5664 ⟨i-5664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5696 : i < 5728
  · have hh := validCert_5696 ⟨i-5696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5728 : i < 5760
  · have hh := validCert_5728 ⟨i-5728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5760 : i < 5792
  · have hh := validCert_5760 ⟨i-5760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5792 : i < 5824
  · have hh := validCert_5792 ⟨i-5792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5824 : i < 5856
  · have hh := validCert_5824 ⟨i-5824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5856 : i < 5888
  · have hh := validCert_5856 ⟨i-5856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5888 : i < 5920
  · have hh := validCert_5888 ⟨i-5888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5920 : i < 5952
  · have hh := validCert_5920 ⟨i-5920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5952 : i < 5984
  · have hh := validCert_5952 ⟨i-5952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5984 : i < 6016
  · have hh := validCert_5984 ⟨i-5984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6016 : i < 6048
  · have hh := validCert_6016 ⟨i-6016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6048 : i < 6080
  · have hh := validCert_6048 ⟨i-6048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6080 : i < 6112
  · have hh := validCert_6080 ⟨i-6080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6112 : i < 6144
  · have hh := validCert_6112 ⟨i-6112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6144 : i < 6176
  · have hh := validCert_6144 ⟨i-6144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6176 : i < 6208
  · have hh := validCert_6176 ⟨i-6176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6208 : i < 6240
  · have hh := validCert_6208 ⟨i-6208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6240 : i < 6272
  · have hh := validCert_6240 ⟨i-6240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6272 : i < 6304
  · have hh := validCert_6272 ⟨i-6272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6304 : i < 6336
  · have hh := validCert_6304 ⟨i-6304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6336 : i < 6368
  · have hh := validCert_6336 ⟨i-6336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6368 : i < 6400
  · have hh := validCert_6368 ⟨i-6368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6400 : i < 6432
  · have hh := validCert_6400 ⟨i-6400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6432 : i < 6464
  · have hh := validCert_6432 ⟨i-6432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6464 : i < 6496
  · have hh := validCert_6464 ⟨i-6464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6496 : i < 6528
  · have hh := validCert_6496 ⟨i-6496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6528 : i < 6560
  · have hh := validCert_6528 ⟨i-6528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6560 : i < 6592
  · have hh := validCert_6560 ⟨i-6560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6592 : i < 6624
  · have hh := validCert_6592 ⟨i-6592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6624 : i < 6656
  · have hh := validCert_6624 ⟨i-6624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6656 : i < 6688
  · have hh := validCert_6656 ⟨i-6656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6688 : i < 6720
  · have hh := validCert_6688 ⟨i-6688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6720 : i < 6752
  · have hh := validCert_6720 ⟨i-6720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6752 : i < 6784
  · have hh := validCert_6752 ⟨i-6752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6784 : i < 6816
  · have hh := validCert_6784 ⟨i-6784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6816 : i < 6848
  · have hh := validCert_6816 ⟨i-6816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6848 : i < 6880
  · have hh := validCert_6848 ⟨i-6848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6880 : i < 6912
  · have hh := validCert_6880 ⟨i-6880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6912 : i < 6944
  · have hh := validCert_6912 ⟨i-6912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6944 : i < 6976
  · have hh := validCert_6944 ⟨i-6944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h6976 : i < 7008
  · have hh := validCert_6976 ⟨i-6976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7008 : i < 7040
  · have hh := validCert_7008 ⟨i-7008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7040 : i < 7072
  · have hh := validCert_7040 ⟨i-7040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h7072 : i < 7104
  · have hh := validCert_7072 ⟨i-7072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_7104 ⟨i-7104,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,0,128⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1900180017001600160015001400140013001200110010000f000e000e000d,0x27002600250025002400230022002100200020001f001e001d001c001b001a,0x340033003200310030002f002f002f002e002d002c002b002a002900290028,0x4200410040003f003e003d003c003b003a0039003800370036003600360035,0x4d004c004b004b004a004a0049004800480046004700460045004400430043,0x5700560056005600550054005300520051005100500050004f004e004d004d,0x5e005e005d005d005d005c005c005c005b005b005a00590059005800580058,0x6100610061006100610061006000600060005f005f005f005f005e005e005e,0x64006400630062006200620062006200620062006100620062006100610061,0x69006900680067006700670066006600660065006500640064006400640064,0x7200720071007000700070006f006e006e006e006d006c006c006b006a0069,0x7a007a007a0079007900780077007600760076007500740074007300730073,0x870086008500840083008200810080007f007e007d007c007c007c007b007b,0x940093009200910090008f008e008d008c008b008b008a008a008900880087,0xa200a100a0009f009f009e009d009c009b009a009900980097009600960095,0xae00ad00ac00ac00ab00aa00aa00a900a800a800a700a600a600a500a400a3,0xbc00bb00ba00b900b900b800b700b600b500b400b300b200b100b100b000af,0xc800c700c600c600c500c400c400c300c200c100c000c000bf00be00be00bd,0xd400d300d200d100d100d000cf00cf00ce00cd00cd00cc00cb00ca00c900c8,0xe000df00de00de00dd00dc00db00da00da00d900d800d800d700d600d600d5,0xea00e900e900e800e800e700e700e600e500e500e400e300e200e100e100e0,0xf400f300f200f200f100f100f000f000ef00ef00ee00ed00ec00eb00eb00eb,0xfe00fe00fd00fd00fd00fc00fc00fb00fa00f900f800f800f700f600f500f5,0x1080108010701070106010601050104010401030102010201010100010000ff,0x113011201120112011101110110010f010e010d010c010c010b010a010a0109,0x11b011b011b011a011a01190118011801180117011601160115011401130113,0x12201210121012101210120012001200120011e011f011e011d011c011c011c,0x126012601260126012501250124012401240124012401240123012301220122,0x12c012b012a012a012a012a0129012901290129012801280128012801270126,0x1340133013301320131013101300130012f012f012f012e012e012e012d012c,0x13e013d013d013c013b013b013b013a013a0139013901380138013701360135,0x14901480147014601460145014501440143014301430142014101410140013f,0x154015301520151015101500150014f014e014e014d014d014c014b014a0149,0x163016201610160015f015e015e015d015c015b015a01590158015701560155,0x17101710170016f016e016d016c016b016a0169016901680167016601650164,0x17e017e017d017c017b017a017a017a01790178017701760175017401730172,0x18b018a018a018901890188018701870186018501840183018201810180017f,0x199019801970196019501940193019201910190018f018f018e018d018d018c,0x1a301a201a101a101a0019f019f019e019e019d019c019c019b019a019a0199,0x1ae01ad01ad01ac01ac01ab01ab01aa01aa01a901a901a801a701a601a501a4,0x1b701b701b601b601b601b501b501b401b401b301b201b101b001af01af01af,0x1be01be01bd01bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01b901b801b8,0x1c601c501c501c501c401c301c301c301c201c101c101c101c001c001bf01be,0x1cd01cc01cc01cb01cb01cb01ca01c901c901c801c801c801c801c701c701c6,0x1d301d301d201d201d201d101d101d101d001d001cf01cf01cf01ce01ce01ce,0x1db01db01da01da01da01d901d901d801d701d701d601d501d501d401d401d3,0x1e401e301e301e301e201e101e001e001e001e001df01de01dd01dd01dd01dc,0x1ec01eb01eb01eb01ea01ea01e901e801e801e701e601e601e601e501e401e4,0x1f501f501f401f301f201f201f101f001f001ef01ef01ef01ee01ee01ee01ed,0x1fe01fd01fc01fc01fb01fb01fa01fa01f901f901f801f801f701f701f601f6,0x2080208020702070206020502050204020402030203020202010201020001ff,0x2120212021102110210020f020f020e020d020d020c020c020b020a020a0209,0x21e021d021d021c021b021b021a021902180217021702160215021402140213,0x22d022c022b022a02290228022702260225022402240223022202210220021f,0x23a023902390238023702370236023502340233023202310230022f022f022e,0x246024502450244024302420242024102410240023f023e023d023c023c023b,0x252025102510250024f024e024e024d024c024b024b024a0249024802480247,0x2610260025f025e025d025d025c025b025a0259025802570256025502540253,0x26c026b026a026a026902680268026702670266026502640263026202620261,0x27602750275027502740274027302730272027102710270026f026e026e026d,0x27e027e027e027d027c027c027c027b027a027a027a02790278027702770277,0x283028302830283028302820282028102810281028002800280027f027f027e,0x287028602860286028602860285028502850285028502850285028402830284,0x28b028b028a0289028902890288028802880288028802870287028702870287,0x29602950294029402940293029202910290028f028f028e028d028c028b028b,0x2a102a002a0029f029e029d029c029c029b029a029a02990298029702970297,0x2ab02aa02aa02a902a802a702a702a602a502a502a402a402a302a302a202a1,0x2b702b602b502b402b402b302b302b202b102b002af02ae02ad02ad02ac02ac,0x2c202c102c102c002bf02bf02be02be02bd02bc02bb02bb02ba02b902b802b7,0x2cd02cc02cc02cb02ca02c902c902c802c702c702c702c602c502c402c302c2,0x2d902d802d802d702d602d602d502d402d402d302d202d102d002cf02cf02ce,0x2e402e302e302e202e102e102e002df02de02de02dd02dd02dc02db02db02da,0x2e902e802e802e702e002e602e102e202e202e302e402e402e502e502e502e5,0x2f502f402f402f302f202f102f102f002f002ef02ee02ee02ed02ec02eb02ea,0x3020301030002ff02fe02fe02fd02fc02fb02fa02f902f802f702f702f602f6,0x30e030d030c030c030b030a030a030903090308030703060305030503040303,0x3190319031803180317031703160315031403130312031103100310030f030f,0x3230322032203210320031f031e031d031d031c031b01b601b501b4031a031a,0x330032f032e032d032c032c032b032a032a0329032803270326032603250324,0x337033703370336033603350335033403340334033303320331033103310330,0x33c033c033c033c033b033b033b033b033a033a033903390339033803380338,0x33e033e033e033e033e033e033d033d033d033d033d033d033d033d033c033c,0x344034303430342034203410340033f033f033f033f033f033f033f033f033e,0x34b034a03490349034803480348034803470346034603460345034503440344,0x353035403530352035103500350034f034e034e034e034d034d034d034c034b,0x3610360035f035e035d035c035c035b035b035a035903580358035703560355,0x36c036b036a0369036903680368036703670366036603650364036303630362,0x37b037a03790378037703760375037403730372037203710370036f036e036d,0x38a03890388038703860386038503840383038203810380037f037e037d037c,0x3990398039703960395039403930392039103910390038f038e038d038c038b,0x3a403a303a203a103a0039f039f039e039d039d039d039c039c039b039a039a,0x3b203b103b103b003af03ae03ad03ac03ab03ab03aa03a903a803a703a603a5,0x3bd03bc03bc03bb03bb03ba03b903b903b803b703b703b603b503b503b403b3,0x3cb03ca03c903c803c703c703c603c503c403c303c203c103c103c003bf03be,0x3d503d403d403d403d303d203d103d103d003cf03ce03cd03cd03cc03cc03cb,0x3dd03dd03dc03dc03dc03db03da00f800f800f703d903d903d803d703d603d6,0x3e603e503e503e403e403e303e203e203e103e103e003e003e003df03de03de,0x3ed03ec03eb03eb03eb03eb03ea03ea03e903e903e803e703e703e703e603e6,0x3f503f503f503f403f303f303f203f203f103f103f003f003ef03ef03ee03ee,0x3fb03fb03fa03fa03fa03f903f903f803f803f803f703f703f703f703f603f6,0x4020402040104000400040003ff03ff03ff03ff03fe03fd03fc03fc03fc03fb,0x408040804080407040704070406040604050405040404040403040304020402,0x41104110410040f040f040f040f040e040e040d040c040c040b040b040a0409,0x419041904190418041704170417041604160415041404130413041304120412,0x42504250424042304220422042104210420041f041e041d041c041b041a041a,0x42f042e042e042d042c042c042b042b042a0429042904280428042704270426,0x43b043a0439043804370437043604350435043404330432043104310430042f,0x44a04490449044804470446044504440443044204410440043f043e043d043c,0x4590458045704560455045504540453045204510450044f044e044d044c044b,0x4670466046504640463046204610460045f045e045e045d045c045b045a045a,0x4770476047504740473047204710470046f046e046d046c046b046a04690468,0x48304820482048104810480047f047e047d047c047c047b047b047a04790478,0x48e048d048d048c048b048a048a048904890488048704870486048504840484,0x49804980043049704970041049604950495049404940493049204910490048f,0x4a104a104a0049f049e049d049d049d049d049c049b049a049a049904990499,0x4a904a804a804a804a804a704a604a604a604a404a404a504a404a304a204a2,0x4ae04af04ae04ad04ad04ad04ad04ac04ac04ac04ab04ab04ab04aa04aa04a9,0x4b504b504b504b404b404b404b304b204b204b204b204b104b104b104b004ae,0x4bc04bc04bb04bb04ba04ba04ba04b904b904b904b704b804b804b704b604b6,0x4c304c204c204c104c104c104c004c004bf04bf04be04bd04bd04bd04bc04bc,0x4cd04cc04cb04ca04c904c904c804c804c704c604c604c504c504c504c404c3,0x4d704d704d604d504d404d304d304d204d204d104d004d004cf04cf04ce04cd,0x4e204e104e004e004df04de04dd04dc04dc04db04da04da04d904d904d804d8,0x4ed04ec04ec04eb04eb04ea04e904e804e704e704e704e604e504e404e304e3,0x4f704f604f604f504f404f404f304f304f204f104f104f004ef04ef04ee04ee,0x503050205020501050004ff04ff04fe04fd04fd04fc04fb04fa04f904f904f8,0x50d050c050b050a050a050905080507050705060505050505040503]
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

def localPhase1 : Phase := ⟨366,73,0,64⟩
def refs1 : Array ℕ := #[0xd051205110009051000070007050f000500040004050e0002000200010000,0x51e051d051d051c051c051b051a051a05190518051705160515051405140513,0x52b052b052a052a0529052805270526052505240523001f052205210520051f,0x53905390538053705360535053505340533053205310530052f052e052d052c,0x544054405430543054205410540053f053f053e053e053d053c053c053b053a,0x54e054d054c054c054b054b054b054a054a0549054805470546054505450044,0x5805540056005600560553055200540551055000510051054f054f054e054e,0x5e005e005d005d005d005d005d005d005b005b005b005b005b055500580058,0x6100610061006100610061006000610061005f005f005f005f005e005e005e,0x65006505570063006300630063006300630063006300630062006205560061,0x55c055c055c055b05590559055a055900670558055805580558006500650065,0x56505650564056305630563056305620562056105610560055f055f055e055d,0x56f056f056f056e056e056d056c056b056a0569056905680568056705660566,0x57b057a05790578057705760576057505750574057405730572057205710570,0x58605850584058405830583058205810580057f057f057e057e057d057d057c,0x5940593059205910590058f058f058e058d058c058b058a0589058805880587,0x59f00ae059e059e059d059c059b059a05990599059805970597059605960595,0xbc00bc05a700b900b900b800b805a605a505a400b405a305a200b105a105a0,0x5ac05ab00c600c600c505aa05aa00c300c200c100c100c105a905a800be00bd,0x5b705b605b605b505b505b405b305b205b105b005b005af05ae05ad05ad05ac,0x5c305c205c105c105c005bf05be05bd05bd05bc05bb05bb05ba05b905b905b8,0x5ce05cd05cc05cb05cb05ca05ca05c905c805c805c705c705c605c505c405c3,0x5d705d705d605d505d405d405d305d305d205d205d105d105d005cf05cf05cf,0x5df05df05de05de05de05dd05dd05dc05dc05db05da05da05d905d805d805d8,0x5e905e905e805e805e705e605e605e505e505e405e305e305e305e205e105e0,0x5f105f105f005ef05ee05ed05ed05ed05ec05ec05eb05eb05eb05ea05ea05ea,0x121012101210120012005f505f405f405f405f305f305f305f305f205f205f1,0x5f905f905f905f805f805f805f805f705f705f705f605f60122012201220121,0x5ff05ff05ff05ff05fe05fe05fe05fc05fc05fc05fd05fc05fb05fa05f905f9,0x6070606060506050604060406020602060306020601060106010601060005ff,0x60f060f060e060d060d060d060c060b060a060a060a06090609060906080607,0x618061806170616061506150615061406140613061306120611061106100610,0x6240623062206210620061f061f061e061d061c061c061b061a061a061a0619,0x62e062e062d062c062c062b062b062a06290628062706270626062506250624,0x63c063b063a063906380637063706360635063506340633063206310630062f,0x64906490648064706460645064406430642064106410640063f063e063e063d,0x657065606550654065306520652065206510650064f064e064d064c064b064a,0x666066506640663066206610660065f065e065d065d065c065b065a06590658,0x674067306720672067106700670066f066e066d066c066b066a066906680667,0x680067f067e067e067d067c067c067b067b067a067906780677067606750674,0x68a068906890688068806870686068506850684068406830683068206820681,0x6920692069106900690068f068f068e068e068d068d068c068c068b068b068b,0x699069906980698069806970696069606950695069506940694069306930693,0x6a206a206a206a106a006a006a0069f069e069e069e069d069c069c069b069a,0x6ab06aa06aa06a906a906a906a806a706a706a606a506a506a506a406a406a3,0x6b006b006b006af06af06af06ae06ae06ae06ad06ad06ac06ac06ac06ab06ab,0x6b806b806b806b706b706b606b606b606b506b506b406b306b306b206b106b1,0x6c106c006c006bf06bf06be06be06bd06bd06bd06bc06bb06bb06ba06ba06b9,0x6c806c706c706c706c606c606c506c406c406c406c306c306c306c106c206c1,0x6d106d006d006cf06ce06ce06cd06cc06cc06cb06cb06cb06ca06c906c906c8,0x6da06da06d906d906d806d806d706d706d606d606d506d506d406d406d306d2,0x6e306e306e206e206e106e006e006df06df06de06de06dd06dc06dc06dc06db,0x6ef06ef06ee06ee06ed06ec06eb06ea06e906e806e706e706e606e506e506e4,0x6fb06fa06fa06f906f806f706f606f506f506f406f406f306f206f106f106f0,0x708070707070706070507040703070207010700070006ff06fe06fd06fd06fc,0x7160715071507140713071207110710070f070e070d070c070b070a070a0709,0x7230722072207210720071f071f071e071e071d071c071b071a071907180717,0x72f072e072e072d072c072b072b072a07290728072807270726072507250724,0x73e073d073c073b073a073a0739073807370736073507340733073207310730,0x749074807470747074607450745074407440743074207410740073f073f073e,0x7530752075207520751075107500750074f074e074e074d074c074b074b074a,0x75b075b075b075a075907590759075807570757075707560755075407540754,0x75f075f075e075e075e075d075d075d075d075d075c075c075c075c075c075b,0x762076207620762076207610761076107610761076007600760075f075f075f,0x766076607660765076507650765076407640764076407630763076307630762,0x76f076e076d076d076c076c076b076a076a076a076907680768076707670767,0x77807770777077607760775077507740774077307720772077107700770076f,0x783078207810780077f077e077e077d077d077c077b077b077a077a07790778,0x78f078e078e078d078c078b078a078907890788078807870787078607850784,0x79a07990799079807970797079607950794079307920792079107900790078f,0x7a707a607a607a507a407a307a207a107a0079f079f079e079d079c079c079b,0x7b307b207b207b107b007b007af07ae07ae07ad07ac07ab07aa07a907a907a8,0x7bf07be07be07bd07bc07bc07bb07ba07b907b907b807b707b607b507b507b4,0x7ca07c907c807c707c607c507c507c407c407c307c207c207c107c107c107c0,0x7d707d607d607d507d407d307d207d107d107d007cf07cf07ce07cd07cc07cb,0x7e507e407e307e207e107e107e007df07de07dd07dc07db07da07d907d807d8,0x7f207f107f007f007ef07ee07ee07ed07ec07eb07eb07ea07e907e807e707e6,0x8010801080007ff07fe07fd07fc07fb07fa07f907f807f707f607f507f407f3,0x80c080b080b080a080908080808080708070806080508050804080308020802,0x816081608150814081308130812081108110810080f080f080e080e080e080d,0x81e081e081d081c081c081b081a081a081a0819081908180817081708170816,0x82208220822082208220822082208220821082108210820082008200820081f,0x823082308230823082308230823082308230823082308220822082308220822,0x828082708270827082708260826082408240825082408240824082408240823,0x830082f082f082e082c082d082c082c082b082a082a082a0829082908280828,0x839083908380837083608350835083408330833083308320832083208310830,0x845084408430842084108400840083f083f083e083d083c083c083b083a083a,0x85108500850084f084e084d084d084c084b084a084a08490848084708470846,0x85e085d085d085c085b085a0859085808570856085608550854085308520852,0x86c086b086a086908680868086708660865086408630862086108610860085f,0x87a087908790878087708760876087508740873087208710870086f086e086d,0x884088308830882088108800880087f087e087e087e087d087d087c087b087b,0x890088f088f088e088d088c088c088b088a0889088808870887088608850885,0x89c089b089a0899089908980897089708960895089508940893089208910891,0x8a808a708a608a508a408a408a308a308a208a108a108a008a0089f089e089d,0x8b308b208b208b108b008af08ae08ad08ac08ab08ab08aa08aa08a908a908a8,0x8be08be08bd08bc08bc08bb08ba08b908b908b808b708b708b608b508b408b4,0x8c908c808c808c708c708c608c508c508c408c308c208c208c108c008c008bf,0x8d208d108d108d008d008d008cf08cf08ce08ce08cd08cc08cc08cb08ca08ca,0x8db08db08da08d908d808d808d808d708d608d608d608d508d408d408d308d3,0x8e208e208e208e108e108e008df08df08de08de08de08dd08dd08dd08dc08dc,0x8e908e908e908e808e708e708e708e708e608e608e508e408e308e308e308e2,0x8f108f108f008ef08ef08ef08ef08ee08ed08ed08ed08ec08eb08eb08ea08ea,0x8f808f808f808f708f708f708f608f508f508f408f408f408f308f308f308f2,0x90109010901090008ff08fe08fe08fd08fd08fc08fb08fa08fa08fa08f908f9,0x90b090b090a0909090809080907090709060906090509050904090309020902,0x91509140914091309120912091109110910090f090f090e090e090d090d090c,0x922092109210920091f091e091d091c091b091a091909180917091709160915,0x93109300930092f092e092d092c092b092a0929092809270926092509240923,0x940093f093e093d093c093c093b093a09390938093709360935093409330932,0x94d094c094b094a094909480948094709460945094509440943094209410941,0x95c095b095b095a0959095809570956095509540953095209510950094f094e,0x96a096909680967096609650965096409630962096209610960095f095e095d,0x97609750974097309730972097109700970096f096e096e096d096c096b096b,0x97f097f097e097e097e097d097d097c097b097a097a09790979097809770976,0x987098709870986098609850985098409840983098209810981098009800980,0x990098f098e098d098d098c098c098c098c098b098b098b098b098a09890988,0x996099609960995099509950995099409920993099209920992099109900990,0x99d099d099d099c099c099b099a099a09990999099909990998099809970996,0x9a309a309a309a209a209a209a209a109a109a0099f099f099e099e099e099d,0x9a909a909a909a809a809a809a709a709a609a609a609a509a509a509a409a4,0x9b409b309b209b109b009af09af09af09ae09ae09ad09ac09ac09ac09ab09aa,0x9be09be09bd09bc09bb09ba09b909b809b709b609b609b609b509b509b509b4,0x9c909c809c809c809c709c609c609c509c509c409c309c209c109c009bf09bf,0x9d309d209d209d109d109d009d009cf09ce09ce09ce09cd09cc09cc09cb09ca,0x9dd09dc09dc09db09da09da09d909d909d809d709d709d609d509d509d409d4,0x9e8050209e709e609e509e409e409e309e209e209e109e009e009df09df09de,0x50d050c050b09ed09ed0509050809ec09ec09eb050509ea09e909e8]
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

def localPhase2 : Phase := ⟨366,73,64,64⟩
def refs2 : Array ℕ := #[0x9fb09fa09f909f809f709f609f509f409f309f209f209f109f009f009ef09ee,0xa080a070a060a050a050a040a030a030a020a010a0009ff09fe09fd09fd09fc,0xa160a160a150a150a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0a0a09,0xa230a230a220a210a200a1f0a1f0a1e0a1d0a1c0a1c0a1b0a1a0a190a180a17,0xa2e0a2e0a2d0a2d0a2c0a2b0a2a0a290a290a280a280a270a260a260a250a24,0xa390a380a370a370a360a360a360a350a350a340a330a330a320a310a300a2f,0xa430a420a410a410a410a400a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a390a39,0xa470a470a460a460a460a460a460a460a450a450a450a450a450a440a430a43,0xa490a490a490a490a490a490a4a0a490a490a480a480a480a480a470a470a47,0xa4f0a4f0a4e0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4d0a4c0a4c0a4b0a49,0xa550a550a550a540a530a530a520a520a510a500a500a500a500a4f0a4f0a4f,0xa5f0a5f0a5e0a5d0a5d0a5d0a5d0a5c0a5c0a5b0a5a0a590a580a570a570a56,0xa680a680a680a670a670a660a650a640a630a630a630a620a620a610a600a60,0xa740a730a730a720a710a700a700a6f0a6f0a6e0a6d0a6c0a6b0a6b0a6a0a69,0xa800a7f0a7e0a7e0a7d0a7d0a7c0a7b0a7a0a790a790a780a780a770a760a75,0xa8e0a8d0a8d0a8c0a8b0a8a0a890a880a870a860a850a840a830a820a820a81,0xa990a980a970a970a960a950a950a940a930a930a920a910a910a900a900a8f,0xaa50aa50aa40aa30aa30aa20aa20aa10aa00a9f0a9f0a9e0a9d0a9c0a9b0a9a,0xab10ab00aaf0aaf0aae0aad0aac0aab0aaa0aa90aa90aa90aa80aa70aa70aa6,0xabd0abc0abc0abb0abb0aba0ab90ab80ab70ab60ab50ab40ab30ab20ab20ab1,0xaca0ac90ac80ac80ac70ac60ac50ac40ac40ac30ac20ac20ac10ac00abf0abe,0xad40ad30ad20ad10ad10ad00ad00acf0ace0ace0acd0acd0acc0acb0acb0aca,0xadd0add0adc0adb0ada0ada0ad90ad90ad80ad80ad70ad70ad60ad50ad50ad5,0xae50ae50ae40ae40ae40ae30ae30ae20ae20ae10ae00ae00adf0ade0ade0ade,0xaef0aef0aee0aee0aed0aec0aec0aeb0aeb0aea0ae90ae80ae80ae70ae70ae6,0xaf80af70af60af60af50af40af40af40af30af30af20af20af20af10af00af0,0xb000b000aff0afe0afe0afd0afc0afc0afc0afb0afb0afb0afb0afa0af90af8,0xb050b050b040b030b030b030b030b020b020b020b020b020b010b010b010b00,0xb0a0b0a0b090b090b080b080b080b070b070b070b070b070b060b060b050b05,0xb100b100b0f0b0f0b0e0b0e0b0c0b0c0b0d0b0c0b0b0b0b0b0b0b0b0b0b0b0a,0xb170b170b160b150b150b150b140b130b120b120b120b110b110b110b110b10,0xb200b200b1f0b1e0b1d0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190b190b180b18,0xb2b0b2a0b2a0b290b280b270b270b260b250b240b240b230b220b220b220b21,0xb360b360b350b340b340b330b330b320b310b300b2f0b2f0b2e0b2d0b2c0b2b,0xb440b430b420b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3b0b3a0b390b380b37,0xb520b520b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b470b460b460b45,0xb610b600b5f0b5e0b5d0b5b0b5c0b5b0b5a0b590b580b570b560b550b540b53,0xb6f0b6e0b6d0b6c0b6b0b6a0b690b680b670b660b660b650b640b630b630b62,0xb7c0b7b0b7a0b7a0b790b780b780b770b760b750b740b730b720b710b710b70,0xb880b870b860b860b850b840b840b830b830b820b810b800b7f0b7e0b7d0b7c,0xb920b910b910b900b900b8f0b8e0b8d0b8d0b8c0b8c0b8b0b8b0b8a0b8a0b89,0xb990b990b980b980b980b970b970b960b960b950b950b940b940b930b930b93,0xba10ba10ba00ba00ba00b9f0b9e0b9e0b9d0b9d0b9c0b9b0b9b0b9a0b9a0b9a,0xbaa0ba90ba90ba80ba70ba70ba70ba60ba50ba50ba50ba40ba30ba30ba30ba2,0xbb30bb20bb20bb10bb10bb10bb10bb00bb00baf0bae0bae0bae0bad0bac0bab,0xbb90bb80bb80bb70bb70bb70bb60bb60bb60bb50bb50bb40bb40bb40bb30bb3,0xbc00bc00bc00bbf0bbf0bbe0bbe0bbe0bbd0bbd0bbd0bbc0bbc0bbc0bbb0bba,0xbc90bc80bc80bc70bc70bc60bc60bc50bc50bc50bc40bc30bc30bc20bc20bc1,0xbd00bcf0bcf0bcf0bce0bce0bcd0bcc0bcc0bcb0bca0bca0bca0bc90bc90bc9,0xbd80bd80bd80bd70bd60bd60bd50bd40bd40bd30bd30bd30bd20bd10bd10bd0,0xbe00be00bdf0bdf0bde0bde0bdd0bdd0bdc0bdc0bdb0bdb0bda0bda0bd90bd9,0xbeb0bea0be90be80be70be60be60be50be50be40be40be30be20be20be20be1,0xbf60bf60bf50bf50bf40bf30bf30bf20bf10bf10bf00bf00bef0bee0bed0bec,0xc020c010c010c000bff0bfe0bfd0bfc0bfc0bfb0bfb0bfa0bf90bf80bf80bf7,0xc0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c080c070c070c060c050c040c040c03,0x7160c1a0c1a071407130c190c180c170c160c150c140c130c120c110c110c10,0x7230722072207210720071f071f071e071e071d071c071b071a071907190717,0x72f072e072e072d072c072b072b072a07290728072807270726072507250724,0x73e073d073c073b073a073a0739073807370736073507340733073207310730,0x749074807470747074607450745074407440743074207410740073f073f073e,0x7530752075207520751075107500750074f074e074e074d074c074b074b074a,0x75b075b075b075a075907590759075807570757075707560755075407540754,0x75f075f075e075e075e075d075d075d075d075d075c075c075c075c075c075b,0x7620c1b07620762076207610761076107610761076007600760075f075f075f,0xc1f0c1f0c1f0c1e0c1e0c1e0c1e0c1d0c1d0c1d0c1d076307630c1c0c1c0762,0xc280c270c260c260c250c250c240c230c230c230c220c210c210c200c200c20,0xc310c300c300c2f0c2f0c2e0c2e0c2d0c2d0c2c0c2b0c2b0c2a0c290c290c28,0xc3b0c3b0c3a0c390c380c370c370c360c360c350c340c340c330c330c320c31,0xc450c440c440c430c420c410c400c3f0c3f0c3e0c3e0c3d0c3d0c3d0c3c0c3c,0xc510c500c4f0c4e0c4d0c4d0c4c0c4b0c4a0c490c480c480c470c460c460c45,0xc5e0c5d0c5d0c5c0c5b0c5a0c590c580c570c560c560c550c540c530c530c52,0xc6a0c690c680c670c660c660c650c640c640c630c630c620c610c600c600c5f,0xc760c750c750c740c730c730c720c710c700c700c6f0c6e0c6d0c6c0c6c0c6b,0xc810c800c7f0c7e0c7d0c7c0c7b0c7a0c7a0c790c780c78022b022b022b0c77,0xc8e0c8d0c8d0c8c0c8b0c8a0c890c880c880c870c860c860c850c840c830c82,0xc9c0c9b0c9a0c990c980c980c970c960c950c940c930c920c910c900c8f0c8f,0xca90ca80ca70ca70ca60ca50ca50ca40ca30ca20ca20ca10ca00c9f0c9e0c9d,0xcb70cb70cb60cb50cb40cb40cb30cb20cb10cb00caf0cae0cad0cac0cab0caa,0xcc30cc20cc20cc10cc00cbf0cbf0cbe0cbe0cbd0cbc0cbb0cba0cb90cb80cb8,0xccd0ccd0ccc0ccb0cca0cca0cc90cc80cc80cc70cc60cc60cc50cc50cc50cc4,0xcd40cd40cd40cd30cd30cd20cd10cd10cd10cd00cd00ccf0cce0cce0cce0ccd,0xcd90cd90cd80cd80cd80cd80cd80cd80cd70cd70cd70cd60cd60cd60cd60cd5,0xcd9033d0cd90cd90cd90cd90cd90cd90cd90cd90cd90cd90cd90cd90cd90cd9,0xcdd0cdc0cdc0cdc0cdc0cdb0cdb0cda0cda0cda0cda0cda0cda0cda0cda0cd9,0xce30ce20ce20ce20ce10ce10ce10ce10ce00cdf0cdf0cdf0cde0cde0cdd0cdd,0xceb0ceb0ceb0cea0ce90ce80ce80ce70ce60ce60ce60ce50ce50ce50ce40ce3,0xcf60cf50cf50cf40cf30cf20cf20cf10cf10cf00cef0cee0cee0ced0cec0cec,0xd030d020d020d010d000cff0cff0cfe0cfd0cfc0cfc0cfb0cfa0cf90cf80cf7,0xd100d0f0d0f0d0e0d0d0d0c0d0b0d0a0d090d080d080d070d060d050d040d04,0xd1e0d1d0d1c0d1b0d1a0d1a0d190d180d170d160d150d140d130d130d120d11,0xd2c0d2b0d2a0d290d280d270d270d260d250d240d230d220d210d200d200d1f,0xd360d350d350d340d33039f0d320d310d300d300d300d2f0d2f0d2e0d2d0d2d,0xd430d420d420d410d400d3f0d3e0d3d0d3c0d3b0d3a0d390d390d380d370d37,0xd4f0d4e0d4e0d4d0d4d0d4c0d4b0d4b0d4a0d490d480d470d460d450d440d44,0xd590d580d580d570d560d560d550d550d540d530d530d520d520d510d500d50,0xd650d640d630d620d610d600d600d5f0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d59,0xd700d700d6f0d6e0d6e0d6d0d6c0d6b0d6b0d6a0d690d690d680d670d660d66,0xd7b0d7a0d7a0d790d790d780d770d770d760d750d740d740d730d720d720d71,0xd840d830d820d810d810d810d800d800d7f0d7f0d7e0d7d0d7d0d7d0d7c0d7c,0xd8d0d8d0d8d0d8c0d8b0d8b0d8a0d890d880d880d880d870d860d860d850d85,0xd940d940d940d930d930d920d920d920d910d910d900d8f0d8f0d8f0d8e0d8e,0xd9c0d9c0d9b0d9a0d990d990d990d990d980d980d980d970d960d960d950d94,0xda30da30da30da20da20da20da10da00d9f0d9f0d9f0d9e0d9d0d9d0d9d0d9d,0xdaa0daa0daa0da90da90da90da90da80da80da70da60da60da50da50da50da4,0xdb30db30db30db20db10db00daf0dae0dae0dad0dad0dac0dac0dac0dab0dab,0xdbc0dbc0dbc0dbb0dba0dba0db90db90db80db80db70db70db60db50db40db4,0xdc80dc70dc60dc50dc40dc40dc30dc30dc20dc10dc10dc00dc00dbf0dbe0dbd,0x43b04390439043804370dd10dd00dcf0dce0dcd0dcc0dcb0dca0dca0dc90dc8,0x44a04490dd2044804470445044504440443044204410440043f043e043d043c,0x4590458045704560455045504540dd40dd304510450044f044e044d044c044b,0x46704660dd504640463046104610460045f045e045e045d045c045b045a045a,0x4770475047504740473047204700dd70dd6046e046d046c046b046a04690468,0x4830dde0ddd04810ddc047f047f0ddb047d0dda0dda047b0dd9047a04790dd8,0xde90de80de70de60de60de50de40de30de30de20de10de104850de00ddf0ddf,0xdf40df40df30df20df20df10df00def0dee0ded0ded0dec0dec0deb0dea0de9,0xdfb0dfb0dfb0dfa0dfa0df90df90df90df90df80df70df60df60df50df50df5,0xe040e030e030e020e020e010e000e000e000dff0dff0dff0dff0dfe0dfd0dfc,0xe0a0e0b0e0a0e090e090e090e090e080e070e070e060e060e060e050e040e04,0xe120e120e120e110e110e100e0f0e0f0e0e0e0e0e0e0e0e0e0d0e0d0e0c0e0a,0xe190e190e190e180e180e180e180e170e170e160e160e150e130e140e130e12,0xe1f0e1f0e1f0e1e0e1e0e1e0e1d0e1d0e1c0e1c0e1c0e1b0e1b0e1b0e1a0e1a,0xe280e280e270e260e250e240e240e240e230e230e230e220e220e220e210e20,0xe310e310e300e2f0e2e0e2d0e2d0e2c0e2b0e2a0e2a0e2a0e290e290e290e28,0x9c909c809c809c809c709c609c609c509c509c409c309c309c009c00e320e32,0xe350e3409d20e330e3309d009d009cf09ce09ce09ce09cd09cc09cc09cb09ca,0xe400e3f0e3f0e3e0e3d0e3d0e3c0e3c0e3b0e3a0e390e380e370e370e360e36,0xe4e0e4d0e4c0e4b0e4a0e490e480e470e460e460e450e440e440e430e420e41,0x9ee09ee0e5a0e590e580e570e570e560e550e540e530e520e510e500e4f0e4e]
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

def localPhase3 : Phase := ⟨293,73,128,128⟩
def refs3 : Array ℕ := #[0xe670e660e650e650e640e630e620e610e600e5f0e5f0e5e0e5d0e5d0e5c0e5b,0xe740e730e720e710e710e700e6f0e6f0e6e0e6d0e6c0e6b0e6a0e690e690e68,0xe810e800e7f0e7f0e7e0e7d0e7c0e7b0e7a0e7a0e790e780e770e760e760e75,0xe8e0e8d0e8c0e8b0e8a0e890e890e890e880e870e860e850e840e830e830e82,0xe9c0e9b0e9a0e990e980e970e960e950e940e930e920e910e900e900e900e8f,0xea60ea50ea50ea50ea40ea40ea30ea20ea20ea10ea00ea00e9f0e9e0e9d0e9d,0xeb00eae0eaf0eae0ead0eac0eac0eab0eaa0eaa0ea90ea90ea80ea70ea60ea6,0xeb80eb80eb70eb70eb70eb50eb60eb50eb40eb30eb20eb20eb20eb10eb10eb1,0xebc0ebc0ebb0ebb0ebb0ebb0ebb0ebb0ebb0eba0eba0eba0eba0eb90eb80eb8,0xebf0ebf0ebe0ebd0ebd0ebd0ebc0ebc0ebc0ebc0ebc0ebc0ebc0ebc0ebc0ebc,0xec50ec50ec40ec30ec30ec30ec20ec20ec20ec10ec00ebf0ebf0ebf0ebf0ebf,0xecd0ecd0ecc0ecb0ecb0ecb0eca0ec90ec90ec90ec80ec70ec70ec70ec60ec5,0xed50ed50ed50ed40ed40ed30ed20ed10ed10ed10ed00ecf0ecf0ece0ece0ece,0xee20ee10ee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed70ed70ed60ed6,0xeee0eed0eec0eeb0eea0eea0ee90ee80ee70ee60ee50ee40ee40ee30ee30ee2,0xefc0efb0efa0ef90ef90ef80ef80ef70ef60ef50ef40ef30ef20ef10ef00eef,0xf080f070f060f060f050f040f030f020f010f010f000eff0eff0efe0efe0efd,0xf160f150f140f130f130f120f110f100f0f0f0e0f0d0f0c0f0b0f0b0f0a0f09,0xf220f210f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f1a0f190f180f180f17,0xf2d0f2c0f2c0f2b0f2b0f2a0f290f290f280f270f260f250f240f230f230f22,0xf390f380f370f370f360f350f350f340f340f330f320f320f310f300f2f0f2e,0xf440f430f430f420f420f410f410f400f3f0f3f0f3e0f3d0f3c0f3b0f3a0f39,0xf4e0f4d0f4c0f4c0f4b0f4b0f4a0f4a0f490f490f480f480f470f450f460f45,0xf5a0f590f580f580f580f570f570f560f550f540f530f530f520f510f500f4f,0xf650f640f630f630f620f620f620f610f610f600f5f0f5f0f5e0f5d0f5c0f5b,0xf6f0f6e0f6e0f6e0f6d0f6d0f6d0f6c0f6b0f6b0f6a0f6a0f690f680f670f66,0xf770f770f770f760f760f750f740f740f740f730f730f730f720f710f700f6f,0xf7d0f7c0f7c0f7c0f7c0f7b0f7b0f7b0f7b0f7a0f7a0f7a0f790f790f780f78,0xf820f820f820f820f810f810f7f0f7f0f7f0f7f0f800f7f0f7e0f7d0f7d0f7d,0xf870f870f860f860f860f860f850f850f850f850f840f840f840f840f830f82,0xf8d0f8d0f8d0f8c0f8b0f8b0f8a0f8a0f890f890f890f880f880f880f880f87,0xf960f950f950f940f930f930f930f920f920f910f910f900f900f8f0f8e0f8e,0xfa10fa00f9f0f9e0f9e0f9d0f9d0f9c0f9b0f9b0f9b0f9a0f990f990f980f97,0xfaa0faa0fa90fa80fa80fa70fa70fa60fa50fa50fa40fa40fa30fa20fa20fa1,0xfb90fb80fb70fb60fb50fb40fb40fb30fb20fb10fb00faf0fae0fad0fac0fab,0xfc60fc60fc50fc40fc30fc20fc10fc00fbf0fbe0fbe0fbd0fbc0fbb0fbb0fba,0xfd30fd30fd20fd10fd00fcf0b5b0fcf0fce0fcd0fcc0fcb0fca0fc90fc80fc7,0xfde0b6e0b6e0b6c0b6c0fdd0fdc0fdc0fdb0fda0fd90fd80fd70fd60fd50fd4,0xfea0fe90fe80fe70fe60fe50fe50fe40fe30fe20b740fe10fe00fdf0fdf0b70,0xff40ff30ff20ff20ff10ff00ff00fef0fef0fee0fed0fed0fec0feb0feb0fea,0xfff0ffe0ffe0ffd0ffd0ffc0ffb0ffa0ffa0ff90ff90ff80ff70ff60ff60ff5,0x100610061005100510051004100410031003100210021001100007fd07fd07fd,0x100e100d100c100c100c100b100b100b100a100a100a10091009100810071007,0x10161015101510151014101310131013101210111011101110101010100f100e,0x101c101b101b101a101a101a1019101910191018101810181018101710171016,0x10221022102110211021102010201020101f101f101e101e101e101d101d101d,0x102a102a1029102810281027102710260bb61025102410241024102310231022,0x103310321032103210311030102f102f102f102f102e102d102c102c102c102b,0x1039103810381038103710371037103610361036103510351035103410331033,0x1042104210411040103f103f103e103d103d103c103c103c103b103b103b103a,0x104a104a10491049104810481047104710461046104510451044104410431043,0x1053105310521052105110501050104f104f104e104e104d104c104c104c104b,0x105d105d105c105c105b105a105a105910581058105710571056105510551054,0x1069106810681067106610661065106410631062106210611060105f105f105e,0x22d022c022c022a02291071107002260225106f106f106e106d106c106b106a,0x23a023902390238023702370236023502340233023202310230022f022f022e,0x246024502450244024302420242024102410240023f023e023d023c023c023b,0x1078107710771076107510741074024d024c10731073024a0249107202480247,0x108710861085108410831083108210811080107f107e107d107c107b107a1079,0x1092109110901090108f108e108e108d108d108c108b108a1089108810881087,0x109d109c109b109b109a109a1099109910981097109710961095109410941093,0x10a610a610a610a510a410a410a410a310a210a210a210a110a0109f109f109e,0x10ab10ab10ab10ab10ab10aa10aa10a910a910a910a810a810a810a710a710a6,0x10b010af10af10af10af10af10ae10ad10ad10ae10ad10ad10ad10ac10ab10ac,0x10b410b410b310b210b210b210b110b110b110b110b110b010b010b010b010b0,0x10bd10bc10bb10ba10ba10b910b810b810b710b710b710b610b510b510b410b4,0x10c810c710c710c610c510c410c310c310c210c110c110c010bf10be10be10be,0x10d310d210d210d110d010cf10cf10ce10cd10cc10cb10cb10ca10ca10c910c8,0x10dd10dc10dc10db10db10da10da10d910d810d710d610d5068e068e10d410d4,0x10e810e710e710e610e510e510e410e410e310e210e110e110e010df10de10dd,0x10f410f310f310f210f110f010ef10ee10ed10ed10ed10ec10eb10ea10e910e8,0x110010ff10fe10fd10fc10fc10fb10fa10fa10f910f910f810f710f610f610f5,0x110b110a110a1109110811081107110611051105110411041103110211021101,0x11131112111211111110110f110f110e110e110d110b110b110c110c110c110c,0x1120111f111f111e111d111c111b111a111a1119111811181117111611151114,0x112e112d112c112b112a11291128112711261125112411231122112211211121,0x113a11391138113811371136113611351135113411331132113111311130112f,0x114611451144114411431143114211411140113f113e113d113c113c113b113b,0x11541153115211511150114f114f114e114e114d114c114b114a114911481147,0x11611160115f115e115d115d115c115b115b115a115911581157115711561155,0x1168116911681167116711661166116511651165116411631162116211621161,0x116f1170116f116f116e116e116e116e116d116d116c116c116c116b116b116a,0x117211721171117111711171117111711171117111711171117111711170116f,0x1177117611751175117511741174117311731173117311731173117311731172,0x117f117e117e117d117b117c117b117b117a1179117911791178117811771177,0x118811881188118711861185118411831182118211821181118111811180117f,0x11931192119211911190118f118f118e118e118d118c118b118b118a11891189,0x119f119e119d119c119c119b119b119a119a1199119811971196119511951194,0x11ad11ac11ab11aa11a911a811a711a611a511a411a411a311a211a111a011a0,0x11bd11bc11bb11ba11b911b811b711b611b511b411b311b211b111b011af11ae,0x11cb11ca11ca11c911c811c711c611c511c411c411c311c211c111c011bf11be,0x11d611d511d511d411d311d211d211d111d011d011cf11ce11ce11cd11cc11cc,0x11e411e311e211e111e011df11df11de11dd11dd11dc11db11da11d911d811d7,0x11ef11ee11ee11ed11ed11ec11eb11eb11ea11e911e911e811e711e711e611e5,0x11fc11fb11fa11f911f811f811f711f711f611f511f411f311f311f211f111f0,0x1207120612051205120412031202120212011200120011ff11ff11fe11fd11fc,0x12111211121012101210120f120e120d120d120c120b120b120a120912081208,0x121c121b121a1219121912181217121712161216121512141214121312121212,0x12231222122112211221122112201220121f121f121e121d121d121d121c121c,0x122b122b122b122a122912291228122812271227122612261225122512241224,0x123312331232123112311230122f122e122e122e122d122d122d122d122c122c,0x123a123a12391238123812381237123712371237123612351234123412341233,0x12411241124112401240123f123e123e123d123d123c123c123b123b123a123a,0x1248124812481247124712471247124612461245124412441243124312431242,0x125012501250124f124d124e124d124c124c124b124b124a124a124a12491249,0x1259125912591258125712571256125612551254125312531252125212511251,0x12651264126412631262126112601260125f125e125e125d125d125c125b125a,0x12711270126f126e126d126d126c126b126b126a126912681267126712661265,0x1280127f127f127e127d127c127b127a12791278127712761275127412731272,0x128f128e128d128c128b128b128a128912881287128612851284128312821281,0x129e129d129c129b129a12991298129712961295129512941293129212911290,0x12ad12ac12ab12aa12a912a812a712a612a512a412a412a312a212a112a0129f,0x12b712b612b612b512b512b412b412b312b212b112b112b012b012af12af12ae,0x12c212c112c112c012bf12be12be12bd12bd12bc12bb12bb12ba12b912b812b8,0x12cc12cc12cb12cb12cb12ca12c912c812c812c712c712c612c512c412c412c3,0x12d412d412d312d212d112d012d012d012d012cf12cf12ce12ce12cd12cd12cd,0x12db12da12da12da12da12d912d912d912d912d712d712d812d712d612d512d5,0x12e012e012e012df12df12df12df12de12de12de12dd12dd12dd12dc12dc12db,0x12e512e512e512e412e412e412e412e312e312e312e312e212e212e212e112e0,0x4bc04bc04bb04bb04ba04ba04ba04b904b904b904b704b704b704b712e612e6,0x12e912e804c212e712e704c104c004c004bf04bf04be04bd04bd04bd04bc04bc,0x12f412f312f212f112f012f012ef12ef12ee12ed12ec12eb12eb12eb12ea12e9,0x12ff12ff12fe12fd12fc12fb12fa12f912f912f812f712f712f612f612f512f4,0x130a130913081308130713061305130413041303130213021301130113001300,0x13151314131413131313131213111310130f130f130f130e130d130c130b130b,0x132213211320131f131e131e131d131d131c131b131a13191318131713161316,0x132f132e132e132d132c132b132a132913281328132713261325132413241323,0xe5b0e5b133b133a13391338133813371336133513341333133213311330132f]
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

def localPhase4 : Phase := ⟨366,73,128,64⟩
def refs4 : Array ℕ := #[0xe68134113400e65133f0e630e62133e133d0e5f0e5f133c0e5d0e5d0e5c0e5b,0x134e134d134c134b134b134a13491349134813470e6d13461345134413431342,0x135b135b135a135a13591358135713561355135413530e79135213511350134f,0x136813681367136613651364136413631362136113611360135f135e135d135c,0x137313731372137213711370136f136e136e136d136d136c136b136b136a1369,0x137d137c137b137b137a137a137a137913791378137713771376137513740e9e,0xeb113820eae0eae0eae138113800eac137f137f0eaa0eaa137e137e137d137d,0xeb90eb90eb70eb70eb70eb70eb70eb70eb40eb40eb30eb40eb40eb10eb10eb1,0xebc0ebc0ebc0ebc0ebc0ebc0ebb0ebb0ebb0eba0eba0eba0eba0eb90eb90eb9,0xec00ec013840ebe0ebe0ebe0ebe0ebe0ebe0ebe138313830ebc0ebc13830ebc,0x138913891388138713861386138613860ec313851385138513850ec10ec00ec0,0x139113911391139013901390138f138e138e138d138d138c138b138b138b138a,0x139b139b139b139a139a13991398139713961396139513941394139313921392,0x13a713a613a513a413a313a213a213a113a113a013a0139f139e139e139d139c,0x13b213b113b013b013af13af13ae13ad13ac13ab13ab13aa13aa13a913a913a8,0x13bf13be13be13bd13bc13bb13bb13ba13b913b813b713b613b513b413b413b3,0x13cb13ca13c913c913c813c713c713c613c513c513c413c313c313c213c113c0,0x13d513d513d413d313d30f120f1213d20f0f13d113d113d013cf13ce13cd13cc,0x13de13dd13dc13dc13db13da13d90f1d0f1c0f1b0f1b0f1b13d813d713d713d6,0x13ea13e913e913e813e813e713e613e513e413e313e213e113e013df13df13de,0x13f713f613f513f513f413f313f213f113f113f013ef13ee13ed13ec13ec13eb,0x14011400140013ff13ff13fe13fe13fd13fc13fc13fb13fb13fa13f913f813f7,0x140b140b140a1409140814081407140714061406140514051404140214031402,0x141314131412141214121411141114101410140f140e140e140d140c140c140c,0x141c141c141b141b141a14191419141814181417141614161416141514151414,0x14231423142214221421142014201420141f141f141e141e141e141d141d141d,0x142814280f7c0f7b0f7b14271426142614261425142514251425142414241423,0x142c142c142b142a142a142a142a142914291429142914290f7e0f7e0f7e1428,0x1431143014301430142f142f142f142e142e142e142e142e142d142d142c142c,0x1438143814371437143614361434143414351434143314331433143314321431,0x143f143f143f143e143e143e143d143c143b143b143b143a143a143a14391438,0x1449144914491448144714471447144614461445144414431442144114401440,0x1455145414541453145214511450144f144e144d144d144c144b144b144b144a,0x145f145f145e145d145d145c145c145b145a1459145814581457145614561455,0x146d146c146b146a146914681468146714661466146514641463146214611460,0x147b147b147a14791478147714761475147414731473147214711470146f146e,0x14891488148714861485148402e502e51483148214811480147f147e147d147c,0x14971496149514941493149214911490148f148e148e148d148c148b148b148a,0x14a414a314a214a214a114a014a0149f149e149d149c149b149a149914991498,0x14b014af14ae14ae14ad14ac14ac14ab14ab14aa14a914a814a714a614a514a4,0x14ba14b914b914b814b814b714b714b614b614b514b514b414b414b314b214b1,0x14c214c114c014c014c014bf14bf14be14be14bd14bd14bc14bc14bb14bb14bb,0x14c914c914c814c814c814c714c614c614c514c514c514c414c40c3714c30c37,0x14d114d114d114d014cf14cf14cf14ce14cd14cd14cd14cc14cb14cb14cb14ca,0x14da14d914d914d814d814d814d714d614d614d514d414d414d414d314d314d2,0x14df14df14df14de14de14de14dd14dd14dd14dc14dc14db14db14db14da14da,0x14e514e514e514e414e414e314e314e314e214e214e214e114e114e114e014e0,0x14ee14ed14ed14ec14ec14eb14eb14ea14ea14ea14e914e814e814e714e714e6,0x14f514f414f414f414f314f314f214f114f114f114f014f014f014ee14ef14ee,0x14fd14fd14fd14fc14fb14fb14fa14f914f914f814f814f814f714f614f614f5,0x15051505150415041503150315021502150115011500150014ff14ff14fe14fe,0xbeb0beb0be80be80be7150b150b150a150a1509150915081507150715071506,0xbf60bf60bf50bf50bf40bf30bf30bf20bf10bf10bf00bf00bef0bee0bee0bec,0xc020c010c010c000bff0bfe0bfd0bfc0bfc0bfb0bfb0bfa0bf90bf80bf80bf7,0xc0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c080c070c070c060c050c040c040c03,0x7160c1a0c1a071407130c190c180c170c160c150c140c130c120c110c110c10,0x7230722072207210720071f071f071e071e071d071c071b071a071907190717,0x72f072e072e072d072c072b072b072a07290728072807270726072507250724,0x73e073d073c073b073a073a0739073807370736073507340733073207310730,0x749150c07470747074607450745074407440743074207410740073f073f073e,0x15131512151215121511151115101510150f150e150e074d074c150d150d074a,0x151b151b151b151a151915191519151815171517151715161515151415141514,0x151f151f151e151e151e151d151d151d151d151d151c151c151c151c151c151b,0x1523152315231523152315211521152215221521152015201520151f151f151f,0x1527152715271526152615261526152515251525152515241524152415241523,0x1530152f152e152e152d152d152c152b152b152b152a15291529152815281528,0x1539153815381537153715361536153515351534153315331532153115311530,0x1543154215411540153f14c314c3153e153e153d153c153c153b153b153a1539,0x154e154d154d154c154b154a1549154815481547154715461546154615451544,0x155a155915591558155715561555155415531552155115511550154f154f154e,0x156715661566156515641563156215611560155f155f155e155d155c155c155b,0x157315721572157115701570156f156e156e156d156c156b156a156915691568,0x157e157d157c157b157a157a1579157815771577157602dd02dc157515751574,0x1586158502e81584158315821582158115811580157f157f0fcf0fcf0fcf0fce,0x15931592159215911590158f158e158d158d158c158b158a1589158802ec1587,0x15a115a0159f159e159d159d159c159b159a1599159815971596159515941594,0x15b015af15ae15ad15ac15ab15aa15a915a815a715a715a615a515a415a315a2,0x15bb15bb15ba01b101af01af01ae15b915b815b715b615b515b415b315b215b1,0x15c715c615c515c415c315c215c215c115c115c015bf15bf15be15bd15bc15bc,0x15d015d015cf15ce15cd15cd15cc15cb15cb15ca15ca15ca15c915c915c915c8,0x15d815d815d815d715d715d615d515d515d515d415d415d315d215d215d115d0,0x15dd15dd15dd15dd15dd15dd15dd15dd15dc15dc15dc15db15db15db15da15d9,0x15de15de15de15de15de15de15de15de15de15de15de15de15de15de15dd15dd,0x15e315e215e215e215e215e115e115e015e015e015e015e015e015e015df15de,0x15e915e815e815e815e715e715e715e715e615e515e515e515e415e415e315e3,0x15f115f215f115f015ef15ee15ee15ed15ec15ec15ec15eb15eb15eb15ea15e9,0x15ff15fe15fd15fc15fb15fa15fa15f915f915f815f715f615f615f515f415f3,0x160c160b160b160a160916081607160616051604160416031602160116011600,0x161916181618161716161615161416131612161116111610160f160e160d160d,0x162716261625162416231623162216211620161f161e161d161c161c161b161a,0x16351634163416331632163116311630162f162e162d162c162b162a16291628,0x1640163f163e163d163c163b163b163a16391639163916381638163716361636,0x164d164c164c164b164a16491648164716461645164416431643164216411641,0x1659165816581657165716561655165516541653165216511650164f164e164e,0x166416631662166116601660165f165f165e165d165d165c165c165b165a165a,0x166f166e166e166d166c166b166a166916681667166716661666166516651664,0x167a167a16791678167816771676167516751674167316731672167116701670,0x1687168616851684168416831682168216811680167f167f167e167d167c167b,0x168f168e168e168d168d168d168c168c168b168b168a16891689168916881688,0x1698169816981697169616961696169516941694169316921691169116901690,0x169f169f169f169e169e169d169c169c169b169b169b169a169a169a16991699,0x16a616a616a616a516a416a416a416a416a316a316a216a116a016a016a0169f,0x16ae16ae16ad16ac16ac16ac16ac16ab16aa16aa16aa16a916a816a816a716a7,0x16b516b516b516b416b416b416b416b316b316b216b116b116b016b016b016af,0x16be16be16bd16bc16bb16ba16ba16b916b916b816b816b716b716b716b616b6,0x16c916c916c916c816c716c716c616c516c416c316c216c216c116c016bf16bf,0x16d516d416d316d216d116d116d016d016cf16ce16ce16cd16cd16cc16cb16ca,0x16e216e116e116e016df16de16dd16dc16db16da16d916d816d716d716d616d5,0x16f116f016ef16ee16ed16ec16ec16eb16ea16e916e816e716e616e516e416e3,0x170016ff16fe16fd16fc16fc16fb16fa16f916f816f716f616f516f416f316f2,0x170e170d170c170b170a17091708170717061705170517041703170217011701,0x171c171b171b171a17191718171717171716171517141713171217111710170f,0x172a172917291728172717261725172417231722172217211720171f171e171d,0x173617351734173317331732173117301730172f172e172e172d172c172b172b,0x173f173f173e173e173e173d173c173b173a1739173917381738173717371736,0x1746174617461745174517441744174417441743174317421742174117401740,0x174d174c174c174b174b174a174a174a174a1749174917491749174817481747,0x17521752175217511751175117511750174f174f174f174f174f174e174d174d,0x1755175517551754175404b904b904b904b704b704b704b712e612e617531752,0xe190e190e190e180e180e180e180e170e170e160e160e160e140e140e141755,0x175717570e1f175617560e1e0e1d0e1d0e1c0e1c0e1c0e1b0e1b0e1b0e1a0e1a,0x9b409b31760175f175e175d175d175d175c175c175b175a175a175a17591758,0x176a176a17691768176717661765176417631762176217621761176109b509b4,0x1774177317721772177117701770176f176f176e176d176d176c176c176b176b,0x177f177e177e177d177d177c177b177a17791779177917781777177717761775,0x178c178b178a1789178817881787178717861785178417831782178117801780,0x1799132e179817971796179517941793179217911790178f178f178e178e178d,0xe5b0e5b133b133a1339179e179e13371336179d179d179c1332179b179a1799]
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

def localPhase5 : Phase := ⟨366,73,192,64⟩
def refs5 : Array ℕ := #[0x17ac17ab17aa17a917a817a717a617a517a417a317a317a217a117a117a0179f,0x17ba17b917b817b717b717b617b517b517b417b317b217b117b017af17ae17ad,0x17c817c817c717c717c617c517c417c317c217c117c017bf17be17bd17bc17bb,0x17d617d617d517d417d317d217d217d117d017cf17ce17cd17cc17cb17ca17c9,0x17e117e117e017e017df17de17dd17dc17dc17db17db17da17d917d917d817d7,0x17ea17e917e917e917e817e817e817e717e717e617e517e517e417e317e317e2,0x17f217f117f017f017f017ef17ef17ee17ed17ed17ec17ec17eb17eb17ea17ea,0x17f617f617f517f517f517f517f417f417f317f317f317f317f317f217f217f2,0x17f917f917f917f917f917f917f917f917f917f817f717f717f717f617f617f6,0x17fe17fe17fd17fc17fc17fc17fc17fc17fc17fc17fc17fc17fb17fb17fa17f9,0x18041804180418031802180218011801180017ff17ff17ff17ff17fe17fe17fe,0x180c180c180c180b180b180b180b180a180a1809180818071806180618061805,0x18161816181518141814181318121811181018101810180f180f180e180d180d,0x182218211820181f181e181d181d181c181c181b181b181a1819181918181817,0x182d182c182b182b182a182a1829182818271826182618251825182418241823,0x183a183918391838183718361836183518341833183218311830182f182f182e,0x18451844184318431842184118411840183f183f183e183d183d183c183c183b,0x185218511850184f184f184e184e184d184c184b184b184a1849184818471846,0x185e185d185c185c185b185a185a185918581857185718571856185518541853,0x186a186918681867186718661865186418631862186218611860185f185f185e,0x187618751874187418731872187118701870186f186e186e186d186c186c186b,0x1880187f187e187d187d187c187c187b187a187a187918791878187718771876,0x1889188918881887188618861885188518841884188318831882188118811881,0x18911891189018901890188f188f188e188e188d188c188c188b188a188a188a,0x189b189a18991899189818971897189618961895189418941894189318931892,0x18a318a318a218a218a118a018a018a0189f189f189e189e189e189c189d189c,0x18aa18aa18aa18a918a918a818a718a718a718a618a618a618a618a518a418a3,0x18b018b018b018af18af18af18af18ad18ad18ad18ae18ad18ac18ab18ab18aa,0x18b618b618b618b618b518b518b418b318b318b218b218b218b118b118b018b0,0x18be18be18bd18bc18bb18ba18b818b818b918b818b718b718b718b718b718b6,0x18c418c418c418c318c318c318c218c118c018c018c018bf18bf18bf18bf18be,0x18cc18cc18cc18cb18ca18ca18ca18c918c918c818c818c718c618c618c518c5,0x18d818d718d718d618d518d418d318d218d118d018d018cf18ce18ce18ce18cd,0x18e218e218e118e018e018df18df18de18dd18dc18db18db18da18d918d918d8,0x18f018ef18ee18ed18ec18eb18eb18ea18e918e918e818e718e618e518e418e3,0x18fd18fc022018fb18fa18f918f818f718f618f518f518f418f318f218f218f1,0x19000230022f18ff022e022c022c022c022a0229107110700225106f18fe106e,0x1905023c1904023b1903023a0239190202380237023702351901023302330231,0x19131912191119111910190f190f190e190d190c190b190a1909190819071906,0x191f191e191d191d191c191b191b191a191a1919191819171916191519141913,0x1929192819281927192719261925192419241923192319221922192119211920,0x19301930192f192f192f192e192e192d192d192c192c192b192b192a192a192a,0x1937193719361936193619351934193419331933193319321932193119311931,0x194119401940193f193e193d193d193c193b193b193b193a1939193919391938,0x194a194919491948194819481948194719471946194519451945194419431942,0x194f194f194f194e194e194e194d194d194d194c194c194b194b194b194a194a,0x1955195519551954195419531953195319521952195219511951195119501950,0x14ee195c195c14ec14ec195b195b195a195a195a195919581958195719571956,0x14f514f414f414f414f314f314f214f114f114f114f014f014f014ee14ee14ee,0x14fd14fd14fd14fc14fb14fb14fa14f914f914f814f814f814f714f614f614f5,0x15051505150415041503150315021502150115011500150014ff14ff14fe14fe,0xbeb0beb0be80be80be7150b150b150a150a1509150915081507150715071506,0xbf60bf60bf50bf50bf40bf30bf30bf20bf10bf10bf00bf00bef0bee0bee0bec,0xc020c010c010c000bff0bfe0bfd0bfc0bfc0bfb0bfb0bfa0bf90bf80bf80bf7,0xc0f0c0e0c0e0c0d0c0c0c0b0c0a0c090c080c070c070c060c050c040c040c03,0x71607150c1a071407130c190c180c170c160c150c140c130c120c110c110c10,0x1964196319631962196119601960195f195f195e195d071b071a071807180717,0x1970196f196f196e196d196c196c196b196a1969196919681967196619661965,0x197f197e197d197c197b197b197a197919781977197619751974197319721971,0x198a19891988198819871986198619851985198419831982198119801980197f,0x199419931993199319921992199119911990198f198f198e198d198c198c198b,0x199c027e199c199b199a199a199a199919981998199819971996199519951995,0x199f199f199e199e199e199d199d199d199d199d027f027f027f027f027f199c,0x28919a002890289028902880288028802880288028702870287199f199f199f,0x19a419a419a419a319a319a319a319a219a219a219a219a119a119a119a10289,0x19af19ae19ad19ac19ab19aa19a919a819a819a819a719a619a619a519a519a5,0x19b819b719b719b619b619b519b519b419b419b319b219b219b119b019b019af,0x19c119c119c019bf19be19bd19bd19bc19bc19bb19ba19ba100b100b19b919b8,0x19cc19cb19ca19c919c819c719c619c519c519c419c419c319c319c319c219c2,0x19d719d619d619d519d419d419d319d219d119d019cf19cf19ce19cd19cd19cc,0x19e519e419e419e319e219e119e019df19de19dd19dd19dc19db19da19d919d8,0x19f119f019f019ef19ee19ee19ed19ec19ec19eb19ea19e919e819e719e719e6,0x19fe19fd19fd19fc19fb19fa19f919f819f719f719f619f519f419f319f319f2,0x1a091a081a071a061a051a041a041a031a031a021a011a011a001a001a0019ff,0x1a171a161a151a141a131a121a111a101a101a0f1a0e1a0e1a0d1a0c1a0b1a0a,0x1a261a251a241a231a221a221a211a201a1f1a1e1a1d1a1c1a1b1a1a1a191a18,0x1a331a321a311a311a301a2f1a2f1a2e1a2d1a2c1a2c1a2b1a2a1a291a281a27,0x1a411a411a401a3f1a3e1a3e1a3d1a3c1a3b1a3a1a391a381a371a361a351a34,0x1a4c1a4b1a4b1a4a1a491a481a481a471a471a461a451a451a441a431a421a42,0x1a561a561a551a541a531a531a521a511a511a501a501a501a4f1a4f1a4e1a4d,0x1a5e1a5e1a5e1a5d1a5d1a5c1a5b1a5b1a5b1a5a1a5a1a591a581a581a571a56,0x1a631a641a631a631a631a631a631a631a621a621a621a611a611a611a601a5f,0x117111711a641a641a641a641a641a641a641a641a641a641a641a641a641a63,0x1a68117511751a671a6711741a661a651a651a651a651a651a651a651a651171,0x1a6d117d117d117d117b117b1a6c1a6c1a6b1a6a1a6a1a6a1a691a691a681a68,0x1a731a731a731a721a71118411841183118211821a701a6f1a6f1a6f1a6e1a6d,0x1a7b1a7a1a7a1a791a781a771a77118e118e1a76118c1a751a75118a1a741a74,0x1a84119e1a831a821a811a801a801a7f1a7e119811981197119611951a7d1a7c,0x1a901a8f1a8f1a8e1a8d11a91a8c1a8b1a8a1a891a891a881a871a861a851a85,0x1a9d1a9c1a9b1a9a1a991a991a981a9711b61a961a951a941a931a931a921a91,0x11cb1aa71aa61aa51aa41aa31aa311c51aa211c41aa11aa011c211c01a9f1a9e,0x11d61aaa1aaa11d411d311d21aa91aa811cf11cf11cf11ce11ce11cd11cc11cc,0x1ab41ab31ab31ab21ab11ab01ab01aaf11dd1aae1aad1aac1aac1aab11d711d7,0x1ac01abf1abe1abd1abd1abc1abb1abb1aba1ab91ab91ab81ab71ab61ab51ab5,0x1aca1ac91ac91ac81ac71ac71ac61ac61ac51ac41ac41ac31ac31ac21ac11ac1,0x1ad51ad41ad41ad31ad21ad11ad11ad01acf1ace1acd1acc1acc1acb1acb1aca,0x1ae01ae01adf1ade1ade1add1adc1adb1adb1ada1ad91ad91ad81ad71ad61ad6,0x1aeb1aea1aea1ae91ae91ae81ae71ae71ae61ae51ae41ae41ae31ae21ae21ae1,0x1af41af31af21af11af11af11af01af01aef1aef1aee1aed1aed1aed1aec1aec,0x1afd1afd1afd1afc1afb1afb1afb1afa1af81af91af81af71af61af61af51af5,0x1b041b041b031b021b021b011b011b011b001b001b001aff1aff1aff1afe1afe,0x1b0c1b0c1b0c1b0b1b0a1b0a1b0a1b091b071b081b071b061b051b051b051b04,0x1b141b141b131b121b121b121b121b111b101b101b101b0f1b0e1b0e1b0d1b0d,0x1b1b1b1b1b1b1b1a1b1a1b1a1b1a1b191b191b181b171b171b161b161b161b15,0x1b241b241b231b221b211b201b201b1f1b1f1b1e1b1e1b1d1b1d1b1d1b1c1b1c,0x1b2f1b2f1b2f1b2e1b2d1b2d1b2c1b2b1b2a1b291b281b281b271b261b251b25,0x1b3b1b3a1b3a1b391b381b371b361b361b351b341b341b331b331b321b311b30,0x1271126f126f126e126d1b431b42126b1b411b401b3f1b3e1b3d1b3d1b3c1b3b,0x1280127f127f127e127d127c127b127a12791278127712761275127412731272,0x128f128e128d128c128b128b128a128912881287128612851284128312821281,0x129e129d129c129b129a12991298129712961295129512941293129212911290,0x12ad12ab12ab12aa12a912a812a612a61b4412a412a412a312a212a112a0129f,0x12b71b4a1b4a12b51b4912b412b41b4812b21b471b4712b01b4612af12af1b45,0x1b551b541b531b521b521b511b501b4f1b4f1b4e1b4d1b4d12b91b4c1b4b1b4b,0x1b5d1b5d1b5c1b5c1b5c1b5b1b5b1b5a1b591b581b581b571b571b561b561b55,0x174617461746174517451744174417441744174317431b5e1b5e174117411741,0x1b611b60174c1b5f1b5f174a174a174a174a1749174917491749174817481747,0xe0a0e0b0e0b1b661b661b661b661b651b641b641b631b631b631b621b611b61,0x1b6c1b6c1b6c1b6b1b6b1b6a1b691b691b681b681b681b681b671b670e0c0e0a,0x9a309a31b721b711b711b711b711b701b701b6f1b6e1b6e1b6d1b6d1b6d1b6c,0x1b771b771b771b761b761b761b751b751b741b741b741b731b731b7309a409a4,0x1b821b821b811b801b7f1b7e1b7e1b7e1b7d1b7d1b7c1b7b1b7b1b7a1b791b78,0x1b8c1b8c1b8b1b8a1b891b881b871b861b851b841b841b841b831b831b831b82,0x1b961b951b941b941b931b921b921b911b911b901b8f1b8f1b8e1b8e1b8d1b8d,0x1ba21ba11ba11ba01ba01b9f1b9e1b9d1b9c1b9b1b9b1b9a1b991b991b981b97,0x1bad1bac1bab1baa1ba91ba91ba81ba81ba71ba61ba61ba51ba41ba41ba31ba3,0x1bbb1bba1bb91bb81bb71bb61bb51bb41bb31bb21bb11bb01bb01baf1baf1bae,0x179f179f1bc61bc51bc41bc31bc31bc21bc11bc01bc01bbf1bbe1bbd1bbc1bbb]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((128:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((128:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((366:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL0_g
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
    · have hR1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((64:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((64:ℝ)*(Real.pi/2048)) := ⟨hL0_g.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((64:ℝ)*(Real.pi/2048)) ((128:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hL0_g.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1_p hR2_g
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
  · have hR0_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((366:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((192:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((192:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((192:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR1_p hR2_g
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
