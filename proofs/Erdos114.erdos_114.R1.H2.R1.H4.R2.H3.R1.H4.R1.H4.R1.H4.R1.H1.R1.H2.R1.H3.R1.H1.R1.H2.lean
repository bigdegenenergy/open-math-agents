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
  | 0 => #[0x3f1800,0x401800,0xd000d401801,0x180018401802,0x3d003d411803,0x430042411804,0x490048411805,0x5e005c421806,0x5f005d421906,0x640062421907,0x760073431908,0x7b0078431909,0x81007c43190a,0x8b008644190a,0x90008b44190b,0x9e009845190c,0xa4009c45190d,0xa900a145190e,0xb100a9461a0e,0xb700ad461a0f,0xc300b8471a10,0xc800bc471a11,0xd400c6481a12,0xd900ca481a13,0xdf00d0491a13,0xe500d4491a14,0xef00dd4a1a15,0xf500e14a1a16,0xf600e24a1b16,0x10000eb4b1b17,0x10500ee4b1b18,0x10a00f34c1b18,0x11000f64c1b19,0x11a00fe4d1b1a,0x11f01014d1b1b,0x12401054e1b1b,0x12901084e1b1c,0x132010f4f1b1d,0x13901144f1c1e,0x13d0118501c1e,0x142011b501c1f,0x14c0121511c20,0x1510123511c21,0x1550126521c21,0x15a0129521c22,0x15e012c531c22,0x163012e531c23,0x16c0132541c24,0x16e0136541d24,0x176013b551d25,0x17c013d551d26,0x17f013f561d26,0x1840141561d27,0x1880143571d27,0x18d0145571d28,0x1960148581d29,0x19e014b591d2a,0x1a3014c591d2b,0x1a801535a1e2b,0x1ae01545a1e2c,0x1b101565b1e2c,0x1b601575b1e2d,0x1b901585c1e2d,0x1be01595c1e2e]
  | 1 => #[0x1c1015a5d1e2e,0x1c6015a5d1e2f,0x1c9015b5e1e2f,0x1cf015c5e1e30,0x1d301645f1f30,0x1d901645f1f31,0x1e10165601f32,0x1e90166611f33,0x1ee0167611f34,0x1f10167621f34,0x1f80167631f35,0x1fb016f632035,0x2020170642036,0x2080170642037,0x20a0170652037,0x20f0170652038,0x2120170662038,0x2170171662039,0x21a0171672039,0x21c0179672139,0x221017967213a,0x224017968213a,0x229017968213b,0x22b017969213b,0x230017969213c,0x23501816a223c,0x23a01816a223d,0x23d01816b223d,0x24201816b223e,0x24401896b233e,0x246018a6c233e,0x24c018a6c233f,0x24e01916c243f,0x25101996c253f,0x24c01916b243f,0x24901996b253e,0x24701996a253e,0x24101986a253d,0x241019f69263d,0x23c019f69263c,0x23a019f68263c,0x234019e68263b,0x232019e67263b,0x22c019d67263a,0x22c01a366273a,0x22601a2662739,0x22401a2652739,0x21c01a0642738,0x213019e632737,0x20d01a1622836,0x205019b622735,0x205019e612835,0x1fc019b602834,0x1f401985f2833,0x1eb01945e2832,0x1e301915d2831,0x1dc01905c2930,0x1d3018c5b292f,0x1cd01895b292e,0x1ca01875a292e,0x1c401845a292d,0x1c1018259292d,0x1bb017f59292c,0x1b8017d58292c]
  | 2 => #[0x1b2017a58292b,0x1af017757292b,0x1ab0176572a2a,0x1a0016e562929,0x1a10170562a29,0x198016a552a28,0x18f0164542a27,0x1890160542a26,0x186015d532a26,0x1800159532a25,0x1760152522a24,0x170014e522a23,0x16d014b512a23,0x1680148512b22,0x1640145502b22,0x15e0141502b21,0x15401394f2b20,0x14e01344f2b1f,0x14a01314e2b1f,0x144012c4e2b1e,0x14001284d2b1e,0x13a01244d2b1d,0x134011f4d2b1c,0x12901164c2b1b,0x11f010d4b2b1a,0x11901084b2b19,0x11501054a2c19,0x10e01004a2c18,0x10300f6492c17,0xfd00f0492c16,0xf100e6482c15,0xeb00e1482c14,0xdf00d6472c13,0xd900d0472c12,0xcc00c5462c11,0xc600bf462c10,0xb900b3452c0f,0xb300ae452d0e,0xac00a6442d0e,0xa500a0442d0d,0x9e009a442d0c,0x8f008c432d0b,0x880085432d0a,0x82007f432d09,0x770075422d09,0x70006e422d08,0x690068422d07,0x630062422d06,0x550053412d06,0x4d004c412d05,0x460045412d04,0x3f003f412e03,0x260025402e03,0x1b001b402e02,0xf000f402e01,0x402e00,0x3f2e00,0x3f2e01,0x3f2e02,0x3e2e03,0x3e2e04,0x3e2e05,0x3e2f06,0x3d2f07]
  | 3 => #[0x3d2f08,0x1300113d2f09,0x2e002b3d2f0a,0x3f003c3d2f0b,0x3700343c2f0c,0x4800443c2f0d,0x5600513c2f0e,0x63005d3c2f0f,0x6f00693c2f10,0x6f00693c3010,0x7a00743c3011,0x85007e3c3012,0x8f00873c3013,0x9900903c3014,0xa300993c3015,0xac00a23c3016,0xb500aa3c3017,0xbe00b23c3018,0xc700ba3c3019,0xd700c83d301a,0xdf00d03d301b,0xe800d83d311c,0xf000de3d301d,0xf100df3d311d,0xf900e63d311e,0x10100ed3d311f,0x10700f23e311f,0x10e00f93e3120,0x11600ff3e3121,0x11e01063e3122,0x12b01113f3123,0x13301173f3124,0x13a011d3f3125,0x1460128403126,0x1480129403226,0x14f012f403227,0x15a0139413228,0x162013e413229,0x16d014742322a,0x174014d42322b,0x17f015543322c,0x186015a43322d,0x18a015e44322d,0x191016344322e,0x195016645322e,0x19d016d45332f,0x1a40172453330,0x1a3016f453230,0x1a80174463330,0x1af0179463331,0x1b2017c473331,0x1b90181473332,0x1c30188483333,0x1cd018f493334,0x1d40193493335,0x1d701964a3335,0x1de019a4a3336,0x1e1019c4b3336,0x1e4019e4c3336,0x1ec01a54c3437,0x1f501a84d3338,0x1f601ab4d3438,0x20001b14e3439,0x20301b34f3439]
  | 4 => #[0x20a01b74f343a,0x20c01b950343a,0x21301bc50343b,0x21601be51343b,0x21801c052343b,0x21f01c452343c,0x22201c553343c,0x22301c953353c,0x22d01ce54353d,0x22b01ca54343d,0x22f01cf55353d,0x23201d156353d,0x23801d456353e,0x23b01d657353e,0x23d01d758353e,0x23f01d959353e,0x24601dc59353f,0x24901dd5a353f,0x24b01df5b353f,0x24d01e25b363f,0x24f01e45c363f,0x25101e55d363f,0x25301e75e363f,0x25601e85f363f,0x25101e760363e,0x25501ec61373e,0x24f01ea61373d,0x24801e761373c,0x24b01e962373c,0x24401e662373b,0x23e01e362373a,0x23701e0623739,0x23101de623738,0x23201e0623838,0x22a01db623737,0x22c01dd623837,0x22501da623836,0x21f01d7623835,0x21c01d5613835,0x21601d2613834,0x20f01ce613833,0x20901cb613832,0x20601c9603832,0x20001c5603831,0x1fa01c1603830,0x1f101bb5f382f,0x1ea01b85f382e,0x1e101b15e382d,0x1e201b35e392d,0x1dc01af5e392c,0x1d201a75d382b,0x1d301a85d392b,0x1cd01a45d392a,0x1c4019d5c3929,0x1ba01965b3928,0x1b401925b3927,0x1ab018b5a3926,0x1a501865a3925,0x1a20183593925,0x19c017f593924,0x1920177583923,0x18c0173583922,0x183016b573921,0x1790163563920]
  | 5 => #[0x173015e56391f,0x169015655391e,0x160014d54391d,0x156014553391c,0x150014053391b,0x1500141533a1b,0x1460138523a1a,0x1400132523919,0x13c012f513a19,0x136012a513a18,0x1320126503a18,0x12c0121503a17,0x126011c503a16,0x12201174f3a16,0x11c01124f3a15,0x11101084e3a14,0x10600fe4d3a13,0x10000f94d3a12,0xfb00f44c3a12,0xf500ef4c3a11,0xf000e94b3a11,0xea00e44b3a10,0xde00d94a3a0f,0xd800d44a3a0e,0xcc00c8493a0d,0xc000bd483a0c,0xba00b7483a0b,0xad00ab473a0a,0xa600a3463a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x8c008a453a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0xf000f403a01,0x403b00,0x3f3b00,0x3f3a00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x373b0b,0x363b0c,0x353b0d,0x343b0e,0x40003343b0f,0xb0007333b10,0x11000c333b11]
  | 6 => #[0x170010323b12,0x1c0014313b13,0x220018313b14,0x220018303b14,0x27001b303b15,0x2b001e2f3b16,0x3000222f3b17,0x3000222e3b17,0x3400252e3b18,0x3800282e3b19,0x3c002a2d3b1a,0x4e00422d3b1b,0x5400472c3b1c,0x69005c2c3b1d,0x6e00602b3b1e,0x8000712b3b1f,0x8700782a3c20,0x9700862a3c21,0x9500842a3b21,0xa400922a3b22,0x9c008a293c22,0xab0098293c23,0xb700a2293b24,0xb800a4293c24,0xc500b0293c25,0xbd00a8283c25,0xca00b4283c26,0xd700bf283c27,0xdc00c3273c28,0xe800ce273c29,0xf300d8273c2a,0xff00e2273c2b,0x10a00eb273c2c,0x11500f5273c2d,0x10f00ef263c2d,0x11a00f8263c2e,0x1240101263c2f,0x12f010a263c30,0x1390113263c31,0x143011b263c32,0x14d0123263c33,0x1520128273c33,0x15c012f273c34,0x1650137273c35,0x16f013f273c36,0x17d014a283c37,0x1860151283c38,0x18f0158283c39,0x193015c293c39,0x19d0163293c3a,0x1a001662a3c3a,0x1a9016d2a3c3b,0x1ad01702b3c3b,0x1b601762b3c3c,0x1ba017a2c3c3c,0x1c301802c3c3d,0x1c601832d3c3d,0x1d2018c2e3c3e,0x1d6018f2f3c3e,0x1d90192303c3e,0x1e20198303c3f,0x1e5019b313c3f,0x1e8019d323c3f,0x1ec01a0333c3f]
  | 7 => #[0x1ef01a3343c3f,0x1f201a6353c3f,0x1f501a9363c3f,0x1f801ab373c3f,0x1fc01ae383c3f,0x1ff01b0393c3f,0x1f701ab393c3e,0x1fa01ae3a3c3e,0x1fd01b13b3c3e,0x20001b33c3c3e,0x1f801ae3c3c3d,0x1fb01b13d3c3d,0x1fe01b43e3c3d,0x1f601af3e3c3c,0x1fa01b13f3c3c,0x1fd01b4403c3c,0x1f501af403c3b,0x1f801b2413c3b,0x1f301af423c3a,0x1f601b1433c3a,0x1ee01ad433c39,0x1e901aa443c38,0x1e401a8453c37,0x1e001a5463c36,0x1d801a0463c35,0x1db01a3473c35,0x1d4019e473c34,0x1cf019b483c33,0x1c80196483c32,0x1c10191483c31,0x1c40194493c31,0x1bc018f493c30,0x1b50189493c2f,0x1b8018c4a3c2f,0x1b101874a3c2e,0x1aa01824a3c2d,0x1a3017d4a3c2c,0x19f017a4b3c2b,0x19801754b3c2a,0x19101704b3c29,0x18a016a4b3c28,0x18301654b3c27,0x17c015f4b3c26,0x175015a4b3c25,0x16e01544b3c24,0x167014f4b3c23,0x16001494b3c22,0x15901444b3c21,0x152013e4b3c20,0x14b01384b3c1f,0x14401324b3b1e,0x14501334b3c1e,0x13e012d4b3c1d,0x13601274b3b1c,0x12c011e4a3c1b,0x12501184a3c1a,0x12501174a3b1a,0x11e01114a3b19,0x117010c4a3b18,0x10c0101493b17,0x10500fb493b16,0xff00f6493b15,0xf800f0493b14,0xec00e5483b13]
  | 8 => #[0xe600df483b12,0xdf00d9483b11,0xd300cd473b10,0xcc00c7473b0f,0xc600c1473b0e,0xbf00bb463b0e,0xb800b5463b0d,0xb200af463b0c,0xa400a1453b0b,0x9e009b453b0a,0x8f008d443b09,0x880087443b08,0x820081443b07,0x780076433b07,0x710070433b06,0x6b006a433b05,0x580057423b04,0x520052423b03,0x400040413b03,0x3a003a413b02,0x380038413b01,0xf000f403b01,0x3e3b00,0x3d3b03,0x3c3b04,0x3b3a05,0x3b3b06,0x3a3b07,0x393a07,0x393a08,0x383a09,0x373a0a,0x373a0b,0x363a0c,0x353a0d,0x353a0e,0x343a0f,0x333a0f,0x40003333a10,0xb0007323a11,0x11000b313a12,0x16000f303a13,0x1b0013303a14,0x2000172f3a15,0x25001a2e3a16,0x2a001d2e3a17,0x2a001d2d3a17,0x2e00202c3a18,0x3200232c3a19,0x3600262b3a1a,0x3a00282a3a1b,0x3d002b2a3a1c,0x3d002b293a1c,0x41002d293a1d,0x440030283a1e,0x470032273a1f,0x41002d27391f,0x5b004c273a20,0x4a003a263a20,0x60004f263921,0x4e003f253921,0x670056253922,0x7c0069253923,0x6f005c243923]
  | 9 => #[0x82006f243924,0x760063233924,0x890074233925,0x7d0069223925,0x8f007a223926,0x96007f213927,0xa6008e213928,0x9d0085203928,0xad0094203929,0xb300991f392a,0xc200a61f392b,0xba009e1e392b,0xc800ab1e392c,0xc000a31d392c,0xce00b01d392d,0xd500b51c392e,0xe200c11c392f,0xdb00ba1b392f,0xe600c31b3830,0xe200bf1a3930,0xef00cb1a3931,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x12000ef143838,0x12c00f9143839,0x12600f4133839,0x13200fe13383a,0x13000fb13373a,0x13e010713383b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x154011611373e,0x15f011e11373f,0x15c011b11363f,0x161012012363f,0x165012413363f,0x16a012814363f,0x16e012c15363f,0x164012415363e,0x166012516353e,0x16a012917353e,0x16f012d18353e,0x164012518353d,0x169012919353d,0x15f012119353c,0x16301261a353c,0x168012a1b353c,0x15d01221b353b,0x16201261c353b,0x16001231c343b,0x166012a1d353b]
  | 10 => #[0x15c01231d353a,0x15f01241e343a,0x154011c1e3439,0x15901201f3439,0x15e0125203439,0x154011d203438,0x1580121213438,0x14e011a213437,0x153011e223437,0x1490116223436,0x14e011b233436,0x1490117243435,0x1420112253334,0x1440114253434,0x1490119263434,0x13d010e263333,0x1420113273333,0x138010b273332,0x1330108283331,0x138010d293331,0x12f0105293330,0x12a01022a332f,0x12f01072b332f,0x12500ff2b332e,0x12b01042c332e,0x12100fc2c332d,0x12601022d332d,0x11d00fa2d332c,0x11b00f82d322c,0x11900f72e332b,0x11300f22f322a,0x10f00f0303229,0x10600e8303228,0x10b00ed313228,0x10200e5313227,0xfe00e3323226,0xf500db323225,0xfb00e1333225,0xf100d9333224,0xee00d7343223,0xeb00d5353222,0xe100cd353221,0xe000cb353121,0xdd00c9363120,0xd400c136311f,0xdb00c837311f,0xd100bf37311e,0xc800b737311d,0xc500b638311c,0xc300b539311b,0xba00ac39311a,0xb800ab3a3119,0xaf00a33a3118,0xa5009a3a3117,0xa400993a3017,0xae00a33b3117,0xa4009a3b3116,0x9900903b3015,0x86007f3d3011,0x7c00763d3010,0x71006c3d300f,0x74006f3e300e,0x6a00663e300d,0x5f005b3e300c]
  | 11 => #[0x5400513e300b,0x4700453e300a,0x4700443e2f0a,0x4f004d3f2f09,0x4400423f2f08,0x3700363f2f07,0x2900283f2f06,0x1600153f2f05,0x3f2f04,0x3f2f03,0x3f2f02,0x3f2f01,0x3f2f00,0x3f2e03,0x3f2e04,0x1600153f2e05,0x3e2e06,0xa00093e2e07,0x2800263e2e08,0x3900363e2e09,0x4600443e2e0a,0x2c00293d2d0a,0x3e003a3d2d0b,0x4c00483d2d0c,0x5900543d2d0d,0x5400503c2d0e,0x61005c3c2d0f,0x5e00583b2d10,0x6b00643b2d11,0x77006f3b2d12,0x76006e3a2d13,0x8100783a2d14,0x800076392c15,0x8b0081392c16,0x96008b392c17,0x8c0080382c17,0x97008b382c18,0xa20094382c19,0x98008b372c19,0xa30095372c1a,0xa50095362c1b,0xaf009f362c1c,0xa60096352c1c,0xb100a0352c1d,0xbc00a9352c1e,0xb300a1342c1e,0xbc00a8342b1f,0xbf00aa332b20,0xc900b3332b21,0xc200ab322b21,0xcc00b4322b22,0xcf00b6312b23,0xd200b8302b24,0xdc00c1302b25,0xd500ba2f2b25,0xe000c32f2b26,0xe300c52e2b27,0xe500c52d2a28,0xef00cd2d2a29,0xe900c72c2a29,0xf300cf2c2a2a,0xec00c92b2a2a,0xf700d22b2a2b,0xf000cc2a2a2b]
  | 12 => #[0xfb00d42a2a2c,0xff00d7292a2d,0x10100d628292e,0x10300d9282a2e,0x10700dc272a2f,0x10500d927292f,0xff00d326292f,0x10900db262930,0x11300e3262931,0x10e00de252931,0x10800d9242931,0x11200e1242932,0x11700e3232933,0x11100de222933,0x11b00e6222934,0x11600e1212934,0x11300de212834,0x11d00e5212835,0x11800e0202835,0x12200e8202836,0x11d00e31f2836,0x12700eb1f2837,0x12200e61e2837,0x11c00e11d2837,0x12700e91d2838,0x12100e41c2838,0x12900e81c2739,0x12c00ec1c2839,0x12600e71b2839,0x12e00eb1b273a,0x12900e61a273a,0x12e00e919273b,0x12800e518273b,0x13300ec18273c,0x12e00e817273c,0x12800e316273c,0x12500df16263c,0x13000e616263d,0x12b00e215263d,0x13000e514263e,0x12b00e013263e,0x12200d712253e,0x12d00df12253f,0x12700da11253f,0x11e00d110243f,0x12200d510253f,0x11200c810243e,0x10e00c310233e,0x10200bb10233d,0x10800c011233d,0x10400bb11223d,0xf800b211223c,0xfe00b812223c,0xf200af12223b,0xf900b413223b,0xed00ab13223a,0xe800a613213a,0xe300a3142139,0xd60099142138,0xdd009f152138,0xd00095152137,0xca0092162136,0xc6008d162036,0xb80082162035]
  | 13 => #[0xc00089172035,0xb2007e172034,0xba0085182034,0xac007a182033,0xa60076192032,0x910064191f31,0x9b006d1a1f31,0x8b005f1a1f30,0x9600691b1f30,0x85005b1b1f2f,0x7f00571c1f2e,0x6b00461c1f2d,0x7900521d1f2d,0x6400411d1f2c,0x5e003b1d1e2c,0x6d00481e1e2c,0x5600351e1e2b,0x4f00301f1e2a,0x2d00141f1e29,0x47002a201e29,0x1e000b201e28,0x211e27,0x221e26,0x221d26,0x231d25,0x231d24,0x241d24,0x241d23,0x251d22,0x251d21,0x261d21,0x271d20,0x271d1f,0x271c1f,0x281c1e,0x291c1e,0x291c1d,0x291c1c,0x2a1c1c,0x2b1c1b,0x2b1c1a,0x2c1c19,0x2d1c19,0x2d1c18,0x2d1b17,0x2e1b17,0x2f1b16,0x2f1b15,0x301b15,0x301b14,0x311b14,0x311b13,0x321b12,0x331b11,0x331b10,0x341a10,0x341a0f,0x351a0e,0x351a0d,0x361a0d,0x361a0c,0x371a0c,0x371a0b,0x381a0a]
  | 14 => #[0x391a09,0x391a08,0x3a1908,0x3a1907,0x3b1906,0x3b1905,0x3c1904,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x380038411802,0x540053421804,0x590058421805,0x6b0069431806,0x70006d431707,0x750072431708,0x80007c441708,0x850081441709,0x8a008544170a,0x98009245170b,0x9d009645170c,0x9d009545160c,0xa2009a45170d,0xaf00a646170e,0xb400a946160f,0xb900ad461610,0xbe00b1461611,0xc500b7471611,0xca00bb471612,0xd000bf471613,0xd500c2471614,0xd400c0471514,0xd900c4471515,0xe400cc481516,0xea00cf481517,0xef00d3481518,0xf400d6481519,0xfa00d848151a,0xff00db48151b,0x10400e049151b,0x10300da48141c,0x10d00e149141d,0x11300e349141e,0x11800e549141f,0x11d00e7491420,0x12300e9491421,0x12800eb491422,0x12e00ec491423,0x12700e4481323,0x13100e7491324,0x13200e6481325,0x13700e8481326,0x13d00e9481327,0x13a00e1481227,0x14200ea481328,0x14800eb481329,0x14500e3481229,0x14100e1471229,0x14600e247122a,0x14c00e347122b,0x15100e447122c,0x15700e447122d,0x15000da46112d]
  | 15 => #[0x15500da46112e,0x15a00db46112f,0x15700da45112f,0x15c00da451130,0x16200db451131,0x15e00da441131,0x16300da441132,0x16100d0431033,0x16700d0431034,0x16300cf421034,0x16900d0421035,0x16600c5410f36,0x16a00cf411036,0x17000d0411037,0x16b00c5410f37,0x16800c5400f37,0x16d00c5400f38,0x16900c43f0f38,0x16b00c43e0f39,0x16700b83d0e3a,0x16300b83c0e3a,0x16800b83c0e3b,0x16400b73b0e3b,0x16600b73a0e3c,0x15c00ab390d3c,0x16100ab390d3d,0x15d00aa380d3d,0x15900a9370d3d,0x15f00aa370d3e,0x153009e360c3e,0x15b00a9360d3e,0x15600a8350d3e,0x14f009d350c3e,0x14b009c340c3e,0x151009c340c3f,0x14d009b330c3f,0x148009a320c3f,0x13c008d310b3f,0x137008c300b3f,0x133008a2f0b3f,0x12e00892e0b3f,0x120007c2d0a3f,0x11c007a2c0a3f,0x11700782b0a3f,0x11000772b0a3e,0x10100692a093e,0x10b00742a0a3e,0xfb006729093e,0xf4006529093d,0xee006228093d,0xdc005427083d,0xd5005227083c,0xce004f26083c,0xc6004c26083b,0xb0003d25073b,0xbf004925083b,0xa8003925073a,0x9f0036250739,0x960032240739,0x8c002d240738,0x6b001b230638,0x6b001c240637,0x4e0010230636,0x3a000a230635]
  | 16 => #[0x1b0002230634,0x230533,0x230532,0x230531,0x230530,0x230430,0x23042f,0x23042e,0x24042d,0x24042c,0x24042b,0x24032a,0x25032a,0x250329,0x250328,0x260327,0x260326,0x260226,0x260325,0x270224,0x270223,0x280222,0x280221,0x290220,0x29011f,0x2a011e,0x2a011d,0x2b011c,0x2c011b,0x2c001a,0x2c011a,0x2d0119,0x2d0018,0x2e0017,0x2f0016,0x2f0015,0x300014,0x300013,0x310013,0x310012,0x320011,0x320010,0x33000f,0x34000f,0x34000e,0x34000d,0x35000d,0x36000c,0x36000b,0x37000a,0x380009,0x380008,0x390007,0x3a0007,0x3a0006,0x3a0005,0x3b0005,0x3c0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000]
  | 17 => #[0x400001,0x380038410001,0x380038410002,0x4f004f420003,0x4f004f420004,0x610061430005,0x700070440005,0x700070440006,0x7d007d450007,0x890089460008,0x890089460009,0x94009447000a,0x94009447000b,0x9e009e48000b,0x9e009e48000c,0xa800a849000d,0xa800a849000e,0xb100b14a000e,0xb100b14a000f,0xb900b94b000f,0xb900b94b0010,0xc200c24c0011,0xca00ca4d0012,0xca00ca4d0013,0xd100d14e0013,0xd100d14e0014,0xd100d14e0015,0xd900d94f0015,0xd900d94f0016,0xe000e0500016,0xe000e0500017,0xe700e7510018,0xe700e7510019,0xed00ed52001a,0xf400f453001b,0xf400f453001c,0xfa00fa54001d,0xfa00fa54001e,0x100010055011f,0x1060106560020,0x1060106560120,0x1060106560121,0x10c010c570122,0x10c010c570123,0x1120112580123,0x1120112580124,0x1180118590225,0x1180118590226,0x11d011d5a0227,0x11d011d5a0228,0x12301235b0228,0x12301235b0229,0x12501235b032a,0x12801285c032a,0x12801285c022b,0x12801285c032b,0x12801285c032c,0x12d012d5d032c,0x12d012d5d032d,0x12d012d5d032e,0x13201325e032f,0x148012d5d042f,0x14a01325e0430,0x14b01325e0431]
  | 18 => #[0x14c01385f0432,0x14d01385f0433,0x14d01385f0434,0x16601385f0534,0x16701385f0535,0x16801385f0536,0x169013d600536,0x16a013d600537,0x17c01385f0637,0x17f013d600638,0x17d01385f0638,0x17e01385f0639,0x180013d600639,0x18001385f063a,0x18f01385f073a,0x19101385f073b,0x19301385f073c,0x19101325e073c,0x1a001325e083d,0x19301325e073d,0x19e012d5d083d,0x1a0012d5d083e,0x19e01285c083e,0x1aa01285c093e,0x1a801235b093e,0x1aa01235b093f,0x1a8011d5a093f,0x1b3011d5a0a3f,0x1a6011859093f,0x1b00118590a3f,0x1ae0112580a3f,0x1ac010c570a3f,0x1b20106560b3f,0x1b00100550b3f,0x1aa00fa540b3e,0x1a800f4530b3e,0x1ad00ed520c3e,0x1a600e7510c3d,0x1a400e0500c3d,0x1a100d94f0c3d,0x1a800d94f0d3d,0x1a300d94f0d3c,0x19d00d94f0c3c,0x1a100d14e0d3c,0x19a00ca4d0d3b,0x19700c24c0d3b,0x19200c24c0d3a,0x19500bc4b0e3a,0x18d00bc4a0e39,0x18a00bc490e39,0x18600bc490e38,0x18200bc480e38,0x17e00bc480e37,0x17a00bc470e37,0x17a00c7470f36,0x17700c7460f36,0x17200c7460f35,0x16e00c7450f35,0x16900c7450f34,0x16600c6440f34,0x16500d1441033,0x15800c5430f32,0x15c00cf431032,0x15800cf421032]
  | 19 => #[0x15300ce421031,0x14d00cd421030,0x14900cc411030,0x14300cc41102f,0x13d00d240112e,0x13800d140112d,0x13300ce3f112d,0x12d00cd3f112c,0x12700cb3f112b,0x12200c83e112b,0x11c00c73e112a,0x11500c53e1129,0x11300c83d1229,0x10d00c53d1228,0x10700c33d1227,0x10000c03d1226,0xfa00bb3c1226,0xf400b83c1225,0xed00b53c1224,0xf000ba3c1324,0xe900b63c1323,0xdf00ad3c1222,0xdb00ac3b1322,0xd400a83b1321,0xcd00a43b1320,0xc5009f3b131f,0xbe009a3b131e,0xb100913a141d,0xa8008b3a141c,0xa000853a141b,0x97007e3a141a,0x8f00773a1419,0x8600703a1418,0x7c00683a1417,0x7200603a1416,0x7400633a1516,0x6a005a3a1515,0x5e00503a1514,0x5200453a1513,0x4400383a1512,0x57004b3b1512,0x4a00403b1511,0x3c00323b1510,0x2900213b150f,0x3b150e,0xd00083b160e,0x3b160d,0x3b160c,0x3b160b,0x3c160a,0x3c1609,0x3c1608,0x3c1708,0x3d1707,0x3d1606,0x3d1706,0x3d1705,0x3d1704,0x3e1703,0x3e1702,0x3e1701,0x3f1701,0x3f1d00,0x401d00]
  | 20 => #[0xe000e401d01,0x190019401d02,0x3e003d411d03,0x3e003d411e03,0x440043411e04,0x4a0049411e05,0x60005e421e06,0x660064421e07,0x770075431e08,0x7d007a431e09,0x83007f431e0a,0x8d0089441e0a,0x92008e441e0b,0x93008e441f0b,0xa1009c451f0c,0xa700a1451f0d,0xad00a5451f0e,0xb400ad461f0e,0xba00b1461f0f,0xc600bd471f10,0xcc00c1471f11,0xd800cc481f12,0xdd00d0481f13,0xe400d7492013,0xe900db492014,0xf400e54a2015,0xfa00e94a2016,0x10500f24b2017,0x10a00f64b2018,0x10f00fb4c2018,0x11400ff4c2019,0x11f01074d201a,0x124010b4d201b,0x12a01114e211b,0x12f01154e211c,0x139011c4f211d,0x13f01204f211e,0x143012350211e,0x148012750211f,0x152012e512120,0x1570131512121,0x15b0134522121,0x1610138522122,0x165013d532222,0x16b0140532223,0x1740146542224,0x17d014c552225,0x183014f552226,0x1860152562226,0x18c0154562227,0x18f0157572227,0x1950159572228,0x19d015e582229,0x19f0162582329,0x1a7016659232a,0x1ad016859232b,0x1b0016b5a232b,0x1b6016d5a232c,0x1b9016f5b232c,0x1be01705b232d,0x1c101725c232d,0x1c701745c232e,0x1ca01765d232e,0x1d1017c5d242f]
  | 21 => #[0x1d4017e5e242f,0x1d9017f5e2430,0x1dc01815f2430,0x1e201825f2431,0x1ea0185602432,0x1f20187612433,0x1f80188612434,0x1fa0189622434,0x1fc018f622534,0x2040191632535,0x203018b632435,0x20c0192642536,0x2120193642537,0x2150194652537,0x21a0195652538,0x21d0195662538,0x2220196662539,0x2240196672539,0x227019d672639,0x22e019e68263a,0x236019f69263b,0x24001a66a273c,0x24601a76a273d,0x24801a76b273d,0x24e01a76b273e,0x25201ae6c283e,0x25001a76c273e,0x25801af6c283f,0x25a01b56c293f,0x25801b56b293f,0x25201b46b293e,0x25401bb6b2a3e,0x25201ba6a2a3e,0x24c01ba6a2a3d,0x24a01b9692a3d,0x24401b8692a3c,0x24401bd682b3c,0x23e01bc682b3b,0x23c01bb672b3b,0x23601ba672b3a,0x23301b9662b3a,0x22e01b8662b39,0x22b01b7652b39,0x22301b5642b38,0x22501b9642c38,0x21c01b6632c37,0x21401b3622c36,0x20e01b1622c35,0x20b01af612c35,0x20301ac602c34,0x1fa01a85f2c33,0x1f101a35e2c32,0x1f301a75e2d32,0x1ea01a25d2d31,0x1e1019d5c2d30,0x1d801985b2d2f,0x1d201955b2d2e,0x1cf01935a2d2e,0x1c9018f5a2d2d,0x1c6018d592d2d,0x1c0018a592d2c,0x1bd0187582d2c,0x1b70184582d2b,0x1b50183572e2b]
  | 22 => #[0x1af0180572e2a,0x1a60179562e29,0x19d0173552e28,0x193016c542e27,0x18d0168542e26,0x18a0165532e26,0x1840160532e25,0x17a0159522e24,0x1740155522e23,0x1710151512e23,0x16b014f512f22,0x168014b502f22,0x1610147502f21,0x158013e4f2f20,0x151013a4f2f1f,0x14d01364e2f1f,0x14701314e2f1e,0x143012d4d2f1e,0x13d01284d2f1d,0x13701244d2f1c,0x12c011b4c2f1b,0x12201114b2f1a,0x11b010c4b2f19,0x11701084a3019,0x11101034a3018,0x10600f9493017,0xff00f4493016,0xf400e9483015,0xed00e4483014,0xe100d9473013,0xdb00d3473012,0xce00c7463011,0xc800c2463010,0xbb00b545300f,0xb400af45300e,0xad00a844310e,0xa600a244310d,0x9f009c44300c,0x90008d43310b,0x8a008743310a,0x830081433109,0x780076423109,0x71006f423108,0x6a0069423107,0x640062423106,0x550054413106,0x4e004d413105,0x470046413104,0x40003f413103,0x260026403103,0x1b001b403102,0xf000f403101,0xf000f403201,0x403200,0x3f3200,0x3f3201,0x3f3202,0x3e3203,0x3e3204,0x3e3205,0x3e3206,0x3d3207,0x3d3208,0x1800163d3309]
  | 23 => #[0x31002f3d330a,0x41003e3d320b,0x42003f3d330b,0x3b00373c330c,0x4b00473c330d,0x5900553c330e,0x6600613c330f,0x72006c3c3310,0x7d00763c3311,0x8700803c3312,0x91008a3c3313,0x9b00933c3314,0xa5009c3c3315,0xae00a43c3316,0xb800ae3c3417,0xc100b53c3318,0xc200b63c3418,0xca00be3c3419,0xda00cd3d341a,0xe300d43d341b,0xeb00db3d341c,0xf300e33d341d,0xfc00ea3d341e,0x10400f13d341f,0x10900f63e341f,0x11100fd3e3420,0x11901043e3421,0x121010a3e3422,0x12f01173f3523,0x136011c3f3424,0x137011d3f3524,0x13f01233f3525,0x14b012e403526,0x1530134403527,0x15e013e413528,0x1650143413529,0x171014d42352a,0x178015242352b,0x183015b43352c,0x18a016043352d,0x18e016344352d,0x195016944352e,0x19a016e45362e,0x1a1017345362f,0x1a80178453630,0x1ac017b463630,0x1b30180463631,0x1b60183473631,0x1bd0187473632,0x1c7018f483633,0x1d20196493634,0x1d9019b493635,0x1dc019d4a3635,0x1e301a14a3636,0x1e601a44b3636,0x1e801a64c3636,0x1ef01aa4c3637,0x1f901b14d3638,0x1fb01b34d3738,0x20501ba4e3739,0x20701bc4f3739,0x20e01c04f373a,0x21101c250373a,0x21801c550373b]
  | 24 => #[0x21b01c751373b,0x21d01c952373b,0x22401cd52373c,0x22701cf53373c,0x23001d454373d,0x23201d655373d,0x23501d856373d,0x23d01de56383e,0x24001e057383e,0x23e01dc57373e,0x24201e158383e,0x24401e359383e,0x24b01e659383f,0x24e01e85a383f,0x25001e95b383f,0x25201eb5c383f,0x25501ec5d383f,0x25701ee5e383f,0x25b01f35f393f,0x25901ef5f383f,0x25601f160393e,0x25901f361393e,0x25201f061393d,0x24b01ed61393c,0x24e01ef62393c,0x24701ec62393b,0x24001e962393a,0x23a01e6623939,0x23b01e9623a39,0x23301e3623938,0x23501e6623a38,0x22e01e3623a37,0x22801df623a36,0x22101dc623a35,0x21f01da613a35,0x21801d6613a34,0x21201d3613a33,0x20b01cf613a32,0x20901cd603a32,0x20201c9603a31,0x1fc01c5603a30,0x1f301bf5f3a2f,0x1ed01bb5f3a2e,0x1e301b55e3a2d,0x1dd01b15e3a2c,0x1d401aa5d3a2b,0x1ce01a65d3a2a,0x1c5019f5c3a29,0x1c501a05c3b29,0x1bc01995b3b28,0x1b501935b3a27,0x1b601955b3b27,0x1ad018d5a3b26,0x1a601895a3b25,0x1a30186593b25,0x19d0181593b24,0x1940179583b23,0x18e0175583b22,0x184016d573b21,0x17a0165563b20,0x1740160563b1f,0x16b0158553b1e,0x161014f543b1d,0x1570146533b1c]
  | 25 => #[0x1510142533b1b,0x1470139523b1a,0x1410134523b19,0x13d0130513b19,0x137012b513b18,0x1320126503b18,0x12c0121503b17,0x127011c503b16,0x12201184f3b16,0x11c01134f3b15,0x11101094e3b14,0x10700ff4d3b13,0x10100fa4d3b12,0xfc00f44c3b12,0xf600ef4c3b11,0xf000ea4b3b11,0xea00e54b3b10,0xdf00da4a3b0f,0xd900d44a3b0e,0xcd00c9493b0d,0xc000bd483b0c,0xba00b8483b0b,0xad00ab473b0a,0xa600a3463b0a,0xa0009e463b09,0x9a0099463c08,0x920090453c08,0x8c008a453b07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3c3c03,0x3b3c04,0x3b3c05,0x3a3c05,0x3a3c06,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x373c0b,0x363c0c,0x353c0d,0x30002343c0e,0xa0007343c0f,0x11000c333c10,0x170010333c11,0x1d0015323c12,0x230018313c13,0x28001c313c14,0x28001c303c14,0x2d0020303c15]
  | 26 => #[0x3100232f3c16,0x3600262f3c17,0x3600262e3c17,0x3a00292e3c18,0x3e002c2e3c19,0x42002f2d3c1a,0x5000452d3c1b,0x56004a2c3c1c,0x6b005e2c3c1d,0x7000622b3c1e,0x8200732b3c1f,0xa600942a3c22,0x1f601af413b3b,0x1f101ad423b3a,0x1f401af433b3a,0x1ec01aa433b39,0x1e801a8443b38,0x1e301a5453b37,0x1de01a3463b36,0x1d7019e463b35,0x1da01a1473b35,0x1d2019c473b34,0x1ce0199483b33,0x1c70194483b32,0x1bf018f483b31,0x1c20192493b31,0x1bb018d493b30,0x1b40188493b2f,0x1b7018b4a3b2f,0x1b001854a3b2e,0x1a901804a3b2d,0x1a2017b4a3b2c,0x19e01794b3b2b,0x19701744b3b2a,0x190016e4b3b29,0x18901694b3b28,0x18201644b3b27,0x17b015e4b3b26,0x17401594b3b25,0x16d01534b3b24,0x166014e4b3b23,0x165014d4b3a23,0x15f01484b3b22,0x15701424b3a21,0x151013c4b3a20,0x14a01374b3a1f,0x14301314b3a1e,0x13c012b4b3a1d,0x13601264b3a1c,0x12b011c4a3a1b,0x12401164a3a1a,0x11d01114a3a19,0x117010b4a3a18,0x10b0100493a17,0x10500fb493a16,0xfe00f5493a15,0xf800ef493a14,0xec00e4483a13,0xe500de483a12,0xdf00d8483a11,0xd200cd473a10,0xcc00c7473a0f,0xc500c1473a0e,0xbf00ba463a0e]
  | 27 => #[0xb800b4463a0d,0xb200ae463a0c,0xa400a1453a0b,0x9d009b453a0a,0x9d009b45390a,0x8e008c443a09,0x880086443a08,0x820080443907,0x770076433907,0x710070433906,0x6b006a433905,0x580057423904,0x520052423903,0x400040413903,0x3a003a413902,0x380038413901,0xf000f403901,0x403900,0x3f3900,0x3e3900,0x3e3901,0x3d3902,0x3d3903,0x3c3904,0x3b3904,0x3b3905,0x3b3906,0x3a3907,0x393907,0x393908,0x383909,0x37390a,0x37380a,0x37390b,0x36390c,0x35380d,0x35380e,0x34380f,0x33380f,0x333810,0x323811,0x30002313812,0x90006303813,0xe000a303814,0x13000d2f3815,0x1800112e3816,0x1d00142e3817,0x1d00142d3817,0x2100172c3818,0x25001a2c3819,0x29001c2b381a,0x2d001f2a381b,0x3100222a381c,0x31002229381c,0x2a001d29371c,0x34002429381d,0x38002628381e,0x35002527371f,0x520043273720,0x3d002f263720,0x5a004a263721,0x470038253721,0x620050253722,0x770064253723]
  | 28 => #[0x690057243723,0x7d006a243724,0x71005d233724,0x84006f233725,0x780063223725,0x8b0075223726,0x91007a213727,0xa20089213728,0x980080203728,0xa8008f203729,0xaf00941f372a,0xbe00a11f372b,0xb500991e372b,0xc400a61e372c,0xb9009c1d362c,0xc800a81d362d,0xce00ad1c362e,0xdc00b91c362f,0xd400b21b362f,0xe200be1b3630,0xdb00b71a3630,0xe800c31a3631,0xe100bc193631,0xee00c8193632,0xfb00d2193633,0xf500cc183633,0x10100d7183634,0xfb00d1173634,0x10800dc173635,0x10e00e0163636,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x11800e7143538,0x12400f0143539,0x11f00eb133539,0x12b00f513353a,0x13600fe13353b,0x13100f912353b,0x13d010212353c,0x13a00ff12343c,0x13700fe11353c,0x13500fb11343c,0x140010411343d,0x13b00ff10343d,0x147010810343e,0x14c010c11343e,0x157011511343f,0x154011211333f,0x159011612333f,0x15e011a13333f,0x162011e14333f,0x164011f15323f,0x167012215333f,0x15a011715323e,0x15e011b16323e,0x163011f17323e,0x167012318323e,0x15d011c18323d,0x162012019323d,0x157011819323c,0x15c011c1a323c,0x15e011d1b313c]
  | 29 => #[0x15401161b313b,0x159011a1c313b,0x15d011e1d313b,0x15301171d313a,0x158011b1e313a,0x14e01131e3139,0x15201181f3139,0x157011c203139,0x14d0114203138,0x1520119213138,0x1480111213137,0x146010e213037,0x14d0116223137,0x140010b223036,0x1450110233036,0x140010d243035,0x13c010a253034,0x140010e263034,0x1370107263033,0x13c010b273033,0x1320104273032,0x12d0101283031,0x1330106293031,0x12900fe293030,0x12300f92a2f2f,0x12800fe2b2f2f,0x11e00f62b2f2e,0x12400fb2c2f2e,0x11a00f32c2f2d,0x11f00f92d2f2d,0x11600f12d2f2c,0x11200ee2e2f2b,0x10e00ec2f2f2a,0x10a00ea302f29,0x10100e2302f28,0x10500e5312e28,0xfc00de312e27,0xf800dc322e26,0xef00d4322e25,0xf500da332e25,0xeb00d2332e24,0xe800d0342e23,0xe600ce352e22,0xdc00c6352e21,0xd900c5362e20,0xd000bc362e1f,0xd600c2372d1f,0xcc00b9372d1e,0xc300b1372d1d,0xc100b0382d1c,0xbf00af392d1b,0xb600a7392d1a,0xb400a73a2d19,0xab009e3a2d18,0xa100953a2d17,0xaa009e3b2d17,0xa000953b2d16,0x96008d3b2d15,0x96008b3b2c15,0x96008c3c2c14,0x8c00833c2c13,0x82007a3c2c12,0x83007c3d2c11,0x7900733d2c10]
  | 30 => #[0x6f00693d2c0f,0x72006d3e2c0e,0x6700633e2c0d,0x5d00593e2c0c,0x51004e3e2c0b,0x4500423e2c0a,0x4500423e2b0a,0x4d004b3f2b09,0x4200403f2b08,0x3600343f2b07,0x2800263f2b06,0x1400133f2b05,0x3f2b04,0x3f2b03,0x3f2b02,0x3f2b01,0x3f2b00,0x3f2a00,0x3f2a01,0x3f2a02,0x3f2a03,0x3f2a04,0x1300123f2a05,0x3e2a06,0x3e2a07,0x3e2907,0x2500233e2a08,0x3600343e2a09,0x4300413e290a,0x2800253d290a,0x3a00373d290b,0x4900453d290c,0x5600513d290d,0x51004c3c290e,0x5e00583c290f,0x5a00543b2910,0x6700603b2911,0x73006b3b2912,0x72006a3b2812,0x7000683a2813,0x7c00723a2814,0x7b0071392815,0x87007b392816,0x920085392817,0x87007b382817,0x920085382818,0x9d008e382819,0x930085372819,0x9c008d37271a,0x9e008e37281a,0x9f008f36281b,0xa8009636271c,0x9f008d35271c,0xaa009735271d,0xb400a035271e,0xac009834271e,0xb600a134271f,0xb800a2332720,0xc300ab332721,0xbb00a3322721,0xc500ac322722,0xc800ad312723,0xc600ab312623,0xc900ad302624]
  | 31 => #[0xd300b5302625,0xcc00ae2f2625,0xd600b72f2626,0xd900b92e2627,0xdd00ba2d2628,0xe700c32d2629,0xe000bc2c2629,0xe800c22c252a,0xe100bc2b252a,0xec00c42b252b,0xe500be2a252b,0xef00c62a252c,0xf300c829252d,0xf700ca28252e,0xfb00cc27252f,0xf200c326242f,0xff00ce262530,0x10900d6262531,0x10000cd252431,0xfa00c8242431,0x10500d0242432,0x10900d2232433,0x10300cd222433,0x10d00d4222434,0x10800cf212434,0x11200d7212435,0x10c00d2202435,0x11600d9202436,0x10e00d01f2336,0x11800d81f2337,0x11200d31e2337,0x10c00ce1d2337,0x11700d51d2338,0x11100d01c2338,0x11c00d81c2339,0x11600d31b2339,0x12100da1b233a,0x11800d11a223a,0x11d00d419223b,0x11700cf18223b,0x12200d618223c,0x11c00d117223c,0x11600cd16223c,0x11200c816213c,0x11d00cf16213d,0x11800ca15213d,0x11d00cd14213e,0x11700c813213e,0x10d00be12203e,0x11800c612203f,0x11300c111203f,0x10800b7101f3f,0x10300b1101e3f,0xf700a9101e3e,0xeb00a0101e3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0xe7009d121d3c,0xdb0094121d3b,0xd5008e121c3b,0xdc0094131c3b,0xd0008b131c3a,0xca0087141c39]
  | 32 => #[0xbd007d141c38,0xc50084151c38,0xb10074151b37,0xac0070161b36,0x9c0064161b35,0xa6006d171b35,0x970061171b34,0xa10069181b34,0x91005d181b33,0x8a0056181a33,0x840053191a32,0x720044191a31,0x7e004f1a1a31,0x6b003f1a1a30,0x79004b1b1a30,0x64003b1b1a2f,0x5e00361c1a2e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x1f1929,0x201929,0x201928,0x201828,0x211827,0x221826,0x231825,0x231824,0x241824,0x241823,0x251822,0x251721,0x261721,0x271720,0x27171f,0x28171e,0x29171e,0x29171d,0x29161c,0x2a171c,0x2b171b,0x2b161a,0x2c1619,0x2d1619,0x2d1618,0x2d1617,0x2e1617,0x2f1616,0x2f1615,0x301515,0x301514,0x311514,0x311513,0x321512,0x331511,0x331510,0x341510,0x34150f,0x35150e,0x35150d]
  | 33 => #[0x36140d,0x36140c,0x37140c,0x37140b,0x38140a,0x391409,0x391408,0x3a1408,0x3a1407,0x3b1406,0x3b1405,0x3b1305,0x3c1304,0x3d1303,0x3d1302,0x3e1301,0x3f1300,0x3f1200,0x401300,0xd000d401201,0x380038411202,0x3c003c411203,0x530052421204,0x580056421205,0x5c005a421206,0x6a0067431206,0x6e006a431107,0x73006e431108,0x7d0079441108,0x82007d441109,0x87008044110a,0x95008d45110b,0x99009045110c,0x9e009445110d,0xab009f46110e,0xb000a246110f,0xaf00a046100f,0xb400a3461010,0xb900a6461011,0xc000ac471011,0xc400ae471012,0xc900b1471013,0xce00b3471014,0xcd00b0470f14,0xd300b6471015,0xde00bd481016,0xdd00b8480f16,0xe100ba480f17,0xe600bb480f18,0xeb00bc480f19,0xf000be480f1a,0xf500bf480f1b,0xfa00c2490f1b,0xf800b8480e1c,0x10200ba490e1d,0x10700ba490e1e,0x10c00bb490e1f,0x11000bb490e20,0x11500bb490e21,0x11a00bb490e22,0x11f00bb490e23,0x11800b0480d23,0x12100b0490d24,0x12100b0480d25]
  | 34 => #[0x12600b0480d26,0x12b00b0480d27,0x12800a4480c27,0x13000b0480d28,0x13500b0480d29,0x13100a4480c29,0x12d00a4470c29,0x13200a4470c2a,0x13700a4470c2b,0x13b00a4470c2c,0x14000a4470c2d,0x1370097460b2d,0x13c0097460b2e,0x1410097460b2f,0x13d0097450b2f,0x1420097450b30,0x1460097450b31,0x1430097440b31,0x1470097440b32,0x142008b430a33,0x147008b430a34,0x143008b420a34,0x148008b420a35,0x141007e410936,0x149008b410a36,0x14d008b410a37,0x146007e410937,0x142007e400937,0x147007e400938,0x143007e3f0938,0x143007d3e0939,0x13a00703d083a,0x13600703c083a,0x13b00703c083b,0x13700703b083b,0x12c00623a073c,0x137006f3a083c,0x128006239073c,0x12c006239073d,0x128006238073d,0x124006137073d,0x128006137073e,0x117005336063e,0x112005335063e,0x10e005234063e,0x112005234063f,0x10e005233063f,0x109005132063f,0xf4004331053f,0xef004130053f,0xea00402f053f,0xd600332f043f,0xd000312e043f,0xcb00302d043f,0xc5002e2c043f,0xbe002d2b043f,0xb8002c2b043e,0x96001c2a033e,0x8d001a29033e,0x86001829033d,0x4b000728023d,0x7d001628033d,0x3a000427023d,0x2a000227023c]
  | 35 => #[0x26023c,0x26023b,0x25013b,0x25013a,0x250139,0x240139,0x240039,0x240138,0x240038,0x230038,0x240037,0x230036,0x230035,0x230034,0x230033,0x230032,0x230031,0x230030,0x23002f,0x23002e,0x24002d,0x24002c,0x24002b,0x24002a,0x25002a,0x250029,0x250028,0x260027,0x260026,0x260025,0x270024,0x270023,0x280022,0x280021,0x290020,0x29001f,0x2a001e,0x2a001d,0x2b001c,0x2c001b,0x2d0019,0x37010a,0x380109,0x380108,0x390107,0x3a0107,0x3a0106,0x3a0105,0x3b0105,0x3c0104,0x3c0103,0x3c0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x380038410201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420304,0x610061430305]
  | 36 => #[0x700070440305,0x700070440306,0x7d007d450307,0x890089460308,0x8a0089460309,0x8c0089460409,0x97009447040a,0x9a009447040b,0xa2009e48040b,0xa4009e48040c,0xae00a849040d,0xb100a849040e,0xb800b14a040e,0xbb00b14a040f,0xc100b94b040f,0xc400b94b0410,0xcd00c24c0411,0xcf00c24c0511,0xd800ca4d0512,0xdb00ca4d0513,0xe100d14e0513,0xe300d14e0514,0xe600d14e0515,0xeb00d94f0515,0xee00d94f0516,0xf700e0500616,0xf900e0500617,0x10100e7510618,0x10400e7510619,0x10c00ed52061a,0x11300f453061b,0x11600f453061c,0x11d00fa54061d,0x12000fa54061e,0x12400fa54071e,0x12c010055071f,0x1330106560720,0x1360106560721,0x13c010c570722,0x13f010c570723,0x1480112580823,0x14b0112580824,0x1460112580724,0x1520118590825,0x1550118590826,0x15b011d5a0827,0x15e011d5a0828,0x16201235b0828,0x16501235b0829,0x16a01235b0929,0x16d01235b092a,0x17001285c092a,0x17401285c092b,0x17701285c092c,0x17a012d5d092c,0x17d012d5d092d,0x186012d5d0a2e,0x18601325e092f,0x189012d5d0a2f,0x18f01325e0a30,0x19201325e0a31,0x19801385f0a32,0x19e01385f0b32,0x1a101385f0b33]
  | 37 => #[0x1a501385f0b34,0x1a801385f0b35,0x1ab01385f0b36,0x1ae013d600b36,0x1b1013d600b37,0x1b501385f0c37,0x1bb013d600c38,0x1b801385f0c38,0x1bc01385f0c39,0x1be013d600c39,0x1c501385f0d3a,0x1bf01385f0c3a,0x1c901385f0d3b,0x1cc01385f0d3c,0x1ca01325e0d3c,0x1d001325e0e3c,0x1d401325e0e3d,0x1d1012d5d0e3d,0x1d5012d5d0e3e,0x1d301285c0e3e,0x1d901285c0f3e,0x1d601235b0f3e,0x1da01235b0f3f,0x1d8011d5a0f3f,0x1de011d5a103f,0x1d50118590f3f,0x1db011859103f,0x1d9011258103f,0x1d6010c57103f,0x1d9010656113f,0x1d7010055113f,0x1d000fa54113e,0x1cd00f453113e,0x1d000ed52123e,0x1c800ea51123d,0x1c600ea50123d,0x1c300ea4f123d,0x1c700f44f133d,0x1c200f44f133c,0x1be00ea4f123c,0x1c000f44e133c,0x1b800f44d133b,0x1b500f44c133b,0x1b000f44c133a,0x1b100fe4b143a,0x1a900fe4a1439,0x1a600fd491439,0x1a000fd491438,0x19d00fc481438,0x19800fc481437,0x19400fb471437,0x1920104471536,0x18f0103461536,0x1890102461535,0x1860101451535,0x1800100451534,0x17d00ff441534,0x17700fe441533,0x16e00fc431532,0x1710103431632,0x16d0101421632,0x1670100421631,0x16100fe421630,0x15d00fc411630]
  | 38 => #[0x15700fa41162f,0x14d00f640162e,0x15000fc40172e,0x14a00f940172d,0x14700f340162d,0x14500f63f172d,0x13f00f33f172c,0x13800f13f172b,0x13400ed3e172b,0x12d00ea3e172a,0x12600e73e1729,0x12400e73d1829,0x11d00e43d1828,0x11600e03d1827,0x10f00dc3d1826,0x10a00d73c1826,0x10300d33c1825,0xfc00cf3c1824,0xf500ca3c1823,0xee00c53c1822,0xe900c33b1922,0xe200be3b1921,0xda00b83b1920,0xd300b33b191f,0xcb00ad3b191e,0xbb00a03a191d,0xb3009a3a191c,0xaa00933a191b,0xac00953a1a1b,0xa4008e3a1a1a,0x9b00873a1a19,0x91007f3a1a18,0x8800773a1a17,0x7e006f3a1a16,0x7300653a1a15,0x68005c3a1a14,0x5c00513a1a13,0x5e00533a1b13,0x5100473a1b12,0x6200573b1b12,0x56004c3b1b11,0x4800403b1b10,0x3800313b1b0f,0x23001d3b1b0e,0x3b1b0d,0x3b1b0c,0x3b1b0b,0x3b1c0b,0x3c1c0a,0x3c1c09,0x3c1c08,0x3d1c07,0x3d1c06,0x3d1c05,0x3d1c04,0x3e1c03,0x3e1d03,0x3e1d02,0x3e1d01,0x3f1d01,0x71006e431907,0x80007d441908,0x860082441909,0x94008f45190a]
  | 39 => #[0x99009345190b,0xa600a046190c,0xab00a446190d,0xb100a846190e,0xb800b0471a0e,0xbe00b4471a0f,0xca00bf481a10,0xcf00c3481a11,0xda00cc491a12,0xe500d64a1a13,0xea00d94a1a14,0xf500e24b1a15,0xfa00e54b1a16,0x10000ec4c1b16,0x10500ef4c1b17,0x10f00f74d1b18,0x11500fb4d1b19,0x11900ff4e1b19,0x11e01024e1b1a,0x12801094f1b1b,0x1320110501b1c,0x1370112501b1d,0x141011b511c1e,0x14a0121521c1f,0x1500124521c20,0x1540127531c20,0x1590129531c21,0x15c012c541c21,0x162012e541c22,0x16a0133551c23,0x1700135551c24,0x1730137561c24,0x175013c561d24,0x17d0140571d25,0x1830142571d26,0x1860144581d26,0x18b0145581d27,0x1940149591d28,0x199014a591d29,0x19c014b5a1d29,0x1a4014e5b1d2a,0x1aa014f5b1d2b,0x1ab01555b1e2b,0x1b401575c1e2c,0x1bc01595d1e2d,0x1bf015a5e1e2d,0x1c4015b5e1e2e,0x1cc015c5f1e2f,0x1d1015d5f1e30,0x1d4015d601e30,0x1d60165601f30,0x1de0166611f31,0x1e30166611f32,0x1e60166621f32,0x1eb0167621f33,0x1f30167631f34,0x1fb0168641f35,0x1fd0170642035,0x2050170652036,0x20d0170662037,0x2140171672038,0x21c0171682039,0x21e0179682139,0x226017969213a]
  | 40 => #[0x23301796a213c,0x24e01996b253f,0x24a01916a243f,0x245019869253e,0x23f019869253d,0x23d019868253d,0x23f019f68263d,0x23d019f67263d,0x237019e67263c,0x235019e66263c,0x22f019d66263b,0x22d019d65263b,0x227019c65263a,0x22901a265273a,0x22701a164273a,0x21f01a0632739,0x217019e622738,0x20e019c612737,0x20c019b602737,0x208019e602836,0x1fe01975f2735,0x1ff019b5f2835,0x1fd019a5e2835,0x1f701985e2834,0x1f401975d2834,0x1ee01955d2833,0x1e601915c2832,0x1dd018d5b2831,0x1da018b5a2831,0x1d6018c5a2930,0x1d3018a592930,0x1cd018759292f,0x1c4018258292e,0x1bb017d57292d,0x1b5017a57292c,0x1b2017856292c,0x1a9017255292b,0x1a40171552a2a,0x1a1016e542a2a,0x19a0168542929,0x19b016b542a29,0x1920164532a28,0x188015e522a27,0x182015a522a26,0x17f0157512a26,0x1750150502a25,0x16f014c502a24,0x16501444f2a23,0x16001414f2b22,0x15c013e4e2b22,0x156013a4e2b21,0x14c01314d2b20,0x146012d4d2b1f,0x14201294c2b1f,0x13c01244c2b1e,0x13701204b2b1e,0x131011b4b2b1d,0x12b01174b2b1c,0x120010d4a2b1b,0x11a01084a2b1a,0x1150104492b1a,0x10f00ff492b19,0x1100100492c19,0x10400f6482c18]
  | 41 => #[0xfe00f1482c17,0xf200e6472c16,0xec00e1472c15,0xe000d6462c14,0xd900d0462c13,0xcd00c4452c12,0xc600be452c11,0xb800b2442c10,0xb200ac442c0f,0xa4009e432d0e,0x9d0098432d0d,0x960092432d0c,0x860082422d0b,0x7e007c422d0a,0x5c005b412d07,0x30002f402d04,0xc000b3e2f07,0x2800273e2f08,0x3900373e2f09,0x5300503e2f0b,0x5f005b3e2f0c,0x6900653e2f0d,0x5a00563d2f0d,0x73006f3e2f0e,0x7d00783e2f0f,0x8700813e2f10,0x8700813e3010,0x91008a3e3011,0x9a00923e3012,0xa3009a3e3013,0xab00a23e3014,0xb400aa3e3015,0xbc00b23e3016,0xc500b93e3017,0xcd00c13e3018,0xd400c83f3018,0xdc00cf3f3019,0xe400d63f301a,0xec00dc3f301b,0xf500e43f311c,0x10200ef40301d,0x10300f140311d,0x10a00f740311e,0x11200fd40311f,0x11e0108413120,0x125010e413121,0x12d0114413122,0x139011e423123,0x1400124423124,0x14b012e433125,0x1530133433126,0x1540135433226,0x15f013e443227,0x1660143443228,0x171014c453229,0x178015145322a,0x183015a46322b,0x18a015f46322c,0x18d016247322c,0x194016747322d,0x19f016f48322e,0x1aa017849332f,0x1b1017d493330,0x1b0017b493230]
  | 42 => #[0x1b401804a3330,0x1bb01844a3331,0x1c5018b4b3332,0x1cf01924c3333,0x1d901994d3334,0x1e0019d4d3335,0x1e3019f4e3335,0x1ec01a54f3336,0x1ef01a8503336,0x1f701ae503437,0x1ff01b1513338,0x20101b4513438,0x20401b6523438,0x20b01ba523439,0x20d01bc533439,0x21701c154343a,0x22001c655343b,0x22201c856343b,0x22c01cd57343c,0x23001d258353c,0x23601d558353d,0x23501d158343d,0x23901d659353d,0x23b01d85a353d,0x24401dc5b353e,0x24701de5c353e,0x24901df5d353e,0x24f01e25d353f,0x25201e35e353f,0x25401e45f353f,0x25801ea60363f,0x25a01eb61363f,0x25d01ec62363f,0x25f01ee63363f,0x25801eb63363e,0x25a01ed64363e,0x25c01f064373e,0x25601ee64373d,0x24f01ec64373c,0x24901e964373b,0x24b01eb65373b,0x24501e865373a,0x24201e764373a,0x23c01e4643739,0x23501e1643738,0x23701e4643838,0x22f01de643737,0x23001e1643837,0x22a01de643836,0x22801dc633836,0x22101d9633835,0x21b01d6633834,0x21201d0623833,0x20c01cd623832,0x20301c7613831,0x1fc01c4613830,0x1f301be60382f,0x1ed01ba60382e,0x1e401b45f382d,0x1e501b65f392d,0x1d501a95e382b,0x1d601ab5e392b,0x1c701a05d3929,0x1be01995c3928]
  | 43 => #[0x1ae018e5b3926,0x17d0166573920,0x117010d4e3a15,0xd200ce493a0e,0xb300b0473a0b,0x820081443a07,0x383b0a,0x373b0c,0x363b0d,0x353b0e,0xb0007343b10,0x170010333b12,0x1c0014323b13,0x220018323b14,0x27001b313b15,0x2b001e313b16,0x300022303b17,0x3d0034303b18,0x4200392f3b19,0x5a00502f3b1a,0x48003d2e3b1a,0x5f00532e3b1b,0x7200652e3b1c,0x6400582d3b1c,0x7600692d3b1d,0x8700792d3b1e,0x8c007c2c3b1f,0x9c008c2c3c20,0xaa00992c3c21,0xa800972c3b21,0xb600a32c3b22,0xaf009c2b3c22,0xbc00a82b3c23,0xc700b22b3b24,0xc800b42b3c24,0xd400bf2b3c25,0xd900c22a3c26,0xe500cd2a3c27,0xf000d72a3c28,0xfb00e02a3c29,0x10600ea2a3c2a,0x11000f32a3c2b,0x11b00fc2a3c2c,0x12501042a3c2d,0x12f010d2a3c2e,0x13901152a3c2f,0x143011d2a3c30,0x14c01252a3c31,0x156012d2a3c32,0x16001342a3c33,0x16d01402b3c34,0x17701472b3c35,0x180014e2b3c36,0x18401522c3c36,0x18d01592c3c37,0x19601602c3c38,0x19a01632d3c38,0x1a3016a2d3c39,0x1ac01702d3c3a,0x1af01742e3c3a,0x1b8017a2e3c3b,0x1bc017d2f3c3b,0x1c501832f3c3c,0x1c80186303c3c]
  | 44 => #[0x1cc0189313c3c,0x1d4018f313c3d,0x1d70192323c3d,0x1db0195333c3d,0x1e3019b333c3e,0x1e7019e343c3e,0x1ea01a0353c3e,0x20201b33a3c3f,0x20501b63b3c3f,0x20801b83c3c3f,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x20901bb3f3c3e,0x20c01be403c3e,0x20f01c0413c3e,0x20701bb413c3d,0x20a01bd423c3d,0x20d01c0433c3d,0x20501bb433c3c,0x20801bd443c3c,0x20a01bf453c3c,0x20301bb453c3b,0x20501bd463c3b,0x20101bb473c3a,0x1fc01b8483c39,0x1f701b6493c38,0x1f001b1493c37,0x1f201b44a3c37,0x1eb01af4a3c36,0x1e701ad4b3c35,0x1df01a84b3c34,0x1e201ab4c3c34,0x1db01a64c3c33,0x1d401a14c3c32,0x1cd019c4c3c31,0x1d0019f4d3c31,0x1c9019a4d3c30,0x1c101954d3c2f,0x1ba01904d3c2e,0x1b6018e4e3c2d,0x1af01884e3c2c,0x1a801834e3c2b,0x1a2017e4e3c2a,0x19b01794e3c29,0x19401744e3c28,0x18d016f4e3c27,0x18601694e3c26,0x17f01644e3c25,0x178015f4e3c24,0x17201594e3c23,0x16b01544e3c22,0x161014b4d3c21,0x15a01464d3c20,0x15301404d3c1f,0x14c013a4d3b1e,0x14d013b4d3c1e,0x14601354d3c1d,0x13b012b4c3b1c,0x13501264c3c1b,0x12e01214c3c1a,0x12e01204c3b1a,0x127011a4c3b19,0x11c01104b3b18,0x116010b4b3b17]
  | 45 => #[0x10f01054b3b16,0x10400fb4a3b15,0xfd00f54a3b14,0xf200ea493b13,0xeb00e4493b12,0xe500df493b11,0xd900d3483b10,0xd200cd483b0f,0xbf00bc473b0d,0xb900b6473b0c,0xac00a9463b0b,0x970095453b09,0x383a08,0x363a0b,0x343a0e,0x14d011212373d,0x158011a12373e,0x15d011f13373e,0x168012713373f,0x173013016363f,0x177013417363f,0x17c013818363f,0x176013419363e,0x173013119353e,0x17801351a353e,0x17c01391b353e,0x17201311b353d,0x17601351c353d,0x17a01391d353d,0x17001321d353c,0x17501361e353c,0x17901391f353c,0x16f01321f353b,0x174013620353b,0x171013320343b,0x178013a21353b,0x16e013321353a,0x16c013021343a,0x170013422343a,0x167012d223439,0x16b0131233439,0x166012e243438,0x161012b253437,0x165012f263437,0x15c0127263436,0x160012c273436,0x15b0129283435,0x150011f283334,0x1570126293434,0x15001202a3333,0x15501252b3333,0x14b011d2b3332,0x14201162b3331,0x147011b2c3331,0x14201182d3330,0x13e01152e332f,0x13a01132f332e,0x136011030332d,0x12d010930332c,0x130010b31322c,0x129010631332b,0x12e010b32332b,0x123010232322a,0x1200100333229]
  | 46 => #[0x11c00fd343228,0x11300f6343227,0x11000f4353226,0x10700ec353225,0x10c00f2363225,0x10300ea363224,0x10900f0373224,0x10000e9373223,0xf700e1373222,0xf500df383221,0xf300de383121,0xeb00d6383120,0xf100dc393120,0xe800d539311f,0xe600d43a311e,0xdd00cc3a311d,0xd400c43a311c,0xdb00cb3b311c,0xd200c33b311b,0xc900bb3b311a,0xd100c23c311a,0xc800bb3c3119,0xbf00b33c3118,0xb600ab3c3117,0xbe00b33d3117,0xb500ab3d3116,0xac00a23d3015,0xa2009a3d3014,0x8900843f300f,0x80007b3f300e,0x7700733f300d,0x6d006a3f300c,0x6400613f300b,0x5a00573f300a,0x5900573f2f0a,0x570055402f08,0x4d004c402f07,0x440043402f06,0x3a003a402f05,0x300030402f04,0x260026402f03,0x1b001b402f02,0xf000f402f01,0x402f00,0x3d2e07,0x3d2e08,0x11000f3d2e09,0x2d002a3d2e0a,0x3c2d0a,0x1d001a3c2d0b,0x3500323c2d0c,0x2c00283b2d0d,0x41003c3b2d0e,0x51004b3b2d0f,0x3c00363a2d0f,0x4d00473a2d10,0x5c00563a2d11,0x5a0053392d12,0x680060392d13,0x68005f382d14,0x74006a382c15,0x66005d372c15,0x74006a372c16,0x810075372c17]
  | 47 => #[0x75006a362c17,0x820076362c18,0x8e0081362c19,0x830076352c19,0x8f0081352c1a,0x910082342c1b,0x9d008d342c1c,0x930083332c1c,0x9f008e332c1d,0xab0099332c1e,0xa20090322c1e,0xac0098322b1f,0xa3008f312b1f,0xae009a312b20,0xb1009c302b21,0xbd00a5302b22,0xb4009e2f2b22,0xb800a02e2b23,0xc300aa2e2b24,0xc700ac2d2b25,0xbf00a42c2b25,0xca00ae2c2b26,0xd500b82c2b27,0xce00b12b2b27,0xd700b82b2a28,0xd000b12a2a28,0xdb00ba2a2a29,0xd400b3292a29,0xdf00bd292a2a,0xd800b6282a2a,0xe300bf282a2b,0xdc00b9272a2b,0xe700c2272a2c,0xec00c5262a2d,0xe500bf252a2d,0xee00c525292e,0xf000c8252a2e,0xf500cb242a2f,0xf200c824292f,0xec00c123292f,0xf700ca232930,0xfc00cd222931,0xf500c8212931,0x10000d0212932,0x10500d3202933,0xff00ce1f2933,0x10a00d61f2934,0x10400d11e2934,0x10100cd1e2834,0x10c00d61e2835,0x10600d11d2835,0x10c00d41c2836,0x11100d71b2837,0x11600da1a2838,0x11000d5192838,0x11800d9192739,0x11b00dd192839,0x11600d8182839,0x11e00dd18273a,0x11800d817273a,0x11d00db16273b,0x11800d615273b,0x12300de15273c,0x11e00d914273c]
  | 48 => #[0x11400d013263c,0x12000d813263d,0x11a00d312263d,0x12500dc12263e,0x12000d711263e,0x11a00d210263e,0x11600cd10253e,0x36001d221e27,0xc0002241d25,0x251d23,0x261d22,0x271d21,0x281d20,0x281d1f,0x281c1f,0x2a1c1e,0x2a1c1d,0x2b1c1c,0x2c1c1b,0x2c1c1a,0x2e1c19,0x2e1c18,0x2f1b17,0x301b16,0x311b15,0x321b14,0x321b13,0x331b12,0x341b11,0x341b10,0x351a10,0x351a0f,0x361a0e,0x381a0c,0x381a0b,0x391a0a,0x3a1a08,0x3b1907,0x3c1905,0x640061421707,0x7b0076431709,0x80007b43170a,0x8f008944170b,0x95008e44170c,0x94008d44160c,0x9a009244170d,0xa8009f45170e,0xac00a245160f,0xb200a6451610,0xb700aa451611,0xbd00ae451612,0xc400b5461612,0xc900b8461613,0xcf00bc461614,0xce00ba461514,0xd300be461515,0xd900c2461516,0xde00c5461517,0xe400c9461518,0xe900cc461519,0xef00cf46151a,0xf500d246151b,0xf900d246141c,0xfe00d546141d]
  | 49 => #[0x10400d846141e,0x10a00da46141f,0x10f00dd461420,0x11500df461421,0x11b00e1461422,0x12000e3461423,0x11e00de461323,0x12400e0461324,0x12500df451325,0x12a00e0451326,0x13000e2451327,0x12d00db451227,0x13600e4451328,0x13b00e5451329,0x13400dc441229,0x13a00dd44122a,0x14000de44122b,0x13c00dc43122b,0x14100dd43122c,0x14700de43122d,0x14000d442112d,0x14500d542112e,0x14b00d642112f,0x14700d541112f,0x14d00d5411130,0x15300d6411131,0x14f00d5401131,0x15500d6401132,0x15000d43f1132,0x15200cc3f1033,0x15800cc3f1034,0x15300cb3e1034,0x15900cc3e1035,0x15500ca3d1035,0x15600c13d0f36,0x15600ca3c1036,0x15c00ca3c1037,0x15700c13c0f37,0x15300bf3b0f37,0x15900c03b0f38,0x15500bf3a0f38,0x15a00bf3a0f39,0x15600be390f39,0x15200b3380e3a,0x14e00b2370e3a,0x15400b3370e3b,0x15000b1360e3b,0x15100b1350e3c,0x14d00af340e3c,0x14700a5340d3c,0x14c00a6340d3d,0x14800a4330d3d,0x14400a3320d3d,0x14a00a4320d3e,0x14500a2310d3e,0x13e0097310c3e,0x14100a1300d3e,0x13500942f0c3e,0x13b00952f0c3f,0x13700942e0c3f,0x13200922d0c3f,0x12500852c0b3f,0x12000832b0b3f,0x11b00812a0b3f]
  | 50 => #[0x116007f290b3f,0x111007c280b3f,0x1070071280a3f,0x102006f270a3f,0xfc006c260a3f,0xf5006a260a3e,0xea005f26093e,0xef0067250a3e,0xe4005c25093e,0xdd005924093e,0xd5005624093d,0xcf005323093d,0xc1004723083d,0xb9004423083c,0xb1004022083c,0xa7003c22083b,0x9f003821083b,0x8d002c21073b,0x82002721073a,0x760022210739,0x69001c200739,0x5a0016200738,0x370008200638,0x120001200637,0x200636,0x200635,0x200634,0x200533,0x200532,0x200531,0x200530,0x200430,0x210430,0x21042f,0x21042e,0x21042d,0x21042c,0x22042c,0x22042b,0x22032a,0x230329,0x230328,0x240327,0x240326,0x240226,0x250325,0x250224,0x260223,0x260222,0x270221,0x270220,0x28011f,0x29011e,0x29011d,0x2a011c,0x2a011b,0x2b001a,0x2b011a,0x2c0119,0x2c0018,0x2d0017,0x2e0016,0x2e0015,0xc200c24c0012]
  | 51 => #[0xe000e0500018,0xe700e751001a,0xed00ed52001b,0xf400f453001d,0xfa00fa54011f,0x1000100550020,0x1000100550120,0x1060106560122,0x1060106560123,0x10c010c570124,0x1120112580225,0x1120112580226,0x1120112580227,0x1180118590227,0x1180118590228,0x1180118590229,0x11d011d5a0229,0x124011d5a032a,0x11d011d5a022b,0x125011d5a032b,0x12601235b032c,0x12601235b032d,0x12601235b032e,0x12801285c032e,0x12801285c032f,0x14701285c042f,0x14701285c0430,0x14801285c0431,0x14901285c0432,0x14b012d5d0433,0x14b012d5d0434,0x163012d5d0534,0x164012d5d0535,0x165012d5d0536,0x166012d5d0537,0x178012d5d0637,0x179012d5d0638,0x17701285c0638,0x17901285c0639,0x17b01285c063a,0x18901285c073a,0x18b01285c073b,0x18901235b073b,0x18b01235b073c,0x189011d5a073c,0x198011d5a083d,0x18b011d5a073d,0x196011859083d,0x198011859083e,0x196011258083e,0x1a1011258093e,0x19f010c57093e,0x1a2010c57093f,0x1a0010656093f,0x1aa0106560a3f,0x1a70100550a3f,0x19d010055093f,0x1a500fa540a3f,0x1a200f4530a3f,0x1a000ed520a3f,0x1a900ed520b3f,0x1a600e7510b3f,0x1a400e0500b3f,0x19d00d94f0b3e]
  | 52 => #[0x19b00d14e0b3e,0x1a200d14e0c3e,0x1a000ca4d0c3e,0x19900c24c0c3d,0x19600b94b0c3d,0x19d00b94b0d3d,0x19500b14a0d3c,0x18f00b14a0c3c,0x19200b0490d3c,0x18b00b0480d3b,0x18800b0470d3b,0x18300b0470d3a,0x18600bc460e3a,0x17e00bc450e39,0x17500bb440e38,0x17200bb430e38,0x16d00bb430e37,0x16a00bb420e37,0x16900c6420f36,0x16000c5410f35,0x15700c3400f34,0x15600cd401033,0x14800c13f0f32,0x14c00cb3f1032,0x14800c93e1032,0x14200c83e1031,0x13c00c73e1030,0x13700c53d1030,0x13100c43d102f,0x12a00c83c112e,0x12400c63c112d,0x11f00c33b112d,0x11800c13b112c,0x11200bf3b112b,0x10c00bc3b112a,0xff00b63a1129,0x10300bc3a1229,0xfc00b93a1228,0xf500b63a1227,0xef00b1391227,0xe800ad391226,0xe100a9391225,0xd900a5391224,0xdc00aa391324,0xd500a5391323,0xc30096381222,0xc6009a381322,0xbe0095381321,0xb6008f381320,0xad008a38131f,0xa5008338131e,0x9f008138141d,0x96007a38141c,0x8c007238141b,0x82006a38141a,0x780062381419,0x6d0059381418,0x61004f381417,0x540044381416,0x570047381516,0x49003a381515,0x4d003f391514,0x3d0031391513,0x29001e391512]
  | 53 => #[0x391511,0x391510,0x3a150f,0x3a150e,0x3a160e,0x3a160d,0x3a160c,0x3a160b,0x3b160a,0x3b1609,0x3b1608,0x3c1707,0x3c1606,0x3c1706,0x3d1703,0x390038411d02,0x5a0059421e05,0x720070431e07,0x82007f441e08,0x870084441e09,0x960092451e0a,0x9b0096451e0b,0x9c0097451f0b,0xa900a4461f0c,0xae00a8461f0d,0xbb00b4471f0e,0xc100b8471f0f,0xcd00c3481f10,0xd200c8481f11,0xde00d2491f12,0xe900dc4a1f13,0xe900dd4a2013,0xef00e14a2014,0xfa00ea4b2015,0xff00ee4b2016,0x10400f34c2016,0x10a00f74c2017,0x11401004d2018,0x11901034d2019,0x11e01084e2019,0x123010b4e201a,0x12d01134f201b,0x12e01154f211b,0x138011d50211c,0x13d012050211d,0x147012751211e,0x150012e52211f,0x1560131522120,0x1590135532120,0x15f0138532121,0x163013b542121,0x168013e542122,0x1690140542222,0x1720146552223,0x1780149552224,0x17b014c562224,0x1840152572225,0x18a0154572226,0x18d0157582226,0x1920159582227,0x19b015e592228,0x1a10160592229,0x1a501665a2329,0x1ae016b5b232a]
  | 54 => #[0x1b3016d5b232b,0x1bc01715c232c,0x1c401745d232d,0x1c701765e232d,0x1cd01775e232e,0x1d7017f5f242f,0x1df0182602430,0x1e70185612431,0x1ed0186612432,0x1ef0187622432,0x1f50188622433,0x1fd018a632434,0x1ff0190632534,0x2070192642535,0x205018c642435,0x20f0193652536,0x2170195662537,0x21f0196672538,0x2270197682539,0x229019d682639,0x231019e69263a,0x23e019f6a263c,0x25501ae6b283f,0x25501b46a293f,0x25001b46a293e,0x25001ba692a3e,0x24801b8682a3d,0x24501b8672a3d,0x24001b7672a3c,0x24101bc672b3c,0x23f01bc662b3c,0x23901ba662b3b,0x23701ba652b3b,0x23101b8652b3a,0x22f01b7642b3a,0x22601b5632b39,0x21e01b2622b38,0x22001b6622c38,0x21701b3612c37,0x21501b2602c37,0x20f01b0602c36,0x20601ac5f2c35,0x20301aa5e2c35,0x1fd01a85e2c34,0x1fb01a65d2c34,0x1f501a45d2c33,0x1ec019f5c2c32,0x1ed01a35c2d32,0x1e5019e5b2d31,0x1e2019c5a2d31,0x1dc01995a2d30,0x1d90197592d30,0x1d30193592d2f,0x1ca018e582d2e,0x1c00188572d2d,0x1ba0185572d2c,0x1b70182562d2c,0x1ae017c552d2b,0x1af017e552e2b,0x1a9017a552e2a,0x1a60177542e2a,0x1a00174542e29,0x196016d532e28,0x18d0166522e27]
  | 55 => #[0x1870161522e26,0x183015e512e26,0x1790157502e25,0x1730152502e24,0x169014b4f2e23,0x16401484f2f22,0x16001444e2f22,0x15a013f4e2f21,0x15001374d2f20,0x14901324d2f1f,0x145012e4c2f1f,0x13f01294c2f1e,0x13b01254b2f1e,0x13401204b2f1d,0x12e011b4b2f1c,0x12301124a2f1b,0x11d010d4a2f1a,0x1180108492f1a,0x1120103492f19,0x1120104493019,0x10700fa483018,0x10100f4483017,0xf500e9473016,0xee00e4473015,0xe200d8463014,0xdb00d3463013,0xcf00c7453012,0xc800c1453011,0xba00b4443010,0xb400ae44300f,0xad00a844300e,0xa500a043310e,0x9e009a43310d,0x97009343300c,0x87008442310b,0x80007d42310a,0x5d005c413107,0x310030403104,0x3f3203,0x10000f3e3207,0x2a00293e3208,0x3b00393e3309,0x4900473e330a,0x5500523e320b,0x5500523e330b,0x61005d3e330c,0x6b00673e330d,0x5d00593d330d,0x7600713e330e,0x80007a3e330f,0x8900833e3310,0x93008c3e3311,0x9c00953e3312,0xa5009d3e3313,0xad00a53e3314,0xb600ad3e3315,0xbf00b53e3316,0xc800bd3e3417,0xd000c43e3318,0xd700cc3f3418,0xe000d33f3419,0xe800da3f341a,0xf000e13f341b,0xf800e83f341c]
  | 56 => #[0x10500f440341d,0x10d00fb40341e,0x115010140341f,0x121010c413420,0x1280112413421,0x1300118413422,0x13d0124423523,0x1430128423424,0x144012a423524,0x1500134433525,0x1570139433526,0x1620143443527,0x1690148443528,0x1740151453529,0x17c015745352a,0x186015f46352b,0x18d016446352c,0x191016847352c,0x198016d47352d,0x1a2017548352e,0x1a4017748362e,0x1ae017e49362f,0x1b50183493630,0x1b801864a3630,0x1bf018b4a3631,0x1c901924b3632,0x1d301994c3633,0x1dd01a04d3634,0x1e401a44d3635,0x1e701a74e3635,0x1f101ad4f3636,0x1f401af503636,0x1fa01b3503637,0x20401b9513638,0x20601bc513738,0x20801be523738,0x20f01c2523739,0x21201c4533739,0x21b01ca54373a,0x22501cf55373b,0x22701d156373b,0x23001d657373c,0x23301d858373c,0x23a01db58373d,0x23c01dd59373d,0x23e01de5a373d,0x24901e65b383e,0x24801e35b373e,0x24c01e85c383e,0x24e01e95d383e,0x25b01f160383f,0x25e01f261383f,0x26001f462383f,0x26101f762393f,0x26401f863393f,0x25d01f663393e,0x25f01f764393e,0x25901f564393d,0x25201f264393c,0x24c01ef64393b,0x24e01f165393b,0x24701ee65393a,0x24501ed64393a,0x23f01ea643939]
  | 57 => #[0x24001ed643a39,0x23801e7643938,0x23a01ea643a38,0x23301e6643a37,0x22d01e3643a36,0x22a01e1633a36,0x22401de633a35,0x21d01da633a34,0x21401d5623a33,0x20e01d1623a32,0x20501cb613a31,0x1ff01c8613a30,0x1f601c2603a2f,0x1ef01be603a2e,0x1e601b75f3a2d,0x1d701ad5e3a2b,0x1c801a25d3a29,0x1bf019c5c3b28,0x1b001905b3b26,0x17e0168573b20,0x117010e4e3b15,0xd300ce493b0e,0xb300b0473b0b,0x3d3c03,0x3c3c04,0x3a3c07,0x383c0a,0x373c0c,0x363c0d,0x30002353c0e,0x11000c343c10,0x1d0015333c12,0x230018323c13,0x28001c323c14,0x2d0020313c15,0x310023313c16,0x360026303c17,0x400037303c18,0x45003b2f3c19,0x5c00512f3c1a,0x4a00402e3c1a,0x6100552e3c1b,0x7400672e3c1c,0x66005a2d3c1c,0x78006b2d3c1d,0x89007a2d3c1e,0x8d007e2c3c1f,0xb700a52c3c22,0x20401bb463b3b,0x1ff01b8473b3a,0x1fa01b6483b39,0x1f601b4493b38,0x1ee01af493b37,0x1f101b24a3b37,0x1ea01ad4a3b36,0x1e501ab4b3b35,0x1de01a64b3b34,0x1e101a94c3b34,0x1da01a44c3b33,0x1d3019f4c3b32,0x1cb019a4c3b31,0x1ce019d4d3b31,0x1c701984d3b30,0x1c001934d3b2f]
  | 58 => #[0x1b9018e4d3b2e,0x1b5018c4e3b2d,0x1ae01874e3b2c,0x1a701824e3b2b,0x1a1017d4e3b2a,0x19a01784e3b29,0x19301734e3b28,0x18c016d4e3b27,0x18501684e3b26,0x17e01634e3b25,0x178015e4e3b24,0x17101584e3b23,0x17001574e3a23,0x16a01534e3b22,0x15f01494d3a21,0x15801444d3a20,0x152013e4d3a1f,0x14b01394d3a1e,0x14501344d3a1d,0x13a012a4c3a1c,0x13401254c3a1b,0x12d011f4c3a1a,0x127011a4c3a19,0x11c01104b3a18,0x115010a4b3a17,0x10f01054b3a16,0x10300fa4a3a15,0xfd00f44a3a14,0xf100ea493a13,0xeb00e4493a12,0xe500de493a11,0xd800d3483a10,0xd200cd483a0f,0xbf00bb473a0d,0xb900b6473a0c,0xac00a9463a0b,0x970095453a09,0x3c3903,0x3a3906,0x383908,0x36390b,0x34380e,0x145010812343d,0x151011112343e,0x155011513343e,0x160011d13343f,0x165012114343f,0x16b012616333f,0x170012a17333f,0x174012e18333f,0x172012b18323f,0x16c012719323e,0x170012b1a323e,0x175012f1b323e,0x16b01281b323d,0x16f012c1c323d,0x17301301d323d,0x16a01291d323c,0x16e012d1e323c,0x170012d1f313c,0x16601261f313b,0x16b012a20313b,0x16f012e21313b,0x165012721313a]
  | 59 => #[0x16a012b22313a,0x1600124223139,0x1650128233139,0x1600125243138,0x15b0122253137,0x158011f253037,0x15f0126263137,0x154011d263036,0x1580121273036,0x154011e283035,0x14a0117283034,0x14f011b293034,0x14a01192a3033,0x14f011d2b3033,0x14601162b3032,0x13d010f2b3031,0x14101132c3031,0x13d01112d3030,0x137010c2e2f2f,0x133010a2f2f2e,0x12f0107302f2d,0x1260100302f2c,0x12b0105312f2c,0x12200fe312f2b,0x1280103322f2b,0x11f00fc322f2a,0x11b00fa332f29,0x11800f8342f28,0x11600f6342e28,0x10d00ee342e27,0x10a00ed352e26,0x10100e5352e25,0x10700eb362e25,0xfe00e4362e24,0x10400e9372e24,0xfb00e2372e23,0xf200db372e22,0xf000d9382e21,0xe700d2382e20,0xed00d8392e20,0xe500d0392e1f,0xe300cf392d1f,0xe100ce3a2d1e,0xd900c63a2d1d,0xd000bf3a2d1c,0xd700c63b2d1c,0xce00be3b2d1b,0xc500b63b2d1a,0xcd00be3c2d1a,0xc400b63c2d19,0xbb00ae3c2d18,0xb200a73c2d17,0xbb00af3d2d17,0xb200a73d2d16,0xa9009f3d2d15,0xa8009e3d2c15,0x9f00963d2c14,0xa000973e2c13,0x97008f3e2c12,0x8e00873e2c11,0x85007e3e2c10,0x8700813f2c0f,0x7e00793f2c0e,0x7500703f2c0d]
  | 60 => #[0x6c00683f2c0c,0x62005f3f2c0b,0x5800553f2c0a,0x5700553f2b0a,0x550053402b08,0x4c004b402b07,0x430042402b06,0x3a0039402b05,0x30002f402b04,0x250025402b03,0x1b001a402b02,0xf000f402b01,0x402b00,0x3e2a04,0x3e2a05,0x3d2907,0x3d2a08,0x400033d2a09,0x3c290a,0x1600133c290b,0x31002d3c290c,0x2600223b290d,0x3c00373b290e,0x4c00473b290f,0x3600303a290f,0x4800423a2910,0x5800513a2911,0x55004e392912,0x54004c392812,0x62005a392813,0x610058382814,0x6f0064382815,0x600056372815,0x6f0063372816,0x7b006f372817,0x6f0063362817,0x7c006f362818,0x88007a362819,0x7d006f352819,0x88007935271a,0x89007b35281a,0x8b007b34281b,0x95008434271c,0x8b007a33271c,0x97008533271d,0xa3008f33271e,0x99008632271e,0xa5009032271f,0x9b008731271f,0xa70091312720,0xaa0093302721,0xb5009d302722,0xad00942f2722,0xb000962e2723,0xae00942e2623,0xb9009e2e2624,0xbc009f2d2625,0xb400982c2625,0xc000a12c2626,0xcb00ab2c2627,0xc300a42b2627,0xce00ad2b2628,0xc700a62a2628,0xd200af2a2629]
  | 61 => #[0xcb00a8292629,0xd300ae29252a,0xcc00a728252a,0xd700b128252b,0xd000aa27252b,0xdb00b327252c,0xdf00b526252d,0xd800af25252d,0xe300b825252e,0xe800ba24252f,0xde00b123242f,0xec00bd232530,0xf100c0222531,0xee00bc222431,0xe700b6212431,0xf200bf212432,0xf700c1202433,0xf000bc1f2433,0xfb00c41f2434,0xf500be1e2434,0x10000c71e2435,0xfa00c11d2435,0xff00c41c2436,0xfc00c01c2336,0x10000c31b2337,0x10500c61a2338,0xff00c0192338,0x10b00c9192339,0x10500c3182339,0x11000cb18233a,0x10600c217223a,0x10b00c516223b,0x10500bf15223b,0x11100c815223c,0x10b00c214223c,0x10000b813213c,0x10c00c013213d,0x10600bb12213d,0x11100c312213e,0x10c00be11213e,0x10500b910213e,0x10100b410203e,0x10d00bc10203f,0x221827,0x241825,0x251823,0x261822,0x271721,0x281720,0x28171f,0x2a171e,0x2a171d,0x2a161c,0x2b171c,0x2c171b,0x2c161a,0x2e1619,0x2e1618,0x2f1617,0x301616,0x301615,0x311515,0x321514,0x321513]
  | 62 => #[0x331512,0x341511,0x351510,0x35150f,0x36150e,0x36150d,0x38140c,0x38140b,0x39140a,0x3b1407,0x3c1405,0x3c1305,0x410040411204,0x61005e421107,0x780072431109,0x7d007643110a,0x8c008444110b,0x91008844110c,0x96008c44110d,0xa3009745110e,0xa8009b45110f,0xa7009945100f,0xac009c451010,0xb1009f451011,0xb700a2451012,0xbe00a9461012,0xc300ab461013,0xc800ae461014,0xc600ab460f14,0xcd00b1461015,0xd200b3461016,0xd000af460f16,0xd600b1460f17,0xdb00b3460f18,0xe000b5460f19,0xe500b7460f1a,0xea00b8460f1b,0xed00b3460e1c,0xf200b4460e1d,0xf700b5460e1e,0xfd00b6460e1f,0x10200b7460e20,0x10700b7460e21,0x10c00b8460e22,0x11100b8460e23,0x10e00ae460d23,0x11300ae460d24,0x11400ae450d25,0x11900ae450d26,0x11e00ae450d27,0x11a00a3450c27,0x12300ae450d28,0x12800af450d29,0x12000a3440c29,0x12500a3440c2a,0x12a00a3440c2b,0x12600a2430c2b,0x12b00a3430c2c,0x13000a3430c2d,0x1270097420b2d,0x12c0097420b2e,0x1310097420b2f,0x12d0096410b2f,0x1320096410b30]
  | 63 => #[0x1370097410b31,0x1330096400b31,0x1380096400b32,0x13300963f0b32,0x132008a3f0a33,0x137008a3f0a34,0x13300893e0a34,0x138008a3e0a35,0x13300893d0a35,0x131007d3d0936,0x13400893c0a36,0x13900893c0a37,0x131007c3c0937,0x12d007c3b0937,0x132007c3b0938,0x12d007b3a0938,0x132007c3a0939,0x12e007b390939,0x125006e38083a,0x120006d37083a,0x125006d37083b,0x121006d36083b,0x116005f35073c,0x121006c35083c,0x111005f34073c,0x116005f34073d,0x112005e33073d,0x10d005d32073d,0x112005d32073e,0x10d005c31073e,0xff004f31063e,0xfa004e30063e,0xf5004d2f063e,0xfa004e2f063f,0xf5004c2e063f,0xf0004b2d063f,0xd9003c2c053f,0xd4003a2b053f,0xcd00382a053f,0xb8002b2a043f,0xb1002929043f,0xaa002728043f,0xa2002427043f,0x9a002226043f,0x93002026043e,0x71001226033e,0x65000f25033e,0x58000c24033e,0x4c000924033d,0x24023d,0x39000523033d,0x23023d,0x23023c,0x22023c,0x22023b,0x21023b,0x21013b,0x21013a,0x210139,0x200139,0x200039,0x200138,0x200038,0x200037]
  | 64 => #[0x200036,0x200035,0x200034,0x200033,0x200032,0x200031,0x200030,0x210030,0x21002f,0x21002e,0x21002d,0x21002c,0x22002c,0x22002b,0x22002a,0x230029,0x230028,0x240027,0x240026,0x250025,0x250024,0x260023,0x260022,0x270021,0x270020,0x28001f,0x29001e,0x29001d,0x2a001c,0x2a001b,0x2c0019,0xd200c24c0512,0xf100d94f0616,0xfc00e0500618,0x10700e751061a,0x10f00ed52061b,0x11900f453061d,0x12800fa54071f,0x12f0100550720,0x1390106560722,0x13c0106560723,0x144010c570823,0x147010c570824,0x142010c570724,0x14e0112580825,0x1510112580826,0x1540112580827,0x1580118590827,0x15b0118590828,0x15e0118590829,0x167011d5a0929,0x16a011d5a092a,0x16d011d5a092b,0x17401235b092c,0x17701235b092d,0x18001235b0a2e,0x18301285c0a2e,0x18001285c092f,0x18601285c0a2f,0x18901285c0a30,0x18d01285c0a31,0x19001285c0a32,0x19601285c0b32,0x19c012d5d0b33]
  | 65 => #[0x19f012d5d0b34,0x1a3012d5d0b35,0x1a6012d5d0b36,0x1a9012d5d0b37,0x1b0012d5d0c37,0x1b3012d5d0c38,0x1b101285c0c38,0x1b401285c0c39,0x1be01285c0d3a,0x1b801285c0c3a,0x1c201285c0d3b,0x1bf01235b0d3b,0x1c301235b0d3c,0x1c6011d5a0e3c,0x1ca011d5a0e3d,0x1c80118590e3d,0x1cc0118590e3e,0x1c90112580e3e,0x1cf0112580f3e,0x1cd010c570f3e,0x1d1010c570f3f,0x1ce0106560f3f,0x1d4010656103f,0x1d1010055103f,0x1cc0100550f3f,0x1cf00fa54103f,0x1cc00f453103f,0x1ca00ed52103f,0x1cf00ed52113f,0x1cd00e751113f,0x1ca00e050113f,0x1c300df4f113e,0x1c000df4e113e,0x1c500ea4e123e,0x1c200ea4d123e,0x1bb00e94c123d,0x1b800e94b123d,0x1bc00f44b133d,0x1b400f44a133c,0x1b000e94a123c,0x1b100f449133c,0x1a900f348133b,0x1a600f347133b,0x1a100f347133a,0x1a200fc46143a,0x19900fb451439,0x19000f9441438,0x18d00f8431438,0x18700f8431437,0x18400f7421437,0x18200fe421536,0x17800fc411535,0x16f00f9401534,0x16900f8401533,0x16500f63f1533,0x15f00f43f1532,0x16200fb3f1632,0x15e00f83e1632,0x15700f63e1631,0x15100f43e1630,0x14c00f13d1630,0x14600ef3d162f,0x13b00e93c162e,0x13e00ef3c172e]
  | 66 => #[0x13700ec3c172d,0x13400e63c162d,0x13200e83b172d,0x12b00e53b172c,0x12500e23b172b,0x11e00de3b172a,0x11100d63a1729,0x11400da3a1829,0x10d00d63a1828,0x10600d23a1827,0x10000cd391827,0xf800c8391826,0xf100c3391825,0xe900be391824,0xe200b9391823,0xd300ad381822,0xd500b1381922,0xcd00ab381921,0xc500a5381920,0xbc009e38191f,0xb4009738191e,0xab009038191d,0xa1008938191c,0x98008138191b,0x9a0084381a1b,0x90007c381a1a,0x860073381a19,0x7b006a381a18,0x700060381a17,0x640055381a16,0x560049381a15,0x59004d391a14,0x4b0040391a13,0x4d0042391b13,0x3c0033391b12,0x26001e391b11,0x391b10,0xf00093a1b0f,0x3a1b0e,0x3a1b0d,0x3a1b0c,0x3a1b0b,0x3b1c0a,0x3b1c09,0x3b1c08,0x3c1c07,0x3c1c06,0x3d1c03,0x3d1d03]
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
  k < 4273 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 17, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4273) : validPacked i := by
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
  have hh := validCert_4256 ⟨i-4256,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,73,256,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x1900180017001600160015001400140013001200110010000f000e000e000d,0x27002600250025002400230022002100200020001f001e001d001c001b001a,0x3500340033003200310030002f002f002e002d002c002b002a002900290028,0x4200410040003f003e003d003d003c003b003a003900380037003700370036,0x4c004b004a004a004900490048004700470046004600460045004400430043,0x56005500550055005400530052005100500050004f004f004e004d004c004c,0x5c005c005b005b005b005a005a005a00590059005800580058005700570057,0x600060005f005f005f005f005f005f005f005e005e005e005e005d005c005c,0x63006300620061006100600060006000600060006000600060006000600060,0x68006800670066006600660065006500650064006400630063006300630063,0x6f006f006f006e006e006e006d006c006c006c006b006a006a006a00690068,0x76007600760075007500740074007300730073007200710071007000700070,0x8200810080007f007e007d007c007b007a0079007900780078007800770077,0x8e008d008c008b008a008a0089008800870086008600850085008400830082,0x9b009a0099009800980097009700960095009400930092009100900090008f,0xa600a500a400a400a300a200a200a100a000a0009f009e009e009d009d009c,0xb400b300b200b100b100b000af00ae00ad00ac00ab00aa00a900a900a800a7,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b800b800b700b600b600b5,0xca00c900c800c700c700c600c500c500c400c300c300c200c100c000c000bf,0xd500d400d300d300d200d100d100d000d000cf00ce00ce00cd00cc00cc00cb,0xe000df00df00de00de00dd00dd00dc00db00db00da00d900d800d700d600d5,0xea00e900e800e800e700e700e600e600e500e500e400e400e300e200e100e1,0xf500f500f400f400f400f300f300f200f100f000ef00ee00ed00ec00eb00eb,0xff00ff00fe00fe00fd00fd00fc00fb00fb00fa00f900f900f800f700f700f6,0x10a010801090108010701060106010501040104010301030102010101010100,0x1110111011101100110010f010e010e010e010d010d010d010c010b010a010a,0x117011601160116011601150115011501150114011401140113011301120112,0x11a011a011a011a011901190118011801180118011801180117011701170117,0x11f011f011e011e011e011e011d011d011d011d011c011c011c011c011b011a,0x12701270127012601250125012401240123012301220121012101200120011f,0x130012f012f012e012d012d012d012c012c012b012b012a012a012901280128,0x13b013a01390138013801370137013601350135013501340133013301320131,0x1450144014301420142014101410140013f013f013e013e013d013c013c013b,0x1540153015201510150014f014f014e014d014c014b014a0149014801470146,0x16101610160015f015e015d015c015b015a0159015901580157015601560155,0x16f016f016e016d016c016a016b016a01690168016701660165016401630162,0x17c017b017b017a017a01790178017801770176017501740173017201710170,0x18901880187018601850184018401830182018101800180017f017e017e017d,0x1940193019201910190018f018f018e018e018d018c018c018b018a018a0189,0x19f019e019e019d019d019c019c019b019b019a019a01990198019701960195,0x1a701a701a601a601a601a501a501a401a401a301a301a201a101a001a001a0,0x1ae01ae01ad01ad01ad01ac01ac01ac01ab01ab01ab01aa01aa01a901a801a8,0x1b601b501b501b501b401b301b301b301b201b101b101b101b001b001af01ae,0x1bc01bb01bb01ba01ba01ba01b901b901b901b801b801b801b801b701b701b6,0x1c201c201c101c101c101c001c001c001bf01bf01be01be01be01bd01bd01bd,0x1c901c901c801c801c801c701c701c601c501c501c401c401c401c301c301c2,0x1d201d101d101d101d001cf01ce01ce01ce01ce01cd01cc01cb01cb01cb01ca,0x1d801d701d701d701d601d601d601d501d501d501d401d401d401d301d201d2,0x1e101e101e001df01de01de01dd01dc01dc01db01db01db01da01da01da01d9,0x1e901e901e801e801e701e701e601e601e501e501e401e401e301e301e201e2,0x1f301f201f101f101f001ef01ef01ee01ee01ed01ed01ec01eb01eb01eb01ea,0x1fe01fe01fd01fd01fc01fb01fb01fa01f901f901f801f701f601f501f501f4,0x20a0209020902080207020702060205020402030203020202010200020001ff,0x216016a016a01690215021402130212021102100210020f020e020d020c020b,0x220021f021f021e021d021d021c021b021a0219017002180217016e016e016c,0x22c022b022b022a022902280228022702270226022502240223022202220221,0x23902380237023602350234023402330232023102310230022f022e022e022d,0x248024702460245024402440243024202410240023f023e023d023c023b023a,0x2530252025102510250024f024f024e024e024d024c024b024a024902490248,0x25d025c025c025c025b025b025a025a02590258025802570256025502550254,0x26602660266026502630264026302620261026102610260025f025e025e025e,0x26b026b026b026b026b026a026a026902690269026802680268026702670266,0x270026f026f026f026f026f026e026e026e026e026d026d026d026c026b026c,0x274027402730272027202720271027102710271027102700270027002700270,0x27c027b027a027a027a02790278027802770277027702760275027502740274,0x28802870287028602850284028302830282028102810280027f027e027d027d,0x2930292029202910290028f028f028e028d028c028b028b028a028a02890288,0x29f029e029e029d029d029c029b029a02990298029702960295029502940294,0x2ab02aa02a902a802a702a702a602a602a502a402a302a302a202a102a0029f,0x2b702b602b502b402b302b202b202b102b002b002b002af02ae02ad02ac02ab,0x2bf02be02be02bd02bc02bc02bb02ba02ba00cb00cb00cc00cd02b902b902b8,0x2cb02ca02ca02c902c802c802c702c602c502c502c402c402c302c202c102c0,0x2d202d102d102d002cf02ce02ce02cd02cd00ba00b900b900b800b802cc02cc,0x2de02dd02dd02dc02db02da02da02d902d902d802d702d702d602d502d402d3,0x2eb02ea02e902e802e702e702e602e502e402e302e202e102e002e002df02df,0x2f702f602f502f502f402f302f302f202f202f102f002ef02ee02ee02ed02ec,0x3030302030103010300030002ff02fe02fd02fc02fb02fa02f902f902f802f8,0x3110310030f030e030d030c030c030b030b030a030903080307030603050304,0x31e031e031d031c031b031a0319031803180317031603150314031403130312,0x32603260326032503250324032303220322032203210320031f031f031f031e,0x32b032b032b032b032a032a032a032a03290329032803280328032703270327,0x32c032c032c032c032c032c032c032c032c032c032c032d032d032c032b032b,0x333033203310331033103300330032f032f032f032f032f032f032f032e032c,0x33a033903390339033803380337033703360335033503350334033403330333,0x343034303430342034103400340033f033e033e033d033c033c033c033b033a,0x34f034e034d034c034b034a034a034903490348034703460346034503440344,0x35b035a03590358035803570356035503550354035403530352035103510350,0x3690368036803670366036503640363036203610360035f035e035d035c035c,0x378037703760375037403740373037203710370036f036e036d036c036b036a,0x3860385038503840383038203810380037f037f037e037d037c037b037a0379,0x38d038c038c0004038b00020002000100000000038a03890389038803870387,0x39a039903990398039703960395039403930393039203910390038f038e0007,0x3a603a503a503a403a403a303a203a203a103a0039f039e039d039d039c039b,0x3b203b103b003af03ae03ae03ad03ad03ac03ab03ab03aa03aa03a903a803a7,0x3bd03bc03bc03bc03bb03ba03b903b803b703b603b503b403b403b303b303b2,0x3c703c703c603c603c603c503c403c303c303c203c103c103c003bf03be03be,0x3d203d103d103d003d003cf03ce03cd03cc03cb03ca03ca03ca03c903c803c8,0x3d903d803d703d703d703d703d603d603d503d503d403d303d303d303d203d2,0x3e303e303e303e203e103e103e003df03de03dd03dc03dc03db03db03da03da,0x3e903e903e803e803e803e703e703e603e603e603e503e503e503e503e403e4,0x3f103f103f003ef03ef03ef03ed03ee03ee03ed03ec03eb03ea03ea03ea03e9,0x3f803f803f803f703f703f603f503f503f403f403f303f303f203f203f103f1,0x3ff03ff03ff03fe03fe03fe03fe03fd03fd03fc03fb03fb03fa03fa03fa03f9,0x407040704070406040504050404040304030402040204010401040104000400,0x41004110410040f040e040e040d040d040c040b040a040a0409040904080408,0x41b041a041a0419041804180417041704160415041504140414041304130412,0x4270426042504240423042304220421042104200420041f041e041d041c041b,0x434043304330432043104300430042f042e042d042c042b042a042904290428,0x44204410440043f043e043e043d043c043b043a043a04390438043704360435,0x44f044e044d044c044b044a044a044904480447044704460445044404430443,0x45e045d045c045b045a04590458045704560455045504540453045204510450,0x46904680467046604660465046504640463046204620461046104600460045f,0x474047304730472047104700470046f046f046e046d046d046c046b046a046a,0x47f047f047e047e047e047d047c047b047b047a047a04790478047704760475,0x488048804870486048504840484048404840483048204810481048004800480,0x490048f048f048f048f048e048d048d048d048b048b048c048b048a04890489,0x497049704960495049504950495049404940494049304920492049104910490,0x49e049e049e049d049d049d049c049b049b049a049a04990499049904980497,0x4a404a404a304a304a204a204a204a104a104a104a004a004a004a0049f049f,0x4ad04ac04ac04ab04ab04ab04aa04a904a804a704a604a504a504a504a404a4,0x4b704b604b504b404b304b304b204b204b104b004b004af04af04af04ae04ad,0x4c204c204c104c004bf04be04bd04bc04bc04bb04ba04ba04b904b904b804b7,0x4cd04cc04cb04cb04ca04c904c804c704c704c604c504c504c404c404c304c3,0x4d904d804d804d704d704d604d504d404d304d204d204d104d004cf04ce04ce,0x4e404e304e204e104e004e004df04df04de04dd04dd04dc04db04db04da04da,0x4f104f004f004ef04ee04ed04ec04eb04ea04ea04e904e804e704e604e604e5,0x4fd04fc04fb04fa04fa04f904f804f704f604f504f404f304f204f1]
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

def localPhase1 : Phase := ⟨293,73,320,64⟩
def refs1 : Array ℕ := #[0x50a050905080508050705060506050505040503050205010500050004ff04fe,0x5180517051605150515051405130513051205110510050f050e050d050c050b,0x525052405230523052205210520051f051e051e051d051c051b051a051a0519,0x53205310530052f052e052d052d052d052c052b052a05290528052705270526,0x540053f053e053d053c053b053b053a05390538053705360535053505340533,0x54b0549054a0549054805470546054505450544054405440543054205410541,0x69055305530553006b055205510550054f054f054e054e054d054c054b054b,0x558055805570557055705560556055605550555006700670067055405540554,0x55b055b055b055b055b055b055b055b055b0559055a05590559055805580558,0x55f055e055d055c055c055c055c055c055c055c055c055c055c055c055b055b,0x5640564056305620562056205610561056105600560055f055f055f055e055f,0x56c056c056b056a056a056a0569056805680568056705660566056605650564,0x574057405730572057205710571057005700570056f056e056e056d056d056d,0x580057f057e057d057c057b057a057905780577057705760576057605750575,0x58b058a05890588058705870586058505840583058305820582058105810580,0x5980597059605950595059405940593059205910590058f058e058d058d058c,0x5a305a205a105a105a0059f059f059e059d059d059c059b059b059a059a0599,0x5b105b005af05ae05ae05ad05ac05ab05aa05a905a805a705a605a605a505a4,0x5bd05bc05bb05bb05ba05b905b905b805b705b605b605b605b505b405b305b2,0x5c805c705c705c605c605c505c405c405c305c205c105c005bf05be05be05bd,0x5d405d305d205d205d105d005cf05ce05ce05cd05cc05cc05cb05ca05ca05c9,0x5df05de05dd05dc05dc05db05db05da05d905d905d805d705d605d505d505d4,0x5e805e705e605e605e505e505e405e405e305e305e205e205e105e005e005e0,0x5f205f205f105f105f105f005f005ef05ee05ed05ec05ec05eb05ea05e905e9,0x5fc05fc05fb05fb05fa05fa05f905f805f805f705f605f605f505f405f405f3,0x6050604060406040603060306030602060106010600060005ff05fe05fe05fd,0x60d060d060d060c060c060b060a060a060a0608060906080607060606050605,0x61206110611061106110610061006100610060f060f060f060e060e060e060e,0x616061606160616061506150614061406140614061406140612061206130612,0x61c061b061a061a061a061a0619061906190619061806180618061806170616,0x6230623062306220621062106200620061f061f061f061e061e061e061d061c,0x62b062b062b062a062906290629062806280627062706260626062506240624,0x63706360635063406340633063206310630062f062f062e062d062d062d062c,0x6400640063f063e063e063d063d063c063b063b063a063a0639063806380637,0x64f064e064d064c064b064a064a064906480647064606450644064306420641,0x65d065c065b065a065906580657065606550654065406530652065106510650,0x66a066a066906680667066606660666066506640663066206610660065f065e,0x6770676067606750675067406730673067206710670066f066e066d066c066b,0x6840683068206810680067f067f067e067d067c067b067b067a067906790678,0x194068b019101910190068a068a068906890688068706870686068506850684,0x19f019e019e019d019d019c019c019b019b019a019a01990198019701970195,0x1a701a701a601a601a601a501a501a401a401a301a301a201a101a001a001a0,0x1ae01ae01ad01ad01ad01ac01ac01ac01ab01ab01ab01aa01aa01a901a801a8,0x1b601b501b501b501b401b301b301b301b201b101b101b101b001b001af01ae,0x1bc01bb01bb01ba01ba01ba01b901b901b901b801b801b801b801b701b701b6,0x1c201c201c101c101c101c001c001c001bf01bf01be01be01be01bd01bd01bd,0x1c901c901c801c801c801c701c701c601c501c501c401c401c401c301c301c2,0x1d2068c01d101d101d001cf01ce01ce01ce01ce01cd01cc01cb01cb01cb01ca,0x693069206920692069106910691069006900690068f01d401d4068e068d01d2,0x69c069c069b069a069906990698069706970696069606960695069506950694,0x6a406a406a306a306a206a206a106a106a006a0069f069f069e069e069d069d,0x6ae06ae06ad06ad06ac06ab06ab06aa06aa06a906a806a706a606a606a606a5,0x6b806b806b706b706b606b506b506b406b306b306b206b206b106b006b006af,0x6c506c406c306c206c106c106c006bf06be06bd06bd06bc06bb06ba06ba06b9,0x6d306d206d206d106d006cf06ce06cd06cc06cb06cb06ca06c906c806c706c6,0x6e106e006df06de06dd06dd06dc06db06da06d906d806d706d606d506d506d4,0x6ed06ec06ec06eb06ea06e906e906e806e806e706e606e506e406e306e306e2,0x6fa06f906f906f806f706f606f506f406f306f206f206f106f006ef06ef06ee,0x709070807070706070507050704070307020701070006ff06fe06fd06fc06fb,0x714071307120712071107100710070f070f070e070d070c070b070a070a0709,0x71f071e071d071d071c071c071b071b071a0719071907180717071607160715,0x727072707270726072507250725072407230723072307220721072007200720,0x72e072e072e072e072e072d072d072c072c072c072b072a072a072907280727,0x733073207320732073207320731073007300731073007300730072f072e072f,0x738073807370736073607350734073407340734073407330733073307330733,0x740073f073e073e073e073d073c073c073b073b073b073a0739073907380738,0x74c074b074a0749074807470746074607450744074407430742074107410741,0x756075507550754075307520752075107500750074f074f074e074e074d074c,0x76107600760075f075f075e075e075d075c075b075a07590758075807570757,0x76c076b076b076a076907690768076807670766076507650764076307620761,0x77707760776077507740773077307720771077107710770076f076e076d076c,0x78307820782078107800780077f077e077e077d077d077c077b077a07790778,0x78f078e078e078d078c078c078b078a07890789078807880787078607850784,0x79a079907980797079607950795079407940793079207920791079107900790,0x7a707a607a507a407a307a207a207a107a107a0079f079f079e079d079c079b,0x7b507b407b307b207b107b007af07ae07ad07ac07ab07aa07a907a907a807a8,0x7c207c107c007c007bf07be07bd07bc07bc07bb07ba07b907b807b807b707b6,0x7cd07cd07cc07cc07cb07cb07ca07c907c807c707c607c507c407c407c307c3,0x7d907d807d807d707d607d507d507d407d407d307d207d107d007cf07ce07ce,0x7e507e507e407e307e207e207e107e007e007df07de07dd07dc07dc07db07da,0x7ed07ed07ed07ec07ec07eb07ea07e907e907e907e807e707e607e607e607e5,0x7f207f207f207f207f107f107f107f107f007f007ef07ef07ef07ee07ee07ee,0x7f407f407f307f307f307f307f307f307f307f307f307f307f307f307f207f2,0x7f907f807f807f807f807f707f607f507f507f507f507f507f507f507f507f4,0x80007ff07ff07ff07fe07fe07fe07fe07fd07fc07fb07fb07fa07fa07f907f9,0x809080908080807080608050805080408030803080308020802080208010800,0x815081408140813081208110810080f080f080e080d080c080c080b080a080a,0x8210820081f081e081e081d081d081c081c081b081a08190818081708170816,0x82e082d082d082c082b082a0829082808270826082608250824082308220822,0x83d083c083b083a08390839083808370836083508340833083208310830082f,0x84c084b084a08490848084708460845084408440843084208410840083f083e,0x8570856085608550854085308530852085008510850084f084f084e084d084d,0x865086408630862086108600860085f085e085e085d085c085b085a08590858,0x8720871087108700870086f086e086d086c086b086a08690868086808670866,0x87e087d087c087b087a087a0879087908780877087708760876087508740873,0x889088808880888088708860885088408830882088108800880087f087f087e,0x893089308920892089208910890088f088f088e088d088d088c088b088a088a,0x89e089d089d089c089c089b089a089908980897089608960896089508940894,0x8a608a508a308a408a408a308a208a208a108a108a0089f089f089f089e089e,0x8ae08ae08ae08ad08ac08ac08ab08ab08aa08aa08a908a908a808a808a708a7,0x8b508b508b408b408b408b308b208b108b108b108b008b008b008b008af08af,0x8bd08bc08bb08ba08ba08ba08b908b908b908b908b808b708b608b608b608b5,0x8c308c308c308c208c208c208c108c108c008c008bf08bf08be08be08bc08bd,0x8cc08cc08cc08cb08cb08cb08cb08ca08ca08c908c808c708c508c608c508c4,0x8d308d308d308d208d108d108d108d008d008cf08cf08ce08ce08ce08cd08cd,0x8dc08dc08dc08db08da08da08d908d908d808d708d608d608d508d508d408d4,0x8e608e508e508e408e308e308e208e208e108e008e008df08df08de08de08dd,0x427042604250424042304230422042104210420042008e8041d041d08e708e6,0x8ec08eb043308ea08e904300430042f042e042d042c042b042a042904290428,0x8fb08fa08f908f808f708f708f608f508f408f308f208f108f008ef08ee08ed,0x90a0909090809070906090509040903090209010901090008ff08fe08fd08fc,0x91a0919091809170916091509140913091209110910090f090e090d090c090b,0x9250924092409230923092209210920091f091e091e091d091d091c091c091b,0x93209310930092f092e092d092d092c092c092b092a09290928092709260926,0x93c093c093b093b093b093a0939093809380937093709360935093409340933,0x9450945094409430942094109410941094109400940093f093f093e093d093d,0x94d094c094c094c094c094a094b094a094a0948094809490948094709460946,0x954095409530952095209520952095109510951095009500950094f094e094d,0x95b095b095b095a095a095a0959095809580957095709560956095609550954,0x961096109600960095f095f095f095e095e095e095d095d095d095d095c095c,0x96a096909690968096809680967096609650964096309620962096209610961,0x97409730972097109700970096f096f096e096d096d096c096c096c096b096a,0x97f097f097e097d097c097b097a097909790978097709770976097609750974,0x98c098b098a098a098909880987098609860985098409830982098109800980,0x99709960996099509950994099309920991099109910990098f098e098d098d,0x9a209a109a109a0099f099f099e099e099d099c099b099a0999099909980998,0x9b009af09ae09ad09ac09ab09ab09aa09a909a909a809a709a609a509a409a3,0x4fe04fe09bb09ba09b909b809b709b609b509b409b409b309b209b209b109b0]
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

def localPhase2 : Phase := ⟨366,73,256,64⟩
def refs2 : Array ℕ := #[0xd09be09bd000a09bc00080007038d000500040004038b0002000200010000,0x9ca09c909c909c809c809c709c609c609c509c409c309c209c109c009c009bf,0x9d609d609d509d509d409d309d309d209d109d009cf001f09ce09cd09cc09cb,0x9e409e409e309e209e109e009df09de09dd09dc09dc09db09da09d909d809d7,0x9ef09ef09ee09ee09ed09ec09ec09eb09eb09ea09e909e809e709e709e609e5,0x9fa09f909f809f809f709f709f709f609f609f509f409f409f309f209f109f0,0x5709ff00550055005509fe09fd005209fc09fc0050005009fb09fb09fa09fa,0x5c005c005b005b005b005b005b005b005900590a000a000a00005700570057,0x600060005f005f005f005f005f005f005f005e005e005e005e005d005c005c,0x6400640a020a010a0100620062006200620062006200620060006000620060,0xa080a080a080a070a060a060a050a050a040a030a030a030a03006400640064,0xa100a100a100a0f0a0f0a0f0a0f0a0e0a0e0a0d0a0c0a0b0a0a0a0a0a0a0a09,0xa1a0a1a0a1a0a190a190a180a170a160a150a150a140a130a130a120a110a11,0xa250a240a240a230a220a210a210a200a200a1f0a1f0a1e0a1d0a1d0a1c0a1b,0xa310a300a2f0a2f0a2e0a2e0a2d0a2c0a2b0a2a0a2a0a290a290a280a270a26,0xa3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a380a370a360a350a340a330a330a32,0xa4900a60a480a480a470a460a460a450a440a440a430a420a420a410a410a40,0xb400b40a4f00b100b100b000b00a4e00ad00ac00ac0a4d0a4c00a90a4b0a4a,0xa5000be00bd00bd00bc02cd02cd00ba00b900b800b800b800b700b600b600b5,0xa5b0a5a0a590a580a580a570a560a550a540a530a5302c20a520a510a510a50,0xa670a660a650a650a640a630a620a610a610a600a5f0a5f0a5e0a5d0a5d0a5c,0xa710a700a700a6f0a6f0a6e0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a690a680a67,0xa7b0a7b0a7a0a790a780a780a770a770a760a760a750a750a740a730a720a72,0xa840a840a830a830a830a820a820a810a810a800a7f0a7e0a7d0a7c0a7c0a7c,0xa8e0a8e0a8d0a8d0a8c0a8b0a8a0a890a890a880a870a870a870a860a860a85,0xa960a960a950a940a930a920a920a920a910a910a900a900a900a8f0a8f0a8f,0xa9c0a9c0a9c0a9b0a9b0a9a0a990a990a990a980a980a980a980a970a970a96,0xaa00aa00aa00a9f0a9f0a9f0a9f0a9e0a9e0a9e0a9e0a9e011701170a9d0a9c,0xaa50aa50aa50aa50aa40aa40aa30aa20aa20aa20aa20aa20aa10aa10aa00aa0,0xaab0aab0aaa0aaa0aa90aa90aa70aa70aa80aa70aa60aa60aa60aa60aa60aa5,0xab30ab30ab30ab20ab20ab20ab10ab00aaf0aaf0aae0aad0aad0aac0aac0aab,0xabb0aba0aba0ab90ab80ab80ab80ab70ab70ab60ab601290ab50ab50ab40ab4,0x13b0139013901380ac0013701370abf01350abe0abe01340abd0abd0abc0131,0x1450144014301420142014101410140013f0ac1013e013e013d013c013c013b,0x1540153015201510150014f014f0ac2014d014d014b014a0149014801470146,0x16101610ac5015f015e015d015c015b0ac40159015901580ac3015601560155,0x16f0217016e016d016c016a016b016a01690168016701660165016401630162,0xac9017b0ac8017a0ac7017901780ac6017701750175021b0173017101710218,0xad20ad10ad00ad00acf0ace0ace01820acd0acc01800acb017f0aca0aca017d,0xadf0ade0add0adc0adb0ada0ada0ad90ad90ad80ad70ad60ad50ad40ad30ad2,0xae90ae80ae80ae70ae70ae60ae60ae50ae50ae40ae40ae30ae30ae20ae10ae0,0xaf00af00aef0aef0aef0aee0aee0aed0aed0aec0aec0aeb0aeb0aea0aea0aea,0xaf70af70af60af60af60af50af40af40af30af30af30af20af20af10af10af1,0xaff0aff0aff0afe0afd0afd0afd0afc0afb0afb0afb0afa0af90af90af90af8,0x1c20b060b060b050b050b050b050b040b040b030b020b020b020b010b010b00,0xb080b080b080b070b070b0701c501c501c501c401c401c301c301c301c201c2,0xb0e0b0e0b0e0b0d0b0d0b0c0b0c0b0c0b0b0b0b0b0b0b0a0b0a0b0a0b090b09,0xb170b160b160b150b150b140b140b130b130b130b120b110b110b100b100b0f,0xb1d0b1c0b1c0b1c0b1b0b1b0b1a0b190b190b190b180b180b180b170b170b17,0xb250b250b250b240b230b230b220b210b210b200b200b200b1f0b1e0b1e0b1d,0xb2d0b2d0b2c0b2c0b2b0b2b0b2a0b2a0b290b290b280b280b270b270b260b26,0xb370b360b350b350b340b330b330b320b320b310b310b300b2f0b2f0b2f0b2e,0xb420b420b410b410b400b3f0b3f0b3e0b3d0b3d0b3c0b3b0b3a0b390b390b38,0xb4b020902090b4a02070b490b48020402040b470b470b460b450b440b440b43,0x216016a016a01690215021402130212021102100210020f020e020c020c020b,0xb4d021f021f021e0b4c021d021c021b0173021901700218016f016e016e016c,0x22c022b022b022a022902280228022702270226022502240b4e022202220221,0x23902380237023602350234023402330232023102310230022f022e022e022d,0x248024702460245024402440243024202410240023f023e023d023c023b023a,0x2530252025102510250024f024f024e024e024d024c024b024a024902490248,0x25d025c025c025c025b025b025a025a02590258025802570256025502550254,0x26602660266026502630264026302620261026102610260025f025e025e025e,0xb510b510b500b500b500b4f0b4f0b4f0b4f0b4f026702670267026702670266,0x2720272027202720272027102710271027102710b520b520b520b510b510b51,0xb570b570b560b550b550b550b550b540b540b540b540b530b530b530b530272,0xb600b5f0b5e0b5e0b5d0b5d0b5c0b5b0b5b0b5b0b5a0b590b590b580b580b58,0xb6b0b6a0b6a0b690b690b680b680b670b670b660b650b640b630b620b610b60,0xb750b750b740b730b720b710b710b700b700b6f0b6e0b6e0b6d0b6d0b6c0b6b,0xb7f0b7e0b7e0b7d0b7c0b7b0b7a0b790b790b780b780b770b770b770b760b76,0xb8b0b8a0b890b880b870b870b860b850b840b830b820b820b810b800b800b7f,0xb9800d00b970b960b950b940b930b920b910b900b900b8f0b8e0b8d0b8d0b8c,0xb9f0b9e0b9e0b9d0b9c0b9c0a5a0a5b0a5b0a5c0a5c0a5d0b9b0b9a0b9a0b99,0xbaa0ba90ba90ba80ba70ba70ba60ba50ba40ba40ba302c402c30ba20ba10ba0,0xbad0bac02d102d000bd00bc00bc02cd02cd00ba00b900b900b800b802cc0bab,0xbba0bb90bb90bb80bb70bb60bb50bb40bb40bb30bb20bb20bb10bb00baf0bae,0xbc80bc70bc60bc50bc40bc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bbb,0xbd50bd40bd30bd30bd20bd10bd10bd00bcf0bce0bce0bcd0bcc0bcb0bca0bc9,0xbe40be30be20be10be00be00bdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd6,0xbf10bf00bef0bee0bed0bec0bec0beb0beb0bea0be90be90be80be70be60be5,0xbfb0bfb0bfa0bf90bf80bf70bf60bf50bf50bf40bf40bf40bf30bf30bf30bf2,0xc020c020c020c010c010c000bff0bff0bff0bfe0bfe0bfd0bfc0bfc0bfc0bfb,0x32d032d032d032d032d032d032d032d0c060c060c050c040c040c040c040c03,0x32c032c032c032c032c032c032c032c032c032c032c032d032d032c032d032d,0x333033203310331033103300330032f032f032f032f032f032f032f032e032c,0x33a033903390339033803380337033703360335033503350334033403330333,0x343034303430342034103400340033f033e033e033d033c033c033c033b033a,0x34f034e034d034c034b034a034a034903490348034703460346034503440344,0xc09035a035a0c080358035703560c0703550354035403530352035103510350,0x36a0c130c130c120c1103660c100c0f03630c0e0c0d0c0c0c0b035e0c0a0c0a,0xc1f0c1e0c1d0c1c0c1b0c1b0c1a0c1903720c1803700c170c160c160c150c14,0x3860c260c2603840c2503820c2403800c23037f0c220c21037d037b037b0c20,0x38d000500050004038b00020002000100000000038a03890389038803870387,0xc300c2f0c2f0c2e0c2d0c2c0c2b0c2a03930c290c28039003900c2700070007,0xc3c0c3b0c3b0c3a0c3a0c390c380c380c370c360c350c340c330c320c310c31,0xc470c460c450c440c430c430c420c420c410c400c400c3f0c3f0c3e0c3d0c3d,0xc520c510c510c500c4f0c4e0c4e0c4d0c4c0c4b0c4a0c490c490c480c480c47,0xc5d0c5d0c5c0c5b0c5b0c5a0c590c580c580c570c560c560c550c540c530c53,0xc690c680c680c670c670c660c650c640c630c620c610c610c600c5f0c5f0c5e,0xc720c710c700c6f0c6f0c6f0c6e0c6e0c6d0c6d0c6c0c6b0c6b0c6b0c6a0c6a,0xc7b0c7b0c7b0c7a0c790c790c790c780c760c770c760c750c740c740c730c73,0xc820c820c810c800c800c7f0c7f0c7f0c7e0c7e0c7e0c7d0c7d0c7d0c7c0c7c,0xc8a0c8a0c8a0c890c880c880c880c870c850c860c850c840c830c830c830c82,0xc920c920c920c900c900c910c900c8f0c8e0c8e0c8e0c8d0c8c0c8c0c8b0c8b,0xc990c990c990c980c980c980c980c970c970c960c950c950c940c940c940c93,0xca20ca20ca20ca10ca00c9f0c9e0c9d0c9d0c9c0c9c0c9b0c9b0c9b0c9a0c9a,0xcab0cac0cab0caa0ca90ca90ca80ca80ca70ca70ca60ca60ca50ca40ca30ca3,0xcb60cb50cb50cb40cb30cb30cb20cb20cb10cb00cb00caf0caf0cae0cae0cad,0x42704250425042404230cbe0cbd04210cbc0cbb0cbb0cba0cb90cb80cb70cb6,0x434043304330432043104300430042f042e042d042c042b042a042904290428,0x44204410440043f043e043e043d043c043b043a043a04390438043704360435,0x44f044e044d044c044b044a044a044904480447044704460445044404430443,0x45e045c045c045b045a0459045704570cbf0455045504540453045204510450,0x4690cc60cc504660cc4046504650cc304630cc20cc204610cc1046004600cc0,0xcd10cd00ccf0cce0cce0ccd0ccc0ccb0ccb0cca0cc90cc9046b0cc80cc70cc7,0xcdb0cdb0cda0cda0cda0cd90cd80cd70cd60cd50cd50cd40cd40cd30cd20cd1,0xce30ce30ce20ce10ce10ce00ce00ce00ce00cdf0cde0cdd0cdd0cdc0cdc0cdc,0xceb0cea0cea0ce90ce90ce80ce70ce70ce70ce60ce60ce60ce60ce50ce50ce4,0xcf20cf20cf10cf00cf00cf00cf00cef0ced0ced0cee0ced0ced0cec0ceb0ceb,0xcfa0cfa0cfa0cf90cf90cf70cf80cf70cf60cf50cf50cf50cf40cf40cf30cf2,0xd010d010d000cff0cff0cff0cff0cfe0cfe0cfd0cfd0cfd0cfc0cfc0cfb0cfa,0xd090d090d090d080d080d080d070d060d050d040d040d030d030d030d020d02,0xd120d120d110d100d0f0d0e0d0e0d0e0d0d0d0d0d0d0d0c0d0c0d0c0d0b0d0a,0xd1b0d1b0d1a0d190d180d170d160c5d0d150d140d140d140d130d130d130d12,0xd250d240d230d230d220d210d210d200d200d1f0d1e0d1e0d1d0d1d0d1c0d1c,0xd310d300d300d2f0d2f0d2e0d2d0d2c0d2b0d2a0d2a0d290d280d280d270d26,0xd3c0d3b0d3a0d390d380d380d370d370d360d350d350d340d330d330d320d32,0xd4804f00d470d460d450d440d430d420d410d410d400d3f0d3f0d3e0d3e0d3d,0x4fd04fc04fb0d4e0d4e04f904f80d4d0d4c0d4b04f40d4a0d490d48]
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

def localPhase3 : Phase := ⟨366,73,320,64⟩
def refs3 : Array ℕ := #[0x50b0d530d5205080d51050605060d500504050305020d4f0500050004ff04fe,0xd600d5f0d5e0d5d0d5d0d5c0d5b0d5b0d5a0d5905110d580d570d560d550d54,0xd6d0d6d0d6c0d6c0d6b0d6a0d690d680d670d660d65051d0d640d630d620d61,0xd7b0d7b0d7a0d790d780d770d770d760d750d740d730d720d710d700d6f0d6e,0xd850d850d840d840d830d820d820d810d810d800d800d7f0d7e0d7e0d7d0d7c,0xd8f0d8d0d8e0d8d0d8c0d8b0d8b0d8a0d8a0d890d880d880d870d860d860542,0x5540d940553055305530d930d9205510d910d91054f054f0d900d900d8f0d8f,0x5580558055705570557055705570557055505550d950d950d95055405540554,0x55b055b055b055b055b055b055b055b055b0559055a05590559055805580558,0x5600d980d97055d055d055d055d055d055d055d055d055d055c055c0d96055b,0xd9d0d9d0d9c0d9b0d9a0d9a0d9a0d9a05620d990d990d990d9905600d980560,0xda50da50da40da30da30da30da30da20da20da10da10da00d9f0d9f0d9f0d9e,0xdaf0daf0dae0dad0dad0dac0dab0daa0da90da90da90da80da80da70da60da6,0xdbb0dba0db90db80db70db60db60db50db50db40db40db30db20db20db10db0,0xdc60dc50dc40dc40dc30dc30dc20dc10dc00dbf0dbf0dbe0dbe0dbd0dbd0dbc,0xdd40dd30dd20dd10dd00dcf0dcf0dce0dcd0dcc0dcb0dca0dc90dc80dc80dc7,0xddf0dde0ddd0ddd0ddc0ddb0ddb0dda0dd90dd90dd80dd70dd70dd60dd60dd5,0x5b105b10de505ae05ae05ad05ad0de405aa05a905a90de30de205a60de10de0,0xde705bc05bb05bb05ba0de60de605b805b705b605b605b605b505b405b305b2,0xdf30df20df20df10df10df00def0dee0ded0dec0deb0dea0de90de80de80de7,0xdff0dfe0dfd0dfd0dfc0dfb0dfa0df90df90df80df70df70df60df50df50df4,0xe090e080e070e060e060e050e050e040e030e030e020e020e010e000e000dff,0xe120e120e110e100e0f0e0f0e0e0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e0a0e0a,0xe1b0e1b0e1a0e1a0e1a0e190e190e180e180e170e160e160e150e140e130e13,0xe250e250e240e240e230e220e210e200e200e1f0e1e0e1e0e1e0e1d0e1d0e1c,0xe2c0e2c0e2b0e2b0e2a0e290e290e290e280e280e270e270e270e260e260e26,0x61106110611061006100e310e300e300e300e2e0e2f0e2e0e2e0e2d0e2d0e2c,0xe350e340e340e330e330e330e330e320e320e320e320e320613061306130611,0xe390e390e390e390e380e380e380e370e370e370e370e370e360e360e340e35,0xe400e3f0e3e0e3e0e3d0e3d0e3b0e3b0e3c0e3b0e3a0e3a0e3a0e3a0e3a0e39,0xe470e470e470e460e460e460e450e440e430e430e430e420e420e420e410e40,0xe4e0e4e0e4e0e4d0e4c0e4c0e4c0e4b0e4b0e4a0e4a06250e490e490e480e48,0x6370635063506340e52063306320e5106300e500e50062e0e4f0e4f0e4f062c,0x6400640063f063e063e063d063d063c063b0e53063a063a0639063806380637,0x64f064e064d064c064b064a064a0e5406480648064606450644064306420641,0x65d065c020c065a06590658065706560e560654065406530e55065106510650,0x66a0e57066906680667066606660666066506640663066206610660065f065e,0xe5d06760e5c06750e5b067406730e5a0672067006700e59066e066c066c0e58,0xe660e650e640e640e630e620e62067d0e610e60067b0e5f067a0e5e0e5e0678,0xadf0e6f0adc0adc0adb0e6e0e6e0e6d0e6d0e6c0e6b0e6a0e690e680e670e66,0xae90ae80ae80ae70ae70ae60ae60ae50ae50ae40ae40ae30ae30ae20ae20ae0,0xaf00af00aef0aef0aef0aee0aee0aed0aed0aec0aec0aeb0aeb0aea0aea0aea,0xaf70af70af60af60af60af50af40af40af30af30af30af20af20af10af10af1,0xaff0aff0aff0afe0afd0afd0afd0afc0afb0afb0afb0afa0af90af90af90af8,0x1c20b060b060b050b050b050b050b040b040b030b020b020b020b010b010b00,0xb080b080b080b070b070b0701c501c501c501c401c401c301c301c301c201c2,0xb0e0b0e0b0e0b0d0b0d0b0c0b0c0b0c0b0b0b0b0b0b0b0a0b0a0b0a0b090b09,0xb170e700b160b150b150b140b140b130b130b130b120b110b110b100b100b0f,0xe770e760e760e760e750e750e740e730e730e730e720b180b180e710e710b17,0xe7f0e7f0e7f0e7e0e7d0e7d0e7c0e7b0e7b0e7a0e7a0e7a0e790e780e780e77,0xe870e870e860e860e850e850e840e840e830e830e820e820e810e810e800e80,0xe910e910e900e900e8f0e8e0e8e0e8d0e8d0e8c0e8b0e8a0e890e890e890e88,0xe9b0e9b0e9a0e9a0e990e980e980e970e960e960e950e950e940e930e930e92,0xea406c406c30ea306c10ea20ea106be06be0ea00ea00e9f0e9e0e9d0e9d0e9c,0x6d306d206d206d106d006cf06ce06cd06cc06cb06cb06ca06c906c706c706c6,0xea806e006df06de0ea706dd06dc06db0ea606d906d806d70ea506d506d506d4,0x6ed06ec06ec06eb06ea06e906e906e806e806e706e606e50ea906e306e306e2,0x6fa06f906f906f806f706f606f506f406f306f206f206f106f006ef06ef06ee,0x709070807070706070507050704070307020701070006ff06fe06fd06fc06fb,0x714071307120712071107100710070f070f070e070d070c070b070a070a0709,0x71f071e071d071d071c071c071b071b071a0719071907180717071607160715,0x727072707270726072507250725072407230723072307220721072007200720,0xeac0eac0eab0eab0eab0eaa0eaa0eaa0eaa0eaa072907280728072907280727,0x7360736073607360736073407340eae0eae07340ead0ead0ead0eac0eac0eac,0xeb30eb30eb30eb10eb10eb20eb10eb00eb00eb00eb00eaf0eaf0eaf0eaf0736,0xebc0ebb0eba0eba0eb90eb90eb80eb70eb70eb70eb60eb50eb50eb40eb40eb4,0xec60ec50ec40ec30ec30ec20ec20ec10ec10ec00ebf0ebf0ebe0ebd0ebd0ebc,0xed00ed00ecf0ece0ecd0ecc0ecc0ecb0ecb0eca0ec90ec90ec80ec80ec70ec6,0xeda0ed90ed90ed80ed70ed60ed50ed40ed40ed30ed30ed20ed20ed20ed10ed1,0xee60ee50ee50ee40ee30ee30ee20ee10ee00edf0ede0ede0edd0edc0edb0eda,0xef40ef30ef30ef20ef10ef00eef0eee0eed0eec0eec0eeb0eea0ee90ee80ee7,0xf000eff0eff0efe0efd0efd0efc0efb0efb0efa0efa0ef90ef80ef70ef60ef5,0xf0b0f0a0f0a0f090f080f080f070f060f050f050f04078807870f030f020f01,0xf100f0f079807970f0e0f0d0f0d079407940793079207920791079107900f0c,0xf1d0f1c0f1b0f1a0f190f180f170f160f160f150f140f140f130f12079d0f11,0xf2c0f2b0f2a0f290f280f270f260f250f240f230f220f210f200f1f0f1e0f1e,0xf3a0f390f380f380f370f360f350f340f330f320f320f310f300f2f0f2e0f2d,0xf480f480f470f460f450f450f440f430f420f410f400f3f0f3e0f3d0f3c0f3b,0xf540f530f530f520f510f500f500f4f0f4f0f4e0f4d0f4c0f4b0f4a0f490f49,0xf5e0f5e0f5d0f5c0f5b0f5b0f5a0f590f590f580f580f580f570f570f560f55,0xf650f650f650f640f640f630f620f620f620f610f610f600f5f0f5f0f5f0f5e,0xf6a0f6a0f6a0f6a0f6a0f6a0f6a0f6a0f690f690f680f670f670f670f670f66,0x7f407f407f307f307f307f307f307f307f307f307f307f307f307f30f6a0f6a,0x7f907f807f807f807f807f707f607f507f507f507f507f507f507f507f507f4,0x80007ff07ff07ff07fe07fe07fe07fe07fd07fc07fb07fb07fa07fa07f907f9,0x809080908080807080608050805080408030803080308020802080208010800,0x815081408140813081208110810080f080f080e080d080c080c080b080a080a,0xf6d082008200f6c081e081d081d0f6b081c081b081a08190818081708170816,0x82f0f770f770f760f750f740f730f7208280f710f710f700f6f08240f6e0f6e,0xf830f82083c0f810f800f800f7f0f7e08370f7d0f7c0f7b0f7a0f7a0f790f78,0x84c0f8b0f8a08490f890847084708450f8808440f870f86084208400f850f84,0x8570f8c0f8c08550854085308530852085008510850084f084f084e084d084d,0xf960f950f940f930f920f910f910f90085e0f8f0f8e085b085b0f8d08580858,0xfa30fa20fa20fa10fa10fa00f9f0f9e0f9d0f9c0f9b0f9a0f990f980f970f97,0xfae0fad0fac0fab0faa0faa0fa90fa90fa80fa70fa70fa60fa60fa50fa40fa4,0xfb90fb80fb80fb70fb60fb50fb50fb40fb30fb20fb10fb00fb00faf0faf0fae,0xfc40fc40fc30fc20fc20fc10fc00fbf0fbf0fbe0fbd0fbd0fbc0fbb0fba0fba,0xfd00fcf0fcf0fce0fce0fcd0fcc0fcb0fca0fc90fc80fc80fc70fc60fc60fc5,0xfd90fd80fd80fd70fd70fd60fd50fd50fd40fd40fd30fd20fd20fd20fd10fd1,0xfe20fe20fe20fe10fe00fe00fe00fdf0fde0fde0fdd0fdc0fdb0fdb0fda0fda,0xfe90fe90fe90fe80fe80fe70fe60fe60fe50fe50fe50fe40fe40fe40fe30fe3,0xff00ff10ff00fef0fee0fee0fee0fee0fed0fed0fec0feb0fea0fea0fea0fe9,0xff90ff90ff90ff80ff80ff80ff70ff60ff50ff50ff50ff40ff30ff30ff30ff2,0x10011001100110001000100010000fff0fff0ffe0ffe0ffd0ffb0ffc0ffb0ffa,0x1009100910091008100710061006100510051004100410031003100310021002,0x101210121012101110101010100f100f100e100e100d100d100c100b100a100a,0x101c101b101b101a101910191018101810171016101610151015101410141013,0x42704250425042404230cbe0cbd04210cbc0cbb0cbb101e0cb80cb8101d101c,0x8ec08eb043308ea08e904300430042f042e042d042c042b042a042904290428,0x8fb08fa08f908f808f708f708f608f508f408f308f208f108f008ef08ee08ed,0x90a0909090809070906090509040903090209010901090008ff08fe08fd08fc,0x91a1020091809170916091509130913101f09110910090f090e090d090c090b,0x9251026102609231025092209211024091f10231023091d1022091c091c1021,0x10331032103110301030102f102e102d102d102c102b102a1029102810271027,0x103c103c103b103b103b103a1039103810371036103610351035103410341033,0x10441044104310421042104110411041104110401040103f103f103e103d103d,0x104c104b104b104a104a10481049104810481047104710471047104610461045,0x1052105210511050105010501050104f104e104e104e104e104e104d104c104c,0x105a105a105a1059105910571058105710561055105510551054105410531052,0x106110611060105f105f105f105f105e105e105d105d105d105c105c105b105a,0x1069106910691068106810681067106610651064106410631063106310621062,0x1072107210711070106f106e106e106e106d106d106d106c106c106c106b106a,0x107c107c107b107a107910781077107610751074107410741073107310731072,0x108810871086108610851084108410831083108210811080107f107e107d107d,0x109310921092109110911090108f108e108d108d108d108c108b108b108a1089,0x109e109d109d109c109b109b109a109a10991098109710961095109510941094,0x10aa09af10a910a810a710a610a610a510a410a410a310a210a210a110a0109f,0x4fe04fe09bb09ba09b910b010af09b609b510ae10ae10ad09b210ac10ab10aa]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((366:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((320:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((320:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((320:ℝ)*(Real.pi/2048)) ((384:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0_p hR1_g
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
  · have hR0_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((320:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((256:ℝ)*(Real.pi/2048)) ((320:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR0_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((320:ℝ)*(Real.pi/2048)) ((384:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR0_p hR1_g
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
