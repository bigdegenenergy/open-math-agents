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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x1a0019402302,0x3e003e412303,0x450044412304,0x4b004a412305,0x610060422306,0x670065422307,0x790077432308,0x7f007c432409,0x8f008b44240a,0x95009144240b,0xa3009e45240c,0xa900a445240d,0xb600b046240e,0xbc00b546240f,0xc900c1472410,0xcf00c6472411,0xdb00d1482512,0xe600db492413,0xe700dc492513,0xed00e0492514,0xf800ea4a2515,0xfe00ef4a2516,0x10800f84b2517,0x10e00fd4b2518,0x11301024c2518,0x11901064c2519,0x11d010a4d2519,0x123010f4d251a,0x12901134d251b,0x12e01184e261b,0x134011d4e261c,0x13e01254f261d,0x14401294f261e,0x148012c50261e,0x14d013050261f,0x1570138512620,0x160013f522621,0x16a0146532622,0x16b0148532722,0x174014f542723,0x17a0152542724,0x17e0156552724,0x1830159552725,0x18c015f562726,0x1950165572727,0x19e016b582728,0x1a4016e582729,0x1a90173592829,0x1ae017659282a,0x1b601795a272b,0x1b7017c5a282b,0x1c001815b282c,0x1c901855c282d,0x1d1018a5d282e,0x1da018e5e282f,0x1e001905e2830,0x1e201925f2830,0x1e401965f2930,0x1ec019a602931,0x1f2019c602932,0x1f5019e612932]
  | 1 => #[0x1fb019f612933,0x1fd01a1622933,0x20301a3622934,0x20601a4632934,0x20b01a6632935,0x20e01a7642935,0x21501ad642a36,0x21801ae652a36,0x21601a9652936,0x21e01b0652a37,0x22001b1662a37,0x22601b2662a38,0x22801b3672a38,0x22e01b4672a39,0x23001b5682a39,0x23601b6682a3a,0x23901b7692a3a,0x23a01bc692b3a,0x24001bd692b3b,0x24201be6a2b3b,0x24801bf6a2b3c,0x24b01c06b2b3c,0x25001c06b2b3d,0x25201c16c2b3d,0x25a01c76c2c3e,0x25c01c86d2c3e,0x26201c86d2c3f,0x26401c96e2c3f,0x26601cf6e2d3f,0x26401ce6d2d3f,0x26001d36d2e3e,0x25e01d26c2e3e,0x25801d16c2e3d,0x25601d16b2e3d,0x24e01cf6a2e3c,0x25001d46a2f3c,0x24701d1692f3b,0x23f01cf682f3a,0x23701cc672f39,0x23401ca662f39,0x22e01c9662f38,0x23001cd663038,0x22e01cb653038,0x22701c9653037,0x22501c8643037,0x21f01c5643036,0x21601c1633035,0x21401c0623035,0x20e01bd623034,0x20b01bb613034,0x20501b9613033,0x1fc01b4603032,0x1fb01b55f3132,0x1f501b25f3131,0x1f101ad5e3031,0x1ec01ad5e3130,0x1e901aa5d3130,0x1e301a75d312f,0x1e001a55c312f,0x1da01a15c312e,0x1d1019b5b312d,0x1c801955a312c,0x1bf018f59312b,0x1b9018b59312a]
  | 2 => #[0x1b6018958312a,0x1b00185583129,0x1ae0184573229,0x1a70180573228,0x1a4017d563228,0x19e0179563227,0x19b0176553227,0x1950172553226,0x18b016a543225,0x1850166543224,0x1820163533224,0x17b015e533223,0x178015b523223,0x1720156523222,0x168014e513221,0x15e0146503220,0x158014250331f,0x155013f4f331f,0x14e01394f321e,0x14a01364e331e,0x14401314e331d,0x13e012c4e331c,0x13301234d331b,0x12901194c331a,0x11e01104b3319,0x118010a4b3318,0x10c01004a3317,0x10600fb4a3316,0xfb00f1493315,0xef00e6483314,0xe900e0483313,0xe900e1483413,0xdd00d5473412,0xd600cf473311,0xd600d0473411,0xca00c4463410,0xc300be46340f,0xbc00b745340f,0xb600b145340e,0xaf00ab45340d,0xa1009d44340c,0x9a009744340b,0x8a008843340a,0x840081433409,0x7d007b433408,0x6b0069423407,0x640063423406,0x4e004e413505,0x470046413404,0x400040413503,0x270026403503,0x1b001b403502,0xf000f403501,0x403500,0x3f3500,0x3f3501,0x3f3502,0x3e3503,0x3e3504,0x3e3505,0x3e3506,0x3d3507,0x3d3508,0x3d3608]
  | 3 => #[0x1c001a3d3609,0x3300313d360a,0x4400413d360b,0x3d003a3c360c,0x4d004a3c360d,0x5b00573c360e,0x6800633c360f,0x74006e3c3610,0x7f00793c3611,0x8900833c3612,0x94008c3c3613,0x9e00963c3614,0xa7009e3c3615,0xb100a73c3616,0xba00b03c3617,0xc300b83c3618,0xc400b93c3718,0xcd00c13c3719,0xd600c93c371a,0xdd00d03d371a,0xe500d73d371b,0xee00df3d371c,0xf600e63d371d,0xfe00ed3d371e,0x10700f43d371f,0x10c00fa3e371f,0x11401013e3720,0x11c01073e3721,0x124010e3e3722,0x131011a3f3723,0x13901203f3724,0x14101263f3725,0x14d0131403726,0x1560138403827,0x1610142413828,0x1600141413728,0x1690148413829,0x174015142382a,0x17c015742382b,0x187016043382c,0x18e016643382d,0x191016944382d,0x199016e44382e,0x19c017145382e,0x1a4017745382f,0x1ab017c453830,0x1ae017f463830,0x1b50184463831,0x1c0018c473832,0x1ca0193483833,0x1d4019b493834,0x1d6019d493934,0x1dd01a1493935,0x1de01a24a3835,0x1e001a44a3935,0x1e701a94a3936,0x1ea01ab4b3936,0x1ed01ad4c3936,0x1f401b24c3937,0x1fe01b84d3938,0x20801bf4e3939,0x20a01c14f3939,0x21101c54f393a,0x21401c750393a]
  | 4 => #[0x21e01cd51393b,0x22001cf52393b,0x22701d352393c,0x22a01d553393c,0x22c01d654393c,0x23301da54393d,0x23601dc55393d,0x23701df553a3d,0x23801de56393d,0x23a01e1563a3d,0x24101e4563a3e,0x24301e6573a3e,0x24501e7583a3e,0x24801e9593a3e,0x24f01ec593a3f,0x25101ee5a3a3f,0x25301f05b3a3f,0x25601f15c3a3f,0x25801f35d3a3f,0x25a01f45e3a3f,0x25c01f65f3a3f,0x25f01f7603a3f,0x25801f5603a3e,0x25c01f9613b3e,0x25a01f6613a3e,0x25501f6613b3d,0x25701f8623b3d,0x25101f5623b3c,0x24a01f2623b3b,0x24c01f4633b3b,0x24601f1633b3a,0x23f01ee633b39,0x23801ea633b38,0x22f01e5623b37,0x23201e7633b37,0x22901e2623b36,0x22201de623b35,0x21c01db623b34,0x21301d5613b33,0x20d01d1613b32,0x20601ce613b31,0x1fd01c7603b30,0x1f701c3603b2f,0x1f801c5603c2f,0x1ef01bf5f3c2e,0x1e701b95f3b2d,0x1e801bb5f3c2d,0x1df01b45e3c2c,0x1d801ae5e3b2b,0x1d901b05e3c2b,0x1d001a95d3c2a,0x1c901a55d3c29,0x1c601a25c3c29,0x1c0019d5c3c28,0x1ba01995c3c27,0x1b701965b3c27,0x1b101925b3c26,0x1a7018a5a3c25,0x1a101855a3c24,0x19e0182593c24,0x198017e593c23,0x18e0176583c22,0x1880171583c21,0x185016e573c21]
  | 5 => #[0x17f0169573c20,0x1750161563c1f,0x16f015c563c1e,0x16b0158553c1e,0x1650154553c1d,0x1610150543c1d,0x15b014b543c1c,0x1550146543c1b,0x1510142533c1b,0x14b013d533c1a,0x1410134523c19,0x13b012f523c18,0x137012b513c18,0x12d0122503c17,0x127011d503c16,0x11c01134f3c15,0x11201094e3c14,0x10c01044e3c13,0x10100fa4d3c12,0xf600f04c3c11,0xeb00e54b3c10,0xe500e04b3c0f,0xdf00da4a3c0f,0xd900d54a3c0e,0xcd00c9493c0d,0xc700c4493c0c,0xc000bd483c0c,0xbb00b8483c0b,0xae00ab473c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x8c008b453c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3d3c03,0x3c3c03,0x3b3c04,0x3b3c05,0x3a3c06,0x393c07,0x393c08,0x383c09,0x383c0a,0x373c0a,0x373c0b,0x363c0c,0x353c0d,0x30002343c0e,0xa0007343c0f,0x11000c333c10,0x170010333c11,0x1d0015323c12,0x230018323c13]
  | 6 => #[0x28001c313c14,0x2d0020303c15,0x310023303c16,0x3600262f3c17,0x3a00292f3c18,0x3e002c2e3c19,0x42002f2d3c1a,0x5000452d3c1b,0x56004a2c3c1c,0x6b005e2c3c1d,0x7d006f2c3c1e,0x7000622b3c1e,0x8200732b3c1f,0x9200822b3c20,0x9700862a3c21,0xa600942a3c22,0xab0098293c23,0xb800a4293c24,0xc500b0293c25,0xca00b4283c26,0xd700bf283c27,0xe300ca283c28,0xee00d4283c29,0xe800ce273c29,0xf300d8273c2a,0xff00e2273c2b,0x10a00eb273c2c,0x11500f5273c2d,0x11f00fe273c2e,0x12a0106273c2f,0x1240101263c2f,0x12f010a263c30,0x134010f273c30,0x13e0117273c31,0x1390113263c31,0x148011f273c32,0x1520128273c33,0x15c012f273c34,0x1650137273c35,0x16f013f273c36,0x1730143283c36,0x17d014a283c37,0x1860151283c38,0x193015c293c39,0x19d0163293c3a,0x1a001662a3c3a,0x1a9016d2a3c3b,0x1ad01702b3c3b,0x1b601762b3c3c,0x1b401742b3b3c,0x1ba017a2c3c3c,0x1c1017d2c3b3d,0x1c601832d3c3d,0x1c401812d3b3d,0x1c801842e3b3d,0x1d1018a2e3b3e,0x1d4018d2f3b3e,0x1d7018f303b3e,0x1e00195303b3f,0x1e30198313b3f,0x1e7019b323b3f,0x1ea019e333b3f,0x1ed01a0343b3f,0x1f001a3353b3f]
  | 7 => #[0x1f401a6363b3f,0x1f701a9373b3f,0x1fa01ab383b3f,0x1fd01ae393b3f,0x1f501a9393b3e,0x1f801ab3a3b3e,0x1fb01ae3b3b3e,0x1fe01b13c3b3e,0x1f601ac3c3b3d,0x1fa01af3d3b3d,0x1fd01b13e3b3d,0x1f501ac3e3b3c,0x1f601ac3f3a3c,0x1f801af3f3b3c,0x1fa01af403a3c,0x1f201aa403a3b,0x1f501ad413a3b,0x1f001aa423a3a,0x1f301ad433a3a,0x1eb01a8433a39,0x1ee01aa443a39,0x1e601a5443a38,0x1e201a3453a37,0x1da019e453a36,0x1dd01a1463a36,0x1d6019c463a35,0x1d1019a473a34,0x1ca0195473a33,0x1cd0197483a33,0x1c50192483a32,0x1c10190493a31,0x1ba018b493a30,0x1b30186493a2f,0x1b501874a392f,0x1b601894a3a2f,0x1af01844a3a2e,0x1ae01824a392e,0x1a6017d4a392d,0x19f01784a392c,0x19c01764b392b,0x19501714b392a,0x18e016b4b3929,0x18701664b3928,0x18001614b3927,0x179015b4b3926,0x17201564b3925,0x16b01514b3924,0x164014b4b3923,0x15d01464b3922,0x15701414b3921,0x150013b4b3920,0x14901364b391f,0x142012f4b381e,0x14201304b391e,0x13c012b4b391d,0x13401244b381c,0x12e011f4b381b,0x12301154a381a,0x11c010f4a3819,0x116010a4a3818,0x10f01044a3817,0x10400f9493816,0xfd00f4493815,0xf700ee493814]
  | 8 => #[0xeb00e3483813,0xe400dd483812,0xde00d8483811,0xd200cc473810,0xcb00c647380f,0xc500c047380e,0xbe00ba46380e,0xb800b446380d,0xb100ae46370c,0xb100ae46380c,0xa300a045380b,0x9d009a45370a,0x8e008c443709,0x870086443708,0x810080443707,0x770076433707,0x710070433706,0x6b006a433705,0x580057423704,0x520052423703,0x400040413703,0x3a003a413702,0x380038413701,0xf000f403701,0x403700,0x3f3700,0x3e3701,0x3d3702,0x3d3703,0x3c3704,0x3b3605,0x3b3606,0x3a3607,0x393608,0x383609,0x38360a,0x37360a,0x37360b,0x36360c,0x36360d,0x35360e,0x34360f,0x343610,0x333611,0x323611,0x323612,0x313612,0x313613,0x303614,0x50004303615,0x2f3515,0x300022f3516,0x800052e3517,0x800052d3517,0xc00082d3518,0x11000b2c3519,0x15000e2c351a,0x15000e2b351a,0x1900102b351b,0x1c00132a351c,0x1c001329351c,0x20001529351d,0x24001828351e,0x44003528351f]
  | 9 => #[0x28001b27351f,0x4c003c273520,0x350026263520,0x540043263521,0x3b002b253421,0x5c004a253522,0x72005f253523,0x60004d243423,0x760061243424,0x680054233424,0x7c0067233425,0x6f005a223425,0x83006d223426,0x8a0072213427,0x9b0082213428,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb200931d332c,0xc300a31d342d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xd300af1a3330,0xe100ba1a3331,0xda00b4193331,0xe700bf193332,0xf400ca193333,0xed00c4183333,0xfa00ce183334,0xf400c8173334,0xfe00d0173235,0x10000d3173335,0x10600d7163336,0x10400d4163236,0x11000de163237,0x10a00d9153237,0x11600e3153238,0x11000dd143238,0x11c00e7143239,0x11700e2133239,0x12300eb13323a,0x12e00f513323b,0x12900f012323b,0x12600ec12313b,0x13200f512313c,0x12d00f111313c,0x13800fa11313d,0x144010211313e,0x14100ff11303e,0x151010b12303f,0x14c010711303f,0x155011013303f,0x15a011414303f,0x1570110142f3f,0x15c0115152f3f,0x1610119162f3f,0x1560111162f3e,0x15b0115172f3e,0x1580112172e3e]
  | 10 => #[0x15d0116182e3e,0x152010e182e3d,0x1570113192e3d,0x15c01171a2e3d,0x152010f1a2e3c,0x15601141b2e3c,0x15101101c2e3b,0x15301111d2d3b,0x149010a1d2d3a,0x14e010e1e2d3a,0x149010b1f2d39,0x14d010f202d39,0x1440108202d38,0x148010d212d38,0x13e0105212d37,0x143010a222d37,0x13f0107232d36,0x13c0104232c36,0x1410108242c36,0x1370101242c35,0x13c0105252c35,0x13300fe252c34,0x1380103262c34,0x12e00fb262c33,0x1330100272c33,0x12a00f9272c32,0x12500f6282c31,0x12a00fb292c31,0x12100f4292c30,0x12600f82a2c30,0x11a00ee2a2b2f,0x12000f32b2b2f,0x11600ec2b2b2e,0x11c00f12c2b2e,0x11200ea2c2b2d,0x11800ef2d2b2d,0x10e00e72d2b2c,0x11400ed2e2b2c,0x10b00e52e2b2b,0x10700e32f2b2a,0x10300e1302b29,0xfa00d9302b28,0xfe00dd312a28,0xf500d5312a27,0xf200d3322a26,0xe800cb322a25,0xef00d2332a25,0xe500ca332a24,0xec00d0342a24,0xe200c8342a23,0xe000c7352a22,0xd600bf352a21,0xd500bd352921,0xd400be362a20,0xc900b436291f,0xd000bb37291f,0xc700b337291e,0xbd00ab37291d,0xbc00aa38291c,0xba00aa39291b,0xb100a139291a,0xb000a13a2919,0xa600993a2918,0x9d00903a2917]
  | 11 => #[0x9b008f3a2817,0xa500983b2817,0x9b00903b2816,0x9200873b2815,0x9200883c2814,0x88007f3c2813,0x7e00763c2812,0x8000783d2811,0x76006f3d2810,0x6b00653d270f,0x6c00663d280f,0x6f006a3e280e,0x64005f3e270d,0x5a00553e270c,0x4e004b3e270b,0x42003f3e270a,0x4b00493f2709,0x40003e3f2708,0x3400323f2707,0x2600243f2706,0x1100103f2705,0x3f2604,0x3f2603,0x3f2602,0x3f2601,0x3f2600,0x3f2502,0x3f2503,0x3f2504,0xf000e3f2505,0x2500233f2506,0x3300313f2507,0x3e2507,0x21001f3e2508,0x3300303e2509,0x41003e3e250a,0x40003d3e240a,0x4d00493e250b,0x5800543e250c,0x4500403d240c,0x52004d3d240d,0x5d00583d240e,0x6800623d240f,0x5900533c240f,0x65005e3c2410,0x7000683c2411,0x7a00723c2412,0x6e00653b2412,0x79006f3b2413,0x8300793b2414,0x8100753a2315,0x8b007f3a2316,0x8b007e392317,0x950087392318,0x9f008f392319,0x960086382319,0xa0008f38231a,0xa1008f37231b,0xab009737231c,0xa9009537221c,0xaa009536221d,0xb4009e36221e,0xb6009e35221f,0xc000a6352220]
  | 12 => #[0xc100a7342221,0xcb00af342222,0xc300a8332222,0xcd00b0332223,0xc400a6322123,0xcd00ae322124,0xd700b6322125,0xd000af312125,0xd200b0302126,0xdc00b8302127,0xd500b12f2127,0xdf00b92f2128,0xe200ba2e2129,0xe200b82d202a,0xec00c02d202b,0xe600ba2c202b,0xef00c12c202c,0xe900bb2b202c,0xf300c32b202d,0xec00bd2a202d,0xf600c42a202e,0xf900c629202f,0xf000bc281f2f,0xfa00c4281f30,0xfe00c5271f31,0x10100c7261f32,0x10500c9251f33,0xff00c3241f33,0x10900ca241f34,0x10300c5231f34,0x10000c1231e34,0x10a00c8231e35,0x10400c3221e35,0x10e00c9221e36,0x10800c4211e36,0x11200cb211e37,0x10c00c6201e37,0x11000c81f1e38,0x10b00c31e1e38,0x11100c51e1d39,0x10b00c01d1d39,0x11500c71d1d3a,0x10f00c21c1d3a,0x11400c41b1d3b,0x10e00bf1a1d3b,0x11800c61a1d3c,0x11400c11a1c3c,0x10e00bc191c3c,0x10800b7181c3c,0x11300be181c3d,0x10d00b9171c3d,0x11200bb161c3e,0x10d00b6161b3e,0x10700b1151b3e,0x10100ac141b3e,0x10c00b3141b3f,0x10600ae131b3f,0x10100a8131a3f,0xfa00a3121a3f,0xf4009d111a3f,0xee009711193f,0xdb008910193e,0xe2008f11193e,0xd5008210183e]
  | 13 => #[0xc8007910183d,0xcf007f11183d,0xc2007611183c,0xc3007512173c,0xb6006c12173b,0xbe007313173b,0xb0006913173a,0xa9006113163a,0xab0066141739,0xa3005e141639,0x940053141638,0x9e005c151638,0x8e0050151637,0x89004d161636,0x800045161536,0x6d0037161535,0x7a0041171535,0x660033171534,0x74003e181534,0x60002f181533,0x59002b191532,0x2a000c191431,0x45001c1a1431,0x1b00051a1430,0x3d00181b1430,0x1b142f,0x1c142e,0x1c142d,0x1d142d,0x1d142c,0x1d132c,0x1e132c,0x1e132b,0x1f132a,0x1f1329,0x201329,0x201328,0x201228,0x211327,0x221226,0x231225,0x241224,0x241223,0x251222,0x261121,0x271120,0x27111f,0x28111f,0x28111e,0x29111e,0x29111d,0x2a111c,0x2b111b,0x2b111a,0x2c101a,0x2c1019,0x2d1019,0x2d1018,0x2e1017,0x2f1016,0x301015,0x300f15,0x301014,0x311014]
  | 14 => #[0x320f13,0x320f12,0x330f11,0x340f10,0x340f0f,0x350f0e,0x360f0d,0x360e0d,0x360e0c,0x370e0c,0x370e0b,0x380e0a,0x390e09,0x390e08,0x3a0e08,0x3a0e07,0x3b0e06,0x3b0e05,0x3c0d05,0x3c0d04,0x3d0d03,0x3d0d02,0x3e0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01,0x380038410c02,0x3b003a410c03,0x520050420c04,0x560053420c05,0x680064430c06,0x6b0066430b07,0x7a0074440b08,0x7e0076440b09,0x830078440b0a,0x8c0081450b0a,0x900083450b0b,0x950085450b0c,0xa1008e460b0d,0xa5008f460b0e,0xaa0090460b0f,0xa80089460a0f,0xb40094470a10,0xb80094470a11,0xbc0094470a12,0xc3009e480a12,0xc7009e480a13,0xcb009e480a14,0xc9009e480914,0xcf009e480a15,0xda00a8490a16,0xd800a8490916,0xdc00a8490917,0xe000a8490918,0xe400a8490919,0xe800a849091a,0xf100b14a091b,0xf200b14a081c,0xf600b14a081d,0xfa00b14a081e,0xfe00b14a081f,0x10200b14a0820,0x10200b14a0721]
  | 15 => #[0x10600b14a0821,0x10a00b14a0822,0x10900b14a0723,0x10d00b14a0724,0x11100b14a0725,0x11500b14a0726,0x11900b14a0727,0x11200b14a0627,0x11600b14a0628,0x11900b14a0629,0x11500a8490629,0x11800a849062a,0x11c00a849062b,0x12000a849062c,0x12300a849062d,0x11f009e48062d,0x115009e48052d,0x119009e48052e,0x11c009e48052f,0x118009447052f,0x11b0094470530,0x11e0094470531,0x1110094470431,0x1130094470432,0x1100089460432,0x1120089460433,0x112007d450434,0x114007d450435,0x1110070440435,0xff0070440336,0xfc0061430336,0xfe0061430337,0xfb004f420337,0xfd004f420338,0xfa0038410338,0xdc0038410238,0xfc0038410339,0xda001d400239,0xdc001d40023a,0xd9001d3f023a,0xda001d3f023b,0xd7001d3e023b,0xd4001d3d023b,0xa3000e3d013c,0xa0000e3c013c,0x9e000e3b013d,0x9b000e3a013d,0x3a003d,0x9c000e3a013e,0x39003e,0x38003e,0x37003e,0x37003f,0x36003f,0x35003f,0x34003f,0x33003f,0x32003f,0x31003f,0x30003f,0x2f003f,0x2e003f,0x2d003e,0x2c003e]
  | 16 => #[0x2b003d,0x2a003d,0x29003c,0x28003b,0x27003a,0x270039,0x260039,0x260038,0x260037,0x250036,0x250035,0x250034,0x250033,0x250032,0x250031,0x250030,0x250130,0x25012f,0x25002e,0x25012e,0x25012d,0x25012c,0x26012c,0x26012b,0x26022a,0x260229,0x260228,0x270228,0x270227,0x270226,0x270326,0x280325,0x280224,0x280324,0x280323,0x290323,0x290322,0x290321,0x2a0320,0x2a041f,0x2b041e,0x2b041d,0x2c041c,0x2c041b,0x2d041a,0x2d0419,0x2e0418,0x2e0518,0x2f0517,0x2f0516,0x300515,0x310514,0x310513,0x310613,0x320612,0x320611,0x330610,0x33060f,0x34060f,0x34060e,0x35060d,0x36060c,0x36060b,0x37070b]
  | 17 => #[0x37070a,0x380709,0x380708,0x390707,0x3a0707,0x3a0706,0x3a0705,0x3b0805,0x3c0804,0x3c0703,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0xb000b400801,0x380038410901,0x380038410902,0x4f004f420903,0x610061430904,0x630061430905,0x700070440905,0x720070440906,0x7d007d450906,0x81007d450a07,0x8e0089460a08,0x900089460909,0x910089460a09,0x9d0094470a0a,0xa8009e480a0b,0xac009e480a0c,0xb700a8490a0d,0xc100b14a0a0e,0xc600b14a0b0f,0xcc00b94b0b0f,0xd600c24c0b10,0xda00c24c0b11,0xe300ca4d0b12,0xe700ca4d0b13,0xec00d14e0b13,0xf000d14e0b14,0xf900d94f0b15,0x10200e0500b16,0x10300e0500c16,0x10c00e7510c17,0x11000e7510c18,0x11800ed520c19,0x11c00ed520c1a,0x12000f4530c1a,0x12400f4530c1b,0x12800fa540c1b,0x12e00fa540d1c,0x1360100550d1d,0x1380100550c1e,0x13a0100550d1e,0x1420106560d1f,0x14a010c570d20,0x14e010c570d21,0x1550112580d22,0x15c0112580e23,0x15f0118590e23,0x1630118590e24,0x16b011d5a0e25]
  | 18 => #[0x16f011d5a0e26,0x17601235b0e27,0x17a01235b0e28,0x17d01285c0e28,0x18101285c0e29,0x18401285c0f29,0x18c012d5d0f2a,0x190012d5d0f2b,0x19701325e0f2c,0x19b01325e0f2d,0x1a201325e102e,0x1a501385f102e,0x1a601385f0f2f,0x1a901385f102f,0x1ad01385f1030,0x1b0013d601030,0x1b4013d601031,0x1b8013d601032,0x1bc013d601132,0x1c30141611133,0x1c70141611134,0x1cb0141611135,0x1cf0141611136,0x1d30141611137,0x1d70141611237,0x1db0141611238,0x1e00141611239,0x1e8014161133a,0x1e4014161123a,0x1ec014161133b,0x1f1014161133c,0x1ee013d60133c,0x1f2013d60143c,0x1f7013d60143d,0x1f901385f143e,0x1f601325e143e,0x1fb01325e153e,0x1ff01325e153f,0x1fd012d5d153f,0x1fb01285c153f,0x1fc01235b163f,0x1fa011d5a163f,0x1f7011859163f,0x1fb011e59173f,0x1f5011458163f,0x1f9011e58173f,0x1f6011e57173f,0x1f1011e57173e,0x1ef011e56173e,0x1ec011e55173e,0x1f0012855183e,0x1ee012854183e,0x1e8012754183d,0x1e6012753183d,0x1e3012752183d,0x1de012752183c,0x1db012751183c,0x1de013051193c,0x1dc012f50193c,0x1d3012f4f193b,0x1d1012e4e193b,0x1cb012e4e193a,0x1c8012d4d193a,0x1c0012c4c1939]
  | 19 => #[0x1c301344c1a39,0x1ba01324b1a38,0x1b701314a1a38,0x1b101304a1a37,0x1ae012f491a37,0x1a8012e491a36,0x19f012b481a35,0x1a20132481b35,0x19f0130471b35,0x199012e471b34,0x195012c461b34,0x18f012b461b33,0x1860127451b32,0x17c0122441b31,0x1760120441b30,0x1780125441c30,0x1750123431c30,0x16e0120431c2f,0x164011a421c2e,0x15e0117421c2d,0x15a0115411c2d,0x1530111411c2c,0x149010b401c2b,0x14b010f401d2b,0x144010b401d2a,0x13e0107401d29,0x13901033f1d29,0x13200ff3f1d28,0x12b00fb3f1d27,0x12600f63e1d27,0x11f00f23e1d26,0x11800ee3e1d25,0x11100e93e1d24,0x11300ec3e1e24,0x10d00e73d1e24,0x10600e23d1e23,0xff00dc3d1e22,0xf800d73d1e21,0xea00cc3c1e20,0xe200c63c1e1f,0xdb00c03c1e1e,0xd400bc3c1f1d,0xcd00b63c1f1c,0xc500b03c1f1b,0xbd00a83b1f1b,0xb400a13b1f1a,0xac009a3b1f19,0xa300923b1f18,0x9a008b3b1f17,0x9100833b1f16,0x9200843b2016,0x88007c3b2015,0x7e00733b2014,0x7400693b2013,0x69005f3b2012,0x5d00543b2011,0x5000483b2010,0x55004e3c200f,0x4700413c200e,0x4900433c210e,0x3900343c210d,0x2500213c210c,0x3c210b,0x3c210a]
  | 20 => #[0x3c2109,0x3d2108,0x3d2107,0x3d2106,0x3d2206,0x3d2205,0x3e2204,0x3e2203,0x3e2202,0x3f2201,0x390039412302,0x5b005a422305,0x730071432307,0x9d009945240b,0xb100ab46240d,0xc300bc47240f,0xcf00c7482410,0xd500cc482411,0xe100d7492512,0xf200e64a2514,0x10300f44b2516,0x10d00fd4c2517,0x12801134e251a,0x12d01174e251b,0x13801214f261c,0x142012950261d,0x14c013051261e,0x151013451261f,0x15b013b522620,0x1640142532621,0x16e0149542622,0x16f014b542722,0x1810159562724,0x187015c562725,0x1900162572726,0x1990168582727,0x1a70171592729,0x1ac01765a2829,0x1b101795a282a,0x1b9017b5b272b,0x1ba017e5b282b,0x1c301835c282c,0x1cc01885d282d,0x1d4018c5e282e,0x1dd01905f282f,0x1e50194602830,0x1e70198602930,0x1ef019c612931,0x1f8019f622932,0x20801a5642934,0x21001a8652935,0x21901ab662936,0x26201ce6c2d3f,0x25c01d26b2e3e,0x25401d06a2e3d,0x24d01d2692f3c,0x24501d0682f3b,0x23d01cd672f3a,0x23201c9652f39,0x22c01c7652f38,0x22b01ca643038,0x22301c6633037,0x21c01c4633036,0x21a01c2623036]
  | 21 => #[0x21101be613035,0x20901b9603034,0x20201b7603033,0x20001b55f3033,0x1fa01b25f3032,0x1f801b35e3132,0x1f201b05e3131,0x1ee01ab5d3031,0x1e701a85c3130,0x1de01a25b312f,0x1d7019f5b312e,0x1d4019d5a312e,0x1ce01995a312d,0x1c5019359312c,0x1bc018c58312b,0x1b3018657312a,0x1a9017f563129,0x1aa0181563229,0x1a1017a553228,0x1980173543227,0x191016e543226,0x18e016b533226,0x1880167533225,0x17e015f523224,0x1740157513223,0x16e0153513222,0x164014b503221,0x15a01424f3220,0x151013b4e331f,0x14a01354e321e,0x140012d4d331d,0x13a01284d331c,0x12f011e4c331b,0x12401154b331a,0x119010b4a3319,0x11301064a3318,0x10800fb493317,0x10100f6493316,0xf500eb483315,0xe300da473313,0xe300db473413,0xd000c9463311,0xd000c9463411,0xae00aa44340e,0xa700a344340d,0x91008e43340b,0x790077423409,0x720070423408,0x560055413406,0x1400123e3507,0x52004f3d360c,0x5e005b3d360d,0x6a00663d360e,0x7500703d360f,0x80007a3d3610,0x8a00843d3611,0x94008d3d3612,0x9d00963d3613,0xa7009f3d3614,0xb000a73d3615,0xb900af3d3616,0xc200b73d3617,0xcb00bf3d3618,0xcb00c03d3718]
  | 22 => #[0xdb00cf3e3719,0xe300d63e371a,0xec00de3e371b,0xf400e53e371c,0xfc00ec3e371d,0x10a00f83f371e,0x11200ff3f371f,0x11a01063f3720,0x1270112403721,0x12e0118403722,0x136011e403723,0x1420129413724,0x14a012f413725,0x1510135413726,0x1550139423726,0x15e0140423827,0x1650146423828,0x1680148433728,0x170014f433829,0x178015543382a,0x17b015844382a,0x183015e44382b,0x18e016745382c,0x195016c45382d,0x19f017446382e,0x1aa017c47382f,0x1b10182473830,0x1b40184483830,0x1bc0189483831,0x1bf018c493831,0x1c60191493832,0x1d001984a3833,0x1da01a04b3834,0x1db01a24b3934,0x1e301a64b3935,0x1e401a74c3835,0x1e601a94c3935,0x1ef01b04d3936,0x1f201b24e3936,0x1f901b64e3937,0x1fc01b94f3937,0x20301bd4f3938,0x20601bf503938,0x20d01c3503939,0x20f01c5513939,0x21901cb52393a,0x22301d153393b,0x22501d354393b,0x22f01d855393c,0x23101da56393c,0x23a01df57393d,0x23c01e2573a3d,0x23e01e4583a3d,0x23d01e158393d,0x24a01eb5a3a3e,0x24c01ed5b3a3e,0x26101f9613a3f,0x26301fa623a3f,0x25c01f8623a3e,0x25e01fb623b3e,0x25f01f9633a3e,0x26001fc633b3e,0x25901fa633b3d,0x25301f7633b3c]
  | 23 => #[0x25501f8643b3c,0x24f01f5643b3b,0x24801f2643b3a,0x24101ef643b39,0x23b01ec643b38,0x23401e9643b37,0x22b01e4633b36,0x22501e0633b35,0x21e01dd633b34,0x21601d7623b33,0x20f01d3623b32,0x20001ca613b30,0x1f101c1603c2e,0x1e201b75f3c2c,0x1d301ac5e3c2a,0x3c3c04,0x3a3c07,0x30002353c0e,0x11000c343c10,0x1d0015333c12,0x28001c323c14,0x2d0020313c15,0x360026303c17,0x45003b2f3c19,0x4a00402e3c1a,0x6100552e3c1b,0x66005a2d3c1c,0x78006b2d3c1d,0x8d007e2c3c1f,0xa100902b3c21,0xaf009c2b3c22,0xb300a02a3c23,0xc000ac2a3c24,0xcd00b72a3c25,0xd200bb293c26,0xde00c6293c27,0xe900d0293c28,0xf500da293c29,0x10000e4293c2a,0x10500e8283c2b,0x10f00f1283c2c,0x11a00fa283c2d,0x1240103283c2e,0x12f010b283c2f,0x1390114283c30,0x143011c283c31,0x14d0124283c32,0x156012c283c33,0x15b0130293c33,0x1650138293c34,0x16e013f293c35,0x1770147293c36,0x17c014a2a3c36,0x18501522a3c37,0x18e01592a3c38,0x192015c2b3c38,0x19b01632b3c39,0x1a4016a2b3c3a,0x1a8016d2c3c3a,0x1b101732c3c3b,0x1b501772d3c3b,0x1bd017d2d3c3c,0x1bf017e2e3b3c,0x1c101802e3c3c]
  | 24 => #[0x1cb01872f3b3d,0x1cd01892f3c3d,0x1cf018a303b3d,0x1db0192313b3e,0x1de0195323b3e,0x1e10198333b3e,0x20001b03a3b3f,0x20301b33b3b3f,0x20601b63c3b3f,0x20101b33d3b3e,0x20501b63e3b3e,0x20001b43f3b3d,0x20301b6403b3d,0x1fe01b4413b3c,0x1fc01b1413a3c,0x20101b6423b3c,0x1ff01b4423a3c,0x1fa01b1433a3b,0x1fd01b4443a3b,0x1f501af443a3a,0x1f801b1453a3a,0x1f101ad453a39,0x1f301af463a39,0x1ec01aa463a38,0x1ef01ad473a38,0x1e701a8473a37,0x1e301a6483a36,0x1db01a1483a35,0x1de01a4493a35,0x1d7019f493a34,0x1d3019d4a3a33,0x1cb01984a3a32,0x1c701964b3a31,0x1c001914b3a30,0x1b9018c4b3a2f,0x1b8018a4b392f,0x1b501894c3a2e,0x1b401884c392e,0x1ad01834c392d,0x1a6017e4c392c,0x19f01794c392b,0x19801744c392a,0x19401724d3929,0x18e016d4d3928,0x18701674d3927,0x18001624d3926,0x179015d4d3925,0x17201584d3924,0x16c01534d3923,0x165014d4d3922,0x15b01444c3921,0x154013f4c3920,0x14d01394c391f,0x14601334c381e,0x14701344c391e,0x140012f4c391d,0x13901284c381c,0x12701194b381a,0x12101144b3819,0x11a010e4b3818,0x10900fe4a3816,0x10200f94a3815,0xf000e8493813,0xea00e3493812]
  | 25 => #[0xd800d2483810,0xd100cc48380f,0xab00a846380b,0x970095453709,0x3e3700,0x3b3704,0x35360d,0x33360f,0x333610,0x500042f3615,0x1900102a351b,0x13d00fe12313d,0x149010712313e,0x146010312303e,0x15f011815303f,0x165011d172f3f,0x1600119182f3e,0x164011d192f3e,0x161011a192e3e,0x166011e1a2e3e,0x160011b1b2e3d,0x15b01181c2e3c,0x160011c1d2e3c,0x15601151d2e3b,0x15a01191e2e3b,0x15c01191f2d3b,0x15301121f2d3a,0x1570117202d3a,0x1520114212d39,0x1570118222d39,0x14d0111222d38,0x1520115232d38,0x148010e232d37,0x14d0112242d37,0x1480110252d36,0x146010d252c36,0x141010a262c35,0x13d0107272c34,0x142010c282c34,0x1380105282c33,0x13d0109292c33,0x1340102292c32,0x13001002a2c31,0x13501042b2c31,0x12b00fd2b2c30,0x12500f82c2b2f,0x12a00fd2d2b2f,0x12100f62d2b2e,0x12600fb2e2b2e,0x11d00f42e2b2d,0x11a00f22f2b2c,0x11600f0302b2b,0x10d00e8302b2a,0x11200ee312b2a,0x10900e6312b29,0x10f00ec322b29,0x10600e5322b28,0x10400e2322a28,0x10100e1332a27,0xf800d9332a26,0xfe00df342a26,0xf500d8342a25,0xf200d6352a24,0xe900cf352a23]
  | 26 => #[0xef00d5362a23,0xe600cd362a22,0xdd00c6362a21,0xe300ca372921,0xdb00c5372a20,0xd700c238291f,0xce00ba38291e,0xcd00ba39291d,0xc400b239291c,0xcb00b93a291c,0xc200b13a291b,0xb900a93a291a,0xb800a93b2919,0xaf00a23b2918,0xa600993b2917,0xae00a13c2817,0xa500993c2816,0x9b00913c2815,0x9c00923d2814,0x93008a3d2813,0x8900813d2812,0x8b00833e2811,0x82007b3e2810,0x7800723e270f,0x7900723e280f,0x6900653f270c,0x5f005c3f270b,0x5600523f270a,0x250024402603,0x1a001a402602,0xe000e402601,0x402600,0x3e2506,0x22001f3d240a,0x3700333d250b,0x4600413d250c,0x4c00463c240e,0x55004e3b2410,0x62005a3b2411,0x6c00623a2413,0x77006d3a2414,0x750069392315,0x800074392316,0x800073382317,0x8b007d382318,0x8b007c372319,0x96008637231a,0x97008536231b,0xa2008f36231c,0xa0008d36221c,0xa1008d35221d,0xac009635221e,0xa3008d34221e,0xad009634221f,0xaf0097332220,0xb9009f332221,0xbc00a0322222,0xbe00a1312223,0xbc009e312123,0xc600a7312124,0xc800a8302125,0xc100a12f2125,0xcb00a92f2126,0xce00aa2e2127]
  | 27 => #[0xd800b32e2128,0xd100ac2d2128,0xdb00b42d2129,0xd400ad2c2129,0xdc00b22c202a,0xdf00b42b202b,0xd800ad2a202b,0xe200b52a202c,0xe600b729202d,0xe900b928202e,0xed00ba27202f,0xea00b6271f2f,0xed00b8261f30,0xf800c0261f31,0xf100ba251f31,0xf500bc241f32,0xf900be231f33,0xfd00c0221f34,0xf300b6211e34,0xfe00bd211e35,0xf800b8201e35,0x10200bf201e36,0xfc00ba1f1e36,0x10600c11f1e37,0x10000bc1e1e37,0x10500be1d1e38,0x10500bb1c1d39,0xff00b61b1d39,0x10a00bd1b1d3a,0x10400b81a1d3a,0x10800bb191d3b,0x10d00bd181d3c,0x10200b2171c3c,0x10700b4161c3d,0x10100af151c3d,0x10c00b7151c3e,0xfb00a7131b3e,0x10000a9121b3f,0xed0098101a3f,0xe7009110193f,0x211228,0x221327,0x251223,0x261222,0x271121,0x2a111d,0x2b111c,0x2c111a,0x2e1018,0x2f1017,0x330f12,0x350f0f,0x380e0b,0x390e0a,0x5a0057420c06,0x6f0069430b08,0x990087450b0d,0xad0089460a10,0xb1008a460a11,0xc00094470a13,0xc50094470a14,0xc30094470914,0xd4009e480a16,0xd1009e480916]
  | 28 => #[0xd6009e480917,0xda009e480918,0xde009e480919,0xe2009e48091a,0xe7009e48091b,0xec00a849091b,0xed00a849081c,0xf100a849081d,0xf500a849081e,0xf900a849081f,0xfd00a8490820,0xfd00a8490721,0x10100a8490821,0x10600a8490822,0x10500a8490723,0x10900a8490724,0x104009e480724,0x108009e480725,0x10c009e480726,0x110009e480727,0x109009e480627,0x10d009e480628,0x111009e480629,0x114009e48062a,0x114009447062b,0x117009447062c,0x11b009447062d,0x117008946062d,0x10d008946052d,0x111008946052e,0x114008946052f,0x113007d450530,0x117007d450531,0x109007d450431,0x1080070440432,0x10b0070440433,0x1070061430433,0x10a0061430434,0x10a004f420435,0xf50038410336,0xf70038410337,0xf4002c400337,0xf6002c400338,0xf2002c3f0338,0xd5001d3f0238,0xf5002c3f0339,0xf1002c3e0339,0xd3001d3e0239,0xd5001d3e023a,0xd2001d3d023a,0xce001d3c023a,0xd0001d3c023b,0xcc001d3b023b,0x9d000e3b013c,0x99000e3a013c,0x95000e39013c,0x97000e39013d,0x93000e38013d,0x38003d,0x8e000d37013d,0x90000d37013e,0x36003e,0x35003e,0x34003e]
  | 29 => #[0x2d003f,0x2c003f,0x2b003f,0x2b003e,0x2a003e,0x29003e,0x29003d,0x28003d,0x27003d,0x27003c,0x26003c,0x26003b,0x25003b,0x25003a,0x250039,0x240039,0x240038,0x240037,0x240036,0x230036,0x230035,0x230034,0x230033,0x230032,0x230031,0x230030,0x240130,0x24012f,0x24002e,0x24012e,0x24012d,0x24012c,0x24012b,0x25012b,0x25022a,0x250229,0x250228,0x260227,0x260226,0x260326,0x270325,0x270224,0x270324,0x270323,0x280322,0x290320,0x29041f,0x2a041e,0x2a041d,0x2b041c,0x2c041a,0x2d0418,0x2e0517,0x2f0515,0x300514,0x310612,0x320610,0x34060d,0x36070b,0x9a0094470a09,0x11300e7510c19,0x13200fa540d1d,0x13e0100550d1f,0x1460106560d20]
  | 30 => #[0x152010c570d22,0x1670118590e25,0x173011d5a0e27,0x17e01235b0e29,0x18801285c0f2a,0x18c01285c0f2b,0x194012d5d0f2c,0x198012d5d0f2d,0x1a301325e0f2f,0x1a601325e102f,0x1aa01325e1030,0x1b101385f1031,0x1b501385f1032,0x1b901385f1132,0x1bd01385f1133,0x1c4013d601134,0x1c8013d601135,0x1cd013d601136,0x1d1013d601137,0x1d5013d601237,0x1d9013d601238,0x1dd013d601239,0x1e6013d60133a,0x1e1013d60123a,0x1ea013d60133b,0x1e701385f133b,0x1ec01385f133c,0x1f001385f143c,0x1f401385f143d,0x1f201325e143d,0x1f0012d5d143d,0x1f4012d5d143e,0x1f601285c153e,0x1f801235b153f,0x1f6011d5a153f,0x1f3011457163f,0x1f4011e56173f,0x1f0011456163f,0x1f1011e55173f,0x1ea011e54173e,0x1e7011e53173e,0x1eb012753183e,0x1e8012752183e,0x1e0012751183d,0x1de012750183d,0x1d601264f183c,0x1d6012e4e193c,0x1d4012e4d193c,0x1ce012e4d193b,0x1cb012d4c193b,0x1c5012c4c193a,0x1c3012c4b193a,0x1c0012b4a193a,0x1ba012a4a1939,0x1bd01324a1a39,0x1b40130491a38,0x1b1012f481a38,0x1a8012c471a37,0x1a2012b471a36,0x19f0129461a36,0x1990128461a35,0x19b012e461b35,0x198012c451b35,0x192012b451b34]
  | 31 => #[0x18f0129441b34,0x1890127441b33,0x1850125431b33,0x17f0122431b32,0x175011e421b31,0x16f011b421b30,0x1710120421c30,0x16d011e411c30,0x167011b411c2f,0x1600118411c2e,0x15d0115401c2e,0x1560112401c2d,0x152010e3f1c2d,0x14b010b3f1c2c,0x14401073f1c2b,0x14201073e1d2b,0x13b01033e1d2a,0x13400ff3e1d29,0x12800f63d1d28,0x12100f23d1d27,0x11a00ed3d1d26,0x10d00e43c1d25,0x10600df3c1d24,0x10800e23c1e24,0x10000dc3c1e23,0xf300d13b1e22,0xeb00cc3b1e21,0xe300c63b1e20,0xdc00c03b1e1f,0xd400ba3b1e1e,0xcd00b53b1f1d,0xbd00a73a1f1c,0xb500a03a1f1b,0xac00993a1f1a,0xa300913a1f19,0x9900893a1f18,0x9000813a1f17,0x8600783a1f16,0x87007a3a2016,0x7d00713a2015,0x7200673a2014,0x66005c3a2013,0x5900503a2012,0x41003a3b200f,0x2e00293b200e,0x30002b3b210e,0x13000e3b210d,0x3b210c,0x3b210b,0x3c2108,0x3d2204,0x3e2201,0x3f2800,0x402800,0xe000e402801,0x1a001a402802,0x3f003f412803,0x450045412804,0x4c004b412805,0x620061422806,0x690067422907,0x7a0078432908,0x7a0078432808,0x81007e432909]
  | 32 => #[0x90008d44290a,0x97009344290b,0xa500a145290c,0xab00a645290d,0xb900b346290e,0xbf00b846290f,0xcb00c4472910,0xd200ca472a11,0xde00d5482a12,0xea00e0492a13,0xf000e5492a14,0xfb00ef4a2a15,0x10100f44a2a16,0x10c00fe4b2a17,0x11201024b2a18,0x11701074c2a18,0x11c010c4c2a19,0x12201114d2b19,0x12801164d2b1a,0x12d01194d2a1b,0x132011f4e2b1b,0x13801234e2b1c,0x142012c4f2b1d,0x14801304f2b1e,0x14c0134502b1e,0x1520138502b1f,0x15c0140512b20,0x1650148522b21,0x16f014f532b22,0x1700151532c22,0x1790158542c23,0x17f015c542c24,0x183015f552c24,0x1890163552c25,0x192016a562c26,0x19b0171572c27,0x1a40177582c28,0x1aa017a582c29,0x1ad017d592c29,0x1b30181592c2a,0x1bc01865a2c2b,0x1bd01895a2d2b,0x1c6018f5b2d2c,0x1cf01945c2d2d,0x1d801995d2d2e,0x1e1019f5e2d2f,0x1e701a15e2d30,0x1ea01a35f2d30,0x1f401ab602e31,0x1fa01ae602e32,0x1fb01ac612d32,0x1fc01b0612e32,0x20201b2612e33,0x20501b4622e33,0x20b01b6622e34,0x20d01b8632e34,0x21301ba632e35,0x21601bc642e35,0x21c01be642e36,0x21e01bf652e36,0x22401c1652e37,0x22801c7662f37,0x22d01c5662e38,0x23101ca672f38]
  | 33 => #[0x23901cd682f39,0x24101d0692f3a,0x24a01d26a2f3b,0x25101d86a303c,0x25201d46b2f3c,0x25401d96b303c,0x25a01da6b303d,0x25c01db6c303d,0x26201dd6c303e,0x26401dd6d303e,0x26601e26d313e,0x26c01e36d313f,0x26e01e46e313f,0x26e01e86d323f,0x26801e76d323e,0x26501e66c323e,0x26701ea6c333e,0x26101e96c333d,0x25f01e86b333d,0x25601e56a333c,0x24e01e269333b,0x24601df68333a,0x23d01db673339,0x23f01df673439,0x23c01dd663439,0x23601db663438,0x23401d9653438,0x22d01d7653437,0x22b01d5643437,0x22501d3643436,0x21c01ce633435,0x21901cc623435,0x21301c9623434,0x21101c7613434,0x20c01c7613533,0x20201bf603432,0x20301c1603532,0x20001bf5f3532,0x1fa01bc5f3531,0x1f701ba5e3531,0x1f101b65e3530,0x1ee01b45d3530,0x1e801b05d352f,0x1e501ae5c352f,0x1df01aa5c352e,0x1d601a45b352d,0x1cd019e5a352c,0x1c3019759352b,0x1be019559362a,0x1bb019258362a,0x1b4018c583529,0x1b2018b573629,0x1ab0186573628,0x1a80183563628,0x1a2017f563627,0x19f017c553627,0x1980178553626,0x18f0170543625,0x188016b543624,0x1850168533624,0x17f0163533623,0x17b0160523623,0x175015b523622,0x16b0153513621]
  | 34 => #[0x161014a503620,0x15b014650361f,0x15701424f361f,0x150013d4f361e,0x14d013a4e371e,0x14701354e371d,0x14001304e371c,0x13601264d371b,0x12b011d4c371a,0x12001134b3719,0x11a010d4b3718,0x10f01034a3717,0x10800fe4a3716,0xfd00f3493715,0xf100e8483714,0xea00e2483713,0xde00d7473712,0xd800d1473711,0xcb00c5463810,0xc500bf46380f,0xbd00b845370f,0xb700b345380e,0xb000ac45380d,0xa2009e44380c,0x9b009844380b,0x8b008943380a,0x840082433809,0x7e007c433808,0x6c006a423807,0x650064423806,0x4f004e413805,0x470047413804,0x400040413803,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3900,0x3f3901,0x3f3902,0x3e3903,0x3e3904,0x3e3905,0x3e3906,0x3d3907,0x3d3908,0x1f001d3d3909,0x3500333d390a,0x4600433d390b,0x3f003c3c390c,0x4f004c3c390d,0x5d00593c390e,0x6a00653c390f,0x7600703c3910,0x81007c3c3a11,0x8c00863c3a12,0x96008f3c3913,0x96008f3c3a13,0xa000993c3a14,0xaa00a23c3a15,0xb400ab3c3a16,0xbd00b33c3a17,0xc600bc3c3a18]
  | 35 => #[0xcf00c43c3a19,0xd800cc3c3a1a,0xdf00d23d3a1a,0xe800da3d3a1b,0xf000e23d3a1c,0xf900e93d3a1d,0x10100f03d3a1e,0x10900f83d3a1f,0x10f00fd3e3a1f,0x11701043e3a20,0x11f010b3e3a21,0x12701123e3a22,0x134011d3f3a23,0x13c01243f3a24,0x145012c3f3b25,0x1510136403b26,0x1500135403a26,0x159013d403b27,0x1640147413b28,0x16c014d413b29,0x1770156423b2a,0x17f015c423b2b,0x18a0165433b2c,0x192016b433b2d,0x195016e443b2d,0x19c0174443b2e,0x1a00177453b2e,0x1a7017c453b2f,0x1af0181453b30,0x1b20184463b30,0x1b9018a463b31,0x1c40192473b32,0x1ce0199483b33,0x1d801a1493b34,0x1da01a3493c34,0x1e101a8493c35,0x1e301a84a3b35,0x1e401aa4a3c35,0x1eb01af4a3c36,0x1ee01b24b3c36,0x1f101b44c3c36,0x1f801b94c3c37,0x20201bf4d3c38,0x20c01c64e3c39,0x20f01c84f3c39,0x21601cd4f3c3a,0x21801cf503c3a,0x22201d5513c3b,0x22501d7523c3b,0x22c01db523c3c,0x22e01dd533c3c,0x23101df543c3c,0x23801e2543c3d,0x23a01e4553c3d,0x23d01e6563c3d,0x24401ea563c3e,0x24601ec573c3e,0x24801ed583c3e,0x24b01ef593c3e,0x25301f5593d3f,0x25401f45a3c3f,0x25801f95b3d3f,0x25601f65b3c3f,0x25a01fa5c3d3f]
  | 36 => #[0x25c01fc5d3d3f,0x25f01fe5e3d3f,0x26101ff5f3d3f,0x2630201603d3f,0x25c01fe603d3e,0x25f01ff613d3e,0x25801fc613d3d,0x25a01fe623d3d,0x25301fb623d3c,0x24d01f8623d3b,0x24f01f9633d3b,0x24801f6633d3a,0x24201f3633d39,0x23b01ef633d38,0x23201ea623d37,0x23401ec633d37,0x22b01e6623d36,0x22501e3623d35,0x21e01df623d34,0x21f01e1623e34,0x21601db613e33,0x21501d9613d33,0x20f01d5613d32,0x21001d7613e32,0x20801d1613d31,0x20001cd603e30,0x1f901c7603d2f,0x1fa01c9603e2f,0x1f101c25f3e2e,0x1ea01be5f3e2d,0x1e101b75e3e2c,0x1db01b35e3e2b,0x1d101ac5d3e2a,0x1cb01a75d3e29,0x1c801a55c3e29,0x1c201a05c3e28,0x1bb019b5c3e27,0x1b801995b3e27,0x1b201945b3e26,0x1a9018c5a3e25,0x1a301885a3e24,0x19f0185593e24,0x1990180593e23,0x1900178583e22,0x1890173583e21,0x1860170573e21,0x180016b573e20,0x1760163563e1f,0x170015e563e1e,0x16c015a553e1e,0x1660155553e1d,0x1630152543e1d,0x15c014d543e1c,0x1560148543e1b,0x1530144533e1b,0x14c013f533e1a,0x1420136523e19,0x13c0131523e18,0x138012c513e18,0x12e0123503e17,0x128011e503e16,0x11d01144f3e15,0x113010a4e3e14,0x10d01054e3e13]
  | 37 => #[0x10200fb4d3e12,0xf700f04c3e11,0xeb00e64b3e10,0xe500e04b3e0f,0xdf00db4a3e0f,0xda00d54a3e0e,0xcd00ca493e0d,0xc800c4493e0c,0xc100be483e0c,0xbb00b8483e0b,0xae00ac473e0a,0xa0009e463e09,0x9b0099463e08,0x920090453e08,0x8c008b453e07,0x7d007c443e06,0x6b006b433e05,0x660065433e04,0x580058423e04,0x520052423e03,0x3a003a413e02,0x380038413e01,0x403e00,0x3f3e00,0x3e3e01,0x3d3e01,0x3d3e02,0x3d3e03,0x3c3e03,0x3b3e04,0x3b3e05,0x3a3e06,0x393e07,0x393e08,0x383e09,0x383e0a,0x373e0a,0x373e0b,0x363e0c,0x80005353e0d,0xf000b343e0e,0x160010343e0f,0x1d0015333e10,0x230019333e11,0x29001d323e12,0x28001d323d13,0x330025313e14,0x320024303d15,0x3d002c303e16,0x41002f2f3e17,0x3b002b2f3d17,0x40002e2f3d18,0x4900352e3e19,0x4800332d3d1a,0x5200472d3d1b,0x58004c2c3d1c,0x6d00602c3d1d,0x7f00712c3d1e,0x7200642b3d1e,0x8400752b3d1f,0x9400842b3d20,0x9900882a3d21,0xa700952a3d22,0xac009a293d23]
  | 38 => #[0xba00a6293d24,0xc700b2293d25,0xcc00b6283d26,0xd800c1283d27,0xe400cc283d28,0xf000d6283d29,0xe900d0273d29,0xf500da273d2a,0x10000e4273d2b,0x10b00ed273d2c,0x11600f6273d2d,0x12100ff273d2e,0x12b0108273d2f,0x1260103263d2f,0x130010c263d30,0x1350111273d30,0x1400119273d31,0x13b0115263d31,0x14a0122273d32,0x153012a273d33,0x15d0131273d34,0x1670139273d35,0x1710141273d36,0x1750145283d36,0x17e014c283d37,0x1880153283d38,0x195015e293d39,0x19e0165293d3a,0x1c301802c3c3d,0x1ca01862e3c3d,0x1d2018c2e3c3e,0x1d6018f2f3c3e,0x1d90192303c3e,0x1e20198303c3f,0x1e5019b313c3f,0x1e8019d323c3f,0x1ec01a0333c3f,0x1ef01a3343c3f,0x1f201a6353c3f,0x1f501a9363c3f,0x1fb01b2403b3c,0x1f301ad403b3b,0x1f601af413b3b,0x1f101ad423b3a,0x156013f4b3821,0x14f013a4b3820,0x14801354b381f,0x13b012a4b381d,0xe400dd483712,0xcb00c647370f,0xc400c047370e,0xbe00b946370e,0xb700b346370d,0xa300a045370b,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3601,0x3d3602,0x3d3603,0x3c3604,0x37350a,0x36350d]
  | 39 => #[0x35350e,0x34350f,0x343510,0x333511,0x323511,0x323512,0x313512,0x313513,0x303514,0x303515,0x2d3417,0xd00092c341a,0xd00092b341a,0x11000b2b341b,0x15000e2a341c,0x15000e29341c,0x19001029341d,0x1c001328341e,0x40003128341f,0x21001527341f,0x490039273420,0x2f0021263420,0x510040263421,0x590047253422,0x6f005c253423,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x8e0075203328,0x9f0084203329,0xa500891f332a,0xb400971f332b,0xab008e1e332b,0xba009b1e332c,0xc000a01d332d,0xc400a21c322e,0xd200ae1c322f,0xca00a71b322f,0xd800b31b3230,0xd100ac1a3230,0xde00b71a3231,0xd700b1193231,0xe400bc193232,0xf100c7193233,0xeb00c1183233,0xf700cb183234,0xf100c5173234,0xfb00cd173135,0x10100d1163136,0x10d00db163137,0x10700d6153137,0x11300df153138,0x10e00da143138,0x11a00e4143139,0x11400de133139,0x12000e813313a,0x11d00e513303a,0x12c00f113313b,0x12300e912303b,0x12f00f212303c]
  | 40 => #[0x12a00ed11303c,0x13500f611303d,0x13200f2112f3d,0x13e00fb112f3e,0x14e0108122f3f,0x1490104112f3f,0x14b0104122e3f,0x153010c132f3f,0x1500109132e3f,0x154010d142e3f,0x1590111152e3f,0x156010d152d3f,0x15e0115162e3f,0x151010a162d3e,0x155010e172d3e,0x15a0112182d3e,0x150010b182d3d,0x154010f192d3d,0x15901131a2d3d,0x14c01081a2c3c,0x151010d1b2c3c,0x14c01091c2c3b,0x150010e1d2c3b,0x14601061d2c3a,0x14b010b1e2c3a,0x14601081f2c39,0x14b010c202c39,0x1480109202b39,0x13e0102202b38,0x1430106212b38,0x13a00ff212b37,0x13e0103222b37,0x13a0100232b36,0x13f0105242b36,0x13500fe242b35,0x13a0102252b35,0x12e00f8252a34,0x13000fb252b34,0x1350100262b34,0x12900f5262a33,0x12f00fa272a33,0x12500f3272a32,0x12100f0282a31,0x12600f5292a31,0x11c00ee292a30,0x12200f32a2a30,0x11800ec2a2a2f,0x11e00f12b2a2f,0x11400e92b2a2e,0x11800ec2c292e,0x10e00e42c292d,0x11400ea2d292d,0x10a00e22d292c,0x11000e72e292c,0x10700e02e292b,0x10300de2f292a,0x10000dc302929,0xf600d5302928,0xfb00d8312828,0xf300d3312927,0xf000d1322926,0xee00cf322826,0xe500c7322825,0xeb00cd332825]
  | 41 => #[0xe200c6332824,0xe800cc342824,0xdf00c4342823,0xdd00c3352822,0xd300bb352821,0xd100ba362820,0xc800b236281f,0xcd00b737271f,0xc400af37271e,0xbb00a737271d,0xb900a738271c,0xb800a739271b,0xae009e39271a,0xad009e3a2719,0xa400963a2718,0x9a008d3a2717,0x99008c3a2617,0xa300953b2617,0x99008d3b2616,0x8f00843b2615,0x9000863c2614,0x86007d3c2613,0x7c00743c2612,0x7e00763d2611,0x74006d3d2610,0x6900633d250f,0x6a00643d260f,0x6d00683e260e,0x63005e3e250d,0x4a00483f2509,0x3f003d3f2508,0x3300313f2407,0xe000d3f2405,0x3f2404,0x3f2403,0x3f2402,0x3f2401,0x3f2400,0x3f2302,0x3f2303,0x3f2304,0xd000c3f2305,0x2400223f2306,0x3200303f2307,0x3e2307,0x1f001c3e2308,0x31002e3e2309,0x3f003c3e230a,0x3f003b3e220a,0x4b00473e220b,0x5600523e220c,0x43003e3d220c,0x50004b3d220d,0x5c00563d220e,0x6600603d220f,0x5700503c220f,0x63005b3c2210,0x6e00663c2211,0x78006f3c2212,0x6a00613b2112,0x75006b3b2113,0x8000743b2114,0x7e00723a2115,0x89007c3a2116]
  | 42 => #[0x88007a392117,0x930083392118,0x9c008c392119,0x930082382119,0x9b008938201a,0x9c008937201b,0xa6009137201c,0xa7009136201d,0xb1009936201e,0xb2009a35201f,0xbc00a2352020,0xbd00a2342021,0xbb009f341f21,0xc500a7341f22,0xbd00a0331f22,0xc700a8331f23,0xbf00a0321f23,0xc900a8321f24,0xd300b0321f25,0xcb00a9311f25,0xce00aa301f26,0xd700b2301f27,0xd000ab2f1f27,0xd800af2f1e28,0xda00b02e1e29,0xdd00b12d1e2a,0xe700b92d1e2b,0xe000b32c1e2b,0xea00ba2c1e2c,0xe300b42b1e2c,0xed00bb2b1e2d,0xe600b52a1e2d,0xed00b92a1d2e,0xf000ba291d2f,0xea00b4281d2f,0xf400bb281d30,0xf700bd271d31,0xfb00be261d32,0xfe00c0251d33,0xfb00bb251c33,0xf500b6241c33,0xff00bd241c34,0xf800b7231c34,0x10200be231c35,0xfc00b9221c35,0x10600c0221c36,0x10000bb211c36,0x10a00c1211c37,0x10400bc201c37,0x10000b7201b37,0x10400b91f1b38,0xfe00b41e1b38,0x10800bb1e1b39,0x10200b61d1b39,0x10d00bc1d1b3a,0x10700b71c1b3a,0x10b00b91b1b3b,0x10600b31b1a3b,0x10000ae1a1a3b,0x10b00b51a1a3c,0x10500b0191a3c,0xff00ab181a3c,0xfa00a518193c,0x10900b2181a3d]
  | 43 => #[0xfe00a717193d,0x10300a916193e,0xfc00a415193e,0xf7009d15183e,0xf0009814183e,0xfb009f14183f,0xf5009a13183f,0xef009512183f,0xe8008e12173f,0xe1008911173f,0xda008111163f,0xc6007310163e,0xce007911163e,0xbf006b10153e,0xb1006210153d,0xb9006911153d,0xab005f11153c,0xac005e12143c,0x9d005412143b,0xa7005b13143b,0x98005113143a,0x92004e141439,0x890045141339,0x770039141338,0x830042151338,0x710036151337,0x6b0032161336,0x550023161335,0x65002f171335,0x580025171235,0x3c0014171234,0x520021181234,0x33000f181233,0x28000a191232,0x191131,0x1900041a1231,0x1a1130,0x1b1130,0x1b112f,0x1c112e,0x1c112d,0x1d112d,0x1d112c,0x1d102c,0x1e102c,0x1e102b,0x1f102a,0x1f1029,0x201029,0x201028,0x211027,0x221026,0x220f26,0x230f25,0x240f24,0x240f23,0x250f22,0x260e21,0x260f21,0x270f20,0x270e1f,0x280e1f,0x280e1e,0x290e1e]
  | 44 => #[0x290e1d,0x2a0e1c,0x2b0e1b,0x2b0e1a,0x2c0d1a,0x2c0d19,0x2d0d19,0x2d0d18,0x2e0d17,0x2f0d16,0x300d15,0x300d14,0x310d14,0x320d13,0x320c12,0x330c11,0x340c10,0x340c0f,0x350c0e,0x360c0d,0x360b0d,0x360b0c,0x370b0c,0x370b0b,0x380b0a,0x390b09,0x390b08,0x3a0b08,0x3a0b07,0x3b0b06,0x3b0b05,0x3c0a05,0x3c0a04,0x3d0a03,0x3d0a02,0x3e0a01,0x3f0a00,0x3f0900,0x400a00,0xb000b400901,0x3a0039410903,0x51004f420904,0x550051420905,0x660061430906,0x690062430807,0x780070440808,0x7c0070440809,0x80007044080a,0x8a007d45080a,0x8d007d45080b,0x91007d45080c,0x9e008946080d,0xa1008946080e,0xa5008946080f,0xa4008946070f,0xaf0094470710,0xb30094470711,0xb60094470712,0xbd009e480712,0xc1009e480713,0xc5009e480714,0xc2009e480614,0xc6009e480615,0xd000a8490616]
  | 45 => #[0xd300a8490617,0xd700a8490618,0xda00a8490619,0xde00a849061a,0xe700b14a061b,0xe600b14a051c,0xe900b14a051d,0xec00b14a051e,0xf000b14a051f,0xf300b14a0520,0xef00b14a0421,0xf200b14a0422,0xf500b14a0423,0xf800b14a0424,0xfb00b14a0425,0xfe00b14a0426,0x10000b14a0427,0xf300b14a0327,0xf600b14a0328,0xf800b14a0329,0xf400a8490329,0xf600a849032a,0xf900a849032b,0xe100a849022b,0xfb00a849032c,0xfd00a849032d,0xe1009e48022d,0xe2009e48022e,0xe3009e48022f,0xe1009447022f,0xe20094470230,0xe30094470231,0xaf0094470131,0xaf0094470132,0xae0089460132,0xae0089460133,0xae007d450134,0x7d007d450034,0xae007d450135,0xad0070440135,0x700070440035,0x700070440036,0x610061430036,0x610061430037,0x4f004f420037,0x4f004f420038,0x380038410038,0x380038410039,0x400039,0x40003a,0x3f003a,0x3f003b,0x3e003b,0x3d003b,0x3d003c,0x3c003c,0x3b003d,0x3a003e,0x71000a31013f,0x69000930013f,0x6100082f013f,0x5800062e013f,0x4600042d013e,0x8700132d023e]
  | 46 => #[0x7f00112c023e,0x6f000e2b023d,0x97001d2b033d,0x8f001b2a033d,0x65000c2a023d,0x7f001729033c,0x6c001228033b,0x8d002028043b,0x7a001a27043a,0x710017270439,0x640013260439,0x58000f260438,0x77001d260538,0x6c0019260537,0x50000f250536,0x3e000a250535,0x5f0018250635,0x500012250634,0x3d000b250633,0x210003250632,0x250631,0x250630,0x250730,0x25072f,0x25072e,0x25072d,0x25082c,0x26082c,0x26082b,0x26082a,0x260829,0x260828,0x270828,0x270827,0x270826,0x270926,0x280925,0x280924,0x280923,0x290923,0x290922,0x290a21,0x2a0a20,0x2a0920,0x2a0a1f,0x2b0a1e,0x2b0a1d,0x2c0a1c,0x2c0a1b,0x2d0b1a,0x2d0b19,0x2e0b18,0x2f0b17,0x2f0b16,0x300b15,0x310b14,0x310b13,0x310c13,0x320c11,0x330c10,0x330c0f,0x340c0e,0x350d0d,0x360d0c]
  | 47 => #[0x360d0b,0x370d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x3a0d07,0x3a0d06,0x3a0e05,0x3c0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00,0x3f0f00,0x400f00,0xc000c400e01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x610061430f04,0x650062430f05,0x710070440f05,0x740071440f06,0x7f007d451006,0x83007f451007,0x90008b461008,0x94008e461009,0xa1009947100a,0xac00a348100b,0xb000a648100c,0xbc00af49100d,0xc600b74a100e,0xcb00bb4a110f,0xd200c14b110f,0xdc00c84c1110,0xe000ca4c1111,0xea00d04d1112,0xee00d14d1113,0xf300d54e1113,0xf800d64e1114,0x10200e04f1215,0x10a00e0501116,0x10b00e4501216,0x11400e7511217,0x11800e7511218,0x12100ed521219,0x12600ed52121a,0x12a00f453121a,0x12e00f453121b,0x13400fa54131b,0x13800fa54131c,0x141010055131d,0x145010055131e,0x14e010656131f,0x156010c571320,0x15a010c571321,0x1620112581322,0x1690112581423,0x16c0118591423,0x1710118591424,0x179011d5a1425,0x17d011d5a1426]
  | 48 => #[0x18501235b1427,0x18a01235b1428,0x18d01285c1428,0x19101285c1429,0x19301285c1529,0x19b012d5d152a,0x1a0012d5d152b,0x1a701325e152c,0x1ac01325e152d,0x1b301325e162e,0x1b601385f162e,0x1b801385f152f,0x1bb01385f162f,0x1bf01385f1630,0x1c2013d601630,0x1c7013d601631,0x1cc013d601632,0x1ce013d601732,0x1d60141611733,0x1da0141611734,0x1df0141611735,0x1e40141611736,0x1e90141611737,0x1ec0141611837,0x1f00141611838,0x1f50141611839,0x1fa014161183a,0x1fd014161193a,0x202014161193b,0x207014161193c,0x205013d60193c,0x20d013d601a3d,0x209013d60193d,0x20f013b5f1a3e,0x20d013b5e1a3e,0x21001445e1b3e,0x21501445e1b3f,0x21301445d1b3f,0x21101445c1b3f,0x212014d5b1c3f,0x20f014d5a1c3f,0x20d014d591c3f,0x20a014d581c3f,0x20d0155581d3f,0x20b0155571d3f,0x2050155571d3e,0x2030154561d3e,0x2000154551d3e,0x1fe0154541d3e,0x1fb015b541e3d,0x1f9015a531e3d,0x1f6015a521e3d,0x1f00159521e3c,0x1ee0158511e3c,0x1eb0157501e3c,0x1e201564f1e3b,0x1e5015c4f1f3b,0x1e2015b4e1f3b,0x1dc015a4e1f3a,0x1d901594d1f3a,0x1d101564c1f39,0x1c801534b1f38,0x1ca01594b2038,0x1c701574a2038]
  | 49 => #[0x1c101564a2037,0x1be0154492037,0x1b80152492036,0x1ae014e482035,0x1ab014c472035,0x1a50149472034,0x1a4014c462134,0x19d0149462133,0x1940144452132,0x18a013e442131,0x183013b442130,0x1800138432130,0x179013543212f,0x171013242222e,0x16a012e42222d,0x166012b41222d,0x15f012741222c,0x155012040222b,0x14e011b40222a,0x1470117402229,0x14201133f2229,0x14401163f2329,0x13d01113f2328,0x136010c3f2327,0x13101083e2327,0x12a01033e2326,0x12200fe3e2325,0x11b00f83e2324,0x11600f33d2324,0x10e00ee3d2323,0x10700e83d2322,0x10800ea3d2422,0x10100e53d2421,0xf300d93c2420,0xeb00d33c241f,0xe300cc3c241e,0xdb00c63c241d,0xd300bf3c241c,0xcb00b83c241b,0xc400b13b241b,0xbc00ab3b251a,0xb400a43b2519,0xb200a23b2419,0xab009c3b2518,0xa100943b2517,0x98008c3b2516,0x8e00833b2515,0x84007a3b2514,0x7a00703b2513,0x7000673b2612,0x63005b3b2511,0x5700513b2610,0x5b00553c260f,0x4e00493c260e,0x3f003b3c260d,0x2d00293c260c,0xd000a3c260b,0x3c260a,0x3c2609,0x3d2708,0x3d2707,0x3d2706,0x3d2705,0x3e2704]
  | 50 => #[0x3e2703,0x3e2702,0x3f2701,0x3f2a00,0x402a00,0xf000f402a01,0x1a001a402a02,0x3f003f412a03,0x460045412b04,0x4d004c412b05,0x620061422a06,0x630061422b06,0x690067422b07,0x7b0079432b08,0x81007f432b09,0x91008e442b0a,0x970094442b0b,0xa600a2452b0c,0xac00a7452b0d,0xb900b4462b0e,0xba00b4462c0e,0xc000ba462c0f,0xcd00c6472c10,0xd300cb472c11,0xdf00d6482c12,0xeb00e1492c13,0xf100e6492c14,0xfc00f14a2c15,0x10200f64a2c16,0x10d00ff4b2c17,0x11301044b2c18,0x11801094c2c18,0x11f010f4c2d19,0x12301134d2d19,0x12901184d2d1a,0x12f011d4d2d1b,0x13301214e2d1b,0x13901254e2d1c,0x144012e4f2d1d,0x14a01334f2d1e,0x14e0136502d1e,0x154013b502d1f,0x15d0143512d20,0x168014c522e21,0x1710152532d22,0x1720154532e22,0x17b015b542e23,0x1810160542e24,0x1850163552e24,0x18b0167552e25,0x194016e562e26,0x19d0175572e27,0x1a6017b582e28,0x1ac017f582e29,0x1b10184592f29,0x1b70187592f2a,0x1bf018b5a2e2b,0x1c0018d5a2f2b,0x1c901935b2f2c,0x1d201995c2f2d,0x1db019f5d2f2e,0x1e301a45e2f2f,0x1e901a75e2f30,0x1ec01a95f2f30]
  | 51 => #[0x1f601b1603031,0x1fe01b3612f32,0x1ff01b6613032,0x20801bb623033,0x21001bf633034,0x21901c3643035,0x22101c7653036,0x22b01ce663137,0x23101d0663138,0x23401d2673138,0x23a01d4673139,0x23c01d5683139,0x24201d768313a,0x24501d869313a,0x24b01da69313b,0x24d01db6a313b,0x25301dd6a313c,0x25501de6b313c,0x25701e26b323c,0x25d01e46b323d,0x25f01e56c323d,0x26901eb6d333e,0x26f01ed6d333f,0x27101ee6e333f,0x27101f16d343f,0x26b01f06d343e,0x26901ef6c343e,0x26301ed6c343d,0x26001ec6b343d,0x26201f06b353d,0x25801e96a343c,0x25a01ed6a353c,0x25101ea69353b,0x24901e668353a,0x24001e2673539,0x23e01e1663539,0x23701de663538,0x23601e0653638,0x23001dd653637,0x22c01d8643537,0x22e01db643637,0x22701d8643636,0x21f01d4633635,0x21c01d2623635,0x21601cf623634,0x21301cd613634,0x20d01c9613633,0x20401c4603632,0x20101c25f3632,0x1fb01be5f3631,0x1f801bc5e3631,0x1f201b85e3630,0x1ef01b65d3630,0x1e901b25d362f,0x1e701b25c372f,0x1e101ae5c372e,0x1d801a85b372d,0x1cf01a15a372c,0x1c5019a59372b,0x1bf019659372a,0x1bc019358372a,0x1b6018f583729,0x1b3018c573729,0x1ac0188573728]
  | 52 => #[0x1a90185563728,0x1a30181563727,0x1a0017e553727,0x1990179553726,0x1900171543725,0x189016d543724,0x187016b533824,0x1800166533823,0x17c0161523723,0x177015e523822,0x16d0155513821,0x162014d503820,0x15c014850381f,0x15801444f381f,0x152013f4f381e,0x14e013b4e381e,0x14701364e381d,0x14101304e381c,0x13701274d381b,0x12c011e4c381a,0xf100e9483814,0xeb00e4483913,0xdf00d8473912,0xd800d2473911,0xcc00c6463910,0xc500c046390f,0xbe00b945390f,0xb700b345390e,0xb100ad45390d,0xa2009f44390c,0x9b009844390b,0x8c008943390a,0x850083433909,0x7e007c433908,0x6c006a423907,0x650064423906,0x4f004e413905,0x470047413904,0x400040413903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3e3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x3d3a07,0x3d3a08,0x20001e3d3a09,0x3600333d3a0a,0x4600433d3a0b,0x40003d3c3a0c,0x50004c3c3a0d,0x5e005a3c3a0e,0x6a00663c3a0f,0x7600713c3a10,0x82007c3c3b11,0x8d00863c3b12,0x9700903c3b13]
  | 53 => #[0xa1009a3c3b14,0xab00a33c3b15,0xb400ab3c3b16,0xbe00b43c3b17,0xc700bc3c3b18,0xd000c53c3b19,0xd900cd3c3b1a,0xe000d33d3b1a,0xe800db3d3b1b,0xf100e33d3b1c,0xf900ea3d3b1d,0x10200f13d3b1e,0x10a00f93d3b1f,0x11000fe3e3b1f,0x11801053e3b20,0x120010c3e3b21,0x12801133e3b22,0x135011f3f3b23,0x13d01253f3b24,0x146012d3f3c25,0x1520138403c26,0x15a013e403c27,0x1660148413c28,0x16d014e413c29,0x1780158423c2a,0x180015e423c2b,0x18b0167433c2c,0x193016c433c2d,0x1960170443c2d,0x19e0175443c2e,0x1a10178453c2e,0x1a8017e453c2f,0x1b00183453c30,0x1b30186463c30,0x1ba018b463c31,0x1c50193473c32,0x1cf019b483c33,0x20301c24d3d38,0x20d01c84e3d39,0x21001cb4f3d39,0x21701cf4f3d3a,0x21a01d1503d3a,0x22401d7513d3b,0x22601d9523d3b,0x22d01dd523d3c,0x23001df533d3c,0x23201e1543d3c,0x23901e5543d3d,0x23c01e7553d3d,0x23e01e9563d3d,0x24501ed563d3e,0x24801ee573d3e,0x24a01f0583d3e,0x24c01f2593d3e,0x25601f75a3d3f,0x25c0201623e3d,0x25501fe623e3c,0x25001fc633e3b,0x24e01fa623e3b,0x24a01f9633e3a,0x24301f5633e39,0x23c01f2633e38,0x23301ec623e37,0x23601ee633e37]
  | 54 => #[0x22d01e9623e36,0x22601e5623e35,0x20901d3613e31,0x380038413d01,0x3f3d00,0x3d3d02,0x3d3d03,0x3b3d05,0x3a3d06,0x393d07,0x393d08,0x383d09,0x383d0a,0x373d0a,0x373d0b,0x363d0c,0x20001353d0d,0x90007343d0e,0x11000c343d0f,0x170010333d10,0x1d0015333d11,0x230019323d12,0x2e0021313d14,0x370027303d16,0x4400302e3d19,0x1f201a3363a3f,0x1f501a6373a3f,0x1f801a8383a3f,0x1fb01ab393a3f,0x1f301a6393a3e,0x1f601a93a3a3e,0x1fa01ab3b3a3e,0x1fd01ae3c3a3e,0x1f501a93c3a3d,0x1f801ac3d3a3d,0x1fb01af3e3a3d,0x1f301aa3e3a3c,0x1f301aa41393b,0x1ee01a842393a,0x1f101aa43393a,0x1e901a5433939,0x1ec01a8443939,0x1e501a3443938,0x1e001a1453937,0x1d9019c453936,0x1dc019f463936,0x1d4019a463935,0x1d00197473934,0x1c80193473933,0x1cb0195483933,0x1c40190483932,0x1c0018e493931,0x1b80187493830,0x1b0018249382f,0x1b401854a382f,0x1ac01804a382e,0x1a5017b4a382d,0x19e01764a382c,0x19b01744b382b,0x194016f4b382a,0x18d016a4b3829,0x18601654b3828,0x17f015f4b3827,0x178015a4b3826]
  | 55 => #[0x17101554b3825,0x17001544b3725,0x16a01504b3824,0x16301494b3723,0x15c01444b3722,0x155013e4b3721,0x14e01394b3720,0x14801334b371f,0x141012e4b371e,0x13a01294b371d,0x13401234b371c,0x12d011e4b371b,0x12201144a371a,0x11c010e4a3719,0x11501094a3718,0x10e01034a3617,0x10300f8493616,0xfc00f3493615,0xf600ed493614,0xea00e2483613,0xe400dc483612,0xdd00d7483611,0xd100cb473610,0xca00c547360f,0xc400bf47360e,0xbd00b946360e,0xb700b346360d,0xb100ad46360c,0xa300a045360b,0x9d009a45360a,0x9c009a45350a,0x8e008b443609,0x870086443608,0x810080443507,0x770075433507,0x70006f433506,0x6b006a433505,0x570057423504,0x520051423503,0x3a003a413502,0x380038413501,0x3e3501,0x3d3502,0x3d3402,0x3d3503,0x3c3504,0x3c3404,0x3b3405,0x3b3406,0x3a3407,0x393408,0x383409,0x38340a,0x37340a,0x37340b,0x36340c,0x36340d,0x35340e,0x34340f,0x343310,0x333311,0x323311,0x323312,0x313312]
  | 56 => #[0x313313,0x303314,0x303315,0x2f3315,0x2f3316,0x2e3317,0x2d3317,0x2d3318,0x100012c3319,0x600032c331a,0x600032b331a,0xa00062b331b,0xe00092a331c,0x6000329321c,0x9000629321d,0xd000828321e,0x38002928321f,0x10000b27321f,0x410031273220,0x230015263220,0x490039263221,0x310021253221,0x520040253222,0x690056253223,0x5a0047243223,0x70005b243224,0x61004d233224,0x770061233225,0x690054223225,0x7b0063223126,0x810069213127,0x930079213128,0x88006f203128,0x99007e203129,0xa000831f312a,0xaf00911f312b,0xa600881e312b,0xb500961e312c,0xac008d1d312c,0xbb009a1d312d,0xc1009f1c312e,0xbf009c1c302e,0xcf00ab1c312f,0xc800a41b312f,0xc500a11b302f,0xd300ad1b3030,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xdf00b6193032,0xec00c1193033,0xe500ba183033,0xf200c5183034,0xeb00bf173034,0xf500c6172f35,0xf800ca173035,0xfe00ce163036,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0x10e00d9152f38,0x10800d3142f38,0x11400dd142f39,0x10e00d8132f39]
  | 57 => #[0x11a00e1132f3a,0x11700de132e3a,0x12600ea132f3b,0x11d00e2122e3b,0x12900eb122e3c,0x12400e6112e3c,0x12f00ef112e3d,0x12c00eb112d3d,0x13b00f7112e3e,0x13800f4112d3e,0x1480100122d3f,0x14300fc112d3f,0x14500fd122c3f,0x14a0101132c3f,0x14f0105142c3f,0x153010a152c3f,0x1500106152b3f,0x155010a162b3f,0x14b0102162b3e,0x14f0107172b3e,0x154010b182b3e,0x14a0103182b3d,0x14c0104192a3d,0x14f0108192b3d,0x15101081a2a3d,0x14601011a2a3c,0x14b01051b2a3c,0x14601021c2a3b,0x14b01071d2a3b,0x14100ff1d2a3a,0x14601041e2a3a,0x14301001e293a,0x13e00fd1f2939,0x1430102202939,0x13900fb202938,0x13e00ff212938,0x13400f8212937,0x13900fc222937,0x13500fa232936,0x13200f6232836,0x13a00fe242936,0x13000f7242935,0x13300f9252835,0x12900f1252834,0x12e00f6262834,0x12500ef262833,0x12a00f4272833,0x12000ed272832,0x11c00ea282831,0x12100ef292831,0x11800e8292830,0x11d00ed2a2830,0x11200e32a272f,0x11700e82b272f,0x10e00e12b272e,0x11300e62c272e,0x10a00df2c272d,0x11000e42d272d,0x10600dd2d272c,0x10c00e22e272c,0x10300db2e272b,0xff00d92f272a,0xfd00d62f262a,0xfa00d5302629]
  | 58 => #[0xf000cd302628,0xf700d3312628,0xed00cc312627,0xea00ca322626,0xe100c2322625,0xe800c9332625,0xde00c1332624,0xe500c8342624,0xda00be342523,0xdc00c0342623,0xd900bf352622,0xce00b5352521,0xcc00b4362520,0xc300ac36251f,0xca00b437251f,0xc100ac37251e,0xb800a437251d,0xb600a338251c,0xb500a238241c,0xb500a339251b,0xaa009939241a,0xaa009a3a2419,0xa000923a2418,0x9700893a2417,0xa000933b2417,0x97008a3b2416,0x8d00823b2415,0x8e00833c2414,0x84007b3c2413,0x7900703c2312,0x7b00733d2311,0x72006a3d2310,0x6700613d230f,0x6b00653e230e,0x61005c3e230d,0x5700523e230c,0x4c00483e230b,0x4900463f2209,0x3e003b3f2208,0x3100303f2207,0x2300223f2206,0xc000b3f2205,0x3f2204,0x3f2203,0x3f2202,0x3f2102,0x3f2101,0x3f2100,0x3f2103,0x3f2104,0x3f2004,0x900083f2005,0x2200203f2006,0x30002e3f2007,0x3e2007,0x1b00193e2008,0x2f002c3e2009,0x3d003a3e200a,0x4900453e200b,0x5400503e200c,0x41003c3d200c,0x4d00473d1f0d,0x5900523d1f0e,0x63005c3d1f0f]
  | 59 => #[0x53004c3c1f0f,0x5f00583c1f10,0x6a00623c1f11,0x75006b3c1f12,0x67005e3b1f12,0x7200683b1f13,0x7d00713b1f14,0x7a006d3a1e15,0x8400763a1e16,0x840075391e17,0x8e007e391e18,0x980086391e19,0x8e007c381e19,0x980085381e1a,0x980084371e1b,0xa2008d371e1c,0xa0008a371d1c,0xa1008a361d1d,0xab0092361d1e,0xac0092351d1f,0xb6009a351d20,0xb7009a341d21,0xc100a2341d22,0xb9009a331d22,0xc200a2331d23,0xb80097321c23,0xc2009f321c24,0xcb00a7321c25,0xc400a0311c25,0xc600a0301c26,0xd000a8301c27,0xc800a12f1c27,0xd200a82f1c28,0xd500a92e1c29,0xd400a62d1b2a,0xde00ad2d1b2b,0xd700a72c1b2b,0xe100ae2c1b2c,0xda00a82b1b2c,0xe400af2b1b2d,0xdd00a92a1b2d,0xe700b02a1b2e,0xea00b1291b2f,0xdf00a7281a2f,0xe900ae281a30,0xed00af271a31,0xf000b0261a32,0xf300b1251a33,0xef00ac251933,0xed00ac241a33,0xf700b3241a34,0xec00a8231934,0xf600af231935,0xf000a9221935,0xfa00b0221936,0xf400ab211936,0xfe00b1211937,0xf700ac201937,0xf300a6201837,0xf700a81f1838,0xf000a21e1838,0xfb00a91e1839,0xf400a41d1839,0xfe00ab1d183a]
  | 60 => #[0xf800a61c183a,0xfc00a71b183b,0xf700a11b173b,0xf1009c1a173b,0xfb00a21a173c,0xf5009d19173c,0xee009818173c,0xf9009f18173d,0xf3009a17173d,0xed009317163d,0xf1009516163e,0xeb008f15163e,0xe4008815153e,0xe4008a14163e,0xef009114163f,0xe8008a14153f,0xe1008513153f,0xda007f12153f,0xd3007712143f,0xcb007111143f,0xc3006911133f,0xad005a10133e,0xb6006111133e,0x9e005110133d,0x94004710123d,0x9e004f11123d,0x8f004411123c,0x8e004312113c,0x99004c12123c,0x89004212123b,0x7d003812113b,0x89004013113b,0x78003513113a,0x720032141139,0x640027141039,0x4c0019141038,0x5e0024151038,0x440015151037,0x3c0011161036,0x161035,0x33000d171035,0x170f35,0x170f34,0x180f34,0x180f33,0x190f32,0x190e31,0x1a0f31,0x1a0e30,0x1b0e30,0x1b0e2f,0x1c0e2e,0x1c0e2d,0x1d0e2d,0x1d0e2c,0x1d0d2c,0x1e0d2c,0x1e0d2b,0x1f0d2a,0x1f0d29,0x200d29,0x200d28,0x210d27,0x220d26]
  | 61 => #[0x220c26,0x230c25,0x240c24,0x240c23,0x250c22,0x260b21,0x270b20,0x270b1f,0x280b1f,0x280b1e,0x290b1e,0x290b1d,0x2a0b1c,0x2b0b1b,0x2b0b1a,0x2c0a1a,0x2c0a19,0x2d0a19,0x2d0a18,0x2e0a17,0x2f0a16,0x300a15,0x300915,0x300a14,0x310a14,0x320913,0x320912,0x330911,0x340910,0x34090f,0x35090e,0x36090d,0x36080d,0x36080c,0x37080c,0x37080b,0x38080a,0x390809,0x390808,0x3a0808,0x3a0807,0x3b0806,0x3c0705,0x3c0704,0x3d0703,0x3d0702,0x3e0701,0x3f0700,0x3f0600,0x400600,0xa000a400601,0x380038410602,0x390038410603,0x50004f420604,0x53004f420605,0x640061430606,0x670061430507,0x760070440508,0x790070440509,0x7c007044050a,0x86007d45050a,0x89007d45050b,0x8d007d45050c,0x8b007d45040c]
  | 62 => #[0x97008946040d,0x9a008946040e,0x9d008946040f,0xa80094470410,0xab0094470411,0xae0094470412,0xb5009e480412,0xb8009e480413,0xbb009e480414,0xb7009e480314,0xb9009e480315,0xc300a8490316,0xc500a8490317,0xc800a8490318,0xcb00a8490319,0xc100a8490219,0xcd00a849031a,0xd600b14a031b,0xcb00b14a021b,0xcd00b14a021c,0xce00b14a021d,0xd000b14a021e,0xd200b14a021f,0xd400b14a0220,0xb100b14a0121,0xb100b14a0122,0xb100b14a0123,0xb100b14a0124,0xb100b14a0125,0xb100b14a0025,0xb100b14a0126,0xb100b14a0027,0xb100b14a0028,0xb100b14a0029,0xa800a8490029,0xa800a849002a,0xa800a849002b,0xa800a849002c,0xa800a849002d,0x9e009e48002d,0x9e009e48002e,0x9e009e48002f,0x94009447002f,0x940094470030,0x940094470031,0x940094470032,0x890089460032,0x890089460033,0x7d007d450035,0x98000e39013e,0xca001d39023e,0xc6001c38023e,0xc2001c37023e,0xc5001c37023f,0xc0001c36023f,0xdc002a35033f,0xbc001b35023f,0xd7002934033f,0xd2002833033f,0xcd002832033f,0xe1003531043f,0xdb003430043f,0xd600332f043f,0xd000312e043f]
  | 63 => #[0xc5002f2d043e,0xda003d2d053e,0xd4003b2c053e,0xc800382b053d,0xd900452b063d,0xd300432a063d,0xc5003f29063c,0xb7003a28063b,0xc7004728073b,0xb8004127073a,0xb0003e270739,0xb60046260839,0xad0043260838,0xa4003f260837,0x910036250836,0x860031250835,0x94003c250935,0x890037250934,0x7e0031250933,0x71002a250932,0x72002e250a31,0x52001a250930,0x630026250a30,0x52001d250a2f,0x3d0011250a2e,0x1b0004250a2d,0x110001250b2c,0x390011260b2c,0x100001260b2b,0x260b2a,0x260b29,0x260b28,0x270b28,0x270b27,0x270b26,0x270c26,0x280c25,0x280c24,0x280c23,0x290c23,0x290c22,0x290d22,0x290d21,0x2a0d20,0x2a0d1f,0x2b0d1e,0x2b0d1d,0x2c0d1c,0x2c0d1b,0x2d0e1a,0x2d0e19,0x2e0e18,0x2f0e17,0x2f0e16,0x300e15,0x310f14,0x310e13,0x310f13,0x320f11,0x330f10,0x330f0f,0x340f0e,0x35100d,0x36100c]
  | 64 => #[0x36100b,0x37100b,0x37100a,0x381009,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1105,0x3b1105,0x3c1104,0x3c1103,0x3d1102,0x3e1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0xd000c401101,0x380038411201,0x380038411202,0x4f004f421203,0x610061431204,0x650064431205,0x710070441205,0x750073441206,0x80007e451306,0x840081451307,0x91008d461308,0x960090461309,0xa2009c47130a,0xae00a648130b,0xb200a948130c,0xbe00b349130d,0xc900bc4a130e,0xce00c04a140f,0xd400c64b140f,0xde00ce4c1410,0xe200d14c1411,0xec00d84d1412,0xf100db4d1413,0xf600df4e1413,0xfb00e14e1414,0x10400e84f1415,0x10d00ed501416,0x10e00f1501516,0x11800f6511517,0x11c00f8511518,0x12500fc521519,0x12a00fe52151a,0x12e010053151a,0x132010153151b,0x137010454151b,0x13c010a54161c,0x145010d55161d,0x148010755151e,0x14a010e55161e,0x152011056161f,0x15b0112571620,0x15f0112571621,0x1670113581622,0x16e011c581723,0x171011d591723,0x176011d591724]
  | 65 => #[0x17e011e5a1725,0x183011e5a1726,0x18b01235b1727,0x19001235b1728,0x19301285c1728,0x19801285c1729,0x19a01285c1829,0x1a2012d5d182a,0x1a6012d5d182b,0x1ae01325e182c,0x1b301325e182d,0x1b801325e182e,0x1bb01385f182e,0x1c001385f182f,0x1c201385f192f,0x1c701385f1930,0x1ca013d601930,0x1ce013d601931,0x1d3013d601932,0x1dd0141611a33,0x1e00141611934,0x1e20141611a34,0x1e70141611a35,0x1ec0141611a36,0x1f10141611a37,0x1f40145611b37,0x1f90145611b38,0x1fe0145611b39,0x2030145611b3a,0x206014e611c3a,0x20b014e611c3b,0x210014e611c3c,0x20e014e601c3c,0x213014e601c3d,0x2160157601d3d,0x21901575f1d3e,0x21601565e1d3e,0x21f015f5e1e3f,0x21c015f5d1e3f,0x21a015f5c1e3f,0x218015f5b1e3f,0x215015e5a1e3f,0x21801665a1f3f,0x2160166591f3f,0x2130166581f3f,0x2110165571f3f,0x20b0165571f3e,0x20b016c56203e,0x209016b55203e,0x206016a54203e,0x201016a54203d,0x1fe016953203d,0x1fb016852203d,0x1fe016f52213d,0x1f8016e52213c,0x1f6016d51213c,0x1f3016b50213c,0x1ea01694f213b,0x1e701684e213b,0x1e101664e213a,0x1e4016c4e223a,0x1e1016b4d223a,0x1d801674c2239,0x1cf01644b2238]
  | 66 => #[0x1cc01624a2238,0x1c501604a2237,0x1c3015e492237,0x1be0160492336,0x1b5015c482335,0x1b2015a472335,0x1ab0157472334,0x1a80154462334,0x1a20151462333,0x198014c452332,0x19a0150452432,0x190014a442431,0x1890146442430,0x1850143432430,0x17f013f43242f,0x174013942242e,0x16e013542242d,0x16a013141242d,0x165013041252c,0x158012640242b,0x15a012840252b,0x153012440252a,0x14c011f402529,0x147011b3f2529,0x14001163f2528,0x13901113f2527,0x134010d3e2527,0x12d01073e2526,0x12e010a3e2626,0x12701043e2625,0x11e00fd3e2524,0x12000ff3e2624,0x11a00fa3d2624,0x11300f43d2623,0x10b00ee3d2622,0x10400e83d2621,0xf600dd3c2620,0xee00d63c261f,0xe600d03c261e,0xdf00cb3c271d,0xd700c43c271c,0xcf00bd3c271b,0xc700b63b271b,0xbf00ae3b271a,0xb600a73b2719,0xad009f3b2718,0xa400973b2717,0x9a008e3b2716,0x87007e3b2814,0x7d00743b2813,0x72006a3b2812,0x66005f3b2811,0x5900533b2810,0x5d00573c280f,0x50004b3c280e,0x42003e3c290d,0x31002d3c290c,0x1400103c280b,0x1600133c290b,0x3c290a,0x3c2909,0x3d2908,0x3d2907,0x3d2906]
  | 67 => #[0x3d2905,0x3e2904,0x3e2903,0x3e2a03,0x3e2a02,0x3f2a01,0x390039412802,0x5c005b422805,0x740073432907,0x9f009b45290b,0xb300ae46290d,0xc500bf47290f,0xd200ca482910,0xd800d0482a11,0xe400db492a12,0xf500ea4a2a14,0x10600f94b2a16,0x11101024c2a17,0x12101104d2a19,0x12c011a4e2b1a,0x131011d4e2a1b,0x13c01274f2b1c,0x146012f502b1d,0x1500138512b1e,0x156013c512b1f,0x15f0144522b20,0x169014b532b21,0x1730153542b22,0x1730154542c22,0x1860162562c24,0x18c0166562c25,0x195016d572c26,0x19e0173582c27,0x1b001805a2c29,0x1b601835a2c2a,0x1bf01895b2c2b,0x1c0018b5b2d2b,0x1c901915c2d2c,0x1d201965d2d2d,0x1db019c5e2d2e,0x1e401a15f2d2f,0x1ec01a5602d30,0x1f601ad612e31,0x1ff01b2622e32,0x21001ba642e34,0x21801bd652e35,0x22101c1662e36,0x22701c3662e37,0x22f01c6672e38,0x26b01e76c323f,0x26301e56b323e,0x26501e96b333e,0x25d01e76a333d,0x25401e469333c,0x24c01e168333b,0x24301dd67333a,0x23b01da663339,0x23a01dc653439,0x23101d8643438,0x22801d3633437,0x22201d1633436,0x22001cf623436,0x21701ca613435,0x20e01c5603434]
  | 68 => #[0x20901c5603533,0x20601c35f3533,0x1ff01bd5f3432,0x1fe01bd5e3532,0x1f401b85d3531,0x1eb01b25c3530,0x1e201ac5b352f,0x1dc01a85b352e,0x1d901a55a352e,0x1d301a15a352d,0x1ca019b59352c,0x1c0019458352b,0x1b8018f57362a,0x1ae0186563529,0x1af0188563629,0x1a50181553628,0x19b0179543627,0x1950175543626,0x1920171533626,0x18b016d533625,0x1820165523624,0x178015d513623,0x1710158513622,0x167014f503621,0x15d01474f3620,0x153013e4e361f,0x14c01394e361e,0x14301314d371d,0x13c012c4d371c,0x13201224c371b,0x12701184b371a,0x10a00fe493717,0x10300f9493716,0xf700ee483715,0xe500dd473713,0xd100cb463711,0xbe00b945380f,0xb000ab44380e,0xa900a544380d,0x92009043380b,0x7a0078423809,0x730071423808,0x570056413806,0x1700163e3907,0x5400503d390c,0x60005d3d390d,0x6c00683d390e,0x7700723d390f,0x82007c3d3910,0x8c00873d3a11,0x9600903d3a12,0x9f00983d3913,0xa000993d3a13,0xa900a23d3a14,0xb300aa3d3a15,0xbc00b33d3a16,0xc500bb3d3a17,0xce00c33d3a18,0xdd00d23e3a19,0xe600d93e3a1a,0xee00e03e3a1b,0xf600e83e3a1c,0xff00ef3e3a1d,0x10c00fc3f3a1e]
  | 69 => #[0x11401033f3a1f,0x11c01093f3a20,0x1290115403a21,0x131011c403a22,0x1390122403a23,0x145012c413a24,0x14e0134413b25,0x155013a413b26,0x158013d423a26,0x159013e423b26,0x1610144423b27,0x168014a423b28,0x16c014e433b28,0x1740154433b29,0x17b015a433b2a,0x17f015d443b2a,0x1860163443b2b,0x191016c453b2c,0x1980171453b2d,0x1a3017a463b2e,0x1ae0182473b2f,0x1b50187473b30,0x1b8018a483b30,0x1bf018f483b31,0x1c20192493b31,0x1ca0197493b32,0x1d4019f4a3b33,0x1de01a64b3b34,0x1df01a84b3c34,0x1e701ad4b3c35,0x1e801ad4c3b35,0x1e901af4c3c35,0x1f401b64d3c36,0x1f601b94e3c36,0x1fd01bd4e3c37,0x20001c04f3c37,0x20701c44f3c38,0x20a01c6503c38,0x21101ca503c39,0x21401cd513c39,0x21d01d3523c3a,0x22701d9533c3b,0x22a01db543c3b,0x23301e1553c3c,0x23601e3563c3c,0x23f01e8573c3d,0x24101ea583c3d,0x24d01f15a3c3e,0x24f01f25b3c3e,0x25901f75c3c3f,0x25b01f95d3c3f,0x2650202613d3f,0x2680204623d3f,0x2610201623d3e,0x2630202633d3e,0x25c01ff633d3d,0x25601fc633d3c,0x25801fe643d3c,0x25101fb643d3b,0x24b01f8643d3a,0x24401f5643d39,0x23d01f1643d38,0x23701ee643d37,0x22e01e8633d36]
  | 70 => #[0x22701e5633d35,0x22101e1633d34,0x21901dd623e33,0x21801db623d33,0x21101d8623d32,0x21201da623e32,0x20301cf613e30,0x1f301c5603e2e,0x1e401ba5f3e2c,0x1d401ae5e3e2a,0x3c3e04,0x3a3e07,0xf000b353e0e,0x1d0015343e10,0x29001d333e12,0x330025323e14,0x320024313d15,0x41002f303e17,0x49003f2f3e19,0x4c00422e3d1a,0x6300572e3d1b,0x68005b2d3d1c,0x7a006d2d3d1d,0x8f00802c3d1f,0xa200912b3d21,0xb0009e2b3d22,0xb500a22a3d23,0xc200ae2a3d24,0xce00b92a3d25,0xd300bd293d26,0xdf00c8293d27,0xeb00d2293d28,0xf600dc293d29,0x10100e6293d2a,0x10600e9283d2b,0x11100f3283d2c,0x11c00fc283d2d,0x1260105283d2e,0x130010d283d2f,0x13a0116283d30,0x144011e283d31,0x14e0126283d32,0x158012e283d33,0x15d0132293d33,0x166013a293d34,0x1700141293d35,0x1790149293d36,0x17d014d2a3d36,0x18701542a3d37,0x190015b2a3d38,0x194015e2b3d38,0x19d01652b3d39,0x1a6016c2b3d3a,0x1d1018c303c3d,0x1dd0195313c3e,0x1e00198323c3e,0x1e3019b333c3e,0x1f801ab373c3f,0x1fc01ae383c3f,0x1ff01b0393c3f,0x1fc01b4433b3b,0x1f701b1443b3a,0x15a01434c3821,0x153013e4c3820]
  | 71 => #[0x14c01384c381f,0x13f012e4c381d,0xea00e2493712,0xd100cc48370f,0xab00a846370b,0x3e3600,0x3b3604,0x35350d,0x33350f,0x333510,0x11000b2a341b,0x13a00fb12303d,0x13800f7122f3d,0x1430100122f3e,0x1600115172d3f,0x1620119172e3f,0x15f0116192d3e,0x163011a1a2d3e,0x15e01171b2d3d,0x15601111c2c3c,0x15a01151d2c3c,0x15501121e2c3b,0x15a01161f2c3b,0x150010f1f2c3a,0x1550113202c3a,0x1500110212c39,0x1520111222b39,0x148010a222b38,0x14d010f232b38,0x1430108232b37,0x148010c242b37,0x1440109252b36,0x13f0107262b35,0x1380101272a34,0x13a0104272b34,0x13f0109282b34,0x13400ff282a33,0x1390103292a33,0x12f00fc292a32,0x12b00fa2a2a31,0x13000ff2b2a31,0x12700f82b2a30,0x12300f62c2a2f,0x12800fa2d2a2f,0x11f00f32d2a2e,0x12200f62e292e,0x11900ef2e292d,0x11600ed2f292c,0x11200eb30292b,0x10900e430292a,0x10f00e931292a,0x10600e2312929,0x10b00e7322929,0x10200e0322928,0x10100de322828,0xff00de332927,0xf600d7332926,0xfb00db342826,0xf200d3342825,0xef00d2352824,0xe600cb352823,0xec00d1362823,0xe300c9362822,0xda00c2362821]
  | 72 => #[0xe100c8372821,0xd800c1372820,0xd600c038281f,0xd500be38271f,0xcc00b738271e,0xca00b639271d,0xc100af39271c,0xc900b63a271c,0xc000ae3a271b,0xb700a73a271a,0xab009e3c2617,0xa300963c2616,0x99008e3c2615,0x9a00903d2614,0x9100873d2613,0x88007f3d2612,0x8900823e2611,0x8000793e2610,0x7600703e250f,0x7700713e260f,0x6800633f250c,0x5e005a3f250b,0x5400513f250a,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3e2306,0x1f001c3d220a,0x3400303d220b,0x4a00443c220e,0x52004b3b2210,0x5f00573b2211,0x6b00623b2212,0x68005e3a2113,0x7300683a2114,0x720066392115,0x7d0070392116,0x7d006f382117,0x880079382118,0x880078372119,0x91008037201a,0x92007f36201b,0x9c008836201c,0x9e008835201d,0xa8009135201e,0x9f008834201e,0xa9009134201f,0xab0092332020,0xb5009a332021,0xb30098331f21,0xb50098321f22,0xb70099311f23,0xc100a1311f24,0xc400a2301f25,0xbc009b2f1f25,0xc600a32f1f26,0xc900a42e1f27,0xd000a92e1e28,0xc900a22d1e28,0xd300aa2d1e29,0xcc00a32c1e29,0xd600ab2c1e2a,0xd900ac2b1e2b]
  | 73 => #[0xd200a62a1e2b,0xdc00ae2a1e2c,0xe000af291e2d,0xe000ad281d2e,0xe300ae271d2f,0xe700b0261d30,0xf100b7261d31,0xea00b1251d31,0xee00b3241d32,0xf200b5231d33,0xee00b0231c33,0xf200b2221c34,0xec00ac211c34,0xf600b4211c35,0xf000ae201c35,0xfa00b5201c36,0xf400b01f1c36,0xfe00b71f1c37,0xf800b21e1c37,0xf400ad1e1b37,0xf800af1d1b38,0xfc00b01c1b39,0xf600ab1b1b39,0x10100b21b1b3a,0xfb00ad1a1b3a,0x10500b41a1b3b,0xfa00a9191a3b,0xf800a6171a3c,0xf300a017193c,0xfd00a8161a3d,0xf800a216193d,0xf1009d15193d,0xf6009f14193e,0xf0009a13193e,0xea009313183e,0xe8009011183f,0xda008310173f,0xd3007c10163f,0x211028,0x221027,0x250f23,0x260f22,0x270f21,0x2a0e1d,0x2b0e1c,0x2c0e1a,0x2e0d18,0x2f0d17,0x330c12,0x350c0f,0x380b0b,0x390b0a,0x590054420906,0x6d0063430808,0x95007d45080d,0xa70089460710,0xab0089460711,0xba0094470713,0xbe0094470714,0xbb0094470614,0xc9009e480616,0xcd009e480617,0xd1009e480618,0xd4009e480619]
  | 74 => #[0xd8009e48061a,0xdc009e48061b,0xe200a849061b,0xe000a849051c,0xe400a849051d,0xe700a849051e,0xeb00a849051f,0xee00a8490520,0xea00a8490421,0xed00a8490422,0xf000a8490423,0xf300a8490424,0xee009e480424,0xf1009e480425,0xf4009e480426,0xf8009e480427,0xeb009e480327,0xed009e480328,0xf0009e480329,0xf2009e48032a,0xf1009447032b,0xda009447022b,0xf3009447032c,0xf5009447032d,0xda008946022d,0xdc008946022e,0xdd008946022f,0xdc007d450230,0xdd007d450231,0xad007d450131,0xac0070440132,0xac0070440133,0xaa0061430133,0xab0061430134,0x610061430034,0xa9004f420135,0x4f004f420035,0x380038410036,0x380038410037,0x400037,0x400038,0x3f0038,0x3f0039,0x3e0039,0x3e003a,0x3d003a,0x3c003a,0x3c003b,0x3b003b,0x3b003c,0x3a003c,0x39003c,0x39003d,0x37003d,0x4d00052d013f,0x4000032c013f,0x2f00022b013f,0x2100012b013e,0x76000f2b023e,0x6c000d2a023e,0x62000b29023e,0x59000a29023d,0x7d001628033d,0x4b000728023d]
  | 75 => #[0x73001327033d,0x6a001127033c,0x5d000d26033c,0x52000b26033b,0x79001926043b,0x6d001525043b,0x62001225043a,0x56000e250439,0x450009240439,0x310005240438,0x5d0013240538,0x4e000e240537,0x3c0009240536,0x1d0002230536,0x230535,0x3a000a230635,0x1b0002230634,0x230633,0x230632,0x230631,0x230630,0x230730,0x240730,0x24072f,0x24072e,0x24072d,0x24082c,0x24082b,0x25082b,0x25082a,0x250829,0x250828,0x260827,0x260826,0x260926,0x270925,0x270924,0x270923,0x280922,0x290a20,0x290920,0x290a1f,0x2a0a1e,0x2a0a1d,0x2b0a1c,0x2c0b1a,0x2d0b18,0x2e0b17,0x2f0b15,0x300b14,0x310c12,0x320c10,0x340d0d,0x9d0096471009,0x11d00e8511219,0x13000f453131b,0x13d00fa54131d,0x14a010055131f,0x1520106561320,0x15f010c571322,0x1750118591425,0x182011d5a1427,0x18e01235b1429,0x19801285c152a]
  | 76 => #[0x19d01285c152b,0x1a4012d5d152c,0x1a9012d5d152d,0x1b501325e152f,0x1b801325e162f,0x1bd01325e1630,0x1c401385f1631,0x1c901385f1632,0x1cc01385f1732,0x1d001385f1733,0x1d8013d601734,0x1dd013d601735,0x1e1013d601736,0x1e6013d601737,0x1e9013d601837,0x1ee013d601838,0x1f3013d601839,0x1f8013d60183a,0x1fb013d60193a,0x200013d60193b,0x1fd01385f193b,0x20201385f193c,0x20a013b5f1a3d,0x208013b5e1a3d,0x20501325e193d,0x206013b5d1a3d,0x20b013b5d1a3e,0x20b01445c1b3e,0x20e01445b1b3f,0x20c01445a1b3f,0x208014d571c3f,0x205014c561c3f,0x2080155561d3f,0x2060154551d3f,0x1fb0153531d3e,0x1f90152521d3e,0x1f30159511e3d,0x1f10158501e3d,0x1e801564f1e3c,0x1e501554e1e3c,0x1e301544d1e3c,0x1dd01534d1e3b,0x1df015a4d1f3b,0x1dd01594c1f3b,0x1d701584c1f3a,0x1d401564b1f3a,0x1d101554a1f3a,0x1cb01534a1f39,0x1c20150491f38,0x1c10154482038,0x1b80150472037,0x1b1014e472036,0x1ae014c462036,0x1a8014a462035,0x1a50148452035,0x19e0145452034,0x19b0143442034,0x19d0147442134,0x1970144442133,0x1930142432133,0x18d013f432132,0x1830139422131,0x17c0136422130,0x1790133412130]
  | 77 => #[0x172012f41212f,0x16d012f41222e,0x169012c40222e,0x162012840222d,0x15e01243f222d,0x15701203f222c,0x150011c3f222b,0x14c01183e222b,0x14501133e222a,0x13d010f3e2229,0x13f01113e2329,0x13301083d2328,0x12c01033d2327,0x12400fe3d2326,0x11800f43c2325,0x11000ee3c2324,0x10900e93c2323,0xfb00dd3b2322,0xfd00df3b2422,0xf500d93b2421,0xed00d33b2420,0xe500cc3b241f,0xdd00c63b241e,0xd400bf3b241d,0xc500b13a241c,0xbc00a93a241b,0xb400a33a251a,0xab009b3a2519,0xa200933a2518,0x98008b3a2517,0x8e00823a2516,0x8300783a2515,0x78006e3a2514,0x6d00643a2513,0x6200593a2612,0x4900433b260f,0x3800333b260e,0x21001c3b260d,0x3b260c,0x3b260b,0x3c2708,0x3d2704,0x3e2701,0x390039412a02,0x5c005b422b05,0x750073432b07,0xa0009c452b0b,0xb300ae462b0d,0xc700c0472c0f,0xd300cc482c10,0xd900d1482c11,0xe500dc492c12,0xf600ec4a2c14,0x10700fa4b2c16,0x11201044c2c17,0x12e011c4e2d1a,0x13e012a4f2d1c,0x1480132502d1d,0x152013a512d1e,0x158013f512d1f,0x1610146522d20,0x16c0150532e21,0x1740156542d22,0x1750157542e22]
  | 78 => #[0x1880166562e24,0x18e016a562e25,0x1970171572e26,0x1a00177582e27,0x1b00182592e29,0x1b401865a2f29,0x1ba018a5a2f2a,0x1c2018e5b2e2b,0x1c301905b2f2b,0x1cc01965c2f2c,0x1d5019c5d2f2d,0x1dd01a15e2f2e,0x1e601a65f2f2f,0x1ef01ab602f30,0x1f901b3613031,0x20201b8623032,0x21301c1643034,0x21b01c5653035,0x22401c9663036,0x22a01cb663037,0x23201ce673038,0x26f01f06c343f,0x26701ee6b343e,0x25e01eb6a343d,0x26001ef6a353d,0x25701ec69353c,0x24f01e868353b,0x24601e567353a,0x23b01df653539,0x23501dd653538,0x23401de643638,0x22b01d9633637,0x22501d7633636,0x22201d5623636,0x21a01d0613635,0x21101cb603634,0x20a01c7603633,0x20801c55f3633,0x1ff01c05e3632,0x1f601ba5d3631,0x1ed01b45c3630,0x1e601b05c362f,0x1e501b05b372f,0x1de01ac5b372e,0x1db01a95a372e,0x1d501a55a372d,0x1cc019f59372c,0x1c2019858372b,0x1b9019157372a,0x1b00189563729,0x1a60182553728,0x19c017b543727,0x1960176543726,0x1930173533726,0x18c016e533725,0x1860169533724,0x1830167523824,0x17d0163523823,0x179015e513723,0x173015a513822,0x1690152503821,0x15f01494f3820,0x15401404e381f,0x14301324d381d]
  | 79 => #[0x13d012c4d381c,0x13201234c381b,0x10a00ff493817,0xf800ef483815,0xe600de473913,0xd200cc463911,0xb000ac44390e,0xa900a544390d,0x93009043390b,0x7a0078423909,0x730071423908,0x570056413906,0x1800173e3a07,0x5400513d3a0c,0x61005d3d3a0d,0x6c00683d3a0e,0x7800733d3a0f,0x82007d3d3a10,0x8d00873d3b11,0x9700913d3b12,0xa1009a3d3b13,0xaa00a23d3b14,0xb300ab3d3b15,0xbd00b33d3b16,0xc600bc3d3b17,0xce00c43d3b18,0xde00d23e3b19,0xe600da3e3b1a,0xef00e13e3b1b,0xf700e93e3b1c,0xff00f03e3b1d,0x10d00fd3f3b1e,0x11501043f3b1f,0x11d010a3f3b20,0x12a0116403b21,0x132011d403b22,0x13a0123403b23,0x146012e413b24,0x14e0135413c25,0x156013c413c26,0x15a013f423c26,0x1620146423c27,0x169014c423c28,0x16d014f433c28,0x1750155433c29,0x17c015b433c2a,0x180015e443c2a,0x1870164443c2b,0x192016d453c2c,0x1990173453c2d,0x1a4017b463c2e,0x1af0184473c2f,0x1b60189473c30,0x1b9018c483c30,0x1c10191483c31,0x1c40194493c31,0x1cb0199493c32,0x1d501a14a3c33,0x20b01c8503d38,0x21301cd503d39,0x21501cf513d39,0x21f01d5523d3a,0x22901db533d3b,0x22b01dd543d3b]
  | 80 => #[0x23501e3553d3c,0x23701e5563d3c,0x24101eb573d3d,0x24301ed583d3d,0x24f01f45a3d3e,0x25101f55b3d3e,0x25e0202633e3d,0x2590201643e3c,0x25301fe643e3b,0x24c01fa643e3a,0x24501f7643e39,0x23f01f4643e38,0x23801f0643e37,0x22f01eb633e36,0x22801e7633e35,0x22201e3633e34,0x3a3d07,0x90007353d0e,0x170010343d10,0x230019333d12,0x2e0021323d14,0x3b002b303d17,0x47003d2f3d19,0x1fe01ae3a3a3f,0x20201b03b3a3f,0x20501b33c3a3f,0x20001b13d3a3e,0x20301b33e3a3e,0x1fe01b13f3a3d,0x20101b4403a3d,0x1fb01b144393b,0x1f701af45393a,0x1ef01aa453939,0x1f201ad463939,0x1ea01a8463938,0x1ed01aa473938,0x1e601a6473937,0x1e101a4483936,0x1da019f483935,0x1d1019b4a3933,0x1ca01964a3932,0x1c601944b3931,0x1c501924b3831,0x1be018d4b3830,0x1b701884b382f,0x1b301864c382e,0x1ac01814c382d,0x1a5017c4c382c,0x19e01774c382b,0x19701724c382a,0x19301704d3829,0x18d016b4d3828,0x18601664d3827,0x17f01614d3826,0x178015c4d3825,0x177015a4d3725,0x17201574d3824,0x16a01504d3723,0x163014b4d3722,0x15901424c3721,0x152013d4c3720,0x14c01374c371f,0x14501324c371e,0x13f012d4c371d]
  | 81 => #[0x13801274c371c,0x10800fd4a3616,0x10100f84a3615,0xf000e7493613,0xe900e2493612,0xd700d1483610,0xd100cb48360f,0xab00a846360b,0x960094453609,0x3e3500,0x3b3404,0x35340d,0x33340f,0x333310,0xa00062a331b,0xe000929331c,0x13500f4122e3d,0x13200f0122d3d,0x14000fc122e3e,0x13d00f8122d3e,0x14d0105132d3f,0x158010e162c3f,0x15a010e172b3f,0x159010f192b3e,0x15e01131a2b3e,0x153010c1a2b3d,0x15801101b2b3d,0x155010c1b2a3d,0x15001091c2a3c,0x155010e1d2a3c,0x150010b1e2a3b,0x154010f1f2a3b,0x14b01081f2a3a,0x14f010c202a3a,0x14d010920293a,0x1480106212939,0x14d010a222939,0x1430103222938,0x1480108232938,0x13e0101232937,0x1430105242937,0x13f0103252936,0x13c00ff252836,0x13a0100262935,0x13800fd262835,0x13300fb272834,0x13800ff282834,0x12f00f9282833,0x13400fd292833,0x12b00f6292832,0x12700f42a2831,0x12c00f92b2831,0x12300f22b2830,0x11d00ed2c272f,0x12200f22d272f,0x11900eb2d272e,0x11e00f02e272e,0x11500e92e272d,0x11200e72f272c,0x10e00e630272b,0x10500de30272a,0x10900e131262a,0x10000da312629,0x10600e0322629]
  | 82 => #[0xfd00d9322628,0xfa00d7332627,0xf100d0332626,0xf700d6342626,0xee00cf342625,0xec00ce352624,0xe100c4352523,0xe900cd362623,0xe000c5362622,0xd600bc362521,0xdc00c2372521,0xd400bb372520,0xd200bb38251f,0xc900b338251e,0xc700b339251d,0xbe00ab39251c,0xbd00a939241c,0xc600b33a251c,0xbd00ab3a251b,0xb300a23a241a,0xa9009b3b2418,0xa9009b3c2417,0xa000943c2416,0x97008c3c2415,0x98008d3d2414,0x8f00853d2413,0x86007d3d2412,0x85007c3d2312,0x87007f3e2311,0x7e00763e2310,0x75006e3e230f,0x6600623f230c,0x5d00593f230b,0x5300503f230a,0x53004f3f220a,0x240024402203,0x1a0019402202,0x190019402102,0xe000e402101,0x402100,0x3e2006,0x1c00193d200a,0x31002d3d200b,0x4600403c1f0e,0x4e00473b1f10,0x5b00533b1f11,0x65005a3a1f13,0x7000653a1f14,0x6d0061391e15,0x79006b391e16,0x780069381e17,0x830073381e18,0x830072371e19,0x8e007b371e1a,0x8e007a361e1b,0x990084361e1c,0x970081361d1c,0x970081351d1d,0xa2008a351d1e,0x980080341d1e,0xa30089341d1f,0xa40089331d20,0xaf0092331d21,0xb00092321d22]
  | 83 => #[0xb20093311d23,0xb00090311c23,0xba0098311c24,0xbc0098301c25,0xb400912f1c25,0xbe00992f1c26,0xc1009a2e1c27,0xcb00a22e1c28,0xc3009b2d1c28,0xcd00a22d1c29,0xc6009c2c1c29,0xcd009f2c1b2a,0xd000a02b1b2b,0xc8009a2a1b2b,0xd300a22a1b2c,0xd600a3291b2d,0xd900a4281b2e,0xdc00a5271b2f,0xd800a1271a2f,0xdc00a2261a30,0xe600a9261a31,0xdf00a3251a31,0xe300a5241a32,0xe600a6231a33,0xe200a1231933,0xea00a8221a34,0xe600a2221934,0xdf009d211934,0xe900a4211935,0xe3009e201935,0xed00a5201936,0xe700a01f1936,0xf100a71f1937,0xeb00a11e1937,0xe6009c1e1837,0xea009d1d1838,0xee009f1c1839,0xe700991b1839,0xf200a01b183a,0xeb009b1a183a,0xf600a21a183b,0xea009619173b,0xe8009317173c,0xec009516173d,0xe6008e16163d,0xdf008815163d,0xdd008513163e,0xd6007d13153e,0xe8008c13163f,0xd3007a11153f,0xc4006c10143f,0xbb006310133f,0x210d28,0x220d27,0x250c23,0x260c22,0x270b21,0x2a0b1d,0x2b0b1c,0x2e0a18,0x2f0a17,0x330912,0x35090f,0x38080b]
  | 84 => #[0x39080a,0x57004f420606,0x6a0061430508,0x8e007d45040d,0xa00089460410,0xa30089460411,0xb10094470413,0xb40094470414,0xb00094470314,0xbc009e480316,0xbf009e480317,0xc2009e480318,0xc5009e480319,0xbb009e480219,0xc7009e48031a,0xca009e48031b,0xc500a849021b,0xc700a849021c,0xc900a849021d,0xcb00a849021e,0xcd00a849021f,0xcf00a8490220,0xae00a8490121,0xae00a8490122,0xaf00a8490123,0xaf00a8490124,0xad009e480124,0xae009e480125,0x9e009e480025,0xae009e480126,0x9e009e480027,0x9e009e480028,0x9e009e480029,0x9e009e48002a,0x94009447002b,0x94009447002c,0x94009447002d,0x89008946002d,0x89008946002e,0x89008946002f,0x7d007d450030,0x7d007d450031,0x700070440032,0x700070440033,0x610061430033,0x8c000d36013e,0xbd001c36023e,0xb9001b35023e,0xb4001b34023e,0xb7001b34023f,0xb2001a33023f,0xac001932023f,0xc8002731033f,0xc3002630033f,0xbd00252f033f,0xcb00302d043f,0xc5002e2c043f,0xbe002d2b043f,0xb8002c2b043e,0xce00392b053e,0xc700372a053e,0xc1003529053e,0xba003429053d,0xcc004129063d]
  | 85 => #[0xc6003e28063d,0xbf003b27063d,0xb7003927063c,0xb0003626063c,0xa8003426063b,0xb8004026073b,0xb0003d25073b,0xa8003925073a,0x9f0036250739,0xa6003e240839,0x9c003a240838,0x920035240837,0x870030240836,0x7c002a230836,0x6f0024230835,0x7f0030230935,0x720029230934,0x640022230933,0x530019230932,0x54001c230a31,0x1e0004230930,0x3f0011230a30,0x53001c240a30,0x3e0011240a2f,0x1c0004240a2e,0x240a2d,0x240b2c,0x240b2b,0x250b2b,0x250b2a,0x250b29,0x250b28,0x260b27,0x260b26,0x260c26,0x270c25,0x270c24,0x270c23,0x280c22,0x280d22,0x290d20,0x290d1f,0x2a0d1e,0x2a0d1d,0x2b0d1c,0x2d0e18,0x2e0e17,0x2f0e15,0x300f14,0x310f12,0x320f10,0x34100d,0x9e0099471309,0x12100f9511519,0x141010b54161d,0x14e010f55161f,0x1570111561620,0x1640113571622,0x17b011d591725,0x188011e5a1727,0x19401235b1729,0x19e01285c182a,0x1a301285c182b,0x1ab012d5d182c]
  | 86 => #[0x1b0012d5d182d,0x1bd01325e182f,0x1bf01325e192f,0x1c401325e1930,0x1cc01385f1931,0x1d101385f1932,0x1d8013b5f1a33,0x1dd013d601934,0x1e0013d601a34,0x1e5013d601a35,0x1ea013d601a36,0x1ef013d601a37,0x1f10144601b37,0x1f70144601b38,0x1fc0145601b39,0x2010145601b3a,0x204014e601c3a,0x209014e601c3b,0x206014e5f1c3b,0x20b014e5f1c3c,0x211014e5f1c3d,0x20e014e5e1c3d,0x21101565e1d3d,0x20f01565d1d3d,0x21401565d1d3e,0x21201565c1d3e,0x213015e591e3f,0x210015e581e3f,0x20e0165561f3f,0x20c0164551f3f,0x2040163541f3e,0x204016953203e,0x201016952203e,0x1f9016751203d,0x1f6016650203d,0x1f9016d50213d,0x1f0016a4f213c,0x1ee01694e213c,0x1eb01684d213c,0x1e501664d213b,0x1e201654c213b,0x1dc01644c213a,0x1db01684b223a,0x1d901664a223a,0x1d201644a2239,0x1c90160492238,0x1c6015e482238,0x1bd015a472237,0x1b8015c472336,0x1b5015a462336,0x1af0157462335,0x1ab0155452335,0x1a50152452334,0x1a20150442334,0x19b014d442333,0x198014a432333,0x1910147432332,0x193014a432432,0x1890144422431,0x1820140422430,0x17e013e412430,0x178013a41242f,0x171013641242e,0x16d013240242e]
  | 87 => #[0x166012e40242d,0x162012b3f242d,0x15d01293f252c,0x15401223f242b,0x15101203e252b,0x14a011c3e252a,0x14301173e2529,0x136010d3d2528,0x12f01083d2527,0x12801033d2526,0x12901053d2626,0x11c00fb3c2625,0x11300f33c2524,0x11500f53c2624,0x10d00ef3c2623,0x10000e33b2622,0xf800dd3b2621,0xf000d73b2620,0xe800d03b261f,0xdf00c93b261e,0xd800c43b271d,0x9000843a2716,0x9100863a2816,0x87007c3a2815,0x7c00723a2814,0x7000683a2813,0x64005c3a2812,0x4b00463b280f,0x3b00363b280e,0x2600223b290d,0x3b290c,0x3b280b,0x3c2908,0x3d2904,0x3e2a01]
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
  k < 5603 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5600 : ∀ i : Fin 3, validPacked (5600+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5603) : validPacked i := by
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
  have hh := validCert_5600 ⟨i-5600,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨293,36,384,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150014001300130012001100110010000f000f000e000d000c000c000b,0x2400230022002200210020001f001e001d001c001b001a0019001800180017,0x2f002f002e002e002d002c002b002b002a0029002800270027002600260025,0x39003900380038003700370037003600360035003400330032003100310030,0x4600450045004400430042004200410040003f003f003e003d003c003b003a,0x5200510050004f004f004e004d004d004c004c004b004b004a004900480047,0x58005800570057005700570056005600550055005500540054005300530052,0x5c005c005a005a005b005a005a005a005a0059005900590059005900590058,0x5e005e005d005d005d005d005d005d005d005d005d005c005c005c005c005c,0x6300630062006100610061006100610060005f005f005f005f005f005f005e,0x6a006900680067006600660066006500650065006500640064006400640063,0x74007300730072007200710070006f006e006e006e006d006d006c006c006b,0x7f007e007e007d007d007c007c007b007b007a007900780077007700760075,0x8d008d008c008b008a00890088008700870086008500840083008200810080,0x99009800980097009700960096009500940093009200910090008f008f008e,0xa600a600a500a400a300a200a100a0009f009e009d009c009c009b009b009a,0xb200b100b000af00af00ae00ae00ad00ac00ab00ab00aa00a900a900a800a7,0xbd00bc00bb00bb00ba00b900b900b800b700b600b600b600b500b400b400b3,0xc800c700c700c600c600c500c400c400c300c200c200c100c000bf00be00bd,0xd500d400d300d200d100d000cf00ce00ce00cd00cc00cc00cb00ca00ca00c9,0xdf00de00de00dd00dd00dc00dc00db00da00da00d900d800d700d600d600d5,0xe900e800e700e700e600e600e500e500e400e400e300e200e100e000e000e0,0xf300f200f100f100f100f000f000ef00ef00ee00ee00ed00ec00eb00ea00ea,0xfd00fd00fc00fc00fb00fb00fb00fa00fa00f900f800f800f700f600f500f4,0x10701060105010501040103010301020101010101000100010000ff00ff00fe,0x110010f010f010e010e010d010d010c010c010c010b010b010a010901080107,0x114011401130113011301130112011201120112011101110111011001100110,0x11a011a01190119011701170118011701170116011601160115011501140114,0x11f011f011e011e011e011e011d011c011d011c011b011b011b011b011b011a,0x12501250125012401240124012301230121012201210120012001200120011f,0x12e012d012d012c012b012a012a012901290128012801270127012701260126,0x13a01390139013801380137013601350134013301330132013101310130012f,0x148014701460145014401430142014101400140013f013e013d013c013c013b,0x153015301520152015101500150014f014e014e014d014c014b014a014a0149,0x16101610160015f015e015d015c015c015b015a015901580157015601550154,0x16e016d016c016b016a01690169016901680167016701660165016401630162,0x17a01790179017801780177017601750174017301730172017101700170016f,0x18501840183018301820181018101800180017f017e017e017d017c017c017b,0x18f018f018e018e018d018c018c018b018a0189018801880187018601860185,0x199019801980197019601950195019401940193019301920192019101910190,0x1a301a301a101a201a101a0019f019e019d019c019c019b019b019a019a019a,0x1aa01aa01a901a901a901a801a701a701a601a601a601a501a501a401a401a4,0x1b201b101b001b001af01ae01ae01ae01ad01ad01ac01ac01ab01ab01ab01aa,0x1ba01b901b901b801b801b801b701b701b701b601b501b401b401b301b301b2,0x1c001c001bf01bf01bf01be01be01bd01bd01bd01bd01bc01bc01bb01bb01bb,0x1c701c701c601c601c501c501c501c401c301c301c201c201c101c101c101c0,0x1d101d001d001cf01cf01ce01ce01cd01cd01cc01cb01ca01c901c901c901c8,0x1d901d801d801d701d601d601d601d501d501d501d401d301d301d201d101d1,0x1e201e101e001df01de01de01de01dd01dd01dc01dc01db01da01da01da01d9,0x1eb01eb01ea01ea01e901e901e801e801e701e701e601e601e501e501e401e3,0x1f501f401f301f301f201f101f101f001f001ef01ef01ee01ed01ed01ed01ec,0x1ff01ff01fe01fe01fd01fc01fc01fb01fa01fa01f901f901f801f701f701f6,0x20c020b020b020a020902080207020602050204020402030202020102010200,0x219021902190218021702160215021402130212021202110210020f020e020d,0x2250224022302220221022102200220021f021e021d021d021c021b021b021a,0x233023202310230022f022e022d022c022b022a022902290228022702270226,0x2410240023f023e023d023c023b023b023a0239023802370236023502340234,0x250024f024e024d024c024c024b024a02490248024702460245024402430242,0x25b025a02590259025802570257025602560255025402530252025102510250,0x2670266026602650264026302620262026102600260025f025e025d025d025c,0x2700270026f026e026d026d026d026c026b026b026b026a0269026802680268,0x274027502740274027402730273027302730273027202720272027102710270,0x278027802780278027802760276027602760276027602770276027502750274,0x27e027d027d027c027b027b027b027b027b027a027a027a027a027a02790278,0x286028502850285028402840283028202820282028102800280027f027e027e,0x28f028f028e028d028c028b028b028a028a0289028902880287028702860286,0x29b029a029a029902980298029702960295029502940293029202910290028f,0x2a802a702a702a602a602a502a402a302a202a102a0029f029f029e029d029c,0x2b502b402b302b202b102b102b002af02ae02ad02ac02ac02ab02aa02a902a8,0x2c102c002bf02be02bd02bc02bc02bb02ba02ba02ba02b902b802b702b602b5,0x2cd02cc02cc02cb02ca02c902c802c702c702c602c602c502c402c302c302c2,0x2d802d702d702d602d502d502d402d302d202d202d102d102d002cf02cf02ce,0x2e102e002df02de02dd02dc02dc02db02db02da02d802d802d902d902d902d9,0x2f002ef02ee02ed02ec02eb02ea02e902e902e802e702e602e502e402e302e2,0x2fc02fb02fa02f902f802f802f702f602f502f402f402f302f202f202f102f1,0x308030703070306030503040303030203010300030002ff02fe02fe02fd02fd,0x31403140313031203110310030f030e030d030d030c030c030b030b030a0309,0x31f031e031d031c031b031a031a031903190318031803180317031603150315,0x32a032a03290328032703270326032503250324032403230322032203210320,0x332033203320331033103300330032f032f032e032d032c032b032b032b032a,0x339033903380338033703370337033703360335033503350334033403330333,0x33c033c033c033c033c033c033b033a033a033a033a033a033a033a033a0339,0x342034103410341034103400340033f033f033f033d033d033e033d033d033c,0x34a034903490348034603470346034603450344034403440343034303420342,0x353035303530352035103500350034f034e034e034d034c034c034c034b034a,0x35f035e035d035c035b035a035a035903590358035703560356035503540354,0x36a036903690368036803670367036603660365036403630362036103610360,0x37703760375037403730373037203710370036f036e036d036c036c036b036b,0x384038303830382038103810380037f037e037d037c037b037a037a03790378,0x393039203910390038f038e038d038c038b038b038a03890388038703860385,0x39e039d039d039c039b039a039a039903970398039703960396039503940394,0x3ab03aa03a903a803a703a603a603a503a403a303a203a103a103a0039f039f,0x3b803b703b703b603b603b503b403b303b203b103b003af03ae03ad03ac03ac,0x3c303c203c203c103c003bf03be03be03bd03bc03bc03bb03bb03ba03b903b9,0x3cd03cc03cc03cc03cb03ca03ca03c903c803c703c603c503c503c403c403c3,0x3d903d903d803d803d703d603d503d403d403d303d203d203d103d003cf03ce,0x3e403e303e203e103e103e003df03df03de03dd03dc03dc03db03da03da03da,0x3ed03ec03ec03eb03eb03eb03ea03e903e903e803e703e703e603e603e503e4,0x3f603f503f503f403f303f303f303f203f203f103f103f003ee03ef03ee03ed,0x3fb03fb03fb03fa03fa03fa03f903f903f803f803f803f703f703f703f603f6,0x4000400040003ff03ff03ff03ff03fe03fe03fe03fe03fd03fd03fc03fc03fc,0x404040404040403040304030403040304020402040204020401040104010401,0x40a040a040a0409040904090409040804080407040704070406040604050405,0x4130413041204110410040f040f040e040e040d040d040c040c040c040b040b,0x41e041d041d041c041b041a0419041904180418041704170416041504140414,0x42a04290429042804270427042604260425042404240423042204210420041f,0x43604350434043304320432043104300430042f042e042d042c042c042b042a,0x4430442044204410440043f043e043d043c043c043b043a0439043804380437,0x45204510450044f044e044e044d044c044b044a044904480447044604450444,0x460045f045e045e045d045c045b045a04590458045704560455045404530453,0x46d046c046b046a046a04690468046704660465046504640463046204610461,0x47a047904790478047804770476047504740473047204710470046f046f046e,0x48604850484048304820481048104800480047f047e047e047d047c047b047b,0x4900490048f048e048e048d048c048b048a0489048904880488048704870486,0x498049804970496049604950495049504950494049404930493049204910491,0x49e049d049d049d049d049b049c049b049b049a049a049a049a049904990499,0x4a404a404a304a204a204a204a204a104a104a104a104a104a104a0049f049e,0x4a904a904a904a804a804a804a704a704a704a604a604a604a604a504a404a4,0x4b204b204b104b004b004b004af04ae04ad04ad04ac04ab04ab04aa04aa04a9,0x4bb04bb04bb04ba04ba04b904b804b704b604b604b604b504b504b404b304b3,0x4c504c504c404c304c204c104c104c104c004c004bf04be04be04bd04bd04bc,0x4d004cf04ce04cd04cc04cc04cc04cb04cb04ca04c904c904c804c704c604c5,0x4db04da04da04d904d804d704d604d504d504d404d404d304d204d204d104d1,0x4e704e604e604e504e504e404e404e304e204e104e004df04de04de04dd04dc,0x4f304f204f104f004ef04ef04ee04ee04ed04ec04eb04ea04e904e904e804e8,0x4ff04fe04fe04fd04fc04fb04fa04f904f804f804f704f604f604f504f504f4,0x50905090508050705070506050505040503050205010501050004ff]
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

def localPhase1 : Phase := ⟨329,37,384,64⟩
def refs1 : Array ℕ := #[0xb000a00090009050c00070007050b000500040004050a0002000200010000,0x5130015001405120013051105100011050f000f000f050e000d050d050d000b,0x51a0024051905190518002005170516001d001d001b001b0515051405140017,0x523002f0522052205210520002c002c002a051f051e051d051d051c051c051b,0x52c0039052b052b052a052a0037052900360528052705260525052405240030,0x47053200450045053100430043004100410530003f003f052f052e052d003b,0x530051005000500050004e004e004e004c004c004c004c004a004a05330047,0x59005800570057005700570057005600550055005500550055005300530053,0x5d005d005a005a005a005a005a005a005a0059005900590059005900590059,0x5f005f0534005d005d005d005d005d005d005d005d005d005d005d005d005d,0x53705370062053605360536053600610061053505350535005f005f005f005f,0x53c006a053b053a006700670067053905390539053905380538053800640537,0x5450544054405430542054100710540006f006f006f053f053e053d006c006c,0x80054e054e054d054d054c054c054b054a0549007a05480078007805470546,0x55905590558008c0557008a055605550554055300860552008405510550054f,0x563056200980561009705600560055f055e0093055d055c0091055b055b055a,0x56b00a600a500a500a3056a056900a005680567009d05660566056505650564,0xb200b100b000af00af057000ae00ad056f056e00ab00aa056d00a900a8056c,0x57100bc00bb00bb00ba00b900b900b800b700b600b600b600b500b400b400b3,0x5770576057605750575057405730573057200c200c200c100c000bf00be0571,0x5830582058105810580057f057e057d057d057c057b057b057a057905790578,0x58c058b058b058a058a05890589058805870587058605860585058405840583,0x59705970596059605950595059405930592059205910590058f058e058e058d,0x5a105a0059f059f059f059e059e059d059c059b059b059a0599059805980598,0x5ac05ac05ab05ab05aa05a905a905a805a705a605a505a500f905a405a305a2,0x5b305b205b2010805b105b005b005b005af05af05af05ae05ae05ad05ad05ad,0x112011101110111011005b705b705b605b605b6010d010d010d05b405b505b4,0x5b805b801150115011501150114011401140114011301130113011201120112,0x5be05be05be05be05bd05bd05bc05bb05bb05ba05ba05ba05b905b805b805b8,0x5c305c305c205c205c205c205c105c105c105c105c005c005c005c005bf05be,0x12505c805c805c705c705c705c605c6012205c505c505c405c405c405c405c3,0x12e012d012d05cc012b012a012a05cb05cb0128012805ca05ca05ca05c905c9,0x13a013901390138013801360136013501330133013305ce01310131013005cd,0x148014701460144014401420142014101400140013f013e013d013c013c013b,0x153015301520152015101500150014f014e014e014d014c014c014a014a0149,0x16101610160015f015e015d015c015c015b015a015901580157015601550154,0x16e016d016c016b016a01690169016901680167016701660165016401630162,0x5d1017901790178017801770176017501740173017305d001710170017005cf,0x5d70184018305d6018205d505d5018005d4017f017e05d3017d05d205d2017b,0x5de05de05dd05dd018d05dc05dc018a018a05db05da05da05d905d805d80185,0x5e705e605e605e505e505e405e405e305e305e205e205e105e105e005e005df,0x5ee05ee05ed05ed05ed05ec05ec05eb05eb05ea05ea05e905e905e805e805e8,0x5f605f605f505f505f505f405f305f305f205f205f205f105f105f005ef05ef,0x5ff05fe05fd05fd05fc05fc05fb05fb05fa05fa05f905f905f805f805f805f7,0x1bd060506040604060306030603060301b906020602060106010600060005ff,0x1c301c201c201c201c101c101c101c001c001bf01bf01bf01be01be01be01bd,0x60a060a060a060a0609060901c701c706080607060706070606060601c301c3,0x613061206110611061106100610060f060d060e060d060c060c060c060b060b,0x61b061a061a061a061906190619061806170617061606160615061406140613,0x622062306220621062006200620061f061f061e061e061e061d061d061d061c,0x62c062c062b062b062a062a0629062906280628062706270626062606250624,0x6360635063406340633063206320631063106300630062f062e062e062e062d,0x1ff01ff063d063d063c01fc01fc063b063a063a0639063901f8063806380637,0x643020b020b0642020902080207020502050204064106400202063f063f063e,0x644021902190218021702160215021402130212021202110210020e020e020d,0x2250224022302220221022102200220021f021e0645021d021c021b021b021a,0x233023206490230022f022e022e022c022b0648064702290228064602270226,0x24102400240023e023d023c023c023b064a0239023902370236023502350234,0x250024f024e024d024c024c024b024a02490248024702460245024402430242,0x25b025a02590259025802570257025602560255025402530252025102510250,0x2670266026602650264026302620262026102600260025f025e025d025d025c,0x2700270026f026e026d026d026d026c026b026b026b026a0269026802680268,0x64c064d064c064c064c064b064b064b064b064b027102710271027102710270,0x279027902790279027902790278027802780278027802780276064d064d064c,0x6500650027e064f064f064f027c027c027c027c027c027b027b027b064e064e,0x657065606560655065506550654065402830283028306530652065206510650,0x66106600660065f065e065d065c065c028b065b065b065a0659065906580658,0x66b066a066a0669066806670667066606650665066406640663066306620661,0x676067506740673067306720672067106710670066f066e066d066d066c066c,0x6840683068206810680067f067e067e067d067d067c067b067a067906780677,0x68f02c1068e068d068c068b068b068a06890688068806870686068506850684,0x69902cc02cc02cb069806970696069502c70694069406930692069106910690,0x69e069d069d069c02d502d502d402d302d202d202d102d102d0069b069b069a,0x2e102e002e006a002dd02dc02dc02db02db02da02d802d802d902d902d9069f,0x6a702ef02ef06a606a502eb02eb06a406a402e802e706a306a206a102e302e2,0x6b206b106b006af06ae06ae06ad02f706ac06ab02f406aa06a902f206a806a8,0x6be06bd06bc06bc06bb06ba06b906b806b806b706b706b606b506b506b406b3,0x6c906c906c806c806c706c706c606c506c406c406c306c206c106c006bf06bf,0x6d306d206d106d106d006d006d006cf06cf06ce06ce06cd06cc06cb06ca06ca,0x6dc06dc06dc06db06da06da06d906d9032606d806d806d706d606d506d506d4,0x6e206e106e106e106e106e006e006e00330033006df06de06de06de032c06dd,0x33a033a06e506e506e503380338033806e406e406e403360336033606e306e3,0x6e706e706e706e706e706e706e606e6033b033b033b033b033b033b033b033b,0x342034103410341034103400340033f033f033f033d033d033d033d033d06e7,0x34a034903490348034603470346034603450344034403440343034303420342,0x353035303530352035103500350034f034e034e034d034c034c034c034b034a,0x35f035e035d035c035b035a035a035903590358035703560356035503540354,0x6ea03690369036803680367036706e9036606e8036403630362036103610360,0x378037606ef037406ee037306ed03710371036f036f036d06ec036c06eb036b,0x6f303830383038206f203810380037f037f037d037c037b06f1037a06f00378,0x393039203910390038f038e038e038c06f5038b06f403890389038703860385,0x39e039d039d039c039b039a039a039903970398039703960396039503940394,0x6f903aa03a903a806f803a603a603a503a303a303a203a106f703a0039f06f6,0x7030702070207010701070006ff06fe03b206fd06fc06fb03ad03ad03ac06fa,0x70f070e070e070d070c070b070a070a07090708070807070707070607050704,0x719071807180718071707160716071607150714071307120712071107110710,0x724072307220722072207210720071f071f071e071e071e071d071c071b071a,0x72d072c072b072b072a07290729072807270727072607260726072507250725,0x7380737073707360736073507340734073307330732073107310730072f072e,0x3f803f803f803f7073f073e073e073e073d073d073d073c073b073a07390739,0x74003fd03fd03fd03fc03fc03fc03fc03fb03fb03fa03fa03fa03f903f903f9,0x747074607460745074507440744074407430743074307420741074107410740,0x74d074d074d074c074b074b074b074b074a0749074907490748074707470747,0x75407540754075307520752075207510751075007500750074f074f074e074e,0x75d075d075c075b075a07590759075807580757075707560756075607550755,0x767076607660765041a0764076307630762076207610760075f075f075e075e,0x77104290770076f0427076e076d076d0425076c076c0422076b076a07690768,0x77704350434077604320775043107740774042f0773042d042c0772042b0771,0x4430442044204410440077a043e043d043c0779043b043a0439043807780437,0x45204510450044f044e044e044d044c044b044a044904480447044604450444,0x460045f045e045e045d077b045b045a04590458045704560455045404530453,0x46d046c046b046a046a04690468046704660465046504640463046204610461,0x47a077f077f0478077e04770476077d04740472047204710470046f077c046e,0x784048507830482048207820782048004800781047e047e047c047c047b0780,0x78b078b048e078a078a07890788048a048a0787078707860786048707850784,0x79307930792079107910790079007900790078f078f078e078e078d078c078c,0x79a079907990799079807960797079607960795079507950795079407940794,0x7a007a0079f079f079f079f079f079e079d079d079d079d079c079b079a079a,0x4ac04ac04ac04aa04aa04aa07a207a207a207a207a107a107a104a707a007a0,0x7aa07a907a807a807a707a707a707a607a607a407a507a404ae07a307a307a3,0x7b107b007b007af07ae07ae07ad07ad07ac07ac07ac07ac07ab07ab07aa07aa,0x7ba07ba07b907b907b807b807b707b707b607b607b507b407b307b307b207b1,0x7c707c607c507c407c307c307c307c207c107c007c007bf07be07bd07bc07bb,0x7d207d107d107d107d007cf07ce07cd07cd07cc07cb07cb07ca07c907c807c8,0x7dc07db07db07da07da07d907d907d807d707d707d607d507d407d407d307d3,0x7e707e607e507e407e307e307e207e207e107e007e007df07de07de07dd07dd,0x4ff04fe07f007ef07ee07ed07ec07eb04f804f804f707ea07ea07e907e907e8,0x50907f305080507050707f2050505040503050207f107f1050004ff]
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

def localPhase2 : Phase := ⟨293,36,448,32⟩
def refs2 : Array ℕ := #[0x80007ff07fe07fd07fc07fb07fb07fa07f907f807f807f707f607f607f507f4,0x80a080908090808080808070806080608050804080408030802080108010800,0x818081708160816081508140813081208110810080f080e080d080c080c080b,0x82308230822082208210820081f081f081e081d081c081b081b081a081a0819,0x82d082d082c082c082b082b082b082a082a0829082808270826082508250824,0x83a083908390838083708360836083508340833083208310830082f082f082e,0x640841084100650065084000660066083f083f083e0068083d083c083b083b,0x848084808470847084708470846084608450845084408430843084208420064,0x84c084c084b084b084c084b084b084b084b084a0849084a084a084908490848,0x84e084e084d084d084d084d084d084d084d084d084b084c084c084c084c084c,0x853085308530852085208520852085208510850084f084f084f084f084f084e,0x85a085908590858085708570856085508550855085508540854085408540853,0x865086408630862086208610860085f085e085e085e085d085d085c085c085b,0x870086f086f086e086e086d086d086c086c086b086a08690868086808670866,0x87e087e087d087c087b087a0879087808780877087608750874087308720871,0x88a08890889088808880887088708860885088408830882088108800880087f,0x8950895089408930892089108910890088f088f088e088d088d088c088c088b,0x8a108a0089f089e089e089d089d089c089b089a089a08990898089808970896,0x8ad08ac08ab08ab08aa08a908a908a808a708a608a508a508a408a308a308a2,0x8b708b608b608b508b508b408b308b308b208b108b108b008af08ae08ae08ad,0x8c408c308c208c108c008bf08bf08be08be08bd08bc08bc08bb08ba08b908b8,0x8ce08cd08cd08cc08cc08cb08cb08ca08c908c908c808c708c608c508c508c4,0x8d808d708d608d608d508d508d408d408d308d308d208d208d108cf08d008cf,0x8e208e108e008e008e008df08df08de08de08dd08dd08dc08db08da08d908d9,0x8ec08ec08eb08eb08ea08ea08ea08e908e908e808e708e708e608e508e408e3,0x8f508f508f408f408f308f208f208f108f008f008ef08ef08ef08ee08ee08ed,0x8fd08fc08fc08fb08fb08fa08fa08f908f908f908f808f808f708f608f608f5,0x90209020901090109010901090009000900090008ff08ff08ff08fd08fe08fd,0x907090709060906090509050905090509050904090409040903090309020902,0x90c090c090b090b090b090b090a0909090a0909090809080908090809080907,0x9130912091209110911091109100910090e090f090e090d090d090d090d090c,0x91d091d091d091c091b091b091a091909190918091809170917091609150914,0x92809270927092609260925092409230922092109210920091f091f091f091e,0x936093509340933093209310930092f092e092e092d092c092b092a092a0929,0x941094109400940093f093e093e093d093c093c093b093a0939093809380937,0x94f094f094e094d094c094b094a094a09490948094709460945094409430942,0x95c095b095a0959095809570957095709560955095509540953095209510950,0x96809670967096609660965096409630962096109610960095f095e095e095d,0x9740973097209710970096f096f096e096e096d096c096c096b096a096a0969,0x97e097e097d097d097c097b097b097a09790978097709770976097509750974,0x98809870987098609850984098409830983098209820981098109800980097f,0x9920992099009910990098f098e098d098c098b098b098a098a098909890989,0x99901aa09980998099809970996099609950995099509940994099309930993,0x1b201b001b001b001af01ae01ae01ae01ad01ad01ac099b099a01ab01ab0999,0x9a109a009a0099f099f099f099e099e099e099d01b401b401b4099c099c01b2,0x9a701c009a609a609a609a509a509a409a409a409a409a309a309a209a209a2,0x1c701c701c601c601c501c501c501c401c301c301c201c201c101c101c109a7,0x9ab01d009aa09a909a909a809a801cd01cd01cd01cb01ca01c901c901c901c8,0x1d901d801d801d701d601d601d601d501d501d501d401d301d301d201d109ab,0x1e201e101e001df01de01de01de01dd01dd01dc01dc01db01da01da01da01d9,0x1eb01eb01ea01ea01e901e901e801e801e701e701e601e601e501e501e401e3,0x1f401f409ae09ae09ad09ac01f101f001f001ef01ef01ee01ed01ed01ed01ec,0x1ff01ff01fe01fe01fd01fc01fc01fb01fa01fa01f901f901f801f701f709af,0x20c020b020b09b50208020809b409b309b209b109b10203020209b002010200,0x9b909b909b909b809b709b60215021402130212021202110210020f020e020d,0x22509be022302220221022102200220021f021e09bd09bd09bc09bb09bb09ba,0x233023209c909c809c709c609c509c409c309c209c109c109c009bf09bf0226,0x9d409d309d209d109d009cf09ce09ce09cd09cc09cb0237023609ca02340234,0x9e109e009df09de09dd09dd09dc09db09da09d9024709d809d7024409d609d5,0x9eb09ea09e909e909e809e7025709e609e6025509e509e409e309e209e209e1,0x9f509f409f409f409f309f309f209f209f109f009f009ef09ee09ed09ed09ec,0x9fe09fe09fe09fd09fb09fc09fb09fa09f909f909f909f809f709f609f609f6,0xa030a030a03027502750a020a010a010a010a010a000a000a0009ff09ff09fe,0xa080a080a080a070a070a060a040a040a040a040a040a050a040a030a030a03,0xa0e0a0d0a0d0a0c0a0a0a0b0a0a0a0a0a0a0a090a090a090a090a090a090a08,0xa150a140a140a140a130a130a120a110a110a110a100a0f0a0f0a0e0a0e0a0e,0xa1f0a1f0a1e0a1d0a1c0a1b0a1a0a190a190a180a180a170a160a160a150a15,0xa2b0a2a0a2a0a290a280a280a270a260a250a240a230a220a210a200a200a1f,0xa380a370a370a360a360a350a340a330a320a310a300a2f0a2f0a2e0a2d0a2c,0xa450a440a440a430a420a420a410a400a3f0a3e0a3d0a3c0a3b0a3a0a390a38,0xa510a500a4f0a4e0a4d0a4c0a4c0a4b0a4a0a4a0a4a0a490a480a470a460a45,0x2e60a5c0a5c0a5b0a5a0a590a580a570a570a560a560a550a540a530a530a52,0xa640a630a630a620a610a610a6002de02df0a5f0a5e0a5e0a5d02e302e302e5,0xa6d0a6c0a6b0a6a0a690a680a680a670a670a660a640a640a650a650a650a65,0xa7c0a7b0a7a0a790a780a770a760a750a750a740a730a720a710a700a6f0a6e,0xa870a860a860a850a840a840a830a820a810a800a800a7f0a7e0a7e0a7d0a7d,0xa940a930a930a920a910a900a8f0a8e0a8d0a8c0a8b0a8a0a890a890a880a88,0xaa00aa00a9f0a9e0a9d0a9c0a9b0a9a0a990a990a980a980a970a970a960a95,0xaab0aaa0aaa0aa90aa80aa70aa60aa50aa50aa40aa40aa40aa30aa20aa10aa1,0xab70ab70ab60ab50ab40ab40ab30ab20ab20ab10ab00aaf0aae0aae0aad0aac,0xac00ac00ac00abf0abf0abe0abd0abc0abc0abb0abb0aba0ab90ab90ab80ab7,0xac60ac60ac60ac60ac50ac50ac50ac50ac40ac30ac20ac20ac10ac10ac10ac1,0xaca0aca0ac90ac90ac90ac90ac90ac80ac80ac80ac80ac80ac80ac80ac70ac6,0xad00acf0acf0acf0acf0ace0ace0acb0acb0acd0acb0acb0acc0acb0acb0aca,0xad70ad60ad50ad50ad40ad40ad40ad40ad30ad20ad20ad20ad10ad10ad00ad0,0xae00ae00ae00adf0ade0add0adc0adb0ada0ada0ada0ad90ad90ad90ad80ad7,0xaec0aeb0aea0ae90ae80ae70ae70ae60ae60ae50ae40ae30ae30ae20ae10ae1,0xaf70af60af60af50af50af40af30af20af20af10af10af00aef0aee0aee0aed,0xb050b040b030b020b010b010b000aff0afe0afd0afc0afb0afa0af90af80af8,0xb110b100b100b0f0b0e0b0e0b0d0b0c0b0b0b0a0b0a0b090b080b080b070b06,0xb200b1f0b1e0b1d0b1c0b1b0b1a0b190b180b180b170b160b150b140b130b12,0xb2a0b290b290b2804520b270b270b260b240b250b240b230b230b220b210b21,0xb370b360b350b340b330b320b320b310b300b2f0b2e0b2d0b2d0b2c0b2b0b2b,0xb430b420b420b410b410b400b3f0b3f0b3e0b3d0b3c0b3b0b3a0b390b380b38,0xb4d0b4c0b4c0b4b0b4a0b4a0b490b490b480b470b470b460b460b450b440b44,0xb580b570b560b560b550b540b540b530b520b510b500b4f0b4f0b4e0b4e0b4d,0xb630b630b620b620b610b600b5f0b5e0b5e0b5d0b5c0b5c0b5b0b5a0b5a0b59,0xb6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b690b680b670b660b650b640b64,0xb780b770b770b760b760b760b750b740b740b730b720b720b710b710b700b6f,0x3f603f503f503f403f303f303f303f203f203f103f10b7903ef03ef03ef0b78,0xb7b0b7b03fb0b7a0b7a03fa03f903f903f803f803f803f703f703f703f603f6,0xb820b810b810b800b800b800b800b7f0b7f0b7f0b7e0b7d0b7d0b7c0b7c0b7c,0xb880b880b880b870b870b870b860b860b850b850b850b850b830b830b840b83,0xb900b900b8f0b8e0b8e0b8e0b8e0b8d0b8d0b8c0b8b0b8b0b8a0b8a0b890b89,0xb980b980b980b970b960b960b950b940b940b930b930b920b920b920b910b91,0xba30ba30ba20ba10ba00b9f0b9e0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b990b99,0xbaf0bae0bae0bad0bac0bac0bab0baa0ba90ba80ba80ba70ba60ba50ba50ba4,0xb0e0bb90bb80bb70bb60bb60bb50bb40bb40bb30bb30bb20bb10bb10bb00baf,0xbc50bc40bc40bc30bc20bc10bc00bbf0bbe0bbe0bbd0b110bbc0bbb0bbb0bba,0xbd30bd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bca0bc903910bc80bc70bc6,0xbe00bdf0bde0bde0bdd0bdc0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd4,0xbed0bec0beb0bea0bea0be90be80be70be60be50be50be40be30be20be10be1,0xbf90bf80bf80bf70bf70bf60bf60bf50bf40bf30bf20bf10bf00bef0bef0bee,0xc050c040c030c020c010c000c000bff0bff0bfe0bfd0bfd0bfc0bfb0bfa0bfa,0xc0f0c0f0c0e0c0d0c0d0c0c0c0b0c0a0c090c080c080c070c070c060c060c05,0xc170c170c160c150c150c140c140c140c140c130c130c120c120c110c100c10,0xc1d0c1c0c1c0c1c0c1c0c1b0c1a0c1a0c1a0c190c190c190c190c180c180c18,0xc230c230c220c210c210c210c210c1f0c1f0c1f0c200c1f0c1f0c1e0c1e0c1d,0xc280c280c280c270c270c270c260c260c260c250c250c250c250c240c230c23,0xc2f0c2f0c2f0c2e0c2e0c2e0c2d0c2c0c2b0c2b0c2a0c290c290c290c290c28,0xc380c380c370c360c360c350c350c340c330c330c330c320c320c310c300c30,0xc420c420c410c400c3f0c3e0c3d0c3d0c3c0c3c0c3c0c3b0c3b0c3a0c3a0c39,0xc4b0c4a0c4a0c490c480c480c480c470c470c460c450c450c440c430c430c42,0xc560c550c540c530c520c510c510c500c500c4f0c4f0c4e0c4d0c4d0c4c0c4c,0xc620c610c610c600c600c5f0c5e0c5d0c5c0c5b0c5b0c5a0c590c590c580c57,0xc6e0c6d0c6d0c6c0c6b0c6b0c6a0c690c680c670c660c650c640c640c630c63,0xc790c780c780c770c760c750c750c740c730c730c720c710c710c700c700c6f,0x7f407f40c820c820c810c800c800c7f0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c79]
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

def localPhase3 : Phase := ⟨293,36,480,32⟩
def refs3 : Array ℕ := #[0xc8f0c8e0c8d0c8d0c8c0c8b0c8a0c890c880c870c870c860c850c850c840c83,0xc9a0c990c990c980c980c970c960c960c950c940c930c920c910c900c900c8f,0xca80ca70ca60ca60ca50ca40ca30ca20ca10ca00c9f0c9e0c9d0c9c0c9c0c9b,0xcb30cb30cb20cb20cb10cb00caf0caf0cae0cad0cac0cab0cab0caa0caa0ca9,0xcbd0cbd0cbc0cbc0cbb0cbb0cbb0cba0cba0cb90cb80cb70cb60cb50cb50cb4,0x6d0cc50cc5006e0cc4007000700cc300720cc20cc100730cc00cbf0cbf0cbe,0xcce0ccd0ccd0ccc0ccc0ccb0cca0cca0cc90cc900690cc80cc7006b0cc60cc6,0x84f084f0cd40cd40cd40cd40cd30cd30cd20cd20cd10cd00cd00ccf0ccf0cce,0xcd70cd70cd60cd60cd70cd60cd60cd60cd60cd5084e084e084e084e084e084f,0xcd90cd90cd80cd80cd80cd80cd60cd60cd60cd60cd60cd70cd70cd70cd70cd7,0xcdf0cdf0cde0cdd0cdd0cdc0cdc0cdc0cdb0cda0cda0cda0cda0cda0cda0cd9,0xce50ce40ce40ce30ce20ce20ce20ce10ce10ce10ce10ce00ce00ce00ce00cdf,0xcf00cef0cef0cee0cee0ced0cec0ceb0cea0cea0cea0ce90ce90ce80ce70ce6,0xcfb0cfa0cfa0cf90cf90cf80cf80cf70cf70cf60cf50cf40cf30cf30cf20cf1,0xd090d090d080d070d060d050d040d030d030d020d010d000cff0cfe0cfd0cfc,0x63b063a063a0d130d130d120d120d110d100d0f0d0e0d0d0d0c0d0b0d0b0d0a,0xd1b0d1b0d1a0d190d180d170d170d160d150d150d1401fe01fe063c063c01fc,0xd270d260d250d240d240d230d230d220d210d200d200d1f0d1e0d1e0d1d0d1c,0xd330d320d310d310d300d2f0d2f0d2e0d2d0d2c0d2c0d2c0d2b0d2a0d290d28,0xd3d0d3c0d3c0d3b0d3b0d3a0d390d390d380d370d370d360d350d340d340d33,0xd490d480d470d460d450d440d440d430d430d420d410d410d400d3f08ba0d3e,0xd530d520d520d510d510d500d500d4f0d4e0d4e0d4d0d4c0d4b0d4a0d4a0d49,0xd5c0d5b0d5a0d5a0d590d590d580d580d570d570d560d560d550d5408cf0d54,0x8e208e20d640d640d640d630d630d620d620d610d610d600d5f0d5e0d5d0d5d,0xd6708ec08eb0d660d6508ea08ea08e908e908e808e708e708e608e508e508e3,0xd700d700d6f0d6f0d6e0d6d0d6d0d6c0d6b0d6b0d6a0d6a0d6a0d6908ee0d68,0x8fd0d760d7608fb08fb0d750d750d740d740d740d730d730d720d710d710d70,0x90209020901090109010901090009000900090008ff08ff08ff08fd08fd08fd,0xd77090709060906090509050905090509050904090409040903090309020902,0xd7c0d7c0d7b0d7b0d7b0d7b090a0d7a0d79090909080d780d78090809080d77,0x913091309130d810d810d810d800d800d7e0d7f0d7e0d7d0d7d0d7d0d7d0d7c,0x91d091d091d091c091b091b091b091909190d820d8209170917091709140914,0x92809270927092609260925092409230922092109210920091f091f091f091e,0x936093509340933093209310930092f092e092e092d092c092b092a092a0929,0x941094109400940093f093e093e093d093c093c093b093a0939093809380937,0x94f094f094e094d094c094b094a094a09490948094709460945094409430942,0x95c0d860d85095909580d840d84095709560d83095509540953095209510950,0xd910d900d900d8f0d8f0d8e0d8d0d8c0d8b0d8a0d8a0d890d880d870d87095d,0xd980973097209720d97096f096f0d960d96096d0d950d950d940d930d930d92,0x97e097e097d097d097c097b097b097a09790978097709770976097509750d98,0x98801980987098609850984098409830983098209820981098109800980097f,0x1a301a301a101a201a101a0019f019e019d019c019c098a098a019a019a0989,0x1aa01aa01a901a901a901a801a701a701a601a601a601a501a501a401a401a4,0x1b201b101b001b001af01ae01ae01ae01ad01ad01ac01ac01ab01ab01ab01aa,0x1ba01b901b901b801b801b801b701b701b701b601b501b501b501b301b301b2,0x1c00d9901bf01bf01bf01be01be01bd01bd01bd01bd01bc01bc01bb01bb01bb,0xda00da00d9f0d9f0d9e0d9e0d9e0d9d0d9c0d9c0d9b0d9b0d9a0d9a0d9a01c0,0x1d10da501d001cf01cf01ce01ce01cc01cc01cc0da40da30da20da20da20da1,0xdae0dad0dad0dac0dab0dab0dab0daa0daa0daa0da90da80da80da70da601d1,0xdb60db60db50db4059d059d0db30db20db20db10db10db00daf0daf0daf0dae,0xdbe0dbe0dbd0dbd0dbc0dbc0dbb0dbb0dba0dba0db90db90db80db80db70db7,0xdc80dc80dc70dc70dc60dc50dc50dc40dc40dc30dc30dc20dc00dc10dc00dbf,0xdd20dd20dd10dd10dd00dcf088b0dce0dcd0dcd0dcc0dcc0dcb0dca0dca0dc9,0xddf0dde0ddd0ddc0ddb0ddb0dda0dd90dd80dd70dd70dd60dd50dd40dd40dd3,0xb600b600b600b500b40de80de700b10de60de50de50de40de30de20de10de0,0xdf60df50df40df30df20df20df10df10df00def0dee0ded0dec0deb0dea0de9,0xe040e030e020e010e000dff0dfe0dfd0dfc0dfb0dfa0dfa0df90df80df80df7,0xe120e110e100e0f0e0e0e0d0e0c0e0c0e0b0e0a0e090e080e070e060e050e05,0xe210e200e1f0e1e0e1d0e1d0e1c0e1b0e1a0e190e180e170e160e150e140e13,0xe2e0e2d0e2c0e2b0e2a0e290e280e270e270e260e250e240e230e220e220e21,0xe3a0e390e390e380e370e360e350e350e340e330e330e320e310e300e300e2f,0xe430e430e430e420e400e410e400e3f0e3e0e3e0e3e0e3d0e3c0e3b0e3b0e3b,0xe490e490e490e480e480e470e460e460e460e460e450e450e450e440e440e43,0xe4d0e4d0e4d0e4d0e4d0e4c0e4a0e4a0e4a0e4a0e4a0e4b0e4a0e490e490e49,0xe530e520e520e510e500e500e4f0e4f0e4f0e4e0e4e0e4e0e4e0e4e0e4e0e4d,0xe5b0e5a0e5a0e5a0e590e590e580e570e570e560e550e540e540e530e530e53,0xe650e650e640e630e620e610e610e600e600e5f0e5e0e5d0e5c0e5c0e5b0e5b,0xe710e700e700e6f0e6e0e6e0e6d0e6c0e6b0e6b0e6a0e690e680e670e660e65,0xe7f0e7e0e7d0e7c0e7c0e7b0e7a0e790e780e770e760e750e750e740e730e72,0xe8c0e8b0e8b0e8a0e890e880e870e860e850e840e830e830e820e810e800e7f,0xe980e970e970e960e950e940e940e930e910e920e910e900e8f0e8e0e8d0e8c,0xea30ea20ea20ea10ea00ea00e9f0e9e0e9e0e9d02ee0e9c0e9b0e9a0e9a0e99,0xeae0ead0eac0eab0eaa0eaa0ea90ea80ea70ea70ea60ea60ea50a700a6f0ea4,0xeb70eb60eb50eb40eb30eb20eb10eb00eb00ead0eae0eae0eaf0eaf0eaf0eaf,0xec50ec40ec30ec20ec10ec00ebf0ebe0ebe0ebd0ebc0ebb0eba0eb90eb90eb8,0xed10ed00ecf0ece0ecd0ecd0ecc0ecb0eca0ec90ec90ec80ec70ec70ec60ec6,0xedd0edc0edc0edb0eda0ed90ed80ed70ed60ed50ed50ed40ed30ed30ed20ed2,0xee90ee90ee80ee70ee60ee50ee40ee30ee20ee20ee10ee10ee00ee00edf0ede,0xef40ef30ef30ef20ef10ef00eef0eee0eee0eed0eed0eed0eec0eeb0eea0eea,0xf000f000eff0efe0efd0efd0efc0efb0efb0efa0ef90ef80ef70ef70ef60ef5,0xf090f090f080f070f070f060f060f050f050f040f040f030f020f020f010f00,0xf100f100f100f100f0f0f0f0f0f0f0e0f0d0f0c0f0b0f0b0f0a0f0a0f0a0f0a,0xf140f140f130f130f130f130f130f120f120f120f120f120f120f120f110f10,0xf1a0f190f190f190f190f180f170f150f150f150f150f150f160f150f150f14,0xf230f220f210f210f200f200f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f1a,0xf2c0f2c0f2c0f2b0f2a0f290f280f270f260f260f260f250f250f250f240f23,0xf380f370f360f350f340f330f330f320f320f310f300f2f0f2f0f2e0f2d0f2d,0xf430f420f420f410f410f400f3f0f3e0f3e0f3d0f3d0f3c0f3b0f3a0f3a0f39,0xf500f4f0f4e0f4d0f4c0f4c0f4b0f4a0f490f480f470f460f450f450f440f44,0xf5d0f5c0f5c0f5b0f5a0f5a0f590f580f570f560f550f540f530f530f520f51,0xf6b0f6a04470f690f680f670f660f650f640f640f630f620f610f600f5f0f5e,0xf760f750f750f740f730f720f720f710f700f700f6f0f6e0f6e0f6d0f6c0f6c,0xf830f820f820f810f800f7f0f7e0f7d0f7c0f7b0f7a0f790f790f780f770f77,0xf900f8f0f8e0f8d0f8d0f8c0f8b0f8b0f8a0f890f880f870f860f850f840f84,0xf9b0f9a0f9a0f990f980f980f970f970f960f950f950f940f940f930f920f91,0xfa50fa40fa40fa40fa30fa20fa20fa10fa00f9f0f9f0f9e0f9e0f9d0f9c0f9b,0xfaf0faf0fae0fae0fad0fac0fac0fab0fab0faa0fa90fa90fa80fa70fa70fa6,0xb6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b690b680b680fb00b650b650b65,0x3ed03ec0b7703eb03eb0b760b750b740b740b730b720b720b710b710b700b6f,0xfb70fb60fb60fb50fb40fb40fb40fb30fb30fb20fb103f003ee03ee03ee03ed,0xfbd0fbd0fbd0fbc0fbc0fbc0fbb0fbb0fba0fba0fba0fb90fb90fb90fb80fb7,0xfc40fc40fc30fc20fc20fc20fc20fc10fc10fc10fc00fbf0fbf0fbe0fbe0fbe,0xfc90fc90fc90fc80fc80fc80fc70fc70fc60fc60fc60fc60fc50fc50fc50fc5,0xfd00fd00fcf0fce0fce0fce0fce0fcd0fcd0fcc0fcc0fcc0fcb0fcb0fca0fca,0xfd80fd80fd80fd70fd60fd60fd50fd40fd40fd30fd30fd20fd20fd20fd10fd1,0xfe30fe30fe20fe10fe00fdf0fde0fde0fdd0fdd0fdc0fdc0fdb0fda0fd90fd9,0xfef0fee0fee0fed0fec0fec0feb0feb0fea0fe90fe80fe70fe60fe50fe50fe4,0x3810ff90ff80ff7037d0ff60ff50ff40ff40ff30ff30ff20ff10ff10ff00fef,0x10051004100410031002100110000fff0ffe0ffe0ffd03840ffc0ffb0ffb0ffa,0x10141013101210111010100f100e100d100c100b100b100a1009100810071006,0x10211020101f101f101e101d101d101c101b101a101910181017101610151015,0x102e102d102c102b102b102a1029102810271026102610251024102310221022,0x103b103a103a103910391038103710361035103410331032103110301030102f,0x1047104610451044104310421042104110411040103f103f103e103d103c103c,0x105110511050104f104f104e104d104c104b104a104a10491049104810481047,0x1059105910581057105710561056105610561055105410531053105210521052,0x105f105e105e105e105e105d105c105c105c105b105b105b105b105a105a105a,0x106410641064106310631063106310621062106210611061106110601060105f,0x106a106a10691068106810681067106710671066106610661066106510641064,0x107010701070106f106f106f106e106d106c106c106c106b106b106b106b106a,0x1079107910791078107810771077107610751075107410731073107210711071,0x10831083108210811080107f107f107f107e107e107e107d107d107c107b107a,0x108d108c108c108b108a108a1089108810881087108610861085108410841083,0x109810971097109610951094109310921092109110911090108f108f108e108e,0x10a510a410a410a310a310a210a210a110a0109f109e109d109c109b109a1099,0x2c302c210af10ae10ad10ad10ac10ac10ab10aa10a910a810a710a710a610a6,0x10bb10ba10b910b810b710b610b610b510b410b410b310b210b210b110b110b0,0xc830c8310c510c510c410c310c210c110c010bf10bf10be10bd10bd10bc10bb]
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

def localPhase4 : Phase := ⟨329,37,448,32⟩
def refs4 : Array ℕ := #[0x80007ff07fe07fd10c807fb07fb10c707f907f807f810c607f607f607f507f4,0x10cf0809080910ce080810cd10cc080610cb0804080410ca080210c910c90800,0x10d7081810d610d610d5081410d410d3081110d2080f080f10d110d010d0080b,0x10e0082310df10df10de10dd08200820081e10dc10db10da10da10d910d910d8,0x10e8082d10e710e710e610e6082b10e5082a10e410e310e210e1082608260824,0x83b10ed0839083910ec083708370835083510eb0832083310ea10e910e9082f,0x8420841084108410841084008400840083f083f10f0083f083d10ef10ee083b,0x849084808470847084708470847084608450845084408450845084208420842,0x84b084b084b084b084b084b084b084b084b084a0849084a084a084908490849,0x84f084f10f1084d084d084d084d084d084d084d084b084b084b084b084b084b,0x10f510f5085310f410f410f410f40852085210f310f210f2084f084f084f084f,0x10fa085a085a10f90858085810f810f710f710f710f710f610f610f6085410f5,0x1103086511021101110010ff086110fe085f085f085f10fd10fc10fb085c085c,0x871110b110b110a110a11091109110811071106086b11050869086911040867,0x111611161115087d1114087b11131112111111100877110f0875110e110d110c,0xdce0dcd0889111e0888111d111d111c111b0884111a11190882111811181117,0x1125089508941124089211231123089011221122088e1121112111201120111f,0x8a108a0089f089e089e112a089d089c11291128089a08991127089808971126,0x112b08ac08ab08ab08aa08a908a908a808a708a608a508a508a408a308a308a2,0x113111301130112f112f112e112d112d112c08b108b108b008af08ae08ae112b,0x113d113c113b113b113a11391139113811381137113611361135113411331132,0x114611451145114411441143114311421141114111401140113f113e113e113d,0x115211521151115111501150114f114e114d114d114c114b114a114911481147,0x115c115b115a115a115a11591159115811571156115611551154115311531153,0x11671167116611661165116411641163116211611160116008e8115f115e115d,0x116d116d116d08f6116c116b116b116b116a116a116a11691169116811681168,0x9001171117108ff08fd11701170116f116f116f08fa08fa08fa116e116e116e,0x1173117309030903090309030902090209020902090109010901090011720900,0x1177117711771177117611761176117511751175117511751174117311731173,0x117c117c117b117b117b117b117a117a117a117a117911791179117911781177,0x91311811181118011801180117f117f090f117e117e117d117d117d117d117c,0x91d091d091d1187091b091b091a118611860918091811851185118411831182,0x92809270927092609260924092409230921092109211189091f091f091f1188,0x936093509340932093209300930092f092e092e092d092c092b092a092a0929,0x941094109400940093f093e093e093d093c093c093b093a093a093809380937,0x94f094f094e094d094c094b094a094a09490948094709460945094409430942,0x95c095b095a0959095809570957095709560955095509540953095209510950,0x118c0967096709660966096509640963096209610961118b095f095e095e118a,0x1192097309721191097011901190096e118f096d096c118e096b118d118d0969,0x1199119911981198097c11971197097909791196119511951194119311930974,0x11a211a111a111a011a0119f119f119e119e119d119d119c119c119b119b119a,0x11a911a911a811a811a811a711a711a611a611a511a511a411a411a311a311a3,0x11b105f611b011b011b011af11ae11ae11ad11ad11ad11ac11ac11ab11aa11aa,0x5ff05ff05fd05fd05fc05fc05fb05fb05fa05fa05f911b411b305f805f811b2,0x9a411b811b711b711b611b611b611b609a011b511b5060106010601060105ff,0x11bb01c211ba11ba11b911b911b909a709a709a609a609a609a509a509a509a4,0x60a060a060a060a0609060901c701c706080607060706070606060601c311bb,0x11bd061211bc11bc11bc060f060f060f060d060d060d060c060c060c060b060b,0x61b061a061a061a0619061906190618061706170616061606150614061411bd,0x622062306220621062006200620061f061f061e061e061e061d061d061d061c,0x62c062c062b062b062a062a0629062906280628062706270626062606250624,0x635063511c011c011bf11be06320631063106300630062f062e062e062e062d,0x1ff01ff063d063d063c01fc01fc063b063a063a0639063901f80638063811c1,0x643020b020b11c40208020809b409b209b209b111c30640020211c2063f063e,0x11c509b909b909b809b709b60215021402130212021202110210020e020e020d,0x22509be022302220221022102200220021f021e11c609bd09bc09bb09bb09ba,0x2330232023209c809c709c609c609c409c311c911c809c109c011c709bf0226,0x9d409d309d309d109d009cf09cf09ce11ca09cc09cc0237023609ca02350234,0x9e109e009df09de09dd09dd09dc09db09da09d9024709d809d7024409d609d5,0x9eb09ea09e909e909e809e7025709e609e6025509e509e409e309e209e209e1,0x9f509f409f409f409f309f309f209f209f109f009f009ef09ee09ed09ed09ec,0x9fe09fe09fe09fd09fb09fc09fb09fa09f909f909f909f809f709f609f609f6,0x11cd11cd11cd064d064d11cc11cb11cb11cb11cb09ff09ff09ff09ff09ff09fe,0xa090a090a09027a027a0a090a070a070a070a070a070a070a0411cd11cd11cd,0xa0f0a0f0a0e11cf11cf11ce0a0c0a0c0a0c0a0c0a0c0a0a0a0a0a0a0a0a0a0a,0xa1611d411d411d311d311d311d211d20a120a120a1211d111d011d011d00a0f,0x11de11dd11dd11dc11db11da11d911d90a1a11d811d811d711d611d611d511d5,0x11e811e711e711e611e511e411e411e311e211e111e011e011df11df11df11de,0x11f311f211f111f011f011ef11ef11ee11ee11ed11ec11eb11ea11ea11e911e9,0x1201120011ff11fe11fd11fc11fb11fb11fa11fa11f911f811f711f611f511f4,0x120a0a5110ae10ad10ac12091209120812071206120612051204120312021201,0x12140a5c0a5c0a5b12131212121112100a57120f120f120e120d120c120c120b,0x12191218121812170a610a610a6002de02df0a5f0a5e0a5e0a5d121612161215,0xa6d0a6c0a6c121b0a690a680a680a670a670a660a640a640a650a650a65121a,0x12220a7b12211220121f0a770a77121e121e0a740a730a73121d121c0a6f0a6e,0x122c122b122b122a1229122912280a83122712260a80122512240a7e12231223,0x123812371236123612351234123412331233123212311230122f122f122e122d,0x1243124312421242124112411240123f123e123e123d123c123b123a12391239,0x124d124c124b124b124a124a1249124812481247124712461245124412441244,0x125712571257125612551255125412540ab31253125212511250124f124f124e,0x125f125e125e125d125d125c125b125b0abd0abd0abd125a125a125a12591258,0xac70ac70ac70ac70ac70ac60ac60ac61262126212611260126012600ac20ac2,0x126512651264126412641264126412640ac90ac90ac90ac90ac90ac912631263,0xad00acf0acf0acf0acf0ace0ace0acb0acb0acd0acb0acb0acb0acb0acb1265,0xad70ad60ad50ad50ad40ad40ad40ad40ad30ad20ad20ad20ad10ad10ad00ad0,0xae00ae00ae00adf0ade0add0adc0adb0ada0ada0ada0ad90ad90ad90ad80ad7,0xaec0aeb0aea0ae90ae80ae70ae70ae60ae60ae50ae40ae30ae30ae20ae10ae1,0x12680af60af60af50af50af40af312670af212660af10af00aef0aee0aee0aed,0xb060b04126d0b02126c0b01126b0aff0aff0afd0afd0afb126a0af912690af8,0x12710b100b100b0f12700b0e0b0d0b0c0b0c0b0a0b0a0b09126f0b08126e0b06,0xb200b1f0b1e0b1d0b1c0b1b0b1b0b1912730b1812720b160b160b140b130b12,0xb2a0b290b290b2804520b270b270b260b240b250b240b230b230b220b210b21,0x12770b360b350b3412760b320b320b310b2f0b2f0b2e0b2d12750b2c0b2b1274,0x1280127f127f127e127e127d127c127c0b3e127b127a12790b390b390b381278,0x128b128a128a1289128812881287128712861285128512841284128312821281,0x1296129512941294129312921292129212911290128f128e128e128d128d128c,0x12a0129f129e129e129e129d129c129b129b129a129a129a1299129812981297,0x12aa12a912a912a912a812a712a712a612a512a512a412a312a312a212a112a1,0x12b412b312b312b212b212b112b012b012af12af12ae12ad12ad12ac12ab12ab,0x3f803f803f803f7073f073e073e073e073d073d073d03f312b5073a073a073a,0x12b60b7d03fd0b7d0b7c03fc03fc03fc03fb03fb03fa03fa03fa03f903f903f9,0x12be12bd12bd12bc12bc12bb12bb12bb12ba12ba12b912b812b712b712b712b6,0x12c612c612c612c512c412c412c312c312c212c112c112c112c012be12bf12be,0x12cf12cf12ce12cd12cc12cc12cc12cb12cb12ca12c912c912c812c812c712c7,0x12d812d812d812d712d612d512d412d312d312d212d212d112d112d112d012d0,0x12e212e212e112e00b9f12df12de12de12dd12dd12dc12db12da12da12d912d9,0x12ec0bae12eb12ea0bac12e912e812e70ba912e612e60ba612e512e412e412e3,0x12f20bb90bb812f10bb612f00bb512ef12ef0bb312ee0bb20bb112ed0bb012ec,0xbc50bc40bc40bc30bc20bc00bc00bbf0bbe12f40bbd0b110bbc0bbb12f30bba,0xbd30bd20bd10bd00bcf0bce0bcd0bcc0bcb0bca0bca0bc903910bc80bc70bc6,0xbe00bdf0bde0bde0bdd12f50bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd4,0xbed0bec0beb0bea0bea0be90be80be70be60be50be50be40be30be20be10be1,0xbf912fa12fa0bf712f90bf60bf612f80bf412f70bf20bf10bf00bef12f60bee,0x12ff0c0412fe0c010c0112fd12fd0bff0bff12fc0bfd0bfd0bfb0bfb0bfa12fb,0x130613060c0d13051305130413030c090c0913021302130113010c06130012ff,0x130e130e130d130c130c130b130b130b130b130a130a13091309130813071307,0x1315131413141314131313121311131113111310131013101310130f130f130f,0x131b131b131a131a131a131a131a131913171317131813171316131513151315,0xc2a0c2a0c2a0c290c290c29131d131d131d131d131c131c131c0c26131b131b,0x13231322132213220c300c300c30132113211320131f131f131e131e131e131e,0x132b132a13291328132713271326132613251325132513251324132413231323,0x13331333133213321331133113301330132f132f132f132e132d132d132c132b,0x133f133e133e133d133c133c133c133b133a1339133813371336133513351334,0x134b134a13491349134813471346134513451344134313431342134113401340,0x13551354135413531353135213511350134f134f134f134e134d134d134c134c,0x135f135e135e135d135c135c0e95135b135a1359135913581357135713561356,0xc790c781367136613651364136413630c730c730c7213621362136113611360,0x7f407f40c82136a0c810c800c8013690c7e0c7d0c7d0c7c136813680c7a0c79]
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

def localPhase5 : Phase := ⟨329,37,480,32⟩
def refs5 : Array ℕ := #[0xc8f0c8e0c8d0c8d136d0c8b0c8a136c0c880c870c87136b0c850c850c840c83,0x13740c990c9913730c98137213710c9613700c940c93136f0c91136e136e0c8f,0x137a0ca81379137913780ca40ca413770ca10ca10c9f0c9f1376137513750c9b,0x13830cb313821382138113800cb00cb00cae137f137e137d137d137c137c137b,0x138c0cbd138b138b138a138a0cbb13890cba1388138713861385138413840cb4,0xcc613910cc50cc513900cc40cc40cc30cc3138f0cc10cc2138e138d138d0cbf,0xccf0ccd0ccd0ccd0ccd0ccb0ccb0ccb0cc90cc913940cc90cc7139313920cc6,0x84e084f0cd40cd40cd40cd40cd40cd30cd20cd20cd10cd10cd10ccf0ccf0ccf,0xcd60cd60cd60cd60cd60cd60cd60cd60cd60cd5084e084e084e084e084e084e,0xcda0cda13950cd80cd80cd80cd60cd60cd60cd60cd60cd60cd60cd60cd60cd6,0x139913990cde13981398139713970cdc0cdc1396139613960cda0cda0cda0cda,0x139e139d139d139c0ce30ce30ce3139b139b139b139b139a139a139a0ce01399,0x13a60cf00cf013a513a413a30ced13a20ceb0ceb0ceb13a113a0139f0ce70ce8,0xcfc13af13af13ae13ae13ad13ad13ac13ab13aa13a913a80cf40cf413a70cf2,0x13bb13bb13ba13b913b813b713b613b513b413b30d0213b20d0013b113b113b0,0x1fb01fa063a06390d1313c113c113c013bf0d0f0d0f13be0d0d13bd13bd13bc,0x13c60d1b0d1a0d1a0d1813c513c50d1613c413c40d1413c313c301fd01fd13c2,0xd270d260d250d240d2413cb0d230d2213ca13c90d200d1f13c80d1e0d1d13c7,0x13cc0d320d310d310d300d2f0d2f0d2e0d2d0d2c0d2c0d2c0d2b0d2a0d290d28,0x13d213d113d113d013d013cf13ce13ce13cd0d370d370d360d350d340d3413cc,0x13dd13dc13db13db13da13d913d913d813d813d713d613d613d513d4113413d3,0x13e613e513e513e413e413e313e313e213e113e113e013e013df13de13de13dd,0x13f113f113f013f013ef13ef13ee13ed13ec13ec13eb13ea13e913e8114913e7,0x115c115c13f913f913f913f813f813f713f613f513f513f413f313f213f213f2,0x13fc1167116613fb13fa116411641163116211611160116008e8115f115f115d,0x1402140214020d71140114001400140013ff13ff13ff13fe13fe13fd116813fd,0x90008ff08ff08ff08fd140514051404140414040d750d750d75140314031403,0x1173117309030903090309030902090209020902090109010901090009000900,0x1406117711771177117611761176117511751175117511751174117311731173,0x140a140a1409140914091409117a14081408117a117914071407117911781406,0x913140f140f140e140e140e140d140d0d7f140c140c140b140b140b140b140a,0x91d091d091d1187091b091b091b118611860d820d8211851185118511821182,0x92809270927092609260924092409230921092109211189091f091f091f1188,0x936093509340932093209300930092f092e092e092d092c092b092a092a0929,0x941094109400940093f093e093e093d093c093c093b093a093a093809380937,0x94f094f094e094d094c094b094a094a09490948094709460945094409430942,0x95c0d860d85095909580d840d84095709560d83095509540953095209510950,0x14110d900d900d8f0d8f0d8e0d8d0d8c0d8b0d8a0d8a14100d880d870d87118a,0x14160973097214150d97119011900d961414096d0d9514130d94141214120d92,0x1199119911981198097c11971197097909791196119511951194119311930d98,0x11a205e611a111a011a0119f119f119e119e119d119d119c119c119b119b119a,0x5ee05ee05ed05ed05ed05ec05ec05eb05eb05ea05ea11a411a405e805e811a3,0x5f605f605f505f505f505f405f305f305f205f205f205f105f105f005ef05ef,0x5ff05fe05fd05fd05fc05fc05fb05fb05fa05fa05f905f905f805f805f805f7,0x1bd060506040604060306030603060301b906020602060006000600060005ff,0x1c30d9b01c201c201c101c101c101c001c001bf01bf01bf01be01be01be01bd,0x141b141b141b141b141a141a0da00da01419141814181418141714170d9c01c3,0x613141e061106110611061006100610060e060e060e141d141d141d141c141c,0x1426142514251425142414241424142314221422142114211420141f141f0613,0x142c142c142c142b142a142a14291428142814271427142700f300f300f300f4,0x1434143414331433143214321431143114301430142f142f142e142e142d142d,0x143e143e143d143d143c143b143b143a143a1439143914381436143714361435,0xdd20dd21442144214410dcf088b088a08890889111e111e0dcb14401440143f,0x14480dde0ddd14470ddb0ddb0dda0dd80dd80dd7144614450dd5144414441443,0x144900b600b600b500b40de80de700b10de60de50de50de40de30de10de10de0,0xdf60df50df40df30df20df20df10df10df00def144a0ded0dec0deb0dea0de9,0xe040e030e030e010e000dff0dff0dfd0dfc144d144c0dfa0df9144b0df80df7,0xe120e110e110e0f0e0e0e0d144f0e0c144e0e0a0e0a0e080e070e060e060e05,0xe210e200e1f0e1e0e1d0e1d0e1c0e1b0e1a0e190e180e170e160e150e140e13,0xe2e0e2d0e2c0e2b0e2a0e290e280e270e270e260e250e240e230e220e220e21,0xe3a0e390e390e380e370e360e350e350e340e330e330e320e310e300e300e2f,0xe430e430e430e420e400e410e400e3f0e3e0e3e0e3e0e3d0e3c0e3b0e3b0e3b,0x14531453145314521452145114501450145014500e440e440e440e440e440e43,0xe4e0e4e0e4e0e4e0e4e0e4e1454145414541454145414540e4a145314531453,0xe540e540e53145614561456145514551455145514550e4f0e4f0e4f0e4f0e4f,0xe5c145d145d145c145c145c145b145a14590e58145914581457145714570e54,0x146814671467146614651464146314630e61146214611460145f145f145e145e,0x14731472147214711470146f146f146e146d146d146c146b1469146a14691468,0x147e147d147c147b147b147a147a147914791478147714761475147514741474,0x148b148a1489148814871486148514851484148414831482148114801480147f,0x14950e980e9814940c6a14931493149214911490148f148e148d148c148c148b,0x149f0ea20ea20ea1149e149e149d149c0e9e149b149a14991498149714971496,0x14a614a514a414a30eaa0eaa0ea90ea80ea70ea70ea60ea60ea514a214a114a0,0xeb70eb60eb614a80eb30eb20eb10eb00eb00ead0eae0eae0eaf0eaf0eaf14a7,0x14ae0ec40ec414ad14ac0ec00ec014ab14ab0ebd0ebc0ebc14aa14a90eb90eb8,0x14b914b814b714b614b514b514b40ecc14b314b20ec914b114b00ec714af14af,0x14c514c414c314c314c214c114c014bf14bf14be14be14bd14bc14bc14bb14ba,0x14d014d014cf14cf14ce14ce14cd14cc14cb14cb14ca14c914c814c714c614c6,0x14dc14db14da14d914d714d814d714d614d614d514d514d414d314d214d114d1,0x14e614e614e614e514e414e414e314e30efc14e214e114e014df14de14de14dd,0x14ed14ec14eb14eb14eb14ea14ea14ea0f060f060f0614e914e914e914e814e7,0xf110f110f110f110f110f100f1014f014ee14ef14ee0f0d0f0d0f0d0f0b0f0b,0x14f314f314f214f214f214f214f214f20f130f130f130f130f130f1314f114f1,0xf1a0f190f190f190f190f180f170f150f150f150f150f150f150f150f1514f3,0xf230f220f210f210f200f200f200f200f1f0f1e0f1e0f1d0f1c0f1b0f1a0f1a,0xf2c0f2c0f2c0f2b0f2a0f290f280f270f260f260f260f250f250f250f240f23,0xf380f370f360f350f340f330f330f320f320f310f300f2f0f2f0f2e0f2d0f2d,0x14f60f420f420f410f410f400f3f14f50f3e14f40f3d0f3c0f3b0f3a0f3a0f39,0xf510f4f12ed0f4d14fa0f4c14f90f4a0f4a0f480f480f4614f80f4514f70f44,0x14fe0f5c0f5c0f5b14fd0f5a0f590f580f580f560f550f5414fc0f5314fb0f51,0xf6b0f6a04470f690f680f670f670f6515000f6414ff0f620f620f600f5f0f5e,0xf760f750f750f740f730f720f720f710f700f700f6f0f6e0f6e0f6d0f6c0f6c,0x15040f820f820f8115030f7f0f7e0f7d0f7b0f7b0f7a0f7915020f780f771501,0x150e150d150c150b150b150a150915090f8a1508150715060f850f850f841505,0x151915181518151715161516151515151514151315131512151215111510150f,0x15231522152215221521152015201520151f151e151e151d151d151c151b151a,0x152c152b152a152a152a15291529152815281527152715271526152515251524,0x12aa12a912a912a912a812a712a712a612a512a512a412a412a412a212a212a2,0x738073712b30736073612b112b012b012af12af12ae12ad12ad12ac12ab12ab,0xfba1532153215311530152f152f152f152e152e152d073c073b073907390739,0x15370fbf0fbf0fbf0fbe0fbe15361536153515351534153415340fbb15330fbb,0x1540153f153e153d153d153c153c153c153b153b153a15391538153815381537,0x1547154715471546154515451544154415431542154215421541154015401540,0x154f154f154e154d154c154c154c154b154b154a154a154a1549154915481548,0x1558155815581557155615551554155315531552155215511551155115501550,0x15621562156115600fdf155f155e155e155d155d155c155b155a155a15591559,0x156c0fee156b156a0fec1569156815680fea156715660fe61565156415641563,0x15710ff90ff81570037d156f0ff5156e156e0ff3156d0ff20ff1126d0ff0156c,0x10051004100410031002100010000fff0ffe15730ffd03840ffc0ffb15720ffa,0x10141013101210111010100f100e100d100c100b100b100a1009100810071006,0x10211020101f101f101e1574101d101c101b101a101910181017101610151015,0x102e102d102c102b102b102a1029102810271026102610251024102310221022,0x103b15781578103915771038103715761035103310331032103110301575102f,0x157d1046157c10431043157b157b10411041157a103f103f103d103d103c1579,0x15841584104f1583158315821581104b104b15801580157f157f1048157e157d,0x158c158c158b158a158a15891589158915891588158715861586158515851585,0x159315921592159215911590158f158f158f158e158e158e158e158d158d158d,0x1599159915981598159815981598159715961596159515951594159315931593,0x106c106c159b159a159a159a1069106910691069106810681068106715991599,0x15a0159f159f159f10711071159e159d159d159c159c159c106d106d106d106d,0x15a815a715a715a615a515a515a415a415a315a315a215a215a115a115a015a0,0x15b015b015af15af15ae15ae15ad15ad15ac15ac15ac15ab15aa15aa15a915a8,0x15bc15bb15bb15ba15b915b915b815b715b615b515b515b415b315b215b215b1,0x15c715c615c615c615c515c415c315c215c215c115c015c015bf15be15bd15bd,0x15d215d115d115d015d015cf15cf15ce15cd15cd15cc15cb15ca15c915c815c8,0x15d715d615d50a4f0a4e0a4e0a4d0a4d120912081208120715d415d415d315d3,0x10bb10ba15df15de15dd15dc15dc15db10b410b410b315da15da15d915d915d8,0xc830c8310c515e210c410c310c215e110c010bf10bf10be15e015e010bc10bb]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  by_cases hcut0 : γ ≤ ((448:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL0_g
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
  · have hR0_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((329:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((293:ℝ)*(Real.pi/2048)) ((329:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((480:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hL2_g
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
      · have hR2_g : γ ∈ Icc ((480:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL1_p hR2_g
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
    · have hR1_p : φ ∈ Icc ((329:ℝ)*(Real.pi/2048)) ((366:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/2048))
      · have hL2_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((480:ℝ)*(Real.pi/2048)) := ⟨hR0_g.1,hcut2⟩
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
      · have hR2_g : γ ∈ Icc ((480:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_g.2⟩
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
