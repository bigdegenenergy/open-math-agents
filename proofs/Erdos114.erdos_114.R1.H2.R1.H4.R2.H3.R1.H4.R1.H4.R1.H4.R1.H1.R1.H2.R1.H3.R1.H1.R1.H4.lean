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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x390039412302,0x3e003e412303,0x450044412304,0x5b005a422305,0x610060422306,0x730071432307,0x790077432308,0x830081442308,0x890086442409,0x8f008b44240a,0x98009445240a,0x9d009945240b,0xab00a646240c,0xb100ab46240d,0xb600b046240e,0xbd00b747240e,0xc300bc47240f,0xcf00c7482410,0xd500cc482411,0xe100d7492512,0xec00e04a2413,0xec00e14a2513,0xf200e64a2514,0xfd00f04b2515,0x10300f44b2516,0x10800f94c2516,0x10d00fd4c2517,0x11801064d2518,0x11d010a4d2519,0x122010f4e2519,0x12801134e251a,0x132011b4f251b,0x132011c4f261b,0x13c012550261c,0x142012950261d,0x146012c51261d,0x14c013051261e,0x150013452261e,0x155013852261f,0x15f013f532620,0x1640142532621,0x1680146542621,0x16e0149542622,0x172014f552722,0x1780152552723,0x1810159562724,0x18a015f572725,0x1930165582726,0x1990168582727,0x19c016b592727,0x1a2016e592728,0x1aa01735a2729,0x1af01785b2829,0x1b4017b5b282a,0x1bc017d5c272b,0x1bd01805c282b,0x1c301835c282c,0x1c601855d282c,0x1cc01885d282d,0x1ce018a5e282d,0x1d7018e5f282e]
  | 1 => #[0x1dd01905f282f,0x1df019260282f,0x1e50194602830,0x1e80196612830,0x1e9019a612930,0x1ef019c612931,0x1f8019f622932,0x20001a2632933,0x20801a5642934,0x21001a8652935,0x21a01b0662a36,0x21901ab662936,0x22001b1662a37,0x22301b2672a37,0x22801b3672a38,0x22b01b4682a38,0x23001b5682a39,0x23301b6692a39,0x23901b7692a3a,0x23b01b86a2a3a,0x23d01bd6a2b3a,0x24201be6a2b3b,0x24501bf6b2b3b,0x24b01c06b2b3c,0x24d01c06c2b3c,0x25201c16c2b3d,0x25c01c86d2c3e,0x26201c86d2c3f,0x26401ce6d2d3f,0x26201ce6c2d3f,0x25e01d26c2e3e,0x25c01d26b2e3e,0x25401d06a2e3d,0x25201cf692e3d,0x24c01ce692e3c,0x24d01d2692f3c,0x24b01d1682f3c,0x24501d0682f3b,0x24301cf672f3b,0x23d01cd672f3a,0x23a01cc662f3a,0x23201c9652f39,0x23001c8642f39,0x22a01c6642f38,0x22b01ca643038,0x22901c8633038,0x22301c6633037,0x22001c4623037,0x21a01c2623036,0x21701c0613036,0x21101be613035,0x20f01bc603035,0x20601b85f3034,0x20001b55f3033,0x1fd01b35e3033,0x1f701b05e3032,0x1f601b15d3132,0x1ef01ae5d3131,0x1eb01a95c3031,0x1e701a85c3130,0x1e401a65b3130,0x1de01a25b312f,0x1db01a05a312f,0x1d4019d5a312e]
  | 2 => #[0x1d2019a59312e,0x1cb019759312d,0x1c2019058312c,0x1b9018a57312b,0x1b0018356312a,0x1a6017c553129,0x1a7017e553229,0x1a1017a553228,0x19e0177543228,0x1980173543227,0x1940170533227,0x18e016b533226,0x18b0168523226,0x1840164523225,0x17e015f523224,0x17b015c513224,0x1740157513223,0x1710154503223,0x16a014f503222,0x167014c4f3222,0x16001474f3221,0x15a01424f3220,0x156013e4e3220,0x151013b4e331f,0x14d01374d331f,0x14501314d321e,0x14601324d331e,0x13c01294c331d,0x13501244c331c,0x12b011a4b331b,0x12401154b331a,0x12001104a331a,0x119010b4a3319,0x10e0101493318,0x10800fb493317,0xfc00f1483316,0xf500eb483315,0xf000e6473315,0xe900e0473314,0xe300da473313,0xdd00d5463413,0xd700cf463412,0xd000c9463311,0xca00c3453411,0xc300bd453410,0xbc00b745340f,0xb500b044340f,0xae00aa44340e,0xa700a344340d,0x98009543340c,0x91008e43340b,0x8a008843340a,0x790077423409,0x720070423408,0x6b0069423407,0x560055413406,0x4e004e413505,0x470046413404,0x270026403503,0x1b001b403502,0xf000f403501,0x403500,0x3f3500,0x3f3501]
  | 3 => #[0x3f3502,0x3f3503,0x3e3504,0x3e3505,0x3e3506,0x1400123e3507,0x2c002a3e3508,0x2d002b3e3608,0x3d003b3e3609,0x4b00483e360a,0x5700543e360b,0x62005f3e360c,0x6d00693e360d,0x5e005b3d360d,0x7700733e360e,0x7500703d360f,0x81007c3e360f,0x8b00853e3610,0x94008e3e3611,0x9e00973e3612,0xa7009f3e3613,0xaf00a73e3614,0xb800af3e3615,0xc100b73e3616,0xc900bf3e3617,0xd200c63e3618,0xda00ce3f3718,0xe200d53f3719,0xea00dd3f371a,0xf200e43f371b,0xfa00eb3f371c,0x10800f740371d,0x11000fe40371e,0x117010540371f,0x11f010b403720,0x1240110413720,0x12b0116413721,0x133011c413722,0x13f0127423723,0x146012d423724,0x14e0133423725,0x159013c433726,0x1650147443827,0x16d014d443828,0x16c014b443728,0x1780156453829,0x17f015c45382a,0x18a016446382b,0x191016a46382c,0x194016d47382c,0x19c017247382d,0x1a6017a48382e,0x1b0018249382f,0x1b80187493830,0x1bb018a4a3830,0x1c2018f4a3831,0x1c501924b3831,0x1cc01964b3832,0x1d6019e4c3833,0x1e001a54d3834,0x1e101a74d3934,0x1eb01ae4e3935,0x1ea01ab4e3835,0x1f501b44f3936]
  | 4 => #[0x1f801b7503936,0x1ff01bb503937,0x20101bd513937,0x20801c1513938,0x20b01c3523938,0x21201c7523939,0x21501c9533939,0x21e01cf54393a,0x22801d555393b,0x22a01d756393b,0x23401dc57393c,0x23601de58393c,0x23d01e158393d,0x23f01e359393d,0x24101e6593a3d,0x24301e85a3a3d,0x24201e55a393d,0x24c01ed5b3a3e,0x24f01ee5c3a3e,0x25101f05d3a3e,0x25801f35d3a3f,0x25a01f45e3a3f,0x25c01f65f3a3f,0x25f01f7603a3f,0x26101f9613a3f,0x26301fa623a3f,0x26501fc633a3f,0x25f01f9633a3e,0x26101fb643a3e,0x26201fe643b3e,0x25e01fd653b3d,0x25701fa653b3c,0x25101f7653b3b,0x24a01f4653b3a,0x24401f1653b39,0x23d01ee653b38,0x23701eb653b37,0x23401e9643b37,0x22e01e6643b36,0x22701e2643b35,0x22101df643b34,0x21e01dd633b34,0x21801d9633b33,0x21201d6633b32,0x20f01d3623b32,0x20901d0623b31,0x20201cc623b30,0x20001ca613b30,0x1f901c6613b2f,0x1fa01c8613c2f,0x1f101c1603c2e,0x1ea01bb603b2d,0x1eb01bd603c2d,0x1e201b75f3c2c,0x1db01b15f3b2b,0x1dc01b25f3c2b,0x1d901b05e3c2b,0x1d301ac5e3c2a,0x1cc01a75e3c29,0x1c901a55d3c29,0x1c301a05d3c28,0x1ba01995c3c27,0x1b401945c3c26,0x1b101925b3c26]
  | 5 => #[0x1aa018d5b3c25,0x1a7018a5a3c25,0x1a101855a3c24,0x198017e593c23,0x18e0176583c22,0x1880171583c21,0x185016e573c21,0x17f0169573c20,0x1750161563c1f,0x16f015c563c1e,0x1650154553c1d,0x15b014b543c1c,0x1550146543c1b,0x1510142533c1b,0x14b013d533c1a,0x1410134523c19,0x137012b513c18,0x12d0122503c17,0x127011d503c16,0x11c01134f3c15,0x11201094e3c14,0x10c01044e3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xeb00e54b3c10,0xe500e04b3c0f,0xdf00da4a3c0f,0xd900d54a3c0e,0xcd00c9493c0d,0xc700c4493c0c,0xc000bd483c0c,0xbb00b8483c0b,0xae00ab473c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x8c008b453c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c02,0x3d3c03,0x3c3c03,0x3c3c04,0x3b3c05,0x3a3c06,0x3a3c07,0x393c08,0x383c09,0x383c0a,0x373c0a,0x373c0b,0x373c0c,0x363c0c,0x363c0d,0x353c0d]
  | 6 => #[0x30002353c0e,0xa0007353c0f,0x11000c343c10,0x170010333c11,0x1d0015333c12,0x230018323c13,0x28001c323c14,0x2d0020313c15,0x310023313c16,0x360026303c17,0x400037303c18,0x45003b2f3c19,0x5c00512f3c1a,0x6100552e3c1b,0x7400672e3c1c,0x8400772e3c1d,0x89007a2d3c1e,0x9800882d3c1f,0x9c008c2c3c20,0xaa00992c3c21,0xb700a52c3c22,0xbc00a82b3c23,0xc800b42b3c24,0xd400bf2b3c25,0xe000c92b3c26,0xe500cd2a3c27,0xf000d72a3c28,0xfb00e02a3c29,0x10600ea2a3c2a,0x11000f32a3c2b,0x11b00fc2a3c2c,0x12501042a3c2d,0x12f010d2a3c2e,0x13901152a3c2f,0x143011d2a3c30,0x14c01252a3c31,0x156012d2a3c32,0x16001342a3c33,0x169013c2a3c34,0x16d01402b3c34,0x17701472b3c35,0x180014e2b3c36,0x18401522c3c36,0x18d01592c3c37,0x19601602c3c38,0x19a01632d3c38,0x1a3016a2d3c39,0x1af01742e3c3a,0x1bc017d2f3c3b,0x1c80186303c3c,0x1c60184303b3c,0x1cc0189313c3c,0x1d2018d313b3d,0x1d4018f313c3d,0x1d70192323c3d,0x1d60190323b3d,0x1d90193333b3d,0x1e10198333b3e,0x1e5019b343b3e,0x1e8019e353b3e,0x1f001a3353b3f,0x1f401a6363b3f,0x1f701a9373b3f,0x1fa01ab383b3f]
  | 7 => #[0x1fd01ae393b3f,0x20001b03a3b3f,0x20301b33b3b3f,0x20601b63c3b3f,0x20901b83d3b3f,0x20c01bb3e3b3f,0x20801b83f3b3e,0x20b01bb403b3e,0x20d01bd413b3e,0x20801bb423b3d,0x20b01bd433b3d,0x20301b8433b3c,0x20401b8443a3c,0x20601bb443b3c,0x20701ba453a3c,0x20001b6453a3b,0x20201b8463a3b,0x1fb01b4463a3a,0x1fe01b6473a3a,0x1f901b4483a39,0x1f101af483a38,0x1f401b2493a38,0x1ed01ad493a37,0x1f001af4a3a37,0x1e801ab4a3a36,0x1e401a94b3a35,0x1dd01a44b3a34,0x1d901a24c3a33,0x1d1019d4c3a32,0x1cd019b4d3a31,0x1c601964d3a30,0x1bf01914d3a2f,0x1be018f4d392f,0x1bb018f4e3a2e,0x1ba018d4e392e,0x1b301894e392d,0x1ac01844e392c,0x1a5017f4e392b,0x19f017a4e392a,0x19801754e3929,0x19101704e3928,0x18a016b4e3927,0x18301664e3926,0x17d01604e3925,0x176015b4e3924,0x16f01564e3923,0x16901514e3922,0x162014c4e3921,0x15801434d3920,0x151013d4d391f,0x14a01374d381e,0x14b01384d391e,0x14401334d391d,0x13d012c4d381c,0x13201234c381b,0x12c011e4c381a,0x12501184c3819,0x11a010e4b3818,0x11401094b3817,0x10e01034b3816,0x10700fe4b3815,0x10200f94a3815,0xfc00f34a3814,0xf600ee4a3813]
  | 8 => #[0xea00e3493812,0xe400dd493811,0xd800d2483810,0xd100cc48380f,0xcb00c748380e,0xc500c047380e,0xbf00bb47380d,0xb800b547370c,0xb100ae46380c,0xab00a846380b,0x9d009a45370a,0x970095453709,0x870086443708,0x810080443707,0x710070433706,0x6b006a433705,0x580057423704,0x520052423703,0x400040413703,0x3a003a413702,0x380038413701,0xf000f403701,0x403700,0x3f3700,0x3e3700,0x3e3701,0x3d3702,0x3d3703,0x3c3704,0x3b3704,0x3b3605,0x3b3606,0x3a3607,0x393607,0x393608,0x383609,0x37360a,0x37360b,0x36360c,0x35360d,0x34360e,0x34360f,0x33360f,0x333610,0x323611,0x313612,0x303613,0x303614,0x500042f3615,0x2f3515,0x300022e3516,0x800052e3517,0x800052d3517,0xc00082c3518,0x11000b2c3519,0x15000e2b351a,0x1900102a351b,0x1c00132a351c,0x1c001329351c,0x20001529351d,0x24001828351e,0x28001b27351f,0x4c003c273520,0x350026263520]
  | 9 => #[0x540043263521,0x3b002b253421,0x5c004a253522,0x72005f253523,0x60004d243423,0x760061243424,0x680054233424,0x7c0067233425,0x6f005a223425,0x83006d223426,0x8a0072213427,0x9b0082213428,0x900078203428,0xa10087203429,0xa7008c1f342a,0xb700991f342b,0xae00911e342b,0xbd009e1e342c,0xb200931d332c,0xc300a31d342d,0xc700a51c332e,0xd400b11c332f,0xcd00aa1b332f,0xdb00b61b3330,0xd300af1a3330,0xe100ba1a3331,0xda00b4193331,0xe700bf193332,0xf400ca193333,0xed00c4183333,0xfa00ce183334,0xf400c8173334,0xfe00d0173235,0x10000d3173335,0x10600d7163336,0x10400d4163236,0x11000de163237,0x10a00d9153237,0x11600e3153238,0x11000dd143238,0x11c00e7143239,0x12800f014323a,0x12300eb13323a,0x12e00f513323b,0x12c00f113313b,0x13700fa13313c,0x142010313313d,0x14d010b13313e,0x14b010813303e,0x14f010c14303e,0x15a011414303f,0x15f011815303f,0x163011c16303f,0x165011d172f3f,0x16a0121182f3f,0x16e0125192f3f,0x164011d192f3e,0x16901211a2f3e,0x16a01221b2e3e,0x165011f1c2e3d,0x16901231d2e3d,0x160011c1d2e3c,0x16401201e2e3c,0x16901241f2e3c]
  | 10 => #[0x15f011d1f2e3b,0x1630121202e3b,0x161011d202d3b,0x1650121212d3b,0x15c011b212d3a,0x160011f222d3a,0x1570118222d39,0x15b011c232d39,0x1600120242d39,0x1570119242d38,0x1520117252d37,0x156011b262d37,0x1520118272d36,0x14f0115272c36,0x14b0113282c35,0x1460110292c34,0x14b01142a2c34,0x142010e2a2c33,0x14701122b2c33,0x13e010b2b2c32,0x13a01092c2c31,0x13601072d2c30,0x13001022e2b2f,0x13501072f2b2f,0x12c01002f2b2e,0x12800fe302b2d,0x12400fc312b2c,0x11b00f5312b2b,0x12100fa322b2b,0x11800f3322b2a,0x11500f1332b29,0x11100ef342b28,0x11000ed342a28,0x10700e6342a27,0x10400e5352a26,0xfb00dd352a25,0x10100e3362a25,0xf800dc362a24,0xfe00e2372a24,0xf600db372a23,0xf300da382a22,0xea00d2382a21,0xe900d1382921,0xe200cb382a20,0xe800d1392a20,0xde00c939291f,0xdc00c83a291e,0xd400c13a291d,0xcb00b93a291c,0xd200c03b291c,0xca00b93b291b,0xc100b13b291a,0xc000b13c2919,0xb700aa3c2918,0xaf00a23c2917,0xae00a13c2817,0xb600a93d2817,0xad00a13d2816,0xa5009a3d2815,0x9c00923d2814,0x9d00933e2813,0x94008b3e2812,0x8b00833e2811,0x82007b3e2810]
  | 11 => #[0x84007d3f270f,0x84007e3f280f,0x7b00763f280e,0x72006d3f270d,0x6900653f270c,0x5f005c3f270b,0x5600523f270a,0x4b00493f2709,0x540052402708,0x4b0049402707,0x420041402706,0x390038402705,0x2f002e402604,0x250024402603,0x1a001a402602,0xe000e402601,0x402600,0x3f2600,0x3f2601,0x3f2502,0x3f2503,0x3f2504,0x3e2504,0x3e2505,0x3e2506,0x3e2507,0x21001f3e2508,0x3d2509,0x2300213d250a,0x22001f3d240a,0x3700333d250b,0x2c00283c250c,0x2a00263c240c,0x3d00383c240d,0x4c00463c240e,0x4600403b240f,0x55004e3b2410,0x51004a3a2411,0x5f00573a2412,0x6c00623a2413,0x6a0060392414,0x750069392315,0x67005c382315,0x740068382316,0x800073382317,0x740067372317,0x800072372318,0x8b007c372319,0x800071362319,0x8c007c36231a,0x8d007b35231b,0x98008535231c,0x96008335221c,0x98008334221d,0xa3008d34221e,0x99008433221e,0xa4008e33221f,0xa6008e322220,0xb10097322221,0xa8008f312221,0xb30098312222,0xab0090302222,0xb60099302223,0xb40097302123]
  | 12 => #[0xb600982f2124,0xc100a12f2125,0xb900992e2125,0xc400a22e2126,0xc600a32d2127,0xc900a52c2128,0xcd00a72b2129,0xd500ac2b202a,0xcd00a52a202a,0xd100a729202b,0xdb00af29202c,0xd400a828202c,0xdf00b128202d,0xd800aa27202d,0xe200b227202e,0xe600b426202f,0xdf00ae25202f,0xdc00aa251f2f,0xe700b2251f30,0xeb00b4241f31,0xe400ae231f31,0xef00b6231f32,0xe800b0221f32,0xf300b8221f33,0xec00b3211f33,0xf700ba211f34,0xf100b5201f34,0xed00b0201e34,0xf100b21f1e35,0xf600b51e1e36,0xfa00b71d1e37,0xff00b91c1e38,0xf800b41b1e38,0xff00b61b1d39,0xf900b11a1d39,0x10400b81a1d3a,0xfd00b3191d3a,0x10200b5181d3b,0xfc00b0171d3b,0x10700b8171d3c,0x10200b2171c3c,0xfc00ad161c3c,0xf600a8151c3c,0x10100af151c3d,0xfb00aa141c3d,0x10600b2141c3e,0x10000ad131c3e,0xfb00a7131b3e,0xf400a1121b3e,0x10000a9121b3f,0xfa00a4111b3f,0xf4009d111a3f,0xed0098101a3f,0xe7009110193f,0xdb008910193e,0xd5008210183e,0xc8007910183d,0xcf007f11183d,0xc2007611183c,0xc3007512173c,0xb6006c12173b,0xbe007313173b,0xb0006913173a,0xa9006113163a]
  | 13 => #[0xab0066141739,0xa3005e141639,0x940053141638,0x9e005c151638,0x8e0050151637,0x89004d161636,0x800045161536,0x6d0037161535,0x7a0041171535,0x660033171534,0x74003e181534,0x60002f181533,0x59002b191532,0x2a000c191431,0x45001c1a1431,0x1b00051a1430,0x3d00181b1430,0x1b142f,0x1c142e,0x1c142d,0x1d142d,0x1d142c,0x1d132c,0x1e132c,0x1e132b,0x1f132a,0x201329,0x211328,0x211228,0x221327,0x231226,0x231225,0x241225,0x251224,0x251223,0x261222,0x271121,0x281120,0x28111f,0x29111f,0x29111e,0x2a111e,0x2a111d,0x2b111c,0x2c111b,0x2c111a,0x2d101a,0x2d1019,0x2e1019,0x2e1018,0x2f1017,0x301016,0x301015,0x310f15,0x311014,0x321014,0x320f13,0x330f12,0x340f11,0x340f10,0x350f10,0x350f0f,0x360f0e,0x360f0d]
  | 14 => #[0x370e0d,0x370e0c,0x380e0c,0x380e0b,0x380e0a,0x390e0a,0x390e09,0x3a0e08,0x3b0e07,0x3b0e06,0x3c0e05,0x3c0d05,0x3c0d04,0x3d0d03,0x3d0d02,0x3e0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01,0x380038410c02,0x3b003a410c03,0x40003e410c04,0x520050420c04,0x560053420c05,0x5a0057420c06,0x680064430c06,0x6b0066430b07,0x6f0069430b08,0x7e0076440b09,0x830078440b0a,0x87007b440b0b,0x950085450b0c,0x990087450b0d,0x9d0089450b0e,0xa2008a450b0f,0xa00085450a0f,0xad0089460a10,0xb1008a460a11,0xb5008a460a12,0xba008a460a13,0xc50094470a14,0xc30094470914,0xc90094470a15,0xce0094470a16,0xcb0094470916,0xd00094470917,0xd40094470918,0xd80094470919,0xdd009447091a,0xe1009447091b,0xe7009e48091b,0xe8009e48081c,0xec009e48081d,0xf0009e48081e,0xf4009e48081f,0xf8009e480820,0xf30094470721,0xf70094470821,0xfc0094470822,0xfb0094470723,0xff0094470724,0x1030094470725,0x1070094470726]
  | 15 => #[0x10b0094470727,0x1000089460627,0x1040089460628,0x1080089460629,0x10c008946062a,0x10b007d45062b,0x10f007d45062c,0x113007d45062d,0x105007044052d,0x108007044052e,0x10c007044052f,0x10b0061430530,0x10f0061430531,0x1010061430431,0x100004f420432,0x104004f420433,0x100003a410433,0x103003a410434,0xff003a400434,0x102003a400435,0xfe003a3f0435,0xed002c3f0336,0xec002c3e0337,0xee002c3e0338,0xea002c3d0338,0xcd001d3d0238,0xe9002b3c0339,0xc7001d3b0239,0xc9001d3b023a,0xc5001d3a023a,0xc8001d3a023b,0xc3001c39023b,0xbe001c38023b,0x91000e38013c,0x8c000d37013c,0x89000d36013d,0x84000c35013d,0x35003d,0x81000c34013e,0x34003e,0x33003e,0x32003e,0x31003f,0x30003f,0x2f003f,0x2e003f,0x2d003f,0x2c003f,0x2b003f,0x2a003f,0x29003f,0x29003e,0x28003e,0x27003e,0x26003d,0x25003d,0x25003c,0x24003c,0x24003b,0x23003b,0x23003a,0x230039,0x220039,0x220038]
  | 16 => #[0x220037,0x220036,0x220035,0x220034,0x220033,0x220032,0x220031,0x220030,0x220130,0x22012f,0x22002e,0x22012e,0x23012e,0x23012d,0x23012c,0x23012b,0x24012b,0x24022a,0x240229,0x240228,0x250228,0x250227,0x250226,0x260326,0x260325,0x260224,0x260324,0x270323,0x270322,0x280321,0x280320,0x290320,0x29041f,0x2a041e,0x2a041d,0x2b041c,0x2b041b,0x2c041a,0x2c0419,0x2d0418,0x2d0518,0x2e0517,0x2f0516,0x2f0515,0x300514,0x300513,0x310613,0x310612,0x320611,0x320610,0x33060f,0x34060f,0x34060e,0x34060d,0x35060d,0x36060c,0x36060b,0x36070b,0x37070a,0x380709,0x380708,0x390707,0x3a0707,0x3a0706]
  | 17 => #[0x3a0705,0x3b0805,0x3c0804,0x3c0703,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0xb000b400801,0x380038410901,0x380038410902,0x4f004f420903,0x610061430904,0x630061430905,0x700070440905,0x720070440906,0x7d007d450906,0x81007d450a07,0x8e0089460a08,0x900089460909,0x9a0094470a09,0x9d0094470a0a,0xa8009e480a0b,0xac009e480a0c,0xb700a8490a0d,0xc100b14a0a0e,0xc600b14a0b0f,0xcc00b94b0b0f,0xd600c24c0b10,0xda00c24c0b11,0xe300ca4d0b12,0xe700ca4d0b13,0xec00d14e0b13,0xf000d14e0b14,0xf900d94f0b15,0x10200e0500b16,0x10300e0500c16,0x10700e0500c17,0x11000e7510c18,0x11300e7510c19,0x11800ed520c19,0x11c00ed520c1a,0x12400f4530c1b,0x12e00fa540d1c,0x13200fa540d1d,0x13400fa540c1e,0x13a0100550d1e,0x13e0100550d1f,0x1420106560d1f,0x1460106560d20,0x14e010c570d21,0x152010c570d22,0x158010c570e23,0x15c0112580e23,0x1600112580e24,0x1630118590e24,0x1670118590e25,0x16b0118590e26,0x173011d5a0e27,0x177011d5a0e28,0x17e01235b0e29,0x18101235b0f29]
  | 18 => #[0x18501235b0f2a,0x18c01285c0f2b,0x19101285c0f2c,0x19501285c0f2d,0x198012d5d0f2d,0x19f012d5d102e,0x1a0012d5d0f2f,0x1a3012d5d102f,0x1a7012d5d1030,0x1aa01325e1030,0x1ae01325e1031,0x1b301325e1032,0x1b601325e1132,0x1bb01325e1133,0x1bf01325e1134,0x1c601385f1135,0x1c301325e1135,0x1ca01385f1136,0x1ce01385f1137,0x1d201385f1237,0x1d601385f1238,0x1d401325e1238,0x1d801325e1239,0x1e101325e133a,0x1dc01325e123a,0x1e501325e133b,0x1e2012d5d133b,0x1e7012d5d133c,0x1eb012d5d143c,0x1f0012d5d143d,0x1ed01285c143d,0x1f201285c143e,0x1ef01235b143e,0x1f1011d5a153e,0x1f3011859153f,0x1f1011258153f,0x1ee010c57153f,0x1f3011457163f,0x1f0011456163f,0x1ee011455163f,0x1ef011e54173f,0x1eb011454163f,0x1ec011e53173f,0x1ea011e52173f,0x1e5011e52173e,0x1e2011d51173e,0x1e3012750183e,0x1e001264f183e,0x1db01264f183d,0x1d801264e183d,0x1d601254d183d,0x1d001254d183c,0x1cd01254c183c,0x1d1012d4c193c,0x1ce012d4b193c,0x1c8012c4b193b,0x1c5012b4a193b,0x1bd012a49193a,0x1ba012948193a,0x1b40128481939,0x1b70130481a39,0x1b4012e471a39,0x1ae012d471a38,0x1ab012c461a38]
  | 19 => #[0x1a20129451a37,0x19c0128451a36,0x1980126441a36,0x1920124441a35,0x1920129431b35,0x18b0127431b34,0x1880125421b34,0x1820122421b33,0x17e0120411b33,0x178011e411b32,0x16e0119401b31,0x1670116401b30,0x16a011b401c30,0x16601183f1c30,0x15f01153f1c2f,0x15801113f1c2e,0x154010e3e1c2e,0x14d010a3e1c2d,0x14201033d1c2c,0x13b00ff3d1c2b,0x13d01033d1d2b,0x13100fb3c1d2a,0x12a00f63c1d29,0x12300f23c1d28,0x11600e93b1d27,0x10f00e43b1d26,0x10800df3b1d25,0x10000d93b1d24,0xfc00d73a1e24,0xf400d13a1e23,0xed00cc3a1e22,0xe500c63a1e21,0xdd00c03a1e20,0xd500b93a1e1f,0xc500ac391e1e,0xbe00a7391f1d,0xb500a0391f1c,0xac0098391f1b,0xa30090391f1a,0x990088391f19,0x8f0080391f18,0x850076391f17,0x7a006d391f16,0x7c006f392016,0x700064392015,0x640059392014,0x66005c3a2013,0x5900503a2012,0x4b00433a2011,0x3a00333a2010,0x24001d3a200f,0x3a200e,0x3a210e,0x13000e3b210d,0x3b210c,0x3b210b,0x3b210a,0x3c2109,0x3c2108,0x3c2107,0x3d2106,0x3d2206,0x3d2205,0x3d2204]
  | 20 => #[0x3e2203,0x3e2202,0x3e2201,0x3f2201,0x560055422304,0x6e006c432306,0xa500a146240b,0xb800b247240d,0xca00c248240f,0xd500cd492410,0xdb00d2492411,0xe700dd4a2512,0xf200e74b2513,0xf700eb4b2514,0x10200f54c2515,0x11201024d2517,0x11c010b4e2518,0x12601134f2519,0x12c01174f251a,0x136011f50251b,0x137012150261b,0x159013b53261f,0x1620142542620,0x16c0149552621,0x171014d552622,0x17b0155562723,0x184015c572724,0x18d0162582725,0x1960168592726,0x19f016d5a2727,0x1a501705a2728,0x1ae01765b2729,0x1b7017e5c282a,0x1c001835d282b,0x1c901875e282c,0x1d1018c5f282d,0x1da019060282e,0x1f2019d622931,0x1fa01a1632932,0x20201a4642933,0x20b01a7652934,0x21301a9662935,0x21b01ac672936,0x25a01c76c2c3e,0x26001cd6b2d3f,0x25a01d16a2e3e,0x24f01ce682e3d,0x24901cd682e3c,0x24901d0672f3c,0x24001ce662f3b,0x23801cb652f3a,0x22d01c6632f39,0x22701c4632f38,0x22601c7623038,0x21e01c3613037,0x21501bf603036,0x20c01ba5f3035,0x20301b65e3034,0x1fa01b15d3033,0x1f401ae5d3032,0x1f201ac5c3032,0x1f301af5c3132,0x1ea01a95b3131,0x1e901a65b3031]
  | 21 => #[0x1e101a45a3130,0x1d8019e59312f,0x1cf019858312e,0x1c8019458312d,0x1c5019157312d,0x1bf018e57312c,0x1bc018b56312c,0x1b6018756312b,0x1ac018055312a,0x1a30179543129,0x1a4017b543229,0x19b0174533228,0x191016d523227,0x1870165513226,0x1810161513225,0x1770159503224,0x16d01514f3223,0x16301484e3222,0x15c01434e3221,0x152013b4d3220,0x14901334c331f,0x141012d4c321e,0x142012e4c331e,0x13701254b331d,0x131011f4b331c,0x12601164a331b,0x11b010c49331a,0x1140106493319,0x10900fc483318,0x10200f6483317,0xf700ec473316,0xe400db463314,0xdd00d5463313,0xd100c9453412,0xc900c3453311,0xbc00b6443410,0xa700a243340e,0x9f009b43340d,0x88008542340b,0x81007e42340a,0x660064413408,0x5e005c413407,0x310031403404,0x3f3504,0x1900183f3505,0xaf00a83f3613,0xb800af3f3614,0xc000b73f3615,0xc900bf3f3616,0xd100c63f3617,0xd900cd3f3618,0xe000d5403718,0xe800dc403719,0xf000e340371a,0xf800ea40371b,0x10000f140371c,0x10500f641371c,0x10d00fc41371d,0x114010341371e,0x11c010941371f,0x121010e42371f,0x1280114423720,0x130011a423721,0x13b0125433722]
  | 22 => #[0x143012b433723,0x14e0134443724,0x156013a443725,0x15d0140443726,0x1610144453726,0x169014b453827,0x1740154463828,0x1730152463728,0x17b0159463829,0x17f015d473829,0x186016247382a,0x18d016847382b,0x191016b48382b,0x198017048382c,0x19b017349382c,0x1a2017849382d,0x1ac01804a382e,0x1b701884b382f,0x1be018d4b3830,0x1c101904c3830,0x1c801944c3831,0x1cb01974d3831,0x1d2019c4d3832,0x1dc01a34e3833,0x1e601aa4f3834,0x1e701ac4f3934,0x1f101b2503935,0x1ef01b0503835,0x1fa01b9513936,0x1fd01bb523936,0x20401bf523937,0x20701c2533937,0x20e01c6533938,0x21001c8543938,0x21701cb543939,0x21a01ce553939,0x22301d356393a,0x22d01d957393b,0x22f01db58393b,0x23801e059393c,0x23b01e15a393c,0x24401e65b393d,0x24601e95b3a3d,0x24801eb5c3a3d,0x24601e85c393d,0x25301f15e3a3e,0x25601f35f3a3e,0x26701fd643a3f,0x26a01ff653a3f,0x26301fc653a3e,0x26501ff653b3e,0x26501fe663a3e,0x2670201663b3e,0x26001fe663b3d,0x25a01fb663b3c,0x25301f9663b3b,0x24d01f6663b3a,0x24601f3663b39,0x24001f0663b38,0x23001e8653b36,0x22a01e4653b35,0x21b01db643b33,0x20b01d2633b31,0x1f401c4613c2e]
  | 23 => #[0x1e501b9603c2c,0x16b0158553c1e,0x12201184f3c16,0x10700ff4d3c13,0xa600a4463c0a,0x10000f403c01,0x393c09,0x11000c353c10,0x170010343c11,0x1d0015343c12,0x230018333c13,0x28001c333c14,0x2d0020323c15,0x3b0033313c17,0x58004e303c19,0x6f00642f3c1b,0x8000732f3c1c,0x9300852e3c1e,0xa100922e3c1f,0xa500952d3c20,0xb300a12d3c21,0xbf00ad2d3c22,0xcb00b82d3c23,0xd000bb2c3c24,0xdb00c62c3c25,0xe700d02c3c26,0xf200d92c3c27,0xfc00e32c3c28,0x10700ec2c3c29,0x10100e62b3c29,0x10c00ef2b3c2a,0x11600f82b3c2b,0x12001012b3c2c,0x12a01092b3c2d,0x13401122b3c2e,0x13e011a2b3c2f,0x143011e2c3c2f,0x14c01262c3c30,0x156012e2c3c31,0x15f01352c3c32,0x168013d2c3c33,0x17601482d3c34,0x17f014f2d3c35,0x18801562d3c36,0x18c015a2e3c36,0x19501602e3c37,0x19e01672e3c38,0x1a2016a2f3c38,0x1aa01712f3c39,0x1ae0174303c39,0x1b7017a303c3a,0x1ba017d313c3a,0x1c30184313c3b,0x1c60187323c3b,0x1cf018c323c3c,0x1cd018a323b3c,0x1d20190333c3c,0x1dc0196343b3d,0x1de0198343c3d,0x1e00198353b3d,0x1eb01a1363b3e,0x1ef01a3373b3e,0x1f201a6383b3e,0x20f01bd3f3b3f]
  | 24 => #[0x21201c0403b3f,0x21501c2413b3f,0x21001bf423b3e,0x21301c2433b3e,0x21501c4443b3e,0x20e01bf443b3d,0x21001c1453b3d,0x21301c4463b3d,0x20b01bf463b3c,0x20a01bd463a3c,0x20e01c1473b3c,0x20c01bf473a3c,0x20801bd483a3b,0x20a01bf493a3b,0x20301ba493a3a,0x20601bd4a3a3a,0x1fe01b84a3a39,0x20101bb4b3a39,0x1fa01b64b3a38,0x1f501b44c3a37,0x1ee01b04c3a36,0x1f101b24d3a36,0x1ea01ad4d3a35,0x1e301a94d3a34,0x1e501ab4e3a34,0x1de01a74e3a33,0x1d701a24e3a32,0x1d0019e4e3a31,0x1d301a04f3a31,0x1cc019b4f3a30,0x1c501974f3a2f,0x1c401954f392f,0x1be01924f3a2e,0x1bd01904f392e,0x1b6018b4f392d,0x1af01874f392c,0x1a901824f392b,0x1ac018550392b,0x1a5018050392a,0x19e017b503929,0x1980176503928,0x1910171503927,0x18a016c503926,0x18001644f3925,0x17a015f4f3924,0x17301594f3923,0x16c01544f3922,0x166014f4f3921,0x15f014a4f3920,0x15501414e391f,0x14e013b4e381e,0x14f013c4e391e,0x14801374e391d,0x14101304e381c,0x13701274d381b,0x13001224d381a,0x12a011d4d3819,0x11f01134c3818,0x119010d4c3817,0x10100f84b3814,0xf000e84a3812,0xde00d8493810,0xb900b547380c,0xa500a246370a]
  | 25 => #[0x91008f453708,0x7c007b443706,0x650065433704,0x3c3703,0x3a3606,0x383608,0x36360b,0x12200ec153239,0x13400f914323b,0x13100f614313b,0x13c00ff14313c,0x147010714313d,0x152011014313e,0x157011415313e,0x154011015303e,0x168012017303f,0x16c012418303f,0x17301281a2f3f,0x177012c1b2f3f,0x16d01251b2f3e,0x17101291c2f3e,0x16f01261c2e3e,0x173012a1d2e3e,0x16e01271e2e3d,0x172012a1f2e3d,0x16d0128202e3c,0x171012b212e3c,0x1680125212e3b,0x16c0129222e3b,0x16a0125222d3b,0x16e0129232d3b,0x1650123232d3a,0x1690127242d3a,0x1640124252d39,0x1600121262d38,0x15b011f272d37,0x15f0123282d37,0x15b0120292d36,0x159011d292c36,0x154011b2a2c35,0x15001192b2c34,0x14c01162c2c33,0x150011b2d2c33,0x14701142d2c32,0x14301122e2c31,0x13f01102f2c30,0x13a010b302b2f,0x1360109312b2e,0x1320107322b2d,0x1290101322b2c,0x12f0105332b2c,0x12600ff332b2b,0x12300fd342b2a,0x11f00fb352b29,0x11700f5352b28,0x11b00f8362a28,0x11200f1362a27,0x10a00ea362a26,0x10f00ef372a26,0x10700e9372a25,0x10400e7382a24,0xfc00e1382a23,0x10200e6392a23,0xf900df392a22]
  | 26 => #[0xf100d9392a21,0xef00d7392921,0xef00d83a2a20,0xe500cf3a291f,0xeb00d53b291f,0xe300ce3b291e,0xdb00c73b291d,0xd900c73c291c,0xd100c03c291b,0xc900b93c291a,0xd000c03d291a,0xc800b93d2919,0xbf00b13d2918,0xb700aa3d2917,0xbe00b13e2817,0xb600aa3e2816,0xad00a23e2815,0xa5009b3e2814,0xa6009c3f2813,0x9e00953f2812,0x95008e3f2811,0x8d00863f2810,0x7e007940270d,0x76007240270c,0x6e006a40270b,0x65006240270a,0x5d005a402709,0x3d2507,0x3d2508,0x900063c250b,0x3500303b240e,0x2d00273a240f,0x41003b3a2410,0x4e0046392412,0x5d0054392413,0x5b0051382414,0x58004d372315,0x67005b372316,0x660059362317,0x740066362318,0x740065352319,0x81007135231a,0x82007134231b,0x8e007c34231c,0x81006f33221c,0x8e007a33221d,0x8f007a32221e,0x9b008432221f,0x91007b31221f,0x9d0085312220,0x9f0086302221,0xa200872f2222,0xad00912f2223,0xa200862e2123,0xae00902e2124,0xb000912d2125,0xb300932c2126,0xbf009c2c2127,0xb600942b2127,0xc2009e2b2128,0xba00962a2128,0xc5009f2a2129,0xbd0098292129,0xc6009e29202a]
  | 27 => #[0xbe009628202a,0xc900a028202b,0xcd00a227202c,0xd100a426202d,0xd400a625202e,0xd800a824202f,0xd500a4241f2f,0xd900a6231f30,0xdd00a8221f31,0xe100aa211f32,0xe600ad201f33,0xea00af1f1f34,0xdf00a41e1e34,0xeb00ad1e1e35,0xe400a71d1e35,0xef00af1d1e36,0xe900a91c1e36,0xf400b11c1e37,0xed00ac1b1e37,0xf200ae1a1e38,0xf200ab191d39,0xf700ae181d3a,0xf100a8171d3a,0xf600ab161d3b,0x10100b3161d3c,0xef00a2141c3c,0xf500a5131c3d,0xfa00a8121c3e,0xee009c111b3e,0xf3009f101b3f,0x3500131c142f,0x1e142c,0x1f132b,0x20132a,0x211329,0x221228,0x231327,0x251225,0x261223,0x271222,0x281121,0x291120,0x2b111e,0x2b111d,0x2c111c,0x2d111b,0x2d111a,0x2f1019,0x2f1018,0x301017,0x311015,0x330f13,0x340f12,0x360f0f,0x370f0d,0x3a0e09,0x3d0d04,0x3e0d02,0x5e0059420b07,0x74006c430b09,0x78006f430b0a,0x8c007d440b0c,0x900080440b0d,0xa50086450a10]
  | 28 => #[0xa90087450a11,0xae0088450a12,0xbe008a460a14,0xbc0089460914,0xc3008a460a15,0xc7008b460a16,0xc50089460916,0xc90089460917,0xce0089460918,0xd20089460919,0xd7008946091a,0xdb008946091b,0xdc008946081c,0xe1008946081d,0xe5008946081e,0xea008946081f,0xee0089460820,0xee0089460721,0xf20089460821,0xf70089460822,0xf60089460723,0xfa0089460724,0xfe0089460725,0xf9007d450725,0xfe007d450726,0x102007d450727,0xfb007d450627,0xff007d450628,0xfe0070440629,0x102007044062a,0x106007044062b,0x102006143062b,0x106006143062c,0x10a006143062d,0x100006143052d,0x100004f42052e,0x103004f42052f,0x1030048410530,0x1060048410531,0xf9003a410431,0xf8003a400432,0xf7003a3f0433,0xfa003a3f0434,0xf6003a3e0434,0xf9003a3e0435,0xf4003a3d0435,0xe4002c3d0336,0xdf002b3c0336,0xe3002b3c0337,0xde002b3b0337,0xe1002b3b0338,0xdc002b3a0338,0xc0001d3a0238,0xdb002b390339,0xbe001c390239,0xc0001c39023a,0xbc001c38023a,0xb6001c37023a,0xba001c37023b,0xb4001b36023b,0x87000d36013c,0x81000c35013c,0x7b000b34013c,0x78000b33013d]
  | 29 => #[0x33003d,0x71000a32013d,0x74000a32013e,0x31003e,0x30003e,0x2f003e,0x28003f,0x27003f,0x26003e,0x25003e,0x24003e,0x24003d,0x23003d,0x23003c,0x22003c,0x22003b,0x21003b,0x21003a,0x210039,0x200039,0x200038,0x200037,0x200036,0x200035,0x200034,0x200033,0x200032,0x200031,0x210031,0x210030,0x210130,0x21012f,0x21002e,0x21012e,0x22012d,0x22012c,0x22012b,0x23022a,0x230229,0x230228,0x240227,0x240226,0x250326,0x250325,0x250224,0x260323,0x270321,0x28041f,0x29041e,0x29041d,0x2a041c,0x2b041a,0x2d0517,0x2e0516,0x300613,0x910089460a09,0xd000b94b0b10,0xf400d14e0b15,0xfd00d94f0b16,0x12a00f4530d1c,0x13600fa540d1e,0x1420100550d20,0x14a0106560d21,0x14e0106560d22]
  | 30 => #[0x1640112580e25,0x1680112580e26,0x16f0118590e27,0x1730118590e28,0x17b011d5a0e29,0x17e011d5a0f29,0x182011d5a0f2a,0x18901235b0f2b,0x18d01235b0f2c,0x19c01285c102e,0x19d01285c0f2f,0x1a001285c102f,0x1a501285c1030,0x1ac012d5d1031,0x1b0012d5d1032,0x1b3012d5d1132,0x1b8012d5d1133,0x1bc012d5d1134,0x1c0012d5d1135,0x1c5012d5d1136,0x1c9012d5d1137,0x1cd012d5d1237,0x1d1012d5d1238,0x1d6012d5d1239,0x1dc01285c133a,0x1d701285c123a,0x1e001285c133b,0x1e201235b133c,0x1e601235b143c,0x1eb01235b143d,0x1e8011d5a143d,0x1ea011859143e,0x1ec011258153e,0x1ea010c57153e,0x1ec010a56153f,0x1e9010a55153f,0x1e9011453163f,0x1e6011452163f,0x1e7011e51173f,0x1e3011451163f,0x1e5011d50173f,0x1df011d50173e,0x1dd011d4f173e,0x1da011d4e173e,0x1de01264e183e,0x1db01264d183e,0x1d301254c183d,0x1d001244b183d,0x1cd01244a183d,0x1c801234a183c,0x1cb012c4a193c,0x1c8012b49193c,0x1c0012a48193b,0x1bd012947193b,0x1b7012847193a,0x1b4012746193a,0x1ae0126461939,0x1ae012c451a39,0x1a50129441a38,0x1a10127431a38,0x19b0126431a37,0x1920122421a36,0x188011f411a35,0x18b0125411b35]
  | 31 => #[0x1810120401b34,0x177011b3f1b33,0x17001193f1b32,0x16c01163e1b32,0x16501133e1b31,0x15f01103e1b30,0x16101153e1c30,0x15d01113d1c30,0x156010e3d1c2f,0x14f010a3d1c2e,0x14b01073c1c2e,0x14401033c1c2d,0x13800fb3b1c2c,0x13100f73b1c2b,0x13300fb3b1d2b,0x12700f23a1d2a,0x12000ed3a1d29,0x11800e93a1d28,0x11100e43a1d27,0x10400da391d26,0xfc00d4391d25,0xf400cf391d24,0xf600d1391e24,0xee00cc391e23,0xe600c6391e22,0xe000bf381e22,0xd700b9381e21,0xcf00b2381e20,0xc600ab381e1f,0xbd00a4381e1e,0xb6009f381f1d,0xad0098381f1c,0xa30090381f1b,0x9a0087381f1a,0x8f007e381f19,0x850075381f18,0x79006b381f17,0x6d0060381f16,0x6f0062382016,0x620057382015,0x57004d392013,0x47003e392012,0x34002c392011,0x160010392010,0x3a210d,0x3a210c,0x3a210b,0x3b2109,0x3b2108,0x3c2106,0x3c2206,0x3d2203,0x3f2800,0x402800,0xe000e402801,0x390039412802,0x3f003f412803,0x450045412804,0x5c005b422805,0x620061422806,0x740073432907,0x7a0078432908,0x840082442808,0x8a0088442909]
  | 32 => #[0x90008d44290a,0x99009645290a,0x9f009b45290b,0xad00a846290c,0xb300ae46290d,0xb900b346290e,0xc000ba47290e,0xc500bf47290f,0xd200ca482910,0xd800d0482a11,0xe400db492a12,0xef00e54a2a13,0xf500ea4a2a14,0x10000f44b2a15,0x10600f94b2a16,0x10b00fe4c2a16,0x11101024c2a17,0x11b010c4d2a18,0x12101104d2a19,0x12601164e2b19,0x12c011a4e2b1a,0x13601224f2a1b,0x13601234f2b1b,0x140012b502b1c,0x146012f502b1d,0x14a0133512b1d,0x1500138512b1e,0x154013b522b1e,0x15a013f522b1f,0x1630147532b20,0x169014b532b21,0x16d014f542b21,0x1730153542b22,0x1770157552c22,0x17d015b552c23,0x1860162562c24,0x18f0169572c25,0x1990170582c26,0x19e0173582c27,0x1a20176592c27,0x1a7017a592c28,0x1b001805a2c29,0x1b301825b2c29,0x1b901865b2c2a,0x1c2018b5c2c2b,0x1c3018e5c2d2b,0x1c901915c2d2c,0x1cc01935d2d2c,0x1d201965d2d2d,0x1d501995e2d2d,0x1de019e5f2d2e,0x1e401a15f2d2f,0x1e601a3602d2f,0x1ec01a5602d30,0x1ef01a7612d30,0x1f601ad612e31,0x1ff01b2622e32,0x1fd01ae622d32,0x20701b6632e33,0x21001ba642e34,0x21801bd652e35,0x22101c1662e36,0x22701c3662e37,0x22b01c8672f37]
  | 33 => #[0x23101ca672f38,0x23101c7682e38,0x23301cb682f38,0x23901cd682f39,0x23b01ce692f39,0x24101d0692f3a,0x24401d16a2f3a,0x24a01d26a2f3b,0x24c01d36b2f3b,0x25401d96b303c,0x25201d46b2f3c,0x25601da6c303c,0x25c01db6c303d,0x26401dd6d303e,0x26601e26d313e,0x26c01e36d313f,0x26e01e86d323f,0x26b01e76c323f,0x26501e66c323e,0x26301e56b323e,0x26501e96b333e,0x25d01e76a333d,0x25a01e669333d,0x25401e469333c,0x25201e368333c,0x24c01e168333b,0x24901df67333b,0x24301dd67333a,0x24101dc66333a,0x23801d8653339,0x23a01dc653439,0x23701da643439,0x23101d8643438,0x22f01d6633438,0x22801d3633437,0x22601d2623437,0x22001cf623436,0x21d01cd613436,0x21701ca613435,0x21401c8603435,0x20b01c35f3434,0x20601c35f3533,0x20401c15e3533,0x1fc01bb5e3432,0x1fe01bd5e3532,0x1fb01bb5d3532,0x1f401b85d3531,0x1f201b55c3531,0x1eb01b25c3530,0x1e901af5b3530,0x1e201ac5b352f,0x1e001a95a352f,0x1d901a55a352e,0x1d601a359352e,0x1d0019f59352d,0x1c7019858352c,0x1bd019257352b,0x1b5018c56362a,0x1aa0183553529,0x1ab0185553629,0x1a50181553628,0x1a2017e543628,0x19b0179543627,0x1980176533627]
  | 34 => #[0x1920171533626,0x18e016e523626,0x188016a523625,0x1820165523624,0x17e0161513624,0x178015d513623,0x1740159503623,0x16e0154503622,0x16a01514f3622,0x164014c4f3621,0x15d01474f3620,0x15901434e3620,0x153013e4e361f,0x14f013a4d361f,0x14801354d361e,0x14901364d371e,0x13f012d4c371d,0x13801274c371c,0x12d011e4b371b,0x12701184b371a,0x12201144a371a,0x11c010e4a3719,0x1100104493718,0x10a00fe493717,0xfe00f4483716,0xf700ee483715,0xf200e9473715,0xeb00e3473714,0xe500dd473713,0xdf00d7463713,0xd800d1463712,0xd100cb463711,0xcb00c5453711,0xc500bf453810,0xbe00b945380f,0xb600b144370f,0xb000ab44380e,0xa900a544380d,0x9a009643380c,0x92009043380b,0x8b008943380a,0x7a0078423809,0x730071423808,0x6c006a423807,0x570056413806,0x4f004e413805,0x470047413804,0x270027403803,0x1c001c403802,0xf000f403801,0x403800,0x3f3800,0x3f3900,0x3f3901,0x3f3902,0x3f3903,0x3e3904,0x3e3905,0x3e3906,0x1700163e3907,0x2e002d3e3908,0x3e003c3e3909,0x4c004a3e390a,0x5800553e390b]
  | 35 => #[0x6400603e390c,0x6e006b3e390d,0x60005d3d390d,0x7900753e390e,0x7700723d390f,0x83007e3e390f,0x8d00873e3910,0x9700913e3a11,0xa000993e3a12,0xa800a13e3913,0xa900a23e3a13,0xb200aa3e3a14,0xbb00b23e3a15,0xc400ba3e3a16,0xcc00c23e3a17,0xd500ca3e3a18,0xdc00d13f3a18,0xe400d83f3a19,0xec00df3f3a1a,0xf400e73f3a1b,0xfc00ee3f3a1c,0x10a00fa403a1d,0x1120101403a1e,0x11a0108403a1f,0x122010e403a20,0x1260113413a20,0x12e0119413a21,0x1360120413a22,0x141012a423a23,0x1490130423a24,0x1520138423b25,0x15d0142433b26,0x15c0140433a26,0x168014b443b27,0x1700151443b28,0x17b015b453b29,0x1820160453b2a,0x18d0169463b2b,0x194016f463b2c,0x1980172473b2c,0x19f0177473b2d,0x1a90180483b2e,0x1b40188493b2f,0x1bb018d493b30,0x1be01904a3b30,0x1c501954a3b31,0x1c801974b3b31,0x1d0019c4b3b32,0x1da01a44c3b33,0x1e401ab4d3b34,0x1e501ad4d3c34,0x1ef01b44e3c35,0x1ee01b24e3b35,0x1f901bb4f3c36,0x1fc01bd503c36,0x20301c2503c37,0x20601c4513c37,0x20d01c8513c38,0x20f01cb523c38,0x21601cf523c39,0x21901d1533c39,0x22301d7543c3a,0x22c01dd553c3b,0x22f01df563c3b]
  | 36 => #[0x23801e4573c3c,0x23a01e6583c3c,0x24101ea583c3d,0x24401ec593c3d,0x24601ed5a3c3d,0x24f01f25b3c3e,0x25201f45c3c3e,0x25401f65d3c3e,0x25c01fc5d3d3f,0x25f01fe5e3d3f,0x25d01fb5e3c3f,0x26101ff5f3d3f,0x25f01fc5f3c3f,0x2630201603d3f,0x2650202613d3f,0x2680204623d3f,0x26a0205633d3f,0x2630202633d3e,0x2650204643d3e,0x2610203653d3d,0x25a0200653d3c,0x25401fd653d3b,0x24d01fa653d3a,0x24601f6653d39,0x24001f3653d38,0x23901f0653d37,0x23701ee643d37,0x23001ea643d36,0x22a01e7643d35,0x22301e3643d34,0x22101e1633d34,0x22201e3633e34,0x21b01e0633e33,0x21a01de633d33,0x21401da633d32,0x21201da623e32,0x20b01d4623d31,0x20501d2623e30,0x20301cf613e30,0x1fb01c9613d2f,0x1fc01cb613e2f,0x1f301c5603e2e,0x1ed01c0603e2d,0x1e401ba5f3e2c,0x1dd01b55f3e2b,0x1db01b35e3e2b,0x1d401ae5e3e2a,0x1ce01aa5e3e29,0x1cb01a75d3e29,0x1c501a35d3e28,0x1bb019b5c3e27,0x1b501975c3e26,0x1b201945b3e26,0x1ac018f5b3e25,0x1a9018c5a3e25,0x1a301885a3e24,0x1990180593e23,0x1900178583e22,0x1890173583e21,0x1860170573e21,0x180016b573e20,0x1760163563e1f,0x170015e563e1e,0x1660155553e1d]
  | 37 => #[0x15c014d543e1c,0x1560148543e1b,0x1530144533e1b,0x14c013f533e1a,0x1420136523e19,0x138012c513e18,0x12e0123503e17,0x128011e503e16,0x11d01144f3e15,0x113010a4e3e14,0x10d01054e3e13,0x10200fb4d3e12,0xfd00f64c3e12,0xf700f04c3e11,0xeb00e64b3e10,0xe500e04b3e0f,0xdf00db4a3e0f,0xda00d54a3e0e,0xcd00ca493e0d,0xc800c4493e0c,0xc100be483e0c,0xbb00b8483e0b,0xae00ac473e0a,0xa0009e463e09,0x9b0099463e08,0x920090453e08,0x8c008b453e07,0x7d007c443e06,0x6b006b433e05,0x660065433e04,0x580058423e04,0x520052423e03,0x3a003a413e02,0x380038413e01,0x403e00,0x3f3e00,0x3e3e01,0x3d3e02,0x3d3e03,0x3c3e03,0x3c3e04,0x3b3e05,0x3a3e06,0x3a3e07,0x393e08,0x383e09,0x383e0a,0x373e0a,0x373e0b,0x373e0c,0x363e0c,0x80005363e0d,0x80005353e0d,0xf000b353e0e,0x160010353e0f,0x1d0015343e10,0x230019333e11,0x29001d333e12,0x28001d323d13,0x330025323e14,0x320024313d15,0x3d002c313e16,0x41002f303e17,0x3b002b303d17]
  | 38 => #[0x420039303d18,0x49003f2f3e19,0x5e00532f3d1a,0x6300572e3d1b,0x7500692e3d1c,0x8600782e3d1d,0x8a007c2d3d1e,0x99008a2d3d1f,0x9e008e2c3d20,0xab009a2c3d21,0xb900a62c3d22,0xbd00aa2b3d23,0xca00b52b3d24,0xd600c02b3d25,0xe100cb2b3d26,0xe600ce2a3d27,0xf100d82a3d28,0xfc00e22a3d29,0x10700eb2a3d2a,0x11200f52a3d2b,0x11c00fd2a3d2c,0x12601062a3d2d,0x130010f2a3d2e,0x13a01172a3d2f,0x144011f2a3d30,0x14e01272a3d31,0x158012f2a3d32,0x16101362a3d33,0x16b013e2a3d34,0x16f01422b3d34,0x17801492b3d35,0x18101502b3d36,0x18601542c3d36,0x18f015b2c3d37,0x19801622c3d38,0x19c01662d3d38,0x1a5016c2d3d39,0x1b101762e3d3a,0x1db0195333c3d,0x1e3019b333c3e,0x1e7019e343c3e,0x1ea01a0353c3e,0x1f201a6353c3f,0x1f501a9363c3f,0x1f801ab373c3f,0x1fc01ae383c3f,0x1ff01b0393c3f,0x20201b33a3c3f,0x20501b63b3c3f,0x20801b83c3c3f,0x20901bd453b3c,0x20101b8453b3b,0x20401bb463b3b,0x1fc01b6463b3a,0x1ff01b8473b3a,0x161014b4e3821,0x15701424d3820,0x150013c4d381f,0x14301324d381d,0xea00e2493712,0xd100cc48370f,0xcb00c648370e,0xc400c047370e,0xbe00ba47370d]
  | 39 => #[0xb100ae46370c,0xab00a846370b,0x380038413601,0xf000f403601,0x403600,0x3f3600,0x3e3600,0x3e3601,0x3d3602,0x3d3603,0x3c3604,0x3b3604,0x37350a,0x35350d,0x34350e,0x34350f,0x33350f,0x333510,0x323511,0x313512,0x303513,0x303514,0x2d3417,0xd00092b341a,0x11000b2a341b,0x15000e2a341c,0x15000e29341c,0x19001029341d,0x1c001328341e,0x21001527341f,0x490039273420,0x2f0021263420,0x510040263421,0x590047253422,0x6f005c253423,0x73005e243324,0x650051233324,0x7a0064233325,0x6c0057223325,0x80006a223326,0x87006f213327,0x98007f213328,0x8e0075203328,0x9f0084203329,0xa500891f332a,0xb400971f332b,0xab008e1e332b,0xba009b1e332c,0xc000a01d332d,0xc400a21c322e,0xd200ae1c322f,0xca00a71b322f,0xd800b31b3230,0xd100ac1a3230,0xde00b71a3231,0xd700b1193231,0xe400bc193232,0xf100c7193233,0xeb00c1183233,0xf700cb183234,0xf100c5173234,0xfb00cd173135,0x10100d1163136,0x10d00db163137]
  | 40 => #[0x10700d6153137,0x11300df153138,0x10e00da143138,0x11a00e4143139,0x12500ed14313a,0x12300ea14303a,0x12000e813313a,0x12900ee13303b,0x13400f713303c,0x14000ff13303d,0x13d00fc132f3d,0x1480104132f3e,0x14d0109142f3e,0x1570110142f3f,0x15c0115152f3f,0x1590111152e3f,0x15e0115162e3f,0x1620119172e3f,0x167011d182e3f,0x1640119182d3f,0x16b0121192e3f,0x15f0116192d3e,0x163011a1a2d3e,0x168011e1b2d3e,0x162011b1c2d3d,0x167011f1d2d3d,0x15a01151d2c3c,0x15f01191e2c3c,0x163011d1f2c3c,0x15a01161f2c3b,0x15e011a202c3b,0x163011e212c3b,0x1590117212c3a,0x15e011b222c3a,0x1540115222c39,0x1590119232c39,0x15b0119242b39,0x1520113242b38,0x14d0110252b37,0x1520114262b37,0x14d0112272b36,0x1490110282b35,0x142010a292a34,0x144010d292b34,0x14901112a2b34,0x13e01082a2a33,0x143010c2b2a33,0x13a01062b2a32,0x13501032c2a31,0x13101012d2a30,0x12e00ff2e2a2f,0x13301042f2a2f,0x12a00fd2f2a2e,0x12800fa2f292e,0x12400f930292d,0x12100f731292c,0x11800f031292b,0x11d00f532292b,0x11400ee32292a,0x11100ed332929,0x10e00eb342928,0x10c00e9342828,0x10500e4342927,0x10200e3352926]
  | 41 => #[0x10100e0352826,0xf800d9352825,0xfe00df362825,0xf500d8362824,0xfb00de372824,0xf300d7372823,0xf000d6382822,0xe800cf382821,0xdf00c8382820,0xe600ce392820,0xdd00c739281f,0xdc00c539271f,0xda00c43a271e,0xd100bd3a271d,0xc900b63a271c,0xd000bd3b271c,0xc700b63b271b,0xbf00ae3b271a,0xbe00af3c2719,0xb500a73c2718,0xad009f3c2717,0xab009e3c2617,0xb400a63d2617,0xab009f3d2616,0xa300973d2615,0x9a00903d2614,0x9b00913e2613,0x9200893e2612,0x8900823e2611,0x8000793e2610,0x82007c3f250f,0x83007d3f260f,0x7a00753f260e,0x71006c3f250d,0x6800633f250c,0x5e005a3f250b,0x5400513f250a,0x4a00483f2509,0x530051402508,0x4a0048402407,0x4a0049402507,0x410040402506,0x380037402405,0x2e002e402404,0x240024402403,0x1a001a402402,0xe000e402401,0x402400,0x3f2400,0x3f2401,0x3f2302,0x3f2303,0x3f2304,0x3e2304,0x3e2305,0x3e2306,0x3e2307,0x1f001c3e2308,0x3d2309,0x21001e3d230a,0x1f001c3d220a,0x3400303d220b,0x2700233c220c,0x3b00363c220d]
  | 42 => #[0x4a00443c220e,0x44003d3b220f,0x52004b3b2210,0x4e00463a2211,0x5c00543a2212,0x5b00523a2112,0x68005e3a2113,0x66005b392114,0x720066392115,0x640059382115,0x710064382116,0x7d006f382117,0x700063372117,0x7d006e372118,0x880078372119,0x7d006d362119,0x87007536201a,0x87007535201b,0x93007f35201c,0x94007f34201d,0x9f008834201e,0x95007f33201e,0xa0008933201f,0xa20089322020,0xad0092322021,0xa20087311f21,0xad0090311f22,0xa40088301f22,0xaf0091301f23,0xb100922f1f24,0xbc009b2f1f25,0xb400932e1f25,0xbe009c2e1f26,0xc1009d2d1f27,0xc1009b2c1e28,0xc4009c2b1e29,0xcf00a42b1e2a,0xc7009e2a1e2a,0xcb009f291e2b,0xd500a7291e2c,0xce00a1281e2c,0xd900a9281e2d,0xd100a2271e2d,0xd900a6271d2e,0xdc00a8261d2f,0xd500a2251d2f,0xe000aa251d30,0xe400ac241d31,0xdd00a5231d31,0xe800ad231d32,0xe100a7221d32,0xec00af221d33,0xe800aa221c33,0xe100a5211c33,0xec00ac211c34,0xe500a6201c34,0xe900a81f1c35,0xed00aa1e1c36,0xf200ad1d1c37,0xed00a71d1b37,0xf200a91c1b38,0xeb00a41b1b38,0xf600ab1b1b39,0xf000a61a1b39]
  | 43 => #[0xfb00ad1a1b3a,0xf400a8191b3a,0xf900aa181b3b,0xf400a4181a3b,0xed009f171a3b,0xf800a6171a3c,0xf200a1161a3c,0xe6009515193c,0xf700a3151a3d,0xeb009714193d,0xf6009f14193e,0xf0009a13193e,0xe9009412193e,0xe3008e12183e,0xef009512183f,0xe8009011183f,0xda008310173f,0xd3007c10163f,0xc6007310163e,0xbf006b10153e,0xb1006210153d,0xb9006911153d,0xab005f11153c,0xac005e12143c,0x9d005412143b,0xa7005b13143b,0x98005113143a,0x92004e141439,0x890045141339,0x770039141338,0x830042151338,0x710036151337,0x6b0032161336,0x550023161335,0x65002f171335,0x580025171235,0x3c0014171234,0x520021181234,0x33000f181233,0x28000a191232,0x191131,0x1900041a1231,0x1a1130,0x1b1130,0x1b112f,0x1c112e,0x1c112d,0x1d112d,0x1d112c,0x1d102c,0x1e102c,0x1e102b,0x1f102a,0x201029,0x211028,0x221027,0x231026,0x230f26,0x230f25,0x240f25,0x250f24,0x250f23,0x260f22,0x270e21]
  | 44 => #[0x270f21,0x280f20,0x280e1f,0x290e1f,0x290e1e,0x2a0e1e,0x2a0e1d,0x2b0e1c,0x2c0e1b,0x2c0e1a,0x2d0d1a,0x2d0d19,0x2e0d19,0x2e0d18,0x2f0d17,0x300d16,0x300d15,0x310d15,0x310d14,0x320d14,0x320d13,0x330c12,0x340c11,0x340c10,0x350c10,0x350c0f,0x360c0e,0x360c0d,0x370b0d,0x370b0c,0x380b0c,0x380b0b,0x380b0a,0x390b0a,0x390b09,0x3a0b08,0x3b0b07,0x3b0b06,0x3c0b05,0x3c0a05,0x3c0a04,0x3d0a03,0x3d0a02,0x3e0a01,0x3f0a00,0x3f0900,0x400a00,0xb000b400901,0x3a0039410903,0x3f003d410904,0x51004f420904,0x550051420905,0x590054420906,0x660061430906,0x690062430807,0x6d0063430808,0x7c0070440809,0x80007044080a,0x84007044080b,0x91007d45080c,0x95007d45080d,0x99007d45080e,0x9d007d45080f,0x9c007d45070f]
  | 45 => #[0xa70089460710,0xab0089460711,0xaf0089460712,0xb30089460713,0xbe0094470714,0xbb0094470614,0xbf0094470615,0xc30094470616,0xc70094470617,0xcb0094470618,0xce0094470619,0xd2009447061a,0xd6009447061b,0xdc009e48061b,0xdb009e48051c,0xde009e48051d,0xe2009e48051e,0xe5009e48051f,0xe9009e480520,0xe00094470421,0xe30094470422,0xe60094470423,0xe90094470424,0xed0094470425,0xf00094470426,0xf30094470427,0xe20089460327,0xe40089460328,0xe70089460329,0xea008946032a,0xe8007d45032b,0xd3007d45022b,0xeb007d45032c,0xed007d45032d,0xd7007d45022d,0xd3007044022d,0xd5007044022e,0xd6007044022f,0xd50061430230,0xd60061430231,0xa90061430131,0xa8004f420132,0xa8004f420133,0xa60038410133,0xa70038410134,0x400034,0xa5000e400135,0x3f0035,0x3f0036,0x3e0037,0x3e0038,0x3d0038,0x3c0039,0x3b0039,0x3b003a,0x3a003a,0x3a003b,0x39003b,0x38003b,0x38003c,0x37003c,0x36003d,0x4000032c013f,0x2f00022b013f]
  | 46 => #[0x1200002a013f,0x29013f,0x29013e,0x55000928023e,0x47000627023e,0x21000126023d,0x68001026033d,0x25023d,0x5b000c25033d,0x4f000a25033c,0x3d000624033c,0x29000324033b,0x61001124043b,0x52000d23043b,0x42000923043a,0x2d0004230439,0x220439,0x220438,0x380007220538,0x190001220537,0x220536,0x220535,0x170001220635,0x220634,0x220633,0x220632,0x220631,0x220630,0x220730,0x22072f,0x22072e,0x23072e,0x23072d,0x23082c,0x23082b,0x24082b,0x24082a,0x240829,0x240828,0x250828,0x250827,0x250826,0x250926,0x260926,0x260925,0x260924,0x270923,0x270922,0x280a21,0x280a20,0x290920,0x290a1f,0x2a0a1e,0x2a0a1d,0x2b0a1c,0x2b0a1b,0x2c0b1a,0x2c0b19,0x2d0b18,0x2e0b17,0x2f0b16,0x2f0b15,0x300b14,0x300b13]
  | 47 => #[0x310c13,0x310c12,0x320c11,0x320c10,0x330c0f,0x340c0f,0x340c0e,0x340d0d,0x350d0d,0x360d0c,0x360d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x3a0d07,0x3a0d06,0x3a0e05,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00,0x3f0f00,0x400f00,0xc000c400e01,0x380038410f01,0x380038410f02,0x4f004f420f03,0x610061430f04,0x650062430f05,0x710070440f05,0x740071440f06,0x7f007d451006,0x83007f451007,0x90008b461008,0x94008e461009,0x9d0096471009,0xa1009947100a,0xac00a348100b,0xb000a648100c,0xbc00af49100d,0xc600b74a100e,0xcb00bb4a110f,0xd200c14b110f,0xdc00c84c1110,0xe000ca4c1111,0xea00d04d1112,0xee00d14d1113,0xf300d54e1113,0xf800d64e1114,0x10200e04f1215,0x10a00e0501116,0x10b00e4501216,0x10f00e5501217,0x11800e7511218,0x11d00e8511219,0x12100ed521219,0x12600ed52121a,0x12e00f453121b,0x13000f453131b,0x13800fa54131c]
  | 48 => #[0x13d00fa54131d,0x14100fa54131e,0x145010055131e,0x14a010055131f,0x14e010656131f,0x1520106561320,0x15a010c571321,0x15f010c571322,0x165010c571423,0x1690112581423,0x16d0112581424,0x1710118591424,0x1750118591425,0x17a0118591426,0x182011d5a1427,0x186011d5a1428,0x18e01235b1429,0x19001235b1529,0x19501235b152a,0x19d01285c152b,0x1a101285c152c,0x1a601285c152d,0x1a9012d5d152d,0x1b0012d5d162e,0x1b2012d5d152f,0x1b5012d5d162f,0x1ba012d5d1630,0x1bd01325e1630,0x1c101325e1631,0x1c601325e1632,0x1c901325e1732,0x1ce01325e1733,0x1d201325e1734,0x1da01385f1735,0x1d701325e1735,0x1df01385f1736,0x1e301385f1737,0x1e601385f1837,0x1eb01385f1838,0x1e901325e1838,0x1ee01325e1839,0x1f301325e183a,0x1f601325e193a,0x1fb01325e193b,0x1f801325d193b,0x1fd01325d193c,0x206013b5d1a3d,0x203013b5c1a3d,0x20001325c193d,0x208013b5c1a3e,0x206013b5b1a3e,0x20701445a1b3e,0x2090144591b3f,0x2070144581b3f,0x2050144571b3f,0x208014d571c3f,0x205014c561c3f,0x203014c551c3f,0x200014c541c3f,0x2010153531d3f,0x1fe0153521d3f,0x1f90152521d3e,0x1f60152511d3e,0x1f40151501d3e]
  | 49 => #[0x1f101504f1d3e,0x1ee01574f1e3d,0x1eb01564e1e3d,0x1e901554d1e3d,0x1e301544d1e3c,0x1e001534c1e3c,0x1dd01524b1e3c,0x1d701514b1e3b,0x1da01584b1f3b,0x1d701564a1f3b,0x1ce0153491f3a,0x1cb0152481f3a,0x1c50150481f39,0x1c2014f471f39,0x1bc014d471f38,0x1b9014b461f38,0x1bb0150462038,0x1b2014c452037,0x1ab014a452036,0x1a80148442036,0x1a20145442035,0x19e0143432035,0x1980140432034,0x194013e422034,0x1970142422134,0x190013f422133,0x18d013d412133,0x186013a412132,0x17c0133402131,0x1750130402130,0x171012d3f2130,0x16a01293f212f,0x16501283f222e,0x16101253e222e,0x15a01213e222d,0x14e01183d222c,0x14701143d222b,0x13b010b3c222a,0x13401063c2229,0x13601093c2329,0x12e01043c2328,0x12200fa3b2327,0x11a00f43b2326,0x11200ef3b2325,0x10b00e93b2324,0x10500e43a2324,0xfd00de3a2323,0xf500d73a2322,0xf700da3a2422,0xef00d33a2421,0xe600cd3a2420,0xde00c63a241f,0xcf00b839241e,0xc600b139241d,0xbd00a939241c,0xb400a239241b,0xac009b39251a,0xa20093392519,0xa10091392419,0x98008a392518,0x8e0081392517,0x830077392516,0x78006d392515,0x6b0061392514]
  | 50 => #[0x6d00643a2513,0x6200593a2612,0x53004b3a2511,0x44003e3a2610,0x31002b3a260f,0xf000a3a260e,0x21001c3b260d,0x3b260c,0x3b260b,0x3b260a,0x3c2609,0x3c2708,0x3c2707,0x3d2706,0x3d2705,0x3d2704,0x3e2703,0x3e2702,0x3e2701,0x3f2701,0x3f2a00,0x402a00,0xf000f402a01,0x390039412a02,0x3f003f412a03,0x460045412b04,0x5c005b422b05,0x620061422a06,0x630061422b06,0x750073432b07,0x7b0079432b08,0x850083442b08,0x8b0088442b09,0x91008e442b0a,0x9a0097452b0a,0xa0009c452b0b,0xad00a9462b0c,0xb300ae462b0d,0xb900b4462b0e,0xc100bb472c0e,0xc700c0472c0f,0xd300cc482c10,0xd900d1482c11,0xe500dc492c12,0xf000e74a2c13,0xf600ec4a2c14,0x10100f64b2c15,0x10700fa4b2c16,0x10c00ff4c2c16,0x11201044c2c17,0x11d010d4d2c18,0x12301134d2d19,0x12801184e2d19,0x12e011c4e2d1a,0x13801254f2d1b,0x142012d502d1c,0x1480132502d1d,0x14c0136512d1d,0x152013a512d1e,0x156013e522d1e,0x15b0142522d1f,0x165014a532d20,0x16c0150532e21,0x16f0153542e21]
  | 51 => #[0x1740156542d22,0x179015b552e22,0x17f015f552e23,0x1880166562e24,0x191016d572e25,0x19b0174582e26,0x1a00177582e27,0x1a4017a592e27,0x1aa017e592e28,0x1b301845a2e29,0x1b701895b2f29,0x1bd018d5b2f2a,0x1c501905c2e2b,0x1c601935c2f2b,0x1cc01965c2f2c,0x1cf01985d2f2c,0x1d5019c5d2f2d,0x1d7019e5e2f2d,0x1e001a35f2f2e,0x1e601a65f2f2f,0x1e901a9602f2f,0x1ef01ab602f30,0x1f201ad612f30,0x1f901b3613031,0x20201b8623032,0x20001b5622f32,0x20a01bc633033,0x21301c1643034,0x21b01c5653035,0x22401c9663036,0x22a01cb663037,0x22e01d0673137,0x23401d2673138,0x23501cf683038,0x23601d3683138,0x23c01d5683139,0x23f01d7693139,0x24501d869313a,0x24701da6a313a,0x24d01db6a313b,0x24f01dc6b313b,0x25501de6b313c,0x25701e26b323c,0x25901e36c323c,0x25f01e56c323d,0x26801e76d323e,0x26901eb6d333e,0x26f01ed6d333f,0x26f01f06c343f,0x26901ef6c343e,0x26701ee6b343e,0x25e01eb6a343d,0x25e01ee69353d,0x25601e869343c,0x25701ec69353c,0x25501ea68353c,0x24f01e868353b,0x24d01e767353b,0x24601e567353a,0x24401e366353a,0x23b01df653539,0x23901de643539,0x23301db643538,0x23201dc633638]
  | 52 => #[0x22b01d9633637,0x22a01d7633537,0x22901d8623637,0x22201d5623636,0x22001d3613636,0x21a01d0613635,0x21701ce603635,0x20e01c95f3634,0x20801c55f3633,0x20501c35e3633,0x1ff01c05e3632,0x1fc01bd5d3632,0x1f601ba5d3631,0x1f301b85c3631,0x1ed01b45c3630,0x1ea01b25b3630,0x1e301ae5b362f,0x1e201ad5a372f,0x1db01a95a372e,0x1d901a759372e,0x1d201a359372d,0x1c9019c58372c,0x1bf019557372b,0x1b6018e56372a,0x1ac0187553729,0x1a60182553728,0x1a3017f543728,0x19c017b543727,0x1990177533727,0x1930173533726,0x18f0170523726,0x189016b523725,0x1820166523724,0x1800164513824,0x179015f513823,0x175015b503723,0x16f0157503822,0x16c01534f3822,0x165014e4f3821,0x15f01494f3820,0x15b01454e3820,0x15401404e381f,0x13f012e4c381d,0x13901284c381c,0x12e011f4b381b,0x12701194b381a,0x12301154a381a,0x11c010f4a3819,0x1110105493818,0x10a00ff493817,0xff00f4483816,0xf800ef483815,0xf300e9473815,0xec00e3473814,0xe600de473913,0xe000d8463913,0xd900d2463912,0xd200cc463911,0xcc00c6453911,0xc500bf453910,0xbe00b945390f,0xb700b244390f,0xb000ac44390e,0xa900a544390d]
  | 53 => #[0x9a009743390c,0x93009043390b,0x8c008943390a,0x7a0078423909,0x730071423908,0x6c006a423907,0x570056413906,0x4f004e413905,0x470047413904,0x270027403903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3e3a04,0x3e3a05,0x3e3a06,0x1800173e3a07,0x2f002d3e3a08,0x3f003d3e3a09,0x4c004a3e3a0a,0x5900563e3a0b,0x6400613e3a0c,0x6f006b3e3a0d,0x61005d3d3a0d,0x7900753e3a0e,0x7800733d3a0f,0x83007f3e3a0f,0x8d00883e3a10,0x9700913e3b11,0xa0009a3e3b12,0xaa00a33e3b13,0xb300ab3e3b14,0xbc00b33e3b15,0xc400bb3e3b16,0xcd00c33e3b17,0xd600cb3e3b18,0xdc00d23f3b18,0xe500d93f3b19,0xed00e03f3b1a,0xf500e73f3b1b,0xfd00ef3f3b1c,0x10b00fb403b1d,0x1130102403b1e,0x11b0109403b1f,0x1230110403b20,0x1270114413b20,0x12f011b413b21,0x1360121413b22,0x142012b423b23,0x14a0132423b24,0x1520139423c25,0x15e0143433c26,0x169014d443c27,0x1710153443c28,0x17c015c453c29,0x1830162453c2a,0x18e016b463c2b,0x1950170463c2c]
  | 54 => #[0x1990173473c2c,0x1a00179473c2d,0x1ab0181483c2e,0x1b50189493c2f,0x1bc018f493c30,0x1bf01914a3c30,0x1c701974a3c31,0x1ca01994b3c31,0x1d1019e4b3c32,0x1db01a64c3c33,0x21101cd523d38,0x21801d1523d39,0x21a01d3533d39,0x22401d9543d3a,0x22e01df553d3b,0x23001e1563d3b,0x23901e7573d3c,0x23c01e9583d3c,0x24301ed583d3d,0x24501ee593d3d,0x24801f05a3d3d,0x25101f55b3d3e,0x25301f75c3d3e,0x25601f95d3d3e,0x2620206653e3d,0x25c0203653e3c,0x25501ff653e3b,0x24e01fc653e3a,0x24801f9653e39,0x24101f6653e38,0x23a01f2653e37,0x23801f0643e37,0x23201ed643e36,0x22b01e9643e35,0x22401e5643e34,0x21501dc633e32,0x20c01d6623e31,0x380038413d01,0x3f3d00,0x3d3d02,0x3d3d03,0x3b3d05,0x3a3d06,0x3a3d07,0x393d08,0x383d09,0x383d0a,0x373d0a,0x373d0b,0x373d0c,0x363d0c,0x20001363d0d,0x20001353d0d,0x90007353d0e,0x11000c353d0f,0x170010343d10,0x1d0015333d11,0x230019333d12,0x2e0021323d14,0x370027313d16,0x47003d2f3d19,0x20201b03b3a3f,0x20501b33c3a3f,0x20801b53d3a3f]
  | 55 => #[0x20b01b83e3a3f,0x20601b63f3a3e,0x20901b8403a3e,0x20c01ba413a3e,0x20701b8423a3d,0x20901ba433a3d,0x20201b6433a3c,0x20101b646393b,0x1fc01b347393a,0x1f701b1483939,0x1f001ad483938,0x1f301af493938,0x1eb01ab493937,0x1ee01ad4a3937,0x1e701a94a3936,0x1e301a64b3935,0x1db01a24b3934,0x1d701a04c3933,0x1d0019b4c3932,0x1cc01994d3931,0x1c401924d3830,0x1bd018e4d382f,0x1b9018c4e382e,0x1b201874e382d,0x1ab01824e382c,0x1a4017d4e382b,0x19e01784e382a,0x19701734e3829,0x190016e4e3828,0x18901694e3827,0x18201644e3826,0x17c015f4e3825,0x17b015e4e3725,0x175015a4e3824,0x16e01544e3723,0x167014f4e3722,0x16101494e3721,0x15601404d3720,0x150013b4d371f,0x14301314d371d,0x13c012c4d371c,0x13201224c371b,0x12b011d4c371a,0x12501174c3719,0x11a010d4b3718,0x11401084b3717,0x11301074b3617,0x10d01024b3616,0x10700fd4b3615,0x10100f84a3615,0xfb00f24a3614,0xf500ed4a3613,0xe900e2493612,0xe300dc493611,0xd700d1483610,0xd100cb48360f,0xcb00c648360e,0xc400bf47360e,0xbe00ba47360d,0xb800b447360c,0xb100ad46360c,0xab00a846360b,0x9d009a45360a,0x9c009a45350a]
  | 56 => #[0x960094453609,0x870086443608,0x810080443507,0x70006f433506,0x6b006a433505,0x570057423504,0x520051423503,0x400040413503,0x3a003a413502,0x380038413501,0x3e3500,0x3e3501,0x3d3502,0x3d3402,0x3d3503,0x3c3504,0x3b3404,0x3b3405,0x3b3406,0x3a3407,0x393407,0x393408,0x383409,0x37340a,0x37340b,0x36340c,0x35340d,0x34340e,0x34340f,0x33340f,0x333310,0x323311,0x313312,0x303313,0x303314,0x2f3315,0x2e3316,0x2e3317,0x2d3317,0x2c3318,0x100012c3319,0x600032b331a,0xa00062a331b,0xe00092a331c,0xe000929331c,0x6000329321c,0x9000629321d,0xd000828321e,0x10000b27321f,0x410031273220,0x230015263220,0x490039263221,0x310021253221,0x520040253222,0x690056253223,0x5a0047243223,0x70005b243224,0x61004d233224,0x770061233225,0x690054223225,0x7b0063223126,0x810069213127,0x930079213128,0x88006f203128]
  | 57 => #[0x99007e203129,0xa000831f312a,0xaf00911f312b,0xa600881e312b,0xb500961e312c,0xac008d1d312c,0xbb009a1d312d,0xc1009f1c312e,0xbf009c1c302e,0xcf00ab1c312f,0xc800a41b312f,0xc500a11b302f,0xd300ad1b3030,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xdf00b6193032,0xec00c1193033,0xe500ba183033,0xf200c5183034,0xeb00bf173034,0xf500c6172f35,0xf800ca173035,0xfe00ce163036,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0x10e00d9152f38,0x10800d3142f38,0x11400dd142f39,0x12000e6142f3a,0x11d00e3142e3a,0x11a00e1132f3a,0x12600ea132f3b,0x12300e7132e3b,0x12f00f0132e3c,0x13a00f8132e3d,0x13700f5132d3d,0x1450101132e3e,0x14200fd132d3e,0x1470101142d3e,0x1520109142d3f,0x156010d152d3f,0x153010a152c3f,0x158010e162c3f,0x15d0112172c3f,0x1610116182c3f,0x15e0112182b3f,0x1630116192b3f,0x159010f192b3e,0x15e01131a2b3e,0x16201171b2b3e,0x15d01141c2b3d,0x15a01101c2a3d,0x16101181d2b3d,0x15f01141d2a3d,0x155010e1d2a3c,0x15901121e2a3c,0x15e01161f2a3c,0x154010f1f2a3b,0x1590113202a3b,0x15e0117212a3b,0x1540110212a3a,0x1590114222a3a]
  | 58 => #[0x156011122293a,0x14d010a222939,0x151010e232939,0x1560113242939,0x14d010c242938,0x148010a252937,0x14d010e262937,0x148010c272936,0x1460108272836,0x1440109282935,0x1420106282835,0x13d0104292834,0x14201082a2834,0x13901022a2833,0x13e01062b2833,0x13501002b2832,0x13100fe2c2831,0x12d00fc2d2830,0x12700f72e272f,0x12c00fb2f272f,0x12400f52f272e,0x12000f330272d,0x11d00f131272c,0x11400eb31272b,0x11900f032272b,0x11100e932272a,0x10f00e732262a,0x10c00e5332629,0x10900e4342628,0x10000dd342627,0xfd00dc352626,0xf400d5352625,0xfb00db362625,0xf200d4362624,0xf800da372624,0xee00d1372523,0xef00d3372623,0xed00d2382622,0xe300c9382521,0xdb00c2382520,0xe100c8392520,0xd900c139251f,0xd700c13a251e,0xcf00ba3a251d,0xc600b33a251c,0xc500b13a241c,0xcd00ba3b251c,0xc500b33b251b,0xbb00aa3b241a,0xba00aa3c2419,0xb200a33c2418,0xa9009b3c2417,0xb200a43d2417,0xa9009c3d2416,0xa100953d2415,0x98008d3d2414,0x99008f3e2413,0x9100873e2412,0x9000863e2312,0x87007f3e2311,0x7e00763e2310,0x81007a3f230f,0x7800723f230e,0x6f006a3f230d]
  | 59 => #[0x6600623f230c,0x5d00593f230b,0x5300503f230a,0x53004f3f220a,0x4900463f2209,0x520050402208,0x490048402207,0x40003f402206,0x370036402205,0x2e002d402204,0x240024402203,0x1a0019402202,0x190019402102,0xe000e402101,0x402100,0x3f2100,0x3f2101,0x3f2102,0x3f2103,0x3f2104,0x3e2004,0x3e2005,0x3e2006,0x3e2007,0x1b00193e2008,0x3d2009,0x1c00193d200a,0x31002d3d200b,0x24001f3c200c,0x3600313c1f0d,0x4600403c1f0e,0x3f00393b1f0f,0x4e00473b1f10,0x4a00413a1f11,0x58004f3a1f12,0x65005a3a1f13,0x620057391f14,0x6d0061391e15,0x5f0052381e15,0x6c005e381e16,0x780069381e17,0x6b005c371e17,0x770067371e18,0x830072371e19,0x770066361e19,0x830071361e1a,0x830070351e1b,0x8f007a351e1c,0x8c0077351d1c,0x8d0077341d1d,0x980080341d1e,0x8e0077331d1e,0x9a0080331d1f,0x9b0081321d20,0xa6008a321d21,0x9d0081311d21,0xa8008a311d22,0x9e0081301d22,0xaa008b301d23,0xa70087301c23,0xa900882f1c24,0xb400912f1c25,0xab00892e1c25,0xb600912e1c26]
  | 60 => #[0xb900922d1c27,0xbb00932c1c28,0xbe00942b1c29,0xc500992b1b2a,0xbe00922a1b2a,0xc10093291b2b,0xcb009b291b2c,0xc40094281b2c,0xce009c281b2d,0xc70096271b2d,0xd2009e271b2e,0xd5009f261b2f,0xce0099251b2f,0xca0094251a2f,0xd5009c251a30,0xd8009d241a31,0xd10097231a31,0xdc009f231a32,0xd50099221a32,0xe000a0221a33,0xdb009b221933,0xd9009a211a33,0xe300a2211a34,0xd80097201934,0xdc00981f1935,0xe0009a1e1936,0xe4009c1d1937,0xdf00961d1837,0xe300981c1838,0xdc00921b1838,0xe700991b1839,0xe000941a1839,0xeb009b1a183a,0xe5009619183a,0xe9009818183b,0xe3009118173b,0xdc008b17173b,0xe8009317173c,0xe1008d16173c,0xda008815173c,0xe6008f15173d,0xdf008a14173d,0xd8008314163d,0xe4008a14163e,0xdd008513163e,0xd6007f12163e,0xce007712153e,0xe2008712163f,0xda007f12153f,0xd3007a11153f,0xc4006c10143f,0xbb006310133f,0xad005a10133e,0x9e005110133d,0x94004710123d,0x9e004f11123d,0x8f004411123c,0x8e004312113c,0x99004c12123c,0x89004212123b,0x7d003812113b,0x89004013113b,0x78003513113a,0x720032141139]
  | 61 => #[0x640027141039,0x4c0019141038,0x5e0024151038,0x440015151037,0x3c0011161036,0x161035,0x33000d171035,0x170f35,0x170f34,0x180f34,0x180f33,0x190f32,0x190e31,0x1a0f31,0x1a0e30,0x1b0e30,0x1b0e2f,0x1c0e2e,0x1c0e2d,0x1d0e2d,0x1d0e2c,0x1d0d2c,0x1e0d2c,0x1e0d2b,0x1f0d2a,0x200d29,0x210d28,0x220d27,0x230d26,0x230c26,0x230c25,0x240c25,0x250c24,0x250c23,0x260c22,0x270b21,0x280b20,0x280b1f,0x290b1f,0x290b1e,0x2a0b1e,0x2a0b1d,0x2b0b1c,0x2c0b1b,0x2d0a1a,0x2d0a19,0x2e0a19,0x2e0a18,0x2f0a17,0x300a16,0x300a15,0x310915,0x310a14,0x320a14,0x320913,0x330912,0x340911,0x340910,0x350910,0x35090f,0x36090e,0x36090d,0x37080d,0x37080c]
  | 62 => #[0x38080c,0x38080b,0x38080a,0x39080a,0x390809,0x3a0808,0x3b0807,0x3b0806,0x3c0805,0x3c0705,0x3c0704,0x3d0703,0x3d0702,0x3e0701,0x3f0700,0x3f0600,0x400600,0xa000a400601,0x380038410602,0x390038410603,0x3d003a410604,0x50004f420604,0x53004f420605,0x57004f420606,0x640061430606,0x670061430507,0x6a0061430508,0x790070440509,0x7c007044050a,0x80007044050b,0x8d007d45050c,0x8b007d45040c,0x8e007d45040d,0x91007d45040e,0x95007d45040f,0xa00089460410,0xa30089460411,0xa70089460412,0xaa0089460413,0xb40094470414,0xb00094470314,0xb30094470315,0xb50094470316,0xb80094470317,0xbb0094470318,0xbe0094470319,0xb50094470219,0xc1009447031a,0xc4009447031b,0xc0009e48021b,0xc2009e48021c,0xc4009e48021d,0xc6009e48021e,0xc8009e48021f,0xca009e480220,0xa90094470121,0xaa0094470122,0xab0094470123,0xab0094470124,0xac0094470125,0x940094470025,0xac0094470126,0x940094470027,0x890089460027]
  | 63 => #[0x890089460028,0x890089460029,0x89008946002a,0x7d007d45002b,0x7d007d45002c,0x7d007d45002d,0x70007044002d,0x70007044002e,0x70007044002f,0x610061430030,0x610061430031,0x4f004f420032,0x4f004f420033,0x380038410033,0x380038410034,0x400035,0xb4001b34023e,0xae001a33023e,0xa9001932023e,0xa7001831023f,0xc3002630033f,0x9a00162f023f,0xbd00252f033f,0xb700232e033f,0xb100222d033f,0xc5002e2c043f,0xbe002d2b043f,0xb8002b2a043f,0xb1002929043f,0xaa002829043e,0xba003328053e,0xb3003027053e,0xa4002b26053d,0xb7003826063d,0xb0003525063d,0xa8003325063c,0x9f002f24063c,0x96002c24063b,0xa8003924073b,0xa0003523073b,0x96003123073a,0x8c002d230739,0x9d0039230839,0x930034220839,0x88002f220838,0x7c002a220837,0x6f0024220836,0x61001d220835,0x730029220935,0x650022220934,0x540019220933,0x3f000f220932,0x400012220a31,0x220930,0x200005220a30,0x220a2f,0x220a2e,0x230a2e,0x230a2d,0x230b2c,0x230b2b,0x240b2b,0x240b2a,0x240b29]
  | 64 => #[0x240b28,0x250b28,0x250b27,0x250b26,0x250c26,0x260c26,0x260c25,0x260c24,0x270c23,0x270c22,0x270d22,0x280d21,0x280d20,0x290d20,0x290d1f,0x2a0d1e,0x2a0d1d,0x2b0d1c,0x2b0d1b,0x2c0e19,0x2d0e18,0x2e0e17,0x2f0e16,0x2f0e15,0x2f0f15,0x300f14,0x300e13,0x310f13,0x310f12,0x320f11,0x320f10,0x330f0f,0x340f0f,0x340f0e,0x34100d,0x35100d,0x36100c,0x36100b,0x37100a,0x381009,0x381008,0x391007,0x3a1007,0x3a1006,0x3a1105,0x3b1105,0x3c1104,0x3c1103,0x3d1102,0x3e1101,0x3e1100,0x3f1100,0x3f1200,0x401200,0xd000c401101,0x380038411201,0x380038411202,0x4f004f421203,0x610061431204,0x650064431205,0x710070441205,0x750073441206,0x80007e451306,0x840081451307]
  | 65 => #[0x91008d461308,0x960090461309,0x9e0099471309,0xa2009c47130a,0xae00a648130b,0xb200a948130c,0xbe00b349130d,0xc900bc4a130e,0xce00c04a140f,0xd400c64b140f,0xde00ce4c1410,0xe200d14c1411,0xec00d84d1412,0xf100db4d1413,0xf600df4e1413,0xfb00e14e1414,0x10400e84f1415,0x10d00ed501416,0x10e00f1501516,0x11300f2501517,0x11c00f8511518,0x12100f9511519,0x12500fc521519,0x12a00fe52151a,0x132010153151b,0x13c010a54161c,0x141010b54161d,0x144010654151e,0x14a010e55161e,0x14e010f55161f,0x152011056161f,0x1570111561620,0x15f0112571621,0x1640113571622,0x16a011b571723,0x16e011c581723,0x173011c581724,0x176011d591724,0x17b011d591725,0x180011d591726,0x188011e5a1727,0x18c011e5a1728,0x19401235b1729,0x19601285b1829,0x19b01285b182a,0x1a301285c182b,0x1a801285c182c,0x1ad01285c182d,0x1b0012d5d182d,0x1b5012d5d182e,0x1ba012d5d182f,0x1bc01325d192f,0x1c101325d1930,0x1c401325e1930,0x1c901325e1931,0x1ce01325e1932,0x1d5013b5e1a33,0x1d801325e1934,0x1da013b5e1a34,0x1e2013b5f1a35,0x1df013b5e1a35,0x1e7013b5f1a36,0x1ec013b5f1a37,0x1ef01445f1b37]
  | 66 => #[0x1f401445f1b38,0x1f101445e1b38,0x1f701445e1b39,0x1fc01445e1b3a,0x1ff014d5e1c3a,0x204014d5e1c3b,0x201014d5d1c3b,0x207014d5d1c3c,0x20c014d5d1c3d,0x209014d5c1c3d,0x20c01565c1d3d,0x21201565c1d3e,0x20f01565b1d3e,0x20d01565a1d3e,0x213015e591e3f,0x210015e581e3f,0x20e015d571e3f,0x20b015d561e3f,0x20e0165561f3f,0x20c0164551f3f,0x2090164541f3f,0x2070163531f3f,0x2040162521f3f,0x1ff0162521f3e,0x201016952203e,0x1ff016851203e,0x1fc016750203e,0x1fa01664f203e,0x1f401654f203d,0x1f101644e203d,0x1f4016a4e213d,0x1f101694d213d,0x1eb01684d213c,0x1e801674c213c,0x1e501654b213c,0x1df01644b213b,0x1dc01624a213b,0x1d3015f49213a,0x1d6016449223a,0x1d3016348223a,0x1cc0161482239,0x1c9015f472239,0x1c3015d472238,0x1c0015b462238,0x1b60156452237,0x1b20158452336,0x1af0156442336,0x1a80153442335,0x1a50150432335,0x19e014d432334,0x19b014b422334,0x1940147422333,0x1910145412333,0x18a0141412332,0x18c0145412432,0x182013e402431,0x17b013b402430,0x17701373f2430,0x17001333f242f,0x169012f3f242e,0x165012b3e242e,0x15d01273e242d,0x15401213d252c,0x14b011a3d242b]
  | 67 => #[0x14c011c3d252b,0x14001133c252a,0x139010e3c2529,0x13201093c2528,0x12500ff3b2527,0x11d00f93b2526,0x11f00fb3b2626,0x11700f63b2625,0x10e00ed3b2524,0x10a00ea3a2624,0x10200e43a2623,0xfa00de3a2622,0xf200d73a2621,0xe900d13a2620,0xe100ca3a261f,0xd200bc39261e,0xca00b639271d,0xc100af39271c,0xb800a739271b,0xae009e39271a,0xa50096392719,0x9b008d392718,0x900084392717,0x86007a392716,0x87007b392816,0x7b0071392815,0x6f0066392814,0x7000683a2813,0x64005c3a2812,0x56004f3a2811,0x4700413a2810,0x34002f3a280f,0x1700123a280e,0x2600223b290d,0x3b290c,0x3b280b,0x3b290b,0x3b290a,0x3c2909,0x3c2908,0x3c2907,0x3d2906,0x3d2905,0x3d2904,0x3e2903,0x3e2a03,0x3e2a02,0x3e2a01,0x3f2a01,0x560055422804,0x6e006d432806,0xa700a346290b,0xba00b547290d,0xcc00c548290f,0xd800d0492910,0xde00d6492a11,0xe900e04a2a12,0xf500eb4b2a13,0xfa00ef4b2a14,0x10500f94c2a15,0x11601074d2a17,0x12001104e2a18,0x12601144e2a19,0x12b011a4f2b19]
  | 68 => #[0x131011e4f2b1a,0x13a0126502a1b,0x13b0127502b1b,0x15d0143532b1f,0x167014b542b20,0x1700152552b21,0x1760156552b22,0x180015f562c23,0x18a0165572c24,0x193016c582c25,0x19c0173592c26,0x1a501795a2c27,0x1ab017c5a2c28,0x1bc01885c2c2a,0x1c601905d2d2b,0x1cf01965e2d2c,0x1d8019b5f2d2d,0x1e001a0602d2e,0x1f901af622e31,0x20001b0632d32,0x20101b3632e32,0x20a01b8642e33,0x21201bb652e34,0x21b01bf662e35,0x22301c2672e36,0x22901c4672e37,0x26201dd6c303e,0x26a01e36c313f,0x26901e66b323f,0x26101e46a323e,0x26301e86a333e,0x25801e468333d,0x25001e167333c,0x24701de66333b,0x23f01db65333a,0x23601d7643339,0x23501d9633439,0x22c01d4623438,0x22401d0613437,0x21b01cb603436,0x21201c65f3435,0x20901c15e3434,0x20101be5d3533,0x1fa01b95d3432,0x1f801b95c3532,0x1ef01b35b3531,0x1e601ad5a3530,0x1dd01a759352f,0x1d301a058352e,0x1cd019c58352d,0x1ca019a57352d,0x1c4019657352c,0x1c1019356352c,0x1ba018f56352b,0x1b2018955362a,0x1a70180543529,0x1a80182543629,0x19f017b533628,0x1950173523627,0x18b016b513626,0x1850166513625,0x17b015e503624,0x17001564f3623,0x166014d4e3622]
  | 69 => #[0x16001484e3621,0x155013f4d3620,0x14b01364c361f,0x14401314c361e,0x14501324c371e,0x13a01294b371d,0x13401234b371c,0x12901194a371b,0x11e010f49371a,0x117010a493719,0x10b00ff483718,0x10500f9483717,0xf900ef473716,0xe600dd463714,0xd200cb453712,0xbe00b8443810,0xb700b244380f,0xa800a443380e,0xa1009d43380d,0x89008642380b,0x82007f42380a,0x670065413808,0x5f005d413807,0x320031403804,0x3f3904,0x1b001a3f3905,0xb100aa3f3913,0xb200aa3f3a13,0xba00b23f3a14,0xc300ba3f3a15,0xcb00c23f3a16,0xd300c93f3a17,0xe200d7403a18,0xea00de403a19,0xf200e6403a1a,0xfa00ed403a1b,0x10200f3403a1c,0x10700f8413a1c,0x10f00ff413a1d,0x1170106413a1e,0x11f010c413a1f,0x1230111423a1f,0x12b0117423a20,0x132011e423a21,0x13e0128433a22,0x146012e433a23,0x1510138443a24,0x159013f443b25,0x1610145443b26,0x1640148453a26,0x1650149453b26,0x16c014f453b27,0x1770158463b28,0x17e015e463b29,0x1820161473b29,0x1890167473b2a,0x190016c473b2b,0x194016f483b2b,0x19b0175483b2c,0x19e0178493b2c,0x1a5017d493b2d,0x1b001854a3b2e,0x1ba018d4b3b2f,0x1c101924b3b30]
  | 70 => #[0x1c401954c3b30,0x1cb019a4c3b31,0x1ce019d4d3b31,0x1d601a24d3b32,0x1e001a94e3b33,0x1e901b04f3b34,0x1eb01b24f3c34,0x1f501b9503c35,0x1f301b7503b35,0x1fe01c0513c36,0x20101c2523c36,0x20801c6523c37,0x20b01c9533c37,0x21201cd533c38,0x21401cf543c38,0x21b01d3543c39,0x21e01d5553c39,0x22801db563c3a,0x23101e1573c3b,0x23301e3583c3b,0x23d01e8593c3c,0x23f01ea5a3c3c,0x24901ef5b3c3d,0x24b01f15c3c3d,0x25601f75e3c3e,0x25901f95f3c3e,0x26201fe603c3f,0x26401ff613c3f,0x26c0207643d3f,0x26e0208653d3f,0x2680206653d3e,0x26a0207663d3e,0x2630204663d3d,0x25d0201663d3c,0x25601fe663d3b,0x24f01fb663d3a,0x24901f8663d39,0x24201f5663d38,0x23301ec653d36,0x22c01e9653d35,0x21e01e2643e33,0x20d01d6633d31,0x1f601c7613e2e,0x1e701bc603e2c,0x16c015a553e1e,0x12301194f3e16,0x10801004d3e13,0xa600a4463e0a,0x100010403e01,0x393e09,0x1d0015353e10,0x230019343e11,0x29001d343e12,0x28001d333d13,0x330025333e14,0x320024323d15,0x410037313e17,0x3d0035313d17,0x5b0051303e19,0x7100652f3d1b,0x8100752f3d1c,0x9500862e3d1e,0xa300932e3d1f,0xa700972d3d20]
  | 71 => #[0xb400a32d3d21,0xc100ae2d3d22,0xcd00b92d3d23,0xd100bd2c3d24,0xdd00c72c3d25,0xe800d12c3d26,0xf300db2c3d27,0xfe00e42c3d28,0x10800ee2c3d29,0x10200e82b3d29,0x10d00f12b3d2a,0x11700fa2b3d2b,0x12201032b3d2c,0x12c010b2b3d2d,0x13601132b3d2e,0x13f011c2b3d2f,0x14401202c3d2f,0x14e01282c3d30,0x15701302c3d31,0x16101372c3d32,0x16a013f2c3d33,0x177014a2d3d34,0x18101512d3d35,0x18a01582d3d36,0x18e015c2e3d36,0x19701622e3d37,0x1a3016d2f3d38,0x1b00176303d39,0x1b8017d303d3a,0x1e2019b353c3d,0x1ed01a3363c3e,0x1f001a6373c3e,0x1f301a9383c3e,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x20901bf483b3b,0x20401bd493b3a,0x14701364e381d,0xef00e84a3712,0x3c3603,0x11f00e9153139,0x12e00f314303b,0x13900fb14303c,0x145010414303d,0x1420100142f3d,0x151010d152f3e,0x1610119162f3f,0x17001251a2e3f,0x16d01211a2d3f,0x17401291b2e3f,0x16c01221c2d3e,0x17001261d2d3e,0x16b01231e2d3d,0x17001271f2d3d,0x1680121202c3c,0x16c0125212c3c,0x1670122222c3b,0x16c0126232c3b,0x162011f232c3a,0x1670123242c3a,0x15e011d242c39,0x1620121252c39,0x160011d252b39,0x15b011b262b38]
  | 72 => #[0x1560119272b37,0x15b011d282b37,0x156011a292b36,0x15201182a2b35,0x147010e2a2a34,0x14e01162b2b34,0x14701112c2a33,0x14c01152d2a33,0x143010e2d2a32,0x13f010c2e2a31,0x13b010a2f2a30,0x1380108302a2f,0x1340107312a2e,0x132010431292e,0x12e010232292d,0x12600fc32292c,0x12b010033292c,0x12200fa33292b,0x11f00f834292a,0x11c00f7352929,0x11400f0352928,0x11700f3362828,0x11100ef362927,0x10800e8362926,0x10c00eb372826,0x10400e5372825,0x10100e3382824,0xf900dd382823,0xff00e2392823,0xf600dc392822,0xee00d5392821,0xec00d43a2820,0xe400cd3a281f,0xe900d23b271f,0xe100cb3b271e,0xd800c43b271d,0xd700c43c271c,0xcf00bd3c271b,0xc600b63c271a,0xce00bd3d271a,0xc600b63d2719,0xbd00af3d2718,0xb500a83d2717,0xbc00ae3e2617,0xb400a73e2616,0xac00a03e2615,0xa300993e2614,0xa4009a3f2613,0x9c00933f2612,0x94008c3f2611,0x8b00843f2610,0x7d007840250d,0x75007140250c,0x6d006940250b,0x64006140250a,0x5c0059402509,0x3d2307,0x3d2308,0x3c220b,0x32002c3b220e,0x2900233a220f,0x3e00373a2210,0x4b0042392212,0x490040392112]
  | 73 => #[0x58004f392113,0x56004b382114,0x540049372115,0x630057372116,0x620055362117,0x700062362118,0x700061352119,0x7b006a35201a,0x7c006a34201b,0x88007534201c,0x7d006933201c,0x89007533201d,0x8b007532201e,0x97007f32201f,0x8c007531201f,0x980080312020,0x9a0081302021,0x98007e301f21,0x9a007f2f1f22,0xa600882f1f23,0x9d00802e1f23,0xa8008a2e1f24,0xab008b2d1f25,0xae008c2c1f26,0xb900952c1f27,0xb1008e2b1f27,0xb900932b1e28,0xb1008c2a1e28,0xbc00952a1e29,0xb4008d291e29,0xc00096291e2a,0xb7008f281e2a,0xc30098281e2b,0xc6009a271e2c,0xca009c261e2d,0xca0099251d2e,0xce009b241d2f,0xd2009d231d30,0xd6009f221d31,0xda00a1211d32,0xde00a3201d33,0xda009e201c33,0xde00a11f1c34,0xd7009a1e1c34,0xe200a31e1c35,0xdb009d1d1c35,0xe700a51d1c36,0xe0009f1c1c36,0xeb00a71c1c37,0xe500a11b1c37,0xe0009c1b1b37,0xe4009e1a1b38,0xe900a0191b39,0xee00a2181b3a,0xe7009d171b3a,0xf200a5171b3b,0xe70099161a3b,0xec009c151a3c,0xe50096141a3c,0xdf009014193c,0xf0009e141a3d,0xe4009213193d,0xe2008f11193e,0xdc008811183e]
  | 74 => #[0xe1008a10183f,0x1c112f,0x1e112c,0x1f102b,0x20102a,0x211029,0x221028,0x231027,0x250f25,0x260f23,0x270f22,0x280f21,0x290f20,0x2b0e1e,0x2b0e1d,0x2c0e1c,0x2d0e1b,0x2d0e1a,0x2f0d19,0x2f0d18,0x300d17,0x330d13,0x340c12,0x360c0f,0x370c0d,0x3a0b09,0x3d0a04,0x3e0a02,0x5c0055420807,0x710065430809,0x75006743080a,0x88007044080c,0x8c007044080d,0xa0007d450710,0xa4007d450711,0xa8007d450712,0xb70089460714,0xb40089460614,0xb80089460615,0xbc0089460616,0xc00089460617,0xc40089460618,0xc80089460619,0xcc008946061a,0xd0008946061b,0xcf008946051c,0xd3008946051d,0xd7008946051e,0xda008946051f,0xde0089460520,0xda0089460421,0xde0089460422,0xe10089460423,0xe40089460424,0xe80089460425,0xe3007d450425,0xe6007d450426,0xe9007d450427,0xdd007d450327,0xe0007d450328,0xde0070440329,0xe1007044032a,0xe4007044032b,0xca006143022b]
  | 75 => #[0xe2006143032c,0xe5006143032d,0xcf006143022d,0xcd004f42022e,0xcf004f42022f,0xcd0038410230,0xcf0038410231,0xa40038410131,0xa2000e400132,0xa0000e3f0133,0xa1000e3f0134,0x9d000e3e0134,0x3e0034,0x9e000e3e0135,0x9b000e3d0135,0x3d0035,0x3d0036,0x3c0036,0x3c0037,0x3b0037,0x3b0038,0x3a0038,0x390039,0x39003a,0x38003a,0x37003a,0x37003b,0x36003b,0x36003c,0x35003c,0x34003c,0x32003d,0x28013f,0x27013f,0x26013e,0x34000326023e,0x15000025023e,0x24023e,0x24023d,0x4c000924033d,0x39000523033d,0x23023d,0x22000223033c,0x22033c,0x22033b,0x40000822043b,0x26000321043b,0x21043a,0x210439,0x200439,0x200438,0x200538,0x200537,0x200536,0x200535,0x200635,0x200634,0x200633,0x200632,0x200631,0x210631,0x210630,0x210730,0x21072f]
  | 76 => #[0x21072e,0x22072d,0x22082c,0x22082b,0x23082a,0x230829,0x230828,0x240827,0x240826,0x240926,0x250925,0x250924,0x260923,0x270a21,0x280920,0x280a1f,0x290a1e,0x290a1d,0x2a0a1c,0x2b0b1a,0x2d0b17,0x2e0b16,0x300c13,0xd600c34b1110,0xfd00dc4e1215,0x10500db4f1116,0x13400f453131c,0x14e0100551320,0x1560106561321,0x15b0106561322,0x1720112581425,0x1760112581426,0x17e0118591427,0x1830118591428,0x18b011d5a1429,0x18d011d5a1529,0x192011d5a152a,0x19a01235b152b,0x19e01235b152c,0x1ad01285c162e,0x1af01285c152f,0x1b201285c162f,0x1b701285c1630,0x1be012d5d1631,0x1c3012d5d1632,0x1c6012d5d1732,0x1cb012d5d1733,0x1d0012d5d1734,0x1d4012d5d1735,0x1d9012d5d1736,0x1de012d5d1737,0x1e1012d5d1837,0x1e6012d5d1838,0x1eb012d5d1839,0x1ee01285c183a,0x1f101325c193a,0x1f601325c193b,0x1f801325b193c,0x201013b5b1a3d,0x1fe013b5a1a3d,0x1fb01325a193d,0x201013b591a3e,0x2020144581b3e,0x1ff0144571b3e]
  | 77 => #[0x2020144561b3f,0x2000143551b3f,0x1fe014b531c3f,0x1fb014b521c3f,0x1f9014a511c3f,0x1fc0152511d3f,0x1f90152501d3f,0x1ee01504e1d3e,0x1ec014f4d1d3e,0x1e601544c1e3d,0x1e301534b1e3d,0x1e101524a1e3d,0x1da01514a1e3c,0x1d80150491e3c,0x1cf014d481e3b,0x1d10153481f3b,0x1cf0152471f3b,0x1c80150471f3a,0x1c5014f461f3a,0x1bf014d461f39,0x1bc014b451f39,0x1b30147441f38,0x1b5014d442038,0x1b2014b432038,0x1ab0148432037,0x1a20144422036,0x198013f412035,0x18e0139402034,0x190013e402134,0x18501373f2133,0x17f01343f2132,0x17b01313e2132,0x174012d3e2131,0x16d01293e2130,0x16801263d2130,0x16101223d212f,0x15c01213d222e,0x158011d3c222e,0x15101193c222d,0x14501103b222c,0x13e010b3b222b,0x13101023a222a,0x12a00fd3a2229,0x12c01003a2329,0x12400fa3a2328,0x11c00f53a2327,0x10f00ea392326,0x10700e4392325,0xff00de392324,0xf700d8392323,0xef00d2392322,0xea00ce382422,0xe200c7382421,0xd900c0382420,0xd000b938241f,0xc700b138241e,0xbe00a938241d,0xb500a238241c,0xab009938241b,0xa3009238251a,0x990089382519,0x970088382419,0x8e0080382518,0x830076382517]
  | 78 => #[0x77006b382516,0x6a0060382515,0x5e0055392513,0x510049392612,0x3e0037392511,0x290023392610,0x3a260d,0x3a260c,0x3a260b,0x3b2609,0x3b2708,0x3c2706,0x3d2703,0x560056422b04,0x6f006e432b06,0xa800a4462b0b,0xbb00b6472b0d,0xc000bb472b0e,0xcd00c7482c0f,0xd900d2492c10,0xdf00d7492c11,0xea00e24a2c12,0xf600ec4b2c13,0xfb00f14b2c14,0x10600fb4c2c15,0x11701094d2c17,0x12101124e2c18,0x12c011c4f2d19,0x13201204f2d1a,0x13c0129502d1b,0x15f0146532d1f,0x169014d542d20,0x1730156552e21,0x1780159552d22,0x1820162562e23,0x18b0169572e24,0x1950170582e25,0x19e0177592e26,0x1a7017d5a2e27,0x1ad01815a2e28,0x1b601875b2e29,0x1c0018f5c2f2a,0x1c901955d2f2b,0x1d1019b5e2f2c,0x1da01a05f2f2d,0x1e301a6602f2e,0x1fc01b5623031,0x20301b7632f32,0x20401ba633032,0x20d01be643033,0x21501c2653034,0x21e01c6663035,0x22601ca673036,0x22c01cc673037,0x26d01ec6c333f,0x26d01ef6b343f,0x26401ed6a343e,0x25c01ea69343d,0x25b01ec68353d,0x25401e768343c,0x25301e967353c,0x24a01e566353b,0x24201e265353a,0x23701dc633539]
  | 79 => #[0x23001d9633538,0x22f01db623638,0x22501d3613537,0x22601d6613637,0x21d01d1603636,0x21501cc5f3635,0x20c01c65e3634,0x20201c15d3633,0x1f901bb5c3632,0x1f001b55b3631,0x1e701af5a3630,0x1de01a959362f,0x1df01ab59372f,0x1d601a458372e,0x1cf01a058372d,0x1cc019e57372d,0x1c6019957372c,0x1c3019756372c,0x1bc019256372b,0x1b3018b55372a,0x1a90184543729,0x1a0017c533728,0x1960174523727,0x18c016c513726,0x1850168513725,0x17b015f503724,0x17c0161503824,0x176015c503823,0x17101574f3723,0x16801504e3822,0x14c01384c381f,0x14601334c381e,0x13b012a4b381d,0x13401244b381c,0x129011a4a381b,0x11e011049381a,0x118010b493819,0x10c0100483818,0x10500fa483817,0xf900ef473816,0xe600de463814,0xd300cc453912,0xbe00b9443910,0xa800a443390e,0xa1009d43390d,0x8a008742390b,0x82007f42390a,0x670065413908,0x5f005e413907,0x320031403904,0x3f3a04,0x1b001a3f3a05,0xb200ab3f3b13,0xbb00b33f3b14,0xc300bb3f3b15,0xcc00c23f3b16,0xd400ca3f3b17,0xe300d8403b18,0xeb00df403b19,0xf300e6403b1a,0xfb00ed403b1b,0x10300f4403b1c,0x10800f9413b1c,0x1100100413b1d]
  | 80 => #[0x1180107413b1e,0x11f010d413b1f,0x1240112423b1f,0x12c0118423b20,0x133011f423b21,0x13f0129433b22,0x147012f433b23,0x1520139443b24,0x15a0141443c25,0x1620147443c26,0x166014a453c26,0x16d0150453c27,0x178015a463c28,0x17f015f463c29,0x1830163473c29,0x18a0168473c2a,0x191016e473c2b,0x1950171483c2b,0x19c0176483c2c,0x19f017a493c2c,0x1a7017f493c2d,0x1b101874a3c2e,0x1bb018f4b3c2f,0x1c201944b3c30,0x1c601974c3c30,0x1cd019c4c3c31,0x1d0019f4d3c31,0x1d701a44d3c32,0x1e101ab4e3c33,0x21601d1543d38,0x21d01d5543d39,0x21f01d7553d39,0x22901dd563d3a,0x23201e3573d3b,0x23501e5583d3b,0x23e01eb593d3c,0x24101ed5a3d3c,0x24a01f25b3d3d,0x24c01f45c3d3d,0x25801fa5e3d3e,0x25a01fc5f3d3e,0x2650207663e3d,0x25e0204663e3c,0x2570201663e3b,0x25101fe663e3a,0x24a01fb663e39,0x24301f7663e38,0x23401ef653e36,0x22d01eb653e35,0x20f01d8633e31,0x100010403d01,0x393d09,0x170010353d10,0x1d0015343d11,0x230019343d12,0x2e0021333d14,0x5a0050303d19,0x20e01ba3f3a3f,0x21101bd403a3f,0x21301bf413a3f,0x20e01bd423a3e,0x21101bf433a3e,0x21401c1443a3e,0x20c01bd443a3d]
  | 81 => #[0x20f01bf453a3d,0x21101c1463a3d,0x20901bc49393b,0x20101b849393a,0x20401ba4a393a,0x1fd01b64a3939,0x20001b84b3939,0x1f801b44b3938,0x1f401b24c3937,0x1ed01ad4c3936,0x1ef01b04d3936,0x1e801ab4d3935,0x1e401a94e3934,0x1dd01a54e3933,0x1d601a04e3932,0x1cf019c4e3931,0x1d1019c4f3831,0x1ca01984f3830,0x1c301934f382f,0x1bc018e4f382e,0x1b5018a4f382d,0x1ae01854f382c,0x1a801804f382b,0x1ab018350382b,0x1a4017e50382a,0x19d0179503829,0x1970174503828,0x1900170503827,0x189016b503826,0x17f01624f3825,0x17e01614f3725,0x179015d4f3824,0x16b01524f3722,0x164014d4f3721,0x15e01484f3720,0x154013f4e371f,0x14d013a4e371e,0x14701354e371d,0x14001304e371c,0x13601264d371b,0x13001214d371a,0x129011c4d3719,0x11f01124c3718,0x118010d4c3717,0x118010c4c3617,0x10000f74b3614,0xef00e74a3612,0xdd00d7493610,0xa500a246360a,0x91008f453608,0x7b007a443506,0x650065433504,0x3c3503,0x3a3406,0x383408,0x36340b,0x11a00e2152f39,0x12b00ef142f3b,0x12800ec142e3b,0x13400f4142e3c,0x13f00fd142e3d,0x13c00f9142d3d,0x14a0105142e3e,0x14c0106152d3e]
  | 82 => #[0x15b0111162d3f,0x166011a192c3f,0x16a011e1a2c3f,0x167011a1a2b3f,0x16c011e1b2b3f,0x167011b1c2b3e,0x16b011f1d2b3e,0x166011c1e2b3d,0x16301181e2a3d,0x16a01201f2b3d,0x168011c1f2a3d,0x163011a202a3c,0x167011d212a3c,0x162011b222a3b,0x167011f232a3b,0x15d0118232a3a,0x162011c242a3a,0x15f011924293a,0x15b0117252939,0x1560114262938,0x1510112272937,0x1560116282937,0x1520114292936,0x14f0111292836,0x14d01122a2935,0x14b010e2a2835,0x147010c2b2834,0x143010a2c2833,0x148010f2d2833,0x13f01082d2832,0x13b01072e2831,0x13701052f2830,0x132010030272f,0x12e00fe31272e,0x12b00fd32272d,0x12200f632272c,0x12700fb33272c,0x11f00f533272b,0x11c00f334272a,0x11a00f134262a,0x11700f0352629,0x10e00e9352628,0x11400ee362628,0x10c00e8362627,0x10300e1362626,0x10900e7372626,0x10100e0372625,0xfe00df382624,0xf400d7382523,0xfc00de392623,0xf400d8392622,0xea00cf392521,0xe800cf3a2520,0xe000c83a251f,0xe600ce3b251f,0xde00c83b251e,0xd600c13b251d,0xd300bf3c241c,0xd500c13c251c,0xcc00ba3c251b,0xc300b13c241a,0xca00b93d241a,0xc200b23d2419,0xba00ab3d2418]
  | 83 => #[0xba00ac3e2417,0xb200a53e2416,0xaa009e3e2415,0xa200973e2414,0xa200983f2413,0x9a00913f2412,0x9a00903f2312,0x9100893f2311,0x8900823f2310,0x7c007740230d,0x74006f40230c,0x6c006840230b,0x63006040230a,0x63006040220a,0x5b0058402209,0x3e2104,0x3d2007,0x3d2008,0x3c200b,0x2c00273b1f0e,0x21001a3a1f0f,0x3800313a1f10,0x45003c391f12,0x55004b391f13,0x520047381f14,0x4d0042371e15,0x5d0050371e16,0x5c004e361e17,0x6a005b361e18,0x6a0059351e19,0x770065351e1a,0x770064341e1b,0x84006f341e1c,0x750061331d1c,0x82006c331d1d,0x83006c321d1e,0x8f0077321d1f,0x85006c311d1f,0x910077311d20,0x930077301d21,0x9500782f1d22,0xa000822f1d23,0x9400752e1c23,0xa0007f2e1c24,0xa200802d1c25,0xa500812c1c26,0xb0008b2c1c27,0xa700822b1c27,0xb3008c2b1c28,0xaa00842a1c28,0xb6008d2a1c29,0xad0085291c29,0xb5008a291b2a,0xad0082281b2a,0xb9008b281b2b,0xbc008d271b2c,0xbf008f261b2d,0xc30090251b2e,0xc60092241b2f,0xc2008d241a2f,0xc6008f231a30,0xca0090221a31,0xcd0092211a32,0xd10094201a33]
  | 84 => #[0xcd008f201933,0xd500961f1a34,0xd100901f1934,0xc9008a1e1934,0xd500921e1935,0xcd008c1d1935,0xd900941d1936,0xd2008e1c1936,0xdd00961c1937,0xd600901b1937,0xd1008a1b1837,0xd5008c1a1838,0xd9008e191839,0xde009018183a,0xd7008a17183a,0xe2009217183b,0xd5008616173b,0xd3008214173c,0xd8008413173d,0xd1007d13163d,0xce007911163e,0xc7007111153e,0xda008111163f,0xcc007410153f,0x1c0e2f,0x1e0e2c,0x1f0d2b,0x200d2a,0x210d29,0x220d28,0x230d27,0x250c25,0x260c23,0x280b21,0x290b20,0x2b0b1e,0x2b0b1d,0x2c0b1c,0x2d0b1b,0x2d0b1a,0x2f0a19,0x2f0a18,0x300a17,0x310a15,0x330913,0x340912,0x36090f,0x37090d,0x3a0809,0x3d0704,0x3e0702,0x59004f420507,0x6e0061430509,0x71006143050a,0x83007044050c,0x81007044040c,0x85007044040d,0x98007d450410,0x9b007d450411,0x9f007d450412,0xad0089460414,0xa80089460314,0xab0089460315,0xaf0089460316]
  | 85 => #[0xb20089460317,0xb50089460318,0xb80089460319,0xae0089460219,0xbb008946031a,0xbe008946031b,0xb3008946021b,0xb6008946021c,0xb8008946021d,0xbb008946021e,0xbd008946021f,0xc00089460220,0xa60089460121,0xa70089460122,0xa80089460123,0xa80089460124,0xa90089460125,0x7d007d450025,0xa7007d450126,0x7d007d450027,0x7d007d450028,0x700070440029,0x70007044002a,0x70007044002b,0x61006143002b,0x61006143002c,0x61006143002d,0x4f004f42002e,0x4f004f42002f,0x380038410030,0x380038410031,0x400032,0x3f0033,0x3f0034,0x3e0035,0x6d000931013e,0xa3001831023e,0x9c001730023e,0x9600162f023e,0x9300152e023f,0x8c00142d023f,0xaa00212c033f,0xa3001f2b033f,0x9c001d2a033f,0xaa002728043f,0xa2002427043f,0x93002026043e,0xab002e26053e,0xa3002b25053e,0x9b002724053e,0x92002524053d,0xa8003224063d,0xa0002e23063d,0x96002b23063c,0x8d002722063c,0x83002322063b,0x97003022073b,0x8d002c21073b,0x82002721073a,0x760022210739,0x89002f210839,0x7e0029200839,0x710023200838,0x62001c200837]
  | 86 => #[0x510015200836,0x3c000c200835,0x560019200935,0x420010200934,0x230005200933,0x200932,0x200a31,0x230005210a31,0x210930,0x210a30,0x210a2f,0x210a2e,0x220a2d,0x220b2c,0x220b2b,0x230b2a,0x230b29,0x230b28,0x240b27,0x240b26,0x240c26,0x270d21,0x280d1f,0x290d1e,0x290d1d,0x2a0d1c,0x2b0e1a,0x2d0e17,0x2e0e16,0x300f13,0xd800c94b1410,0xff00e34e1415,0x10800e94f1416,0x138010853161c,0x146010c54161e,0x1530110551620,0x15b0111561621,0x1600112561622,0x177011d581725,0x17c011d581726,0x184011d591727,0x189011e591728,0x191011e5a1729,0x19301275a1829,0x19801275a182a,0x1a001285b182b,0x1a501285b182c,0x1b201285c182e,0x1b701285c182f,0x1b901315c192f,0x1be01315c1930,0x1c601325d1931,0x1cb01325d1932,0x1d3013b5d1a33,0x1d501325d1934,0x1d8013b5d1a34,0x1dd013b5d1a35,0x1e2013b5d1a36,0x1e7013b5d1a37,0x1ea01445d1b37,0x1ef01445d1b38,0x1f401445d1b39,0x1f701445c1b3a,0x1f9014d5c1c3a]
  | 87 => #[0x1ff014d5c1c3b,0x202014d5b1c3c,0x207014d5b1c3d,0x204014d5a1c3d,0x20701565a1d3d,0x20a0155591d3e,0x2080155581d3e,0x2050155571d3e,0x209015c551e3f,0x207015c541e3f,0x2020161511f3f,0x1ff0161501f3f,0x1f90160501f3e,0x1f701654e203e,0x1f401644d203e,0x1ee01634d203d,0x1ec01624c203d,0x1e901614b203d,0x1ec01674b213d,0x1e901654a213d,0x1e301644a213c,0x1e0016249213c,0x1d7015f48213b,0x1d4015e47213b,0x1cd015c47213a,0x1d0016147223a,0x1cd015f46223a,0x1c6015d462239,0x1c4015b452239,0x1ba0157442238,0x1b70155432238,0x1b00152432237,0x1a90151422336,0x19f014c412335,0x1940146402334,0x18a013f3f2333,0x183013c3f2332,0x185013f3f2432,0x181013c3e2432,0x17a01383e2431,0x17301343e2430,0x16f01303d2430,0x167012c3d242f,0x16001283d242e,0x15c01243c242e,0x155011f3c242d,0x14b01193b252c,0x14101113b242b,0x14301143b252b,0x137010b3a252a,0x12f01053a2529,0x12701003a2528,0x12000fa3a2527,0x11200ef392526,0x11400f1392626,0x10c00eb392625,0x10200e3392524,0x10400e5392624,0xe500cb382621,0xdc00c4382620,0xd300bc38261f,0xca00b538261e,0xc200af38271d,0xb900a738271c]
  | 88 => #[0xaf009e38271b,0xa6009638271a,0x9b008d382719,0x910083382718,0x860079382717,0x7a006e382716,0x7b0070382816,0x6f0064382815,0x62005a392813,0x54004c392812,0x43003c392811,0x2e0028392810,0x3a290d,0x3a290c,0x3a280b,0x3b2909,0x3b2908,0x3c2906,0x3d2903]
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
  k < 5651 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5632 : ∀ i : Fin 19, validPacked (5632+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5651) : validPacked i := by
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
  have hh := validCert_5632 ⟨i-5632,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨366,36,384,64⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x1900180017001600160015001400140013001200110010000f000e000e000d,0x2800270026002500240023002200210020001f001e001e001d001c001b001a,0x340033003200320031003000300030002f002e002d002c002b002a002a0029,0x410040003f003f003e003e003d003c003b003a003900380037003600360035,0x4a004900490049004800480048004700470046004600460045004400430042,0x550054005300520052005100510050004f004f004f004e004d004c004b004a,0x5a005a00590059005900590059005900580057005700570057005600560055,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005a005a005a,0x5e005e005d005d005d005d005c005c005c005c005c005c005c005c005c005c,0x6400630062006100610060006000600060005f005f005f005f005f005f005e,0x6d006c006b006a006900690069006800680068006700660066006500650064,0x78007700770076007500740074007300730072007200710070006f006e006e,0x840083008300820082008100810080007f007e007d007c007b007b007a0079,0x93009200910090008f008e008d008c008b008a008900880087008600850084,0xa100a000a0009f009e009d009d009c009b009a009900980097009600950094,0xaf00af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a300a300a2,0xba00ba00b900b800b800b700b700b600b500b400b400b300b200b200b100b0,0xc500c400c300c300c200c100c100c000bf00be00be00be00bd00bc00bc00bb,0xd200d100d100d000cf00ce00cd00cc00cb00ca00ca00c900c800c700c600c5,0xde00dd00dc00dc00db00da00d900d800d800d700d600d600d500d400d400d3,0xe800e700e700e600e600e500e500e400e300e200e100e100e000df00df00de,0xf200f200f100f000ef00ef00ee00ee00ed00ed00ec00eb00ea00e900e900e9,0xfc00fb00fa00fa00fa00f900f900f800f700f600f600f500f400f300f300f3,0x106010601060105010401030103010201010100010000ff00ff00fd00fe00fd,0x10e010d010d010c010b010a010a010a01090109010901080108010701070107,0x115011501150115011401130113011201120112011101110111010f0110010f,0x119011901190119011901180118011801180117011701170117011601160116,0x11e011e011e011e011d011d011c011d011d011c011c011b011a011a011a011a,0x122012201210121012101210120012001200120011f011f011f011f011f011e,0x129012901280127012701270126012601250124012401230123012301230122,0x134013301330132013101300130012f012e012d012d012c012c012b012a012a,0x14201410140013f013e013d013d013c013b013b013a01390138013701360135,0x14d014c014b014a014a01490149014801470147014601450144014301430142,0x158015801570156015501540154015301520152015101500150014f014f014e,0x16601660165016401630162016101610160015f015e015d015c015b015a0159,0x17201710170016f016f016e016e016e016d016c016c016b016a016901680167,0x180017f017e017d017c017b017a017901780177017701760175017401740173,0x18b018a01890189018801870187018601860185018401840183018201820181,0x19401940193019301920191019101900190018f018e018e018d018c018c018b,0x19d019c019c019b019b019a019a019901990198019801970197019601960195,0x1a401a401a301a301a301a201a201a101a101a001a0019f019f019e019e019e,0x1ac01ac01ab01ab01ab01aa01a901a901a801a801a801a701a601a501a501a5,0x1b101b201b101b101b001b001b001b001af01af01af01af01ae01ae01ae01ad,0x1bc01bb01bb01bb01ba01ba01ba01b901b901b801b701b601b501b401b401b3,0x1c201c201c201c101c101c101c001c001bf01bf01bf01be01be01be01bd01bd,0x1c801c801c801c701c701c601c601c601c501c501c501c401c401c301c301c3,0x1d101d001d001d001cf01ce01ce01cd01cd01cc01cb01ca01c901c901c901c9,0x1d901d801d801d801d701d701d601d501d501d401d301d301d301d201d201d2,0x1df01e001df01de01dd01dd01dd01dc01dc01db01db01db01da01da01da01d9,0x1e901e901e801e801e701e701e601e601e501e501e401e401e301e301e201e1,0x1f301f201f101f101f001ef01ef01ee01ee01ed01ed01ec01eb01eb01eb01ea,0x1fe01fe01fd01fc01fb01fa01fa01f901f801f801f701f701f601f501f501f4,0x20b020a020a02090208020702060205020402030203020202010200020001ff,0x2180217021702160215021402130212021102100210020f020e020d020d020c,0x2250224022402230222022202210220021f021e021d021c021b021a021a0219,0x23202310230022f022e022d022d022c022c022b022a02290228022702270226,0x23e023d023d023c023b023a023a023902380237023702360235023402340233,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x25802570256025602550254025402530253025202510250024f024e024e024d,0x26402630263026202610260025f025f025e025d025d025c025b025a025a0259,0x26c026c026b026b026a02690269026802680268026802670266026502650265,0x26f0270026f026f026f026e026e026e026e026e026d026d026d026d026d026c,0x27402740274027302730273027302730272027202720272027202710271026f,0x279027802780277027602760276027602760275027502750275027502740274,0x280027f027f027e027e027d027c027c027b027b027b027a027a027a02790279,0x28b028a028a0289028902880287028702860285028502840283028202810281,0x2940294029402930292029102910290028f028f028e028e028d028d028c028b,0x29e029d029d029c029b029a029a029902990298029802970296029602950295,0x2ab02aa02a902a802a702a702a602a502a402a302a202a202a102a0029f029e,0x2b802b702b602b502b402b302b302b202b102b002b002af02ae02ad02ad02ac,0x2c402c302c302c202c102c002bf02be02be02bd02bd02bc02bb02ba02ba02b9,0x2cf02ce02ce02cd02cc02cc02cb02ca02c902c902c802c802c702c602c602c5,0x2da02d902d902d802d702d602d502d402d402d302d202d202d102d102d102d0,0x2e702e602e602e502e402e302e302e202e202e102e002df02de02dd02dc02db,0x2f502f402f302f202f102f102f002ef02ee02ed02ec02eb02ea02e902e802e8,0x303030203020301030002ff02fe02fd02fc02fb02fa02f902f802f802f702f6,0x30e030e030d030c030b030a0309030903080307030603060305030503040304,0x31c031b031a031903180317031703160315031403130313031203110310030f,0x324032403230322032103210320031f031f031e031e031e031d031d031d031c,0x32c032c032c032b032b032a0329032903290328032703260325032503250324,0x3330333033203320332033203310331033003300330032f032f032f032e032d,0x335033503350335033503350334033403340334033403340334033403330333,0x33a033903390339033903380338033703370337033603360336033603360335,0x342034103410340033e033f033e033e033d033c033c033c033b033b033a033a,0x34b034b034b034a034903480348034703460346034503440344034403430342,0x357035603550354035303520352035103510350034f034e034e034d034c034c,0x362036103610360035f035e035e035d035d035c035b035a035a035903590358,0x36f036e036d036c036b036b036a036903680367036603650364036403630363,0x37d037c037b037a037903790378037703760375037403730372037203710370,0x38c038b038a03890388038703870386038503840383038203810380037f037e,0x3980397039603950394039303930392039003910390038f038f038e038d038d,0x3a503a403a303a203a103a003a0039f039e039e039d039c039c039b039a0399,0x3b103b003b003af03af03ae03ad03ac03ab03aa03a903a803a703a703a603a6,0x3bd03bc03bc03bb03ba03b903b803b803b703b603b603b503b503b403b303b2,0x3c603c503c503c503c403c303c303c303c203c103c003bf03bf03be03be03bd,0x3d003cf03ce03ce03ce03cd03cc03cb03cb03ca03ca03ca03c903c803c703c7,0x3da03d903d803d803d703d603d603d603d503d503d403d303d303d203d103d1,0x3e303e203e203e203e103e103e003df03df03de03dd03dd03dc03dc03db03da,0x3eb03ea03ea03ea03e903e903e903e803e803e703e703e603e403e503e403e3,0x3f003f003f003ef03ef03ef03ee03ee03ee03ed03ed03ed03ec03ec03ec03eb,0x3f603f603f603f503f503f503f403f403f403f403f303f203f203f103f103f1,0x3fc03fc03fc03fb03fa03fa03fa03fa03f903f903f803f803f703f703f703f6,0x4020402040204010401040104010400040003ff03ff03ff03fe03fd03fd03fd,0x40c040b040a0409040804070407040604060405040504040404040404030403,0x4170416041604150414041304120412041104110410040f040e040e040d040d,0x42304220422042104200420041f041e041d041c041c041b041b041a04190418,0x42f042e042d042c042b042b042a042904290428042704260425042504240423,0x43d043c043c043b043a04390438043704360435043404330432043104310430,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0x45a04590458045804570456045504540453045204510450044f044e044d044d,0x46704660465046404640463046204610460045f045f045e045d045c045b045b,0x47404730473047204710470046f046e046d046c046c046b046b046a04690468,0x480047f047e047d047d047c047c047b047b047a047904780477047604750475,0x48a048a04890489048804870486048504850484048304820482048104810480,0x4930493049204910491048f048f0490048f048e048e048d048d048c048b048b,0x49b049a04990499049904970498049704970496049604960496049504940494,0x4a104a104a004a004a004a0049f049e049e049e049e049e049d049c049b049b,0x4a604a604a604a604a504a504a404a304a304a304a204a204a204a204a104a1,0x4ae04ae04ad04ad04ac04ac04ac04ab04aa04aa04a904a804a804a704a704a7,0x4b804b704b704b604b504b504b404b304b204b104b104b104b004b004af04ae,0x4c204c104c004c004bf04bf04bf04be04bd04bc04bb04ba04b904b904b904b8,0x4cd04cc04cb04ca04c904c904c904c804c704c604c604c504c404c404c304c2,0x4d704d604d604d604d504d404d304d204d204d104d104d104d004cf04ce04ce,0x4e104e004e004df04df04de04de04dd04dc04dc04db04da04d904d904d804d8,0x4ec04eb04ea04e904e804e804e704e704e604e504e504e404e304e304e204e2,0x4f804f704f704f604f504f404f304f204f104f104f004ef04ef04ee04ee04ed,0x503050205010500050004ff04fe04fd04fc04fb04fa04fa04f904f8]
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

def localPhase1 : Phase := ⟨402,37,384,64⟩
def refs1 : Array ℕ := #[0xd000b000a0009000805050007000605040004000400030002000200010000,0x50d050c0017050b0016050a050900140508001200120507000f0506000e000d,0x280028002600260024051405130512051100200510001e050f001c001c050e,0x51d0034051c0032051b051a051a00300519002e05180517002c0516002a0515,0x4100410524003f0523003e003e0522003c0521003905200037051f051f051e,0x4a052905290049052800480048052700470526052600460525004400430043,0x550054005300530052005100510051004f004f004f004f004d004d052a004a,0x5a052b00590059005900590059005900580057005700570057005600560056,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005a005a005a,0x5f005f052c005d005d005d005d005d005d005d005d005d005d005c005c005c,0x5300064052f052e052e0061006100610061052d052d052d052d052d005f005f,0x535006d053405330533006a006a053205320532006805310531006600660530,0x53d053c053b053a053a0539053905380538007300730537007105360536006f,0x548054705470546054505440543054205420541054105400540007c053f053e,0x551009305500091054f054f054e054d008c054c054c054b054b054a05490548,0x55c055b055b055a009f05590559055805570556055505540098055305530552,0x56400af00ae00ae056300ab0562056100a80560055f00a500a5055e00a3055d,0xba00ba056a00b800b800b700b70569056800b400b40567056600b200b10565,0xc500c400c3056c056b00c100c100c000bf00be00be00be00bd00bc00bc00bb,0xd200d100d100d000d000ce00cc00cc00cb00ca00ca00c900c800c700c600c5,0x577057605750575057405730572057105710570056f056f056e056d056d00d3,0x5820581058105800580057f057f057e057d057d057c057b057a057905790578,0x58f058f058e058d058c058b058a058a05890588058705860585058405840583,0x599059805970597059705960596059505940593059205920591059005900590,0x5a305a305a305a205a105a005a0059f059e059d059d059c059c059a059b059a,0x5aa05a905a9011005a805a705a705a705a605a605a605a505a505a405a405a4,0x117011701170117011605ae05ae05ad05ad05ad01130113011305ab05ac05ab,0x5af05af05af05af011a011a011a011a011a0119011901190119011801180118,0x5b505b505b505b505b405b405b305b205b205b105b105b105b005b005af05af,0x5b905b905b805b805b805b805b705b705b705b705b605b605b605b605b605b5,0x12801280128012705bc05bc05bb05bb01240124012405ba05ba05ba05ba05b9,0x1340133013305bf013101300130012e012e012d05be012b012b012b012a05bd,0x14201400140013f013e013d013d013c013b013a013a013901370137013605c0,0x14d014c014b014a014a05c10149014801470147014501450144014301430142,0x15801580157015605c301540154015305c20152015101500150014f014f014e,0x1660166016501640163016205c401610160015f015f015d015c015b015b0159,0x17201710170016f016f016e016e016e016d05c5016c016b016a016901680167,0x180017e017e017c017c017b0179017905c60177017701760175017401740173,0x5ce018a05cd05cd018805cc05cc018605cb05ca018405c905c8018205c70181,0x5d505d505d405d405d305d205d205d105d1018f018e05d005cf018c018c05ce,0x5df05de05de05dd05dc05db05db05da05da05d905d905d805d805d705d705d6,0x5e705e705e605e605e605e505e505e405e305e205e205e105e105e005e005e0,0x5ef05ee05ed05ed05ed05ec05eb05eb05ea05ea05ea05e905e905e805e805e8,0x5f805f705f605f605f505f405f405f405f305f205f205f205f105f005f005ef,0x1bf05fe05fe05fd05fd05fc05fc05fc01bb05fb05fb05fa05fa05f905f905f8,0x1c501c501c401c401c401c301c301c301c201c201c101c101c101c001c001c0,0x60406030603060306020602060201c80601060106000600060005ff05ff01c5,0x60e060d060c060c060c060b060b060a060a0609060806070606060606060605,0x616061506140614061306130613061206120612061106100610060f060e060e,0x61e061f061e061d061c061c061b061a061a0619061906190618061706170616,0x629062906280628062706270626062606250624062306230622062206210620,0x6330632063106310630062f062f062e062e062d062d062c062b062b062b062a,0x1fe063b01fc01fc01fb063a063a063901f8063806370637063601f506350634,0x20b020a063f0209063e020702060204020402030203063d0201063c063c01ff,0x2180217021702160215021402130212021102100642020f0641020d020d0640,0x64602240224022306450222022102200644021e021d021c0643021a021a0219,0x23202310230022f022e022d022d022c022c022b022a02290228022702270226,0x23e023d023d023c023b023a023a023902380237023702360235023402340233,0x24d024c024b024a02490249024802470246024502440243024202410240023f,0x25802570256025602550254025402530253025202510250024f024e024e024d,0x26402630263026202610260025f025f025e025d025d025c025b025a025a0259,0x649064906480648026902690269064706470647064702660266026502650264,0x64d0271064c064c064c064b064b064b064b064b064a064a064a064a064a0649,0x64f064f064f064f064f02740274027402740273027302730273064e064e064d,0x654065306530652065106510651065102770277027702770276027606500650,0x65b065a065906590659027f0658065806570657065706560656065506540654,0x6640663066306620662066106610661028806600660065f065e065d065c065c,0x66c066c066c066b066a06690669066806680290066706670666066606650664,0x67506740674067306730672067106700670066f066f066e066e0297066d066d,0x68206810680067f067e067d067c067c067b067b067a06790678067706760675,0x68e02b8068d068c068b068a068906880687068702b106860685068406830682,0x6970696069602c202c102c0069506940694069306930692069106900690068f,0x2cf02ce02ce02cd02cc02cc02cb02ca02c902c902c802c8069a069906990698,0x69c069b02d902d802d702d602d602d402d402d302d202d202d102d102d102d0,0x6a206a106a102e506a0069f02e3069e069e02e102e002df069d02dd02dc02db,0x6ad06ac06ab06aa06a906a906a802f006a706a602ed06a506a402ea06a306a3,0x6b806b706b706b706b606b506b406b302fd06b206b206b106b006af06ae02f7,0x6c406c406c306c306c206c206c106c106c006bf06be06bd06bc06bb06ba06b9,0x6cd06cc06cb06cb06ca06ca06ca06c906c906c806c8031406c706c606c506c5,0x6d506d506d506d406d4032206d306d3032006d206d206d106d006cf06cf06ce,0x6da06da06da032c032c06d906d9032a032a032a06d806d706d70326032606d6,0x334033406dd06dd06dd06dd0332033206dc06dc06dc03300330033006db032e,0x335033503350335033503350334033403340334033403340334033403340334,0x33a033903390339033903380338033703370337033603360336033603360335,0x342034103410340033e033f033e033e033d033c033c033c033b033b033a033a,0x34b034b034b034a034903480348034703460346034503440344034403430342,0x357035706df035403540352035206de03510350034f034e034e034d034c034c,0x6e60361036106e50360035e035e06e4035d06e3035b06e2035a06e1035906e0,0x370036e06ee06ed06ec036b06eb06ea03690367036706e906e8036406e706e7,0x6f5037c037c037a06f4037906f303770377037506f2037306f1037206f006ef,0x6f8038b038a038903880387038706f703850385038303820381038006f6037e,0x3980396039603950394039303930392039003910390038f038f06f9038d038d,0x6ff03a403a303a206fe06fd06fd039f039e06fc06fb039c039c06fa03990399,0x70a070907090708070807070706070507040703070203a803a7070107000700,0x7150714071407130712071107100710070f070e070e070d070d070c070b070b,0x720071f071e071e071d071c071c071c071b071a071907180718071707160715,0x729072907280728072807270726072507250724072407240723072207210721,0x7350734073307320732073107300730072f072e072d072d072c072b072b072a,0x73f073e073e073d073d073c073b073b073b073a073907380738073707360735,0x3ee03ed03ed03ec0745074507440744074407430743074207410740073f073f,0x74603f203f203f203f203f103f103f103f003f003ef03ef03ef03ee03ee03ee,0x74b074b074b074a074a07490749074907480748074807470747074707460746,0x7510751075107500750074f074f074f074e074e074d074d074c074c074c074c,0x757075707570756075607560756075507550754075407540753075207520752,0x76107610760075f075e075d075d075c075b075a075a07590759075907580758,0x76a076907690768041307670766076607650765040f07640763076307620762,0x7720422077107700420076f041e041e076e041c041c076d076d041a076c076b,0x42f0776042d042c042b042b0775042907740428042704260425077304240423,0x43d043c043c043b043a04390438043704360435043404330432043104310430,0x44c044b044a04490448044804470446044504440443044204410440043f043e,0x45a04590458045804570777045504540453045204510450044f044e044d044d,0x4670466077a046407790463046204610460045f045f0778045d045c045b045b,0x77e0473077d04710471077c046f046e077b046c046c046b046b046904690468,0x78607850784047d078307820782047b0781078004780478047604760475077f,0x78d078d0488078c078c078b078a078907890483048307880788078707870480,0x795079507940793079307920792079207920791079107900790078f078e078e,0x79b079a079a079a079a07980799079807980797079707970797079607960796,0x7a007a0079f079f079f079f079f079e079e079e079e079e079d079c079b079b,0x7a404a904a904a904a904a707a307a307a207a207a204a404a404a407a107a0,0x7ad07ac07ab07aa07aa07aa07a907a807a807a607a707a604ab07a507a407a4,0x7b507b407b407b307b307b207b107b107b007af07af07ae07ae04b207ad07ad,0x7bd07bd07bc07bc07bb07ba07ba07ba07b907b907b807b707b707b607b607b5,0x7c707c607c507c407c307c207c207c107c107c007c007c007bf07bf07be07bd,0x7d107d007d007d007cf07ce07cd07cc07cc07cb07cb07cb07ca07c907c807c8,0x7dc07db07db07da07da07d907d807d707d607d607d507d407d307d307d207d2,0x7e707e607e507e407e307e307e207e207e107e007e007df07de07de07dd07dd,0x4f804f707ee07ed07ec04f404f304f207eb07eb07ea07e907e907e807e804ed,0x50305020501050007f304ff04fe07f207f104fb04fa07f007ef04f8]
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

def localPhase2 : Phase := ⟨366,36,448,32⟩
def refs2 : Array ℕ := #[0x80007ff07fe07fd07fc07fb07fb07fa07f907f807f807f707f607f607f507f4,0x80c080b080b080a080a08090808080808070806080508040803080208020801,0x81b081a08190818081708160815081408130812081108110810080f080e080d,0x8270826082508250824082308230823082208210820081f081e081d081d081c,0x834083308320832083108310830082f082e082d082c082b082a082908290828,0x83d083c083c083c083b083b083b083a083a0838083908380837083608360835,0x84708460846084508450844084408430842084208410840083f083e083d083d,0x84d084d084c084c084c084c084c084c084b0849084a08490849084808480847,0x84f084f084f084f084f084f084f084f084f084e084d084e084e084d084d084d,0x852085208510851085108510850085008500850084f084f084f084f084f084f,0x858085708570856085608550855085508550854085308530853085308530852,0x86108600860085f085e085e085d085c085c085c085b085a085a085908590858,0x86d086c086b086a086908680868086708670866086608650864086308620862,0x8790878087808770877087608760875087408730872087108700870086f086e,0x88808870886088508840883088208810880087f087e087d087c087b087a0879,0x89608950895089408930892089208910890088f088e088d088c088b088a0889,0x8a408a408a308a208a108a0089f089e089d089c089b089a0899089808980897,0x8af08af08ae08ad08ad08ac08ac08ab08aa08a908a908a808a708a708a608a5,0x8bb08ba08b908b908b808b708b708b608b508b408b308b308b208b108b108b0,0x8c708c608c608c508c408c308c208c108c008bf08bf08be08bd08bc08bc08bb,0x8d408d308d208d208d108d008cf08ce08ce08cd08cc08cc08cb08ca08c908c8,0x8de08dd08dd08dc08dc08db08db08da08d908d808d708d708d608d508d508d4,0x8e808e808e708e608e508e508e408e408e308e308e208e208e108df08e008df,0x8f208f108f008f008f008ef08ef08ee08ed08ec08ec08eb08ea08e908e908e9,0x8fc08fc08fc08fb08fa08f908f908f808f708f608f608f508f508f308f408f3,0x903090309030902090109000900090008ff08ff08ff08fe08fe08fd08fd08fd,0x909090a090a0909090809070907090609060906090509050905090409040904,0x90f090f090f090f090f090e090e090e090e090d090d090d090d090b090c090b,0x913091309130913091209120912091209120912091209110910091009100910,0x917091709160916091609160915091509150915091409140914091409140913,0x91f091e091d091c091c091c091b091b091a0919091909180918091809180917,0x92a092a092a0929092809280927092609250924092409230923092209210920,0x937093609350934093309320932093109300930092f092e092d092c092c092b,0x94209410940093f093f093e093e093d093c093c093b093a0939093809380937,0x94d094d094c094b094a09490949094809470947094609450945094409440943,0x95b095b095a09590958095709560956095509540953095209510950094f094e,0x96709660965096409640963096309630962096109610960095f095e095d095c,0x97509740973097209710970096f096e096d096c096c096b096a096909690968,0x9810980097f097e097d097c097c097b097b097a097909790978097709770976,0x98a098a09890989098809870987098609860985098409840983098209820981,0x993099209920991099109900990098f098f098e098e098d098d098c098c098b,0x99a099a09990999099909980998099709970996099609950995099409940994,0x9a201ac09a109a109a109a0099f099f099e099e099e099d099c099b099b099b,0x1b101b101b101b101b001b001b001b001af01af01af09a509a401ae01ae09a3,0x9aa09a909a909a909a809a809a809a709a709a601b601b601b501b501b501b3,0x9b001c209b009af09af09af09ae09ae09ad09ad09ad09ac09ac09ac09ab09ab,0x1c801c801c801c701c701c601c601c601c501c501c501c401c401c301c309b1,0x9b501d009b409b409b309b209b201cd01cd01cd01cb01ca01c901c901c901c9,0x1d901d801d801d801d701d701d601d501d501d401d301d301d301d201d209b6,0x1df01e001df01de01dd01dd01dd01dc01dc01db01db01db01da01da01da01d9,0x1e901e901e801e801e701e701e601e601e501e501e401e401e301e301e201e1,0x1f201f209b909b909b809b701ef01ee01ee01ed01ed01ec01eb01eb01eb01ea,0x1fe01fe01fd01fc01fb01fa01fa01f901f801f801f701f701f601f501f509ba,0x20b020a020a09c109c0020709bf09be09bd09bc09bc0202020109bb020001ff,0x9c609c509c509c409c309c202130212021102100210020f020e020d020d020c,0x22509cc022402230222022202210220021f021e09cb09ca09c909c809c809c7,0x2320231023109d509d409d309d309d209d209d109d009cf09ce09cd09cd0226,0x9de09dd09dd09dc09db09da09da09d909d809d709d70236023509d602340233,0x9eb09ea09e909e809e709e709e609e509e409e3024409e209e1024109e009df,0x9f509f409f309f309f209f1025409f009f0025209ef09ee09ed09ec09ec09eb,0x9ff09fe09fe09fe09fd09fd09fc09fc09fb09fa09fa09f909f809f709f709f6,0xa070a070a07026c0a060a050a040a030a030a030a030a020a010a000a000a00,0xa0b0a0b0a0b027002700a0a0a090a090a090a090a080a080a080a080a080a07,0xa100a100a100a0e0a0e0a0f0a0e0a0e0a0d0a0d0a0d0a0d0a0d0a0c0a0c0a0b,0xa160a150a150a140a120a130a120a120a120a110a110a110a110a110a100a10,0xa1d0a1c0a1c0a1b0a1b0a1a0a190a190a180a180a180a170a170a170a160a16,0xa270a260a260a250a250a240a230a230a220a210a210a200a1f0a1e0a1e0a1e,0xa300a300a300a2f0a2e0a2d0a2d0a2c0a2b0a2a0a290a290a280a280a280a27,0xa3b0a3a0a3a0a390a380a370a370a360a360a350a340a330a320a320a310a31,0xa480a470a470a460a450a450a440a430a420a410a400a3f0a3e0a3d0a3c0a3b,0xa560a550a540a530a520a510a510a500a4f0a4e0a4e0a4d0a4c0a4b0a4a0a49,0xa620a610a610a600a5f0a5e0a5d0a5c0a5c0a5b0a5b0a5a0a590a580a580a57,0xa6e0a6d0a6d0a6c0a6b0a6b0a6a0a690a680a670a660a660a650a640a640a63,0xa790a780a780a770a760a750a740a730a730a720a710a710a700a700a700a6f,0xa860a850a840a830a820a810a810a800a800a7f0a7e0a7e0a7d0a7c0a7b0a7a,0xa930a920a920a910a900a900a8f0a8e0a8d0a8c0a8b0a8a0a890a880a870a87,0xaa00a9f0a9f0a9e0a9d0a9c0a9c0a9b0a9a0a990a980a970a960a960a950a94,0xaab0aab0aaa0aa90aa80aa70aa60aa60aa50aa40aa30aa30aa20aa20aa10aa1,0xab80ab70ab70ab60ab50ab40ab30ab20ab10ab00aaf0aaf0aae0aad0aad0aac,0xac10ac10ac00abf0abe0abe0abd0abc0abc0abb0aba0aba0ab90ab90ab90ab8,0xac90ac90ac90ac80ac80ac70ac60ac60ac60ac50ac50ac40ac30ac30ac20ac1,0xacf0acf0acf0acf0acf0acf0ace0ace0acd0acd0acc0acb0acb0acb0acb0aca,0xad10ad10ad00ad00ad00ad00ad00ad00ad00ad00ad00ad00ad00ad00acf0acf,0xad60ad50ad50ad50ad50ad40ad40ad20ad20ad30ad20ad20ad20ad20ad20ad1,0xadd0adc0adb0adb0ada0ada0ada0ada0ad90ad80ad80ad80ad70ad70ad60ad6,0xae60ae60ae60ae50ae40ae30ae20ae10ae00ae00ae00adf0adf0adf0ade0add,0xaf20af10af00aef0aee0aed0aed0aec0aec0aeb0aea0ae90ae90ae80ae70ae7,0xafd0afc0afc0afb0afa0af90af80af70af70af60af60af50af50af40af40af3,0xb0b0b0a0b090b080b070b070b060b050b040b030b020b010b000aff0afe0afe,0xb190b180b170b160b150b150b140b130b120b110b100b0f0b0e0b0e0b0d0b0c,0xb280b270b260b250b240b230b230b220b210b200b1f0b1e0b1d0b1c0b1b0b1a,0xb330b320b310b30044c0b2f0b2f0b2e0b2c0b2d0b2c0b2b0b2b0b2a0b290b29,0xb400b3f0b3e0b3d0b3c0b3b0b3b0b3a0b390b390b380b370b370b360b350b34,0xb4b0b4a0b4a0b490b490b480b470b470b460b450b440b430b420b420b410b41,0xb560b550b550b540b530b530b520b520b510b500b500b4f0b4f0b4e0b4d0b4c,0xb600b5f0b5e0b5e0b5d0b5c0b5c0b5c0b5b0b5a0b590b580b580b570b570b56,0xb6b0b6a0b690b690b690b680b670b660b660b650b650b650b640b630b620b61,0xb740b730b730b730b720b710b710b710b700b700b6f0b6e0b6e0b6d0b6c0b6c,0xb7d0b7c0b7c0b7c0b7b0b7b0b7a0b790b790b780b770b770b760b760b750b74,0x3eb03ea03ea03ea03e903e903e903e803e803e703e703e703e503e503e50b7d,0xb7f0b7f03f00b7e0b7e03ef03ee03ee03ee03ed03ed03ed03ec03ec03ec03eb,0xb860b850b850b840b840b840b830b830b830b830b820b810b810b800b800b80,0xb8e0b8e0b8e0b8d0b8c0b8c0b8b0b8b0b8a0b8a0b890b890b880b880b870b86,0xb960b960b950b940b940b940b940b930b930b920b910b910b900b8f0b8f0b8f,0xb9f0b9e0b9e0b9d0b9c0b9c0b9b0b9a0b9a0b990b990b980b980b980b970b97,0xbab0baa0ba90ba80ba70ba60ba50ba50ba40ba40ba30ba20ba10ba10ba00ba0,0xbb60bb50bb50bb40bb30bb30bb20bb10bb00baf0baf0bae0bae0bad0bad0bac,0xbc10bc00bbf0bbe0bbd0bbd0bbc0bbb0bbb0bba0bba0bb90bb80bb80bb70bb6,0xbce0bcd0bcd0bcc0bcb0bca0bca0bc90bc80bc70bc60bc50bc40bc30bc30bc2,0xbdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd40bd30bd20bd10bd00bcf,0xbeb0bea0be90be90be80be70be60be50be40be30be20be10be00bdf0bde0bde,0xbf80bf70bf60bf50bf50bf40bf30bf20bf10bf00bf00bef0bee0bed0bec0bec,0xc060c050c050c040c030c020c010c000bff0bfe0bfd0bfc0bfc0bfb0bfa0bf9,0xc120c110c100c0f0c0f0c0e0c0e0c0d0c0d0c0c0c0b0c0a0c090c080c070c07,0xc1c0c1c0c1b0c1b0c1a0c190c180c170c170c160c150c140c140c130c130c12,0xc250c250c240c230c230c210c210c220c210c200c200c1f0c1f0c1e0c1d0c1d,0xc2d0c2c0c2b0c2b0c2b0c2a0c290c290c290c280c280c280c280c270c260c26,0xc330c330c320c320c320c320c310c2f0c2f0c2f0c300c2f0c2e0c2d0c2d0c2d,0xc380c380c380c380c370c370c360c350c350c350c340c340c340c340c330c33,0xc3f0c3f0c3e0c3e0c3d0c3d0c3d0c3c0c3b0c3b0c3a0c3a0c3a0c390c390c39,0xc490c480c470c460c450c450c450c440c430c420c420c420c410c410c400c3f,0xc530c520c510c510c500c500c4f0c4e0c4d0c4c0c4c0c4b0c4a0c4a0c4a0c49,0xc5e0c5d0c5d0c5c0c5b0c5b0c5b0c5a0c590c580c570c560c550c550c540c53,0xc680c670c660c660c650c640c640c630c630c620c620c620c610c600c5f0c5f,0xc730c720c720c710c710c700c6f0c6e0c6d0c6d0c6c0c6b0c6a0c6a0c690c69,0xc7e0c7d0c7d0c7c0c7b0c7b0c7a0c790c780c770c770c760c750c750c740c74,0xc890c880c880c870c860c850c850c840c830c830c820c810c810c800c800c7f,0x7f407f40c930c920c910c900c900c8f0c8e0c8d0c8d0c8c0c8b0c8b0c8a0c89]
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

def localPhase3 : Phase := ⟨366,36,480,32⟩
def refs3 : Array ℕ := #[0xca10ca00c9f0c9e0c9d0c9c0c9b0c9a0c990c980c980c970c960c960c950c94,0xcad0cac0cac0cab0cab0caa0ca90ca90ca80ca70ca60ca50ca40ca30ca30ca2,0xcbb0cba0cb90cb80cb70cb60cb60cb50cb40cb30cb20cb20cb10cb00caf0cae,0xcc70cc60cc50cc50cc40cc30cc30cc30cc20cc10cc00cbf0cbe0cbd0cbd0cbc,0xcd40cd30cd20cd20cd10cd10cd00ccf0cce0ccd0ccc0ccb0cca0cc90cc90cc8,0xcdd0cdc0cdc0cdc0cdb0cdb0cdb0cda0cda0cd80cd90cd80cd70cd60cd60cd5,0xce70ce60ce60ce50ce50ce40ce40ce30ce20ce20ce10ce00cdf0cde0cdd0cdd,0xced0ced0cec0cec0cec0cec0cec0cec0ceb0cea0ce90ce90ce90ce80ce80ce7,0xcef0cef0cef0cef0cef0cef0cef0cef0cef0cee0ced0ced0ced0ced0ced0ced,0xcf10cf10cf00cf00cf00cf00cef0cef0cef0cef0cef0cef0cef0cef0cef0cef,0xcf70cf60cf50cf40cf40cf30cf30cf30cf30cf20cf20cf20cf20cf20cf20cf1,0xcff0cfe0cfe0cfd0cfc0cfc0cfc0cfb0cfb0cfb0cfa0cf90cf90cf80cf80cf7,0xd0b0d0a0d0a0d090d080d070d070d060d060d050d050d040d030d020d010d00,0xd170d160d160d150d150d140d140d130d120d110d100d0f0d0e0d0e0d0d0d0c,0xd250d240d230d220d210d200d1f0d1e0d1d0d1c0d1b0d1a0d190d180d180d17,0xd300d2f0d2f0d2e0d2d0d2c0d2c0d2b0d2a01f201f209b90d290d280d270d26,0xd3e0d3e0d3d0d3c0d3b0d3a0d390d380d370d360d350d340d330d320d320d31,0xd4a0d490d480d470d470d460d460d450d440d430d430d420d410d410d400d3f,0xd560d550d540d540d530d520d520d510d500d4f0d4f0d4f0d4e0d4d0d4c0d4b,0xd620d610d610d600d5f0d5e0d5d0d5c0d5b0d5a0d5a0d590d580d570d570d56,0xd6e0d6d0d6c0d6c0d6b0d6a0d690d680d680d670d660d660d650d6408ca0d63,0xd780d770d770d760d760d750d750d740d730d720d710d710d700d6f0d6f0d6e,0xd810d810d800d7f0d7e0d7e0d7d0d7d0d7c0d7c0d7b0d7b0d7a0d7908df0d79,0x8f208f20d890d890d890d880d880d870d860d850d850d840d830d820d820d82,0xd8c08fc08fc0d8b0d8a08f908f908f808f708f608f608f508f508f308f308f3,0xd930d930d930d920d910d900d900d900d8f0d8f0d8f0d8e0d8e0d8d08fd0d8d,0x90909090909090909080d970d970d960d960d960d950d950d950d940d940d94,0x90f090f090f090f090f090e090e090e090e090d090d090d090d090b090b090b,0xd98091309130913091209120912091209120912091209110910091009100910,0xd9c0d9c0d9b0d9b0d9b0d9b09150d9a0d9a091509140d990d99091409140d98,0x91f091f0da20da10da10da10da00da00d9f0d9e0d9e0d9d0d9d0d9d0d9d0d9c,0x92a092a092a0929092809280928092609250da40da4092309230da309200920,0x937093609350934093309320932093109300930092f092e092d092c092c092b,0x94209410940093f093f093e093e093d093c093c093b093a0939093809380937,0x94d094d094c094b094a09490949094809470947094609450945094409440943,0x95b095b095a09590958095709560956095509540953095209510950094f094e,0x9670da80da7096409640da60da6096309620da509610960095f095e095d095c,0xdb50db40db30db20db10db00daf0dae0dad0dac0dac0dab0daa0da90da90968,0xdbc0980097f097f0dbb097c097c0dba0dba097a0db90db90db80db70db70db6,0x98a098a09890989098809870987098609860985098409840983098209820dbc,0x993019c09920991099109900990098f098f098e098e098d098d098c098c098b,0x1a401a401a301a301a301a201a201a101a101a001a009950995019e019e0994,0x1ac01ac01ab01ab01ab01aa01a901a901a801a801a801a701a601a501a501a5,0x1b101b201b101b101b001b001b001b001af01af01af01af01ae01ae01ae01ad,0x1bc01bb01bb01bb01ba01ba01ba01b901b901b801b701b701b401b401b401b3,0x1c20dbd01c201c101c101c101c001c001bf01bf01bf01be01be01be01bd01bd,0xdc30dc30dc30dc20dc20dc10dc10dc10dc00dc00dc00dbf0dbf0dbe0dbe01c3,0x1d10dc701d001d001cf01ce01ce01cc01cc01cc0dc60dc50dc40dc40dc40dc4,0xdcf0dce0dce0dce0dcd0dcd0dcc0dcb0dcb0dca0dc90dc90dc90dc80dc801d2,0xdd50dd50dd50dd4059505950dd30dd20dd20dd10dd10dd10dd00dd00dd00dcf,0xddd0ddd0ddc0ddc0ddb0ddb0dda0dda0dd90dd90dd80dd80dd70dd70dd60dd6,0x88f088f0de60de60de50de40de40de30de30de20de20de10ddf0de00ddf0dde,0xdf20df20df10df00def0dee0ded0dec0deb0deb0dea0dea0de90de80de80de7,0xe000dff0dfe0dfd0dfc0dfb0dfa0df90df80df70df70df60df50df40df40df3,0xe0a00be00be00bd00bc0e090e080e070e060e050e050e040e030e020e020e01,0xe180e170e170e160e150e150e140e130e120e110e100e0f0e0e0e0d0e0c0e0b,0xe240e230e230e220e210e200e200e1f0e1f0e1e0e1d0e1c0e1b0e1a0e1a0e19,0xe310e300e300e2f0e2e0e2d0e2c0e2b0e2a0e290e290e280e270e260e260e25,0xe400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e390e380e370e360e350e340e330e32,0xe4d0e4c0e4b0e4a0e490e480e470e460e460e450e440e430e420e410e410e40,0xe590e580e580e570e560e550e540e540e530e520e520e510e500e4f0e4f0e4e,0xe620e620e620e610e600e5f0e5e0e5d0e5d0e5d0e5d0e5c0e5b0e5a0e5a0e5a,0xe670e670e670e660e660e650e640e640e640e640e630e630e630e630e630e62,0xe6c0e6c0e6c0e6b0e6b0e6b0e6a0e6a0e690e690e690e690e690e680e680e67,0xe720e710e710e700e6f0e6f0e6e0e6e0e6e0e6d0e6d0e6d0e6d0e6d0e6c0e6c,0xe7b0e7a0e7a0e790e790e780e770e760e740e750e740e730e730e730e720e72,0xe860e850e850e840e840e830e820e820e810e800e7f0e7e0e7d0e7c0e7c0e7c,0xe900e900e900e8f0e8e0e8d0e8d0e8c0e8b0e8b0e8a0e890e870e880e870e86,0xe9b0e9a0e990e980e970e960e960e950e950e940e940e930e920e920e910e91,0xea70ea60ea60ea50ea40ea30ea20ea10ea00e9f0e9e0e9e0e9d0e9c0e9c0e9b,0xeb40eb30eb30eb20eb10eb00eb00eaf0eae0ead0eac0eab0eaa0ea90ea90ea8,0xec00ebf0ebf0ebe0ebd0ebd0ebc0ebb0ebb0eba0eb90eb80eb70eb60eb60eb5,0xecd0ecc0ecb0eca0ec90ec90ec80ec70ec60ec60ec50ec50ec40ec30ec20ec1,0xed80ed70ed70ed60ed50ed40ed30ed20ed20ed10ed00ed00ecf0ecf0ecf0ece,0xee30ee20ee20ee10ee00edf0edf0ede0ede0edd0edc0edc0edb0eda0eda0ed9,0xef10ef00eef0eee0eed0eed0eec0eeb0eea0ee90ee80ee70ee60ee50ee40ee4,0xeff0efe0efe0efd0efc0efb0efa0ef90ef80ef70ef60ef50ef40ef40ef30ef2,0xf0a0f0a0f090f080f070f060f050f050f040f030f020f020f010f010f000f00,0xf180f170f170f160f150f140f130f120f110f100f0f0f0f0f0e0f0d0f0c0f0b,0xf210f210f200f1f0f1e0f1e0f1d0f1c0f1c0f1b0f1a0f1a0f190f190f190f18,0xf2a0f2a0f290f280f280f270f260f260f260f250f250f240f230f230f220f21,0xf310f310f310f310f310f310f300f2f0f2d0f2e0f2d0f2c0f2c0f2c0f2c0f2b,0xf330f330f320f320f320f320f320f320f320f320f320f320f320f320f310f31,0xf380f370f370f370f370f360f350f340f340f340f340f340f340f340f340f33,0xf410f400f3f0f3f0f3e0f3e0f3e0f3e0f3d0f3c0f3c0f3b0f3a0f390f380f38,0xf4a0f4a0f4a0f490f480f470f460f450f440f440f440f430f430f430f420f41,0xf560f550f540f530f520f510f510f500f500f4f0f4e0f4d0f4d0f4c0f4b0f4b,0xf610f600f600f5f0f5e0f5d0f5c0f5b0f5b0f5a0f5a0f590f590f580f580f57,0xf6d0f6c0bb80f6b0f6a0f6a0f690f680f670f660f650f640f630f630f620f62,0xf7b0f7a0f790f780f770f770f760f750f740f730f720f710f700f700f6f0f6e,0xf8a0f890f880f870f860f850f850f840f830f820f810f800f7f0f7e0f7d0f7c,0xf960f950f940f930f920f910f910f900f8f0f8f0f8e0f8d0f8d0f8c0f8b0f8b,0xfa30fa20fa20fa10fa00f9f0f9e0f9d0f9c0f9c0f9b0f9a0f9a0f990f980f97,0xfaf0fae0fad0fac0fac0fab0faa0faa0fa90fa80fa70fa60fa50fa50fa40fa4,0xfba0fb90fb90fb80fb70fb70fb60fb60fb50fb40fb40fb30fb30fb20fb10fb0,0xfc40fc30fc30fc30fc20fc10fc10fc10fc00fbf0fbe0fbd0fbd0fbc0fbb0fba,0xfcd0fcc0fcb0fcb0fcb0fca0fca0fc90fc90fc80fc80fc80fc70fc60fc50fc5,0xb740b730b730b730b720b710b710b710b700b700b6f0fcf0fcf0b6d0fce0fce,0x3e303e20b7c03e203e10b7b0b7a0b790b790b780b770b770b760b760b750b74,0xfd40fd30fd30fd30fd20fd20fd20fd10fd10fd003e603e603e403e403e403e3,0xfda0fda0fda0fd90fd90fd90fd80fd80fd80fd70fd70fd70fd60fd60fd50fd4,0xfe10fe10fe00fdf0fdf0fdf0fde0fde0fde0fde0fdd0fdc0fdc0fdb0fdb0fdb,0xfe80fe80fe80fe70fe60fe60fe50fe50fe40fe40fe30fe30fe20fe20fe20fe1,0xff00ff00fef0fee0fee0fee0fee0fed0fed0fec0fec0fec0feb0fea0fe90fe9,0xff90ff80ff80ff70ff60ff60ff50ff40ff40ff30ff30ff20ff20ff20ff10ff1,0x1005100410031002100110000fff0fff0ffe0ffe0ffd0ffc0ffb0ffb0ffa0ffa,0x101110101010100f100e100e100d100c100b100a100910081008100710071006,0x101c101b101a1019101810171016101510151014101410130b090b0910121011,0x102910281028102710261025102510241023102210211020101f101e101e101d,0x103810371036103510341033103210311030102f102f102e102d102c102b102a,0x10461045104410441043104210411040103f103e103d103c103b103a10391039,0x10531052105110501050104f104e104d104c104b104b104a1049104810471047,0x1060105f105f105e105d105c105b105a10591058105810571057105610551054,0x106c106b106a1069106910681068106710671066106510641063106210611061,0x1076107610751075107410731072107110711070106f106e106e106d106d106c,0x107f107f107e107d107d107b107b107c107b107a107910781078107710771077,0x1087108610851085108510841083108310831082108210821082108110801080,0x108d108d108c108c108c108c108b108a108a108a108910891088108710871087,0x1092109210911091109010901090108f108f108f108e108e108e108e108d108d,0x109a109a10991099109810981097109610951095109410941094109310931093,0x10a410a310a310a210a110a110a110a0109f109e109d109d109c109c109b109a,0x10ae10ad10ac10ac10ab10ab10ab10aa10a910a810a810a710a610a610a510a4,0x10b910b810b810b710b610b610b510b410b310b210b210b110b010b010af10ae,0x10c310c210c210c210c110c010bf10be10be10bd10bd10bd10bc10bb10ba10ba,0x10ce10cd10cd10cc10cc10cb10cb10ca10c910c910c810c710c610c510c410c4,0x10d910d810d710d610d510d510d410d410d310d210d210d110d010d010cf10cf,0x10e510e410e310e210e110e010e010df10de10de10dd10dc10dc10db10db10da,0xc940c9410f010ef10ee10ed10ec10eb10ea10e910e910e810e710e710e610e5]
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

def localPhase4 : Phase := ⟨402,37,448,32⟩
def refs4 : Array ℕ := #[0x80107ff07fe07fd07fc10f207fb07fa10f107f807f807f707f607f607f507f4,0x10fa10f9080b10f8080a10f710f6080810f50806080610f4080310f308020801,0x81b081b08190819081711021101110010ff10fe10fd081110fc080f080f10fb,0x110b0827110a082511091108110808231107082111061105081f1104081d1103,0x834083411110832111008310831110f082f110e082c110d082a082a082a110c,0x83d11171117083c1116083b083b1115083a1114111308381112083608360836,0x84708460846084608450844084408440842084208410842083f11191118083d,0x84d111a084c084c084c084c084c084c084b0849084a08490849084808480848,0x84f084f084f084f084f084f084f084f084f084e084d084e084e084d084d084d,0x8530853111c0851085108510851085108510851111b111b111b084f084f084f,0x112008580858111f111f0856085608560856111e111d111d111d111d08530853,0x11250861086111241124085f1123112211221122085c11211121085a085a1120,0x112c112c112b112a112a11291129112811280867086711270865112611260863,0x113611351135113411331132113111301130112f112f112e112e0871112d112d,0x113f0888113e0886113d113d113c113b0881113a113a11391139113811371136,0x114a11491149114808941147114711461145114411431142088d114111411140,0x115108a408a31150114f08a008a0114e089d089d114d089a089a114c0898114b,0x8af08af115708ad08ad08ac08ac1156115508a908a91154115308a708a61152,0x8bb08ba08b91159115808b708b708b608b508b408b308b308b208b108b108b0,0x8c708c608c608c508c508c308c108c108c008bf08bf08be08bd08bc08bc08bb,0x11641163116211621161116008d0115f115f115e115d115d115c115b115a08c8,0x116f116e116e116d116d116c116c116b116a116a116911681167116611661165,0x117c117c117b117a117911781177117711761175117411741173117211711170,0x1186118511841184118411831183118211811180117f117f117e117d117d117d,0x119011901190118f118e118d118d118c118b118a118a11891189118711881187,0x1196119611960904119511941194119411931193119311921192119111911191,0x90d119a119a090d090b11991199119811981198090709070907119711971197,0x119c119c119c119c09100910091009100910090f090f090f090f090e119b090e,0x11a011a011a011a0119f119f119f119e119e119e119e119e119d119d119c119c,0x11a411a411a311a311a311a311a211a211a211a211a111a111a111a111a111a0,0xda2091d091d091c11a711a711a611a609190919091911a511a511a511a511a4,0x92a092a092a11aa09280928092709250925092411a90da30da30922092111a8,0x93709350935093409330932093209310930092f092f092e092c092c092c11ab,0x94209410940093f093f11ac093e093d093c093c093a093a0939093809380937,0x94d094d094c094b11ae09490949094811ad0947094609450945094409440943,0x95b095b095a09590958095711af09560955095409540952095109500950094e,0x9670966096509640964096309630963096211b009610960095f095e095d095c,0x97509730973097109710970096e096e11b1096c096c096b096a096909690968,0x11ba098011b911b8097d11b711b7097b11b611b5097911b411b3097711b20976,0x11c111c111c011c011bf11be11be11bd11bd0985098411bc11bb0982098211ba,0x11cb11ca11ca11c911c811c711c711c611c611c511c511c411c411c311c311c2,0x11d311d311d211d211d211d111d111d011cf11ce11ce11cd11cd11cc11cc11cc,0x11da05ee11d911d911d911d811d711d711d611d611d611d511d511d411d411d4,0x5f805f605f605f605f505f405f405f405f305f205f211dc11db05f005f011da,0x9ad11e011e011df11df11de11de11de09a911dd11dd05fa05fa05fa05fa05f8,0x11e201c511e111e111e109b109b109b109b009b009af09af09af09ae09ae09ae,0x60406030603060306020602060201c80601060106000600060005ff05ff11e2,0x11e4060d11e311e311e3060a060a060a060a0608060806070606060606060605,0x616061506140614061306130613061206120612061106100610060f060e11e4,0x61e061f061e061d061c061c061b061a061a0619061906190618061706170616,0x629062906280628062706270626062606250624062306230622062206210620,0x63206320d290d290d270d26062f062e062e062d062d062c062b062b062b062a,0x1fe063b01fc01fc01fb063a063a063901f8063806370637063601f5063511e5,0x20b020a063f09c10207020709bf09bd09bd09bc09bc063d020111e6063c01ff,0x9c609c509c509c409c309c202130212021102100642020f0641020d020d0640,0x64609cc0224022306450222022102200644021e09cb09ca11e709c809c809c7,0x2320231023109d509d409d309d309d209d209d109d009cf09ce09cd09cd0226,0x9de09dd09dd09dc09db09da09da09d909d809d709d70236023509d602340233,0x9eb09ea09e909e809e709e709e609e509e409e3024409e209e1024109e009df,0x9f509f409f309f309f209f1025409f009f0025209ef09ee09ed09ec09ec09eb,0x9ff09fe09fe09fe09fd09fd09fc09fc09fb09fa09fa09f909f809f709f709f6,0x11e911e911e906490a040a050a0411e811e811e811e80a010a010a000a0009ff,0x11ed0a0c0a0c0271027111ec11eb11eb11eb11eb11ea11ea11ea11ea11ea11e9,0xa110a110a11027502750a1011ee11ee11ee0a0e0a0e0a0e0a0e11ed11ed11ed,0x11f20a170a1711f111ef11f011ef11ef0a140a140a140a140a120a120a120a12,0xa1f11f711f611f611f60a1c11f511f511f411f411f411f311f311f211f211f2,0x12011200120011ff11ff11fe11fd11fd11fc11fb11fb11fa11f911f811f811f8,0x1209120912091208120712061206120512051204120312031202120212021201,0x121312121212121112111210120f120e120e120d120c120b120b0a33120a120a,0x121f121e121e121d121c121b121a121a12191219121812171216121512141213,0x122b0a56122a12291228122712261225122412240a4f1223122212211220121f,0x1234123312330a600a5f0a5e12321231123112301230122f122e122d122d122c,0xa6e0a6d0a6d0a6c0a6b0a6b0a6a0a690a680a670a660a661237123612361235,0x123912380a780a770a760a750a750a730a730a720a710a710a700a700a700a6f,0x1240123f123e0a83123d123c0a81123b123b0a7f0a7e0a7e123a0a7c0a7b0a7a,0x124b124a124912481247124712460a8f124512440a8c124312420a8912411241,0x125712561256125612551254125312520a9b12511250124f124e124d124c0a95,0x12631263126212621261126112601260125f125e125d125c125b125a12591258,0x126c126b126a126a12691269126812671267126612660ab01265126412641264,0x127512751275127412740abf127312730abd127212711270126f126e126e126d,0x127d127d127d127c127c127b127a1279127912790ac6127812780ac412771276,0x1280128012801280128012800acf0acf127f127f127e0acc0acc0acc0acc0acb,0xad10ad10ad00ad00ad00ad00ad00ad00ad00ad00ad00ad00ad00ad012801280,0xad60ad50ad50ad50ad50ad40ad40ad20ad20ad30ad20ad20ad20ad20ad20ad1,0xadd0adc0adb0adb0ada0ada0ada0ada0ad90ad80ad80ad80ad70ad70ad60ad6,0xae60ae60ae60ae50ae40ae30ae20ae10ae00ae00ae00adf0adf0adf0ade0add,0xaf20af212820aef0aef0aed0aed12810aec0aeb0aea0ae90ae90ae80ae70ae7,0x12890afc0afc12880afb0af90af812870af712860af612850af512840af41283,0xb0c0b0a12911290128f0b07128e128d0b050b030b03128c128b0aff128a128a,0x12970b180b180b1612960b1512950b130b130b110b110b0f12940b0e12931292,0x129a0b270b260b250b240b230b2312990b210b210b1f0b1e0b1d0b1c12980b1a,0xb330b310b310b30044c0b2f0b2f0b2e0b2c0b2d0b2c0b2b0b2b129b0b290b29,0x12a10b3f0b3e0b3d12a0129f129f0b3a0b39129e129d0b370b37129c0b340b34,0x12ab12aa12aa12a912a912a812a712a712a612a512a40b430b4212a312a212a2,0x12b512b412b412b312b212b212b112b112b012af12af12ae12ae12ad12ac12ac,0x12c012bf12be12be12bd12bc12bc12bc12bb12ba12b912b812b812b712b612b5,0x12c912c912c812c812c812c712c612c512c512c412c412c412c312c212c212c1,0x12d612d512d512d412d412d312d212d212d112d012cf12ce12cd12cc12cb12ca,0x74012de12de12dd12dd12dc12db12db12db12da12d912d812d812d712d612d6,0x3ee03ed03ed03ec074507450744074407440743074303e912df074007400740,0x12e00b8103f20b810b8103f103f103f103f003f003ef03ef03ef03ee03ee03ee,0x12e712e612e612e512e512e412e412e412e312e312e212e112e112e112e012e0,0x12ef12ef12ef12ee12ee12ed12ec12ec12eb12eb12ea12ea12e812e812e912e8,0x12f712f712f612f512f512f512f512f412f412f312f212f212f112f012f012f0,0x13001300130012ff12fe12fe12fd12fc12fb12fa12fa12f912f912f912f812f8,0xbaa1309130813070ba6130613051305130413040ba213031302130213011301,0x13120bb5131113100bb3130f130e0bb1130d0baf0baf130c130c0bad130b130a,0xbc113160bbf0bbe0bbd0bbd13150bbb13140bba0bba0bb90bb813130bb70bb6,0xbce0bcd0bcd0bcc0bcb0bca0bca0bc90bc80bc70bc60bc50bc40bc30bc30bc2,0xbdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd40bd30bd20bd10bd00bcf,0xbeb0bea0be90be90be80be60be60be50be40be30be20be10be00bdf0bde0bde,0xbf80bf713190bf513180bf40bf30bf20bf10bf00bf013170bee0bed0bec0bec,0x131c0c05131b0c030c030c010c010c00131a0bfe0bfd0bfc0bfc0bfa0bfa0bf9,0x1324132313220c0f1321132013200c0d131f131e0c0a0c0a0c080c080c07131d,0x132b132b0c1a132a132a13291328132713270c150c1513261326132513250c12,0x133313331332133113311330133013301330132f132f132e132e132d132c132c,0x1339133813381338133813371336133613361335133513351335133413341334,0x133e133e133d133d133d133d133d133b133b133b133c133b133a133913391339,0x13420c3a0c3a0c3a0c3a0c39134113411340134013400c360c360c36133f133e,0x1348134713470c400c400c400c3f134613461345134413441343134313421342,0x1350134f134e134d134d134c134c134c134b134a134a134913490c4313481348,0x1359135913581358135713561355135513541354135313521352135113511350,0x1362136113611360135f135e135e135d135d135c135b135b135a135a135a1359,0x136c136b136a136a136913681368136713671366136613661365136413631363,0x13761375137513741374137313721371137013701370136f136e136e136d136d,0x138113801380137f137e137e137d137c137b137a137a13791378137813771377,0xc890c881388138713860c850c850c8413851385138413831383138213820c7f,0x7f407f40c930c920c910c90138c0c8f0c8e138b138b0c8c0c8b138a13890c89]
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

def localPhase5 : Phase := ⟨402,37,480,32⟩
def refs5 : Array ℕ := #[0xca20ca00c9f0c9e0c9d138e0c9b0c9a138d0c980c980c970c960c960c950c94,0x139713960cac13950cab139413930ca913920ca7139113900ca4138f0ca30ca2,0xcbb0cbb0cb90cb90cb7139d139d139c139b0cb4139a0cb213990cb00cb01398,0x13a60cc713a50cc513a413a313a30cc313a20cc113a113a00cbf139f0cbd139e,0xcd40cd413ad0cd213ac0cd10cd113ab0ccf13aa0ccc13a90cca13a813a813a7,0xcdd13b313b30cdc13b20cdb0cdb13b10cda13b013af0cd813ae0cd60cd60cd6,0xce70ce60ce60ce60ce50ce40ce40ce40ce20ce20ce10ce20cdf13b513b40cdd,0xced08520cec0cec0cec0cec0cec0cec0ceb0cea0ce90ce90ce90ce80ce80ce8,0xcef0cef0cef0cef0cef0cef0cef0cef0cef0cee0ced0ced0ced0ced0ced0ced,0xcf20cf213b70cf00cf00cf013b613b613b613b613b613b613b60cef0cef0cef,0x13bc0cf713bb13ba13ba13b913b913b913b913b813b813b813b813b80cf20cf2,0x13c113c013c013bf13bf0cfd0cfd13be13be13be0cfb13bd13bd0cf90cf913bc,0x13c813c80d0b13c713c713c613c613c513c50d060d0613c40d0413c313c20d02,0x13d313d213d213d113d013cf13ce13cd13cd13cc13cb13ca13ca0d0f13c913c9,0x13dd0d2513dc13db13da13d913d813d70d1e13d613d613d513d513d413d413d3,0x13e513e413e413e30d2e13e213e213e113e013df13df13de09b909b809b809b7,0x13eb0d3e0d3d0d3d13ea0d3a0d3a13e90d370d3713e80d340d3413e70d3213e6,0xd4a0d4913f10d470d470d460d4613f013ef0d430d4313ee13ed0d410d4013ec,0xd560d550d5413f313f20d520d520d510d500d4f0d4f0d4f0d4e0d4d0d4c0d4b,0xd620d610d610d600d600d5e0d5c0d5c0d5b0d5a0d5a0d590d580d570d570d56,0x13fd13fc13fb13fb13fa13f90d6a13f813f813f713f613f613f513f4115b0d63,0x140814071407140614061405140514041403140314021401140013ff13ff13fe,0x141414141413141214111410140f140f140e140d140c140c140b140a11721409,0x11861186141c141c141c141b141b141a14191418141714171416141514151415,0x141f11901190141e141d118d118d118c118b118a118a11891189118711871187,0x1425142514250d94142414231423142314221422142214211421142011911420,0x90d090d090d090d090b142814281427142714270d970d970d97142614261426,0x119c119c119c119c09100910091009100910090f090f090f090f090e090e090e,0x142911a011a011a0119f119f119f119e119e119e119e119e119d119d119c119c,0x142d142d142c142c142c142c11a2142b142b11a211a1142a142a11a111a11429,0xda20da20da20da114301430142f142f0d9e0d9e0d9e142e142e142e142e142d,0x92a092a092a11aa092809280928092509250da414310da30da30da3092011a8,0x93709350935093409330932093209310930092f092f092e092c092c092c11ab,0x94209410940093f093f11ac093e093d093c093c093a093a0939093809380937,0x94d094d094c094b11ae09490949094811ad0947094609450945094409440943,0x95b095b095a09590958095711af09560955095409540952095109500950094e,0x9670da80da7096409640da60da609630962143209610960095f095e095d095c,0xdb50db30db30db10db10db00dae0dae14330dac0dac0dab0daa0da90da90968,0x1438098011b911b90dbb11b711b70dba143711b50db9143614350db714340db6,0x11c111c111c011c011bf11be11be11bd11bd0985098411bc11bb098209821438,0x11cb05de11ca11c911c811c711c711c611c611c511c511c411c411c311c311c2,0x5e705e705e605e605e605e505e505e405e305e205e211cd11cd05e005e011cc,0x5ef05ee05ed05ed05ed05ec05eb05eb05ea05ea05ea05e905e905e805e805e8,0x5f805f705f605f605f505f405f405f405f305f205f205f205f105f005f005ef,0x1bf05fe05fe05fd05fd05fc05fc05fc01bb05fb05fb05f905f905f905f905f8,0x1c50dc001c401c401c401c301c301c301c201c201c101c101c101c001c001c0,0x143e143d143d143d143c143c143c0dc3143b143b143a143a143a1439143901c5,0x60e1442060c060c060c060b060b060b060b060906091441144014401440143f,0x144b144a1449144914481448144814471447144714461445144514441443060e,0x145214521452145114501450144f144e144e144d144d144d144c00fc00fc144b,0x145b145b145a145a145914591458145814571456145514551454145414531453,0x14641464146314631462146114611460146013dc13dc145f145d145e145d145c,0xdf2146d0df00df00def146c146b146a0deb14691468146814670de814661465,0xe000dff14700dfd0dfb0dfb0dfa0df80df80df70df7146f0df5146e146e0df3,0xe0a00be00be00bd00bc0e090e080e070e060e0514730e0414720e020e021471,0x14770e170e170e1614760e150e140e1314750e110e100e0f14740e0d0e0c0e0b,0xe240e230e230e220e210e200e200e1f0e1f0e1e0e1d0e1c0e1b0e1a0e1a0e19,0xe310e300e300e2f0e2e0e2d0e2c0e2b0e2a0e290e290e280e270e260e260e25,0xe400e3f0e3e0e3d0e3c0e3c0e3b0e3a0e390e380e370e360e350e340e330e32,0xe4d0e4c0e4b0e4a0e490e480e470e460e460e450e440e430e420e410e410e40,0xe590e580e580e570e560e550e540e540e530e520e520e510e500e4f0e4f0e4e,0x147a147a147a14790e5e0e5f0e5e14781478147814780e5b0e5b0e5a0e5a0e59,0x147f0e680e68147e147e147d147c147c147c147c147b147b147b147b147b147a,0xe6d0e6d0e6d0e6d0e6d0e6c1480148014800e6a0e6a0e6a0e6a147f147f147f,0x14850e730e731484148314831482148214811481148114810e6e0e6e0e6e0e6e,0xe7d148c148b148b148b0e7a148a148914871488148714861486148514851485,0x149514941494149314931492149214920e8314911490148f148e148d148d148d,0x149e149e149e149d149c149b149b149a149a0e8c149914981496149714961495,0x14a814a714a614a514a514a414a314a214a214a114a114a014a00e93149f149f,0x14b414b314b314b214b114b014af14af14ae14ae14ad14ac14ab14aa14a914a8,0x14c00eb40eb414bf14be14bd14bc14bb14ba14b90eae14b814b714b614b514b4,0x14ca14c914c90ebe0ebd0ebd14c814c714c714c614c514c414c314c214c214c1,0xecd0ecc0ecb0eca0ec90ec90ec80ec70ec60ec60ec50ec514ce14cd14cc14cb,0x14d114d00ed70ed60ed50ed414cf0ed20ed20ed10ed00ed00ecf0ecf0ecf0ece,0x14d714d614d60ee114d514d40edf14d314d30edd0edc0edc14d20eda0eda0ed9,0x14e214e114e014df14de14de14dd0eec14dc14db0ee914da14d90ee614d814d8,0x14ed14ec14ec14ec14eb14ea14e914e80ef914e714e714e614e514e414e30ef3,0x14f914f914f814f814f714f714f614f614f514f414f314f214f114f014ef14ee,0x150415031502150114ff150014ff14fe14fe14fd14fd0f1014fc14fb14fa14fa,0x150d150d150d150c150c0f1f150b150b0f1d150a150915081507150615061505,0x1513151315120f290f29151115110f270f270f270f26151015100f24150f150e,0x1517151715171517151715170f3115161514151515140f2d0f2d0f2d0f2d0f2c,0xf330f330f320f320f320f320f320f320f320f320f320f320f320f3215171517,0xf380f370f370f370f370f360f350f340f340f340f340f340f340f340f340f33,0xf410f400f3f0f3f0f3e0f3e0f3e0f3e0f3d0f3c0f3c0f3b0f3a0f390f380f38,0xf4a0f4a0f4a0f490f480f470f460f450f440f440f440f430f430f430f420f41,0xf560f5615190f530f530f510f5115180f500f4f0f4e0f4d0f4d0f4c0f4b0f4b,0x15200f600f60151f0f5f0f5d0f5c151e0f5b151d0f5a151c0f59151b0f58151a,0xf6e0f6c1527152615250f6a152415230f680f660f66152215210f6310091009,0x152e0f7a0f7a0f78152d0f77152c0f750f750f73152b0f71152a0f7015291528,0x15310f890f880f870f860f850f8515300f830f830f810f800f7f0f7e152f0f7c,0xf960f940f940f930f920f910f910f900f8f0f8f0f8e0f8d0f8d15320f8b0f8b,0x15390fa20fa20fa11538153715360f9d0f9c153515340f9a0f9a15330f970f97,0x154415431542154115411540153f153f153e153d153c0fa60fa5153b153a153a,0x154f154e154e154d154c154c154b154b154a1549154915481548154715461545,0x155915581557155715561555155515551554155315531552155215511550154f,0x15601560155f155f155f155e155e155d155d155c155c155c155b155a155a155a,0x12d612d512d512d412d412d312d212d212d112d012cf12cf156212cc12cc1561,0x73f073e12de073d073d12dc12db12db12db12da12d912d812d812d712d612d6,0xfd8156715670fd5156615661565156515651564156307420741073f073f073f,0x156c0fdc0fdc0fdc0fdc0fdb156b156b156a156a1569156915690fd815680fd8,0x15731573157215711571157015701570156f156f156e156d156d156d156c156c,0x157a157a157a1579157915781577157715761576157515751574157415741574,0x1582158215811580158015801580157f157f157e157e157e157d157c157b157b,0x158b158b158b158a158915891588158715861585158515841584158415831583,0x10041594159315921000159115901590158f158f0ffc158e158d158d158c158c,0x1599101015981597100e1596100c100c1595100a10091520152010070f60151f,0x101c159d101a101910181017159c1015159b1014101410130b09159a10121011,0x102910281028102710261025102510241023102210211020101f101e101e101d,0x103810371036103510341033103210311030102f102f102e102d102c102b102a,0x10461045104410441043104110411040103f103e103d103c103b103a10391039,0x1053105215a01050159f104f104e104d104c104b104b159e1049104810471047,0x15a4105f15a3105d105d15a2105b105a15a11058105810571057105510551054,0x15ac15ab15aa106915a915a815a8106715a715a61064106410621062106115a5,0x15b315b3107415b215b215b115b015af15af106f106f15ae15ae15ad15ad106c,0x15bb15bb15ba15b915b915b815b815b815b815b715b615b515b515b415b415b4,0x15c115c015c015c015c015bf15be15be15be15bd15bd15bd15bd15bc15bc15bc,0x15c615c615c515c515c515c515c515c415c415c415c315c315c215c115c115c1,0x1095109415c915c915c915c815c815c810911091109110901090109015c715c6,0x15ce15cd15cd109b109b109b15cc15cb15cb15ca15ca15ca1096109610951095,0x15d715d615d615d515d515d415d415d415d315d215d115d015d015cf15ce15ce,0x15e015e015df15df15de15dd15dd15dd15dc15dc15db15da15da15d915d815d7,0x15e915e815e815e715e615e515e415e315e315e215e215e215e115e115e115e0,0x15f315f215f215f215f115f015ef15ee15ee15ed15ed15ed15ec15eb15ea15ea,0x15fc15fb15fb15fa15fa0ea514b214b115f915f915f815f715f615f515f415f4,0x1607160616051604160316031602160216011600160015ff15fe15fe15fd15fd,0x10e510e4160e160d160c10e010e010df160b160b160a160916091608160810da,0xc940c9410f010ef10ee10ed161210eb10ea1611161110e810e71610160f10e5]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
    by_cases hcut1 : φ ≤ ((402:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
    by_cases hcut1 : φ ≤ ((402:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((366:ℝ)*(Real.pi/2048)) ((402:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((402:ℝ)*(Real.pi/2048)) ((439:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
