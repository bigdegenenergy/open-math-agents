import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  | 0 => #[0x3f1800,0x401800,0xd000d401801,0x180018401802,0x220021401803,0x2b002a401804,0x490048411805,0x4f004d411806,0x50004e411906,0x560054411907,0x5d005a411908,0x6a0067421908,0x70006d421909,0x77007242190a,0x7d007842190b,0x87008143190b,0x8d008743190c,0x93008c43190d,0x99009143190e,0xa2009a441a0e,0xa8009f441a0f,0xae00a3441a10,0xb500ab451a10,0xbb00af451a11,0xc100b4451a12,0xcd00bf461a13,0xd300c3461a14,0xde00cd471a15,0xe400d1471a16,0xe500d2471b16,0xf000dc481b17,0xf600e0481b18,0x10100e8491b19,0x10600ec491b1a,0x11100f44a1b1b,0x11700f84a1b1c,0x12100ff4b1b1d,0x12c01094c1c1e,0x132010c4c1c1f,0x13b01134d1c20,0x14501194e1c21,0x14b011c4e1c22,0x14e011f4f1c22,0x15401224f1c23,0x15d0127501c24,0x15f012b501d24,0x1680130511d25,0x16d0133511d26,0x1710135521d26,0x1770138521d27,0x180013c531d28,0x185013e531d29,0x1880140541d29,0x1910144551d2a,0x1970145551d2b,0x198014a551e2b,0x1a1014e561e2c,0x1aa0151571e2d,0x1ad0152581e2d,0x1b20154581e2e,0x1bb0156591e2f,0x1c301585a1e30,0x1c5015e5a1f30,0x1cd01605b1f31]
  | 1 => #[0x1d301615b1f32,0x1d601625c1f32,0x1db01635c1f33,0x1de01645d1f33,0x1e301645d1f34,0x1e601655e1f34,0x1eb01655e1f35,0x1ee01665f1f35,0x1f0016d5f2035,0x1f8016e602036,0x200016f612037,0x205016f612038,0x2080170622038,0x2100170632039,0x2120178632139,0x21a017864213a,0x21c017965213a,0x222017965213b,0x224017966213b,0x229017966213c,0x22c017967213c,0x22e018167223c,0x234018167223d,0x236018168223d,0x238018169223d,0x23d018169223e,0x24201896a233e,0x24a018a6b233f,0x24c01916b243f,0x24e01916c243f,0x25101996c253f,0x24b01996c253e,0x24901996b253e,0x24401996b253d,0x24601a06b263d,0x24401a06a263d,0x23e019f6a263c,0x236019f69263b,0x231019e69263a,0x23301a569273a,0x23001a468273a,0x22b01a4682739,0x22801a3672739,0x22301a2672738,0x22001a2662738,0x21b01a1662737,0x21401a4652836,0x20b019d642735,0x20c01a2642835,0x204019f632834,0x1fe019e632833,0x1fc019d622833,0x1f6019b622832,0x1f30199612832,0x1ee0198612831,0x1eb0196602831,0x1e70198602930,0x1e401965f2930,0x1de01945f292f,0x1d6018f5e292e,0x1cd018b5d292d,0x1c701885d292c,0x1c401865c292c,0x1bb01815b292b]
  | 2 => #[0x1b701815b2a2a,0x1b4017e5a2a2a,0x1ad01795a2929,0x1ae017b5a2a29,0x1a50175592a28,0x19c016f582a27,0x1930169572a26,0x18a0162562a25,0x184015f562a24,0x17b0158552a23,0x1770155542a23,0x1730153542b22,0x169014b532b21,0x1630147532b20,0x15f0144522b20,0x15a013f522b1f,0x1500138512b1e,0x146012f502b1d,0x140012b502b1c,0x13601234f2b1b,0x131011e4f2b1a,0x12c011a4e2b1a,0x12201114d2b19,0x12201124d2c19,0x11d010d4d2c18,0x11201044c2c17,0x10c00ff4c2c16,0x10700fa4b2c16,0x10100f64b2c15,0xf600ec4a2c14,0xf000e74a2c13,0xeb00e1492c13,0xe500dc492c12,0xd900d1482c11,0xd300cc482c10,0xc700c0472c0f,0xc100bc472d0e,0xba00b5462d0e,0xb400af462d0d,0xa600a2452d0c,0xa0009d452d0b,0x92008f442d0a,0x8b0089442d09,0x7b0079432d08,0x750074432d07,0x6f006e432d06,0x630062422d06,0x5d005c422d05,0x460045412d04,0x3f003f412e03,0x1b001b402e02,0xf000f402e01,0x402e00,0x3f2e00,0x3e2e01,0x3e2e02,0x3e2e03,0x3d2e04,0x3d2e05,0x3c2f06,0x3c2f07,0x3c2f08,0x3b2f08,0x3b2f09]
  | 3 => #[0x3b2f0a,0x3b2f0b,0x3a2f0c,0x3a2f0d,0x2700233a2f0e,0x3e00393a2f0f,0x1e0019392f0f,0x3a0034392f10,0x3b0036393010,0x4e0048393011,0x5e0057393012,0x6c0064393013,0x780070393014,0x79006f383015,0x85007b383016,0x900086383017,0x9c0090383018,0xa60099383019,0xb000a338301a,0xba00ac38301b,0xc500b638311c,0xce00bd38301d,0xcf00be38311d,0xd800c638311e,0xe100ce38311f,0xeb00d6383120,0xf300de383121,0xfc00e5383122,0x10200eb393122,0x10b00f2393123,0x11300f9393124,0x11c0100393125,0x1240107393126,0x1250109393226,0x13301143a3227,0x13b011b3a3228,0x14301213a3229,0x14b01273a322a,0x14f012c3b322a,0x15701323b322b,0x15f01383b322c,0x16b01413c322d,0x17301473c322e,0x177014b3d322e,0x18001533d332f,0x18801583d3330,0x18701563d3230,0x18c015c3e3330,0x19401613e3331,0x19b01663e3332,0x19f016a3f3332,0x1a6016f3f3333,0x1aa0172403333,0x1b20177403334,0x1b9017c403335,0x1bc017f413335,0x1c70186423336,0x1ca0188433336,0x1d30190433437,0x1db0194443338,0x1dd0196443438,0x1e4019b443439,0x1e7019d453439,0x1ea01a0463439]
  | 4 => #[0x1f101a446343a,0x1f401a647343a,0x1fb01aa47343b,0x1fe01ac48343b,0x20101ae49343b,0x20801b249343c,0x20a01b44a343c,0x20c01b74a353c,0x21301bb4a353d,0x21401ba4b343d,0x21601bd4b353d,0x21901bf4c353d,0x21b01c14d353d,0x22201c44d353e,0x22501c64e353e,0x22701c84f353e,0x23101cd50353f,0x23301cf51353f,0x23601d052353f,0x23701d452363f,0x23a01d553363f,0x23c01d754363f,0x23f01d955363f,0x24101da56363f,0x24301dc57363f,0x23f01db58363e,0x24101dc59363e,0x24301e059373e,0x23c01dd59373d,0x23e01de5a373d,0x23801db5a373c,0x23a01dd5b373c,0x23301da5b373b,0x23601dc5c373b,0x22f01d95c373a,0x22801d65c3739,0x22201d25c3738,0x22401d45d3738,0x22601d75d3838,0x21e01d15d3737,0x21f01d45d3837,0x21901d05d3836,0x21201cd5d3835,0x20b01c95d3834,0x20501c65d3833,0x20201c45c3833,0x1ff01c25d3832,0x1fc01c05c3832,0x1f501bc5c3831,0x1ef01b85c3830,0x1e901b45c382f,0x1df01ae5b382e,0x1d901aa5b382d,0x1da01ac5b392d,0x1d401a75b392c,0x1c9019f5a382b,0x1ca01a05a392b,0x1c4019c5a392a,0x1be01985a3929,0x1bb0195593929,0x1b40191593928,0x1ae018c593927,0x1a50185583926,0x19e0180583925]
  | 5 => #[0x1950179573924,0x18f0174573923,0x18b0171563923,0x185016c563922,0x17f0167563921,0x17c0164553921,0x175015f553920,0x16c015754391f,0x166015254391e,0x160014d54391d,0x15c014a53391d,0x156014553391c,0x14c013c52391b,0x14c013d523a1b,0x1460138523a1a,0x13c012e513919,0x13c012f513a19,0x1320126503a18,0x128011c4f3a17,0x12201174f3a16,0x117010d4e3a15,0x11101084e3a14,0x10600fe4d3a13,0x10000f94d3a12,0xfb00f44c3a12,0xf500ef4c3a11,0xf000e94b3a11,0xea00e44b3a10,0xde00d94a3a0f,0xd800d44a3a0e,0xcc00c8493a0d,0xc000bd483a0c,0xba00b7483a0b,0xad00ab473a0a,0xa0009e463a09,0x9a0098463a08,0x910090453a08,0x8c008a453a07,0x7c007b443a06,0x6b006a433a05,0x660065433a04,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x403b00,0x3f3b00,0x3f3a00,0x3e3b01,0x3d3b01,0x3d3b02,0x3c3b03,0x3b3b04,0x3b3b05,0x3a3b05,0x3a3b06,0x393b07,0x393b08,0x383b08,0x383b09,0x373b0a,0x363b0b,0x363b0c,0x353b0c]
  | 6 => #[0x353b0d,0x343b0d,0x343b0e,0x40003333b0f,0xb0007333b10,0xb0007323b10,0x11000c323b11,0x170010313b12,0x1c0014303b13,0x220018303b14,0x2200182f3b14,0x27001b2f3b15,0x27001b2e3b15,0x2b001e2e3b16,0x3000222d3b17,0x3400252c3b18,0x3800282c3b19,0x3c002a2b3b1a,0x40002d2a3b1b,0x4300302a3b1c,0x430030293b1c,0x470032293b1d,0x4f0041293b1e,0x4a0034283b1e,0x560048283b1f,0x600051273c20,0x750065273c21,0x730063273b21,0x790068263b22,0x7c006b263c22,0x8d007b263c23,0x92007e253b24,0x940080253c24,0xa3008f253c25,0xa90094243c26,0xb800a1243c27,0xaf0099233c27,0xbe00a6233c28,0xcb00b2233c29,0xd100b7223c2a,0xde00c2223c2b,0xeb00cd223c2c,0xe400c7213c2c,0xf000d2213c2d,0xfc00dc213c2e,0x10800e6213c2f,0x10e00eb203c30,0x11900f4203c31,0x12400fe203c32,0x12f0107203c33,0x13a0110203c34,0x1450119203c35,0x14f0121203c36,0x15a0129203c37,0x1640131203c38,0x16e0139203c39,0x172013d213c39,0x17c0145213c3a,0x186014c213c3b,0x18a0150223c3b,0x1940157223c3c,0x1a10162233c3d,0x1a50166243c3d,0x1ae016c243c3e]
  | 7 => #[0x1b20170253c3e,0x1b60173263c3e,0x1bf0179263c3f,0x1c3017d273c3f,0x1c60180283c3f,0x1ca0183293c3f,0x1cd01862a3c3f,0x1d101892b3c3f,0x1d4018c2c3c3f,0x1d8018f2d3c3f,0x1db01922e3c3f,0x1d6018f2f3c3e,0x1d90192303c3e,0x1dd0195313c3e,0x1d70192323c3d,0x1db0195333c3d,0x1d60192343c3c,0x1d90195353c3c,0x1dd0198363c3c,0x1d40193363c3b,0x1d80196373c3b,0x1d30193383c3a,0x1d60196393c3a,0x1ce0191393c39,0x1d101943a3c39,0x1c9018e3a3c38,0x1cd01913b3c38,0x1c5018c3b3c37,0x1c8018f3c3c37,0x1c001893c3c36,0x1c4018c3d3c36,0x1bc01873d3c35,0x1bf018a3e3c35,0x1b801843e3c34,0x1bb01883f3c34,0x1b301823f3c33,0x1af0180403c32,0x1a7017a403c31,0x1ab017d413c31,0x1a30177413c30,0x19b0172413c2f,0x19f0175423c2f,0x197016f423c2e,0x193016c433c2d,0x18b0167433c2c,0x1870164443c2b,0x180015e443c2a,0x1780159443c29,0x1740156453c28,0x16d0150453c27,0x166014a453c26,0x15e0144453c25,0x1620148463c25,0x15b0142463c24,0x153013c463c23,0x14c0136463c22,0x1450130463c21,0x13e012a463c20,0x1360124463c1f,0x12f011d463b1e,0x12f011e463c1e,0x1280118463c1d,0x1200111463b1c,0x11a010c463c1b]
  | 8 => #[0x1130105463c1a,0x1120105463b1a,0x10b00ff463b19,0x10400f8463b18,0xfd00f2463b17,0xf600ec463b16,0xef00e6463b15,0xe800df463b14,0xe100d9463b13,0xd400cd453b12,0xcd00c7453b11,0xc600c0453b10,0xbf00ba453b0f,0xb800b4453b0e,0xb100ac443b0e,0xaa00a6443b0d,0xa3009f443b0c,0x9c0099443b0b,0x8c008a433b0a,0x850083433b09,0x7e007d433b08,0x780076433b07,0x6c006b423b07,0x650064423b06,0x5e005e423b05,0x580057423b04,0x480047413b04,0x400040413b03,0x1c001c403b02,0xf000f403b01,0x3e3b02,0x3d3b03,0x3d3b04,0x3c3b04,0x3c3a05,0x3b3b06,0x3b3b07,0x3a3a07,0x3a3a08,0x393a09,0x393a0a,0x383a0a,0x383a0b,0x373a0c,0x373a0d,0x363a0d,0x363a0e,0x353a0f,0x40003343a10,0xb0007343a11,0xb0007333a11,0x11000b333a12,0x11000b323a12,0x16000f323a13,0x1b0013313a14,0x200017313a15,0x200017303a15,0x25001a303a16,0x2a001d2f3a17,0x2a001d2e3a17,0x2e00202e3a18,0x3200232d3a19,0x3600262d3a1a,0x3600262c3a1a]
  | 9 => #[0x3a00292c3a1b,0x3d00302b3a1c,0x3d002b2a3a1c,0x4400372a3a1d,0x4c003e293a1e,0x640055293a1f,0x51004228391f,0x6a005b283a20,0x5b004c273a20,0x6e005e273921,0x60004f263921,0x750063263922,0x7c0069253923,0x82006f243924,0x890074233925,0x8f007a223926,0x96007f213927,0xa6008e213928,0x9d0085203928,0xad0094203929,0xb300991f392a,0xc200a61f392b,0xba009e1e392b,0xc800ab1e392c,0xc000a31d392c,0xce00b01d392d,0xd500b51c392e,0xe200c11c392f,0xdb00ba1b392f,0xe600c31b3830,0xe200bf1a3930,0xef00cb1a3931,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x12000ef143838,0x12c00f9143839,0x12600f4133839,0x13200fe13383a,0x13000fb13373a,0x13e010713383b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x15a011a10373f,0x157011710363f,0x14c010e10363e,0x14a010b10353e,0x14e011011353e,0x153011412353e,0x148010b12353d,0x14d011013353d,0x147010c14353c]
  | 10 => #[0x14c011015353c,0x141010815353b,0x146010c16353b,0x143010916343b,0x14a011117353b,0x13f010817353a,0x13d010517343a,0x142010a18343a,0x1370101183439,0x13c0106193439,0x13601021a3438,0x12b00f91a3437,0x13100fe1b3437,0x13601031c3437,0x12b00fa1c3436,0x13000ff1d3436,0x12500f61d3435,0x12b00fb1e3435,0x11d00f01e3334,0x12500f71f3434,0x11800ec1f3333,0x11d00f1203333,0x11800ee213332,0x10d00e4213331,0x11300ea223331,0x10e00e6233330,0x10300dd23332f,0x10900e324332f,0x10400df25332e,0xff00dc26332d,0xfa00d927332c,0xf800d627322c,0xf500d528332b,0xef00d029322a,0xeb00cd2a3229,0xe000c32a3228,0xe600ca2b3228,0xdb00c02b3227,0xd700bd2c3226,0xd300bb2d3225,0xcf00b82e3224,0xc400ae2e3223,0xcc00b52f3223,0xc000ab2f3222,0xbd00a9303221,0xbb00a7303121,0xb800a5313120,0xac009b31311f,0xb500a332311f,0xa9009932311e,0xa7009733311d,0x9b008c33311c,0xa4009534311c,0x98008a34311b,0x96008935311a,0x8a007e353119,0x88007d363118,0x7b0071363117,0x7a0070363017,0x87007c373117,0x7a0071373116,0x6b0063383014,0x5f00593a3011,0x50004b3a3010]
  | 11 => #[0x3f003a3a300f,0x53004e3b300f,0x44003f3b300e,0x30002c3b300d,0x4900453c300d,0x3800353c300c,0x22001f3c300b,0x3c300a,0x2e002b3d2f0a,0x1300113d2f09,0x3d2f08,0x3d2f07,0xc000b3e2f07,0x3e2f06,0x3e2f05,0x3e2f04,0x3f2f03,0x3f2f02,0x3f2f01,0x3f2f00,0x260025402e03,0x300030402e04,0x3a0039402e05,0x440043402e06,0x4d004c402e07,0x560054402e08,0x4e004c3f2e09,0x5900563f2e0a,0x5800563f2d0a,0x62005f3f2d0b,0x6c00683f2d0c,0x7500713f2d0d,0x7e00793f2d0e,0x8700823f2d0f,0x7c00763e2d0f,0x85007f3e2d10,0x8f00883e2d11,0x9800903e2d12,0xa000983e2d13,0xa900a03e2d14,0xa000973d2d14,0xa8009e3d2c15,0xb100a63d2c16,0xb100a53c2c17,0xba00ad3c2c18,0xc300b53c2c19,0xc400b53b2c1a,0xcd00bd3b2c1b,0xcf00bd3a2c1c,0xd700c53a2c1d,0xe000cc3a2c1e,0xd900c6392c1e,0xe100cc392b1f,0xea00d3392b20,0xec00d4382b21,0xf500db382b22,0xee00d5372b22,0xf700dd372b23,0xfa00de362b24,0x10300e5362b25,0xfd00e0352b25,0x10500e7352b26,0x10e00ee352b27,0x10800e8342b27]
  | 12 => #[0x11000ed342a28,0x10a00e8332a28,0x11300ef332a29,0x10d00ea322a29,0x11600f1322a2a,0x11f00f7322a2b,0x11a00f2312a2b,0x12200f9312a2c,0x11d00f4302a2c,0x12600fb302a2d,0x12100f62f2a2d,0x12800fa2f292e,0x12a00fd2f2a2e,0x12e00ff2e2a2f,0x12b00fc2e292f,0x12600f82d292f,0x12f00fe2d2930,0x13801052d2931,0x13301012c2931,0x13701032b2932,0x13b01052a2933,0x1400107292934,0x13b0103282934,0x13800ff282834,0x1420106282835,0x13d0102272835,0x1460108272836,0x1410104262836,0x14a010a262837,0x1450106252837,0x14f010d252838,0x14a0108242838,0x1450104232838,0x14c0107232739,0x14f010b232839,0x14a0107222839,0x151010922273a,0x14c010521273a,0x151010820273b,0x14c01041f273b,0x155010a1f273c,0x15101061e273c,0x14c01021d273c,0x14900fe1d263c,0x15301041d263d,0x14e01001c263d,0x14900fc1b263d,0x15301031b263e,0x14e00ff1a263e,0x14900fb19263e,0x14600f619253e,0x14b00f918253f,0x14600f517253f,0x14100f116253f,0x13e00ec16243f,0x13c00ec15253f,0x13900e815243f,0x13300e314243f,0x12e00df13243f,0x12300d713243e,0x11f00d213233e,0x11a00cd12233e,0x10e00c512233d,0x10a00c012223d]
  | 13 => #[0xfe00b812223c,0xf200af12223b,0xf900b413223b,0xed00ab13223a,0xe800a613213a,0xe300a3142139,0xd60099142138,0xdd009f152138,0xd00095152137,0xca0092162136,0xc6008d162036,0xb80082162035,0xc00089172035,0xb2007e172034,0xba0085182034,0xac007a182033,0xa60076192032,0x910064191f31,0x9b006d1a1f31,0x8b005f1a1f30,0x9600691b1f30,0x85005b1b1f2f,0x7f00571c1f2e,0x6b00461c1f2d,0x7900521d1f2d,0x6400411d1f2c,0x5e003b1d1e2c,0x6d00481e1e2c,0x5600351e1e2b,0x4f00301f1e2a,0x2d00141f1e29,0x47002a201e29,0x1e000b201e28,0x211e27,0x221e26,0x221d26,0x231d25,0x231d24,0x241d24,0x241d23,0x251d22,0x251d21,0x261d21,0x271d20,0x271d1f,0x271c1f,0x281c1e,0x291c1d,0x291c1c,0x2a1c1c,0x2a1c1b,0x2b1c1a,0x2b1c19,0x2c1c19,0x2c1c18,0x2d1b17,0x2e1b16,0x2e1b15,0x2f1b15,0x2f1b14,0x301b14,0x301b13,0x311b12,0x321b11]
  | 14 => #[0x321b10,0x331a10,0x331a0f,0x341a0e,0x341a0d,0x351a0d,0x351a0c,0x361a0c,0x361a0b,0x371a0a,0x381a09,0x391a08,0x391908,0x391907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x380038411801,0x380038411802,0x50004f421803,0x540053421804,0x670065431805,0x6b0069431806,0x770075441806,0x7b0078441707,0x80007c441708,0x8a0086451708,0x8e008a451709,0x93008e45170a,0x9c009646170a,0xa0009a46170b,0xa5009e46170c,0xa5009d46160c,0xb200a947170d,0xb700ad47170e,0xc200b648160f,0xc700ba481610,0xd200c3491611,0xd700c7491612,0xe200d04a1613,0xe700d34a1614,0xe600d14a1514,0xeb00d34a1515,0xf500db4b1516,0xfa00de4b1517,0xff00e04b1518,0x10900e74c1519,0x10e00e94c151a,0x11300eb4c151b,0x11600e94c141c,0x12000ee4d141d,0x12500f04d141e,0x12a00f14d141f,0x12f00f24d1420,0x13400f44d1421,0x13800f64e1421,0x13d00f74e1422,0x14200f84e1423,0x14000f04e1323]
  | 15 => #[0x14500f14e1324,0x14a00f14e1325,0x14f00f24e1326,0x15500f24e1327,0x15200e84e1227,0x15a00f24e1328,0x15f00f24e1329,0x15c00e94e1229,0x16100e94e122a,0x16600e94e122b,0x16b00e94e122c,0x17000e94e122d,0x16d00e94d122d,0x16a00de4d112d,0x16f00de4d112e,0x17400de4d112f,0x17900de4d1130,0x17e00de4d1131,0x17a00de4c1131,0x17f00de4c1132,0x18000d34c1033,0x18500d34c1034,0x18200d34b1034,0x18700d34b1035,0x18400d34a1035,0x18400c84a0f36,0x18900d34a1036,0x18e00d34a1037,0x18600c8490f37,0x18b00c8490f38,0x18800c8480f38,0x18c00c8480f39,0x18900c7470f39,0x18900bc470e3a,0x18600bc460e3a,0x18b00bc460e3b,0x18800bc450e3b,0x18c00bc450e3c,0x18900bc440e3c,0x18000b0430d3c,0x18500b0430d3d,0x18200b0420d3d,0x18400af410d3e,0x17d00a3410c3e,0x18000af400d3e,0x17600a33f0c3e,0x17b00a33f0c3f,0x17700a33e0c3f,0x17400a33d0c3f,0x17000a23c0c3f,0x16800963c0b3f,0x16400963b0b3f,0x16100953a0b3f,0x15d0095390b3f,0x1590094380b3f,0x1500088380a3f,0x14c0087370a3f,0x1480087360a3f,0x13f0085350a3e,0x136007935093e,0x13b0084340a3e,0x131007834093e,0x12d007733093e,0x123007632093d]
  | 16 => #[0x11e007431093d,0x114006831083d,0x10e006831083c,0x109006630083c,0xfe00632f083b,0xf200572f073b,0xf800612e083b,0xe600542e073a,0xda00512d0739,0xd3004f2d0738,0xcd004c2c0738,0xbf00402c0638,0xb7003e2c0637,0xa800392b0636,0xa000362b0635,0x9800332b0634,0x8f002f2a0634,0x71001e2a0533,0x66001a2a0532,0x5a00162a0531,0x4c00112a0530,0x1f00022a0430,0x2a042f,0x29042e,0x2a042e,0x2a042d,0x29042d,0x29042c,0x2a042c,0x2a042b,0x2a032a,0x2a0329,0x2a0328,0x2a0327,0x2a0326,0x2a0226,0x2b0326,0x2b0325,0x2b0224,0x2b0223,0x2b0222,0x2c0222,0x2c0221,0x2c0220,0x2c011f,0x2d011f,0x2d011e,0x2d011d,0x2e011c,0x2e011b,0x2e001a,0x2f011a,0x2f0119,0x2f0018,0x300017,0x310016,0x310015,0x320014,0x320013,0x330012,0x330011,0x330010,0x340010,0x34000f]
  | 17 => #[0x35000f,0x35000e,0x35000d,0x36000d,0x36000c,0x37000b,0x38000a,0x380009,0x390008,0x390007,0x3a0007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x380038410002,0x4f004f420003,0x4f004f420004,0x610061430005,0x700070440006,0x7d007d450007,0x7d007d450008,0x890089460009,0x94009447000a,0x94009447000b,0x9e009e48000b,0x9e009e48000c,0xa800a849000d,0xa800a849000e,0xb100b14a000e,0xb100b14a000f,0xb900b94b0010,0xb900b94b0011,0xc200c24c0011,0xc200c24c0012,0xca00ca4d0013,0xd100d14e0014,0xd100d14e0015,0xd900d94f0015,0xd900d94f0016,0xe000e0500017,0xe700e7510018,0xe700e7510019,0xed00ed52001a,0xf400f453001b,0xfa00fa54001c,0xfa00fa54001d,0x100010055001e,0x100010055011f,0x106010656011f,0x1060106560020,0x10c010c570120,0x10c010c570121,0x1120112580122,0x1120112580123,0x1180118590123,0x1180118590124]
  | 18 => #[0x11d011d5a0225,0x11d011d5a0226,0x12301235b0226,0x12301235b0227,0x12801285c0228,0x12801285c0229,0x12d012d5d0229,0x12d012d5d032a,0x13201325e022b,0x13201325e032b,0x13201325e032c,0x13801385f032c,0x13801385f032d,0x13801385f032e,0x13d013d60032e,0x13d013d60032f,0x14c013d60042f,0x14d0141610430,0x14e0141610431,0x14e0146620432,0x14e0146620433,0x14e0146620434,0x16c014b630534,0x16c014b630535,0x16e0150640536,0x16e0150640537,0x1840150640637,0x1850150640638,0x1860150640639,0x188015465063a,0x187015064063a,0x198015064073a,0x19b015465073b,0x19a015064073b,0x19c015465073c,0x19b015064073c,0x1ab015064083d,0x19c015064073d,0x1ad015064083e,0x1ab014b63083e,0x1b8014b63093e,0x1b6014662093e,0x1b8014662093f,0x1c30146620a3f,0x1c10141610a3f,0x1b6014161093f,0x1bf013d600a3f,0x1bd01385f0a3f,0x1c601385f0b3f,0x1c401325e0b3f,0x1c2012d5d0b3f,0x1bf012d5d0b3e,0x1bd01285c0b3e,0x1bb01235b0b3e,0x1c301235b0c3e,0x1c0011d5a0c3e,0x1bd011d5a0c3d,0x1ba0118590c3d,0x1bf0112580d3d,0x1bb0112580d3c,0x1b2010c570c3c,0x1b9010c570d3c,0x1b60106560d3c,0x1b20106560d3b]
  | 19 => #[0x1b00100550d3b,0x1a900fa540d3a,0x1af00fa540e3a,0x1ac00f4530e3a,0x1a800f4530e39,0x1a500ed520e39,0x1a100ed520e38,0x19e00e7510e38,0x19700e0500e37,0x19700e0500f36,0x19400d94f0f36,0x18c00d14e0f35,0x18400ca4d0f34,0x18100c84c0f34,0x17400c84b0f32,0x17800d34b1032,0x17000d34a1031,0x16b00d34a1030,0x16700d3491030,0x16200d249102f,0x15e00d248102f,0x15d00dc48112e,0x15700dc48112d,0x15300db47112d,0x14e00da47112c,0x14a00d946112c,0x14500d946112b,0x13b00d745112a,0x13600d6451129,0x13400dc441229,0x12f00da441228,0x12900d9441227,0x12500d6431227,0x11f00d5431226,0x11900d3431225,0x10f00ce421224,0x11100d3421324,0x10b00d1421323,0xfe00c5411222,0x10000ca411322,0xfa00c7411321,0xf400c4411320,0xee00c0401320,0xe800bc40131f,0xe200b940131e,0xdd00b940141d,0xd000af3f141c,0xc900aa3f141b,0xc200a63f141a,0xbb00a13f1419,0xac00943e1418,0xa5008f3e1417,0x9e00893e1416,0x9f008c3e1516,0x9800863e1515,0x9000803e1514,0x8800793e1513,0x8000733e1512,0x78006c3e1511,0x6f00653e1510,0x67005d3e150f,0x4c00443d150e,0x4e00463d160e,0x55004e3e160d]
  | 20 => #[0x4b00453e160c,0x40003a3e160b,0x33002e3e160a,0x23001f3e1609,0x3e1608,0x800053e1708,0x3e1707,0x3e1606,0x3e1706,0x3e1705,0x3e1704,0x3e1703,0x3f1703,0x3f1702,0x3f1701,0x3f1d00,0x401d00,0xe000e401d01,0x190019401d02,0x230023401d03,0x230023401e03,0x2d002c401e04,0x4a0049411e05,0x510050411e06,0x580056411e07,0x5f005d411e08,0x6c0069421e08,0x72006f421e09,0x790075421e0a,0x7f007b421e0b,0x8a0085431f0b,0x90008b431f0c,0x960090431f0d,0x9d0096431f0e,0xa5009e441f0e,0xab00a3441f0f,0xb100a8441f10,0xb800af451f10,0xbe00b4451f11,0xc400b9451f12,0xd100c5461f13,0xd200c6462013,0xd800ca462014,0xe400d5472015,0xea00da472016,0xf500e3482017,0xfb00e8482018,0x10600f1492019,0x10c00f549201a,0x11600fe4a201b,0x11701004a211b,0x11d01044a211c,0x128010c4b211d,0x13201144c211e,0x13801184c211f,0x142011f4d2120,0x14b01274e2121,0x151012a4e2122,0x15601304f2222,0x15c01334f2223,0x166013a502224,0x16f0140512225,0x1750143512226,0x1780146522226]
  | 21 => #[0x17e0149522227,0x187014f532228,0x18d0152532229,0x1920158542329,0x19b015d55232a,0x1a0015f55232b,0x1a9016456232c,0x1b2016857232d,0x1b5016b58232d,0x1bb016d58232e,0x1c5017559242f,0x1ce01785a2430,0x1d6017c5b2431,0x1dc017e5b2432,0x1df017f5c2432,0x1e501815c2433,0x1e701825d2433,0x1ed01835d2434,0x1f001855e2434,0x1f2018a5e2534,0x1f7018b5e2535,0x1f801875f2435,0x1fa018c5f2535,0x202018f602536,0x20b0191612537,0x2100191612538,0x2130192622538,0x21b0194632539,0x21d019a632639,0x225019b64263a,0x227019c65263a,0x22d019d65263b,0x22f019d66263b,0x235019e66263c,0x237019e67263c,0x23901a567273c,0x23f01a567273d,0x24101a668273d,0x24401a669273d,0x24901a669273e,0x24b01a76a273e,0x24e01ae6a283e,0x25501ae6b283f,0x25a01b56c293f,0x25401b56c293e,0x25601bb6c2a3e,0x25201b46b293e,0x25401bb6b2a3e,0x24e01ba6b2a3d,0x24c01ba6a2a3d,0x24601b96a2a3c,0x24801bf6a2b3c,0x24001bd692b3b,0x23a01bc692b3a,0x23801bb682b3a,0x23201ba682b39,0x23001b9672b39,0x22a01b8672b38,0x22c01bd672c38,0x22901bc662c38,0x22401ba662c37,0x21b01b7652c36,0x21301b4642c35,0x20a01b1632c34]
  | 22 => #[0x20401af632c33,0x20201ad622c33,0x1fc01ab622c32,0x1fd01ae622d32,0x1fb01ac612d32,0x1f501aa612d31,0x1f201a8602d31,0x1ec01a5602d30,0x1ea01a35f2d30,0x1e401a15f2d2f,0x1db019c5e2d2e,0x1d201965d2d2d,0x1cc01935d2d2c,0x1c901915c2d2c,0x1c0018b5b2d2b,0x1c2018e5b2e2b,0x1bc018a5b2e2a,0x1b901885a2e2a,0x1b301845a2e29,0x1aa017e592e28,0x1a00177582e27,0x1970171572e26,0x18e016a562e25,0x1880166562e24,0x17f015f552e23,0x17b015b542e23,0x1760159542f22,0x16d0151532f21,0x167014d532f20,0x1630149522f20,0x15d0145522f1f,0x153013d512f1e,0x1490134502f1d,0x1430130502f1c,0x13901274f2f1b,0x13301224f2f1a,0x12f011e4e2f1a,0x12401154d2f19,0x12501164d3019,0x11f01114d3018,0x11401074c3017,0x10e01034c3016,0x10a00fe4b3016,0x10300f94b3015,0xf800ee4a3014,0xf200e94a3013,0xed00e4493013,0xe700df493012,0xdb00d3483011,0xd500ce483010,0xc800c247300f,0xc200bd47300e,0xbc00b746310e,0xb500b146310d,0xa700a445300c,0xa1009e45310b,0x93009044310a,0x8c008a443109,0x7c007a433108,0x760074433107,0x70006f433106,0x640062423106,0x5d005c423105,0x470046413104]
  | 23 => #[0x40003f413103,0x1b001b403102,0xf000f403101,0xf000f403201,0x403200,0x3f3200,0x3e3201,0x3e3202,0x3e3203,0x3d3204,0x3d3205,0x3c3206,0x3c3207,0x3c3208,0x3b3208,0x3b3309,0x3b330a,0x3b320b,0x3b330b,0x3a330c,0x3a330d,0x2d00293a330e,0x43003e3a330f,0x27002239330f,0x3f003a393310,0x52004c393311,0x61005a393312,0x6f0067393313,0x7b0073393314,0x7c0073383315,0x88007e383316,0x95008a383417,0x9f0093383318,0xa00095383418,0xaa009e383419,0xb500a838341a,0xbf00b138341b,0xc900ba38341c,0xd200c238341d,0xdc00ca38341e,0xe500d238341f,0xee00da383420,0xf700e2383421,0x10000ea383422,0x10600ef393422,0x10f00f8393523,0x11700fe393424,0x11800ff393524,0x1210106393525,0x129010d393526,0x13601193a3527,0x13e01203a3528,0x14701263a3529,0x14f012d3a352a,0x15301313b352a,0x15b01373b352b,0x163013d3b352c,0x16f01473c352d,0x177014d3c352e,0x17d01533d362e,0x18501593d362f,0x18c015e3d3630,0x19001623e3630,0x19801673e3631]
  | 24 => #[0x1a0016d3e3632,0x1a301703f3632,0x1ab01763f3633,0x1af0179403633,0x1b6017e403634,0x1be0183403635,0x1c10186413635,0x1cb018d423636,0x1ce0190433636,0x1d60195433637,0x1e0019c443638,0x1e2019e443738,0x1e901a3443739,0x1ec01a5453739,0x1ef01a8463739,0x1f601ac46373a,0x1f901ae47373a,0x20001b247373b,0x20301b548373b,0x20601b749373b,0x20d01bb49373c,0x21001bd4a373c,0x21701c14a373d,0x21901c34b373d,0x21c01c54c373d,0x21e01c74d373d,0x22701cd4d383e,0x22801cc4e373e,0x22a01cf4e383e,0x22c01d14f383e,0x23601d750383f,0x23801d851383f,0x23b01da52383f,0x23d01dc53383f,0x24001de54383f,0x24201df55383f,0x24401e156383f,0x24601e456393f,0x24701e357383f,0x24801e657393f,0x24401e458393e,0x24601e659393e,0x23f01e359393d,0x24201e55a393d,0x23b01e15a393c,0x23d01e35b393c,0x23601e05b393b,0x23901e25c393b,0x23201df5c393a,0x22b01db5c3939,0x22d01de5c3a39,0x22501d85c3938,0x22901dc5d3a38,0x22201d95d3a37,0x21b01d55d3a36,0x21501d25d3a35,0x20e01ce5d3a34,0x20701ca5d3a33,0x20501c85c3a33,0x20101c65d3a32,0x1fe01c45c3a32,0x1f801c05c3a31,0x1f101bc5c3a30,0x1eb01b85c3a2f]
  | 25 => #[0x1e101b15b3a2e,0x1db01ad5b3a2d,0x1d501a95b3a2c,0x1cb01a25a3a2b,0x1c5019e5a3a2a,0x1bf01995a3a29,0x1bc0198593b29,0x1b60194593b28,0x1af018e593a27,0x1b0018f593b27,0x1a60187583b26,0x1a00183583b25,0x197017b573b24,0x1900176573b23,0x18d0173563b23,0x187016e563b22,0x181016a563b21,0x17d0166553b21,0x1770161553b20,0x16d0159543b1f,0x1670154543b1e,0x161014f543b1d,0x15d014b533b1d,0x1570146533b1c,0x14d013e523b1b,0x1470139523b1a,0x13d0130513b19,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x11101094e3b14,0x10700ff4d3b13,0x10100fa4d3b12,0xfc00f44c3b12,0xf600ef4c3b11,0xf000ea4b3b11,0xea00e54b3b10,0xdf00da4a3b0f,0xd900d44a3b0e,0xcd00c9493b0d,0xc000bd483b0c,0xba00b8483b0b,0xad00ab473b0a,0xa0009e463b09,0x9a0099463c08,0x920090453c08,0x8c008a453b07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3c3c03,0x3b3c04,0x3b3c05]
  | 26 => #[0x3a3c05,0x3a3c06,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x363c0b,0x363c0c,0x353c0c,0x353c0d,0x343c0d,0x30002343c0e,0xa0007333c0f,0x11000c333c10,0x11000c323c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14,0x28001c2f3c14,0x2d00202f3c15,0x2d00202e3c15,0x3100232e3c16,0x3600262d3c17,0x3a00292c3c18,0x3e002c2c3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x510044293c1e,0x500039283c1e,0x59004b283c1f,0x1d60193373b3b,0x1d10191383b3a,0x1d50194393b3a,0x1d001913a3b39,0x1c8018c3a3b38,0x1cb018f3b3b38,0x1c301893b3b37,0x1c7018d3c3b37,0x1bf01873c3b36,0x1c2018a3d3b36,0x1ba01853d3b35,0x1be01883e3b35,0x1b601823e3b34,0x1ba01863f3b34,0x1b201803f3b33,0x1ae017e403b32,0x1a60178403b31,0x1a9017b413b31,0x1a20176413b30,0x19a0170413b2f,0x19d0173423b2f,0x196016d423b2e,0x192016b433b2d,0x18a0165433b2c,0x1860163443b2b,0x17f015d443b2a,0x1770157443b29,0x1730155453b28,0x16c014f453b27]
  | 27 => #[0x1650149453b26,0x15d0143453b25,0x1610147463b25,0x15a0141463b24,0x153013b463b23,0x152013a463a23,0x14b0135463b22,0x143012e463a21,0x13c0128463a20,0x1350122463a1f,0x12e011c463a1e,0x1270116463a1d,0x1200110463a1c,0x118010a463a1b,0x1110104463a1a,0x10a00fe463a19,0x10300f8463a18,0xfc00f1463a17,0xf500eb463a16,0xee00e5463a15,0xe700df463a14,0xe000d9463a13,0xd300cc453a12,0xcc00c6453a11,0xc500c0453a10,0xbe00ba453a0f,0xb800b3453a0e,0xb000ac443a0e,0xa900a6443a0d,0xa2009f443a0c,0x9c0099443a0b,0x8c0089433a0a,0x8c008943390a,0x850083433a09,0x7e007c433a08,0x770076433907,0x6c006a423907,0x650064423906,0x5e005d423905,0x580057423904,0x470047413904,0x400040413903,0x1c001c403902,0xf000f403901,0x403900,0x3f3900,0x3e3901,0x3e3902,0x3d3902,0x3d3903,0x3d3904,0x3c3904,0x3c3905,0x3b3906,0x3b3907,0x3a3907,0x3a3908,0x393909,0x39390a,0x38380a,0x38390b,0x37390c,0x37380d,0x36380d]
  | 28 => #[0x36380e,0x35380f,0x343810,0x343811,0x333811,0x30002333812,0x30002323812,0x90006323813,0xe000a313814,0x13000d313815,0x13000d303815,0x180011303816,0x1d00142f3817,0x1d00142e3817,0x2100172e3818,0x25001a2d3819,0x29001c2d381a,0x29001c2c381a,0x2d00212c381b,0x3500292b381c,0x2a001d2a371c,0x3e00312a381d,0x46003829381e,0x5d004e29371f,0x4b003c28371f,0x630053283720,0x520043273720,0x6a0059273721,0x5a004a263721,0x70005e263722,0x770064253723,0x7d006a243724,0x84006f233725,0x8b0075223726,0x91007a213727,0xa20089213728,0x980080203728,0xa8008f203729,0xaf00941f372a,0xbe00a11f372b,0xb500991e372b,0xc400a61e372c,0xb9009c1d362c,0xc800a81d362d,0xce00ad1c362e,0xdc00b91c362f,0xd400b21b362f,0xe200be1b3630,0xdb00b71a3630,0xe800c31a3631,0xe100bc193631,0xee00c8193632,0xfb00d2193633,0xf500cc183633,0x10100d7183634,0xfb00d1173634,0x10800dc173635,0x10e00e0163636,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x11800e7143538,0x12400f0143539]
  | 29 => #[0x11f00eb133539,0x12b00f513353a,0x13600fe13353b,0x13100f912353b,0x13d010212353c,0x13a00ff12343c,0x13700fe11353c,0x13500fb11343c,0x140010411343d,0x13b00ff10343d,0x147010810343e,0x152011110343f,0x14f010d10333f,0x14d010a10323f,0x141010110323e,0x146010611323e,0x14b010a12323e,0x140010212323d,0x145010613323d,0x13f010214323c,0x141010315313c,0x13600fb15313b,0x13b010016313b,0x140010417313b,0x13500fc17313a,0x13b010018313a,0x13000f8183139,0x13500fd193139,0x12f00f91a3138,0x12400f01a3137,0x12700f21b3037,0x12900f51b3137,0x12f00fa1c3137,0x12100ee1c3036,0x12700f31d3036,0x11c00eb1d3035,0x12100f01e3035,0x11600e71e3034,0x11c00ec1f3034,0x11100e41f3033,0x11700e9203033,0x11200e5213032,0x10700dd213031,0x10d00e2223031,0x10700df233030,0xfa00d3232f2f,0x10000d9242f2f,0xfc00d5252f2e,0xf700d2262f2d,0xf200cf272f2c,0xee00cc282f2b,0xe900c9292f2a,0xe500c62a2f29,0xda00bd2a2f28,0xdf00c12b2e28,0xd400b82b2e27,0xd000b52c2e26,0xcc00b22d2e25,0xc900b02e2e24,0xbd00a62e2e23,0xc500ae2f2e23,0xba00a42f2e22,0xb700a2302e21,0xb300a0312e20]
  | 30 => #[0xa80095312e1f,0xaf009c322d1f,0xa30092322d1e,0xa10090332d1d,0x950085332d1c,0x9f008f342d1c,0x930084342d1b,0x910083352d1a,0x840078352d19,0x830077362d18,0x76006b362d17,0x820077372d17,0x75006b372d16,0x75006c382d15,0x74006a382c15,0x67005e382c14,0x67005f392c13,0x590052392c12,0x5b00543a2c11,0x4c00463a2c10,0x3a00353a2c0f,0x50004a3b2c0f,0x40003b3b2c0e,0x2b00273b2c0d,0x4500413c2c0d,0x3400313c2c0c,0x1c00193c2c0b,0x3c2c0a,0x2a00273d2b0a,0x900073d2b09,0x3d2b08,0x3d2b07,0x3e2b07,0x3e2b06,0x3e2b05,0x3e2b04,0x3f2b03,0x3f2b02,0x3f2b01,0x3f2b00,0x3f2a00,0x402a00,0xf000f402a01,0x1a001a402a02,0x250025402a03,0x2f002f402a04,0x390038402a05,0x430042402a06,0x4c004a402a07,0x4c004a402907,0x550053402a08,0x4d004a3f2a09,0x5700543f290a,0x60005d3f290b,0x6a00663f290c,0x73006e3f290d,0x7c00773f290e,0x85007f3f290f,0x7900733e290f,0x83007c3e2910,0x8c00843e2911,0x95008c3e2912,0x94008b3e2812,0x9d00933e2813]
  | 31 => #[0xa5009b3e2814,0x9c00923d2814,0xa5009a3d2815,0xad00a13d2816,0xae00a13c2817,0xb600a83c2818,0xbf00b03c2819,0xbf00ae3b271a,0xc000b03b281a,0xc900b73b281b,0xc900b63a271c,0xd100bd3a271d,0xda00c43a271e,0xd300be39271e,0xdc00c539271f,0xe400cc392720,0xe600cd382721,0xef00d4382722,0xe800ce372722,0xf100d5372723,0xef00d3372623,0xf200d4362624,0xfb00db362625,0xf400d5352625,0xfd00dc352626,0x10600e3352627,0x10000dd342627,0x10900e4342628,0x10300de332628,0x10c00e5332629,0x10600e0322629,0x10d00e432252a,0x11500ea32252b,0x11000e531252b,0x11900ec31252c,0x11300e730252c,0x11c00ed30252d,0x11600e82f252d,0x11f00ef2f252e,0x12300f12e252f,0x11b00e92d242f,0x12600f22d2530,0x12f00f92d2531,0x12800f12c2431,0x12b00f22b2432,0x12f00f42a2433,0x13300f6292434,0x12e00f2282434,0x13700f8282435,0x13200f3272435,0x13b00fa272436,0x13900f6272336,0x13300f2262336,0x13d00f8262337,0x13800f3252337,0x14100fa252338,0x13c00f5242338,0x13700f1232338,0x14000f7232339,0x13b00f3222339,0x14500f922233a,0x13d00f121223a,0x14100f320223b,0x13c00ef1f223b]
  | 32 => #[0x14600f51f223c,0x14100f11e223c,0x13c00ed1d223c,0x13800e81d213c,0x14200ee1d213d,0x13d00ea1c213d,0x13800e61b213d,0x14200ec1b213e,0x13d00e81a213e,0x13800e419213e,0x13400df19203e,0x13900e118203f,0x13300dd17203f,0x12e00d816203f,0x12a00d3161f3f,0x12500cf151f3f,0x11f00ca141f3f,0x11900c5131f3f,0x11500c0131e3f,0x10a00b8131e3e,0x10400b3121e3e,0xf800ab121e3d,0xf300a5121d3d,0xe7009d121d3c,0xdb0094121d3b,0xd5008e121c3b,0xdc0094131c3b,0xd0008b131c3a,0xca0087141c39,0xbd007d141c38,0xc50084151c38,0xb10074151b37,0xac0070161b36,0x9c0064161b35,0xa6006d171b35,0x970061171b34,0xa10069181b34,0x91005d181b33,0x8a0056181a33,0x840053191a32,0x720044191a31,0x7e004f1a1a31,0x6b003f1a1a30,0x79004b1b1a30,0x64003b1b1a2f,0x5e00361c1a2e,0x55002e1c192e,0x3700181c192d,0x4e00291d192d,0x2c00101d192c,0x4600241e192c,0x1e00081e192b,0x1f192a,0x1f1929,0x201929,0x201928,0x201828,0x211827,0x221826,0x231825,0x231824,0x241824,0x241823,0x251822]
  | 33 => #[0x251721,0x261721,0x271720,0x27171f,0x28171e,0x29171d,0x29161c,0x2a171c,0x2a171b,0x2b161a,0x2b1619,0x2c1619,0x2c1618,0x2d1617,0x2e1616,0x2e1615,0x2f1515,0x2f1514,0x301514,0x301513,0x311512,0x321511,0x321510,0x331510,0x33150f,0x34150e,0x34150d,0x35140d,0x35140c,0x36140c,0x36140b,0x37140a,0x381409,0x391408,0x391407,0x3a1406,0x3b1405,0x3b1305,0x3c1304,0x3c1303,0x3d1303,0x3d1302,0x3e1301,0x3f1300,0x3f1200,0x401300,0xd000d401201,0x380038411201,0x380038411202,0x4f004f421203,0x530052421204,0x650064431205,0x6a0067431206,0x750073441206,0x790076441107,0x7d0079441108,0x870083451108,0x8c0086451109,0x90008945110a,0x99009246110a,0x9d009546110b,0xa2009846110c,0xae00a347110d,0xb300a647110e]
  | 34 => #[0xbe00af48110f,0xbd00ad48100f,0xc200af481010,0xcd00b7491011,0xd100ba491012,0xdc00c04a1013,0xe000c24a1014,0xdf00bd4a0f14,0xe500c44a1015,0xef00c94b1016,0xee00c34b0f16,0xf200c34b0f17,0xf700c44b0f18,0x10000c64c0f19,0x10500c74c0f1a,0x10900c74c0f1b,0x10c00c24c0e1c,0x11500ca4d0e1d,0x11a00ca4d0e1e,0x11e00ca4d0e1f,0x12300ca4d0e20,0x12700ca4d0e21,0x12c00d14e0e21,0x13000d14e0e22,0x13500d14e0e23,0x13200d14e0d23,0x13600d14e0d24,0x13b00d14e0d25,0x13f00d14e0d26,0x14400d14e0d27,0x14000d14e0c27,0x14800d14e0d28,0x14d00d14e0d29,0x14900d14e0c29,0x14d00d14e0c2a,0x15200d14e0c2b,0x15600d14e0c2c,0x15a00d14e0c2d,0x15700ca4d0c2d,0x15200ca4d0b2d,0x15700ca4d0b2e,0x15b00ca4d0b2f,0x15f00ca4d0b30,0x16300ca4d0b31,0x16000c24c0b31,0x16400c24c0b32,0x16200c24c0a33,0x16600c24c0a34,0x16300b94b0a34,0x16700b94b0a35,0x16400b14a0a35,0x16100b14a0936,0x16800b14a0a36,0x16c00b14a0a37,0x16100a8490937,0x16500a8490938,0x162009e480938,0x166009e480939,0x1630094470939,0x15e009447083a,0x15a008946083a,0x15e008946083b,0x15b007d45083b,0x154007d45073c]
  | 35 => #[0x15f007d45083c,0x15c007144083c,0x151007044073c,0x14e006343073c,0x151006343073d,0x14e006342073d,0x14f006341073e,0x142005641063e,0x13e005640063e,0x13b00563f063e,0x13e00563f063f,0x13b00563e063f,0x13700563d063f,0x13300563c063f,0x12400483c053f,0x12000483b053f,0x11c00483a053f,0x105003939043f,0x101003938043f,0xfd003937043f,0xf8003836043f,0xf0003835043e,0xd9002a35033e,0xd4002934033e,0xcf002833033e,0xc5002732033d,0xa5001932023d,0x9f001831023d,0x9a001731023c,0x93001630023c,0x8700142f023b,0x4b00052f013b,0x3c00032e013b,0x3300022e013a,0x2d0139,0x2d0039,0x2d0138,0x2c0038,0x2c0037,0x2b0036,0x2b0035,0x2b0034,0x2a0034,0x2a0033,0x2a0032,0x2a0031,0x2a0030,0x2a002f,0x29002e,0x2a002e,0x2a002d,0x29002d,0x29002c,0x2a002c,0x2a002b,0x2a002a,0x2a0029,0x2a0028,0x2a0027,0x2a0026,0x2b0026,0x2b0025,0x2b0024,0x2b0023]
  | 36 => #[0x2b0022,0x2c0022,0x2c0021,0x2c0020,0x2c001f,0x2d001f,0x2d001e,0x2d001d,0x2e001c,0x2e001b,0x2f001a,0x2f0019,0x38010a,0x380109,0x390108,0x390107,0x3a0107,0x3a0106,0x3b0105,0x3c0104,0x3c0103,0x3d0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420304,0x610061430305,0x700070440306,0x7d007d450307,0x7e007d450308,0x8a0089460309,0x8c0089460409,0x97009447040a,0x9a009447040b,0xa2009e48040b,0xa4009e48040c,0xae00a849040d,0xb100a849040e,0xb800b14a040e,0xbb00b14a040f,0xc400b94b0410,0xc600b94b0411,0xcf00c24c0511,0xd200c24c0512,0xdb00ca4d0513,0xe300d14e0514,0xe600d14e0515,0xeb00d94f0515,0xee00d94f0516,0xf100d94f0616,0xf900e0500617,0x10100e7510618,0x10400e7510619,0x10c00ed52061a,0x11300f453061b,0x11a00fa54061c,0x11d00fa54061d,0x124010055061e]
  | 37 => #[0x129010055071e,0x12c010055071f,0x130010656071f,0x1330106560720,0x137010c570720,0x13a010c570721,0x1400112580722,0x1430112580723,0x14c0118590823,0x14f0118590824,0x14a0118590724,0x155011d5a0825,0x158011d5a0826,0x15c01235b0826,0x15f01235b0827,0x16501285c0828,0x16801285c0829,0x171012d5d0929,0x174012d5d092a,0x17a01325e092b,0x17d01325e092c,0x18001385f092c,0x18301385f092d,0x18c01385f0a2e,0x18e013d600a2e,0x18b013d60092f,0x192013d600a2f,0x1970141610a30,0x19a0141610a31,0x1a00146620a32,0x1a60146620b32,0x1a90146620b33,0x1ad0146620b34,0x1af014b630b34,0x1b2014b630b35,0x1b80150640b36,0x1bb0150640b37,0x1c10150640c37,0x1c40150640c38,0x1c70150640c39,0x1d30154650d3a,0x1ca0150640c3a,0x1d10150640d3a,0x1d70154650d3b,0x1d40150640d3b,0x1da0154650d3c,0x1d80150640d3c,0x1de0150640e3c,0x1e10150640e3d,0x1e50150640e3e,0x1e2014b630e3e,0x1e9014b630f3e,0x1e60146620f3e,0x1ea0146620f3f,0x1f0014662103f,0x1ee014161103f,0x1e80141610f3f,0x1eb013d60103f,0x1e901385f103f,0x1ef01385f113f,0x1ec01325e113f,0x1ea012d5d113f,0x1e6012d5d113e,0x1e401285c113e]
  | 38 => #[0x1e101235b113e,0x1e601235b123e,0x1e4011d5a123e,0x1df011d5a123d,0x1dd011859123d,0x1df011258133d,0x1da011258133c,0x1d3010c57123c,0x1d8010c57133c,0x1d5010656133c,0x1d0010656133b,0x1ce010055133b,0x1c600fa54133a,0x1ca00ff54143a,0x1c800ff53143a,0x1c300ff531439,0x1c000ff521439,0x1bb00ff521438,0x1b800ff511438,0x1b000ff501437,0x1ae0109501536,0x1ab01094f1536,0x1a301084e1535,0x19b01084d1534,0x19701074c1534,0x19201074c1533,0x18901064b1532,0x18c010e4b1632,0x183010c4a1631,0x17e010c4a1630,0x17a010a491630,0x175010949162f,0x171010848162f,0x16c010748162e,0x16e010e48172e,0x168010c48172d,0x162010347162d,0x165010a47172d,0x15f010847172c,0x15b010646172c,0x155010446172b,0x14b010045172a,0x14500fe451729,0x1440100441829,0x13e00fd441828,0x13700fa441827,0x13300f7431827,0x12d00f4431826,0x12700f1431825,0x11c00ea421824,0x11600e6421823,0x10a00df411822,0x10c00e2411922,0x10600de411921,0xff00da411920,0xfa00d5401920,0xf300d140191f,0xed00cc40191e,0xe600c840191d,0xd900bd3f191c,0xd200b83f191b,0xd300ba3f1a1b,0xcc00b53f1a1a,0xc500af3f1a19]
  | 39 => #[0xb600a23e1a18,0xae009c3e1a17,0xa600963e1a16,0x9f008f3e1a15,0x9700893e1a14,0x8f00823e1a13,0x9000843e1b13,0x88007d3e1b12,0x7f00753e1b11,0x76006e3e1b10,0x6e00663e1b0f,0x54004d3d1b0e,0x5a00543e1b0d,0x50004b3e1b0c,0x4500403e1b0b,0x4600413e1c0b,0x3900363e1c0a,0x2b00283e1c09,0x1500133e1c08,0x3e1c07,0x3e1c06,0x3e1c05,0x3e1c04,0x3e1c03,0x3f1d03,0x3f1d02,0x3f1d01,0x3d003d411803,0x430042411804,0x640062421907,0x81007c43190a,0x90008b44190b,0x96008f44190c,0x9b009444190d,0xa900a145190e,0xaa00a1451a0e,0xaf00a6451a0f,0xbc00b2461a10,0xc200b6461a11,0xc700ba461a12,0xce00c0471a12,0xd300c5471a13,0xdf00ce481a14,0xe400d2481a15,0xef00db491a16,0xf000dd491b16,0xf600e1491b17,0x10000ea4a1b18,0x10600ed4a1b19,0x10b00f24b1b19,0x11000f54b1b1a,0x11a00fd4c1b1b,0x12001004c1b1c,0x12a01074d1b1d,0x130010d4d1c1e,0x13501114e1c1e,0x13a01144e1c1f,0x144011a4f1c20,0x14d0120501c21,0x1520123501c22,0x1560126511c22,0x15c0128511c23,0x165012d521c24,0x1660131521d24]
  | 40 => #[0x16f0136531d25,0x1750138531d26,0x178013b541d26,0x17e013c541d27,0x181013f551d27,0x1860141551d28,0x18f0144561d29,0x1980148571d2a,0x19d0149571d2b,0x1a20150581e2b,0x1a70151581e2c,0x1aa0153591e2c,0x1b00154591e2d,0x1b301555a1e2d,0x1b801565a1e2e,0x1bb01585b1e2e,0x1c101585b1e2f,0x1c9015a5c1e30,0x1ce01625d1f30,0x1d301625d1f31,0x1db01645e1f32,0x1e301655f1f33,0x1eb0166601f34,0x1f30167611f35,0x1f5016e612035,0x1fd016f622036,0x2050170632037,0x20b0170632038,0x20d0170642038,0x2150170652039,0x2170178652139,0x21f017966213a,0x226017967213b,0x229017968213b,0x22e017968213c,0x233018169223c,0x23a01816a223d,0x24001816a223e,0x24201816b223e,0x24401896b233e,0x24c018a6c233f,0x24101986a253d,0x23c019f69263c,0x234019e68263b,0x22e019e68263a,0x22e01a467273a,0x22601a2662739,0x21e01a1652738,0x21801a0652737,0x216019f642737,0x21201a3642836,0x208019c632735,0x20a01a1632835,0x207019f622835,0x201019e622834,0x1f9019b612833,0x1f10198602832,0x1e801945f2831,0x1e101945e2930,0x1d801905d292f,0x1d3018d5d292e,0x1d0018b5c292e,0x1ca01895c292d,0x1c701865b292d]
  | 41 => #[0x1c101845b292c,0x1be01815a292c,0x1b8017e5a292b,0x1b1017c592a2a,0x1a70173582929,0x1a80176582a29,0x19f0170572a28,0x1960169562a27,0x1900166562a26,0x18c0163552a26,0x187015f552a25,0x17d0158542a24,0x1740151532a23,0x16f014f532b22,0x16b014c522b22,0x1650148522b21,0x15c0140512b20,0x1520138502b1f,0x14801304f2b1e,0x142012c4f2b1d,0x13801234e2b1c,0x132011f4e2b1b,0x12e011a4d2b1b,0x12801164d2b1a,0x11d010d4c2b19,0x11e010e4c2c19,0x11301044b2c18,0x10d00ff4b2c17,0x10200f64a2c16,0xfc00f14a2c15,0xf700eb492c15,0xf100e6492c14,0xe500dc482c13,0xdf00d6482c12,0xd300cb472c11,0xcd00c6472c10,0xc000ba462c0f,0xb300ae452d0e,0xad00a8452d0d,0x980094442d0b,0x82007f432d09,0x690068422d07,0x4d004c412d05,0x3f2e01,0x3e2e04,0x3d2f06,0x3c2f09,0x3c2f0a,0x20001d3c2f0b,0xb00083b2f0c,0x2f002b3b2f0d,0x43003e3b2f0e,0x52004d3b2f0f,0x60005a3b2f10,0x61005b3b3010,0x6c00653a3012,0x7900713a3013,0x84007c3a3014,0x8f00863a3015,0x9a008f3a3016,0xa400993a3017,0xae00a23a3018,0xb700aa3a3019,0xc100b33a301a]
  | 42 => #[0xca00bb3a301b,0xd400c43a311c,0xdc00cb3a301d,0xe400d23b311d,0xec00da3b311e,0xf500e13b311f,0xfd00e83b3120,0x10500ef3b3121,0x10e00f63b3122,0x11600fd3b3123,0x11b01023c3123,0x12301093c3124,0x12b010f3c3125,0x13301153c3126,0x138011a3d3126,0x139011c3d3226,0x14101223d3227,0x14901283d3228,0x15501323e3229,0x15d01383e322a,0x164013e3e322b,0x16901423f322b,0x17001473f322c,0x178014d3f322d,0x17c015140322d,0x183015640322e,0x187015941322e,0x190016141332f,0x1970166413330,0x1960164413230,0x19a0169423330,0x1a2016e423331,0x1ac0176433332,0x1b4017a433333,0x1b7017d443333,0x1be0182443334,0x1c80189453335,0x1cb018c463335,0x1d30190463336,0x1d60192473336,0x1de0199473437,0x1e1019c483437,0x1e7019d483338,0x1e801a0483438,0x1eb01a2493438,0x1f201a6493439,0x1f501a94a3439,0x1ff01af4b343a,0x20901b44c343b,0x20b01b64d343b,0x21501bc4e343c,0x21901c14f353c,0x22001c44f353d,0x22101c350343d,0x22301c650353d,0x22501c851353d,0x22f01cd52353e,0x23101cf53353e,0x23401d154353e,0x23a01d454353f,0x23d01d555353f,0x23f01d756353f,0x24201d957353f,0x24601de58363f]
  | 43 => #[0x24801df59363f,0x24a01e15a363f,0x24d01e25b363f,0x24801e15c363e,0x24b01e35d363e,0x24c01e65d373e,0x24601e35d373d,0x24801e55e373d,0x24101e25e373c,0x24401e45f373c,0x23d01e15f373b,0x23601de5f373a,0x23001db5f3739,0x22901d85f3738,0x22b01db5f3838,0x22d01dd603838,0x22301d55f3737,0x22401d85f3837,0x21e01d45f3836,0x21701d15f3835,0x21101ce5f3834,0x20a01ca5f3833,0x20401c65f3832,0x20101c45e3832,0x1fb01c15e3831,0x1f401bd5e3830,0x1ee01b95e382f,0x1eb01b75d382f,0x1e501b35d382e,0x1df01af5d382d,0x1e001b15d392d,0x1d601aa5c392c,0x1cf01a45c382b,0x1d001a65c392b,0x1c7019f5b392a,0x1c1019b5b3929,0x1b701945a3928,0x1b1018f5a3927,0x1ab018b5a3926,0x1a80188593926,0x1a20183593925,0x198017c583924,0x1920177583923,0x189016f573922,0x183016b573921,0x1790163563920,0x16f015b55391f,0x169015655391e,0x150014053391b,0x136012a513a18,0x12c0121503a17,0x126011c503a16,0x11c01124f3a15,0x1c0014313b13,0x3000222e3b17,0x3400252d3b18,0x3800282d3b19,0x3c002a2c3b1a,0x40002d2b3b1b,0x4300332b3b1c,0x47003a2a3b1d,0x6000522a3b1e,0x660058293b1f,0x7c006c293c20]
  | 44 => #[0x810071283c21,0x7f006f283b21,0x90007f283b22,0x920081283c22,0x980085273c23,0xa50091273b24,0xa70093273c24,0xac0098263c25,0xbb00a5263c26,0xc800b1263c27,0xc000a9253c27,0xcd00b5253c28,0xda00c0253c29,0xdf00c5243c2a,0xec00cf243c2b,0xf800da243c2c,0x10300e4243c2d,0x10800e8233c2e,0x11400f1233c2f,0x11f00fb233c30,0x12a0104233c31,0x134010d233c32,0x13f0115233c33,0x149011e233c34,0x1530126233c35,0x15d012e233c36,0x1670136233c37,0x16c013a243c37,0x1750142243c38,0x17f0149243c39,0x18d0154253c3a,0x196015b253c3b,0x19a015f263c3b,0x1a30166263c3c,0x1a70169273c3c,0x1b00170273c3d,0x1b40173283c3d,0x1c1017d293c3e,0x1c401802a3c3e,0x1c801832b3c3e,0x1de01952f3c3f,0x1e20198303c3f,0x1e5019b313c3f,0x1e8019d323c3f,0x1ec01a0333c3f,0x1e7019e343c3e,0x1ea01a0353c3e,0x1ed01a3363c3e,0x1e801a1373c3d,0x1eb01a3383c3d,0x1ef01a6393c3d,0x1e601a1393c3c,0x1ea01a43a3c3c,0x1ed01a73b3c3c,0x1e501a13b3c3b,0x1e801a43c3c3b,0x1e0019f3c3c3a,0x1e301a23d3c3a,0x1e701a53e3c3a,0x1df019f3e3c39,0x1e201a23f3c39,0x1da019d3f3c38,0x1de01a0403c38,0x1d6019b403c37]
  | 45 => #[0x1d10198413c36,0x1cc0196423c35,0x1c50190423c34,0x1c80193433c34,0x1c0018e433c33,0x1c30190443c33,0x1bc018b443c32,0x1b40186443c31,0x1b70189453c31,0x1b00183453c30,0x1a8017e453c2f,0x1ac0181463c2f,0x1a4017b463c2e,0x19d0176463c2d,0x1990173473c2c,0x191016e473c2b,0x18a0168473c2a,0x1860166483c29,0x17f0160483c28,0x178015b483c27,0x1710155483c26,0x16a014f483c25,0x166014d493c24,0x15f0148493c23,0x1580142493c22,0x151013c493c21,0x14a0136493c20,0x1430131493c1f,0x13b012a493b1e,0x13c012b493c1e,0x1350125493c1d,0x12e011e493b1c,0x1230115483c1b,0x11c010f483c1a,0x11b010e483b1a,0x1150108483b19,0x10e0102483b18,0x10700fc483b17,0x10000f6483b16,0xf900f0483b15,0xf400eb473b15,0xed00e5473b14,0xe700df473b13,0xe000d9473b12,0xd300cd463b11,0xcc00c7463b10,0xc600c1463b0f,0xbf00bb463b0e,0xb100ad453b0d,0xab00a7453b0c,0xa400a1453b0b,0x950093443b0a,0x8f008d443b09,0x710070433b06,0x3a003a413b02,0x3b3a05,0x3a3b07,0x393a08,0x373a0b,0x353a0e,0x343a0f,0x16000f313a13,0x1b0013303a14,0x25001a2f3a16]
  | 46 => #[0x2a001d2d3a17,0x2e00202d3a18,0x3200232c3a19,0x3600262b3a1a,0x3a00282b3a1b,0x3d002b293a1c,0x41002d293a1d,0x440030283a1e,0x530045283a1f,0x41002d27391f,0x4a003a263a20,0x4e003f253921,0x670056253922,0x6f005c243923,0x760063233924,0x7d0069223925,0x15c011b11363f,0x161012012363f,0x15b011b13363e,0x158011813353e,0x15d011d14353e,0x157011915353d,0x15b011d16353d,0x150011516353c,0x155011917353c,0x15a011d18353c,0x14f011518353b,0x154011919353b,0x152011619343b,0x14e01161a353a,0x14c01131a343a,0x146010f1b3439,0x14b01131c3439,0x140010b1c3438,0x14501101d3438,0x13b01071d3437,0x140010c1e3437,0x14501111f3437,0x13a01091f3436,0x13f010d203436,0x1350105203435,0x13a010a213435,0x12e00ff213334,0x1350106223434,0x12e0100233333,0x12900fd243332,0x11e00f4243331,0x12400fa253331,0x11f00f6263330,0x11400ee26332f,0x11a00f327332f,0x11f00f828332f,0x11500f028332e,0x11100ed29332d,0x10c00ea2a332c,0x10a00e82a322c,0x10800e72b332b,0x10200e22c322a,0xf700d92c3229,0xfe00df2d3229,0xf300d62d3228,0xfa00dc2e3228,0xef00d42e3227,0xec00d12f3226]
  | 47 => #[0xe100c82f3225,0xe800cf303225,0xde00c6303224,0xe400cc313224,0xda00c3313223,0xd700c1323222,0xcc00b8323221,0xd200bd333121,0xc800b4333120,0xcf00bc343120,0xc500b234311f,0xc200b135311e,0xb800a835311d,0xad009e35311c,0xb600a636311c,0xab009d36311b,0xa9009b37311a,0x9e0092373119,0x9d0091383118,0x920087383117,0x9b0091393117,0x910087393116,0x84007b393015,0x7900723b3012,0x6e00673b3011,0x6f00693c3010,0x64005e3c300f,0x5700523c300e,0x5b00573d300d,0x4e004b3d300c,0x40003d3d300b,0x2f002c3d300a,0x3900373e2f09,0x2800273e2f08,0x1600153f2f05,0x3f2f04,0x3f2e02,0x3f2e03,0x3f2e04,0x1600153f2e05,0x2900283f2e06,0x3700353f2e07,0x4300413f2e08,0x4600443e2e0a,0x4600433e2d0a,0x52004f3e2d0b,0x5d005a3e2d0c,0x6800643e2d0d,0x72006d3e2d0e,0x6400603d2d0e,0x6f006a3d2d0f,0x7a00743d2d10,0x84007d3d2d11,0x83007b3c2d12,0x8d00843c2d13,0x97008d3c2d14,0x96008b3b2c15,0x9f00943b2c16,0xa9009d3b2c17,0xa000943a2c17,0xaa009d3a2c18,0xb300a53a2c19,0xab009d392c19,0xb400a6392c1a]
  | 48 => #[0xb600a6382c1b,0xc000af382c1c,0xc900b7382c1d,0xcb00b8372c1e,0xd300be372b1f,0xcc00b7362b1f,0xd500c0362b20,0xd800c1352b21,0xe100c9352b22,0xda00c2342b22,0xe400ca342b23,0xe700cc332b24,0xf000d4332b25,0xea00ce322b25,0xf300d5322b26,0xf700d7312b27,0xfe00dd312a28,0xf800d7302a28,0x10200df302a29,0xfc00d92f2a29,0x10500e12f2a2a,0x10900e32e2a2b,0x10c00e52d2a2c,0x11000e72c2a2d,0x11800ec2c292e,0x11400e92b2a2e,0x11e00f12b2a2f,0x11600e92a292f,0x11a00eb292930,0x12400f2292931,0x11e00ed282931,0x12800f5282932,0x12300f0272932,0x12c00f7272933,0x12700f2262933,0x12b00f5252934,0x12900f1252834,0x12d00f4242835,0x12800ef232835,0x13200f6232836,0x12d00f2222836,0x13700f9222837,0x13200f4212837,0x13b00fc212838,0x13600f7202838,0x13800f61f2739,0x13b00fa1f2839,0x13600f51e2839,0x13d00f91e273a,0x13800f41d273a,0x13d00f71c273b,0x13800f21b273b,0x14200fa1b273c,0x13d00f51a273c,0x13500ed19263c,0x13f00f419263d,0x13a00ef18263d,0x13f00f217263e,0x13a00ee16263e,0x13200e515253e,0x13700e814253f,0x13200e313253f,0x12d00df12253f,0x12900da12243f]
  | 49 => #[0x12300d511243f,0x11800cd11243e,0x10e00c310233e,0x10200bb10233d,0x10800c011233d,0x10400bb11223d,0xf800b211223c,0x311b13,0x321b12,0x331b10,0x341a0f,0x371a0b,0x381a0a,0x3a1907,0x590058421805,0x70006d431707,0x850081441709,0x98009245170b,0xaa00a246170d,0xaf00a646170e,0xbb00b047160f,0xc000b4471610,0xc500b7471611,0xcc00bd481611,0xd100c1481612,0xd600c4481613,0xe100cd491614,0xe000cb491514,0xe500ce491515,0xea00d1491516,0xef00d4491517,0xfa00dc4a1518,0xff00df4a1519,0x10400e14a151a,0x10900e44a151b,0x11200e64b141c,0x11700e84b141d,0x11c00ea4b141e,0x12100eb4b141f,0x12600ed4b1420,0x12c00ef4b1421,0x13100f04b1422,0x13600f14b1423,0x13400eb4b1323,0x13900ec4b1324,0x13e00ed4b1325,0x14400ed4b1326,0x14900ee4b1327,0x14600e64b1227,0x14e00ef4b1328,0x15300ef4b1329,0x15100e74b1229,0x15600e74b122a,0x15b00e74b122b,0x15700e64a122b,0x15d00e74a122c,0x16200e74a122d,0x15f00dd4a112d,0x16400dd4a112e,0x16900dd4a112f,0x16500dd49112f,0x16b00dd491130,0x17000dd491131,0x17200dd481132]
  | 50 => #[0x17300d2481033,0x17500d2471034,0x17a00d2471035,0x17600d2461035,0x17700c7460f36,0x17c00d2461036,0x17d00d2451037,0x17900c7450f37,0x17e00c7450f38,0x17b00c7440f38,0x17c00c6430f39,0x17900bb420e3a,0x17600bb410e3a,0x17b00bb410e3b,0x17700ba400e3b,0x17d00bb400e3c,0x17900ba3f0e3c,0x16f00ae3e0d3c,0x17400ae3e0d3d,0x17000ae3d0d3d,0x17200ae3c0d3e,0x16700a13b0c3e,0x16e00ad3b0d3e,0x16a00ac3a0d3e,0x16300a13a0c3e,0x16500a1390c3f,0x16100a0380c3f,0x15d009f370c3f,0x1550093370b3f,0x1510093360b3f,0x14d0092350b3f,0x1490091340b3f,0x1450090330b3f,0x13c0084330a3f,0x1370083320a3f,0x1330082310a3f,0x12f0080300a3f,0x129007f300a3e,0x11f007430093e,0x124007e2f0a3e,0x11a00722f093e,0x11500712e093e,0x10f00702e093d,0x10a006e2d093d,0x105006c2c093d,0xfa00602c083d,0xee005c2b083c,0xe100582a083b,0xd4004c2a073b,0xdb005629083b,0xc6004729073a,0xbf0045290739,0xb70042280739,0xaf003f280738,0x9f0033280638,0x970030280637,0x8d002b270637,0x830028270636,0x790024270635,0x6d001f270634,0x2a0005260533,0x260532,0x260531,0x260530]
  | 51 => #[0x260430,0x26042f,0x26042e,0x26042d,0x27042d,0x27042c,0x27042b,0x27032a,0x270329,0x270328,0x280328,0x280327,0x280326,0x280226,0x280325,0x290224,0x290223,0x290222,0x2a0222,0x2a0221,0x2a0220,0x2b011f,0x2b011e,0x2c011d,0x2c011c,0x2d011b,0x2d001a,0x2d011a,0x2e0119,0x2e0018,0x2f0017,0x300016,0x300015,0x310014,0x310013,0x320012,0x320011,0x34000e,0x36000b,0x37000a,0x380008,0x3a0005,0x700070440005,0xb900b94b000f,0xca00ca4d0012,0xd100d14e0013,0xe000e0500016,0x1060106560120,0x10c010c570122,0x1180118590225,0x12301235b0228,0x12801285c032a,0x12d012d5d022b,0x12d012d5d032b,0x12d012d5d032c,0x13201325e032d,0x13201325e032e,0x13801385f032f,0x14b01385f042f,0x14b01385f0430,0x14c013d600430,0x14d013d600431,0x14d013d600432,0x14e0141610432]
  | 52 => #[0x14e0141610433,0x14e0141610434,0x1690141610534,0x16a0141610535,0x16b0146620535,0x16c0146620536,0x16c0146620537,0x1810146620637,0x1820146620638,0x1830146620639,0x184014662063a,0x195014662073a,0x196014662073b,0x198014662073c,0x196014161073c,0x1a6014161083d,0x198014161073d,0x1a8014161083e,0x1a6013d60083e,0x1b2013d60093e,0x1b001385f093e,0x1b201385f093f,0x1b001325e093f,0x1bb01325e0a3f,0x1ae012d5d093f,0x1b9012d5d0a3f,0x1b701285c0a3f,0x1b501235b0a3f,0x1be01235b0b3f,0x1bc011d5a0b3f,0x1b90118590b3f,0x1b60118590b3e,0x1b40112580b3e,0x1b1010c570b3e,0x1b9010c570c3e,0x1b70106560c3e,0x1b30106560c3d,0x1b10100550c3d,0x1ae00fa540c3d,0x1b500fa540d3d,0x1ae00f4530d3c,0x1a800f4530c3c,0x1ac00ed520d3c,0x1a800ed520d3b,0x1a500e7510d3b,0x1a200e0500d3b,0x19e00e0500d3a,0x1a400e0500e3a,0x1a100d94f0e3a,0x19c00d94f0e39,0x19900d14e0e39,0x19200ca4d0e38,0x18f00c24c0e38,0x18a00c24c0e37,0x18700c84b0f36,0x17f00c84a0f35,0x17700c8490f34,0x17400c7480f34,0x16600c7470f32,0x16a00d2471032,0x16100d1461031,0x15c00d1461030,0x15800d0451030,0x15300d045102f]
  | 53 => #[0x14d00d844112e,0x14800d744112d,0x14400d643112d,0x13e00d543112c,0x13a00d342112c,0x13400d242112b,0x12f00d142112a,0x12400cd411129,0x12700d4411229,0x12200d3411228,0x11700ce401227,0x11100cc401226,0x10500c53f1225,0xff00c33f1224,0x10200c83f1324,0xfb00c53f1323,0xf200bd3f1222,0xef00bd3e1322,0xe800b93e1321,0xe100b53e1320,0xdb00b13e131f,0xcd00a73d131e,0xc800a63d141d,0xc100a13d141c,0xba009c3d141b,0xb200973d141a,0xa200893c1419,0x9a00833c1418,0x92007d3c1417,0x8a00763c1416,0x8b00793c1516,0x8300723c1515,0x7a006a3c1514,0x7000623c1513,0x67005a3c1512,0x5c00513c1511,0x5100473c1510,0x44003b3c150f,0x36002e3c150e,0x3800303c160e,0x25001f3c160d,0x3c160c,0x3c160b,0x21001d3d160b,0x3d160a,0x3d1609,0x3d1608,0x3d1708,0x3d1707,0x3d1606,0x3d1706,0x3e1702,0x3e003d411e03,0x440043411e04,0x660064421e07,0x83007f431e0a,0x890085431e0b,0x93008e441f0b,0x990093441f0c,0x9f0099441f0d,0xad00a5451f0e,0xb200aa451f0f,0xbf00b6461f10,0xc500bb461f11]
  | 54 => #[0xcb00c0461f12,0xd100c6471f12,0xd700cb471f13,0xd800cc472013,0xe300d6482014,0xe900da482015,0xf400e4492016,0xfa00e8492017,0x10500f24a2018,0x10b00f64a2019,0x11000fa4b2019,0x11500fe4b201a,0x12001074c201b,0x12101084c211b,0x126010c4c211c,0x13001144d211d,0x13601184d211e,0x13a011c4e211e,0x14001204e211f,0x14a01274f2120,0x153012e502121,0x1590131502122,0x15e0137512222,0x164013a512223,0x16d0140522224,0x1760146532225,0x17c0149532226,0x17f014c542226,0x185014f542227,0x1880152552227,0x18e0154552228,0x1970159562229,0x198015d562329,0x1a1016257232a,0x1a7016457232b,0x1aa016658232b,0x1b0016858232c,0x1b3016b59232c,0x1b8016d59232d,0x1bb016f5a232d,0x1c101705a232e,0x1c401725b232e,0x1cb01785b242f,0x1d4017c5c2430,0x1d6017e5d2430,0x1dc017f5d2431,0x1e501825e2432,0x1ed01855f2433,0x1f50187602434,0x1f7018c602534,0x1ff018f612535,0x1fd0189612435,0x2070191622536,0x2100192632537,0x2150193632538,0x2180194642538,0x2200195652539,0x222019b652639,0x22a019d66263a,0x232019e67263b,0x23a019f68263c,0x23e01a669273c,0x24601a76a273d,0x24e01a76b273e]
  | 55 => #[0x25001ae6b283e,0x25801af6c283f,0x24601be692b3c,0x23e01bc682b3b,0x23601ba672b3a,0x22e01b8662b39,0x22801b7662b38,0x22701ba652c38,0x22101b9652c37,0x21f01b8642c37,0x21901b6642c36,0x21001b3632c35,0x20e01b1622c35,0x20801af622c34,0x1ff01ab612c33,0x1f701a7602c32,0x1f801ab602d32,0x1ef01a65f2d31,0x1e701a15e2d30,0x1de019c5d2d2f,0x1d801995d2d2e,0x1d501975c2d2e,0x1cf01945c2d2d,0x1cc01925b2d2d,0x1c6018f5b2d2c,0x1c3018c5a2d2c,0x1bd01895a2d2b,0x1bf018b5a2e2b,0x1b60185592e2a,0x1ac017f582e29,0x1a30178572e28,0x19a0172562e27,0x194016e562e26,0x191016b552e26,0x18b0167552e25,0x1810160542e24,0x1780158532e23,0x1730155532f22,0x16f0152522f22,0x169014e522f21,0x15f0146512f20,0x155013d502f1f,0x14b01354f2f1e,0x14501304f2f1d,0x13b01284e2f1c,0x13501234e2f1b,0x131011f4d2f1b,0x12b011a4d2f1a,0x12001114c2f19,0x12101124c3019,0x11601084b3018,0x11001034b3017,0x10400f94a3016,0xfe00f44a3015,0xf900ee493015,0xf300e9493014,0xe700de483013,0xe100d9483012,0xd500cd473011,0xce00c8473010,0xc200bc46300f,0xbb00b646300e,0xb500b045310e,0xae00aa45310d]
  | 56 => #[0x99009644310b,0x830081433109,0x6a0069423107,0x4e004d413105,0x3f3201,0x3e3204,0x3d3206,0x3d3207,0x3c3309,0x3c330a,0x2400213c320b,0x2500233c330b,0x1700143b330c,0x3400303b330d,0x4700423b330e,0x5600513b330f,0x64005e3b3310,0x62005c3a3311,0x6f00683a3312,0x7b00743a3313,0x87007f3a3314,0x9200893a3315,0x9c00933a3316,0xa8009d3a3417,0xb100a53a3318,0xb100a63a3418,0xbb00af3a3419,0xc500b73a341a,0xce00c03a341b,0xd700c83a341c,0xe000d03a341d,0xe700d63b341d,0xef00de3b341e,0xf800e53b341f,0x10000ec3b3420,0x10900f33b3421,0x11100fa3b3422,0x11a01033b3523,0x12001083c3523,0x127010d3c3424,0x128010f3c3524,0x13001153c3525,0x138011c3c3526,0x13d01213d3526,0x14501273d3527,0x14d012d3d3528,0x15901373e3529,0x161013d3e352a,0x16801433e352b,0x16d01473f352b,0x174014d3f352c,0x17c01533f352d,0x180015740352d,0x187015c40352e,0x18c016141362e,0x194016741362f,0x19b016c413630,0x19f016f423630,0x1a60174423631,0x1b1017c433632,0x1b80181433633,0x1bb0184443633,0x1c30189443634,0x1cd0190453635]
  | 57 => #[0x1d00193463635,0x1d70198463636,0x1da019a473636,0x1e1019f473637,0x1e401a1483637,0x1eb01a5483638,0x1ed01a8483738,0x1f001aa493738,0x1f701ae493739,0x1fa01b14a3739,0x20401b74b373a,0x20e01bd4c373b,0x21001bf4d373b,0x21a01c54e373c,0x21c01c74f373c,0x22401cb4f373d,0x22601cd50373d,0x22901ce51373d,0x23401d752383e,0x23201d452373e,0x23601d953383e,0x23901da54383e,0x24901e458383f,0x24b01e659383f,0x24e01e85a383f,0x24f01eb5a393f,0x25201ec5b393f,0x25001e95b383f,0x24d01eb5c393e,0x24f01ed5d393e,0x24901ea5d393d,0x24b01eb5e393d,0x24401e85e393c,0x24701ea5f393c,0x24001e75f393b,0x23901e45f393a,0x23301e15f3939,0x23401e45f3a39,0x22c01de5f3938,0x22d01e05f3a38,0x23001e2603a38,0x22701dd5f3a37,0x22001d95f3a36,0x21a01d65f3a35,0x21301d25f3a34,0x20d01cf5f3a33,0x20601cb5f3a32,0x20401c95e3a32,0x1fd01c55e3a31,0x1f701c15e3a30,0x1f001bd5e3a2f,0x1ed01ba5d3a2f,0x1e701b65d3a2e,0x1e101b25d3a2d,0x1d701ac5c3a2c,0x1d101a75c3a2b,0x1c801a05b3a2a,0x1c2019c5b3a29,0x1c3019e5b3b29,0x1b901965a3b28,0x1b201915a3a27,0x1b301925a3b27,0x1ad018d5a3b26,0x1aa018a593b26]
  | 58 => #[0x1a30186593b25,0x19a017e583b24,0x1940179583b23,0x18a0172573b22,0x184016d573b21,0x17a0165563b20,0x171015c553b1f,0x16b0158553b1e,0x1510142533b1b,0x137012b513b18,0x12c0121503b17,0x127011c503b16,0x11c01134f3b15,0x230018313c13,0x3600262e3c17,0x3a00292d3c18,0x3e002c2d3c19,0x42002f2c3c1a,0x4600312b3c1b,0x4900362b3c1c,0x4d003d2a3c1d,0x6200542a3c1e,0x68005a293c1f,0x1e701a23c3b3b,0x1e2019f3d3b3a,0x1e501a23e3b3a,0x1e101a03f3b39,0x1d9019b3f3b38,0x1dc019e403b38,0x1d40199403b37,0x1d00196413b36,0x1cb0194423b35,0x1c3018e423b34,0x1c60191433b34,0x1bf018c433b33,0x1c2018e443b33,0x1ba0189443b32,0x1b30184443b31,0x1b60187453b31,0x1af0181453b30,0x1a7017c453b2f,0x1aa017f463b2f,0x1a3017a463b2e,0x19c0174463b2d,0x1980172473b2c,0x190016c473b2b,0x1890167473b2a,0x1850165483b29,0x17e015f483b28,0x1770159483b27,0x1700154483b26,0x169014e483b25,0x165014c493b24,0x15e0146493b23,0x15d0145493a23,0x1570141493b22,0x150013a493a21,0x1490134493a20,0x142012f493a1f,0x13b0129493a1e,0x1340123493a1d,0x12d011d493a1c,0x1220113483a1b,0x11b010d483a1a]
  | 59 => #[0x1140107483a19,0x10d0101483a18,0x10600fc483a17,0x10000f6483a16,0xf900f0483a15,0xf400eb473a15,0xed00e4473a14,0xe600de473a13,0xdf00d9473a12,0xd300cc463a11,0xcc00c6463a10,0xc500c0463a0f,0xbf00ba463a0e,0xb100ad453a0d,0xaa00a7453a0c,0xa400a1453a0b,0x950092443a0a,0x95009244390a,0x8e008c443a09,0x710070433906,0x3a003a413902,0x3b3905,0x393908,0x38390a,0x37390b,0x35380e,0x34380f,0x90006313813,0xe000a303814,0x1800112f3816,0x1d00142d3817,0x2100172d3818,0x25001a2c3819,0x29001c2b381a,0x2d001f2b381b,0x3100222a381c,0x2a001d29371c,0x34002429381d,0x38002628381e,0x35002527371f,0x3d002f263720,0x470038253721,0x620050253722,0x690057243723,0x71005d233724,0x780063223725,0x154011211333f,0x159011612333f,0x156011212323f,0x150010f13323e,0x155011314323e,0x14f010f15323d,0x154011316323d,0x149010b16323c,0x14e011017323c,0x150011118313c,0x145010918313b,0x14a010d19313b,0x145010a1a313a,0x13f01061b3139,0x144010b1c3139,0x13901021c3138,0x13e01071d3138,0x13400ff1d3137]
  | 60 => #[0x13701011e3037,0x13901041e3137,0x13e01081f3137,0x13100fd1f3036,0x1360102203036,0x12c00fa203035,0x13100ff213035,0x12700f7213034,0x12c00fb223034,0x12700f8233033,0x12200f5243032,0x11800ed243031,0x11d00f2253031,0x11900ef263030,0x10c00e4262f2f,0x11200e9272f2f,0x11800ef282f2f,0x10d00e6282f2e,0x10900e3292f2d,0x10500e12a2f2c,0x10100de2b2f2b,0xfc00db2c2f2a,0xf200d32c2f29,0xf800d92d2f29,0xee00d02d2f28,0xf300d42e2e28,0xe900cc2e2e27,0xe500c92f2e26,0xdb00c02f2e25,0xe200c7302e25,0xd700be302e24,0xde00c5312e24,0xd400bc312e23,0xd100ba322e22,0xc600b1322e21,0xce00b8332e21,0xc400af332e20,0xcb00b7342e20,0xc100ae342e1f,0xbf00ac342d1f,0xbd00ab352d1e,0xb300a1352d1d,0xa80098352d1c,0xb100a0362d1c,0xa60097362d1b,0xa40096372d1a,0x99008c372d19,0x98008c382d18,0x8d0082382d17,0x97008c392d17,0x8d0082392d16,0x810078392d15,0x8b00813a2c15,0x8000773a2c14,0x75006c3a2c13,0x76006e3b2c12,0x6a00633b2c11,0x6c00663c2c10,0x60005b3c2c0f,0x54004f3c2c0e,0x5800543d2c0d,0x4b00473d2c0c,0x3d003a3d2c0b,0x2b00283d2c0a]
  | 61 => #[0x3700343e2b09,0x2600243e2b08,0x1400133f2b05,0x3f2b04,0x3f2a01,0x3f2a02,0x3f2a03,0x3f2a04,0x1300123f2a05,0x2700263f2a06,0x3500343f2a07,0x3500333f2907,0x4200403f2a08,0x4300413e290a,0x50004c3e290b,0x5b00573e290c,0x6600613e290d,0x70006a3e290e,0x61005c3d290e,0x6c00673d290f,0x7700703d2910,0x8100793d2911,0x7f00773c2912,0x7e00763c2812,0x88007f3c2813,0x9200883c2814,0x9200873b2815,0x9b00903b2816,0xa500983b2817,0x9b008f3a2817,0xa500983a2818,0xaf00a03a2819,0xa60097392819,0xae009e39271a,0xb000a039281a,0xb100a038281b,0xb900a738271c,0xc200af38271d,0xc400af37271e,0xcd00b737271f,0xc600b036271f,0xcf00b8362720,0xd200b9352721,0xdb00c1352722,0xd400ba342722,0xdd00c2342723,0xdc00c0342623,0xde00c1332624,0xe800c9332625,0xe100c2322625,0xea00ca322626,0xed00cc312627,0xf700d3312628,0xf000cd302628,0xfa00d5302629,0xf400cf2f2629,0xfb00d42f252a,0xfe00d52e252b,0x10200d72d252c,0x10500d92c252d,0x10f00e02c252e,0x10900db2b252e,0x11200e22b252f,0x10d00dd2a252f]
  | 62 => #[0x10a00d92a242f,0x11100df292530,0x11a00e6292531,0x11200dd282431,0x11b00e4282432,0x11600df272432,0x12000e6272433,0x11a00e1262433,0x11e00e3252434,0x12200e6242435,0x11d00e1232435,0x12700e8232436,0x12400e4232336,0x11e00df222336,0x12800e6222337,0x12300e1212337,0x12d00e8212338,0x12700e4202338,0x12c00e61f2339,0x12700e11e2339,0x13100e81e233a,0x12d00e41e223a,0x12800df1d223a,0x12d00e21c223b,0x12700dd1b223b,0x13200e41b223c,0x12c00df1a223c,0x12300d619213c,0x12d00dd19213d,0x12800d918213d,0x12d00db17213e,0x12800d716213e,0x11e00cd15203e,0x12900d415203f,0x12300cf14203f,0x11e00cb13203f,0x11400c1121f3f,0x10e00bc111f3f,0x10900b6111e3f,0xfe00ae111e3e,0xf700a9101e3e,0xeb00a0101e3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0x311513,0x321512,0x34150f,0x35150d,0x37140b,0x38140a,0x3a1407,0x3c003c411203,0x580056421205,0x6e006a431107,0x82007d441109,0x95008d45110b,0xa6009b46110d,0xab009f46110e,0xb700a947110f,0xb600a747100f,0xbb00a9471010,0xc000ac471011,0xc600b2481011]
  | 63 => #[0xcb00b4481012,0xd000b6481013,0xda00bd491014,0xd900b9490f14,0xdf00bf491015,0xe400c1491016,0xe200bc490f16,0xe700bd490f17,0xf100c24a0f18,0xf600c24a0f19,0xfb00c34a0f1a,0xff00c44a0f1b,0x10700bc4b0e1c,0x10c00bc4b0e1d,0x11000bc4b0e1e,0x11500bc4b0e1f,0x11a00bc4b0e20,0x11e00bc4b0e21,0x12300bc4b0e22,0x12800bc4b0e23,0x12500b94b0d23,0x12a00b94b0d24,0x12e00b94b0d25,0x13300b94b0d26,0x13800b94b0d27,0x13400b94b0c27,0x13c00b94b0d28,0x14100b94b0d29,0x13d00b94b0c29,0x14200b94b0c2a,0x14600b94b0c2b,0x14300b14a0c2b,0x14700b14a0c2c,0x14c00b14a0c2d,0x14700b14a0b2d,0x14c00b14a0b2e,0x15000b14a0b2f,0x14c00a8490b2f,0x15100a8490b30,0x15500a8490b31,0x156009e480b32,0x155009e480a33,0x1550094470a34,0x15a0094470a35,0x156008b460a35,0x1530089460936,0x15b008b460a36,0x15c008b450a37,0x154007e450937,0x158007e450938,0x155007e440938,0x156007e430939,0x14d007142083a,0x14a007141083a,0x14e007141083b,0x14b007140083b,0x144006340073c,0x14b00713f083c,0x14000633f073c,0x13c00633e073c,0x14000633e073d,0x13c00633d073d,0x13d00633c073e,0x12c00553b063e]
  | 64 => #[0x12800553a063e,0x128005539063f,0x124005538063f,0x11f005437063f,0x110004737053f,0x10b004636053f,0x107004635053f,0x103004534053f,0xef003734043f,0xeb003733043f,0xe6003632043f,0xe1003531043f,0xdb003430043f,0xd7003330043e,0xbe002530033e,0xb800242f033e,0xb200232e033e,0xad00222e033d,0x8200122d023d,0xa600202d033d,0x7900102c023d,0x68000d2b023c,0x5400092a023b,0x2a013b,0x29013b,0x29013a,0x290139,0x280039,0x280139,0x280138,0x280038,0x280037,0x270037,0x270036,0x270035,0x270034,0x260033,0x260032,0x260031,0x260030,0x26002f,0x26002e,0x26002d,0x27002d,0x27002c,0x27002b,0x27002a,0x270029,0x270028,0x280028,0x280027,0x280026,0x280025,0x290024,0x290023,0x290022,0x2a0022,0x2a0021,0x2a0020,0x2b001f,0x2b001e,0x2c001d,0x2c001c,0x2d001b]
  | 65 => #[0x2e0019,0x37010a,0x380108,0x3a0105,0x3c0203,0x700070440305,0xc100b94b040f,0xcd00c24c0411,0xd800ca4d0512,0xe100d14e0513,0xf700e0500616,0x13c010c570722,0x1480112580823,0x1520118590825,0x16201235b0828,0x16d01285c0929,0x17001285c092a,0x177012d5d092b,0x17a012d5d092c,0x18001325e092d,0x18901325e0a2e,0x18901385f092f,0x18f01385f0a2f,0x19201385f0a30,0x195013d600a30,0x198013d600a31,0x19b013d600a32,0x1a40141610b32,0x1a70141610b33,0x1aa0141610b34,0x1ad0141610b35,0x1b00146620b35,0x1b30146620b36,0x1b60146620b37,0x1bc0146620c37,0x1c00146620c38,0x1c30146620c39,0x1cc0146620d3a,0x1c60146620c3a,0x1d00146620d3b,0x1d30146620d3c,0x1d70141610e3c,0x1db0141610e3d,0x1de0141610e3e,0x1dc013d600e3e,0x1e2013d600f3e,0x1e001385f0f3e,0x1e301385f0f3f,0x1e101325e0f3f,0x1e701325e103f,0x1df012d5d0f3f,0x1e5012d5d103f,0x1e201285c103f,0x1e001235b103f,0x1e501235b113f,0x1e3011d5a113f,0x1e1011859113f,0x1dc011859113e,0x1da011258113e,0x1d7010c57113e,0x1dc010c57123e,0x1da010656123e,0x1d5010656123d,0x1d3010055123d]
  | 66 => #[0x1d000fa54123d,0x1d500fa54133d,0x1cd00f553133c,0x1c900f453123c,0x1cb00f552133c,0x1c600f552133b,0x1c300f551133b,0x1c000f450133b,0x1bb00f450133a,0x1bf00ff50143a,0x1bc00ff4f143a,0x1b700ff4f1439,0x1b400ff4e1439,0x1ac00fe4d1438,0x1a900fe4c1438,0x1a400fe4c1437,0x19f01074b1536,0x19c01064a1536,0x19601064a1535,0x18e0105491534,0x18a0104481534,0x1850103481533,0x17c0101471532,0x17f0109471632,0x1760107461631,0x1700106461630,0x16c0104451630,0x166010245162f,0x15d00ff44162e,0x15f010544172e,0x159010344172d,0x15300fb43162d,0x156010143172d,0x15000ff43172c,0x14c00fc42172c,0x14500fa42172b,0x13f00f742172a,0x13500f2411729,0x13700f6411829,0x13100f3411828,0x12600ed401827,0x12000e9401826,0x11400e13f1825,0x10d00dd3f1824,0x10600d93f1823,0x10000d53f1822,0xfc00d43e1922,0xf500cf3e1921,0xee00ca3e1920,0xe700c63e191f,0xd900ba3d191e,0xd200b53d191d,0xca00b03d191c,0xc300aa3d191b,0xc500ac3d1a1b,0xbd00a63d1a1a,0xad00983c1a19,0xa500923c1a18,0x9c008b3c1a17,0x9400843c1a16,0x8b007c3c1a15,0x8200743c1a14,0x78006c3c1a13,0x7a006e3c1b13]
  | 67 => #[0x7000653c1b12,0x65005c3c1b11,0x5a00523c1b10,0x4e00473c1b0f,0x40003a3c1b0e,0x30002a3c1b0d,0x1700133c1b0c,0x3c1b0b,0x2c00283d1c0b,0x1300103d1c0a,0x3d1c09,0x3d1c08,0x3d1c07,0x3d1c06,0x3e1d03,0x3e1d02]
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
  k < 4304 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4288 : ∀ i : Fin 16, validPacked (4288+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4304) : validPacked i := by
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
  have hh := validCert_4288 ⟨i-4288,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨146,73,256,64⟩
def refs0 : Array ℕ := #[0xd000c000b000a000900080007000600050004000400030002000200010000,0x1a001900190018001800170016001500140013001200110010000f000e000d,0x25002500240024002300220022002100200020001f001f001e001d001c001b,0x3100310030002f002e002d002c002c002b002a002900280028002700270026,0x3c003c003b003b003a00390039003800380037003600350034003400330032,0x4900480047004600450045004400430042004100410040003f003e003d003d,0x510050004f004f004f004e004d004d004c004c004c004b004a004a00490049,0x59005900580057005700570057005600550055005400530053005200520051,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005a00590059,0x5f005f005d005e005e005d005d005d005d005d005d005d005d005d005c005c,0x6400640064006300620062006100610061006000600060005f00600060005f,0x6c006b006b006a006900690069006800670067006600650065006500650064,0x75007400740073007200710071007000700070006f006e006e006d006d006d,0x80007f007f007e007d007c007c007b007b007a007a00790078007800770076,0x8b008b008a0089008800880087008600860085008500840084008300820081,0x980097009600950094009300930092009100900090008f008f008e008d008c,0xa500a400a300a300a200a100a100a0009f009e009d009c009c009b009a0099,0xb100b100b000af00af00ae00ad00ac00ab00aa00aa00a900a800a800a700a6,0xbc00bb00ba00ba00b900b800b800b700b600b500b500b500b400b300b300b2,0xc900c800c700c600c500c400c300c300c200c100c100c000bf00be00bd00bc,0xd400d300d200d200d100d000d000cf00cf00ce00cd00cd00cc00cb00cb00ca,0xdf00de00de00dd00dd00dc00db00da00d900d900d800d800d700d600d500d4,0xe900e900e800e800e700e700e600e500e400e400e300e300e200e100e000e0,0xf500f500f400f300f300f200f100f000f000ef00ee00ed00ec00eb00ea00ea,0xff00fe00fe00fd00fc00fc00fb00fa00fa00f900f800f800f800f700f700f6,0x10a010a01090108010701060105010501040103010301020102010101000100,0x1110111011101100110010f010f010f010e010e010e010d010d010c010b010b,0x117011701170116011601160115011501150115011401140114011301120111,0x11d011d011d011c011b011b011a011a01190119011901190118011801180117,0x123012301220122012201220121012101210120011f011f011f011f011e011d,0x12b012b012b012a012a012a0129012901280128012701260126012501240123,0x1350134013401330132013201320131013101300130012f012f012e012d012c,0x140013f013f013e013e013d013d013c013b013a013a01390138013801370136,0x14d014c014b014a014901480148014701460146014501440143014201410140,0x15a0159015801570156015501550154015301530152015101510150014f014e,0x16601660165016401630162016101610160015f015f015e015d015c015c015b,0x1730173017201710170016e016f016e016d016c016c016b016a016901680167,0x18201810180017f017e017d017c017c017b017a017901780177017601750174,0x190018f018e018e018d018c018b018a01890188018701870186018501840183,0x19d019c019b019a019901980198019701960195019401930192019101910190,0x1a801a701a701a601a601a501a501a401a301a201a201a101a101a0019f019e,0x1b001b001af01af01af01ae01ae01ad01ad01ac01ac01ab01ab01aa01aa01a9,0x1b601b601b501b501b501b401b401b401b301b301b301b201b201b101b101b1,0x1bc01bc01bc01bc01bb01ba01ba01ba01b901b901b901b901b801b701b701b6,0x1c201c101c101c001c001c001c001bf01bf01be01be01bd01bd01bd01bd01bc,0x1c801c701c701c601c601c601c601c501c501c501c401c401c401c301c301c2,0x1cd01cd01cd01cc01cc01cc01cb01cb01ca01ca01ca01c901c901c901c801c8,0x1d501d401d401d301d301d201d101d101d101d001d001cf01cf01cf01ce01ce,0x1df01de01de01dd01dc01dc01db01da01da01d901d801d701d701d601d501d5,0x1e901e901e801e701e601e601e501e401e401e301e301e301e201e101e101e0,0x1f101f101f001f001ef01ef01ee01ee01ed01ed01ec01ec01eb01eb01ea01ea,0x1fc01fb01fa01fa01f901f801f801f701f701f601f601f501f401f301f301f2,0x2070207020602060205020402040203020202020201020001ff01fe01fe01fd,0x21302120212021102100210020f020e020d020c020c020b020a020902090208,0x16e016e016e016d021d021d021c021b021b021a021902180217021602150214,0x22a02290228022702260226022502240223022202210220021f0172021e0170,0x239023802370236023502340233023202310230022f022f022e022d022c022b,0x24702460245024402430242024102410240023f023e023d023c023b023a023a,0x253025202510250024f024f024e024e024d024d024c024c024b024a02490248,0x25e025d025c025c025b025a025a025902590258025702560255025402540253,0x26802670267026702660266026502650264026302630262026102600260025f,0x271027102710270026e026f026e026d026c026c026c026b026a026902690269,0x276027602760276027602750275027402740274027302730273027202720271,0x278027802780278027802780278027802780278027702770277027602760276,0x27b027a02790278027802780278027802780278027802780278027802780278,0x2810280027f027f027f027f027e027e027e027d027d027c027c027b027b027b,0x28c028c028b028a028a02890289028802880287028602850284028302820281,0x29802980297029602950295029402930293029202910290028f028e028e028d,0x2a202a102a102a002a0029f029e029d029d029c029c029b029b029a02990299,0x2ae02ad02ac02ab02aa02a902a802a802a702a702a602a602a502a402a302a2,0x2bb02ba02b902b802b702b602b602b502b402b302b302b202b102b002af02ae,0x2c502c402c302c202c102c002bf02be02be00ca00ca00cb02bd00cd00cd02bc,0x2d202d102d102d002cf02cf02ce02cd02cc02cb02ca02ca02c902c802c702c6,0x2d902d802d802d702d602d502d502d402d400b200b300b300b400b502d302d3,0x2e602e502e502e402e302e202e102e002e002df02de02de02dd02dc02db02da,0x2f102f002f002ef02ee02ee02ed02ed02ec02eb02eb02ea02e902e902e802e7,0x2fd02fc02fc02fb02fa02f902f902f802f702f602f602f502f402f402f302f2,0x30c030b030a0309030803070306030503040304030303020301030002ff02fe,0x318031703160315031403140314031303130312031203110310030f030e030d,0x325032503240323032203210320031f031e031d031d031c031b031a031a0319,0x32e032e032d032d032c032b032a032903290329032803270326032603260325,0x33403340334033403330333033303330332033203310330033003300330032f,0x33a033a033a0339033903390339033803380338033803370335033603350335,0x340033f033e033e033e033e033e033d033c033d033d033c033c033c033b033a,0x346034503450345034403440343034303420341034103410340034003400340,0x34f034f034f034e034d034c034c034b034a034a034903480348034803470346,0x35b035a03590358035703560356035503550354035303520352035103500350,0x3670366036503640364036303620361036103600360035f035e035d035d035c,0x37403730373037203710370036f036e036e036d036c036b036a036903680368,0x38203810380037f037e037e037d037c037b037a037903780377037703760375,0x390038f038f038e038d038c038b038a03890389038803870386038503840383,0x39a039903990398039703960002000100000000039503940394039303920391,0x3a903a803a803a703a603a503a403a303a203a103a0039f039e039d039c039b,0x3b403b303b303b203b203b103b003b003af03ae03ad03ac03ab03ab03aa03aa,0x3c003bf03be03bd03bc03bb03ba03ba03b903b803b803b703b703b603b503b5,0x3ca03c903c903c903c803c703c703c603c503c403c303c203c203c103c103c0,0x3d403d403d303d303d303d203d103d003d003cf03cf03cf03ce03cd03cc03cb,0x3df03de03de03dd03dd03dc03dc03db03da03d903d803d703d703d603d603d5,0x3e803e703e603e603e503e503e403e403e303e303e203e103e103e103e003df,0x3ef03ef03ef03ee03ed03ed03ed03ec03ec03eb03ea03ea03e903e903e903e8,0x3f703f703f603f503f503f503f403f403f303f303f303f203f203f203f103f0,0x3ff03ff03ff03fe03fe03fd03fd03fc03fa03fb03fa03f903f903f903f803f8,0x4070407040704060404040504040404040304030403040204010401040003ff,0x40e040e040e040d040d040d040d040c040c040b040a04090408040804080408,0x41804170417041604150415041404130413041204120411041104110410040f,0x42404230422042104200420041f041f041e041e041d041d041c041b041a0419,0x430042f042f042e042d042c042b042b042a0429042804270427042604260425,0x43b043a043a0439043804380437043604360435043504340433043204310430,0x44904480448044704460445044504440443044204410440043f043e043d043c,0x45604550455045404530453045204510450044f044e044d044c044c044b044a,0x46204610460045f045e045d045d045c045b045a045a04590459045804570457,0x46f046e046e046d046c046b046a046a04690468046704660465046504640463,0x47b047a04790478047704760476047504740473047304720472047104710470,0x487048604850484048404830483048204810480047f047f047e047d047c047c,0x49204920491049104910490048f048e048d048c048c048b048a048904880487,0x49a049a04990498049804970497049704970496049504940494049304930493,0x4a204a104a104a004a0049f049e049d049d049c049c049c049c049b049b049b,0x4a804a804a704a704a604a604a604a404a404a404a504a404a404a304a304a3,0x4ae04ae04ae04ae04ac04ac04ad04ac04ab04aa04aa04aa04aa04aa04a904a8,0x4b604b604b504b404b404b304b304b204b104b104b104b104b004b004af04ae,0x4c004bf04bf04be04bd04bd04bc04bb04ba04b904b904b904b804b804b704b6,0x4ca04c904c804c804c704c704c704c604c504c404c404c304c204c204c104c0,0x4d204d104d104d004cf04cf04ce03d403d404cd04cc04cc04cb04cb04cb04ca,0x4de04dd04dc04dc04db04da04da04d904d804d704d704d604d504d504d404d3,0x4eb04ea04e904e804e804e704e604e504e404e304e304e204e104e104e004df,0x4f604f504f404f304f204f204f104f104f004ef04ef04ee04ed04ed04ec04ec,0x50205010501050004ff04fe04fd04fc04fb04fb04fa04f904f904f804f804f7,0x50e050e050d050c050b050a05090508050705060505050405030502]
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

def localPhase1 : Phase := ⟨146,73,320,64⟩
def refs1 : Array ℕ := #[0x51c051b051a051905180517051705160515051405130512051105110510050f,0x52a05290528052705270526052505240523052205210520051f051e051d051c,0x5350535053405340533053205310530052f052f052e052e052d052c052c052b,0x5400540053f053e053d053c053c053c053b053a053905380538053705370536,0x54a054a05490549054805470547054605460545054505440543054305420541,0x5570556055505540553055205510550054f054e054e054d054c054b054b054b,0x55f055e055d055d055d055c055b055b055a055a055a05590558055805570557,0x56705670566056505650565056505640563056305620561056105600560055f,0x56a056a056a056a056a056a056a056a056a0569056805690569056805670567,0x56d056c056b056b056b056b056b056b056b056b056b056b056b056b056a056a,0x57305730572057105700570057005700570056f056f056f056d056f056e056d,0x57b057a05790578057705770577057605750575057505740574057405740573,0x5840583058205810580057f057f057e057e057e057e057d057d057c057c057c,0x590058f058e058d058c058b058b058a058a0589058905880587058705860585,0x59a059a05990598059705970596059505950594059405930593059205920591,0x5a705a605a505a405a305a205a205a105a0059f059f059e059e059d059c059b,0x5b405b305b205b205b105b005b005af05ae05ad05ac05ab05ab05aa05a905a8,0x5c005c005bf05be05be05bd05bc05bb05ba05b905b905b805b705b705b605b5,0x5cc05cb05ca05ca05c905c805c805c705c605c505c505c505c405c305c205c1,0x5d905d805d805d705d605d505d405d405d305d205d105d005cf05ce05cd05cc,0x5e505e405e305e305e205e105e005df05df05de05dd05dd05dc05db05db05da,0x5f005ef05ee05ed05ed05ec05eb05ea05e905e905e805e805e705e605e605e5,0x5f905f905f805f805f705f705f605f505f405f405f305f305f205f105f105f1,0x60406040603060206020601060005ff05ff05fe05fd05fd05fc05fb05fa05fa,0x60e060d060d060c060b060b060a060906090608060706070607060606060605,0x6170617061706160615061506140614061306120612061106110610060f060f,0x61f061f061f061e061e061d061d061d061c061c061b061a061a061906180618,0x62506240624062306230623062206220622062206210621062106200620061f,0x62b062b062b062a062906290629062906280628062806280627062706260625,0x63206310630063006300630062f062f062f062e062d062d062d062d062c062b,0x638063806380637063706370636063606350635063506340634063406330632,0x641064106410640063f063f063f063e063e063d063d063c063c063b063a0639,0x64c064b064b064a064a06490648064706460645064506440643064306430642,0x65806580657065606550654065406530652065206510650064f064e064d064c,0x6640663066206610660065f065f065e065d065d065c065b065b065a065a0659,0x6710670066f066e066d066c066b066b066a0669066906680667066606660665,0x67d067d067c067b067a06790679067906780677067706760675067406730672,0x68c068b068a06890688068706860686068506840683068206810680067f067e,0x69a069906980698069706960695069406930692069106910690068f068e068d,0x19d019d019a019a019906a206a206a106a0069f069e069d069c069b069b069a,0x1a801a701a701a601a601a501a501a401a301a201a201a101a101a001a0019e,0x1b001b001af01af01af01ae01ae01ad01ad01ac01ac01ab01ab01aa01aa01a9,0x1b601b601b501b501b501b401b401b401b301b301b301b201b201b101b101b1,0x1bc01bc01bc01bc01bb01ba01ba01ba01b901b901b901b901b801b701b701b6,0x1c201c101c101c001c001c001c001bf01bf01be01be01bd01bd01bd01bd01bc,0x1c801c701c701c601c601c601c601c501c501c501c401c401c401c301c301c2,0x1cd01cd01cd01cc01cc01cc01cb01cb01ca01ca01ca01c901c901c901c801c8,0x1d506a301d401d301d301d201d101d101d101d001d001cf01cf01cf01ce01ce,0x6ad06ac06ac06ab06aa06aa06a906a806a806a706a601d701d706a506a401d5,0x6b706b706b606b506b406b406b306b206b206b106b106b106b006af06af06ae,0x6bf06bf06be06be06bd06bd06bc06bc06bb06bb06ba06ba06b906b906b806b8,0x6ca06ca06c906c906c806c706c706c606c606c506c406c306c206c106c106c0,0x6d406d406d306d306d206d106d106d006cf06cf06ce06ce06cd06cc06cc06cb,0x6e106e006df06de06dd06dd06dc06db06da06d906d906d806d706d606d606d5,0x6ed06ed06ed06ec06eb06eb06ea06e906e906e806e706e606e506e406e306e2,0x6fc06fb06fa06f906f806f806f706f606f506f406f306f206f106f006ef06ee,0x70b070a0709070807070706070507040703070207010701070006ff06fe06fd,0x7190718071707160715071407130713071207110710070f070e070d070c070c,0x7250724072307220721072107200720071f071f071e071e071d071c071b071a,0x730072f072e072e072d072c072c072b072b072a072907280727072607260725,0x73b073a07390739073807380737073707360735073507340733073207320731,0x7430743074307420741074107410740073f073f073f073e073d073c073c073c,0x74a074a074a074a074a07490749074807480748074707460746074507440743,0x74c074c074c074c074c074c074c074b074b074c074b074b074b074a074a074a,0x74f074e074e074c074c074d074c074c074c074c074c074c074c074c074c074c,0x755075407530753075307530752075207520751075107500750074f074f074f,0x75f075e075d075c075c075b075b075a075a0759075807580757075607560755,0x76b076b076a0769076807680767076607660765076407630762076107610760,0x77407730773077207720771077107700770076f076f076e076e076d076c076c,0x77f077e077e077d077c077b077a077a07790779077807780777077607750774,0x78b078a078a078907880787078707860785078407840783078207810780077f,0x79907980797079607950794079307920792079107910790078f078e078d078c,0x7a607a507a507a407a307a307a207a107a0079f079e079e079d079c079b079a,0x7b207b107b007af07ae07ad07ad07ac07ac07ab07aa07aa07a907a807a707a7,0x7bf07be07bd07bc07bb07ba07b907b807b807b707b607b607b507b407b407b3,0x7cb07ca07ca07c907c807c707c607c607c507c407c407c307c207c207c107c0,0x7d807d707d707d607d507d407d307d207d107d007d007cf07ce07ce07cd07cc,0x7e607e607e507e407e307e207e107e007df07df07de07dd07dc07db07da07d9,0x7f007ef07ef07ee07ed07ed07ed07ec07ec07eb07eb07ea07e907e807e707e7,0x7fd07fd07fc07fb07fa07fa07f907f807f707f607f607f507f407f307f207f1,0x806080608050805080408030802080108010801080007ff07fe07fe07fe07fd,0x80c080c080c080c080b080b080b080b080a080a080908080808080808080807,0x812081208110810081008100810080f080f080f080f080f080e080e080d080d,0x817081608160816081608160815081408130814081408130813081308130812,0x81d081c081c081c081b081b081b081b081a0819081808180817081708170817,0x8260826082508240823082208220821082008200820081f081f081f081e081d,0x832083108310830082f082e082d082c082c082b082a08290829082808270827,0x83e083d083c083b083b083a083a083908390838083708360835083408340833,0x84a0849084908480847084608450844084408430843084208410840083f083f,0x858085708560855085408540853085208510850084f084e084d084d084c084b,0x8660865086408630862086108610860085f085f085e085d085c085b085a0859,0x8730872087208710870086f086e086d086b086c086b086a086a086908680867,0x88208810880087f087e087d087d087c087b087a087908780877087608750874,0x88e088d088d088c088c088b088a088908880887088608850884088408830883,0x89a0899089808970896089508940894089308920892089108910890088f088f,0x8a408a308a308a308a208a108a108a0089f089e089d089c089c089b089b089a,0x8ae08ae08ad08ad08ad08ac08ab08aa08aa08a908a908a908a808a708a608a5,0x8b908b808b808b708b708b608b608b508b408b308b208b108b108b008b008af,0x8c408c308c208c108c008bf08be08be08bd08bd08bc08bb08bb08bb08ba08b9,0x8cb08cb08cb08ca08c908c908c908c808c808c708c608c608c508c508c508c4,0x8d208d208d208d108d108d108d008d008cf08cf08cf08ce08ce08ce08cd08cc,0x8d908da08d908d808d808d708d708d708d608d608d508d408d408d408d308d3,0x8e108e108e108e008df08df08de08de08dd08dd08dd08dc08db08db08db08d9,0x8e808e808e808e708e708e708e708e608e608e508e508e408e208e308e208e2,0x8f108f008f008ef08ee08ee08ee08ed08ed08ec08ec08eb08eb08eb08ea08e9,0x8fc08fb08fb08fa08f908f908f808f808f708f708f608f608f508f408f308f2,0x908090709070906090509040903090309020901090008ff08ff08fe08fe08fd,0x43b043a043a04390438043804370436043604350435090b090a043209090908,0x90f090e0448090d090c0445044504440443044204410440043f043e043d043c,0x91c091b091b091a091909190918091709160915091409130912091209110910,0x92a092909280927092609250924092309220921092109200920091f091e091d,0x938093709360935093409330932093209310930092f092e092d092d092c092b,0x94509440943094209410940093f093e093d093c093c093b093b093a093a0939,0x95209510950094f094f094e094e094d094c094b094a09490948094709460946,0x95c095c095b095b095b095a0959095809570956095609550954095309530952,0x9650965096409630963096209620962096209610960095f095f095e095d095d,0x96d096c096c096b096b096a0969096809680967096709670967096609660966,0x973097309720972097109710971097009700970097009700970096f096e096e,0x979097909790979097709770978097709760975097509750975097509740973,0x98109810980097f097f097e097e097d097c097c097c097c097b097b097a0979,0x98b098a098a0989098809880987098609850984098409840983098309820981,0x99509940993099309920992099209910990098f098f098e098d098d098c098b,0x99e099d099d099c099b099b099a099909990998099709970996099609960995,0x9ac09ab09aa09aa09a909a809a809a709a609a509a409a309a209a109a0099f,0x9b809b709b609b509b509b409b309b209b109b109b109b009af09af09ae09ad,0x9c309c209c209c109c009c009bf09bf09be09bd09bc09bb09ba09ba09b909b9,0x9d009cf09ce09cd09cc09cb09cb09ca09c909c909c809c709c709c609c509c4,0x50f050f09da09da09d909d809d709d609d509d409d409d309d209d209d109d0]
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

def localPhase2 : Phase := ⟨219,74,256,64⟩
def refs2 : Array ℕ := #[0x9de000c000b000b09dd00080007000609dc09db000400030002000200010000,0x9ea09e909e909e809e709e609e5001609e409e309e209e109e009df000f09de,0x9f709f609f509f509f409f309f309f209f109f009ef09ef09ee09ed09ec09eb,0xa040a030a020a010a0009ff09fe09fe09fd09fc09fb09fa09fa09f909f909f8,0xa100a100a0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a080a070a060a060a060a05,0xa190a180a170a170a160a160a160a150a150a140a140a140a130a120a110a11,0xa200a1f0a1f0a1f0a1f0a1e0a1d0a1d0a1c0a1c0a1c0a1b0a1a0a1a0a190a19,0xa250a250a240a240a240058005800580a230a230a220a220a220a210a200a20,0x5d005d0a280a280a280a280a280a28005b0a270a270a270a270a270a260a26,0x5f005f005d005e005e005d005d005d005d005d005d005d005d005d005d005d,0xa2a006400640063006300630a2900610061006000600060006000600060005f,0xa2f006c006c0a2e0a2e006a006a0a2d006800680a2c0a2b0065006500650a2a,0xa380a380a380a370a370a360a360a350a340a340a330a320a320a310a300a30,0xa430a420a420a410a400a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a00790a390a39,0xa4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a470a460a460a450a440a43,0xa5a0a590a580a570a570a560a550a540a530a520a520a510a510a500a500a4f,0xa6500a50a640a640a630a620a620a610a60009f0a5f0a5e0a5d0a5c0a5c0a5b,0xb100b100b00a6a00af00ae00ae0a6900ab0a680a6800a90a670a6700a70a66,0x2cb0a6d00ba00ba0a6c00b800b800b70a6b00b500b500b500b400b300b300b2,0x2be0a760a750a740a740a730a720a720a710a700a700a6f0a6e00bd00bd02cb,0xa810a800a7f0a7f0a7e0a7d0a7d0a7c0a7c0a7b0a7a0a7a0a790a780a780a77,0xa8c0a8b0a8b0a8a0a890a880a880a870a860a860a850a850a840a830a820a81,0xa980a970a960a960a950a940a930a930a920a920a910a910a900a8f0a8e0a8d,0xaa30aa30aa20aa20aa10aa00aa00a9f0a9f0a9e0a9d0a9c0a9b0a9a0a990a99,0xaae0aae0aae0aad0aac0aab0aaa0aa90aa80aa70aa70aa60aa60aa50aa40aa4,0xab60ab60ab50ab40ab30ab20ab20ab20ab10ab10ab10ab00ab00aaf0aaf0aaf,0xabd0abc0abc0abc0abb0aba0aba0aba0ab90ab90ab80ab80ab80ab70ab70ab7,0xac10ac10ac10ac10ac00ac00ac00ac00abf0abf0abf0118011801180abe0abd,0xac70ac70ac70ac60ac50ac50ac40ac40ac30ac30ac30ac30ac20ac20ac20ac2,0xacc0acc0acb0acb0acb0acb0aca0aca0aca0aca0ac90ac90ac80ac80ac80ac7,0xad40ad40ad40ad30ad30ad30ad20ad20ad10ad10ad00acf0ace0acd0acd0acc,0xade0add0add0adc0adb0ada0ada0ad90ad90ad80ad80ad70ad60ad60ad50ad5,0xae90ae80ae80ae70ae60ae50ae50ae40ae30ae30ae30ae20ae10ae10ae00adf,0x14d0af0014b0149014901480aef0aee0aed0aed01440aec0aeb01410aea0ae9,0x15a0159015801570156015501550af401530af30af201510af10150014f014e,0x16601660165016401630162016101610160015f015f015e015d015c015c015b,0x1730173017201710170016e016f016e016d016c016c016b016a016901680167,0x18201810180017f017e017d017c017c017b017a017901780177017601750174,0xaf80af7018e0af6018d018b018b018901890af5018701870186018501840183,0xb030b020b010b000aff0afe0afe0afd0afd0afc01930afb0afa0af90af90190,0xb0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b090b080b080b070b070b060b050b04,0xb150b150b140b140b140b130b130b120b120b110b110b100b100b0f0b0f0b0f,0xb1c0b1c0b1b0b1b0b1a0b190b190b190b180b180b180b170b170b160b160b16,0xb220b210b210b210b200b200b1f0b1f0b1e0b1e0b1e0b1e0b1d0b1d0b1d0b1c,0x1c70b270b270b260b260b260b250b250b250b240b240b240b240b230b230b22,0xb2a0b290b290b290b280b280b2801ca01ca01c901c901c901c801c801c801c7,0xb2f0b2f0b2f0b2f0b2e0b2e0b2d0b2d0b2c0b2c0b2c0b2c0b2b0b2b0b2a0b2a,0xb380b370b370b370b360b350b340b340b330b330b330b320b310b310b300b30,0xb410b400b400b400b3f0b3f0b3f0b3e0b3d0b3d0b3c0b3b0b3b0b3a0b390b39,0xb4b0b4b0b4a0b490b480b480b470b460b460b450b440b440b430b430b420b41,0xb530b530b520b520b510b510b500b500b4f0b4f0b4e0b4e0b4d0b4d0b4c0b4c,0xb5d0b5c0b5b0b5b0b5a0b590b590b580b580b570b570b560b550b550b550b54,0xb690b690b680b670b660b650b650b640b630b630b620b610b600b5f0b5f0b5e,0xb740b730b730b720b710b710b70020d0b6f0b6e0b6e0b6d0b6c0b6b0b6b0b6a,0x16e016e016e016d021d021d0b76021b021b0219021902180b75021502150214,0xb7a0229022902270b79022602250b7802230b7702210221021f017201720170,0xb7f023802380b7e0b7d023402340232023202300b7c022f0b7b022d022d022b,0x2480b890b880b870b860b85024202420b840b83023f0b820b810b80023b023b,0x253025202510250024f024f0b8f024e0b8e024d0b8d024c0b8c0b8b024a0b8a,0x25e025d025c025c025b025a025a025902590258025702560255025402540253,0x26802670267026702660266026502650264026302630262026102600260025f,0x271027102710270026e026f026e026d026c026c026c026b026a026902690269,0x276027602760276027602750275027402740274027302730273027202720271,0x278027802780278027802780278027802780278027702770277027602760276,0xb930b930b920b910b910b910b910b900b900b900b900b900b900b9002780278,0xb9a0b990b980b980b970b970b960b960b950b950b950b940b940b940b940b93,0xba40ba40ba30ba20ba10ba00ba00b9f0b9f0b9e0b9e0b9d0b9b0b9c0b9b0b9a,0xbaf0baf0bae0bad0bac0bac0bac0bab0bab0baa0ba90ba80ba70ba60ba60ba5,0xbba0bb90bb90bb80bb80bb70bb60bb50bb50bb40bb40bb30bb20bb10bb00bb0,0xbc80bc70bc60bc50bc40bc40bc30bc20bc10bc00bbf0bbf0bbe0bbd0bbc0bbb,0xbd400cf0bd30bd20bd10bd00bd00bcf0bce0bce0bcd0bcc0bcb0bca0bca0bc9,0xbdd0bdc0bdc0bdb0bda0bda0bd90bd80bd80bd70bd70a780a790a7a0bd60bd5,0x2d202d102d102d00be30be30be202cd02cc02cc0be10be10be002c80bdf0bde,0xbea0be90be90be80be70be60be60be50be50be40a6b0a6b00b500b502d302d3,0xbf60bf50bf50bf40bf30bf20bf20bf10bf00bef0bee0bee0bed0bec0beb02da,0xc020c010c010c000bff0bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf80bf70bf7,0xc0e0c0d0c0d0c0c0c0b0c0a0c0a0c090c080c070c070c060c050c040c030c03,0xc190c180c170c170c160c160c150c150c140c140c130c120c110c100c0f0c0f,0xc250c240c230c230c220c220c210c200c1f0c1e0c1e0c1d0c1c0c1b0c1b0c1a,0xc310c300c300c2f0c2e0c2d0c2c0c2c0c2b0c2a0c2a0c290c280c270c270c26,0xc380c380c380c380c370c360c350c350c350c340c340c330c320c320c320c31,0xc3d0c3c0c3c0c3c0c3c0c3c033703370c3b0c3b0c3a0c3a0c3a0c390c390c39,0xc400c400c400c400c400c3f0c3f0c3f0c3f0c3f0c3f0c3e0c3d033a0c3d0c3d,0xc460c450c440c440c440c430c430c420c420c420c420c420c420c420c410c40,0x34603450345034503440344034303430342034103410341034003400c460c46,0x34f034f034f034e034d034c034c034b034a034a034903480348034803470346,0x35b035a03590358035703560356035503550354035303520352035103500350,0x3670366036503640364036303620361036103600360035f035e035d035d035c,0x37403730373037203710370036f036e036e036d036c036b036a036903680368,0xc4a03810c49037f0c48037e0c47037c037b037a037903780377037703760375,0x390038f038f038e0c4d038c038b038a0c4c03890c4b03870387038503850383,0xc4e0399039909db039703960002000100000000039503940394039303920391,0xc550c540c540c530c5203a503a40c5103a103a10c50039e039e0c4f039b039b,0xc610c600c600c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c580c580c570c56,0xc6c0c6b0c6a0c690c680c680c670c670c660c650c650c640c640c630c620c62,0xc770c760c750c750c740c730c730c720c710c700c6f0c6e0c6e0c6d0c6d0c6c,0xc800c800c7f0c7f0c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c790c780c78,0xc8a0c890c890c890c880c870c870c860c850c840c830c830c820c810c810c81,0xc920c910c900c900c900c8f0c8e0c8e0c8d0c8d0c8c0c8b0c8b0c8b0c8a0c8a,0xc9a0c9a0c990c990c980c980c980c970c960c950c940c940c930c930c930c93,0xca20ca10ca00ca00c9f0c9f0c9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9b0c9b,0xcab0cab0caa0ca90ca90ca90ca80ca70ca70ca60ca50ca40ca30ca30ca30ca2,0xcb20cb20cb20cb10caf0cb00caf0caf0cae0cae0cae0cae0cad0cad0cac0cab,0xcba0cba0cba0cb90cb90cb90cb90cb80cb70cb60cb50cb50cb40cb40cb30cb3,0xcc20cc20cc20cc10cc00cc00cbf0cbe0cbe0cbd0cbd0cbc0cbc0cbc0cbb0cbb,0xccc0ccd0ccc0ccb0cca0cc90cc80cc80cc70cc70cc60cc60cc50cc50cc40cc3,0xcd80cd70cd70cd60cd50cd50cd40cd40cd30cd20cd10cd00cd00ccf0ccf0cce,0xce30ce20ce20ce10ce00ce00cdf0cde0cde0cdd0cdd0cdc0cdb0cda0cd90cd8,0x4490ce80ce804470ce704450ce60444044204420ce5043f043f043d043d0ce4,0x45604550455045404530453045204510450044e044e044d044c0ce9044b044a,0x46204610460045f045e045d045d045c045b045a045a0cea0459045804570457,0x46f0cee046e046d046c046b0ced046a0cec0468046804660ceb046504640463,0x47b0cef04790478047704760476047504740473047304720472047104710470,0xcf3048504850cf20cf204830483048104810cf1047f047f047d047d047c0cf0,0xcfd0cfd0cfc0cfc0cfb0cfa0cf9048d0cf80cf70cf7048a0cf60cf50cf40487,0xd070d070d060d050d050d040d030d030d030d020d010d000d000cff0cfe0cfe,0xd0d0d0c0d0c0d0c0d0c0d0b0d0a0d0a0d0a0d090d090d090d090d080d080d08,0xd130d130d120d120d120d120d110d0f0d0f0d0f0d100d0f0d0f0d0e0d0d0d0d,0xd1a0d1a0d1a0d190d190d190d180d170d170d160d160d160d150d150d140d14,0xd220d220d210d200d200d200d1f0d1e0d1e0d1d0d1d0d1d0d1c0d1c0d1b0d1b,0xd2c0d2c0d2b0d2a0d2a0d280d290d280d270d260d250d250d250d240d230d23,0xd360d360d350d350d340d330d330d330d320d320d310d300d300d2f0d2e0d2d,0xd3e0d3d0d3d0d3c0d3b0d3b0d3a0c800c800d390d380d380d370d370d3703d9,0xd490d480d470d470d460d450d450d440d430d420d420d410d400d400d3f0d3f,0xd540d530d530d520d520d510d500d4f0d4e0d4d0d4d0d4c0d4b0d4b0d4a0d4a,0xd5f0d5e0d5d0d5c0d5b0d5b0d5a0d5a0d590d580d580d570d560d560d550d55,0xd6c0d6b0d6a0d690d680d670d660d650d640d640d630d620d620d610d610d60,0x50e050e0d73050b050b050a05090d720d710d700d6f0d6e0d6d0d6c]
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

def localPhase3 : Phase := ⟨219,74,320,64⟩
def refs3 : Array ℕ := #[0xd77051b051a051a0d760517051705160d750d7405130512051105110510050f,0xd840d830d820d810d800d7f0d7e05250d7d0d7c0d7c0d7b0d7a0d790d780d77,0xd910d900d8f0d8f0d8e0d8d0d8c0d8b0d8a0d890d880d880d870d860d860d85,0xd9d0d9c0d9b0d9a0d990d980d980d980d970d960d950d940d940d930d930d92,0xdaa0daa0da90da80da70da60da60da50da40da30da20da10da00da00d9f0d9e,0xdb40db20db30db20db10db00db00daf0daf0dae0dae0dae0dad0dac0dab0dab,0xdbb0dba0dba0dba0dba0db90db80db80db70db70db70db60db50db50db40db4,0x56805680dbe0dbe0dbe0566056605660dbd0dbd0dbc0dbc0dbc0a2b0dbb0dbb,0xdc10dc10dc10dc10dc10dc10dc10dc1056a0dc00dbf0dc00dc00dbf0dbf0dbf,0x56d056c056b056b056b056b056b056b056b056b056b056b056b056b0dc10dc1,0xdc205730572057105710571057105700570056f056f056f056f056f056e056d,0xdc7057b0dc60dc50dc5057805780dc40576057605760dc30574057405740dc2,0xdd00dd00dcf0dce0dce0dcd0dcd0dcc0dcb0dcb0dcb0dca0dca0dc90dc80dc8,0xddc0ddb0dda0dd90dd80dd70dd60dd50dd40dd30dd30dd20dd205880dd10dd1,0xde60de50de40de40de30de30de20de10de00ddf0ddf0dde0dde0ddd0ddd0ddc,0xdf20df10df00def0def0dee0ded0dec0deb0dea0dea0de90de90de80de80de7,0xdfe0dfd0dfc0dfc0dfb0dfa0dfa0df90df805ae0df70df60df50df40df40df3,0x5c005c005bf0e0305be05bd05bd0e0205ba0e010e0105b80e000e0005b60dff,0xe070e0605ca05ca0e0505c805c805c70e0405c505c505c505c405c305c205c1,0xe110e100e100e0f0e0f0e0e0e0d0e0d0e0c0e0b0e0a0e090e0805cd05cd0e07,0xe1d0e1c0e1b0e1b0e1a0e190e180e170e170e160e150e150e140e130e130e12,0xe290e280e270e260e250e240e240e230e220e220e210e210e200e1f0e1e0e1d,0xe340e330e320e320e310e300e2f0e2f0e2e0e2e0e2d0e2d0e2c0e2b0e2b0e2a,0xe3e0e3e0e3d0e3d0e3c0e3b0e3b0e3a0e3a0e390e380e380e370e360e350e35,0xe490e490e490e480e470e460e450e440e430e420e420e410e410e400e3f0e3f,0xe500e500e500e4f0e4e0e4d0e4d0e4d0e4c0e4c0e4c0e4b0e4b0e4a0e4a0e4a,0x62406230623062306220e550e550e550e540e540e530e520e520e510e510e51,0xe590e580e580e580e570e570e570e570e560e560e5606260626062606260624,0xe5f0e5f0e5f0e5e0e5d0e5d0e5d0e5d0e5c0e5c0e5c0e5c0e5a0e5a0e5b0e5a,0xe650e640e630e630e630e630e620e620e620e620e610e610e600e600e600e5f,0xe6c0e6c0e6c0e6b0e6b0e6b0e6a0e6a0e690e690e690e680e670e670e660e65,0xe750e750e750e740e730e720e720e710e710e700e700e6f0e6e0e6e0e6d0e6d,0xe810e800e800e7f0e7e0e7d0e7c0e7b0e7a0e790e790e780e770e770e770e76,0x6580e8806570655065506540e870e860e850e8506500e840e83064d0e820e81,0x6640663066206610660065f065f0e8c065d0e8b0e8a065b0e89065a065a0659,0x6710670066f066e066d066c066b066b066a0669066906680667066606660665,0x67d067d067c067b067a06790679067906780677067706760675067406730672,0x68c068b068a06890688068706860686068506840683068206810680067f067e,0xe900e8f06980e8e069706950695069306930e8d069106910690068f068e068d,0xb030b030b000b000aff0e960e960e950e950e94069d0e930e920e910e91069a,0xb0e0b0d0b0d0b0c0b0c0b0b0b0b0b0a0b090b080b080b070b070b060b060b04,0xb150b150b140b140b140b130b130b120b120b110b110b100b100b0f0b0f0b0f,0xb1c0b1c0b1b0b1b0b1a0b190b190b190b180b180b180b170b170b160b160b16,0xb220b210b210b210b200b200b1f0b1f0b1e0b1e0b1e0b1e0b1d0b1d0b1d0b1c,0x1c70b270b270b260b260b260b250b250b250b240b240b240b240b230b230b22,0xb2a0b290b290b290b280b280b2801ca01ca01c901c901c901c801c801c801c7,0xb2f0b2f0b2f0b2f0b2e0b2e0b2d0b2d0b2c0b2c0b2c0b2c0b2b0b2b0b2a0b2a,0xb380e970b370b370b360b350b340b340b330b330b330b320b310b310b300b30,0xe9f0e9e0e9e0e9e0e9d0e9d0e9d0e9c0e9b0e9b0e9a0b3b0b3b0e990e980b39,0xea90ea90ea80ea70ea60ea60ea50ea40ea40ea30ea20ea20ea10ea10ea00e9f,0xeb10eb10eb00eb00eaf0eaf0eae0eae0ead0ead0eac0eac0eab0eab0eaa0eaa,0xebb0ebb0eba0eba0eb90eb80eb80eb70eb70eb60eb50eb40eb30eb30eb30eb2,0xec60ec60ec50ec40ec30ec20ec20ec10ec00ec00ebf0ebf0ebe0ebd0ebd0ebc,0xed20ed10ed00ecf0ece0ece0ecd06da0ecc0ecb0ecb0eca0ec90ec80ec80ec7,0x6ed06ed06ed06ec06eb06eb0ed406e906e906e706e706e60ed306e306e306e2,0xed806fb0ed706f90ed606f806f706f706f50ed506f306f306f106f006f006ee,0xedd070a070a0edc0edb070607060704070407020eda07010ed906ff06ff06fd,0x71a0ee707180ee60ee50ee40ee30ee30ee20ee107110ee00edf0ede070d070d,0x725072407230722072107210eed07200eec071f0eeb071e0eea0ee9071c0ee8,0x730072f072e072e072d072c072c072b072b072a072907280727072607260725,0x73b073a07390739073807380737073707360735073507340733073207320731,0x7430743074307420741074107410740073f073f073f073e073d073c073c073c,0x74a074a074a074a074a07490749074807480748074707460746074507440743,0x74c074c074c074c074c074c074c074b074b074c074b074b074b074a074a074a,0xef10ef10ef10eef0eef0ef00eef0eee0eee0eee0eee0eee0eee0eee074c074c,0xef80ef70ef60ef60ef50ef50ef40ef40ef30ef30ef30ef20ef20ef20ef20ef1,0xf010f000eff0efe0efd0efc0efc0efb0efb0efa0efa0efa0ef90ef90ef90ef8,0xf0c0f0c0f0b0f0a0f090f090f090f080f080f070f060f050f040f030f030f02,0xf160f150f150f140f140f130f130f120f120f110f110f100f0f0f0e0f0d0f0d,0xf240f230f220f210f200f200f1f0f1e0f1d0f1c0f1b0f1b0f1a0f190f180f17,0xf310f300f300f2f0f2e0f2d0f2d0f2c0f2b0f2b0f2a0f290f280f270f260f25,0xf3d0f3c0f3c0f3b0f3a0f3a0f390f380f380f370f370f360f350f340f330f32,0x7a607a507a507a40f430f430f4207a107a007a00f410f410f40079c0f3f0f3e,0xf4c0f4b0f4a0f490f480f470f470f460f460f450f440f4407a807a807a707a7,0xf580f570f560f550f540f530f530f520f510f500f4f0f4f0f4e0f4d0f4d07b3,0xf650f640f640f630f620f610f600f5f0f5e0f5d0f5c0f5b0f5a0f5a0f590f59,0xf720f710f710f700f6f0f6e0f6d0f6c0f6b0f6a0f6a0f690f680f670f660f66,0xf7d0f7c0f7b0f7b0f7a0f7a0f790f790f780f780f770f760f750f740f730f73,0xf890f880f880f880f870f870f860f850f840f830f830f820f810f800f7f0f7e,0xf960f950f940f930f920f920f910f910f900f8f0f8f0f8e0f8d0f8c0f8b0f8a,0xf9d0f9d0f9d0f9d0f9c0f9b0f9a0f9a0f9a0f990f990f980f970f970f970f96,0xfa30fa20fa20fa20fa20fa20fa10fa10fa00fa00f9f0f9f0f9f0f9e0f9e0f9e,0xfa60fa60fa50fa50fa50fa40fa40fa40fa40fa40fa40fa4081108110fa30fa3,0xfac0fab0fab0fab0fab0faa0fa90fa80fa80fa80fa80fa80fa80fa80fa70fa6,0x81d081c081c081c081b081b081b081b081a081908180818081708170fac0fac,0x8260826082508240823082208220821082008200820081f081f081f081e081d,0x832083108310830082f082e082d082c082c082b082a08290829082808270827,0x83e083d083c083b083b083a083a083908390838083708360835083408340833,0x84a0849084908480847084608450844084408430843084208410840083f083f,0xfaf0857085708550fae08540fad085208510850084f084e084d084d084c084b,0x8660865086408630fb30861086108600fb2085f0fb1085d085d085b0fb00859,0xfb5087208720fb40870086f086e086d086b086c086b086a086a086908680867,0xfbd0fbc0fbb0fba0fb9087d087d0fb8087a087a0fb7087708770fb608740874,0xfca0fc90fc90fc80fc80fc70fc60fc50fc40fc30fc20fc10fc00fc00fbf0fbe,0xfd50fd40fd30fd20fd10fd10fd00fd00fcf0fce0fce0fcd0fcd0fcc0fcb0fcb,0xfe00fdf0fde0fde0fdd0fdc0fdc0fdb0fda0fd90fd80fd70fd70fd60fd60fd5,0xfe90fe90fe80fe80fe80fe70fe70fe60fe60fe50fe40fe40fe30fe20fe10fe1,0xff30ff20ff20ff20ff10ff00ff00fef0fee0fed0fec0fec0feb0fea0fea0fea,0xffc0ffb0ffa0ff90ff90ff80ff70ff70ff60ff60ff50ff40ff40ff40ff30ff3,0x100210021001100110001000100010000fff0fff0ffe0ffe0ffd0ffd0ffd0ffd,0x100a100910091009100810081007100610061005100510051004100410031003,0x101310121011101010101010100f100f100f100e100d100c100b100b100b100a,0x1019101910191018101710171016101610151015101510151014101410141013,0x10221022102210211021102110211020101f101e101e101d101c101b101a101a,0x1029102910291028102710271027102610261025102510241024102410231023,0x103310331033103210311030102f102f102e102e102d102d102c102c102b102a,0x103e103d103d103c103b103b103a103a10391038103710361036103510351034,0xce30ce20ce20ce10ce00ce00cdf0cde0cde0cdd0cdd10400cda0cda103f103e,0x90f10420ce8090d104104450ce60444044204420ce5043f043f043d043d0ce4,0x91c091b091b091a091909190918091709161044091409130912104309110910,0x92a092909280927092609250924092309220921092110450920091f091e091d,0x938104a093609350934093310490932104809301047092e1046092d092c092b,0x94509430943094209410940093f093e093d093c093c093b093b093a093a0939,0x1050104f0950104e104e094e094e094c094c104d094a0949104c09470946104b,0x1059105910581058105710561055095710541053105309541052105110510952,0x10621062106110601060105f105e105e105e105d105d105c105c105b105a105a,0x1068106710671067106710651066106510651064106410641064106310631063,0x106d106d106c106c106c106c106b106a106a106a106a106a106a106910681068,0x107410741074107310731073107210711071107010701070106f106f106e106e,0x107c107c107b107a107a107a1079107810781077107710771076107610751075,0x1086108610851084108410821083108210811080107f107f107f107e107d107d,0x10901090108f108f108e108d108d108d108c108c108b108a108a108910881087,0x109a109910991098109710971096109510951094109310931092109210921091,0x10a710a610a510a510a410a310a310a210a110a0109f109e109d109c109b109b,0x10b110b010b010af10af10ae10ad10ac10ab10ab10ab10aa10a910a910a810a8,0x10bc10bb10bb10ba10b910b910b810b810b710b610b510b410b310b310b210b2,0x10c910c810c710c610c510c410c410c310c210c210c110c010c010bf10be10bd,0x50f050f09da09da10cf10ce09d709d609d510cd10cd10cc10cb10cb10ca10c9]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((219:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((146:ℝ)*(Real.pi/2048)) ((219:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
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
  · have hR0_p : φ ∈ Icc ((219:ℝ)*(Real.pi/2048)) ((293:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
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
