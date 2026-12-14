import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  | 0 => #[0x3f2700,0x402700,0xe000e402701,0x1a001a402702,0x250024402703,0x2f002e402704,0x390038402705,0x420041402706,0x420040402606,0x4b0049402607,0x540051402608,0x5c005a402609,0x65006240260a,0x79007541260b,0x80007c41260c,0x88008341260d,0x8f008941260e,0x8f008941250e,0x9f009842250f,0xa6009e422510,0xad00a4422511,0xb400aa422512,0xc200b7432513,0xc900bd432514,0xcf00c3432515,0xdc00ce442516,0xdb00cd442416,0xe300d4442517,0xea00d9442518,0xee00de452418,0xf500e3452419,0xfb00e845241a,0x10700f246241b,0x10d00f746241c,0x118010047241d,0x11f010547241e,0x123010948241e,0x12a010e48241f,0x1300112482420,0x12f0110482320,0x1390118492321,0x14401204a2322,0x14a01244a2323,0x154012c4b2324,0x15e01334c2325,0x16401374c2326,0x16c013b4d2227,0x17601414e2228,0x17c01444e2229,0x17f01474f2229,0x185014a4f222a,0x18f014f50222b,0x194015250222c,0x198015551222c,0x19e015751222d,0x19c015351212d,0x19f015552212d,0x1a5015852212e,0x1a8015a53212e,0x1ae015c53212f,0x1b70160542130,0x1ba0162552130,0x1c00163552131,0x1c80166562132]
  | 1 => #[0x1c60161562032,0x1cf0164572033,0x1d70166582034,0x1e00168592035,0x1e8016a5a2036,0x1eb016b5b2036,0x1ee01645b1f37,0x1f601655c1f38,0x1f901665d1f38,0x1fe01665d1f39,0x20101665e1f39,0x20601675e1f3a,0x20901675f1f3a,0x206015f5f1e3a,0x20e015f601e3b,0x211015f611e3b,0x216015f611e3c,0x218015f621e3c,0x2200160631e3d,0x21d0157631d3d,0x21f0157641d3d,0x2240157641d3e,0x2270157651d3e,0x2290159661d3e,0x2260159661c3e,0x22d015e671c3f,0x22f0162681c3f,0x2310166691c3f,0x22e0166691b3f,0x230016b6a1b3f,0x228016b6a1a3e,0x224016b6a1a3d,0x221016b6a193d,0x21c016b6a193c,0x21a016669193c,0x215016669193b,0x210016669193a,0x20d016669183a,0x20b016268183a,0x2060162681839,0x1ff015e671838,0x1fb015e671837,0x1f50159661737,0x1f10159661736,0x1ec0159661735,0x1ea0154651735,0x1e20150641734,0x1e00150641634,0x1de0150641733,0x1d4014b631632,0x1cc0146621631,0x1c80146621630,0x1c50141611630,0x1c0014161162f,0x1bb013d60152f,0x1b7013d60152e,0x1af01385f152d,0x1aa01385f152c,0x1a701325e152c,0x1a301325e152b,0x1a0012d5d152b,0x19b012d5d152a,0x19301285c1529,0x19101285c1429]
  | 2 => #[0x18a01235b1428,0x182011d5a1427,0x17d011d5a1426,0x17a0118591426,0x1750118591425,0x16d0112581424,0x1690112581423,0x165010c571423,0x15f010c571322,0x15b0106561322,0x1560106561321,0x14e0100551320,0x14600fa54131f,0x13d00f453131e,0x13b00f453121e,0x13900f453131d,0x13000f252131c,0x12a00ed52121b,0x12600e851121b,0x12100e851121a,0x11d00e650121a,0x11800e6501219,0x11300e44f1219,0x10f00e34f1218,0x10600df4e1217,0x10100de4e1216,0x10000d84e1116,0xf700d44d1115,0xed00cf4c1114,0xe800cd4c1113,0xe300c94b1113,0xde00c74b1112,0xd400c04a1111,0xc900b8491110,0xc500b549110f,0xbe00af48110f,0xb900ab48100e,0xad00a147100d,0xa9009e47100c,0x9d009446100b,0x98009146100a,0x8b0085451009,0x8b0084450f09,0x7d0078441008,0x790075441007,0x690066430f06,0x650062430f05,0x570055420f05,0x520051420f04,0x4f004f420f03,0x3c003b410f03,0x380038410f02,0xc000c400f01,0xc000c400e01,0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3e0e02,0x3d0e03,0x3d0e04,0x3c0e05,0x3b0d06,0x3b0d07]
  | 3 => #[0x3a0d08,0x3a0d09,0x390d0a,0x390d0b,0x390c0b,0x390d0c,0x380d0d,0x380c0d,0x380c0e,0x370c0f,0x370c10,0x360c11,0x360c12,0x360c13,0x360b13,0x350b14,0x350b15,0x350b16,0x350b17,0x340b18,0x340b19,0x340b1a,0x340a1b,0x20000b340a1c,0x330a1c,0x110003330a1d,0x320015330a1e,0x450022330a1f,0x4a0024330920,0x54002d330a20,0x610036330a21,0x650034330922,0x70003b330923,0x7a0041330924,0x840047330925,0x8d004b330926,0x850042330826,0x8d0046330827,0x96004a330828,0x9e004d330829,0xa6005133082a,0xa4004933072b,0xb6005834082b,0xbd005a34082c,0xb3004f34072c,0xba005134072d,0xc1005234072e,0xc8005535072e,0xce005735072f,0xd40058350730,0xca004c350630,0xd6004e360631,0xdc004f360632,0xe10050360633,0xe70051370633,0xec0051370634,0xf70053380635,0xea0045380535,0xee0046380536,0xf40046390536,0xf80046390537,0xfd00473a0537,0x10100473a0538,0xf100393a0438]
  | 4 => #[0xf600393b0438,0xf9003a3b0439,0xfe003a3c0439,0x101003a3c043a,0x105003a3d043a,0x108003a3d043b,0x10c003a3e043b,0xf6002c3e033b,0xfa002c3f033b,0xfc002c3f033c,0x100002c40033c,0x102002c40033d,0x105003841033d,0xe3003841023d,0x107004f42033d,0xe5004f42023d,0xe8006143023e,0xea007044023e,0xec007d45023e,0xaf007d45013e,0xaf008946013f,0xb0009447013f,0xb0009e48013f,0x9e009e48003f,0xb000a849013f,0xa800a849003f,0xb100b14a003f,0xb900b94b003f,0xc200c24c003f,0xca00ca4d003f,0xd100d14e003f,0xd100d14e003e,0xd900d94f003e,0xe000e050003e,0xe700e751003d,0xed00ed52003d,0xed00ed52003c,0xf400f453003c,0xf400f453003b,0xfa00fa54003b,0xfa00fa54003a,0x100010055003a,0x1000100550039,0x1000100550038,0x1060106560038,0x1060106560037,0x1060106560036,0x1060106560035,0x10c010c570035,0x10c010c570034,0x10c010c570033,0x10c010c570032,0x10c010c570031,0x10c010c570030,0x10c010c57002f,0x10c010c57002e,0x10c010c57002d,0x106010656002c,0x106010656002b,0x106010656002a,0x1060106560029,0x1060106560028,0x1000100550027,0x1000100550126]
  | 5 => #[0x1000100550025,0x1000100550125,0xfa00fa540124,0xfa00fa540123,0xfa00fa540122,0xf400f4530121,0xf400f4530220,0xf000ed52021f,0xef00ed52021e,0xef00ed52021d,0xec00e751021d,0xeb00e751021c,0xea00e751021b,0xf400e050031b,0xf200e050031a,0xe400e0500219,0xeb00d94f0319,0xe900d94f0318,0xe200d14e0317,0xdf00d14e0316,0xd800ca4d0315,0xd600ca4d0314,0xda00ca4d0414,0xd200c24c0413,0xcf00c24c0412,0xc900b94b0412,0xc600b94b0411,0xbd00b14a0410,0xbb00b14a040f,0xb400a849040f,0xb100a849040e,0xae00a849040d,0xa4009e48040c,0xa6009e48050c,0x9b009447050b,0x98009447050a,0x90008946050a,0x8d0089460509,0x8a0089460508,0x80007d450508,0x730070440507,0x710070440606,0x610061430605,0x610061430604,0x50004f420604,0x4f004f420603,0x380038410602,0x380038410601,0x400600,0x3f0600,0x3f0700,0x3e0701,0x3d0701,0x3d0702,0x3c0703,0x3b0704,0x3b0705,0x3a0705,0x3a0806,0x390807,0x390708,0x380808,0x380809,0x37080a]
  | 6 => #[0x36080b,0x36080c,0x35080c,0x35080d,0x34090d,0x34090e,0x33090f,0x330910,0x320910,0x320911,0x310912,0x300913,0x300a14,0x2f0a14,0x2f0915,0x2e0a15,0x2e0a16,0x2d0a17,0x2c0a18,0x2c0a19,0x2b0a19,0x2b0a1a,0x2b0b1a,0x2a0b1b,0x2a0b1c,0x290b1c,0x290b1d,0x280b1e,0x270b1f,0x270b20,0x260b21,0x250b21,0x250c22,0x240c23,0x240c24,0x230c24,0x230c25,0x220c26,0x210d27,0x200c28,0x200d28,0x200d29,0x1f0d29,0x1f0d2a,0x1f0d2b,0x1e0d2c,0x1e0e2c,0x1d0e2d,0x1d0e2e,0x1d0e2f,0x1c0e2f,0x1c0e30,0x1c0e31,0x1b0e31,0x1800031b0f32,0x4200151b0f33,0x5a00241b0f34,0x4800181a0f34,0x5f00261a0f35,0x6c00311a1035,0x7e003c1a1036,0x7200321a0f36,0x8d00461a1037,0x9b004f1a1038]
  | 7 => #[0xa800571a1039,0xb100601a1139,0xbd00681a113a,0xc9006f1a113b,0xd400751a113c,0xdb007d1a123c,0xe200821b123c,0xec00881b123d,0x103009a1c133e,0xfc00921c123e,0x109009e1d133e,0x11200a31d133f,0x11800a71e133f,0x11e00ae1e143f,0x12300b21f143f,0x12800b620143f,0x12d00b921143f,0x13800c422153f,0x13d00c723153f,0x14100cb24153f,0x14600ce25153f,0x13e00ca25153e,0x14800d526163e,0x14d00d827163e,0x15100db28163e,0x14900d728163d,0x14e00db29163d,0x15200e129173d,0x15700e42a173d,0x14b00da2a163c,0x14f00e12a173c,0x15400e42b173c,0x15800e72c173c,0x15100e42c173b,0x15500e72d173b,0x15900ed2d183b,0x15600ed2e183a,0x15b00f02f183a,0x15300ed2f1839,0x15800f0301839,0x15500f0311838,0x15200f0321837,0x15500f6321937,0x15a00f9331937,0x15200f5331936,0x15700f9341936,0x15000f5341935,0x15400f9351935,0x14d00f5351934,0x15100f8361934,0x14a00f5361933,0x15200fe371a33,0x14b00fa371a32,0x14f00fe381a32,0x14800fa381a31,0x14d00fe391a31,0x14600fa391a30,0x13f00f7391a2f,0x14300fa3a1a2f,0x13c00f73a1a2e,0x14100fa3b1a2e,0x13d00fb3b1b2d,0x13b00fb3c1b2c,0x13400f73c1b2b]
  | 8 => #[0x13200f73d1b2a,0x12b00f43d1b29,0x13000f83e1b29,0x12900f43e1b28,0x12400f33e1c27,0x12900f83f1c27,0x12200f33f1c26,0x11c00ef3f1c25,0x11a00f0401c24,0x11300eb401c23,0x10d00e7401c22,0x10b00e7411c21,0x10d00e9411d21,0x10600e5411d20,0xff00e0411d1f,0xf800db411d1e,0xfe00e0421d1e,0xf700db421d1d,0xf000d7421d1c,0xea00d2421d1b,0xe300cd421d1a,0xde00ca421e19,0xd700c4421e18,0xd000bf421e17,0xd000c0431e16,0xc900bb431e15,0xc300b5431e14,0xbc00b0431e13,0xb600ab431e12,0xb700ac431f12,0xb000a6431f11,0xaa00a1431f10,0xa3009b431f0f,0x9b0093421f0f,0x94008d421f0e,0x8d0087421f0d,0x870081421f0c,0x80007b421f0b,0x790076421f0a,0x7a007642200a,0x730070422009,0x6d006a422008,0x590057412007,0x520050412006,0x4b004a412005,0x440043412004,0x3e003e412003,0x240023402003,0x190019402002,0xe000e402101,0x402100,0x3f2100,0x3f2101,0x3e2102,0x3e2103,0x3d2104,0x3d2205,0x3c2206,0x3c2207,0x3b2207,0x3b2208,0x3a2209,0x3a220a,0x39220b]
  | 9 => #[0x39220c,0x38220d,0x38230d,0x38230e,0x37230f,0x362310,0x362311,0x352312,0x342313,0x342314,0x332315,0x332415,0x322416,0x322417,0x312417,0x312418,0x302419,0x2f002230241a,0x2f241a,0x3100232f241b,0x3500262e241c,0x2d241c,0x3d002d2d251d,0x4200312c251e,0x5500422c241f,0x4600342b251f,0x5d00492b2520,0x4b00382a2520,0x61004c2a2521,0x50003c292521,0x65004f292522,0x6a0053282523,0x6f0056272524,0x74005a262525,0x7c0061252626,0x810065242627,0x920073242628,0x870069232628,0x970077232629,0x8c006d222629,0x9c007b22262a,0xa1007e21262b,0x97007520262b,0xa6008220262c,0xa9008620272c,0xaf008a1f272d,0xb4008d1e272e,0xba00911d272f,0xb100891c272f,0xbf00951c2730,0xb7008e1b2730,0xc500991b2731,0xbd00921a2731,0xce00a11a2832,0xd400a5192833,0xd100a1192733,0xda00a9182834,0xd200a2172834,0xe000ad172835,0xe600b1162836,0xf200bb162837,0xeb00b5152837,0xef00b9152937,0xfb00c3152938]
  | 10 => #[0xf500bd142938,0x10100c7142939,0xfb00c1132939,0x10700cb13293a,0x11300d413293b,0x10d00ce12293b,0x11100d3122a3b,0x11900d712293c,0x11c00dc122a3c,0x11700d6112a3c,0x12300df112a3d,0x11d00da102a3d,0x12900e3102a3e,0x12c00e7102b3e,0x13700f0102b3f,0x13b00f4102c3f,0x12f00eb102c3e,0x13200ef102d3e,0x12700e6102d3d,0x12c00eb112d3d,0x12100e2112d3c,0x12600e7122d3c,0x12900eb122e3c,0x11d00e2122e3b,0x12300e7132e3b,0x11700de132e3a,0x11100d9142e39,0x10b00d5152e38,0x10500d1162e37,0x10800d5162f37,0x10e00da172f37,0x10200d0172f36,0x10800d6182f36,0xfc00cc182f35,0x10200d2192f35,0xf600c8192f34,0xfc00ce1a2f34,0xf000c41a2f33,0xf600ca1b2f33,0xf100c61c2f32,0xe400bc1c2f31,0xe700bf1c3031,0xee00c51d3031,0xe800c11e3030,0xdb00b61e302f,0xe200bd1f302f,0xdd00b920302e,0xd800b521302d,0xd200b122302c,0xcd00ad23302b,0xc800aa24302a,0xbd00a1243129,0xc500a8253129,0xbe00a2263028,0xc000a5263128,0xb30099263127,0xae0095273126,0xa90092283125,0xa5008e293124,0xa0008b2a3123,0x9c00872b3122,0x8d007a2b3121,0x9800842c3121,0x8900772c3120]
  | 11 => #[0x9400812d3120,0x8500742d311f,0x8700762d321f,0x8300732e321e,0x7f00702f321d,0x6f00612f321c,0x7c006e30321c,0x6c005f30321b,0x69005c31321a,0x66005a323219,0x530049323218,0x510047333217,0x500046343216,0x380030343215,0x4e0046353215,0x3a0032353314,0x3a0033363313,0x13000d363212,0x170012363312,0x1c0016373311,0x21001c383310,0x38330f,0x39330e,0x39330d,0x3a330c,0x3a330b,0x3b330a,0x3b3309,0x3c3308,0x3c3307,0x3c3407,0x3d3406,0x3d3305,0x3d3404,0x3e3404,0x3e3403,0x3e3402,0x3f3401,0x3f3400,0x403400,0xf000f403401,0x1b001b403402,0x270026403403,0x310031403404,0x4e004e413505,0x560055413506,0x5e005c413407,0x5e005d413507,0x660064413508,0x6e006c413509,0x76007441350a,0x7e007b41350b,0x86008341350c,0x8e008a41350d,0x96009241350e,0x9e009941350f,0xa600a1413510,0xae00a8413511,0xb600af413512,0xbe00b6413513,0xc600bd413514,0xce00c5413615,0xd600cc413616,0xde00d3413617]
  | 12 => #[0xd800cd403617,0xe000d4403618,0xe800db403619,0xf000e240361a,0xf700e940361b,0xff00ef40361c,0xf900ea3f361c,0x10100f13f361d,0x10900f73f361e,0x11100fe3f361f,0x10b00f93e361f,0x11300ff3e3620,0x11b01063e3621,0x11e01083d3622,0x126010e3d3623,0x12701103d3723,0x12a01123c3724,0x13201183c3725,0x135011a3b3726,0x13e01213b3727,0x14601273b3728,0x14101233a3728,0x149012a3a3729,0x14d012c39372a,0x155013239372b,0x150012e38372b,0x159013538372c,0x154013037372c,0x15d013737372d,0x165013d37372e,0x161013936372e,0x169014036372f,0x165013c35372f,0x16f0144353830,0x1730147343831,0x1710145343731,0x1770149333832,0x17c014c323833,0x180014f313834,0x1850152303835,0x18901542f3836,0x18501512e3836,0x18e01572e3837,0x18a01532d3837,0x193015a2d3838,0x18f01562c3838,0x198015d2c3839,0x19401592b3839,0x199015c2a383a,0x197015b29393a,0x19e015f29383b,0x19c015e28393b,0x1a2016127393c,0x19e015e26393c,0x19a015b25393c,0x1a3016125393d,0x19f015e24393d,0x19b015a23393d,0x1a5016123393e,0x1a1015e22393e,0x19d015a21393e,0x199015720393e,0x1a3015d20393f,0x19f015a1f393f]
  | 13 => #[0x19b01561e393f,0x19d01591e3a3f,0x19701531d393f,0x19901561d3a3f,0x19501521c3a3f,0x191014f1b3a3f,0x18d014b1a3a3f,0x1890147193a3f,0x17f013f193a3e,0x17a013c183a3e,0x1700134183a3d,0x16b0130173a3d,0x1610127173a3c,0x156011f173a3b,0x1580121173b3b,0x14d0119173b3a,0x14b0116173a3a,0x1420110173b39,0x1370107173b38,0x12b00fd173b37,0x12500f8183b36,0x11900ee183b35,0x10d00e4183b34,0x10600df193b33,0xfa00d5193b32,0xf300d01a3b31,0xe600c41a3b30,0xed00cb1b3b30,0xe000bf1b3b2f,0xd900ba1c3b2e,0xcb00ae1c3b2d,0xd300b51d3b2d,0xc500a81d3b2c,0xcc00b01e3b2c,0xbe00a31e3b2b,0xb8009e1f3b2a,0xa800901f3b29,0xb10098203b29,0xa1008a203b28,0x9b0084213b27,0x94007f223b26,0x8f007b233c25,0x7b0068233b24,0x870073243b24,0x760064243c23,0x6f005e253c22,0x6c005b253b22,0x590048253c21,0x670057263c21,0x600051273c20,0x53003b273c1f,0x500039283c1e,0x4d0036293c1d,0x490034293c1c,0x4900342a3c1c,0x4600312a3c1b,0x42002f2b3c1a,0x3e002c2b3c19,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3100232e3c16,0x2d00202e3c15,0x2d00202f3c15]
  | 14 => #[0x28001c2f3c14,0x28001c303c14,0x230018303c13,0x1d0015313c12,0x170010323c11,0x11000c323c10,0x11000c333c10,0xa0007333c0f,0x30002343c0e,0x343c0d,0x353c0d,0x353c0c,0x363c0c,0x363c0b,0x373c0a,0x383c09,0x383c08,0x393c08,0x393c07,0x3a3c06,0x3a3c05,0x3b3c05,0x3b3c04,0x3c3c03,0x3d3c02,0x3d3c01,0x3e3c01,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x660065433c04,0x6b006b433c05,0x7c007b443c06,0x820081443c07,0x920090453c08,0xa0009e463c09,0xa600a4463c0a,0xb400b1473c0b,0xba00b6473c0c,0xc000bd483c0c,0xc600c3483c0d,0xd300ce493c0e,0xd900d4493c0f,0xe500df4a3c10,0xeb00e54a3c11,0xf700f04b3c12,0xfd00f54b3c13,0x10801004c3c14,0x10e01054c3c15,0x119010f4d3c16,0x11f01154d3c17,0x12a011e4e3c18,0x13001244e3c19,0x13b012d4f3c1a,0x14101334f3c1b,0x14c013c503c1c,0x1520141503c1d,0x1580146503c1e,0x15c014a513c1e,0x163014f513c1f]
  | 15 => #[0x1690154513c20,0x16f0159513c21,0x173015d523c21,0x17a0162523c22,0x1800167523c23,0x187016c523c24,0x1900174533c25,0x1970179533c26,0x19e017e533c27,0x1a40183533c28,0x1ab0188533c29,0x1ae018b543c29,0x1b50190543c2a,0x1bb0195543c2b,0x1c2019a543c2c,0x1c9019e543c2d,0x1cf01a3543c2e,0x1d601a8543c2f,0x1dd01ac543c30,0x1e401b1543c31,0x1eb01b5543c32,0x1ef01b7533c33,0x1f601bc533c34,0x1fd01c0533c35,0x20401c4533c36,0x20101c2523c36,0x20801c6523c37,0x20f01cb523c38,0x20d01c8513c38,0x21401cd513c39,0x21801cf503c3a,0x21d01d14f3c3b,0x22201d34e3c3c,0x21f01d14d3c3c,0x22601d54d3c3d,0x22401d34c3c3d,0x22b01d74c3c3e,0x22901d54b3c3e,0x22601d34a3c3e,0x22401d1493c3e,0x22b01d5493c3f,0x22701d0483b3f,0x22901d3483c3f,0x22501ce473b3f,0x22401cf463c3f,0x22201cc463b3f,0x21f01ca453b3f,0x21d01c8443b3f,0x21a01c6433b3f,0x21801c4423b3f,0x21501c2413b3f,0x21201c0403b3f,0x20b01bb403b3e,0x20801b83f3b3e,0x20501b63e3b3e,0x20101b33d3b3e,0x1fa01af3d3b3d,0x1f601ac3c3b3d,0x1f301a93b3b3d,0x1eb01a43b3b3c,0x1e801a13a3b3c,0x1dd0199393b3b,0x1d90196383b3b,0x1d10191383b3a]
  | 16 => #[0x1ce018e373b3a,0x1c60188373b39,0x1c20185363b39,0x1ba017f363b38,0x1b5017a353a38,0x1ae0176353b37,0x1a4016e353a36,0x1a0016b343a36,0x1980164343a35,0x1940161333a35,0x18b015a333a34,0x1830154333a33,0x17f0150323a33,0x176014a323a32,0x169013f313a31,0x1600138313a30,0x1570131313a2f,0x14e012a313a2e,0x14a0125303a2e,0x140011e303a2d,0x1370116303a2c,0x12e010e303a2b,0x1240106303a2a,0x11b00fe303a29,0x11100f6303a28,0x10700ee303a27,0xfd00e5303a26,0xfc00e3303926,0xf300dc303a25,0xe700d1303924,0xdd00c8303923,0xd200be303922,0xc700b4303921,0xbb00aa303920,0xc300b2313920,0xb700a731391f,0xab009c31391e,0x9f009131391d,0x92008431391c,0x9c008e32391c,0x8e008232391b,0x80007532391a,0x710066323919,0x600056323918,0x6e0064333918,0x5d0054333917,0x480040333916,0x2c0025333915,0x46003e343915,0x2a0023343914,0x10000b343913,0x90006343813,0xa0007353912,0x40003353911,0x353810,0x363810,0x36380f,0x37380e,0x37380d,0x38380c,0x38380b,0x39380a,0x393809,0x3a3808]
  | 17 => #[0x3a3807,0x3b3807,0x3b3806,0x3b3805,0x3c3805,0x3c3804,0x3d3803,0x3d3802,0x3e3801,0x3e3800,0x3f3700,0x3f3800,0x403800,0xf000f403701,0x3a003a413702,0x400040413703,0x520052423703,0x580057423704,0x6b006a433705,0x710070433706,0x7c007b443706,0x810080443707,0x91008f453708,0x970095453709,0xa500a246370a,0xab00a846370b,0xb200af47370b,0xb800b547370c,0xc500c148370d,0xcb00c648370e,0xd100cd49370e,0xd700d249370f,0xdd00d84a370f,0xe300dd4a3710,0xef00e84b3711,0xee00e84b3611,0xf400ed4b3612,0xff00f74c3613,0x10a01014d3614,0x11001064d3615,0x115010b4e3615,0x11b01104e3616,0x12001154f3616,0x126011a4f3617,0x1300123503618,0x1360128503619,0x140013151361a,0x144013552361a,0x14a013a52361b,0x154014253361c,0x15a014753361d,0x164014f54361e,0x16d015855361f,0x1770160563620,0x176015e563520,0x17c0163563521,0x186016b573522,0x18f0172583523,0x198017a593524,0x19e017e593525,0x1a801855a3526,0x1b1018c5b3527,0x1ba01935c3528,0x1c001975c3529]
  | 18 => #[0x1c3019a5d3529,0x1c9019d5d352a,0x1cc01a05e352a,0x1d201a45e352b,0x1d101a25e342b,0x1db01aa5f352c,0x1e001ac5f342d,0x1e301ae60342d,0x1e901b260342e,0x1f201b761342f,0x1f801bb613430,0x1fb01bd623430,0x20101c0623431,0x20901c5633432,0x21201ca643433,0x21801cd643434,0x21701ca643334,0x22101d2653435,0x22001cf653335,0x22601d1653336,0x22801d3663336,0x22e01d5663337,0x23701d9673338,0x23d01db673339,0x24301dd67333a,0x24601df68333a,0x24401db68323a,0x24c01e168333b,0x24a01dd68323b,0x25001df68323c,0x25601e068323d,0x25d01e268323e,0x25b01dd68313e,0x26101df68313f,0x25f01de67313f,0x25d01dd66313f,0x25b01d866303f,0x25901d765303f,0x25601d664303f,0x25001d464303e,0x24e01d363303e,0x24c01d262303e,0x24101cb612f3d,0x23f01ca602f3d,0x23601c65f2f3c,0x23401c55e2f3c,0x22e01c35e2f3b,0x22b01c25d2f3b,0x22201be5c2f3a,0x22101ba5c2e3a,0x21e01b85b2e3a,0x21801b65b2e39,0x21501b45a2e39,0x20f01b25a2e38,0x20c01b0592e38,0x20a01af582e38,0x20301ac582e37,0x1fa01a7572e36,0x1f801a5562e36,0x1f101a2562e35,0x1f0019f562d35,0x1ed019d552d35,0x1e7019a552d34,0x1e40198542d34]
  | 19 => #[0x1dd0195542d33,0x1db0193532d33,0x1d4018f532d32,0x1d1018d522d32,0x1cb018a522d31,0x1c10184512d30,0x1be0181502d30,0x1b8017d502d2f,0x1ad01744f2c2e,0x1a601714f2c2d,0x1a3016e4e2c2d,0x19901674d2c2c,0x19301634d2c2b,0x19001604c2c2b,0x189015c4c2c2a,0x18301584c2c29,0x17f01544b2c29,0x175014d4a2c28,0x16e01484a2c27,0x16701424a2b26,0x163013e492b26,0x15c013a492b25,0x1520131482b24,0x1470129472b23,0x1400124472b22,0x135011b462b21,0x12f0115462b20,0x123010c452b1f,0x11d0107452b1e,0x1150100452a1d,0x11000fb442a1d,0x10900f6442a1c,0x10200f0442a1b,0xf600e5432a1a,0xef00df432a19,0xe800da432a18,0xe200d4422a18,0xdb00ce422a17,0xd400c8422a16,0xd300c7422916,0xcd00c2422a15,0xbf00b5412a14,0xb700ad412913,0xaf00a7412912,0xa800a0412911,0xa00099412910,0x980091402910,0x90008940290f,0x87008240290e,0x7f007b40290d,0x77007340290c,0x6f006b40290b,0x6e006b40280b,0x66006340280a,0x5600533f280a,0x4c00493f2809,0x41003f3f2808,0x3400333f2807,0x2600253f2806,0x1200113f2805,0x3f2804,0x3f2803,0x3f2703,0x3f2802]
  | 20 => #[0x3f2801,0x3f2701,0x3f2200,0x402200,0xe000e402201,0x1a0019402202,0x240024402203,0x2e002d402204,0x370036402205,0x40003f402206,0x40003f402106,0x490047402107,0x52004f402108,0x5a0057402109,0x62005f40210a,0x76007241210b,0x7e007941210c,0x85007f41210d,0x8c008641210e,0x8c008541200e,0x9c009442200f,0xa2009a422010,0xa900a0422011,0xb000a6422012,0xbe00b2432013,0xc500b8432014,0xcb00bd432015,0xd800c9442016,0xd700c7441f16,0xdd00cc441f17,0xe400d1441f18,0xea00d7451f18,0xf000dc451f19,0xf600e0451f1a,0x10200ea461f1b,0x10800ee461f1c,0x11300f7471f1d,0x11800f9471e1e,0x11c00fe481e1e,0x1220101481e1f,0x1280105481e20,0x133010d491e21,0x13d01144a1e22,0x14301184a1e23,0x14d011f4b1e24,0x14b011b4b1d24,0x15501224c1d25,0x15b01244c1d26,0x164012a4d1d27,0x16e012f4e1d28,0x17401324e1d29,0x17701344f1d29,0x17d01374f1d2a,0x186013b501d2b,0x1840136501c2b,0x18a0138501c2c,0x18d013a511c2c,0x193013b511c2d,0x196013d521c2d,0x19c013e521c2e,0x19f0140531c2e,0x1a40141531c2f,0x1ad0144541c30,0x1ae013e551b30]
  | 21 => #[0x1b3013f551b31,0x1bc0140561b32,0x1c40141571b33,0x1cc0142581b34,0x1d40143591b35,0x1d2013a591a35,0x1da013b5a1a36,0x1dc013b5b1a36,0x1e2013b5b1a37,0x1e9013b5c1a38,0x1ec013b5d1a38,0x1f1013b5d1a39,0x1f4013b5e1a39,0x1f101325e1939,0x1f601325e193a,0x1f801385f193a,0x200013d60193b,0x202014161193b,0x207014161193c,0x209014662193c,0x206014662183c,0x20d014b63183d,0x20f015064183d,0x214015064183e,0x216015465183e,0x213015465173e,0x215015966173e,0x21c015e67173f,0x218015e67163f,0x21e016268173f,0x21a016268163f,0x21c016669163f,0x218016669153f,0x21a016b6a153f,0x216016b6a153e,0x212016b6a143e,0x20e016b6a143d,0x20a016b6a143c,0x203016669133c,0x1ff016669133b,0x1fb016669133a,0x1f7016669123a,0x1f9016268133a,0x1f10162681239,0x1ea015e671238,0x1e6015e671237,0x1e00159661137,0x1dc0159661136,0x1d80159661135,0x1d50154651135,0x1cf0150641134,0x1cb0150641133,0x1c4014b631132,0x1c0014b631032,0x1ba0146621031,0x1b60146621030,0x1b30141611030,0x1af014161102f,0x1a9013d600f2f,0x1a8013d60102e,0x19e01385f0f2d,0x19a01385f0f2c,0x19701325e0f2c,0x19301325e0f2b]
  | 22 => #[0x190012d5d0f2b,0x18c012d5d0f2a,0x18401285c0f29,0x18101285c0e29,0x17a01235b0e28,0x173011d5a0e27,0x16f011d5a0e26,0x16b0118590e26,0x1670118590e25,0x1600112580e24,0x15c0112580e23,0x158010c570e23,0x152010c570d22,0x14e0106560d22,0x14a0106560d21,0x1420100550d20,0x13a00fa540d1f,0x13200f4530d1e,0x13000f4530c1e,0x12e00f4530d1d,0x12600ed520d1c,0x12000ed520c1b,0x11b00e7510c1b,0x11700e7510c1a,0x11300e0500c1a,0x10f00e0500c19,0x10a00d94f0c19,0x10600d94f0c18,0xfd00d14e0c17,0xf900d14e0c16,0xf700d14e0b16,0xee00ca4d0b15,0xe500c24c0b14,0xe100c24c0b13,0xdb00b94b0b13,0xd700b94b0b12,0xcd00b14a0b11,0xc300a8490b10,0xbf00a8490b0f,0xb8009e480b0f,0xb3009e480a0e,0xa80094470a0d,0xa40094470a0c,0x980089460a0b,0x950089460a0a,0x88007d450a09,0x87007d450909,0x7a0072440a08,0x760070440a07,0x660061430906,0x630061430905,0x550051420905,0x51004f420904,0x4f004f420903,0x3a0039410903,0x380038410902,0xb000b400901,0xb000b400801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3e0802,0x3d0803]
  | 23 => #[0x3d0703,0x3d0804,0x3c0805,0x3c0705,0x3b0706,0x3b0707,0x3a0708,0x3a0709,0x39070a,0x39070b,0x39060b,0x39060c,0x38060d,0x38060e,0x37060f,0x370610,0x360611,0x360612,0x360613,0x360513,0x350514,0x350515,0x350516,0x350517,0x340518,0x340418,0x340419,0x34041a,0x34041b,0x34041c,0x33041c,0x33041d,0x33041e,0x33041f,0x330320,0x330321,0x330322,0x330323,0x330324,0x330224,0x150001330325,0x2d0006330326,0x330226,0x330227,0x100000330228,0x290004330229,0x37000633022a,0x33012b,0x34012b,0x14000034012c,0x26000234012d,0x32000334012e,0x35002e,0x4b000735012f,0x510007350130,0x350030,0x360031,0x360032,0x360033,0x370033,0x370034,0x380035,0x380036,0x390036]
  | 24 => #[0x390037,0x3a0037,0x3a0038,0x3b0038,0x3b0039,0x3c0039,0x3c003a,0x3d003a,0x3d003b,0x3e003b,0x3f003b,0x3f003c,0x40003c,0x40003d,0x38003841003d,0x4f004f42003d,0x61006143003e,0x70007044003e,0x7d007d45003e,0x89008946003f,0x94009447003f,0xe000e050013e,0xe700e751013d,0xed00ed52013d,0xed00ed52013c,0xf400f453013c,0xf400f453023b,0xfa00fa54023b,0xfa00fa54023a,0x100010055023a,0x1000100550239,0x1240100550339,0x1000100550238,0x1240100550338,0x1250106560338,0x1250106560337,0x1240106560336,0x1420106560435,0x144010c570435,0x143010c570434,0x142010c570433,0x140010c570432,0x13f010c570431,0x151010c570531,0x14f010c570530,0x14d010c57052f,0x14b010c57052e,0x149010c57052d,0x154010c57062d,0x14e010656062c,0x14c010656062b,0x149010656062a,0x1460106560629,0x1440106560628,0x13d0100550627,0x1440100550727,0x1410100550726,0x13e0100550725,0x13700fa540724,0x13400fa540723,0x13500fa540822,0x12e00f4530821,0x12a00f4530721,0x12b00f4530820]
  | 25 => #[0x12300ed52081f,0x12000ed52081e,0x11c00ed52081d,0x11800e751081d,0x11400e751081c,0x11400e751091b,0x10f00e050091b,0x10c00e050091a,0x10800e0500919,0x10300d94f0919,0x10000d94f0918,0xf700d14e0917,0xf400d14e0916,0xf600d14e0a16,0xed00ca4d0a15,0xe700ca4d0914,0xe900ca4d0a14,0xe000c24c0a13,0xdc00c24c0a12,0xd600b94b0a12,0xd200b94b0a11,0xc800b14a0a10,0xc500b14a0a0f,0xbb00a8490b0e,0xb800a8490b0d,0xad009e480b0c,0xa10094470b0b,0x9e0094470b0a,0x950089460b0a,0x920089460b09,0x8e0089460b08,0x85007d450b08,0x770071440b07,0x730070440c06,0x640061430c05,0x610061430c04,0x520050420c04,0x4f004f420c03,0x380038410c02,0x380038410c01,0x400d00,0x3f0d00,0x3f0c00,0x3e0d01,0x3d0d01,0x3d0d02,0x3c0d03,0x3b0d04,0x3b0d05,0x3a0e05,0x3a0e06,0x390e07,0x390e08,0x380e08,0x380e09,0x370e0a,0x360e0b,0x360e0c,0x350e0c,0x350e0d,0x340f0d,0x340f0e,0x330f0f,0x330f10]
  | 26 => #[0x320f10,0x320f11,0x310f12,0x300f13,0x301014,0x2f1014,0x2f0f15,0x2e1015,0x2e1016,0x2d1017,0x2c1018,0x2c1019,0x2b1019,0x2b101a,0x2b111a,0x2a111b,0x2a111c,0x29111c,0x29111d,0x28111e,0x27111f,0x271120,0x261121,0x251121,0x251222,0x241223,0x241224,0x231224,0x231225,0x221226,0x211327,0x201228,0x201328,0x201329,0x1f1329,0x1f132a,0x1f132b,0x1e132c,0x1e142c,0x1d142d,0x2b000e1d142e,0x4c00231d142f,0x3500131c142f,0x5200271c1430,0x6800371c1431,0x59002a1b1431,0x7700421b1532,0x88004f1b1533,0x97005a1b1534,0x8c00511a1534,0x9b005c1a1535,0xa900661a1536,0xb0006d1a1636,0xbd00761a1637,0xc9007f1a1638,0xd500871a1639,0xdb008d1a1739,0xe600951a173a,0xe0008e1a163a,0xf1009c1a173b,0xfb00a21a173c,0x10100a91a183c,0x10700ae1b183c,0x11100b41b183d]
  | 27 => #[0x12000be1c183e,0x12500c41c193e,0x12a00c81d193e,0x13300cd1d193f,0x13800d11e193f,0x13d00d51f193f,0x14200db1f1a3f,0x14700df201a3f,0x14b00e2211a3f,0x15000e6221a3f,0x15500e9231a3f,0x15900ef231b3f,0x15d00f2241b3f,0x16200f6251b3f,0x15900f1251b3e,0x15e00f5261b3e,0x16200f8271b3e,0x16600fe271c3e,0x16a0101281c3e,0x16200fd281c3d,0x1670100291c3d,0x16b01032a1c3d,0x16300ff2a1c3c,0x16701022b1c3c,0x16f010b2c1d3c,0x16701072c1d3b,0x16c010a2d1d3b,0x168010a2e1d3a,0x16c010d2f1d3a,0x16501092f1d39,0x169010c301d39,0x1690110311e38,0x1650110321e37,0x16a0113331e37,0x162010f331e36,0x1660112341e36,0x15f010e341e35,0x1630112351e35,0x15c010e351e34,0x15e0112351f34,0x1630116361f34,0x15b0112361f33,0x1600115371f33,0x1580111371f32,0x15d0115381f32,0x1550110381f31,0x15a0114391f31,0x1530110391f30,0x14b010c391f2f,0x14e010f39202f,0x15201133a202f,0x14b010f3a202e,0x14f01133b202e,0x148010e3b202d,0x146010e3c202c,0x13e01093c202b,0x13c01093d202a,0x13701073d2129,0x13c010c3e2129,0x13501073e2128,0x12d01023e2127,0x13201073f2127,0x12b01023f2126,0x12400fd3f2125]
  | 28 => #[0x12300fd402124,0x11c00f8402123,0x11d00fb402223,0x11600f6402222,0x11400f5412221,0x10d00f0412220,0x10600eb41221f,0xff00e641221e,0x10400ea42221e,0xfd00e542221d,0xf700e042221c,0xf800e242231c,0xf100dc42231b,0xea00d742231a,0xe300d1422319,0xdc00cc422318,0xd500c6422317,0xd400c6432316,0xce00c1432315,0xc800bc432414,0xc100b6432413,0xba00b1432412,0xb300ab432411,0xad00a5432410,0xa6009f43240f,0x9e009742240f,0x97009142240e,0x90008b42240d,0x89008442240c,0x8a008542250c,0x83007f42250b,0x7b007842240a,0x7c007842250a,0x750072422509,0x6e006c422508,0x5a0058412507,0x530052412506,0x4c004b412505,0x450044412504,0x3f003e412503,0x240024402503,0x1a001a402502,0xe000e402601,0x402600,0x3f2600,0x3f2601,0x3e2602,0x3e2603,0x3d2604,0x3d2705,0x3c2706,0x3c2707,0x3b2707,0x3b2708,0x3a2709,0x3a270a,0x39270b,0x39270c,0x38270d,0x38280e,0x37280f,0x37270f,0x362810,0x362811]
  | 29 => #[0x352812,0x342813,0x342814,0x332815,0x322816,0x14000b322817,0x312817,0x312917,0x1e0014312918,0x210016302919,0x42003530291a,0x26001a2f291a,0x4500372f291b,0x49003a2e291c,0x3000222d291c,0x4d003d2d291d,0x5100402c291e,0x6600532c291f,0x5500442b291f,0x6c00592b2a20,0x5d004b2a2a20,0x6e005a2a2921,0x62004f292a21,0x750060292a22,0x7a0064282a23,0x7f0067272a24,0x84006b262a25,0x89006f252a26,0x8e0073242a27,0x9e0081242a28,0x97007a232b28,0xa60088232b29,0x9c007f222b29,0xab008c222b2a,0xb0008f212b2b,0xa70087202b2b,0xb60093202b2c,0xbb00981f2b2d,0xc1009c1e2b2e,0xc600a01d2b2f,0xbe00981c2b2f,0xcf00a71c2c30,0xc700a01b2c30,0xd500ab1b2c31,0xcd00a41a2c31,0xdb00af1a2c32,0xe100b4192c33,0xe700b8182c34,0xe000b1172c34,0xed00bc172c35,0xf300c0162c36,0xf600c4162d36,0x10200ce162d37,0xfc00c8152d37,0x10800d2152d38,0x10200cc142d38,0x10e00d6142d39,0x10800d0132d39,0x11400da132d3a,0x12000e3132d3b,0x11a00de122d3b,0x12400e6112e3c,0x12f00ef112e3d,0x12a00ea102e3d]
  | 30 => #[0x13600f3102e3e,0x13900f7102f3e,0x14400ff102f3f,0x147010310303f,0x13c00fa10303e,0x13e00fe10313e,0x13300f510313d,0x13800fa11313d,0x12d00f111313c,0x13200f512313c,0x12600ec12313b,0x12900f012323b,0x12e00f513323b,0x12300eb13323a,0x11c00e7143239,0x11600e3153238,0x11000de163237,0x11600e4173237,0x10a00da173236,0x11200e2183336,0x10600d9183335,0x10a00db193235,0x10000d4193334,0x10600da1a3334,0xfa00d01a3333,0x10000d61b3333,0xfb00d21c3332,0xee00c71c3331,0xf500cd1d3331,0xef00c91e3330,0xe300bf1e332f,0xe900c51f332f,0xe400c120332e,0xe100bf21342d,0xd900b922332c,0xdb00bb22342c,0xd600b723342b,0xd000b324342a,0xc400a8243429,0xcb00b0253429,0xc600ac263428,0xb900a0263427,0xb4009c273426,0xaf0098283425,0xaa0095293424,0xa600912a3423,0xa800932a3523,0xa300902b3522,0x9300812b3421,0x9f008c2c3521,0x91007f2c3520,0x9b00892d3520,0x8c007c2d351f,0x8800792e351e,0x8400762f351d,0x7500672f351c,0x81007330351c,0x71006430351b,0x6e006231351a,0x6b0060323519,0x59004f323518,0x57004d333517,0x55004c343516,0x3f0037343515]
  | 31 => #[0x55004d353615,0x400038353614,0x3f0039363613,0x21001c363612,0x24001e373611,0x270022383610,0x38360f,0x39360e,0x39360d,0x3a360c,0x3a360b,0x3b360a,0x3b3609,0x3c3608,0x3c3607,0x3d3606,0x3d3605,0x3d3704,0x3e3704,0x3e3703,0x3e3702,0x3f3701,0x403700,0x1c001c403702,0x270027403703,0x320031403704,0x4f004e413705,0x570055413706,0x5f005d413707,0x670065413708,0x6f006d413709,0x77007441370a,0x7f007c41380b,0x87008441380c,0x87008441370c,0x90008c41380d,0x98009341380e,0xa0009b41380f,0xa800a2413810,0xb000aa413811,0xb800b1413812,0xc000b8413813,0xc800bf413814,0xcf00c6413815,0xd700ce413816,0xdf00d5413817,0xd900cf403817,0xe100d6403818,0xe900dd403819,0xf100e440381a,0xf900eb40381b,0x10100f240381c,0xfb00ec3f381c,0x10400f43f391d,0x10c00fb3f391e,0x10b00fa3f381e,0x11401013f391f,0x10e00fc3e391f,0x11601033e3920,0x11e010a3e3921,0x121010c3d3922,0x12901123d3923,0x12c01143c3924,0x134011b3c3925]
  | 32 => #[0x138011d3b3926,0x14001243b3927,0x148012b3b3928,0x14301263a3928,0x14c012d3a3929,0x14f012f39392a,0x157013639392b,0x153013138392b,0x15b013838392c,0x157013437392c,0x15f013a37392d,0x168014137392e,0x165013f363a2e,0x16d0145363a2f,0x16c014436392f,0x1690141353a2f,0x1710148353a30,0x176014b343a31,0x17a014d333a32,0x1830153313a34,0x1880156303a35,0x18d01592f3a36,0x18901552e3a36,0x192015c2e3a37,0x18e01582d3a37,0x197015f2d3a38,0x193015b2c3a38,0x19c01622c3a39,0x198015e2b3a39,0x19d01612a3a3a,0x199015e293a3a,0x1a20164293a3b,0x19e0161283a3b,0x1a40164273a3c,0x1a20163263b3c,0x1a00161263a3c,0x19e0160253b3c,0x1a70166253b3d,0x1a30163243b3d,0x19f0160233b3d,0x1a90166233b3e,0x1a50163223b3e,0x1a1015f213b3e,0x19d015c203b3e,0x1a70163203b3f,0x1a3015f1f3b3f,0x19f015c1e3b3f,0x19b01581d3b3f,0x19701551c3b3f,0x19301511b3b3f,0x18f014e1a3b3f,0x18b014a193b3f,0x1810142193b3e,0x17d013e183b3e,0x1720136183b3d,0x1740139183c3d,0x16e0132173b3d,0x165012d173c3c,0x163012a173b3c,0x15a0124173c3b,0x14f011b173c3a,0x1440112173c39,0x1390109173c38,0x12d0100173c37]
  | 33 => #[0x12700fb183c36,0x11b00f1183c35,0x10f00e7183c34,0x10800e2193c33,0xfc00d7193c32,0xf500d21a3c31,0xe800c71a3c30,0xef00cd1b3c30,0xe200c11b3c2f,0xdb00bc1c3c2e,0xcd00b01c3c2d,0xd500b71d3c2d,0xc700ab1d3c2c,0xce00b21e3c2c,0xc000a51e3c2b,0xba00a01f3c2a,0xaa00921f3c29,0xb3009b203c29,0xa4008c203c28,0x9d0087213c27,0x960081223c26,0x7d006a233c24,0x890076243c24,0x1ba0193543b2b,0x1c8019d543b2d,0x1d501a6543b2f,0x1dc01aa543b30,0x1e301af543b31,0x1ea01b3543b32,0x1ee01b5533b33,0x1f501ba533b34,0x1fc01be533b35,0x20201c2533b36,0x20001c0523b36,0x20701c4523b37,0x20e01c8523b38,0x20b01c6513b38,0x21201ca513b39,0x21701cc503b3a,0x21c01ce4f3b3b,0x22001d04e3b3c,0x21e01ce4d3b3c,0x22501d24d3b3d,0x22201d04c3b3d,0x22a01d44c3b3e,0x22701d24b3b3e,0x22601cf4b3a3e,0x22501d04a3b3e,0x22301cd4a3a3e,0x22101cb493a3e,0x22801cf493a3f,0x22501cd483a3f,0x22301cb473a3f,0x22001c9463a3f,0x21e01c7453a3f,0x21b01c5443a3f,0x21901c3433a3f,0x21601c1423a3f,0x21301bf413a3f,0x21101bd403a3f,0x20901b8403a3e,0x20601b63f3a3e,0x20301b33e3a3e,0x20001b13d3a3e]
  | 34 => #[0x1f801ac3d3a3d,0x1f601a93d393d,0x1f501a93c3a3d,0x1f301a73c393d,0x1f001a43b393d,0x1e8019f3b393c,0x1e5019c3a393c,0x1d9019439393b,0x1d6019138393b,0x1ce018c38393a,0x1cb018937393a,0x1c20184373939,0x1bf0180363939,0x1b7017b363938,0x1b30178353938,0x1ab0172353937,0x1a2016c353936,0x19f0168343936,0x1960162343935,0x191015c333835,0x192015f333935,0x18a0158333934,0x1880156333834,0x1800150333833,0x1730146323832,0x166013b313831,0x15d0134313830,0x154012d31382f,0x14b012631382e,0x147012130382e,0x13d011a30382d,0x134011230382c,0x12b010b30382b,0x122010330382a,0x11800fb303829,0x10d00f1303728,0x10e00f3303828,0x10500ea303827,0xf900e0303726,0xef00d7303725,0xe500ce303724,0xda00c5303723,0xcf00bb303722,0xc400b1303721,0xb800a7303720,0xc000af313720,0xb500a431371f,0xa9009931371e,0x9c008e31371d,0x8f008131371c,0x99008b32371c,0x8c007f32371b,0x7e007232371a,0x6e0063323719,0x5c0052323718,0x6a0060333618,0x58004f333617,0x43003a333616,0x23001c333615,0x410039343615,0x21001a343614,0x343613,0x353612,0x353611]
  | 35 => #[0x353610,0x363610,0x36360f,0x37360e,0x37360d,0x38360c,0x38360b,0x39360a,0x393609,0x3a3608,0x3a3508,0x3a3507,0x3b3507,0x3b3506,0x3b3505,0x3c3505,0x3c3504,0x3d3503,0x3d3502,0x3e3501,0x3e3500,0x3f3500,0x403500,0xf000f403501,0x3a003a413502,0x400040413503,0x520051423503,0x570057423404,0x6b006a433505,0x70006f433406,0x7b007a443406,0x810080443407,0x90008e453408,0x960094453409,0xa400a246340a,0xaa00a746340b,0xb200ae47340b,0xb700b447340c,0xc400c048340d,0xca00c548340e,0xd000cc49340e,0xd600d149340f,0xdc00d74a340f,0xe200dc4a3410,0xee00e74b3411,0xed00e64b3311,0xf300ec4b3412,0xff00f64c3413,0xfe00f54c3313,0x10900ff4d3314,0x10f01044d3315,0x11401094e3315,0x11a010e4e3316,0x11e01134f3316,0x12401174f3317,0x12e0121503318,0x1340125503319,0x13e012e51331a,0x142013252331a,0x148013752331b,0x152013f53331c,0x158014453331d,0x162014c54331e,0x161014b54321e]
  | 36 => #[0x16b015455331f,0x174015b563220,0x17a015f563221,0x1830167573222,0x18d016e583223,0x1960175593224,0x19c0179593225,0x1a501805a3226,0x1ae01875b3227,0x1b7018e5c3228,0x1bd01925c3229,0x1bf01925d3129,0x1c501965d312a,0x1c801985e312a,0x1ce019c5e312b,0x1d701a25f312c,0x1dd01a55f312d,0x1df01a760312d,0x1e501ab60312e,0x1ee01b061312f,0x1f401b3613130,0x1f701b5623130,0x1fc01b5623031,0x1fd01b8623131,0x20601bd633132,0x20401ba633032,0x20d01be643033,0x21301c1643034,0x21b01c5653035,0x22101c7653036,0x22401c9663036,0x22a01cb663037,0x23201ce673038,0x23101ca672f38,0x23701cc672f39,0x23d01cd672f3a,0x23f01cf682f3a,0x24501d0682f3b,0x24b01d1682f3c,0x24901cd682e3c,0x24f01ce682e3d,0x25501cf682e3e,0x25901cb682d3f,0x25701ca672d3f,0x25501c9662d3f,0x25101c3652c3f,0x24e01c2642c3f,0x24801c1642c3e,0x24601c0632c3e,0x24401bf622c3e,0x23a01b8612b3d,0x23701b7602b3d,0x22f01b45f2b3c,0x22c01b35e2b3c,0x22601b25e2b3b,0x22401b05d2b3b,0x21b01ad5c2b3a,0x21901a95c2a3a,0x21701a75b2a3a,0x21101a55b2a39,0x20e01a45a2a39,0x20801a25a2a38,0x20501a0592a38,0x203019f582a38]
  | 37 => #[0x1fd019d582a37,0x1f20195572936,0x1f40199572a36,0x1f10197562a36,0x1e90191562935,0x1e6018f552935,0x1e0018c552934,0x1dd018a542934,0x1d70187542933,0x1d40185532933,0x1ce0183532932,0x1cb0180522932,0x1c5017d522931,0x1bb0178512930,0x1ba0175512830,0x1b70172502830,0x1b0016f50282f,0x1a701694f282e,0x1a101664f282d,0x19d01634e282d,0x194015d4d282c,0x18e01594d282b,0x18901544c272b,0x18401524c282a,0x17d014f4c2829,0x17801494b2729,0x16e01424a2728,0x168013e4a2727,0x162013a4a2726,0x15e0136492726,0x1570132492725,0x14d012a482724,0x1420121472723,0x13c011d472722,0x13b011b472622,0x1300112462621,0x129010d462620,0x11e010445261f,0x11800ff45261e,0x11100fa45261d,0x10c00f544261d,0x10500f044261c,0xff00eb44261b,0xfe00e944251b,0xf100df43251a,0xeb00d9432519,0xe400d4432518,0xde00ce422518,0xd700c8422517,0xd000c2422516,0xc900bd422515,0xbb00b0412514,0xb400a9412513,0xb300a8412413,0xac00a3412512,0xa4009c412411,0x9d0095412410,0x94008d402410,0x8c008640240f,0x85007f40240e,0x7d007740240d,0x74007040240c,0x6c006840240b,0x64006140240a]
  | 38 => #[0x5400513f240a,0x4a00473f2409,0x3e003c3f2308,0x3200303f2307,0x2400223f2306,0xd000c3f2305,0x3f2304,0x3f2303,0x3f2302,0x3f2301,0x5b0059412607,0x620060412608,0x690067412609,0x71006e41260a,0x83007f42260b,0x8a008642260c,0x91008c42260d,0x98009242260e,0xa0009a43250e,0xa700a043250f,0xad00a6432510,0xb400ac432511,0xc200b8442512,0xc800be442513,0xd500ca452514,0xdc00cf452515,0xe200d4452516,0xe700d9462416,0xee00df462517,0xf500e4462518,0xf400e3462418,0xff00ed472419,0x10600f247241a,0x11100fb48241b,0x117010048241c,0x122010949241d,0x128010d49241e,0x12c01124a241e,0x13201164a241f,0x13d011e4b2420,0x13c011c4b2320,0x14201204b2321,0x14601244c2321,0x14c01284c2322,0x156012f4d2323,0x15c01334d2324,0x15f01364e2324,0x165013a4e2325,0x16f01404f2326,0x17301414f2227,0x1770144502227,0x17d0147502228,0x186014c512229,0x18a014f522229,0x18f015252222a,0x195015452222b,0x198015753222b,0x19e015953222c,0x1a1015c54222c,0x1a7015e54222d,0x1a6015a54212d,0x1a9015c55212d,0x1ae015e55212e,0x1b1016056212e]
  | 39 => #[0x1b7016256212f,0x1c00165572130,0x1c30167582130,0x1c80168582131,0x1d1016b592132,0x1cf0165592032,0x1d701675a2033,0x1e001695b2034,0x1e8016b5c2035,0x1f0016c5d2036,0x1f3016d5e2036,0x1f601665e1f37,0x1fe01675f1f38,0x2010167601f38,0x2060167601f39,0x2090167611f39,0x20e0168611f3a,0x2100168621f3a,0x20e015f621e3a,0x215015f631e3b,0x2180160641e3b,0x21d0160641e3c,0x21f0160651e3c,0x2240160651e3d,0x2270160661e3d,0x2240159661d3d,0x226015e671d3d,0x22b015e671d3e,0x22d0162681d3e,0x22d0166691c3e,0x234016b6a1c3f,0x233016f6b1b3f,0x22b016f6b1a3e,0x226016f6b1a3d,0x217016b6a193b,0x1f80159661837,0x1db014b631733,0x1d10146621632,0x1ca0141611631,0x1c2013d601630,0x1be013d60162f,0x1b401385f152e,0x1ac01325e152d,0x1a4012d5d152c,0x19d01285c152b,0x19801285c152a,0x19001235b1529,0x18e01235b1429,0x186011d5a1428,0x17e0118591427,0x1760112581426,0x1720112581425,0x16a010c571424,0x1610106561423,0x1570100551322,0x1530100551321,0x14a00fa541320,0x14200f453131f,0x13900f352131e,0x13700ed52121e,0x13400f352131d,0x12c00f151131c,0x12100e750121b,0x11800e44f121a]
  | 40 => #[0x10f00e14e1219,0x10a00e04e1218,0x10100db4d1217,0xfc00da4d1216,0xfb00d54d1116,0xf100d04c1115,0xe700ca4b1114,0xdd00c44a1113,0xd800c24a1112,0xce00ba491111,0xb200a447100e,0xa1009746100c,0x94008c45100b,0x90008845100a,0x82007c441009,0x81007b440f09,0x6d006a431007,0x3c0d06,0x3c0d07,0x3b0d08,0x3a0d0a,0x3a0d0b,0x3a0c0b,0x390d0d,0x390c0d,0x390c0e,0x380c0f,0x380c10,0x380c11,0x370c12,0x370c13,0x370b13,0x370b14,0x370b15,0x370b16,0x360b17,0x360b18,0x280013360b19,0x3d0023360b1a,0x450027360a1b,0x530031360a1c,0x5f0039360a1d,0x6a0041360a1e,0x740047360a1f,0x67003d350a1f,0x770045360920,0x7e004d360a20,0x870052360a21,0x7e0047350922,0x89004f360922,0x920053360923,0x9a0057360924,0xa2005b360925,0xa9005e360926,0xa20054360826,0xa90057360827,0xb00059360828,0xbf005f370829,0xc5006137082a,0xc4005737072b,0xcc006237082b,0xd2006437082c,0xd0005b38072c,0xd6005b38072d]
  | 41 => #[0xdc005c38072e,0xe2005e39072e,0xe8005e39072f,0xed005f390730,0xe30052390630,0xee00533a0631,0xf300543a0632,0xfd00553b0633,0x10700553c0634,0x10b00553c0635,0x10300483d0535,0x10700483d0536,0x10c00483e0536,0x11000483e0537,0x11400483f0537,0x11800483f0538,0x107003a3f0438,0x10e003a400439,0x112003a410439,0x115003a41043a,0x118004f42043a,0x11a004f42043b,0x11e006143043b,0x106006143033b,0x109007044033b,0x10b007044033c,0x10d007d45033c,0x10f007d45033d,0x111008946033d,0xec008946023d,0x113009447033d,0xee009447023d,0xef009e48023d,0xf0009e48023e,0xf100a849023e,0xf100b14a023e,0xb900b94b013e,0xb900b94b013f,0xc200c24c013f,0xca00ca4d013f,0xd100d14e013f,0xd900d94f003f,0xe000e050003f,0xe700e751003f,0xed00ed52003f,0xf400f453003f,0xf400f453003e,0xfa00fa54003e,0x100010055003e,0x100010055003d,0x106010656003d,0x106010656003c,0x10c010c57003c,0x10c010c57003b,0x112011258003b,0x112011258003a,0x1180118590039,0x1180118590038,0x1180118590037,0x11d011d5a0037,0x11d011d5a0036,0x11d011d5a0035,0x11d011d5a0034,0x11d011d5a0033]
  | 42 => #[0x11d011d5a0032,0x11d011d5a0031,0x11d011d5a0030,0x118011859002f,0x118011859002e,0x118011859002d,0x118011859002c,0x118011859002b,0x112011258002b,0x112011258002a,0x1120112580029,0x1120112580028,0x10c010c570027,0x10c010c570126,0x1060106560025,0x1060106560125,0x1060106560124,0x1000100550123,0x1000100550122,0x1000100550121,0xfa00fa540121,0xfa00fa540220,0xfa00fa54021f,0xf400f453021e,0xf400f453021d,0xee00ed52021c,0xed00ed52021b,0xf800e751031b,0xf600e751031a,0xf000e0500319,0xee00e0500318,0xe700d94f0317,0xe500d94f0316,0xdd00d14e0315,0xd800ca4d0413,0xcd00c24c0411,0xc400b94b0410,0xa3009e48050b,0x7e007d450507,0x240c25,0x230c26,0x220d27,0x210c28,0x210d28,0x210d29,0x200d2a,0x200d2b,0x200d2c,0x1f0d2c,0x1f0e2c,0x1f0e2d,0x1f0e2e,0x1e0e2f,0x1e0e30,0x3a00121e0e31,0x1400021d0e31,0x5100201d0f32,0x66002d1d0f33,0x7700381d0f34,0x8600421d0f35,0x90004b1d1035,0x9e00541d1036,0x94004b1d0f36,0xaa005c1d1037]
  | 43 => #[0xb600631d1038,0xc2006a1d1039,0xc900721d1139,0xd400791d113a,0xde007e1d113b,0xe500831e113b,0xef00891e113c,0xf600911e123c,0xff00961e123d,0x105009a1f123d,0x10b009e20123d,0x11a00aa20133e,0x11300a220123e,0x11f00ae21133e,0x12d00b522133f,0x13700c023143f,0x13c00c324143f,0x14100c625143f,0x14600c926143f,0x14b00d126153f,0x14f00d427153f,0x15400d728153f,0x15800d929153f,0x15500d92a153e,0x15a00e12a163e,0x15e00e32b163e,0x16300e62c163e,0x16000e62d163d,0x16400e92e163d,0x16800f02e173d,0x16100e92f163c,0x16500f02f173c,0x16900f230173c,0x16e00f531173c,0x16600f231173b,0x16b00f532173b,0x16f00fc32183b,0x16c00fb33183a,0x17000fe34183a,0x16900fb341839,0x16d00fe351839,0x16600fc351838,0x16a00fe361838,0x16300fc361837,0x16b0104371937,0x1680105381936,0x1660105391935,0x15f0102391934,0x16301053a1934,0x15c01023a1933,0x16001053b1933,0x163010a3b1a33,0x15d01073b1a32,0x161010b3c1a32,0x15a01083c1a31,0x15f010b3d1a31,0x15801083d1a30,0x15101053d1a2f,0x15601083e1a2f,0x14f01053e1a2e,0x14f010a3f1b2d,0x14901063f1b2c,0x1470107401b2b,0x1400103401b2a]
  | 44 => #[0x13e0103411b29,0x1370100411b28,0x1370103421c27,0x13000ff421c26,0x12a00fc421c25,0x12e00ff431c25,0x12800fc431c24,0x12200f8431c23,0x11b00f4431c22,0x11500f0431c21,0x11b00f6441d21,0x11500f2441d20,0x10e00ee441d1f,0x10800ea441d1e,0x10200e5441d1d,0xfb00e1441d1c,0xf500dc441d1b,0xee00d8441d1a,0xe900d5441e19,0xe300d0441e18,0xdc00cb441e17,0xd600c6441e16,0xd000c1441e15,0xc900bc441e14,0xc300b7441e13,0xbd00b2441e12,0xbe00b3441f12,0xb700ad441f11,0xb100a8441f10,0xab00a3441f0f,0xa5009e441f0e,0x9d0096431f0e,0x960090431f0d,0x90008b431f0c,0x8a0085431f0b,0x840080431f0a,0x84008043200a,0x660064422007,0x60005f422006,0x5b0059422005,0x3e2101,0x3d2103,0x3c2104,0x3c2205,0x3a2208,0x39220a,0x38220c,0x37220d,0x37230d,0x37230e,0x36230f,0x352310,0x352311,0x342311,0x342312,0x332312,0x332313,0x332314,0x322315,0x322415,0x312416,0x302417,0x2f2418,0x2f2419]
  | 45 => #[0x2e241a,0x2d241b,0x2c241c,0x2b251d,0x2400162b251e,0x2400152a241f,0x2c001c2a251f,0x330022292520,0x3a0027282521,0x41002d272522,0x5b0044272523,0x480033262523,0x600048262524,0x4f0038252524,0x66004c252525,0x56003d242525,0x6f0055242626,0x610047232626,0x750059232627,0x7b005e222628,0x810062212629,0x87006720262a,0x8c006b1f262b,0x9200701e262c,0x9600741e272c,0x9c00781d272d,0xa2007d1c272e,0xa800811b272f,0xae00851a2730,0xb5008a192731,0xc6009a192832,0xc9009a182733,0xcc009e182833,0x12800ec142e3b,0x12300e8152e3a,0x11d00e4162e39,0x12200e9172e39,0x11700e0172e38,0x11100dc182e37,0x11400e0182f37,0x11900e5192f37,0x10e00dc192f36,0x11400e11a2f36,0x10e00dd1b2f35,0x10200d41b2f34,0x10800d91c2f34,0x10300d61d2f33,0x10900db1e2f33,0xfd00d21e2f32,0xf200c81e2f31,0xfa00d11f3031,0xf500cd203030,0xf000ca21302f,0xf600d022302f,0xeb00c622302e,0xf100cc23302e,0xe600c223302d,0xec00c924302d,0xe100bf24302c,0xdc00bb25302b,0xe300c226302b,0xd700b826302a,0xd400b7273129,0xce00b1283028]
  | 46 => #[0xd000b4283128,0xcb00b0293127,0xbf00a6293126,0xc700ad2a3126,0xba00a22a3125,0xc200aa2b3125,0xb6009f2b3124,0xbe00a72c3124,0xb2009c2c3123,0xae00992d3122,0xa1008e2d3121,0xaa00972e3121,0x9d008b2e3120,0xa700942f3120,0x9a00882f311f,0xa5009430321f,0x98008830321e,0x95008631321d,0x88007931321c,0x92008432321c,0x85007732321b,0x82007633321a,0x800074343219,0x720067343218,0x620058343217,0x700066353217,0x6f0065363216,0x600057363215,0x600058373314,0x500048373313,0x390033373212,0x50004a383312,0x3d0037383311,0x52004c393311,0x3f003a393310,0x27002239330f,0x43003e3a330f,0x2d00293a330e,0x3a330d,0x1700143b330c,0x3b330b,0x3c330a,0x3c3309,0x3d3308,0x3d3307,0x3d3407,0x3e3305,0x3f3402,0x3c003b403505,0x450044403506,0x4f004d403407,0x4f004e403507,0x580057403508,0x620060403509,0x6b006840350a,0x74007140350b,0x7c007940350c,0x85008140350d,0x8d008940350e,0x96009140350f,0x9e0099403510,0xa700a0403511,0xaf00a8403512,0xa6009f3f3512]
  | 47 => #[0xaf00a73f3513,0xb700af3f3514,0xc000b73f3615,0xc900bf3f3616,0xd100c63f3617,0xc900bf3e3617,0xd200c63e3618,0xda00ce3e3619,0xe300d53e361a,0xdc00cf3d361a,0xe400d63d361b,0xed00de3d361c,0xf500e53d361d,0xf700e63c361e,0x10000ed3c361f,0x10200ef3b3620,0x10b00f63b3621,0x11300fd3b3622,0x10e00f83a3622,0x11600ff3a3623,0x11701003a3723,0x11a0102393724,0x1230109393725,0x11e0104383725,0x126010c383726,0x12f0113383727,0x12a010e373727,0x1320115373728,0x1360117363729,0x13f011e36372a,0x13a011a35372a,0x142012135372b,0x146012334372c,0x14f012a34372d,0x14a012633372d,0x153012d33372e,0x14f012832372e,0x157012f32372f,0x153012b31372f,0x1620137303831,0x1600135303731,0x15d01332f3831,0x166013a2f3832,0x16b013c2e3833,0x16601382d3833,0x16f013f2d3834,0x16b013b2c3834,0x17401422c3835,0x17901452b3836,0x17501412a3836,0x17e01482a3837,0x17a0145293837,0x17f0148283838,0x184014b273839,0x189014e26383a,0x185014a25383a,0x187014d25393a,0x18b014d24383b,0x18d015024393b,0x188014c23393b,0x192015323393c,0x18e015022393c,0x18a014c21393c,0x18f015020393d]
  | 48 => #[0x18b014c1f393d,0x19501531f393e,0x191014f1e393e,0x18d014c1d393e,0x18901481c393e,0x193014f1c393f,0x18f014c1b393f,0x18b01481a393f,0x1850143183a3f,0x1800140173a3f,0x17c013c163a3f,0x1720134163a3e,0x16d0130153a3e,0x1620127153a3d,0x15e0123143a3d,0x153011a143a3c,0x157011f153a3c,0x14c0116153a3b,0x1470111143a3b,0x14a0114143b3b,0x1430110153b3a,0x141010d153a3a,0x13e010b143b3a,0x1380106153b39,0x12c00fd153b38,0x12000f3153b37,0x12600f8163b37,0x11a00ee163b36,0x10d00e4163b35,0x11300e9173b35,0x10700df173b34,0x10000da183b33,0xed00c9193b31,0x710070433c06,0x980096453c09,0xcd00c8483c0e,0xd300ce483c0f,0xdf00da493c10,0xe500df493c11,0xf100ea4a3c12,0x10300fb4b3c14,0x10901004b3c15,0x114010b4c3c16,0x11b01104c3c17,0x12101164c3c18,0x126011a4d3c18,0x12c011f4d3c19,0x13301254d3c1a,0x13d012e4e3c1b,0x14401344e3c1c,0x14a01394e3c1d,0x14e013d4f3c1d,0x15501424f3c1e,0x15b01484f3c1f,0x162014d4f3c20,0x16801524f3c21,0x16c0156503c21,0x172015b503c22,0x1790160503c23,0x1800166503c24,0x186016b503c25,0x1900173513c26,0x1970178513c27,0x19e017d513c28]
  | 49 => #[0x1a40182513c29,0x1ab0187513c2a,0x1b2018c513c2b,0x1b90191513c2c,0x1c00196513c2d,0x1c7019b513c2e,0x1cd01a0513c2f,0x1ca019d503c2f,0x1d101a2503c30,0x1d401a4513c30,0x1d801a7503c31,0x1df01ab503c32,0x1e601b0503c33,0x1ee01b4503c34,0x1eb01b24f3c34,0x1f201b74f3c35,0x1f601b94e3c36,0x1fd01bd4e3c37,0x20201bf4d3c38,0x20901c44d3c39,0x20701c24c3c39,0x20e01c64c3c3a,0x20b01c44b3c3a,0x21301c84b3c3b,0x21001c64a3c3b,0x21501c8493c3c,0x21201c6483c3c,0x21a01ca483c3d,0x21701c8473c3d,0x21f01cd473c3e,0x21c01cb463c3e,0x21901c8453c3e,0x21701c6443c3e,0x21f01cb443c3f,0x21c01c9433c3f,0x21901c7423c3f,0x21701c4413c3f,0x20f01bd3f3b3f,0x20c01bb3e3b3f,0x20901b83d3b3f,0x20601b63c3b3f,0x20301b33b3b3f,0x1fb01ae3b3b3e,0x1f801ab3a3b3e,0x1f501a9393b3e,0x1f201a6383b3e,0x1ea01a1383b3d,0x1e6019e373b3d,0x1e3019b363b3d,0x1db0196363b3c,0x1d80193353b3c,0x1cc018a343b3b,0x1c80187333b3b,0x1c00182333b3a,0x1bc017e323b3a,0x1b40178323b39,0x1b00175313b39,0x1a8016f313b38,0x1a20169303a38,0x19b0165303b37,0x191015c303a36,0x18401522f3a35,0x17b014b2f3a34,0x16e01412e3a33]
  | 50 => #[0x165013a2e3a32,0x15c01322e3a31,0x14e01272d3a30,0x145011f2d3a2f,0x13b01172d3a2e,0x131010f2d3a2d,0x12801072d3a2c,0x11e00ff2d3a2b,0x11400f72d3a2a,0x10a00ee2d3a29,0x10000e52d3a28,0xf500dc2d3a27,0xea00d32d3a26,0xe900d12d3926,0xdf00c92d3a25,0xd300bd2d3924,0xc700b32d3923,0xcf00ba2e3923,0xc300b02e3922,0xb700a52e3921,0xaa00992e3920,0x9d008d2e391f,0xa600962f391f,0x99008a2f391e,0x8b007d2f391d,0x7b006e2f391c,0x87007a30391c,0x78006b30391b,0x66005b30391a,0x630058313919,0x4e0045313918,0x34002b313917,0x4b0042323917,0x300028323916,0x1a0012323915,0x15000e333914,0x10000b333913,0x90006333813,0xa0007343912,0x40003343911,0x343810,0x35380f,0x36380e,0x36380d,0x37380c,0x37380b,0x38380a,0x393808,0x3c3803,0x8b008a453707,0x9f009d463709,0xbf00bc48370c,0xe900e34b3710,0xfa00f24c3612,0x10500fc4d3613,0x12a011e503617,0x13a012c513619,0x14e013d53361b,0x15e014b54361d,0x167015355361e,0x171015b56361f,0x1800166573521,0x189016e583522,0x1920175593523]
  | 51 => #[0x1a201815a3525,0x1ab01885b3526,0x21001c8633433,0x21e01d0643435,0x21d01cd643335,0x22c01d4653337,0x23401d8663338,0x23b01da663339,0x24101dc66333a,0x23f01d866323a,0x24701de66333b,0x24901df67333b,0x24801dc67323b,0x24601da66323b,0x24e01dd67323c,0x24c01dc66323c,0x25401df67323d,0x25201de66323d,0x25801e066323e,0x25601db66313e,0x25a01dc65313f,0x25801db64313f,0x25401d563303f,0x25601d963313f,0x25201d462303f,0x25001d361303f,0x24901d161303e,0x24701d060303e,0x24501ce5f303e,0x24201cd5e303e,0x23a01c75e2f3d,0x23801c65d2f3d,0x23501c45c2f3d,0x22f01c25c2f3c,0x22d01c15b2f3c,0x22a01bf5a2f3c,0x22401bd5a2f3b,0x22101bb592f3b,0x21b01b9592f3a,0x21701b4582e3a,0x21401b2572e3a,0x20e01af572e39,0x20b01ae562e39,0x20501ab562e38,0x20201a9552e38,0x1f901a4542e37,0x1f0019f532e36,0x1e6019a522e35,0x1e50197522d35,0x1db0191512d34,0x1d8018f502d34,0x1d2018c502d33,0x1c801864f2d32,0x1c501834e2d32,0x1bf01804e2d31,0x1b8017c4e2d30,0x1b501794d2d30,0x1af01754d2d2f,0x1ab01734c2d2f,0x1a3016c4c2c2e,0x1a001694b2c2e,0x19901654b2c2d,0x19601634a2c2d,0x18f015e4a2c2c]
  | 52 => #[0x1850157492c2b,0x17f0153492c2a,0x174014b482c29,0x16a0143472c28,0x163013e472c27,0x1570134462b26,0x151012f462b25,0x14a012a462b24,0x1460126452b24,0x13f0121452b23,0x1340118442b22,0x12d0112442b21,0x1210109432b20,0x11a0103432b1f,0x11300fd432b1e,0x10e00f9422b1e,0x10600f2422a1d,0xff00ec422a1c,0xf800e6422a1b,0xf200e1412a1b,0xeb00db412a1a,0xe400d4412a19,0xd600c8402a18,0xcf00c2402a17,0xc700bb402a16,0xc600ba402916,0xbf00b4402a15,0xb800ae402a14,0xaf00a6402913,0xa7009d3f2913,0x9e00963f2912,0x96008e3f2911,0x8d00873f2910,0x85007f3f290f,0x7c00773f290e,0x73006e3f290d,0x6a00663f290c,0x60005d3f290b,0x60005c3f280b,0x590057412107,0x60005e412108,0x680065412109,0x6f006b41210a,0x81007d42210b,0x88008342210c,0x8e008942210d,0x95008f42210e,0x9d009743200e,0xa4009c43200f,0xaa00a2432010,0xb100a7432011,0xbe00b4442012,0xc500b9442013,0xd100c4452014,0xd800c9452015,0xde00ce452016,0xe300d3461f16,0xe900d7461f17,0xef00dc461f18,0xfb00e6471f19,0x10100ea471f1a,0x10c00f3481f1b,0x11200f7481f1c,0x11c0100491f1d]
  | 53 => #[0x1210102491e1e,0x12601064a1e1e,0x12b010a4a1e1f,0x13601114b1e20,0x13b01154b1e21,0x14001184c1e21,0x145011b4c1e22,0x14f01224d1e23,0x15501254d1e24,0x15901284e1e24,0x15701254e1d24,0x15d01284e1d25,0x166012d4f1d26,0x16c01304f1d27,0x16f0132501d27,0x1750135501d28,0x17e0139511d29,0x182013c521d29,0x187013e521d2a,0x18d013f521d2b,0x18e013c531c2b,0x194013e531c2c,0x197013f541c2c,0x19c0141541c2d,0x1a00142551c2d,0x1a50143551c2e,0x1a80144561c2e,0x1ae0145561c2f,0x1b60147571c30,0x1b70141581b30,0x1bc0141581b31,0x1c40142591b32,0x1cd01435a1b33,0x1d501445b1b34,0x1dd01445c1b35,0x1da013b5c1a35,0x1e2013b5d1a36,0x1e4013b5e1a36,0x1ea013b5e1a37,0x1f1013b5f1a38,0x1f4013d601a38,0x1f9013d601a39,0x1fb0141611a39,0x1f80141611939,0x1fd014161193a,0x200014662193a,0x207014b63193b,0x209015064193b,0x20e015064193c,0x20d015465183c,0x212015465183d,0x214015966183d,0x216015e67183d,0x21b015e67183e,0x21d016268183e,0x219016268173e,0x21c016669173e,0x220016669173f,0x222016b6a173f,0x21e016b6a163f,0x220016f6b163f,0x21c016f6b153f,0x218016f6b153e,0x214016f6b143e]
  | 54 => #[0x210016f6b143d,0x205016b6a133c,0x201016b6a133b,0x1e40159661237,0x1c8014b631133,0x1be0146621032,0x1b70141611031,0x1b0013d601030,0x1ac013d60102f,0x1a501385f102e,0x19b01325e0f2d,0x194012d5d0f2c,0x18c01285c0f2b,0x18801285c0f2a,0x18101235b0f29,0x17e01235b0e29,0x177011d5a0e28,0x16f0118590e27,0x1680112580e26,0x1640112580e25,0x15c010c570e24,0x1540106560e23,0x14a0100550d22,0x1460100550d21,0x13e00fa540d20,0x13600f4530d1f,0x12e00ed520d1e,0x12b00ed520c1e,0x12a00ed520d1d,0x12100e7510d1c,0x11700e0500c1b,0x10e00d94f0c1a,0x10500d14e0c19,0x10100d14e0c18,0xf800ca4d0c17,0xf400ca4d0c16,0xf200ca4d0b16,0xe900c24c0b15,0xdf00b94b0b14,0xd500b14a0b13,0xd100b14a0b12,0xc700a8490b11,0xac0094470a0e,0x9c0089460a0c,0x8f0080450a0b,0x8c007f450a0a,0x7e0074440a09,0x7d0072440909,0x6b0065430a07,0x3c0706,0x3c0707,0x3b0708,0x3a070a,0x3a070b,0x3a060b,0x39060d,0x39060e,0x38060f,0x380610,0x380611,0x370612,0x370613,0x370513,0x370514]
  | 55 => #[0x370515,0x370516,0x360517,0x360518,0x360418,0x360419,0x36041a,0x36041b,0x36041c,0x36041d,0x18000336041e,0x2f000b36041f,0x35041f,0x1e0004360320,0x310009360321,0x220004350322,0x3e000e360322,0x4a0012360323,0x540015360324,0x330007360224,0x5c0018360325,0x65001a360326,0x48000c360226,0x51000e360227,0x590010360228,0x6c0014370229,0x72001537022a,0x4e000837012b,0x54000837012c,0x60000a38012c,0x64000b38012d,0x68000b38012e,0x39002e,0x75000c39012f,0x78000d390130,0x390030,0x3a0031,0x3a0032,0x3b0033,0x3c0034,0x3c0035,0x3d0035,0x3d0036,0x3e0036,0x3e0037,0x3f0037,0x3f0038,0x400039,0x380038410039,0x38003841003a,0x4f004f42003a,0x4f004f42003b,0x61006143003b,0x70007044003b,0x70007044003c,0x7d007d45003c,0x7d007d45003d,0x89008946003d,0x94009447003d,0x9e009e48003d,0x9e009e48003e,0xa800a849003e,0xb100b14a003e,0xb900b94b003e]
  | 56 => #[0x100010055013e,0x100010055013d,0x106010656013d,0x106010656013c,0x10c010c57013c,0x10c010c57023b,0x112011258023b,0x112011258023a,0x1180118590239,0x1260118590339,0x1180118590238,0x1260118590338,0x1260118590337,0x126011d5a0337,0x126011d5a0336,0x148011d5a0435,0x147011d5a0434,0x147011d5a0433,0x146011d5a0432,0x145011d5a0431,0x158011d5a0531,0x156011d5a0530,0x152011859052f,0x150011859052e,0x14f011859052d,0x15a011859062d,0x157011859062c,0x155011859062b,0x152011258062b,0x14f011258062a,0x14d0112580629,0x14a0112580628,0x144010c570627,0x14b010c570727,0x148010c570726,0x1420106560725,0x13f0106560724,0x1380100550723,0x1390100550822,0x1360100550821,0x12e00fa540721,0x12f00fa540820,0x12b00fa54081f,0x12400f453081e,0x12100f453081d,0x11900ed52081c,0x11900ed52091b,0x11000e751091a,0x10500e0500918,0xfc00d94f0917,0xf900d94f0916,0xf200d14e0a15,0xe500ca4d0a13,0xd800c24c0a11,0xcf00b94b0a10,0xc600b14a0b0f,0xa9009e480b0b,0x81007d450b07,0x241225,0x231226,0x221327,0x211228,0x211328,0x211329]
  | 57 => #[0x20132a,0x20132b,0x27000c20132c,0x1f132c,0xf00021f142c,0x40001b1f142d,0x59002e1f142e,0x5e00311e142f,0x72003f1e1430,0x82004c1e1431,0x7600421d1431,0x8e00551d1532,0x9d00601d1533,0xaa006a1d1534,0xb700721d1535,0xc3007b1d1536,0xc900811d1636,0xd400891d1637,0xdf00901d1638,0xea00971d1639,0xef009e1d1739,0xf900a41d173a,0xf4009e1d163a,0x10300aa1d173b,0x10900af1e173b,0x11300b51e173c,0x11800bb1e183c,0x12100c01e183d,0x12600c51f183d,0x12c00c920183d,0x13500cd20183e,0x13900d420193e,0x13e00d721193e,0x14c00df22193f,0x15000e323193f,0x15900ec241a3f,0x15e00ef251a3f,0x16200f3261a3f,0x16600f6271a3f,0x16f00ff281b3f,0x1730102291b3f,0x16f01012a1b3e,0x17301042b1b3e,0x17701072c1b3e,0x17b010d2c1c3e,0x178010c2d1c3d,0x17c010f2e1c3d,0x178010f2f1c3c,0x17c0111301c3c,0x184011a311d3c,0x17c0116311d3b,0x1800119321d3b,0x17d0119331d3a,0x181011c341d3a,0x1790118341d39,0x17e011b351d39,0x179011d351e38,0x17d0120361e38,0x176011c361e37,0x17a011f371e37,0x177011f381e36,0x174011f391e35,0x16d011b391e34,0x17401233a1f34]
  | 58 => #[0x16c011f3a1f33,0x17101223b1f33,0x16a011f3b1f32,0x16e01223c1f32,0x167011e3c1f31,0x16b01223d1f31,0x164011e3d1f30,0x15d011a3d1f2f,0x16401223e202f,0x15d011e3e202e,0x15a011d3f202d,0x153011a3f202c,0x151011940202b,0x14a011540202a,0x1490118412129,0x1420113412128,0x1400113422127,0x139010e422126,0x132010a422125,0x137010e432125,0x1300109432124,0x1290105432123,0x12b0107432223,0x1240103432222,0x11d00fe432221,0x1220102442221,0x11b00fd442220,0x11500f944221f,0x10e00f444221e,0x10800ef44221d,0x10100ea44221c,0x10200ec44231c,0xfc00e644231b,0xf500e144231a,0xee00dc442319,0xe800d7442318,0xe100d2442317,0xdb00cc442316,0xd400c7442315,0xce00c2442414,0xc800bd442413,0xc100b7442412,0xbb00b2442411,0xb400ac442410,0xae00a744240f,0xa700a144240e,0x9f009943240e,0x99009343240d,0x92008e43240c,0x93008e43250c,0x8c008843250b,0x85008243240a,0x86008243250a,0x680066422507,0x610060422506,0x5b005a422505,0x3e2601,0x3d2603,0x3c2604,0x3c2705,0x3a2708,0x39270a,0x38270c,0x37270d]
  | 59 => #[0x37280e,0x36280f,0x36270f,0x352810,0x352811,0x342811,0x342812,0x332812,0x332813,0x332814,0x322815,0x312816,0x302817,0x302917,0x2f2918,0x2f2919,0x2e291a,0x2d291b,0x2c291c,0x2b291d,0x3c002c2b291e,0x4200312a291f,0x4c003a292a20,0x4e003b282921,0x52003f282a21,0x580044272a22,0x6d0057272a23,0x5e0049262a23,0x72005b262a24,0x64004e252a24,0x780060252a25,0x6a0053242a25,0x7d0064242a26,0x710058232a26,0x830068232a27,0x89006d222a28,0x8c0070222b28,0x920075212b29,0x980079202b2a,0x9e007e1f2b2b,0xa400831e2b2c,0xaa00871d2b2d,0xb0008c1c2b2e,0xb600901b2b2f,0xbf00981a2c30,0xc6009d192c31,0xd300a9192c32,0xda00ad182c33,0x12c00f113313b,0x13400f914323b,0x12e00f515323a,0x12700f1163239,0x12d00f6173239,0x12100ed173238,0x11b00e9183237,0x12100ee193237,0x11600e5193236,0x11b00ea1a3236,0x11e00ed1a3336,0x11800e91b3335,0x11500e61b3235,0x10c00e01b3334,0x11200e51c3334,0x10c00e11d3333]
  | 60 => #[0x11200e71e3333,0x10700dd1e3332,0xfb00d31e3331,0x10100d91f3331,0xfc00d5203330,0xf600d121332f,0xfd00d722332f,0xf100ce22332e,0xf800d423332e,0xee00cc23342d,0xf400d224342d,0xe700c624332c,0xe900c924342c,0xe400c525342b,0xea00cb26342b,0xdf00c126342a,0xda00be273429,0xd500ba283428,0xd100b7293427,0xc400ac293426,0xcc00b32a3426,0xc000a92a3425,0xc800b02b3425,0xbb00a52b3424,0xc300ad2c3424,0xb700a22c3423,0xb900a42c3523,0xb500a12d3522,0xa600942d3421,0xb1009e2e3521,0xa400922e3520,0xad009b2f3520,0xa000902f351f,0xa9009930351f,0x9d008d30351e,0x99008b31351d,0x8c007e31351c,0x96008832351c,0x89007c32351b,0x86007a33351a,0x840078343519,0x76006b343518,0x66005d343517,0x74006a353517,0x720069363516,0x63005b363515,0x65005c363615,0x64005c373614,0x53004d373613,0x40003a373612,0x54004d383612,0x41003b383611,0x55004f393611,0x43003e393610,0x2c002739360f,0x4600413a360f,0x31002d3a360e,0xa00073a360d,0x1d00193b360c,0x3b360b,0x3c360a,0x3c3609,0x3d3608,0x3d3607]
  | 61 => #[0x3e3605,0x3f3702,0x3c003b403705,0x460045403706,0x50004e403707,0x590057403708,0x620060403709,0x6b006940370a,0x75007240380b,0x7d007a40380c,0x7d007a40370c,0x86008240380d,0x8f008a40380e,0x97009240380f,0xa0009a403810,0xa800a2403811,0xb000aa403812,0xa800a13f3812,0xb000a93f3813,0xb900b13f3814,0xc100b93f3815,0xca00c03f3816,0xd200c83f3817,0xcb00c13e3817,0xd300c83e3818,0xdc00d03e3819,0xe400d73e381a,0xde00d13d381a,0xe600d83d381b,0xef00e03d381c,0xf800e83d391d,0xfa00e93c391e,0xf900e83c381e,0x10300f13c391f,0x10500f33b3920,0x10e00fa3b3921,0x11601013b3922,0x11100fc3a3922,0x11901033a3923,0x11d0105393924,0x125010c393925,0x1200107383925,0x128010f383926,0x1310116383927,0x12c0111373927,0x1350118373928,0x138011a363929,0x141012236392a,0x13c011d35392a,0x145012435392b,0x149012734392c,0x152012e34392d,0x14d012933392d,0x156013033392e,0x153012e323a2e,0x15c0135323a2f,0x15a013332392f,0x165013b303a31,0x16001372f3a31,0x169013e2f3a32,0x16a013d2d3a33,0x17301442d3a34,0x16e01402c3a34,0x17801472c3a35]
  | 62 => #[0x17d014a2b3a36,0x17801462a3a36,0x182014d2a3a37,0x17d0149293a37,0x183014c283a38,0x1880150273a39,0x18d0153263a3a,0x189014f253a3a,0x18e0153243a3b,0x18a014f233a3b,0x1940156233a3c,0x1900152223a3c,0x1920155223b3c,0x18c014f213a3c,0x18e0151213b3c,0x1940155203b3d,0x18f01511f3b3d,0x19901581f3b3e,0x19501551e3b3e,0x19101511d3b3e,0x18d014e1c3b3e,0x1870146183b3f,0x1830142173b3f,0x17e013f163b3f,0x1740136163b3e,0x16f0132153b3e,0x165012a153b3d,0x167012d153c3d,0x1600126143b3d,0x1570120143c3c,0x15c0124153c3c,0x155011d143b3c,0x151011b153c3b,0x14c0117143c3b,0x1450112153c3a,0x140010e143c3a,0x13a0109153c39,0x12e00ff153c38,0x12200f5153c37,0x12800fb163c37,0x11c00f0163c36,0x10f00e6163c35,0x11500ec173c35,0x10900e1173c34,0x10200dc183c33,0xef00cc193c31,0x1b1018b513b2b,0x1bf0194513b2d,0x1cc019e513b2f,0x1c9019b503b2f,0x1d001a0503b30,0x1d301a3513b30,0x1d701a5503b31,0x1de01a9503b32,0x1e501ae503b33,0x1ec01b2503b34,0x1e901b04f3b34,0x1f101b44f3b35,0x1f501b74e3b36,0x1fc01bb4e3b37,0x20101bd4d3b38,0x20801c14d3b39,0x20501bf4c3b39,0x20c01c44c3b3a]
  | 63 => #[0x20a01c14b3b3a,0x21101c64b3b3b,0x20f01c44a3b3b,0x21301c6493b3c,0x21101c4483b3c,0x21801c8483b3d,0x21601c6473b3d,0x21d01ca473b3e,0x21a01c8463b3e,0x21901c5463a3e,0x21801c6453b3e,0x21601c3453a3e,0x21401c1443a3e,0x20e01ba3f3a3f,0x20b01b83e3a3f,0x20801b53d3a3f,0x20501b33c3a3f,0x20201b03b3a3f,0x1fa01ab3b3a3e,0x1f601a93a3a3e,0x1f301a6393a3e,0x1f001a3383a3e,0x1e8019e383a3d,0x1e3019937393d,0x1e5019c373a3d,0x1e0019636393d,0x1d7019136393c,0x1d4018e35393c,0x1c8018534393b,0x1c5018233393b,0x1bc017d33393a,0x1b9017932393a,0x1b00174323939,0x1ad0170313939,0x1a4016a313938,0x1a00167303938,0x1980161303937,0x18f015a303936,0x18b01572f3936,0x18201502f3935,0x181014e2f3835,0x17901492f3934,0x17801472f3834,0x16201352e3832,0x159012e2e3831,0x14b01232d3830,0x141011b2d382f,0x13801142d382e,0x12e010c2d382d,0x12501042d382c,0x11b00fc2d382b,0x11100f32d382a,0x10700eb2d3829,0xfb00e02d3728,0xfd00e22d3828,0xf200d92d3827,0xe600ce2d3726,0xdb00c42d3725,0xd000ba2d3724,0xc400af2d3723,0xcc00b72e3723,0xc000ac2e3722,0xb400a12e3721,0xa700962e3720]
  | 64 => #[0x9a008a2e371f,0xa300932f371f,0x9600872f371e,0x8800792f371d,0x78006b2f371c,0x84007730371c,0x74006830371b,0x63005730371a,0x5f0055313719,0x4b0041313718,0x48003f313618,0x2b0022313617,0x45003c323617,0x27001f323616,0x50004323615,0x333614,0x333613,0x343612,0x343611,0x343610,0x35360f,0x36360e,0x36360d,0x37360c,0x37360b,0x38360a,0x393608,0x393508,0x3c3503,0x8b0089453407,0x9f009c463409,0xbe00bb48340c,0xe800e24b3410,0xf900f14c3412,0x10400fb4d3413,0x10300fb4d3313,0x129011c503317,0x138012a513319,0x14c013b53331b,0x15c014854331d,0x165014f55321e,0x16f015856331f,0x17d0163573221,0x187016a583222,0x1900171593223,0x19f017c5a3225,0x1a801835b3226,0x1c001945d3229,0x20a01bc633033,0x21901c3643035,0x22701c9653037,0x23001cd663038,0x22e01c9662f38,0x23401ca662f39,0x23a01cc662f3a,0x24001ce662f3b,0x24301cf672f3b,0x24901d0672f3c,0x24501cb662e3c,0x24d01cd672e3d,0x24b01cc662e3d,0x25101cd662e3e,0x25301c8652d3f,0x25001c7642d3f]
  | 65 => #[0x24e01c6632d3f,0x24a01c0622c3f,0x24801bf612c3f,0x24201be612c3e,0x23f01bd602c3e,0x23d01bc5f2c3e,0x23b01bb5e2c3e,0x23301b55e2b3d,0x23001b35d2b3d,0x22e01b25c2b3d,0x22801b15c2b3c,0x22501af5b2b3c,0x22301ae5a2b3c,0x21c01ac5a2b3b,0x21a01ab592b3b,0x21401a9592b3a,0x20f01a3582a3a,0x20d01a1572a3a,0x206019f572a39,0x204019e562a39,0x1fe019c562a38,0x1fb019a552a38,0x1f20196542a37,0x1e7018d532936,0x1e90191532a36,0x1de0189522935,0x1d50184512934,0x1d20182502934,0x1cb017f502933,0x1c2017a4f2932,0x1bf01774e2932,0x1b901744e2931,0x1b201714e2930,0x1ad016b4d2830,0x1a701684d282f,0x1a401654c282f,0x19d01614c282e,0x19a015f4b282e,0x194015b4b282d,0x19001584a282d,0x18a01544a282c,0x180014d49282b,0x17e014b49272b,0x179014949282a,0x16f0142482829,0x16e013f482729,0x1630138472728,0x15d0134472727,0x152012c462726,0x14c0127462725,0x1450122462724,0x141011f452724,0x13a011a452723,0x12f0111442722,0x12e010f442622,0x127010a442621,0x11c0100432620,0x11500fb43261f,0x10e00f643261e,0x10900f142261e,0x10200ec42261d,0xfb00e642261c,0xf400e142261b,0xed00da41251b]
  | 66 => #[0xe600d441251a,0xdf00ce412519,0xd200c2402518,0xca00bc402517,0xc300b6402516,0xbb00af402515,0xb400a9402514,0xac00a2402513,0xa200983f2413,0x9b00923f2512,0x92008a3f2411,0x8a00833f2410,0x82007b3f240f,0x7900733f240e,0x70006b3f240d,0x6700633f240c,0x5e005a3f240b]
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
  k < 4241 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4224 : ∀ i : Fin 17, validPacked (4224+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4241) : validPacked i := by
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
  have hh := validCert_4224 ⟨i-4224,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,1536,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x170016001600150015001400130013001200110010000f000e000d000d000c,0x24002300220022002100200020001f001e001e001d001c001b001a00190018,0x2e002e002d002d002c002b002b002b002a0029002900280028002700260025,0x3b003b003a003900380037003600350034003300330032003100300030002f,0x44004300430043004200420042004100410040003f003f003e003d003c003c,0x4e004d004c004c004b004a004a004900480047004700470046004600450044,0x56005500540054005400530052005200510051005100510050004f004f004e,0x5a005a005a005a005a00590059005900590058005700570057005600560056,0x5e005e005d005d005d005c005c005c005c005c005c005c005c005c005b005a,0x6200620061006000600060005f005f005f005e005e005e005e005e005e005e,0x68006800680067006700670067006600660065006400630063006300630062,0x710071007100700070006f006e006d006d006d006c006b006b006a00690069,0x7d007c007b007a007900780078007700770076007500740074007300720072,0x89008800870086008500850084008300820081008100800080007f007e007d,0x970096009500940093009200910090008f008e008d008c008c008b008b008a,0xa400a400a300a200a100a000a0009f009e009d009c009b009b009a00990098,0xb200b100b000af00ae00ad00ad00ac00ab00aa00a900a800a700a700a600a5,0xbf00be00bd00bd00bc00bb00bb00ba00b900b800b700b700b600b500b400b3,0xcb00ca00ca00c900c900c800c700c600c500c400c300c200c100c000c000bf,0xd700d600d500d500d400d300d300d200d200d100d000d000cf00ce00cd00cc,0xe200e100e100e000e000df00df00de00dd00dc00db00db00da00d900d900d8,0xed00ed00ec00eb00ea00e900e800e800e700e700e600e600e500e400e300e3,0xf700f700f600f600f500f400f400f300f300f200f100f100f000ef00ee00ee,0x102010101010101010000ff00fe00fd00fc00fb00fb00fb00fa00f900f800f8,0x10c010d010c010b010a01090109010901080107010601060105010401040103,0x115011501140114011401130112011201110111011101100110010f010f010e,0x11d011c011c011c011b011b011b011a011a011a011901180118011701160116,0x1230122012201220121012101210121012001200120011f011e011e011d011d,0x12a012a01290128012801280127012701260126012501250125012401240123,0x1310131013101300130012f012e012e012d012d012d012c012c012b012b012a,0x138013801380137013601360136013501350134013401330133013301320132,0x14201410140013f013f013e013e013d013c013c013c013b013a013a013a0139,0x14d014c014b014a014901480148014701460146014501450144014301430142,0x15a015a015901580157015601550154015301530152015101510150014f014e,0x1690169016801670166016501640163016201610160015f015e015d015c015b,0x17601760175017401730172017101710170016f016f016e016d016c016b016a,0x18501840183018201810180017f017f017e017d017c017b017a017901780177,0x1930192019101910190018f018e018d018c018b018a018a0189018801870186,0x1a001a0019f019e019d019c019c019b019b019a019901980197019601950194,0x1ac01ab01ab01aa01a901a801a701a601a601a501a501a401a401a301a201a1,0x1b601b601b501b401b401b301b301b201b101b001b001af01af01ae01ad01ad,0x1bf01bf01be01be01be01bc01bd01bc01bb01ba01ba01b901b801b701b701b7,0x1c601c501c401c401c301c301c301c301c201c201c201c201c101c101c001bf,0x1cb01ca01ca01ca01ca01c801c901c801c801c701c701c701c701c701c701c6,0x1d101d101d001d001d001cf01cf01cf01cf01ce01ce01ce01cd01cd01cc01cc,0x1d801d701d701d601d601d601d501d501d401d301d301d301d201d201d201d1,0x1e401e301e201e201e101e001df01df01df01de01dd01dc01db01da01d901d9,0x1ee01ed01ec01ec01eb01ea01e901e801e801e801e701e701e601e501e501e4,0x1fa01f901f901f801f701f601f601f501f401f301f201f201f101f001f001ef,0x205020402030203020202010200020001ff01ff01fe01fe01fd01fd01fc01fb,0x210020f020e020e020d020c020b020a020a0209020902080207020702070206,0x21a021a02190219021802170217021602150215021402140213021202120211,0x2280227022602250224022402230222022202210220021f021e021d021c021b,0x233023302330232023102310230022f022e022d022d022c022b022a022a0229,0x23f023e023e023d023c023c023b023a02390238023702370236023502350234,0x24c024b024a0249024802470247024602460245024402440243024202410240,0x25a02590258025702560255025402540253025202510250024f024e024e024d,0x266026502640263026202620261026102600260025f025f025e025d025c025b,0x27202710270026f026f026e026e026d026d026c026b026a0269026802680267,0x27c027b027b027b027a027a0279027802780276027702760275027402730273,0x28602850285028402830283028302820281028102810280027f027e027d027d,0x28d028d028c028c028c028b028b028a028a028a028902890289028802870286,0x28f028f028e028e028e028e028e028e028e028e028e028e028e028d028d028d,0x29102910290028f028f028f028f028f028f028f028f028f028f028f028f028f,0x297029602950294029402940293029302930292029202910291029102910291,0x29d029d029c029b029b029a029a029a029a0299029902990298029702970297,0x2aa02a902a802a702a602a602a502a402a402a302a202a102a0029f029f029e,0x2b302b202b202b102b102b002b002af02af02ae02ae02ad02ad02ac02ab02ab,0x2bf02be02bd02bc02bb02bb02ba02ba02b902b902b802b802b702b602b502b4,0x2cb02cb02cb02ca02c902c802c802c702c602c502c502c402c302c202c102c0,0x2d802d702d702d602d502d502d402d302d302d202d102d002cf02ce02cd02cc,0x2e502e402e402e302e202e102e002df02de02dd02dc02dc02db02da02da02d9,0x2f002ef02ee02ed02ec02eb02eb02ea02ea02e902e802e802e702e602e602e6,0x2fb02fa02fa02f902f802f702f702f602f602f502f402f402f302f202f202f1,0x30703060305030403030303030203020301030002ff02fe02fd02fd02fc02fc,0x3120311031103110310030f030e030d030d030c030c030b030a030903080308,0x31e031d031c031c031b031a0319031803170317031603160315031403130313,0x3270326032603260325032503250324032403220323032203210320031f031f,0x33103300330032f032f032e032d032d032c032b032a032a0329032803280327,0x339033803380338033703360335033503350334033403330333033303320331,0x3410340033f033f033f033f033e033e033d033c033c033c033b033b033a033a,0x346034603460346034503450345034503440344034403430343034303420341,0x34c034b034a034a034a034a034a034903490349034803480348034803480347,0x352035103510351034f034f0350034f034e034d034d034d034c034c034c034c,0x357035703570356035603550355035503540354035403530353035303520352,0x36103600360035f035e035d035d035c035c035b035a03590359035903580358,0x36c036b036a0369036903680368036703670366036603650364036303630362,0x379037803780377037603750374037303730372037203710370036f036e036d,0x38703860385038403830383038203810380037f037e037d037c037c037b037a,0x396039503940393039203910390038f038e038e038d038c038b038a03890388,0x3a303a203a103a0039f039e039d039c039b039b039b039a0399039803970397,0x3af03ae03ae03ad03ac03ab03aa03a903a803a803a703a603a603a503a403a4,0x3b903b803b803b703b703b603b503b503b403b303b303b203b103b103b003b0,0x3c503c403c403c303c203c103c003c003bf03be03bd03bc03bc03bb03ba03ba,0x3ce03cd03cd03cd03cc03cb03cb03ca03c903c803c803c703c703c603c603c5,0x3d503d503d403d403d403d303d303d203d203d103d103d103d003cf03cf03cf,0x3dd03dc03dc03db03db03da03da03da03d903d803d703d703d703d603d603d6,0x3e203e103e003e003e003e003df03df03df03df03de03de03de03de03dd03dd,0x3ea03e903e803e803e703e603e603e603e603e503e503e403e303e303e203e2,0x3f103f003f003f003f003ef03ee03ee03ee03ed03ed03ec03ec03eb03eb03ea,0x3f903f803f803f703f603f603f503f503f503f403f403f303f203f203f103f1,0x40003ff03ff03fe03fe03fd03fd03fd03fc03fc03fc03fb03fa03fa03f903f9,0x409040904080407040704070406040504050404040304030402040204010401,0x412041104110410040f040f040f040e040e040d040d040c040c040b040a040a,0x41a041b041a0419041804180417041704160416041504150414041404130413,0x42604250425042404230423042204210420041f041f041e041e041d041d041c,0x4340433043204310430042f042e042d042d042c042b042a0429042904280427,0x440043f043f043e043d043c043c043b043a043a043904380438043704360435,0x44e044d044d044c044b044a0449044804470446044604450444044304420441,0x45c045b045a045904580457045704560455045404530452045204510450044f,0x46b046a04690468046704660465046504640463046204610460045f045e045d,0x4770476047504740474047304730472047104700470046f046e046d046d046c,0x4810480047f047e047e047d047d047c047c047b047a047a0479047904780478,0x48c048c048b048b048a04890489048804880487048604850485048404830482,0x495049504950494049304920492049104910490048f048e048e048d048d048d,0x49d049c049c049b049b049a0499049904980497049704970497049604960496,0x4a004a0049f049f049f049f049f049e049e049e049e049e049e049d049d049d,0x4a304a404a304a304a204a204a204a204a204a204a104a104a104a104a004a0,0x4a904a904a804a804a804a704a704a604a604a604a504a504a504a504a404a3,0x4af04af04ae04ad04ad04ac04ac04ac04ab04ab04ab04aa04aa04aa04a904a9,0x4b904b904b804b804b704b604b604b504b404b404b304b204b204b104b004af,0x4c604c504c504c404c304c204c204c104c004bf04be04be04bd04bc04bb04ba,0x4d104d004d004cf04ce04cd04cc04cb04cb04ca04ca04c904c804c804c704c7,0x4db04da04da04d904d904d804d804d704d604d604d604d504d404d304d204d2,0x4e804e704e604e504e404e304e204e204e104e004e004df04de04dd04dc04dc,0x4f504f404f304f204f104f004f004ef04ee04ed04ec04eb04eb04ea04ea04e9,0x501050004ff04fe04fd04fc04fb04fa04fa04f904f804f804f704f6]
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

def localPhase1 : Phase := ⟨0,73,1600,64⟩
def refs1 : Array ℕ := #[0x50e050d050c050c050b050a0509050805070506050605050504050405030502,0x519051805180517051705160515051505140513051205110510050f050f050e,0x526052505240524052305220522052105200520051f051e051d051c051b051a,0x5300530052f052f052e052d052c052c052b052a052a05290529052805280527,0x53d053d053c053b053a05390539053805370536053505340533053205320531,0x546054505440544054305430543054205420541054105410540053f053e053e,0x550054f054f054f054e054d054c054b054a0549054905490548054805470546,0x558055705560556055605550555055505540554055305530552055105510550,0x55e055e055e055d055d055c055b055b055b055a055a055a055a055905580558,0x562056205610561056105600560056005600560055f055f055f055f055f055e,0x566056605650564056405640564056405640563056305630563056305620562,0x56c056c056c056b056b056b056b056a056a0569056805670567056705670566,0x5750575057405730573057205720571057105710570056f056f056e056d056d,0x5810580057f057e057d057c057c057b057b057a057905780578057705760576,0x58d058c058b058a058905890588058705860585058505840584058305820581,0x59b059a05990598059705960595059405930592059105900590058f058f058e,0x5a805a805a705a605a505a405a405a305a205a105a0059f059f059e059d059c,0x5b605b505b405b305b205b105b105b005af05ae05ad05ac05ab05ab05aa05a9,0x5c505c405c305c205c105c005bf05be05bd05bc05bb05bb05ba05b905b805b7,0x5d005cf05cf05ce05ce05cd05cc05cc05cb05ca05c905c805c705c605c605c5,0x5dd05dc05db05db05da05d905d805d705d705d605d505d505d405d305d205d1,0x5e805e705e605e505e505e405e405e305e205e205e105e105e005df05df05de,0x5f205f205f105f105f005ef05ee05ee05ed05ed05ec05ec05eb05ea05ea05e9,0x5fc05fc05fb05fb05fa05f905f905f805f805f705f705f605f505f405f305f3,0x6050604060406040603060206020601060005ff05ff05ff05fe05fd05fd05fd,0x60e060e060e060d060c060b060b060b060a0609060906090608060706070606,0x614061406130613061306120612061206110611061106100610060f060f060f,0x11d011c011c011c011b011b011b011a011a011a011901190119011701170117,0x6170616012206160615012101210121012001200120011f011e011e011d011d,0x61f061e061d061c061c061c061b061b061a061a061906190619061806180617,0x62706270627062606260625062406240623062306230622062206210620061f,0x6300630062f062e062d062d062d062c062c062b062a06290629062906280628,0x63a063906390638063806370636063506340634063406330632063206320631,0x6460645064406430642064106410640063f063f063e063d063c063b063b063a,0x65406540653065206510650064f064e064d064c064b064a064a064906480647,0x66106610660065f065e065d065c065b065a065906590658065705a606560655,0x66e066e066d066c066b0669066a066906680667066706660665066406630662,0x67d067c067b067a06790678067706770676067506740673067206710670066f,0x68b068a068906890688068706860685068406830682068206810680067f067e,0x69806980697069606950694069406930693069206910690068f068e068d068c,0x6a406a306a306a206a106a0069f069e069e069d069d069c069c069b069a0699,0x6ae06ae06ad06ac06ac06ab06ab06aa06a906a806a806a706a706a606a506a5,0x6b606b606b506b506b506b406b306b306b206b206b206b106b006af06af06af,0x6be06bd06bc06bc06bb06bb06bb06bb06b906b906ba06b906b806b706b706b6,0x6c306c206c206c206c206c106c006c006c006bf06bf06bf06bf06bf06bf06be,0x6c906c906c806c806c806c706c706c706c706c606c506c506c406c406c406c4,0x6d206d106d006cf06cf06cf06ce06ce06cd06cc06cc06cc06cb06cb06ca06c9,0x6db06da06da06da06d906d806d706d706d706d606d606d506d406d406d306d3,0x6e406e306e206e206e106e006e006df06df06df06de06de06dd06dc06dc06db,0x6f206f106f006ef06ee06ed06ed06ec06eb06ea06e906e906e806e706e606e5,0x6fd06fc06fb06fb06fa06f906f806f806f706f706f606f606f506f506f406f3,0x7080707070607060705070407040703070307020701070006ff06ff06ff06fe,0x713071307120712071107100710070f070e070e070d070d070c070b070a0709,0x7210720071f071e071d071c071b071a071a0719071807170716071507150714,0x72c072c072c072b072a072a0729072807270726072607250724072307230722,0x73807370737073607350735073407330732073107300730072f072e072e072d,0x744074307430742074107400740073f073f073e073d073c073b073a073a0739,0x753075207510750074f074e074d074d074c074b074a07490748074707460745,0x75f075e075d075c075b075b075a075a07590759075807580757075607550754,0x76a076907680767076707660766076507650764076407630762076107610760,0x774077307720772077107710770076f076f076e076e076e076d076c076b076b,0x2970297077c077b077a077a077a077907780778077807770776077507750775,0x7810781078007800780077f077f077e077e077e077d077d077d029602960297,0x783078307820782078207820782078207820782078207820782078107810781,0x785078407840783078307830783078307830783078307830783078307830783,0x78a078907890788078807880787078707870786078607850785078507840785,0x79007900790078f078f078e078e078e078e078d078d078d078c078b078a078a,0x79c079b079b079a079907990798079707970796079507940793079207920791,0x7a607a507a507a407a407a307a207a107a107a007a0079f079f079e079d079d,0x7b207b107b007af07ae07ad07ac07ac07ab07ab07aa07aa07a907a807a807a7,0x7bd07bd07bd07bc07bb07ba07ba07b907b807b707b707b607b507b407b407b3,0x7c907c807c807c707c607c607c507c407c407c307c307c207c107c007bf07be,0x7d507d407d407d307d207d107d007cf07ce07ce07cd07cd07cc07cb07cb07ca,0x7dd07dc07dc07db07da07d907d907d807d807d7044d044d07d6044a044a044a,0x7e907e807e807e707e607e507e507e407e407e307e207e107e007df07df07de,0x7f507f407f307f207f107f107f007f007ef07ee07ed07ec07eb07eb07ea07ea,0x80007ff07ff07ff07fe07fd07fd07fc07fc07fb07fb07fa07f907f807f707f6,0x80c080b080a080a080908080807080608050805080408040803080208010801,0x814081308130813040c040c040c081208120811081108110810080f080e080d,0x81e081d081d081c081c081b081a081a08190818081708170816081508150814,0x8270826082608260825082408230822082208210821082008200820081f081e,0x82e082e082d082d082d082d082c082c082b082a082a082a0829082908280828,0x8320832083208320831083108310831083008300830082f082f082f082f082e,0x839083808360837083708360836083508350835083408340834083408340833,0x83e083d083d083d083c083c083c083c083b083b083b083b08390839083a0839,0x8430843084308420842084108410841084008400840083f083f083f083e083e,0x84d084c084c084b084a08490849084808480847084608450845084508440844,0x36c085608550369036908540854085308530852085208510850084f084f084e,0x379037803780377037603750374037303730372037203710370036f036d036d,0x38703860385038403830383038203810380037f037e037d037c037c037b037a,0x396039503940393039203910390038f038e038e038d038c038b038a03890388,0x3a303a203a103a0039f039e039d039c039b039b039b039a0399039803970397,0x3af03ae03ae03ad03ac03ab03aa03a903a803a803a703a603a603a503a403a4,0x3b903b803b803b703b703b603b503b503b403b303b303b203b103b103b003b0,0x3c503c403c403c303c203c103c003c003bf03be03bd03bc03bc03bb03ba03ba,0x3ce085703cd03cd03cc03cb03cb03ca03c903c803c803c703c703c603c603c5,0x85d085d085c085c085c085b085b085a085a0859085903d103d00858085803cf,0x865086408640863086308620862086208610860085f085f085f085e085e085e,0x86a086908680868086808680867086708670867086608660866086608650865,0x873087308720872087108700870086f086f086e086d086c086b086b086a086a,0x879087808780878087808770876087608760875087508750875087408740873,0x88208810880087f087e087e087d087d087d087c087c087b087a087a08790879,0x88a088908890888088808870887088708860886088608850884088408830882,0x894089308920891089108910890088f088f088e088d088d088c088c088b088b,0x89d089c089c089b089a089a089a089908990898089803250325089708960895,0x8a608a608a608a508a408a308a208a208a108a108a008a0089f089f089e089e,0x8b108b008b008af08ae08ae08ad08ac08ab08aa08aa08a908a908a808a808a7,0x8be08bd08bd08bc08bb08ba08b908b808b808b708b608b508b408b408b308b2,0x8cb08ca08c908c808c708c608c608c508c408c408c308c208c208c108c008bf,0x8d808d708d708d608d508d508d408d308d208d108d108d008cf08ce08cd08cc,0x8e608e508e408e308e208e108e108e008df08de08dd08dc08dc08db08da08d9,0x8f608f508f408f308f208f108f008ef08ee08ed08ec08eb08ea08e908e808e7,0x902090109010900090008ff08fe08fd08fc08fb08fb08fa08f908f808f808f7,0x90c090b090a0909090909080908090709070906090509050904090409030903,0x9170916091509150914091309130912091209110910090f090f090e090e090d,0x91f091f091f091e091d091c091c091c091c091b091b091a091a091909190918,0x926092509250925092509240924092409230922092209220922092109200920,0x929092909290929092909290929092809280928092809280928092709260926,0x92c092c092c092c092b092b092b092b092b092b092a092a092a092a09290929,0x9310931093009300930092f092f092e092e092e092d092d092d092d092c092c,0x937093709360935093509340934093409330933093309320932093209310931,0x942094109400940093f093e093e093d093c093c093b093a093a093909380937,0x94f094e094d094c094b094a094a094909480947094609460945094409440943,0x95a095909590958095709560955095409540953095309520951095109500950,0x9650964096409630963096209610960095f095f095f095e095d095c095b095b,0x972097109710970096f096e096d096d096c096b096a09690968096709660966,0x97f097e097e097d097c097b097b097a09790978097709760976097509740973,0x502050209890989098809870987098609850984098409830982098209810980]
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

def localPhase2 : Phase := ⟨73,73,1536,64⟩
def refs2 : Array ℕ := #[0x98d098c098b098b098a00080007000600050004000400030002000200010000,0x99809970997099609960995099409940993099209910990098f098e098e098d,0x9a509a409a309a309a209a109a109a0099f099f099e099d099c099b099a0999,0x9b209b109b009b009af09ae09ae09ad09ac09ab09ab09aa09a909a809a709a6,0x9c009c009bf09be09bd09bc09bb09ba09b909b809b709b609b509b409b409b3,0x9c909c809c809c809c709c709c709c609c609c509c409c409c309c209c109c1,0x9d309d209d109d109d009cf09cf09ce09cd09cc09cc09cc09cb09cb09ca09c9,0x9db09db09da09da09d909d909d809d709d609d609d509d509d509d409d309d3,0x9de09de09de09de09de005b005b005b005b09dd09dc09dc09dc09dc09dc09dc,0x9e009e009df09df09df09df09df09df09df09df09df09df09df005d09de09de,0x610061006100600060006009e109e109e109e009e009e009e009e009e009e0,0x68006800680067006700670067006500650065006400630063006309e20061,0x9e509e5007109e40070006f006e006d006d006d006d006b006b006a09e30069,0x9ed09ec007c09eb007a09ea09ea09e909e9007609e809e70074007409e60072,0x9f6008909f5008709f409f409f309f2008309f109f109f009f009ef09ee09ed,0xa010a00009609ff009409fe009209fd09fc09fb09fa09f909f909f809f809f7,0xa0a0a0a00a300a300a10a090a090a080a07009e0a060a050a050a040a030a02,0xb200b200b000af00af00ad00ad0a1000ab0a0f0a0e0a0d0a0c00a70a0b00a5,0xa120a1100bd00bd00bc00bb00bb00ba00b900b700b700b700b600b500b400b3,0xa1c0a1b0a1b0a1a0a1a0a190a180a1700c50a160a150a1400c10a130a1300bf,0xa280a270a260a260a250a240a240a230a230a220a210a210a200a1f0a1e0a1d,0xa340a330a330a320a320a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a290a28,0xa3f0a3f0a3e0a3d0a3c0a3b0a3a0a3a0a390a390a380a380a370a360a350a35,0xa480a480a470a470a470a460a460a450a450a440a430a430a420a410a400a40,0xa520a510a510a510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4b0a4a0a490a49,0xa5e0a5d0a5c0a5b0a5a0a5a0a590a590a580a570a560a560a550a540a530a53,0xa660a660a650a650a650a640a630a630a620a620a620a610a610a600a5f0a5e,0xa6c0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a69011e0a680a68011d0a670a67,0xa720a720a710a710a700a700a6f0a6f0a6f0a6f0a6e0a6e0a6d0a6d0a6c0a6c,0xa780a780a770a770a770a770a760a760a760a750a740a740a740a740a730a72,0xa7e0a7e0a7e0a7d0a7d0a7d0a7c0a7c0a7b0a7b0a7a0a790a790a790a790a78,0xa850a850a850a840a830a830a830a820a820a810a810a800a800a800a7f0a7f,0xa900a8f0a8e0a8d0a8d0a8c0a8c0a8b0a8a0a8a0a8a0a890a880a870a870a86,0xa9b0a9a0a9901490a980a970a970a960a950a950a940a930a920a910a910a90,0x15a0aa3015801580aa2015601550aa101530aa00a9f01510a9e0a9d014f0a9c,0x16901690aa6016701660165016401630aa501610160015f015e015c015c0aa4,0x17601760175017401730172017101710170016f016f016e016d016c016b016a,0x18501840183018201810180017f017f017e017d017c017b017a017901780177,0x1930192019101910190018f018e018d018c018b018a018a0189018801870186,0x1a001a0019f019e019d019c019c019b019b019a019901980197019601950194,0xaae0aad0aad0aac0aac0aab0aaa0aa90aa90aa80aa801a40aa701a201a201a1,0xab80ab80ab70ab60ab60ab50ab50ab40ab40ab30ab30ab20ab20ab10ab00aaf,0xac00ac00abf0abf0abf0abd0abe0abd0abc0abb0abb0aba0aba0ab90ab90ab9,0xac70ac70ac60ac60ac50ac50ac40ac40ac30ac30ac30ac30ac20ac20ac10ac0,0xace0acd0acd0acd0acd0acb0acc0acb0acb0aca0ac90ac90ac90ac90ac80ac7,0xad40ad30ad20ad20ad10ad10ad10ad00ad00ad00acf0acf0acf0acf0ace0ace,0xada0ada0ada0ad90ad90ad80ad70ad70ad60ad60ad60ad50ad50ad50ad40ad4,0xae50ae40ae30ae30ae20ae10ae00ae00ae00adf0ade0add0add0adc0adb0adb,0xaee0aed0aed0aed0aec0aec0aeb0aea0aea0ae90ae80ae80ae70ae60ae50ae5,0xafa0afa0af90af80af70af60af60af50af40af30af20af10af00af00aef0aee,0xb020b020b010b010b000b000aff0aff0afe0afe0afd0afd0afc0afc0afb0afb,0xb0d0b0d0b0c0b0c0b0b0b0a0b090b080b080b070b070b060b050b040b040b03,0xb170b170b160b160b150b140b140b130b120b120b110b110b100b0f0b0f0b0e,0x2280b240b230b220b210b210b200b1f0b1e0b1d0b1d0b1c0b1b0b1a0b190b18,0x233023302330232023102310230022e022e022d022d0b270b260b250b250229,0x23f0b2d0b2d023d0b2c023c023b023b02390b2b0b2a02370b29023502350b28,0xb3c0b3b0b3a0b390b380b370b360b350b340b330b320b320b310b300b2f0b2e,0xb470b460b450b440b430b420b4202550b410b400b400b3f0b3e0b3d0b3d024e,0xb540b530b530b520b510b500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b480b47,0xb5c02720b5b0b5b02700b5a0b5a0b590b590b580b570b560b560b550b550b54,0x27c027b027b027b027a027a0279027902780b600b5f02760b5e0b5d0b5d0274,0x28602850285028402830283028302820281028102810280027f027e027d027d,0x28d028d028c028c028c028b028b028a028a028a028902890289028802870286,0x28f028f028e028e028e028e028e028e028e028e028e028e028e028d028d028d,0x29102910290028f028f028f028f028f028f028f028f028f028f028f028f028f,0x298029602950295029502940293029302930292029202910291029102910291,0xb680b670b660b650b650b640b630b630b630b620b620b620b610b6102980298,0xb720b720b710b700b6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b6a0b690b68,0xb7e0b7d0b7d0b7c0b7b0b7a0b7a0b790b780b770b760b750b740b740b730b73,0xb8c0b8b0b8a0b890b880b880b870b860b850b840b830b820b810b800b7f0b7e,0xb990b990b980b970b960b950b950b940b930b920b920b910b900b8f0b8e0b8d,0xba70ba60ba60ba50ba40ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9b0b9b0b9a,0x2e50baf02e402e302e202e20bae02df0bad0bac0bab02dc0baa0ba902da0ba8,0xbb40bb30bb20bb10bb002eb02eb02ea02ea02e902e802e802e702e602e602e6,0xbc00bbf0bbe0bbd0bbc0bbb0bbb0bba0bba0bb90bb80bb80bb70bb60bb60bb5,0xbcc0bcb0bcb0bca0bc90bc80bc70bc70bc60bc50bc40bc30bc20bc20bc10bc1,0xbd80bd70bd60bd60bd50bd40bd30bd20bd10bd00bd00bcf0bce0bce0bcd0bcd,0xbe40be30be20be10be00be00bdf0bdf0bde0bdd0bdc0bdc0bdb0bdb0bda0bd9,0xbef0bee0bed0bed0bec0beb0beb0bea0bea0be90be80be7089a0be60be50be5,0xbf80bf70bf60bf50bf50bf50bf40bf40bf40bf30bf30bf20bf10bf10bf00bef,0xc000c000bff0bff0bff0bfe0bfe0bfd0bfd0bfd0bfc0bfb0bfa0bfa0bf90bf8,0x3460c070c060c060c060c060c050c050c040c040c030c030c020c020c020c01,0xc0a0c0a0c090c090c090c090c080c080c080c0803470347034703470c070346,0xc0f0c0e0c0d0c0d0c0d0c0d0c0d0c0c0c0c0c0c0c0c0c0b0c0b0c0b0c0b0c0a,0xc180c170c170c170c140c160c150c140c130c120c120c110c0f0c0f0c0f0c10,0xc1f0c1f0c1f03560c1e0c1d0c1d0c1c0c1b0c1b0c1b0c1a0c190c190c180c18,0x36103600360035f035e035d035d035c035c035b035a035903590c2003580358,0x36c036b036a0369036903680368036703670366036603650364036303630362,0x379037803780377037603750374037303730372037203710370036f036e036d,0x38703860385038403830383038203810380037f037e037d037c037c037b037a,0x396039503940393039203910390038f038e038e038d038c038b038a03890388,0x3a303a103a103a0039f039e039d039c039b039b039b039a0399039803970397,0xc250c240c240c2303ac03aa03aa03a903a803a80c2203a603a603a503a40c21,0xc2f0c2e0c2e0c2d0c2c0c2b0c2a0c2a0c290c280c2803b20c270c2703b00c26,0xc3b0c3a0c3a0c390c380c370c360c360c350c340c340c330c320c310c300c30,0xc430c420c420c420c410c400c400c400c3f0c3e0c3e0c3d0c3d0c3c0c3c0c3b,0xc4c0c4c0c4b0c4b0c4b0c4a0c4a0c490c480c470c460c460c450c440c440c44,0xc530c520c520c520c520c510c510c510c500c500c4f0c4f0c4f0c4e0c4e0c4d,0xc5b0c5a0c590c590c590c590c580c580c580c570c560c560c550c550c540c54,0xc6203f00c610c610c600c600c5f0c5f0c5f0c5e0c5e0c5d0c5c0c5c0c5b0c5b,0xc670c670c660c660c660c650c6503f303f303f303f20c640c6403f203f10c63,0xc6f0c6f0c6e0c6d0c6c0c6c0c6c0c6b0c6b0c6b0c6a0c690c690c680c680c67,0xc760c760c750c740c740c730c730c730c720c720c720c710c700c700c6f0c6f,0xc7d0c7d0c7d0815081508150c7c0c7b0c7b0c7a0c790c790c780c780c770c77,0xc840c840c840c830c820c820c820c810c810c800c800c7f0c7f0c7f0c7e0c7e,0xc8c0c8d0c8c0c8b0c8a0c8a0c890c890c880c880c870c870c860c860c850c85,0xc990c980c980c970c960c950c940c940c930c920c920c910c900c8f0c8f0c8e,0xca60ca50ca40ca30ca20ca20ca10ca00c9f0c9e0c9e0c9d0c9c0c9c0c9b0c9a,0x4400caf0caf043e0cae043c0cad0cac043a0cab0caa0ca90ca904360ca80ca7,0x44e044d044d044c044b044a04490448044704460cb004450443044304420440,0x45c0cb3045a045a04580cb2045704560cb1045404540452045204510450044f,0xcb7046a046a0468046804660cb60cb60cb5046304620cb40460045f045e045e,0xcbd047604750cbc04740cbb04730cba04710cb90cb9046f046f0cb80cb8046c,0x48104800480047e047e047d047d0cc1047c0cc0047a047a0cbf04790cbe0478,0x48c048c048b048b048a04890489048804880486048604850485048404830482,0xcc50cc50cc5049304930cc40cc40cc30cc30490048f0cc20cc2048d048d048d,0xcce0ccd0ccc0ccb0cca0cc90cc80cc80cc80cc70cc70cc70cc70cc60cc60cc6,0xcd30cd30cd20cd20cd20cd20cd20cd10cd10cd10cd00cd00cd00ccf0cce0cce,0xcd70cd60cd50cd50cd50cd50cd50cd40cd40cd40cd40cd40cd40cd40cd30cd3,0xcdc0cdc0cdc0cdb0cdb0cdb0cda0cd90cd90cd90cd80cd80cd80cd80cd60cd7,0xce50ce50ce40ce30ce20ce20ce20ce10ce00ce00cdf0cdf0cdf0cde0cdd0cdc,0xcee0cee0ced0ced0cec0cec0ceb0ceb0cea0cea0ce90ce80ce70ce70ce60ce5,0xcf80cf80cf70cf60cf50cf40cf40cf30cf30cf20cf10cf10cf00cf00cef0cee,0xd030d020d020d020d010d000d000cff0cff0cfe0cfd0cfd0cfc0cfb0cfa0cf9,0xd0d0d0c0d0c0d0b0d0b0d0a0d0a0d090d080d080d070d060d050d050d040d04,0xd1a0d190d180d170d160d160d150d150d140d130d120d110d100d100d0f0d0e,0x4f60d260d250d240d230d220d220d210d200d200d1f0d1e0d1e0d1d0d1c0d1b,0x501050004ff04fe04fd04fc04fb04fa04fa04f904f804f804f704f6]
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

def localPhase3 : Phase := ⟨73,73,1600,64⟩
def refs3 : Array ℕ := #[0xd2a0d290d280d280d27050a0509050805070506050605050504050405030502,0xd350d340d340d330d330d320d310d310d300d2f0d2e0d2d0d2c0d2b0d2b0d2a,0xd410d400d3f0d3f0d3e0d3d0d3d0d3c0d3b0d3b0d3a0d3a0d390d380d370d36,0xd4e0d4d0d4c0d4c0d4b0d4a0d490d480d470d460d460d450d440d430d430d42,0xd5b0d5b0d5a0d590d580d570d570d560d550d540d530d520d510d500d500d4f,0xd640d630d620d620d610d610d610d600d600d5f0d5f0d5f0d5e0d5d0d5c0d5c,0xd6e0d6d0d6d0d6d0d6c0d6b0d6a0d690d680d670d670d670d660d660d650d64,0xd750d750d740d740d730d730d730d720d710d710d700d700d700d6f0d6e0d6e,0xd7b0d7b0d7b0d7a0d7a055f0d790d790d790d780d770d770d770d770d760d76,0xd7e0d7e0d7d0d7d0d7d0d7d0d7d0d7d0d7d0d7d0d7c0d7c0d7c0d7b0d7b0d7b,0xd810d8105650564056405640d800d800d800d7f0d7f0d7f0d7f0d7f0d7e0d7e,0x56c056c056c056b056b056b056b05680568056905680567056705670d820d81,0xd850d8505740d840573057205720571057105710571056f056f056e0d83056d,0xd8d0d8c05800d8b057e0d8a0d8a0d890d89057a0d880d87057805780d860576,0xd96058d0d95058b0d940d940d930d9205870d910d910d900d900d8f0d8e0d8d,0xda10da0059a0d9f05980d9e05960d9d0d9c0d9b0d9a0d990d990d980d980d97,0xdaa0daa05a705a705a50da90da90da80da705a20da60da50da50da40da30da2,0x5b605b605b405b305b305b105b10db005af0daf0dae0dad0dac05ab0dab05a9,0xdb20db105c305c205c105c005bf05be05bd05bb05bb05bb05ba05b905b805b7,0xdbb0dba0dba0db90db90db80db70db705cb0db60db50db405c70db30db305c5,0xdc80dc70dc60dc60dc50dc40dc30dc20dc20dc10dc00dc00dbf0dbe0dbd0dbc,0xdd40dd30dd20dd10dd10dd00dcf0dce0dcd0dcd0dcc0dcb0dca0dc90dc90dc8,0xdde0dde0ddd0ddc0ddb0ddb0dda0dda0dd90dd90dd80dd80dd70dd60dd60dd5,0xde70de70de60de60de60de50de50de40de40de30de30de20de10de00ddf0ddf,0xdf00def0def0def0dee0dee0dee0ded0dec0deb0dea0dea0dea0de90de80de8,0xdfa0df90df90df80df70df70df60df60df50df40df40df40df30df20df10df1,0x11c011c011b011b011b0dff0dfe0dfe0dfd0dfd0dfd0dfc0dfc0dfb0dfa0dfa,0xa6c0a6b0a6b0a6b0a6a0a6a0a6a0a690a690a69011e011e011e011d011d011d,0xe020e020a710e010e000a700a6f0a6f0a6f0a6f0a6e0a6e0a6d0a6d0a6c0a6c,0xe090e080e070e070e070e070e060e060e060e050e040e040e040e040e030e02,0xe100e100e100e0f0e0f0e0f0e0e0e0e0e0d0e0d0e0c0e0b0e0b0e0b0e0a0e09,0xe190e190e180e170e160e160e160e150e150e140e130e120e120e120e110e11,0xe240e230e230e220e220e210e200e1f0e1e0e1e0e1e0e1d0e1c0e1b0e1b0e1a,0x6450e2e0e2d06420e2c0e2b0e2b0e2a0e290e290e280e270e260e250e250e24,0x6540e35065206520e340650064f0e33064d0e320e31064a0e30064806480e2f,0x66106610e39065f065e065d065c065b0e3806590659065806570e3706560e36,0x66e066e066d066c066b0669066a066906680667066706660665066406630662,0x67d067c067b067a06790678067706770676067506740673067206710670066f,0x68b068a068906890688068706860685068406830682068206810680067f067e,0x69806980697069606950694069406930693069206910690068f068e068d068c,0xe410e400e400e3f0e3f0e3e0e3d0e3c0e3c0e3b0e3b069c0e3a069a069a0699,0xe4b0e4b0e4a0e490e490e480e480e470e470e460e460e450e450e440e430e42,0xe520e520e510e510e510e500e4f0e4f0e4e0e4e0e4e0e4d0e4d0e4c0e4c0e4c,0xe5a0e5a0e590e590e580e580e570e570e550e550e560e550e540e530e530e52,0xe610e600e600e600e600e5f0e5e0e5e0e5e0e5d0e5c0e5c0e5c0e5c0e5b0e5a,0xe660e650e650e650e640e640e640e630e630e630e620e620e620e620e610e61,0xe6c0e6c0e6b0e6a0e6a0e690e690e690e680e680e680e670e670e670e660e66,0xe740e730e730e730e720e710e700e700e700e6f0e6f0e6e0e6e0e6e0e6d0e6d,0xe7d0e7c0e7c0e7c0e7b0e7b0e7a0e790e790e780e770e770e760e750e740e74,0xe880e880e870e860e850e840e840e830e820e810e810e800e7f0e7f0e7e0e7d,0xe900e900e8f0e8f0e8e0e8e0e8d0e8d0e8c0e8c0e8b0e8b0e8a0e8a0e890e89,0xe9c0e9c0e9b0e9b0e9a0e990e980e970e970e960e950e940e930e920e920e91,0xea70ea70ea60ea60ea50ea40ea40ea30ea20ea20ea10ea10ea00e9f0e9e0e9d,0x7210eb40eb30eb20eb10eb00eaf0eae0ead0eac0eac0eab0eaa0ea90ea90ea8,0x72c072c072c072b072a072a072907270727072607260eb70eb60eb50eb50722,0x7380ebd0ebd07360ebc07350734073407320ebb0eba07300eb9072e072e0eb8,0xecb0eca0eca0ec90ec80ec70ec60ec50ec40ec30ec20ec10ec00ebf0ebf0ebe,0xed60ed50ed50ed40ed30ed20ed2074e0ed10ed00ed00ecf0ece0ecd0ecc0746,0xee50ee40ee30ee20ee10ee00edf0ede0edd0edc0edb0eda0ed90ed80ed70ed6,0xeec076a0eeb0eeb07680eea0eea0ee90ee90ee80ee80ee70ee70ee60ee60ee5,0x7740773077207720771077107700770076f0eef0eef076e0eee0eed0eed076c,0x2970297077c077b077a077a077a077907780778077807770776077507750775,0x7810781078007800780077f077f077e077e077e077d077d077d029602960297,0x783078307820782078207820782078207820782078207820782078107810781,0x785078407840783078307830783078307830783078307830783078307830783,0xef0078907890789078907880787078707870786078607850785078507840785,0xef70ef60ef60ef50ef50ef40ef30ef30ef30ef20ef20ef20ef10ef10ef00ef0,0xf030f030f020f010f000eff0eff0efe0efe0efd0efc0efb0efa0ef90ef80ef7,0xf100f0f0f0f0f0e0f0d0f0c0f0b0f0a0f090f080f070f060f050f050f040f04,0xf1e0f1d0f1c0f1b0f1a0f190f180f170f160f150f140f130f120f110f110f10,0xf2b0f2b0f2a0f290f280f270f270f260f250f240f240f230f220f210f200f1f,0xf3a0f390f390f380f370f360f350f340f330f320f310f300f2f0f2e0f2d0f2c,0x7d50f4107d407d307d207d20f4007cf0f3f0f3f0f3e07cd0f3d0f3c07cb0f3b,0xf450f440f440f430f4207d907d907d807d807d7044d044d07d6044a044a044a,0xf520f510f500f4f0f4e0f4d0f4d0f4c0f4c0f4b0f4a0f490f480f470f470f46,0xf5e0f5d0f5d0f5c0f5b0f5a0f590f590f580f570f560f550f540f540f530f53,0xf6a0f690f680f680f670f660f660f650f640f630f630f620f610f610f600f5f,0xf760f750f740f730f720f720f710f710f700f6f0f6e0f6e0f6d0f6d0f6c0f6b,0xf7f0f7e0f7d0f7d0f7c0c7f0c7f0f7b0f7b0f7a0f790f79040f04100f780f77,0xf870f870f860f850f850f850f840f840f840f830f830f820f810f810f800f7f,0xf900f900f8f0f8f0f8f0f8e0f8d0f8c0f8c0f8b0f8a0f890f880f880f880f87,0x83208320831083108310831083008300f940f940f930f930f920f920f920f91,0xf970f970f960f960f960f960f950f950f950f95083308330833083308320832,0xf9d0f9c0f9a0f9b0f9b0f9a0f9a0f990f990f990f990f980f980f980f980f97,0xfa50fa40fa40fa40fa20fa30fa20fa20fa10fa10fa10fa00f9d0f9d0f9f0f9e,0xfac0fac0fac08420fab0faa0faa0fa90fa80fa80fa80fa70fa60fa60fa50fa5,0x84d084c084c084b084a084908490848084808470846084508450fad08440844,0x36c085608550369036908540854085308530852085208510850084f084f084e,0x379037803780377037603750374037303730372037203710370036f036d036d,0x38703860385038403830383038203810380037f037e037d037c037c037b037a,0x396039503940393039203910390038f038e038e038d038c038b038a03890388,0x3a303a103a103a0039f039e039d039c039b039b039b039a0399039803970397,0xc250c240c240c2303ac03aa03aa03a903a803a80c2203a603a603a503a40c21,0xc2f0c2e0c2e0c2d0c2c0c2b0c2a0c2a0c290c280c2803b20c270c2703b00c26,0xc3b0c3a0c3a0c390c380c370c360c360c350c340c340c330c320c310c300c30,0xc430fae0c420c420c410c400c400c400c3f0c3e0c3e0c3d0c3d0c3c0c3c0c3b,0xfb60fb60fb50fb50fb50fb40fb40fb30fb20fb10fb00c460c450faf0faf0c44,0xfbd0fbc0fbc0fbc0fbc0fbb0fbb0fbb0fba0fba0fb90fb90fb90fb80fb80fb7,0xfc50fc40fc30fc30fc30fc30fc20fc20fc20fc10fc00fc00fbf0fbf0fbe0fbe,0x8780878087708770fcc0fcc0fcb0fca0fca0fc90fc80fc70fc60fc60fc50fc5,0xfcf0fcf0fce0fce0fce0fcd0fcd087b087b087b087a087a087a087a08790879,0xfd80fd70fd60fd50fd40fd40fd40fd30fd30fd30fd20fd10fd10fd00fd00fcf,0xfdf0fdf0fde0fdd0fdd0fdc0fdc0fdc0fdb0fdb0fdb0fda0fd90fd90fd70fd8,0xfe70fe80fe70fe60fe60fe60fe50fe40fe40fe30fe20fe20fe10fe10fe00fe0,0xfef0fef0fef0fee0fed0fed0fed0fec0fec0feb0feb0beb0beb0beb0fea0fe9,0xff80ff80ff80ff70ff60ff50ff40ff40ff30ff30ff20ff20ff10ff10ff00ff0,0x1004100310031002100110000fff0fff0ffe0ffd0ffd0ffc0ffb0ffa0ffa0ff9,0x101110101010100f100e100e100d100c100b100a100910081007100710061005,0x8cb101b101a08c8101908c61018101708c4101610151014101408c010131012,0x8d808d708d708d608d508d508d408d308d208d1101c08d008ce08ce08cd08cb,0x8e6101f08e408e408e2101e08e108e0101d08de08de08dc08dc08db08da08d9,0x102408f508f508f308f308f110231022102108ed08ec102008ea08e908e808e8,0x102a0901090110290900102808fe102708fc1026102608fa08fa1025102508f7,0x90c090b102f0909090909080908102e0907102d09050905102c0904102b0903,0x9170916091509150914091309130912091209100910090f090f090e090e090d,0x103210321032091d091d1031103110311031091b091b10301030091909190918,0x1039103710381038103710361036103610361035103510351035103410331033,0x103d103d103d103d103d103d103d103c103c103c103b103b103b103a10391039,0x10401040103f103f103f103f103f103e103e103e103e103e103e103e103d103d,0x1045104510451044104410441043104210421042104110411041104110401040,0x104e104e104d104c104b104b104b104a10491049104810481048104710461045,0x10581057105610561055105510541054105310531052105110501050104f104e,0x106110611060105f105e105d105d105c105c105b105a105a1059105910591058,0x106e106d106d106c106b106a1069106810681067106610661065106410631062,0x10791078107810771077107610751074107310731072107110701070106f106f,0x108510841084108310821082108110811080107f107e107d107c107c107b107a,0x98010901090108f108e108d108d108c108b108b108a10891089108810871086,0x502050209890989098809870987098609850984098409830982098209810980]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
    by_cases hcut1 : γ ≤ ((1600:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1600:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1600:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
  · have hR0_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((1600:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1536:ℝ)*(Real.pi/2048)) ((1600:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1600:ℝ)*(Real.pi/2048)) ((1664:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
