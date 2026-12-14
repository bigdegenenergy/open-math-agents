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
  | 0 => #[0x3f1d00,0x401d00,0xe000e401d01,0x190019401d02,0x230023401d03,0x230022401c03,0x2c002c401c04,0x360034401c05,0x3e003d401c06,0x470045401c07,0x4f004d401c08,0x580054401c09,0x60005c401c0a,0x74006f411c0b,0x73006e411b0b,0x7a0074411b0c,0x81007b411b0d,0x880081411b0e,0x98008f421b0f,0x9f0095421b10,0xa5009b421b11,0xac00a0421b12,0xba00ac431b13,0xb900ab431a13,0xbf00b0431a14,0xc500b5431a15,0xd200c0441a16,0xd800c4441a17,0xde00c9441a18,0xe400ce451a18,0xea00d3451a19,0xf000d7451a1a,0xfc00e0461a1b,0xfa00dd46191b,0x10000e146191c,0x10b00e947191d,0x11100ed47191e,0x11600f148191e,0x11b00f448191f,0x12100f7481920,0x12b00fe491921,0x13501044a1922,0x13401014a1822,0x13901034a1823,0x14301084b1824,0x14d010d4c1825,0x152010f4c1826,0x15b01134d1827,0x16501174e1828,0x16a01194e1829,0x16801124e1729,0x16c01144f1729,0x17101154f172a,0x17a011750172b,0x17f011850172c,0x183011951172c,0x188011a51172d,0x185011151162d,0x18b011b52172d,0x190011b52172e,0x191011353162e,0x196011353162f,0x19f0113541630,0x1a20114551630]
  | 1 => #[0x1a70114551631,0x1af0114561632,0x1ac010a561532,0x1b4010c571533,0x1bc0112581534,0x1c30118591535,0x1cb011d5a1536,0x1ce01235b1536,0x1cf01235b1437,0x1d601285c1438,0x1d9012d5d1438,0x1dd012d5d1439,0x1e001325e1439,0x1e501325e143a,0x1e701385f143a,0x1e301385f133a,0x1ea013d60133b,0x1ec014161133b,0x1f1014161133c,0x1f3014662133c,0x1ef014662123c,0x1f9014b63133d,0x1f5014b63123d,0x1f7015064123d,0x1fb015064123e,0x1fd015465123e,0x1f8015465113e,0x1fa015966113e,0x200015e67113f,0x202016268113f,0x1fd016268103f,0x1ff016669103f,0x1f90166690f3f,0x1fb016b6a0f3f,0x1f8016b6a0f3e,0x1f1016b6a0e3e,0x1ee016b6a0e3d,0x1eb016b6a0e3c,0x1e20166690d3c,0x1df0166690d3b,0x1dc0166690d3a,0x1d50166690c3a,0x1da0162680d3a,0x1d00162680c39,0x1cb015e670c38,0x1c8015e670c37,0x1bf0159660b37,0x1bc0159660b36,0x1b90159660b35,0x1b70154650b35,0x1b20150640b34,0x1af0150640b33,0x1a9014b630b32,0x1a3014b630a32,0x19d0146620a31,0x19a0146620a30,0x1970141610a30,0x1940141610a2f,0x18b013d60092f,0x18e013d600a2e,0x18301385f092d,0x18001385f092c,0x17d01325e092c,0x17a01325e092b]
  | 2 => #[0x177012d5d092b,0x174012d5d092a,0x16d01285c0929,0x16801285c0829,0x16201235b0828,0x15b011d5a0827,0x158011d5a0826,0x1550118590826,0x1520118590825,0x1460112580724,0x14b0112580824,0x1480112580823,0x13f010c570723,0x13c010c570722,0x1390106560722,0x1360106560721,0x12f0100550720,0x12800fa54071f,0x12000f453071e,0x11c00f453061e,0x11900f453061d,0x11200ed52061c,0x10f00ed52061b,0x10a00e751061b,0x10700e751061a,0x10200e050061a,0xff00e0500619,0xfa00d94f0619,0xf700d94f0618,0xef00d14e0617,0xec00d14e0616,0xe900d14e0516,0xe100ca4d0515,0xd800c24c0514,0xd500c24c0513,0xcf00b94b0513,0xcc00b94b0512,0xc300b14a0511,0xc000b14a0411,0xb600a8490410,0xb400a849040f,0xac009e48040f,0xaa009e48040e,0x9f009447040d,0x9c009447040c,0x91008946040b,0x8e008946040a,0x82007d450409,0x80007d450309,0x730070440308,0x710070440307,0x620061430306,0x610061430305,0x51004f420305,0x4f004f420304,0x4f004f420203,0x380038410303,0x380038410302,0x90008400201,0x400200,0x3f0200,0x3e0200,0x3e0201,0x3e0202]
  | 3 => #[0x3d0203,0x3d0103,0x3d0104,0x3c0105,0x3b0106,0x3b0107,0x3a0108,0x3a0008,0x3a0109,0x39010a,0x39000b,0x39000c,0x38000d,0x38000e,0x37000f,0x370010,0x360011,0x360012,0x360013,0x350014,0x350015,0x350016,0x350017,0x340018,0x340019,0x34001a,0x34001b,0x34001c,0x33001c,0x33001d,0x33001e,0x33001f,0x330020,0x330021,0x330022,0x330023,0x330024,0x330025,0x330026,0x330027,0x330028,0x330029,0x33002a,0x33002b,0x34002b,0x34002c,0x34002d,0x34002e,0x35002e,0x35002f,0x350030,0x360031,0x360032,0x360033,0x370033,0x370034,0x380035,0x380036,0x390036,0x390037,0x3a0037,0x3a0038,0x97000e3b0138,0x98000e3b0139]
  | 4 => #[0x3b0039,0x9c000e3c0139,0x9e000e3c013a,0xa1000e3d013a,0xa2000e3d013b,0xa5000e3e013b,0xd7001d3e023b,0xda001d3f023b,0xdc001d3f023c,0xdf001d40023c,0xe0001d40023d,0xe3003841023d,0x105003841033d,0x107004f42033d,0xe5004f42023d,0x10c006143033e,0x10e007044033e,0x110007d45033e,0x12a007d45043e,0x12e008946043f,0x131009447043f,0x133009e48043f,0x13500a849043f,0x14d00b14a053f,0x14f00b94b053f,0x15100c24c053f,0x16200c24c063f,0x16500ca4d063f,0x16700d14e063f,0x16500d14e063e,0x16700d94f063e,0x16900e050063e,0x17800e050073e,0x17800e751073d,0x17a00ed52073d,0x17700ed52073c,0x18600f453083c,0x17a00f453073c,0x18300f453083b,0x18500fa54083b,0x18200fa54083a,0x185010055083a,0x18c0100550939,0x1880100550938,0x18b0106560938,0x1880106560937,0x1900106560a37,0x18c0106560a36,0x1850106560936,0x1890106560a35,0x18c010c570a35,0x188010c570a34,0x185010c570a33,0x187010c570b32,0x184010c570b31,0x180010c570b30,0x17c010c570b2f,0x178010c570b2e,0x175010c570b2d,0x179010c570c2d,0x1720106560c2c,0x16e0106560c2b,0x16a0106560c2a,0x1660106560c29]
  | 5 => #[0x16a0106560d29,0x1660106560d28,0x15b0100550c27,0x15e0100550d27,0x15a0100550d26,0x1560100550d25,0x14e00fa540d24,0x14a00fa540d23,0x14d00fa540e23,0x14900fa540e22,0x14000f4530e21,0x13c00f4530e20,0x13400ed520e1f,0x13000ed520e1e,0x12c00ed520e1d,0x12700e7510e1d,0x12300e7510e1c,0x12100e7510f1b,0x11c00e0500f1b,0x11800e0500f1a,0x11400e0500f19,0x10f00d94f0f19,0x10b00d94f0f18,0x10200d14e0f17,0xfd00d14e0f16,0xff00d14e1016,0xf500ce4d1015,0xf000ca4d0f14,0xf100cd4d1014,0xe700c94c1013,0xe300c84c1012,0xdd00c34b1012,0xd900c24b1011,0xcf00bb4a1010,0xcb00b94a100f,0xc500b549110f,0xc100b349110e,0xbc00b049110d,0xb100a748110c,0xa5009d47110b,0xa1009a47110a,0x99009246110a,0x95008f461109,0x91008c461108,0x870083451108,0x790076441107,0x750073441206,0x650064431205,0x610061431204,0x530052421204,0x4f004f421203,0x380038411202,0x380038411201,0x401300,0x3f1300,0x3f1200,0x3e1301,0x3d1301,0x3d1302,0x3c1303,0x3b1304,0x3b1305,0x3a1405,0x3a1406]
  | 6 => #[0x391407,0x391408,0x381408,0x381409,0x37140a,0x36140b,0x36140c,0x35140c,0x35140d,0x34150d,0x34150e,0x33150f,0x331510,0x321510,0x321511,0x311512,0x301513,0x301514,0x2f1514,0x2f1515,0x2e1615,0x2e1616,0x2d1617,0x2c1618,0x2c1619,0x2b1619,0x2b161a,0x2a171b,0x2a171c,0x29161c,0x29171d,0x28171e,0x27171f,0x271720,0x261721,0x251721,0x251822,0x241823,0x241824,0x231824,0x231825,0x221826,0x211827,0x201828,0x201928,0x201929,0x1f1929,0x1f192a,0x3e001f1f192b,0x4600241e192c,0x4e00291d192d,0x65003c1d192e,0x6d00431d1a2e,0x7f00521d1a2f,0x7300471c1a2f,0x8500551c1a30,0x9500621c1a31,0x8a00591b1a31,0x9a00651b1a32,0xa800711b1a33,0xae00761b1b33,0xbb00811b1b34,0xb300791a1b34,0xc000831a1b35]
  | 7 => #[0xcd008d1a1b36,0xd900961a1b37,0xe900a41a1c38,0xf400ab1a1c39,0xff00b31a1c3a,0x10a00ba1a1c3b,0x10e00bf1a1d3b,0x11800c61a1d3c,0x11e00cb1b1d3c,0x12800d11b1d3d,0x12c00d71b1e3d,0x13b00e11c1e3e,0x14000e51d1e3e,0x14900ea1d1e3f,0x14e00ee1e1e3f,0x15200f41e1f3f,0x15600f71f1f3f,0x15b00fb201f3f,0x15f00fe211f3f,0x168010722203f,0x16c010a23203f,0x170010e24203f,0x174011125203f,0x16c010c25203e,0x174011526213e,0x178011827213e,0x17c011b28213e,0x174011728213d,0x178011a29213d,0x17c011d2a213d,0x17401192a213c,0x177011d2a223c,0x17b01212b223c,0x17f01242c223c,0x177011f2c223b,0x17b01232d223b,0x17701212e223a,0x17b01252f223a,0x17e01292f233a,0x17601242f2339,0x17a0128302339,0x1770127312338,0x1730125322337,0x1770129332337,0x16f0124332336,0x176012c342436,0x16e0127342435,0x172012a352435,0x16b0126352434,0x16f0129362434,0x1670125362433,0x16c0128372433,0x1640124372432,0x1680127382432,0x1610123382431,0x167012a392531,0x1600125392530,0x156011d39242f,0x158012039252f,0x15c01243a252f,0x155011f3a252e,0x15901233b252e,0x152011e3b252d,0x14f011d3c252c]
  | 8 => #[0x14801183c252b,0x14501173d252a,0x13f01153d2629,0x14401193e2629,0x13d01143e2628,0x136010f3e2627,0x13a01133f2627,0x133010e3f2626,0x12c01093f2625,0x12a0108402624,0x1230103402623,0x1240105402723,0x11d0100402722,0x11a00ff412721,0x11300f9412720,0x10c00f441271f,0x10500ee41271e,0x10a00f342271e,0x10300ed42271d,0xfc00e842271c,0xf600e342281b,0xef00de42281a,0xee00dc42271a,0xe800d8422819,0xe100d2422818,0xda00cc422817,0xd900cc432816,0xd200c6432815,0xcb00c0432814,0xc400ba432813,0xbd00b4432812,0xbd00b5432912,0xb700af432911,0xb000a9432910,0xa900a243290f,0xa1009b42290f,0x9a009442290e,0x92008e42290d,0x8b008742290c,0x84008142290b,0x7d007a42290a,0x760074422a09,0x70006d422a08,0x5b005a412907,0x5c005a412a07,0x540053412a06,0x4d004c412a05,0x460045412a04,0x3f003f412a03,0x250025402a03,0x1a001a402a02,0xf000f402a01,0x402a00,0x3f2a00,0x3f2b00,0x3f2b01,0x3e2b02,0x3e2b03,0x3d2b04,0x3d2b05,0x3c2b06,0x3c2b07,0x3b2b07,0x3b2b08]
  | 9 => #[0x3a2b09,0x3a2b0a,0x3a2c0a,0x392c0b,0x392c0c,0x382c0d,0x382c0e,0x372c0f,0x362c10,0x362c11,0x352c12,0x342c13,0x342c14,0x332c15,0x332d15,0x322d16,0x2d0024322d17,0x312d17,0x300026312d18,0x330028302d19,0x4e0041302d1a,0x37002b2f2d1a,0x5100442f2d1b,0x5500462e2d1c,0x4100332d2d1c,0x5900492d2d1d,0x5d004d2c2d1e,0x70005e2c2d1f,0x6400532b2e1f,0x7700642b2e20,0x6900572a2e20,0x7b00682a2e21,0x6e005b292e21,0x80006b292e22,0x85006f282e23,0x8a0073272e24,0x8f0077262e25,0x94007b252e26,0x99007f242e27,0xa8008d242e28,0xa20086232f28,0xb00093232f29,0xa7008b222f29,0xb50097222f2a,0xbb009c212f2b,0xb20093202f2b,0xc100a0202f2c,0xc600a41f2f2d,0xcc00a81e2f2e,0xd200ac1d2f2f,0xca00a51c2f2f,0xda00b41c3030,0xd300ad1b3030,0xe000b81b3031,0xd900b11a3031,0xe600bc1a3032,0xec00c1193033,0xf200c5183034,0xeb00bf173034,0xf800ca173035,0xfe00ce163036,0x10d00db163137,0x10700d6153137,0x10500d2153037]
  | 10 => #[0x11300df153138,0x10e00da143138,0x11a00e4143139,0x11400de133139,0x12000e813313a,0x12c00f113313b,0x12600ec12313b,0x13200f512313c,0x13500f912323c,0x12f00f411323c,0x13b00fd11323d,0x13600f810323d,0x141010110323e,0x14f010d10333f,0x14d010a10323f,0x152011110343f,0x147010810343e,0x13b00ff10343d,0x140010411343d,0x13500fb11343c,0x13700fe11353c,0x13a00ff12343c,0x13d010212353c,0x13100f912353b,0x13600fe13353b,0x12b00f513353a,0x12400f0143539,0x11e00ec153538,0x11800e7163537,0x11d00ed173537,0x11100e3173536,0x11400e6173636,0x11a00eb183636,0x10e00e1183635,0x11300e7193635,0x10700dd193634,0x10d00e21a3634,0x10100d81a3633,0x10700de1b3633,0x10100da1c3632,0xf500cf1c3631,0xfc00d51d3631,0xf600d11e3630,0xe900c61e362f,0xf000cd1f362f,0xea00c920362e,0xe500c421362d,0xdf00c022362c,0xe100c222372c,0xdc00be23372b,0xd600ba24372a,0xca00af243729,0xd100b6253729,0xcc00b2263728,0xbf00a7263727,0xba00a3273726,0xb5009f283725,0xb0009b293724,0xab00972a3723,0xa700942b3722,0x9900872b3721,0xa200902c3721,0x9400832c3720,0x9e008d2d3720]
  | 11 => #[0x9000802d371f,0x8d007e2e381e,0x89007b2f381d,0x78006b2f371c,0x7a006d2f381c,0x86007830381c,0x76006a30381b,0x73006731381a,0x6f0065323819,0x5e0054323818,0x5b0052333817,0x590051343816,0x44003d343815,0x580050353815,0x43003c353814,0x42003c363813,0x270021363812,0x280023373811,0x2b0026383810,0x38380f,0x39380e,0x39380d,0x3a390c,0x3a390b,0x3b380a,0x3b390a,0x3b3909,0x3c3908,0x3c3907,0x3d3906,0x3d3905,0x3d3904,0x3e3904,0x3e3903,0x3e3902,0x3f3901,0x3f3900,0x403900,0xf000f403901,0x1c001c403902,0x270027403903,0x320031403904,0x4f004e413905,0x570056413906,0x5f005e413907,0x670066413a08,0x70006e413a09,0x77007541390a,0x780075413a0a,0x80007d413a0b,0x880085413a0c,0x90008d413a0d,0x980094413a0e,0xa1009c413a0f,0xa900a3413a10,0xb100ab413a11,0xb900b2413a12,0xc100b9413a13,0xc900c1413a14,0xd100c8413a15,0xd900cf413a16,0xe000d6413a17,0xda00d0403a17,0xe200d7403a18]
  | 12 => #[0xea00de403a19,0xf200e6403a1a,0xfa00ed403a1b,0x10200f3403a1c,0xfc00ee3f3a1c,0x10400f53f3a1d,0x10c00fc3f3a1e,0x11401033f3a1f,0x10f00fd3e3a1f,0x11701043e3a20,0x11f010b3e3a21,0x123010e3d3b22,0x12a01143d3a23,0x12b01153d3b23,0x12e01173c3b24,0x136011e3c3b25,0x13a01203b3b26,0x14201273b3b27,0x14a012d3b3b28,0x14601293a3b28,0x14e01303a3b29,0x1520132393b2a,0x15a0139393b2b,0x1550135383b2b,0x15e013b383b2c,0x1590137373b2c,0x162013e373b2d,0x16a0145373b2e,0x1660141363b2e,0x16f0147363b2f,0x16a0143353b2f,0x173014a353b30,0x177014d343b31,0x17c014f333b32,0x1800152323b33,0x1850155313b34,0x18a0158303b35,0x18e015b2f3b36,0x18a01572e3b36,0x193015e2e3b37,0x18f015a2d3b37,0x19801612d3b38,0x194015d2c3b38,0x19d01642c3b39,0x19b01632b3c39,0x19f01642a3b3a,0x19d0163293c3a,0x1a40167293b3b,0x1a20166283c3b,0x1a70169273c3c,0x1a30166263c3c,0x1a00162253c3c,0x1a90169253c3d,0x1a50166243c3d,0x1a10162233c3d,0x1ab0169233c3e,0x1a70166223c3e,0x1a30162213c3e,0x19f015f203c3e,0x1a90166203c3f,0x1a501621f3c3f,0x1a1015f1e3c3f,0x19d015b1d3c3f,0x19901581c3c3f]
  | 13 => #[0x19501541b3c3f,0x19101501a3c3f,0x18d014d193c3f,0x1830145193c3e,0x17f0141183c3e,0x1740139183c3d,0x1700135173c3d,0x165012d173c3c,0x15a0124173c3b,0x14f011b173c3a,0x1440112173c39,0x1390109173c38,0x12d0100173c37,0x12700fb183c36,0x11b00f1183c35,0x10f00e7183c34,0x10800e2193c33,0xfc00d7193c32,0xf500d21a3c31,0xe800c71a3c30,0xef00cd1b3c30,0xe200c11b3c2f,0xdb00bc1c3c2e,0xcd00b01c3c2d,0xd500b71d3c2d,0xc700ab1d3c2c,0xce00b21e3c2c,0xc000a51e3c2b,0xba00a01f3c2a,0xaa00921f3c29,0xb3009b203c29,0xa4008c203c28,0x9d0087213c27,0x960081223c26,0x8f007b233c25,0x7d006a233c24,0x890076243c24,0x760064243c23,0x6f005e253c22,0x590048253c21,0x670057263c21,0x600051273c20,0x53003b273c1f,0x500039283c1e,0x4d0036293c1d,0x490034293c1c,0x4900342a3c1c,0x4600312a3c1b,0x42002f2b3c1a,0x3e002c2b3c19,0x3e002c2c3c19,0x3a00292c3c18,0x3600262d3c17,0x3100232e3c16,0x2d00202e3c15,0x2d00202f3c15,0x28001c2f3c14,0x28001c303c14,0x230018303c13,0x1d0015313c12,0x170010323c11,0x11000c323c10,0x11000c333c10,0xa0007333c0f]
  | 14 => #[0x30002343c0e,0x343c0d,0x353c0d,0x353c0c,0x363c0c,0x363c0b,0x373c0a,0x383c09,0x383c08,0x393c08,0x393c07,0x3a3c06,0x3a3c05,0x3b3c05,0x3b3c04,0x3c3c03,0x3d3c02,0x3d3c01,0x3e3c01,0x3f3c00,0x403c00,0x10000f403c01,0x380038413c01,0x3a003a413c02,0x520052423c03,0x580057423c04,0x660065433b04,0x6b006b433c05,0x7c007b443c06,0x7c007b443b06,0x820081443b07,0x920090453c08,0xa0009e463b09,0xa600a3463b0a,0xb300b0473b0b,0xb900b6473b0c,0xc000bd483b0c,0xc600c2483b0d,0xd300ce493b0e,0xd900d4493b0f,0xe500df4a3b10,0xeb00e44a3b11,0xf600ef4b3b12,0xfc00f54b3b13,0x10800ff4c3b14,0x10e01044c3b15,0x119010f4d3b16,0x11f01144d3b17,0x12a011e4e3b18,0x13001234e3b19,0x13a012d4f3b1a,0x14101324f3b1b,0x14b013b503b1c,0x1510140503b1d,0x1580145503b1e,0x15c0149513b1e,0x162014e513b1f,0x1680153513b20,0x16f0158513b21,0x172015c523b21,0x1790161523b22,0x17f0166523b23,0x186016b523b24,0x1900173533b25]
  | 15 => #[0x1960178533b26,0x19d017d533b27,0x19c017c533a27,0x1a30182533b28,0x1aa0187533b29,0x1ac0188543a29,0x1b3018d543a2a,0x1b90192543a2b,0x1c00196543a2c,0x1c7019b543a2d,0x1cd019f543a2e,0x1d401a4543a2f,0x1db01a8543a30,0x1e201ad543a31,0x1e801b1543a32,0x1ec01b3533a33,0x1f301b7533a34,0x1fa01bc533a35,0x20101c0533a36,0x1fe01be523a36,0x20501c2523a37,0x20c01c6523a38,0x20a01c4513a38,0x20801c1513938,0x21101c8513a39,0x20f01c5513939,0x21401c750393a,0x21801c94f393b,0x21d01cb4e393c,0x21b01c94d393c,0x22201cd4d393d,0x21f01cb4c393d,0x22601ce4c393e,0x22401cc4b393e,0x22101ca4a393e,0x21f01c849393e,0x22601cc49393f,0x22201c748383f,0x22401ca48393f,0x21f01c547383f,0x21d01c346383f,0x21a01c145383f,0x21801bf44383f,0x21501bd43383f,0x21201bb42383f,0x21001b941383f,0x20d01b740383f,0x20601b340383e,0x20201b03f383e,0x1fe01ab3e373e,0x1ff01ae3e383e,0x1fc01ab3d383e,0x1f301a43d373d,0x1f001a13c373d,0x1ec019e3b373d,0x1e5019a3b373c,0x1e101973a373c,0x1d6018f39373b,0x1d3018c38373b,0x1cb018738373a,0x1c7018437373a,0x1bf017f373739,0x1bb017b363739,0x1b30176363738]
  | 16 => #[0x1ae0170353638,0x1a6016b353637,0x19e0165353636,0x19a0161343636,0x191015b343635,0x18d0158333635,0x1850152333634,0x17d014c333633,0x1780148323633,0x1700141323632,0x1630137313631,0x15a0130313630,0x151012931362f,0x148012231362e,0x147012031352e,0x142011b30352e,0x139011430352d,0x130010d30352c,0x127010530352b,0x11d00fd30352a,0x11400f6303529,0x10a00ed303528,0x10000e5303527,0xf600dd303526,0xec00d4303525,0xe200cb303524,0xe000c9303424,0xd700c2303523,0xcb00b6303422,0xc000ac303421,0xb400a2303420,0xbc00aa313420,0xb100a031341f,0xa5009531341e,0x98008931341d,0x8b007d31341c,0x95008732341c,0x88007a32341b,0x79006d32341a,0x69005e323419,0x57004d323418,0x65005b333318,0x55004b333417,0x3c0034333316,0x16000f333315,0x3b0033343315,0x14000e343314,0x343313,0x353312,0x353311,0x353310,0x363310,0x36330f,0x37330e,0x37330d,0x38330c,0x38330b,0x38320b,0x39330a,0x393309,0x3a3208,0x3a3207,0x3b3207,0x3b3206]
  | 17 => #[0x3b3205,0x3c3205,0x3c3204,0x3d3203,0x3d3202,0x3e3201,0x3e3200,0x3f3200,0x403200,0xf000f403201,0xf000f403101,0x3a0039413102,0x40003f413103,0x520051423103,0x570056423104,0x6a0069433105,0x70006f433106,0x7b007a443106,0x81007f443107,0x90008e453108,0x950093453109,0xa400a146310a,0xa900a646310b,0xb100ae47310b,0xb600b247300c,0xc300bf48310d,0xc900c448310e,0xcf00ca49300e,0xd500cf49300f,0xdb00d54a300f,0xe100da4a3010,0xec00e54b3011,0xf200ea4b3012,0xfd00f44c3013,0x10800fe4d3014,0x10d01024d3015,0x11201074e3015,0x118010c4e3016,0x11d01104f3016,0x12201154f3017,0x12d011e503018,0x1320123503019,0x1320122502f19,0x13c012b512f1a,0x140012f522f1a,0x1460133522f1b,0x14f013b532f1c,0x1550140532f1d,0x15f0148542f1e,0x168014f552f1f,0x1720157562f20,0x177015b562f21,0x1810163572f22,0x1890168582e23,0x192016f592e24,0x1980173592e25,0x1a101795a2e26,0x1aa01805b2e27,0x1b301865c2e28,0x1b9018a5c2e29,0x1bc018c5d2e29,0x1c2018f5d2e2a,0x1c501925e2e2a,0x1ca01955e2e2b]
  | 18 => #[0x1c901935e2d2b,0x1d201985f2d2c,0x1d8019b5f2d2d,0x1db019d602d2d,0x1e001a0602d2e,0x1e901a5612d2f,0x1ef01a7612d30,0x1f201a9622d30,0x1f801ac622d31,0x20001b0632d32,0x1ff01ad632c32,0x20701b0642c33,0x20d01b2642c34,0x21501b6652c35,0x21b01b7652c36,0x21e01b9662c36,0x22401ba662c37,0x22c01bd672c38,0x22a01b8672b38,0x23001b9672b39,0x23601ba672b3a,0x23801bb682b3a,0x23e01bc682b3b,0x24401bd682b3c,0x24201b8682a3c,0x24801b8682a3d,0x24d01b9682a3e,0x24b01b368293e,0x25101b368293f,0x24f01b367293f,0x24d01b266293f,0x24a01ac66283f,0x24801ab65283f,0x24601ab64283f,0x24001aa64283e,0x23e01a464273e,0x23e01aa63283e,0x23c01a363273e,0x23901a362273e,0x23101a161273d,0x22f01a160273d,0x227019f5f273c,0x22401995f263c,0x22201985e263c,0x21c01975e263b,0x21a01965d263b,0x21101945c263a,0x20f01935b263a,0x20901925b2639,0x204018b5a2539,0x1fe018a5a2538,0x1fc0189592538,0x1f90187582538,0x1f30186582537,0x1ea0183572536,0x1e80181562536,0x1e2017f562535,0x1e0017b562435,0x1df017e552535,0x1d9017c552534,0x1d70177552434,0x1d40175542434,0x1ce0173542433,0x1cb0172532433]
  | 19 => #[0x1c5016f532432,0x1c2016d522432,0x1bc016b522431,0x1b30166512430,0x1b00164502430,0x1aa016250242f,0x19f01594f232e,0x19901564f232d,0x19601534e232d,0x18c014e4d232c,0x186014b4d232b,0x18301484c232b,0x17c01454c232a,0x17601414c2329,0x173013e4b2329,0x171013b4b2229,0x16701354a2228,0x16101314a2227,0x15b012d4a2226,0x157012a492226,0x1510126492225,0x147011f482224,0x13c0117472223,0x1360113472222,0x1340110472122,0x12a0108462121,0x1230104462120,0x11800fb45211f,0x11200f745211e,0x10b00f245211d,0x10600ed44211d,0x10000e844211c,0xf900e344211b,0xf800e244201b,0xec00d743201a,0xe600d2432019,0xdf00cd432018,0xd900c7422018,0xd200c2422017,0xcb00bc422016,0xc500b7422015,0xb700aa412014,0xb000a4412013,0xaf00a3411f13,0xa8009d411f12,0xa10097411f11,0x990091411f10,0x910088401f10,0x890081401f0f,0x81007b401f0e,0x790074401f0d,0x72006d401f0c,0x6a0065401f0b,0x690065401e0b,0x61005d401e0a,0x50004d3f1e0a,0x4600433f1e09,0x3b00393f1e08,0x2f002d3f1e07,0x20001f3f1e06,0x500043f1e05,0x3f1e04,0x3f1e03,0x3f1d03]
  | 20 => #[0x3f1d02,0x3f1d01,0x3f1800,0x401800,0xd000d401701,0x180018401702,0x220021401703,0x2b002a401704,0x340032401705,0x3c003a401706,0x3c003a401606,0x450042401707,0x4d004a401708,0x4c0049401608,0x540050401609,0x5c005740160a,0x70006a41160b,0x77007041160c,0x7d007641160d,0x84007b41160e,0x83007a41150e,0x93008942150f,0x99008e421510,0xa00093421511,0xa60097421512,0xb400a3431513,0xba00a8431514,0xc000ac431515,0xcc00b6441516,0xcb00b4441416,0xd100b8441417,0xd700bb441418,0xdd00c1451418,0xe200c4451419,0xe800c745141a,0xf300cf46141b,0xf900d246141c,0x10300d947141d,0x10700d747131e,0x10c00db48131e,0x11100dd48131f,0x11700df481320,0x12100e3491321,0x12a00e74a1322,0x12800e04a1222,0x13000e94a1323,0x13900ec4b1324,0x13700e44b1224,0x14000e64c1225,0x14500e64c1226,0x14e00e84d1227,0x15700e94e1228,0x15c00e94e1229,0x15900de4e1129,0x15d00de4f1129,0x16200de4f112a,0x16a00e050112b,0x16f00e050112c,0x17300e751112c,0x17700e751112d,0x17b00ed52112d,0x18000ed52112e,0x18300f453112e,0x18400f453102f]
  | 21 => #[0x18c00fa541030,0x18f0100551030,0x1940100551031,0x19b0106561032,0x1970106560f32,0x1a3010c571033,0x1a60112580f34,0x1ad0118590f35,0x1b4011d5a0f36,0x1b601235b0f36,0x1b601235b0e37,0x1bc01285c0e38,0x1bf012d5d0e38,0x1c3012d5d0e39,0x1c501325e0e39,0x1c901325e0e3a,0x1cb01385f0e3a,0x1c501385f0d3a,0x1cb013d600d3b,0x1cd0141610d3b,0x1d10141610d3c,0x1d30146620d3c,0x1cc0146620c3c,0x1d8014b630d3d,0x1d1014b630c3d,0x1d30150640c3d,0x1d60150640c3e,0x1d80154650c3e,0x1d00154650b3e,0x1d20159660b3e,0x1d6015e670b3f,0x1d80162680b3f,0x1ce0162680a3f,0x1cf0166690a3f,0x1c3016669093f,0x1c5016b6a093f,0x1c3016b6a093e,0x1b5016b6a083e,0x1b4016b6a083d,0x1a3016b6a073d,0x1a2016b6a073c,0x1a1016669073c,0x1a0016669073b,0x19f016669073a,0x18c016669063a,0x18b016268063a,0x18a0162680639,0x189015e670638,0x188015e670637,0x1700159660537,0x16f0159660536,0x16f0159660535,0x16e0154650535,0x16d0150640534,0x1500150640434,0x1500150640433,0x14f014b630432,0x14e0146620431,0x14e0146620430,0x14d0141610430,0x14d014161042f,0x13d013d60032f,0x13d013d60032e,0x13801385f032d]
  | 22 => #[0x13801385f032c,0x13201325e032c,0x13201325e032b,0x12d012d5d022b,0x12d012d5d032a,0x12801285c0229,0x12301235b0228,0x11d011d5a0227,0x11d011d5a0226,0x1180118590226,0x1180118590225,0x1120112580124,0x1120112580123,0x10c010c570123,0x10c010c570122,0x1060106560122,0x1060106560121,0x1000100550120,0x1000100550020,0xfa00fa54011f,0xf400f453001e,0xf400f453001d,0xed00ed52001c,0xed00ed52001b,0xe700e751001b,0xe700e751001a,0xe000e050001a,0xe000e0500019,0xd900d94f0019,0xd900d94f0018,0xd100d14e0017,0xd100d14e0016,0xca00ca4d0015,0xc200c24c0014,0xc200c24c0013,0xb900b94b0013,0xb900b94b0012,0xb100b14a0011,0xa800a8490010,0xa800a849000f,0x9e009e48000f,0x9e009e48000e,0x94009447000d,0x94009447000c,0x89008946000b,0x89008946000a,0x7d007d450009,0x700070440008,0x700070440007,0x610061430006,0x610061430005,0x4f004f420005,0x4f004f420004,0x4f004f420003,0x380038410003,0x380038410002,0x400001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3e0002,0x3d0003,0x3d0004]
  | 23 => #[0x3c0005,0x3b0006,0x3b0007,0x3a0009,0x39000a,0x340119,0x34011a,0x34011b,0x34011c,0x33011c,0x33011d,0x33011e,0x33011f,0x330220,0x330221,0x330222,0x330223,0x330224,0x150001330325,0x2d0006330326,0x330226,0x3d000b330327,0x49000f330328,0x540012330329,0x5d001533032a,0x7c002433042b,0x86002934042b,0x8d002a34042c,0x94002c34042d,0x9a002d34042e,0xa3003035042e,0xa9003135042f,0xae0032350430,0xbd003f350530,0xca0041360531,0xcf0042360532,0xd40043360533,0xda0044370533,0xec0051370634,0xf70053380635,0xfb0053380636,0x1010054390636,0x1050054390637,0x10a00553a0637,0x10f00553a0638,0x11a00623a0738,0x11f00623b0738,0x12300623b0739,0x12800633c0739,0x12c00633c073a,0x13000633d073a,0x13f00703d083b,0x14300703e083b,0x13800633e073b,0x14700713f083b,0x14b00713f083c,0x14f007140083c,0x153007140083d,0x156007141083d,0x160007e41093d,0x163007e42093d,0x16a007e43093e,0x16d007e44093e,0x176008b440a3e]
  | 24 => #[0x179008b450a3e,0x170007e45093e,0x180008b460a3f,0x1830094470a3f,0x186009e480a3f,0x18e009e480b3f,0x19100a8490b3f,0x19400b14a0b3f,0x19600b94b0b3f,0x19900c24c0b3f,0x1a100c24c0c3f,0x1a400ca4d0c3f,0x1a600d14e0c3f,0x1a200d14e0c3e,0x1a500d94f0c3e,0x1ac00d94f0d3e,0x1ae00e0500d3e,0x1a800e0500c3e,0x1ad00e7510d3d,0x1b000ed520d3d,0x1ac00ed520d3c,0x1b200ed520e3c,0x1b400f4530e3c,0x1b000f4530e3b,0x1b300fa540e3b,0x1af00fa540e3a,0x1b10100550e3a,0x1b30100550f39,0x1ae0100550f38,0x1b10106560f38,0x1ad0106560f37,0x1b10106561037,0x1ad0106561036,0x1a90106560f36,0x1a90106561035,0x1ab010c571035,0x1a7010c571034,0x1a2010c571132,0x19d010c571131,0x199010c571130,0x194010c57112f,0x190010c57112e,0x18b010c57112d,0x18e010c57122d,0x186010656122c,0x182010656122b,0x17d010656122a,0x1790106561229,0x17b0106561329,0x1760106561328,0x16c0100551227,0x16e0100551327,0x16a0100551326,0x1650100551325,0x15d00fa541324,0x15800fa541323,0x15a00ff541423,0x15500fe541422,0x14d00fe531421,0x14800fd531420,0x13f00fc52141f,0x13b00fb52141e,0x13600fa52141d,0x13200f951141d]
  | 25 => #[0x12d00f851141c,0x12a00fc51151b,0x12500f950151b,0x12100f850151a,0x11c00f6501519,0x11700f24f1519,0x11300f14f1518,0x10900eb4e1517,0x10500e84e1516,0xfb00e24d1515,0xf600df4d1514,0xf700e24d1614,0xed00da4c1613,0xe800d74c1612,0xe300d24b1612,0xde00cf4b1611,0xd300c64a1610,0xcf00c34a160f,0xc800bd49160f,0xc400bb49170e,0xc000b749170d,0xb400ac48160c,0xb400ad48170c,0xa800a247170b,0xa4009f47170a,0x9c009646170a,0x970093461709,0x93008f461708,0x8a0086451708,0x7b0078441707,0x770075441806,0x670065431805,0x620061431804,0x540053421804,0x50004f421803,0x380038411802,0x380038411801,0x3f1900,0x3e1901,0x3d1901,0x3d1902,0x3c1903,0x3b1904,0x3b1905,0x3a1905,0x3a1906,0x391907,0x391908,0x381a08,0x381a09,0x371a0a,0x361a0b,0x361a0c,0x351a0c,0x351a0d,0x341a0d,0x341a0e,0x331a0f,0x331a10,0x321b10,0x321b11,0x311b12,0x301b13,0x301b14]
  | 26 => #[0x2f1b14,0x2f1b15,0x2e1b15,0x2e1b16,0x2d1b17,0x2c1c18,0x2c1c19,0x2b1c19,0x2b1c1a,0x2a1c1b,0x2a1c1c,0x291c1c,0x291c1d,0x281c1e,0x271c1f,0x271d1f,0x271d20,0x261d21,0x251d21,0x251d22,0x241d23,0x241d24,0x231d24,0x231d25,0x221d26,0x221e26,0x211e27,0x1e000b201e28,0x47002a201e29,0x2d00141f1e29,0x4f00301f1e2a,0x6600431f1e2b,0x6d00481e1e2c,0x72004e1e1f2c,0x7900521d1f2d,0x8a00611d1f2e,0x9a006e1d1f2f,0x9000651c1f2f,0xa000721c1f30,0xae007e1c1f31,0xa500761b1f31,0xb800861b2032,0xc500911b2033,0xd2009b1b2034,0xca00941a2034,0xd7009e1a2035,0xe300a71a2036,0xe700ac1a2136,0xf300b41a2137,0xfe00bd1a2138,0x10900c51a2139,0x11400cc1a213a,0x11800d11a223a,0x12200d81a223b,0x12c00df1a223c,0x13200e41b223c,0x13b00eb1b223d,0x13f00ef1b233d,0x14e00fa1c233e,0x15200fe1d233e,0x15601021d243e,0x15f01081d243f,0x164010c1e243f,0x16801101f243f]
  | 27 => #[0x16c011320243f,0x174011b21253f,0x171011721243f,0x178011f22253f,0x17c012223253f,0x180012524253f,0x185012925253f,0x17c012425253e,0x183012b26263e,0x187012e27263e,0x18b013228263e,0x183012d28263d,0x187013029263d,0x18b01332a263d,0x182012e2a263c,0x18501322a273c,0x18901362b273c,0x18d01392c273c,0x18501342c273b,0x18901372d273b,0x18501362e273a,0x18901392f273a,0x18301382f2839,0x187013b302839,0x1850137302739,0x183013a312838,0x17f0138322837,0x183013b332837,0x17b0136332836,0x17f013a342836,0x1770135342835,0x17b0138352835,0x1730133352834,0x1760137352934,0x17a013a362934,0x1720135362933,0x1760139372933,0x16e0134372932,0x1720137382932,0x16b0132382931,0x16f0136392931,0x1670131392930,0x160012c39292f,0x16601323a2a2f,0x15e012d3a2a2e,0x161012e3b292e,0x15b012c3b2a2d,0x158012a3c2a2c,0x15001253c2a2b,0x14d01243d2a2a,0x146011e3d2a29,0x14a01233e2a29,0x143011d3e2a28,0x13d011a3e2b27,0x142011e3f2b27,0x13a01193f2b26,0x13301133f2b25,0x1300112402b24,0x129010c402b23,0x1220107402b22,0x11f0105412b21,0x1180100412b20,0x11100fa412b1f,0x10a00f5412c1e]
  | 28 => #[0x10f00fa422c1e,0x10800f4422c1d,0x10100ee422c1c,0xfa00e8422c1b,0xf200e2422c1a,0xeb00dc422c19,0xe400d6422c18,0xdd00d0422c17,0xdc00d0432c16,0xd400ca432c15,0xce00c4432d14,0xc700be432d13,0xc000b8432d12,0xb900b1432d11,0xb200ab432d10,0xab00a5432d0f,0xa3009d422d0f,0x9b0096422d0e,0x940090422d0d,0x8d0089422d0c,0x860082422d0b,0x7e007c422d0a,0x7f007c422e0a,0x780075422e09,0x71006f422e08,0x5d005b412e07,0x550054412e06,0x4d004d412e05,0x460046412e04,0x3f003f412e03,0x260025402e03,0x1b001b402e02,0xf000f402e01,0x402e00,0x3f2e00,0x3f2f00,0x3f2f01,0x3e2f02,0x3e2f03,0x3d2f04,0x3d2f05,0x3c2f06,0x3c2f07,0x3b2f07,0x3b2f08,0x3a2f09,0x3a2f0a,0x3a300a,0x39300b,0x39300c,0x38300d,0x38300e,0x37300f,0x363010,0x363011,0x353012,0x343013,0x343014,0x333015,0xb0005323116,0x3a0030323117,0x80003313017,0x13000b313117,0x3c0032313118]
  | 29 => #[0x400035303119,0x57004b30311a,0x4400382f311a,0x5b004e2f311b,0x5f00512e311c,0x4d00402d311c,0x6300542d311d,0x6700582c311e,0x7900682c311f,0x6c005b2b311f,0x7d006c2b3120,0x71005f2a3120,0x82006f2a3121,0x780066293221,0x890076293222,0x8e0079283223,0x93007e273224,0x980082263225,0x9e0086253226,0xa3008a243227,0xb20097243228,0xa9008f233228,0xb7009b233229,0xaf0093223229,0xbd00a022322a,0xc500a621332b,0xbc009f20332b,0xc800a820322c,0xca00ab20332c,0xd000af1f332d,0xd600b41e332e,0xdc00b81d332f,0xd400b11c332f,0xe200bc1c3330,0xdb00b61b3330,0xe800c11b3331,0xe100ba1a3331,0xee00c51a3332,0xf400ca193333,0xfc00d1183434,0xf400c8173334,0x10300d6173435,0x10900da163436,0x11500e4163437,0x10f00df153437,0x11b00e9153438,0x11600e4143438,0x12200ed143439,0x11c00e8133439,0x12800f213343a,0x12e00f612343b,0x143010711353d,0x13e010210353d,0x14a010b10353e,0x14c010e10363e,0x157011710363f,0x15a011a10373f,0x14f011110373e,0x143010810373d,0x148010d11373d,0x13d010411373c,0x142010912373c,0x13600ff12373b,0x13e010713383b]
  | 30 => #[0x13200fe13383a,0x13000fb13373a,0x12c00f9143839,0x12500f5153838,0x11f00f0163837,0x12400f5173837,0x11800eb173836,0x11e00f1183836,0x11200e7183835,0x11800ec193835,0x10c00e2193834,0x11200e81a3834,0x10600de1a3833,0x10c00e31b3833,0x10600df1c3832,0xfa00d41c3831,0x10200dd1d3931,0xfc00d81e3930,0xfa00d61e3830,0xf000ce1e392f,0xf600d41f392f,0xf000d020392e,0xeb00cb21392d,0xe500c722392c,0xe000c323392b,0xda00bf24392a,0xcd00b3243929,0xd500ba253929,0xd000b6263928,0xc300ab263927,0xbd00a7273926,0xb800a3283925,0xb3009f293924,0xaf009b2a3923,0xaa00972b3922,0x9c008a2b3921,0xa500942c3921,0x9900892c3a20,0xa300922d3a20,0x9300832d391f,0x9400852d3a1f,0x9000822e3a1e,0x8c007e2f3a1d,0x7d00702f3a1c,0x88007b303a1c,0x79006d303a1b,0x76006a313a1a,0x720068323a19,0x610057323a18,0x5e0055333a17,0x5c0054343a16,0x480040343a15,0x5a0052353a15,0x46003f353a14,0x45003f363a13,0x2b0025363a12,0x2c0027373a11,0x2e002a383a10,0x383a0f,0x393a0e,0x393a0d,0x3a3a0c,0x3a3a0b,0x3b3a0a]
  | 31 => #[0x3b3a09,0x3c3a08,0x3c3a07,0x3c3b07,0x3d3b06,0x3d3a05,0x3d3b04,0x3e3b04,0x3e3b03,0x3e3b02,0x3f3b01,0x3f3b00,0x403b00,0xf000f403b01,0x1c001c403b02,0x270027403b03,0x320032403b04,0x4f004f413b05,0x570056413b06,0x5f005e413b07,0x680066413b08,0x70006e413b09,0x780076413b0a,0x80007d413b0b,0x890085413b0c,0x91008d413b0d,0x990095413b0e,0xa1009c413b0f,0xa900a4413b10,0xb100ab413b11,0xb900b3413b12,0xc100ba413b13,0xc900c1413b14,0xd100c9413b15,0xd900d0413b16,0xe100d7413b17,0xdb00d1403b17,0xe300d8403b18,0xeb00df403b19,0xf300e6403b1a,0xf400e7403c1a,0xfc00ee403c1b,0x10300f4403b1c,0xfd00ef3f3b1c,0x10600f73f3c1d,0x10e00fe3f3c1e,0x10d00fd3f3b1e,0x11601053f3c1f,0x11100ff3e3c1f,0x11901063e3c20,0x121010d3e3c21,0x124010f3d3c22,0x12c01163d3c23,0x12f01183c3c24,0x137011f3c3c25,0x13b01213b3c26,0x14301283b3c27,0x14b012f3b3c28,0x147012a3a3c28,0x14f01313a3c29,0x1530134393c2a,0x15b013b393c2b,0x1570136383c2b,0x15f013d383c2c]
  | 32 => #[0x15b0139373c2c,0x1630140373c2d,0x16c0146373c2e,0x1670142363c2e,0x1700149363c2f,0x16c0145353c2f,0x174014c353c30,0x179014f343c31,0x17d0151333c32,0x1820154323c33,0x1860157313c34,0x18b015a303c35,0x190015d2f3c36,0x18c015a2e3c36,0x19501602e3c37,0x191015d2d3c37,0x19a01632d3c38,0x19601602c3c38,0x19f01662c3c39,0x1a001662a3c3a,0x1a60169293c3b,0x870073243b24,0x6c005b253b22,0x550045253b21,0x4d0037273b1f,0x4a0034283b1e,0x470032293b1d,0x430030293b1c,0x4300302a3b1c,0x40002d2a3b1b,0x3c002a2b3b1a,0x3800282b3b19,0x3800282c3b19,0x3400252c3b18,0x3000222d3b17,0x2b001e2e3b16,0x27001b2e3b15,0x27001b2f3b15,0x2200182f3b14,0x220018303b14,0x1c0014303b13,0x170010313b12,0x11000c323b11,0xb0007323b10,0xb0007333b10,0x40003333b0f,0x343b0e,0x343b0d,0x353b0d,0x353b0c,0x363b0c,0x363b0b,0x373b0a,0x383b09,0x383b08,0x393b08,0x393b07,0x3a3b06,0x3a3b05,0x3b3b05,0x3b3b04,0x3c3b03,0x3d3b02,0x3d3b01]
  | 33 => #[0x3e3b01,0x3f3a00,0xf000f403a01,0x380038413a01,0x3a003a413a02,0x520052423a03,0x580057423a04,0x660065433a04,0x6b006a433a05,0x7c007b443a06,0x820081443a07,0x910090453a08,0xa0009e463a09,0xa600a3463a0a,0xb300b0473a0b,0xb900b6473a0c,0xc000bd483a0c,0xc600c2483a0d,0xd200ce493a0e,0xd800d3493a0f,0xe400de4a3a10,0xea00e44a3a11,0xf600ef4b3a12,0xfc00f44b3a13,0x10700ff4c3a14,0x10d01044c3a15,0x118010e4d3a16,0x11e01134d3a17,0x129011d4e3a18,0x12f01224e3a19,0x12f01224e3919,0x13a012c4f3a1a,0x14001314f3a1b,0x14001304f391b,0x14a013950391c,0x150013e50391d,0x156014350391e,0x15a014751391e,0x161014c51391f,0x1670151513920,0x16d0156513921,0x171015a523921,0x177015f523922,0x17e0164523923,0x1840169523924,0x18e0171533925,0x1940176533926,0x19b017a533927,0x1a1017f533928,0x1a80184533929,0x1ab0187543929,0x1b2018b54392a,0x1b8019054392b,0x1b7018e54382b,0x1bf019554392c,0x1c6019954392d,0x1c4019754382d,0x1cb019c54382e,0x1d201a054382f,0x1d801a5543830,0x1df01a9543831,0x1e601ad543832,0x1ea01af533833,0x1f101b3533834]
  | 34 => #[0x1f801b7533835,0x1fe01bb533836,0x1fc01b9523836,0x20301bd523837,0x20101ba523737,0x20a01c1523838,0x20601bc513738,0x20d01c0513739,0x21101c250373a,0x21501c34f373b,0x21a01c54e373c,0x21701c34d373c,0x21e01c74d373d,0x21c01c54c373d,0x22301c84c373e,0x22101c74b373e,0x21f01c34b363e,0x21c01c24a363e,0x21a01c049363e,0x22101c349363f,0x21e01c148363f,0x21c01bf47363f,0x21901bd46363f,0x21701bb45363f,0x21401b944363f,0x21201b743363f,0x21001b443353f,0x20d01b242353f,0x20a01b041353f,0x20801ae40353f,0x20001aa40353e,0x1fd01a73f353e,0x1fa01a53e353e,0x1f701a23d353e,0x1ef019e3d353d,0x1ec019b3c353d,0x1e701963b343d,0x1e901993b353d,0x1e101943b353c,0x1dc018e3a343c,0x1d1018739343b,0x1cd018438343b,0x1c5017f38343a,0x1c2017c37343a,0x1ba0177373439,0x1b60174363439,0x1ae016e363438,0x1a90168353338,0x1a20166353437,0x198015d353336,0x195015a343336,0x18c0154343335,0x1880151333335,0x180014b333334,0x1780145333333,0x1730141323333,0x16b013b323332,0x15e0130313331,0x1550129313330,0x1540127313230,0x14c012331332f,0x142011a31322e,0x13d011530322e,0x134010e30322d]
  | 35 => #[0x12b010730322c,0x12200ff30322b,0x11900f830322a,0x10f00f0303229,0x10600e8303228,0xfc00e0303227,0xf200d7303226,0xf000d5303126,0xe600cd303125,0xdc00c4303124,0xd100bb303123,0xc700b1303122,0xbb00a7303121,0xb0009d303120,0xb800a5313120,0xac009b31311f,0xa0009031311e,0x94008431311d,0x92008231301d,0x86007731311c,0x91008232311c,0x82007432301b,0x73006632301a,0x620057323019,0x4f0045323018,0x600055333018,0x4d0043333017,0x35002c333016,0x34002b343015,0x353011,0x353010,0x362f10,0x362f0f,0x372f0e,0x372f0d,0x382f0c,0x382f0b,0x392f0a,0x392f09,0x3a2f08,0x3a2f07,0x3b2f06,0x3b2e05,0x3c2e05,0x3c2e04,0x3d2e03,0x3d2e02,0x3e2e01,0x3e2e00,0x3a0039412e02,0x510051422e03,0x570056422d04,0x6a0069432d05,0x6f006e432d06,0x7a0079442d06,0x80007e442d07,0x8f008d452d08,0x950092452d09,0xa300a0462d0a,0xa800a5462d0b,0xb000ac472d0b,0xb500b1472d0c,0xc200bd482d0d,0xc800c2482d0e]
  | 36 => #[0xce00c9492d0e,0xd300cd492c0f,0xda00d34a2c0f,0xdf00d84a2c10,0xea00e24b2c11,0xf000e74b2c12,0xfb00f14c2c13,0x10600fb4d2c14,0x10b00ff4d2c15,0x11001044e2c15,0x11601094e2c16,0x11a010d4f2c16,0x12001124f2c17,0x12a011b502c18,0x130011f502c19,0x12f011e502b19,0x1390127512b1a,0x13d012b522b1a,0x143012f522b1b,0x14c0137532b1c,0x152013b532b1d,0x15c0143542b1e,0x165014a552b1f,0x16e0151562b20,0x1740155562b21,0x17d015c572b22,0x1850161582a23,0x18e0168592a24,0x194016b592a25,0x19d01715a2a26,0x1a601775b2a27,0x1af017d5c2a28,0x1b401805c2a29,0x1b601805d2929,0x1bd01865d2a2a,0x1c001885e2a2a,0x1c401885e292b,0x1cd018d5f292c,0x1d3018f5f292d,0x1d6019160292d,0x1db019360292e,0x1e4019861292f,0x1e9019a612930,0x1ec019b622930,0x1f00199622831,0x1f9019c632832,0x201019f642833,0x20701a1642834,0x20f01a3652835,0x20d019e652735,0x21401a4652836,0x21701a5662836,0x21b01a1662737,0x22301a2672738,0x22801a3672739,0x22e01a467273a,0x23001a468273a,0x22e019e68263a,0x234019e68263b,0x23a019f68263c,0x23f019f68263d,0x23d019868253d,0x242019868253e,0x246019168243f]
  | 37 => #[0x248019868253f,0x243019167243f,0x241019066243f,0x23c018965233f,0x23a018864233f,0x235018864233e,0x232018863233e,0x22e018062223e,0x226018061223d,0x223017f60223d,0x21b017e5f223c,0x21901775f213c,0x21601775e213c,0x21101765e213b,0x20e01765d213b,0x20601755c213a,0x20401745b213a,0x1fe01735b2139,0x1f9016c5a2039,0x1f3016b5a2038,0x1f1016a592038,0x1ee0169582038,0x1e90169582037,0x1e00167572036,0x1dd0166562036,0x1d80165562035,0x1d5015e561f35,0x1d3015d551f35,0x1cd015c551f34,0x1ca015b541f34,0x1c4015a541f33,0x1c10158531f33,0x1bc0157531f32,0x1b80155521f32,0x1b30154521f31,0x1aa0150511f30,0x1a8014b511e30,0x1a50149501e30,0x19f0147501e2f,0x19601444f1e2e,0x19001414f1e2d,0x18d013f4e1e2d,0x183013b4d1e2c,0x17d01384d1e2b,0x17801314c1d2b,0x172012f4c1d2a,0x16c012d4c1d29,0x169012a4b1d29,0x15f01244a1d28,0x15901214a1d27,0x153011e4a1d26,0x14f011b491d26,0x1490118491d25,0x13f0111481d24,0x13e010e481c24,0x1330107471c23,0x12d0104471c22,0x12300fc461c21,0x11d00f8461c20,0x11200f0451c1f,0x10b00ec451c1e,0x10400e5451b1d,0xff00e1441b1d,0xf900dc441b1c]
  | 38 => #[0xf200d8441b1b,0xe600ce431b1a,0xe000ca431b19,0xda00c5431b18,0xd300bf421b18,0xcd00ba421b17,0xc600b5421b16,0xc500b3421a16,0xbf00ae421a15,0xb100a2411a14,0xaa009d411a13,0xa30097411a12,0x9c0091411a11,0x95008c411a10,0x8c0083401a10,0x85007c401a0f,0x7d0076401a0e,0x7d007540190e,0x75006e40190d,0x6d006840190c,0x66006140190b,0x5e005a40190a,0x4d00493f190a,0x43003f3f1909,0x3800353f1908,0x2c002a3f1907,0x1d001b3f1906,0x1c001a3f1806,0x3f1805,0x3f1804,0x3f1803,0x3f1802,0x3f1801,0x570055411c07,0x5e005c411c08,0x650062411c09,0x6d0069411c0a,0x7e007a421c0b,0x7e0079421b0b,0x84007f421b0c,0x8b0084421b0d,0x91008a421b0e,0x9a0092431b0e,0xa00098431b0f,0xa7009d431b10,0xad00a2431b11,0xba00ae441b12,0xc100b3441b13,0xc000b2441a13,0xcc00bd451a14,0xd200c1451a15,0xd800c6451a16,0xde00cb461a16,0xe400d0461a17,0xea00d4461a18,0xf500dd471a19,0xfb00e1471a1a,0x10600e9481a1b,0x10500e748191b,0x10a00ea48191c,0x11500f249191d,0x11a00f549191e,0x11f00f94a191e,0x12500fc4a191f]
  | 39 => #[0x12f01024b1920,0x13401054b1921,0x13801094c1921,0x13e010b4c1922,0x13c01074c1822,0x146010c4d1823,0x14b010e4d1824,0x14f01114e1824,0x15401134e1825,0x15e01174f1826,0x16301184f1827,0x167011a501827,0x16c011b501828,0x175011e511829,0x1730117511729,0x1760118521729,0x17b011952172a,0x181011a52172b,0x184011b53172b,0x189011b53172c,0x18d011c54172c,0x192011c54172d,0x18f011354162d,0x195011d55172d,0x19a011d55172e,0x19b011456162e,0x1a0011456162f,0x1a80114571630,0x1ab0114581630,0x1b00114581631,0x1b80118591632,0x1b50118591532,0x1bd011d5a1533,0x1c401235b1534,0x1cc01285c1535,0x1d3012d5d1536,0x1d601325e1536,0x1d701325e1437,0x1de01385f1438,0x1e1013d601438,0x1e5013d601439,0x1e80141611439,0x1ec014161143a,0x1ee014662143a,0x1eb014662133a,0x1f1014b63133b,0x1f4015064133b,0x1f8015064133c,0x1f5015465123c,0x1fa015465133c,0x1fe015465133d,0x1fc015966123d,0x1fe015e67123d,0x202015e67123e,0x204016268123e,0x1ff016268113e,0x201016669113e,0x204016669113f,0x207016b6a113f,0x201016b6a103f,0x203016f6b103f,0x1fd016f6b0f3f,0x1fa016f6b0f3e,0x1f3016f6b0e3e]
  | 40 => #[0x1f0016f6b0e3d,0x1e4016b6a0d3c,0x1e1016b6a0d3b,0x1c60159660c37,0x1ac014b630b33,0x1a00146620a32,0x19a0141610a31,0x195013d600a30,0x192013d600a2f,0x18c01385f0a2e,0x18001325e092d,0x17a012d5d092c,0x17401285c092b,0x17001285c092a,0x16a01235b0929,0x16501235b0829,0x15e011d5a0828,0x1580118590827,0x1510112580826,0x14e0112580825,0x142010c570724,0x147010c570824,0x144010c570823,0x13c0106560723,0x1350100550722,0x1320100550721,0x12b00fa540720,0x12300f453071f,0x11c00ed52071e,0x11800ed52061e,0x11500ed52061d,0x10d00e751061c,0x10500e050061b,0xfe00d94f061a,0xf500d14e0619,0xf200d14e0618,0xea00ca4d0617,0xe700ca4d0616,0xe300ca4d0516,0xdb00c24c0515,0xd200b94b0514,0xc900b14a0513,0xc600b14a0512,0xbc00a8490511,0xb900a8490411,0xa2009447040e,0x94008946040c,0x88007d45040b,0x85007d45040a,0x780070440409,0x760070440309,0x650061430307,0x380038410203,0x3c0106,0x3c0107,0x3b0108,0x3b0008,0x3a010a,0x3a000b,0x39000d,0x39000e,0x38000f,0x380010,0x380011]
  | 41 => #[0x370012,0x370013,0x370014,0x370015,0x370016,0x360017,0x360018,0x360019,0x36001a,0x36001b,0x36001c,0x36001d,0x36001e,0x36001f,0x35001f,0x360020,0x360021,0x350022,0x360022,0x360023,0x360024,0x360025,0x360026,0x360027,0x360028,0x370029,0x37002a,0x37002b,0x37002c,0x38002c,0x38002d,0x38002e,0x39002e,0x39002f,0x390030,0x3a0031,0x3a0032,0x3b0033,0x3c0034,0x3c0035,0x3d0035,0x3d0036,0x3e0036,0x3e0037,0x3f0037,0x3f0038,0xa5000e3f0138,0xa8000e400139,0x400039,0xaa0038410139,0xaa003841013a,0xac004f42013a,0xac004f42013b,0xad006143013b,0xe5006143023b,0xe7007044023b,0xe8007044023c,0xea007d45023c,0xeb007d45023d,0xec008946023d,0x113009447033d,0xee009447023d,0x115009e48033d,0x116009e48033e]
  | 42 => #[0x11800a849033e,0x11a00b14a033e,0x13800b94b043e,0x13900b94b043f,0x13b00c24c043f,0x13d00ca4d043f,0x13f00d14e043f,0x15700d94f053f,0x15900e050053f,0x15b00e751053f,0x16e00e751063f,0x17000ed52063f,0x17200f453063f,0x17000f453063e,0x17200fa54063e,0x183010055073e,0x181010055073d,0x183010656073d,0x181010656073c,0x183010c57073c,0x18f010c57083c,0x18d010c57083b,0x18f011258083b,0x18c011258083a,0x1960118590939,0x1930118590938,0x1900118590937,0x192011d5a0937,0x19a011d5a0a37,0x197011d5a0a36,0x190011d5a0936,0x194011d5a0a35,0x191011d5a0a34,0x18d011d5a0a33,0x190011d5a0b32,0x18d011d5a0b31,0x189011d5a0b30,0x1820118590b2f,0x17f0118590b2e,0x17b0118590b2d,0x1800118590c2d,0x17c0118590c2c,0x1780118590c2b,0x1750112580c2b,0x1710112580c2a,0x16d0112580c29,0x1710112580d29,0x16d0112580d28,0x162010c570c27,0x165010c570d27,0x161010c570d26,0x15a0106560d25,0x1560106560d24,0x14e0100550d23,0x1510100550e23,0x14c0100550e22,0x1480100550e21,0x14400fa540e21,0x14000fa540e20,0x13c00fa540e1f,0x13400f4530e1e,0x13000f4530e1d,0x12800ed520e1c,0x12500ed520f1b]
  | 43 => #[0x11d00e7510f1a,0x11000e0500f18,0x10700d94f0f17,0x10300d94f0f16,0xfb00d14e1015,0xed00cd4d1013,0xdf00c64c1011,0xd500c04b1010,0xcb00bb4a110f,0xad00a448110b,0x830080451107,0x241825,0x231826,0x221827,0x211828,0x211928,0x2d0013211929,0x36001920192a,0x53003020192b,0x69004120192c,0x5900341f192c,0x6e00451f192d,0x8000531f192e,0x8600591f1a2e,0x8b005c1e1a2f,0x9a00681e1a30,0xa800731e1a31,0x9f006b1d1a31,0xad00761d1a32,0xba00801d1a33,0xbf00851d1b33,0xcb008f1d1b34,0xd700971d1b35,0xe2009f1d1b36,0xed00a71d1b37,0xfc00b41d1c38,0x10700bb1d1c39,0x11100c21d1c3a,0x11b00c81d1c3b,0x12400d21e1d3b,0x12e00d81e1d3c,0x13700de1e1d3d,0x13c00e21f1d3d,0x14500eb201e3d,0x14e00f0201e3e,0x15300f4211e3e,0x16000fd221e3f,0x1680105231f3f,0x16d0109241f3f,0x171010c251f3f,0x175010f261f3f,0x179011426203f,0x17d011727203f,0x181011b28203f,0x185011e29203f,0x181011c2a203e,0x18401212a213e,0x18801242b213e,0x18c01272c213e,0x18801262d213d,0x18c01292e213d,0x18801282f213c,0x18b012d2f223c,0x18f013030223c]
  | 44 => #[0x193013331223c,0x18b012f31223b,0x18f013232223b,0x18b013133223a,0x192013934233a,0x18a0135342339,0x18e0138352339,0x1870134352338,0x18b0137362338,0x1830133362337,0x1870136372337,0x1840135382336,0x1860139382436,0x1830138392435,0x17b0134392434,0x17f01373a2434,0x17801333a2433,0x17c01363b2433,0x17501323b2432,0x17901353c2432,0x17201313c2431,0x17801383d2531,0x17101343d2530,0x167012c3d242f,0x16e01333e252f,0x166012e3e252e,0x164012e3f252d,0x15d01293f252c,0x15a012840252b,0x153012440252a,0x1510125412629,0x14a0120412628,0x148011f422627,0x141011b422626,0x13a0116422625,0x13e011a432625,0x1370115432624,0x1300110432623,0x1310112432723,0x12b010d432722,0x1240107432721,0x128010c442721,0x1210107442720,0x11b010144271f,0x11400fc44271e,0x10d00f744271d,0x10600f244271c,0x10000ee44281b,0xfa00e844281a,0xf900e744271a,0xf300e3442819,0xec00dd442818,0xe500d7442817,0xdf00d2442816,0xd800cc442815,0xd100c6442814,0xca00c0442813,0xc400bb442812,0xc400bb442912,0xbe00b6442911,0xb700b0442910,0xb000aa44290f,0xaa00a444290e,0xa2009c43290e]
  | 45 => #[0x9b009643290d,0x94009043290c,0x8e008a43290b,0x87008443290a,0x690067422907,0x690067422a07,0x620061422a06,0x5c005b422a05,0x3e2b01,0x3d2b03,0x3c2b04,0x3c2b05,0x3a2b08,0x392b0a,0x392c0a,0x382c0c,0x372c0d,0x372c0e,0x362c0f,0x352c10,0x352c11,0x342c11,0x342c12,0x332c12,0x332c13,0x332c14,0x322c15,0x322d15,0x312d16,0x302d17,0x2f2d18,0x2f2d19,0xa00032e2d1a,0x19000e2d2d1b,0x2300172c2d1c,0x2b001e2b2d1d,0x4b003c2b2d1e,0x5100402a2d1f,0x5400442a2e1f,0x5a0048292e20,0x60004d282e21,0x650052272e22,0x790064272e23,0x6b0057262e23,0x7e0068262e24,0x72005c252e24,0x84006c252e25,0x780061242e25,0x890071242e26,0x7e0066232e26,0x8f0075232e27,0x95007a222e28,0x98007d222f28,0x9e0082212f29,0xa40086202f2a,0xaa008b1f2f2b,0xb000901e2f2c,0xb600941d2f2d,0xbc00991c2f2e,0xc2009e1b2f2f,0xcb00a61a3030,0xd200aa193031,0xdf00b6193032,0xe500ba183033]
  | 46 => #[0x13b010314353b,0x13500ff15353a,0x12f00fa163539,0x13400ff173539,0x12900f6173538,0x12300f2183537,0x12800f7193537,0x11d00ee193536,0x12500f61a3636,0x11f00f11b3635,0x11300e81b3634,0x11900ed1c3634,0x11300e91d3633,0x11900ee1e3633,0x10d00e51e3632,0x10200db1e3631,0x10800e11f3631,0x10200dd203630,0xfd00d921362f,0x10300df22362f,0xf700d522362e,0xfe00db23362e,0xf200d123362d,0xf800d724362d,0xed00cd24362c,0xef00cf24372c,0xe900cb25372b,0xf000d226372b,0xe400c826372a,0xdf00c4273729,0xdb00c0283728,0xd600bd293727,0xca00b2293726,0xd100b92a3726,0xc500ae2a3725,0xcd00b62b3725,0xc000ab2b3724,0xc800b32c3724,0xbc00a82c3723,0xb800a52d3722,0xab00992d3721,0xb400a12e3721,0xa700962e3720,0xb0009f2f3720,0xa300932f371f,0xac009c30371f,0xa1009230381e,0x9e008f31381d,0x8f008131371c,0x90008331381c,0x9a008d32381c,0x8d008132381b,0x8a007e33381a,0x88007d343819,0x7a006f343818,0x6a0061343817,0x78006e353817,0x76006d363816,0x67005f363815,0x66005f373814,0x56004f373813,0x43003d373812,0x560050383812,0x44003e383811]
  | 47 => #[0x570051393811,0x450040393810,0x2f002b39380f,0x4800433a380f,0x3400303a380e,0x12000e3a380d,0x21001e3b390c,0x3b390b,0x3c390a,0x3c3909,0x3d3908,0x3d3907,0x3e3905,0x3f3902,0x3c003c403905,0x460045403906,0x50004f403907,0x5a0058403a08,0x630061403a09,0x6c006a40390a,0x6c006a403a0a,0x750073403a0b,0x7e007b403a0c,0x870083403a0d,0x90008b403a0e,0x980093403a0f,0xa1009b403a10,0xa900a3403a11,0xb200ab403a12,0xa900a23f3a12,0xb200aa3f3a13,0xba00b23f3a14,0xc300ba3f3a15,0xcb00c23f3a16,0xd300c93f3a17,0xcc00c23e3a17,0xd500ca3e3a18,0xdd00d23e3a19,0xe600d93e3a1a,0xdf00d23d3a1a,0xe800da3d3a1b,0xf000e23d3a1c,0xf900e93d3a1d,0xfb00eb3c3a1e,0x10400f23c3a1f,0x10600f43b3a20,0x10f00fb3b3a21,0x11801043b3b22,0x11300fe3a3b22,0x11a01043a3a23,0x11b01063a3b23,0x11f0108393b24,0x127010f393b25,0x122010a383b25,0x12b0111383b26,0x1330119383b27,0x12e0114373b27,0x137011b373b28,0x13b011e363b29,0x1440125363b2a,0x13f0120353b2a,0x1480127353b2b,0x14c012a343b2c,0x1540131343b2d]
  | 48 => #[0x150012d333b2d,0x1590134333b2e,0x1540130323b2e,0x15d0137323b2f,0x1590133313b2f,0x162013a313b30,0x166013d303b31,0x16201392f3b31,0x16b01402f3b32,0x16f01432e3b33,0x16b013f2d3b33,0x17401462d3b34,0x17001422c3b34,0x17901492c3b35,0x17e014c2b3b36,0x17a01482a3b36,0x183014f2a3b37,0x17f014c293b37,0x184014f283b38,0x18a0152273b39,0x18b0154273c39,0x18f0155263b3a,0x18b0152253b3a,0x18d0154253c3a,0x1900155243b3b,0x1920158243c3b,0x18e0154233c3b,0x198015b233c3c,0x1940157223c3c,0x1900154213c3c,0x1950157203c3d,0x19101541f3c3d,0x19b015b1f3c3e,0x19701571e3c3e,0x19301541d3c3e,0x18f01501c3c3e,0x1890149183c3f,0x1850145173c3f,0x1810141163c3f,0x1760139163c3e,0x1720135153c3e,0x167012d153c3d,0x1620129143c3d,0x1570120143c3c,0x15c0124153c3c,0x151011b153c3b,0x14c0117143c3b,0x1450112153c3a,0x140010e143c3a,0x13a0109153c39,0x12e00ff153c38,0x12200f5153c37,0x12800fb163c37,0x11c00f0163c36,0x10f00e6163c35,0x11500ec173c35,0x10900e1173c34,0x10200dc183c33,0xef00cc193c31,0x580057423b04,0x710070433c06,0x970095453b09,0xcc00c8483b0e,0xd200cd483b0f]
  | 49 => #[0xdf00d9493b10,0xe500df493b11,0xf100ea4a3b12,0x10300fa4b3b14,0x10901004b3b15,0x114010a4c3b16,0x11a010f4c3b17,0x12101154c3b18,0x12501194d3b18,0x12c011f4d3b19,0x13201244d3b1a,0x13d012e4e3b1b,0x14301334e3b1c,0x14901384e3b1d,0x14d013c4f3b1d,0x15401424f3b1e,0x15a01474f3b1f,0x161014c4f3b20,0x16701514f3b21,0x16b0155503b21,0x172015a503b22,0x178015f503b23,0x17f0164503b24,0x185016a503b25,0x18f0172513b26,0x1960177513b27,0x1950176513a27,0x19d017c513b28,0x1a30181513b29,0x1a3017f513a29,0x1a90184513a2a,0x1b00189513a2b,0x1b7018e513a2c,0x1be0193513a2d,0x1c40197513a2e,0x1cb019c513a2f,0x1c80199503a2f,0x1cf019e503a30,0x1d201a1513a30,0x1d601a3503a31,0x1dd01a7503a32,0x1e401ac503a33,0x1eb01b0503a34,0x1e801ae4f3a34,0x1ef01b24f3a35,0x1f401b44e3a36,0x1fb01b94e3a37,0x1ff01bb4d3a38,0x1fe01b84d3938,0x20601bf4d3a39,0x20401bd4c3a39,0x20201ba4c3939,0x20901bf4c393a,0x20701bc4b393a,0x20e01c04b393b,0x20b01be4a393b,0x21001c049393c,0x20e01be48393c,0x21501c248393d,0x21201c047393d,0x21a01c447393e,0x21701c246393e,0x21501c045393e,0x21201be44393e]
  | 50 => #[0x21901c244393f,0x21701c043393f,0x21401be42393f,0x20a01b53f383f,0x20701b23e383f,0x20401b03d383f,0x20101ad3c383f,0x1fe01ab3b383f,0x1f601a63b383e,0x1f301a33a383e,0x1f001a139383e,0x1ee019e39373e,0x1ec019e38383e,0x1e3019638373d,0x1df019437373d,0x1dc019136373d,0x1d4018c36373c,0x1d1018935373c,0x1c5018034373b,0x1c1017d33373b,0x1b9017833373a,0x1b5017432373a,0x1ad016f323739,0x1a9016b313739,0x1a10165313738,0x19b0160303638,0x1930159303637,0x18a0153303636,0x18601502f3636,0x17d01492f3635,0x17501432f3634,0x16701382e3633,0x15e01312e3632,0x155012a2e3631,0x148011f2d3630,0x13e01172d362f,0x135010f2d362e,0x133010d2d352e,0x12a01062d352d,0x12000fe2d352c,0x11600f62d352b,0x10c00ed2d352a,0x10200e52d3529,0xf800dc2d3528,0xee00d32d3527,0xe300ca2d3526,0xd800c02d3525,0xcd00b62d3524,0xcb00b42d3424,0xc100ac2d3523,0xc900b32e3523,0xbb00a72e3422,0xaf009c2e3421,0xa300912e3420,0x9500842e341f,0x9f008e2f341f,0x9100812f341e,0x8300742f341d,0x7300652f341c,0x7f007130341c,0x6f006330341b,0x5d005230341a,0x5a004f313419,0x44003a313418]
  | 51 => #[0x420038313318,0x23001b313417,0x410038323417,0x1a0012323316,0x323315,0x333314,0x333313,0x343312,0x343311,0x343310,0x35330f,0x36330e,0x36330d,0x37330c,0x37330b,0x38330a,0x393208,0x3c3203,0x8a0089453107,0x9e009c463109,0xbd00b948300c,0xd000ca49310e,0xe600e04b3010,0xf700ef4c3012,0x10200f94d3013,0x127011a503017,0x1370127513019,0x1360126512f19,0x14a0137532f1b,0x1590143542f1d,0x162014b552f1e,0x16c0153562f1f,0x17b015f572f21,0x1840166582f22,0x18c016b592e23,0x19b01765a2e25,0x1a4017c5b2e26,0x20401af632c33,0x21301b4642c35,0x22101b9652c37,0x22901bc662c38,0x22801b7662b38,0x22e01b8662b39,0x23301b9662b3a,0x23901ba662b3b,0x23c01bb672b3b,0x24101bc672b3c,0x23d01b6662a3c,0x24501b8672a3d,0x24301b7662a3d,0x24901b8662a3e,0x24701b266293e,0x24a01b265293f,0x24801b164293f,0x24401aa63283f,0x24101aa62283f,0x23f01a961283f,0x23901a861283e,0x23501a160273e,0x23701a760283e,0x23201a15f273e,0x23001a05e273e,0x22a019f5e273d,0x228019e5d273d]
  | 52 => #[0x225019d5c273d,0x21f019c5c273c,0x21d019b5b273c,0x21b01955b263c,0x21801945a263c,0x21201935a263b,0x210019259263b,0x20a019159263a,0x207018f58263a,0x205018e57263a,0x1ff018d572639,0x1fa0186562539,0x1f40185562538,0x1f10183552538,0x1e80180542537,0x1df017c532536,0x1d60178522535,0x1d50174522435,0x1cd0174512534,0x1cc0170512434,0x1c9016e502434,0x1c2016c502433,0x1b901674f2432,0x1b601654e2432,0x1b001624e2431,0x1aa01604e2430,0x1a7015d4d2430,0x1a0015a4d242f,0x19d01584c242f,0x19501514c232e,0x192014f4b232e,0x18c014c4b232d,0x18801494a232d,0x18201464a232c,0x178013f49232b,0x172013c49232a,0x1680135482329,0x1660132482229,0x15c012b472228,0x1560127472227,0x14b0120462226,0x145011c462225,0x13e0117462224,0x13a0114452224,0x134010f452223,0x1290107442222,0x1270104442122,0x1210100442121,0x11500f7432120,0x10f00f243211f,0x10800ed43211e,0x10300e942211e,0xfc00e342211d,0xf500de42211c,0xef00d942211b,0xe800d241201b,0xe100cd41201a,0xda00c7412019,0xcd00bb402018,0xc500b5402017,0xbe00af402016,0xb700a9402015,0xaf00a3402014,0xa8009d402013]
  | 53 => #[0x9e00933f1f13,0x96008c3f1f12,0x8e00853f1f11,0x86007e3f1f10,0x7e00763f1f0f,0x75006f3f1f0e,0x6d00673f1f0d,0x64005f3f1f0c,0x5b00563f1f0b,0x5a00563f1e0b,0x560053411707,0x5c0059411708,0x5c0058411608,0x62005e411609,0x69006441160a,0x7b007542160b,0x81007a42160c,0x87008042160d,0x8e008542160e,0x96008c43150e,0x9c009143150f,0xa20096431510,0xa8009a431511,0xb500a6441512,0xbb00aa441513,0xc700b4451514,0xcd00b8451515,0xd300bc451516,0xd700bf461416,0xdd00c3461417,0xe200c6461418,0xee00ce471419,0xf300d147141a,0xfe00d848141b,0x10300da48141c,0x10d00e149141d,0x11100de49131e,0x11600e14a131e,0x11b00e34a131f,0x12400e74b1320,0x12a00e84b1321,0x12e00eb4c1321,0x13300ec4c1322,0x13100e44c1222,0x13c00ef4d1323,0x14100ef4d1324,0x14300e84e1224,0x14800e84e1225,0x15100e94f1226,0x15600e94f1227,0x15a00e9501227,0x15f00e9501228,0x16700ea511229,0x16400e7511129,0x16800ed521129,0x16d00ed52112a,0x17100ed52112b,0x17500f453112b,0x17a00f453112c,0x17d00fa54112c,0x18200fa54112d,0x185010055112d,0x189010055112e,0x18d010656112e]
  | 54 => #[0x18e010656102f,0x195010c571030,0x1980112581030,0x19d0112581031,0x1a40118591032,0x1a00118590f32,0x1ab011d5a1033,0x1ae01235b0f34,0x1b501285c0f35,0x1bc012d5d0f36,0x1bf01325e0f36,0x1be01325e0e37,0x1c401385f0e38,0x1c6013d600e38,0x1ca013d600e39,0x1cc0141610e39,0x1d00141610e3a,0x1d20146620e3a,0x1cc0146620d3a,0x1d2014b630d3b,0x1d40150640d3b,0x1d80150640d3c,0x1d30154650c3c,0x1da0154650d3c,0x1dd0154650d3d,0x1d80159660c3d,0x1da015e670c3d,0x1dc015e670c3e,0x1de0162680c3e,0x1d60162680b3e,0x1d70166690b3e,0x1da0166690b3f,0x1db016b6a0b3f,0x1d1016b6a0a3f,0x1d3016f6b0a3f,0x1c6016f6b093f,0x1c5016f6b093e,0x1b6016f6b083e,0x1b5016f6b083d,0x1a2016b6a073b,0x1870159660637,0x14f014b630433,0x14e0146620432,0x14e0141610431,0x14c013d600430,0x14c013d60042f,0x13801385f032e,0x13201325e032d,0x12d012d5d032c,0x12d012d5d032b,0x12801285c022b,0x12801285c032a,0x12301235b0229,0x11d011d5a0228,0x1180118590227,0x1120112580226,0x1120112580225,0x10c010c570124,0x1060106560123,0x1000100550122,0x1000100550121,0xfa00fa540120,0xfa00fa540020,0xf400f453011f]
  | 55 => #[0xed00ed52001e,0xed00ed52001d,0xe700e751001c,0xe000e050001b,0xd900d94f001a,0xd100d14e0019,0xd100d14e0018,0xca00ca4d0017,0xca00ca4d0016,0xc200c24c0015,0xb900b94b0014,0xb100b14a0013,0xb100b14a0012,0xa800a8490011,0x94009447000e,0x89008946000c,0x7d007d45000b,0x7d007d45000a,0x700070440009,0x610061430007,0x3c0006,0x3c0007,0x3a000a,0x360119,0x36011a,0x36011b,0x36011c,0x36011d,0x36011e,0x36011f,0x35011f,0x360220,0x360221,0x350222,0x360222,0x230003360223,0x330007360224,0x5c0018360325,0x65001a360326,0x48000c360226,0x6c001c360327,0x73001e360328,0x850022370329,0x8b002337032a,0xa2003237042b,0xa7003337042c,0xaf003438042c,0xb4003538042d,0xb9003638042e,0xc0003739042e,0xc5003739042f,0xca0037390430,0xd80045390530,0xe200463a0531,0xe700463a0532,0xf100473b0533,0x10700553c0634,0x10b00553c0635,0x11000553d0635,0x11400553d0636,0x11900563e0636,0x11d00563e0637,0x12100563f0637,0x12500563f0638]
  | 56 => #[0x13000633f0738,0x1380063400739,0x13c0063410739,0x140006341073a,0x143006342073a,0x151007142083b,0x155007143083b,0x14a006343073b,0x158007144083b,0x15c007144083c,0x15f007d45083c,0x162007d45083d,0x165008946083d,0x16f008946093d,0x172009447093d,0x175009e48093d,0x179009e48093e,0x17c00a849093e,0x18500a8490a3e,0x18800b14a0a3e,0x17e00b14a093e,0x18a00b94b0a3e,0x18e00b94b0a3f,0x19100c24c0a3f,0x19300ca4d0a3f,0x19c00ca4d0b3f,0x19e00d14e0b3f,0x1a100d94f0b3f,0x1a400e0500b3f,0x1a600e7510b3f,0x1ae00e7510c3f,0x1b000ed520c3f,0x1b300f4530c3f,0x1af00f4530c3e,0x1b200fa540c3e,0x1b900fa540d3e,0x1bb0100550d3e,0x1b70100550d3d,0x1ba0106560d3d,0x1b60106560d3c,0x1bf010c570e3c,0x1bb010c570e3b,0x1bd0112580e3b,0x1b90112580e3a,0x1bd0118590f39,0x1b90118590f38,0x1b50118590f37,0x1b8011d5a0f37,0x1bc011d5a1037,0x1b8011d5a1036,0x1b4011d5a1035,0x1b0011d5a1034,0x1ab011d5a1132,0x1a6011d5a1131,0x1a2011d5a1130,0x19b011859112f,0x196011859112e,0x192011859112d,0x195011859122d,0x190011859122c,0x18c011859122b,0x188011258122b,0x184011258122a,0x17f0112581229]
  | 57 => #[0x1820112581329,0x17d0112581328,0x173010c571227,0x175010c571327,0x171010c571326,0x1690106561325,0x1640106561324,0x15c0100551323,0x15e0100551423,0x1590100551422,0x1540100551421,0x15100fe541421,0x14c00fe541420,0x14700fe54141f,0x13f00fd53141e,0x13a00fc53141d,0x13100fa52141c,0x12e00ff52151b,0x12500fb51151a,0x11700f4501518,0x10e00ef4f1517,0x10900ed4f1516,0x10000e64e1515,0xf300df4d1613,0xe400d44c1611,0xda00cc4b1610,0xb000aa48170b,0x850082451707,0xc0002241d25,0x1f000c231d26,0x2c0016231e26,0x36001d221e27,0x3f0024211e28,0x5a003a211e29,0x60003f201e2a,0x740050201e2b,0x86005f201e2c,0x7a00541f1e2c,0x7f00591f1f2c,0x9000671f1f2d,0x9f00741f1f2e,0xa400771e1f2f,0xb200831e1f30,0xbf008d1e1f31,0xb700861d1f31,0xc800951d2032,0xd4009e1d2033,0xe000a71d2034,0xec00b01d2035,0xf700b81d2036,0xfb00bd1d2136,0x10500c51d2137,0x11000cc1d2138,0x11a00d41d2139,0x12400db1d213a,0x12800df1d223a,0x13200e61d223b,0x13700ea1e223b,0x14100f11e223c,0x14a00f71e223d,0x15200ff1f233d,0x157010320233d,0x160010920233e,0x165010d21233e]
  | 58 => #[0x168011121243e,0x175011a22243f,0x179011e23243f,0x17d012124243f,0x182012425243f,0x189012c26253f,0x186012726243f,0x18d012f27253f,0x191013228253f,0x194013529253f,0x19001342a253e,0x19301382a263e,0x197013b2b263e,0x19b013e2c263e,0x196013d2d263d,0x19a01402e263d,0x196013e2f263c,0x19901422f273c,0x19d014530273c,0x1a0014831273c,0x198014431273b,0x19c014732273b,0x198014633273a,0x19c014934273a,0x1970148342839,0x19a014b352839,0x1980148352739,0x1930147352838,0x197014a362838,0x18f0145362837,0x1930149372837,0x18f0147382836,0x18b0146392835,0x1840141392834,0x18a01483a2934,0x18201433a2933,0x18601473b2933,0x17f01423b2932,0x18301453c2932,0x17b01413c2931,0x17f01443d2931,0x17801403d2930,0x171013b3d292f,0x175013e3e292f,0x17601413e2a2f,0x16f013c3e2a2e,0x16d013a3e292e,0x16c013b3f2a2d,0x16501363f2a2c,0x1620135402a2b,0x15b0130402a2a,0x157012f412a29,0x1500129412a28,0x14e012a422b27,0x1470125422b26,0x1400120422b25,0x1440123432b25,0x13d011e432b24,0x1360119432b23,0x12f0114432b22,0x128010e432b21,0x12d0112442b21,0x126010d442b20,0x11f0108442b1f]
  | 59 => #[0x1190103442c1e,0x11200fe442c1d,0x10b00f8442c1c,0x10400f2442c1b,0xfd00ed442c1a,0xf600e7442c19,0xef00e1442c18,0xe800db442c17,0xe100d5442c16,0xdb00d0442c15,0xd400ca442d14,0xcd00c4442d13,0xc700be442d12,0xc000b8442d11,0xb900b2442d10,0xb200ac442d0f,0xac00a6442d0e,0xa4009e432d0e,0x9d0098432d0d,0x960092432d0c,0x8f008c432d0b,0x880085432d0a,0x890086432e0a,0x6a0068422e07,0x630062422e06,0x5d005c422e05,0x3e2f01,0x3d2f03,0x3c2f04,0x3c2f05,0x39300a,0x38300c,0x37300d,0x37300e,0x36300f,0x343011,0x343012,0x333012,0x333013,0x333014,0x323015,0x313116,0x303017,0x303117,0x2f3118,0x2100182f3119,0x28001e2e311a,0x2f00242d311b,0x36002a2c311c,0x3d00302b311d,0x5700482b311e,0x5d004d2a311f,0x630051293120,0x680056283121,0x6b0059283221,0x71005e273222,0x83006f273223,0x770063263223,0x880073263224,0x7d0068253224,0x8e0078253225,0x83006d243225,0x94007c243226,0x890072233226]
  | 60 => #[0x9a0081233227,0xa00086223228,0xa5008a213229,0xac008f20322a,0xb400971f332b,0xb800991e322c,0xba009b1e332c,0xc000a01d332d,0xc700a51c332e,0xcd00aa1b332f,0xd300af1a3330,0xda00b4193331,0xe700bf193332,0xed00c4183333,0xf600cb173434,0x13b010413373b,0x140010914373b,0x143010c14383b,0x13c010715383a,0x13a010415373a,0x1360103163839,0x13b0108173839,0x13000ff173838,0x12a00fa183837,0x12f00ff193837,0x12400f6193836,0x12900fb1a3836,0x12300f71b3835,0x11800ed1b3834,0x11d00f21c3834,0x11700ee1d3833,0x11d00f31e3833,0x11200ea1e3832,0x10600e01e3831,0x10c00e61f3831,0x10e00e81f3931,0x10800e4203930,0x10600e2203830,0x10300e021392f,0x10900e622392f,0xfd00dc22392e,0x10300e223392e,0xf800d823392d,0xfe00de24392d,0xf200d424392c,0xed00d025392b,0xf300d626392b,0xe800cc26392a,0xe300c8273929,0xde00c4283928,0xd900c1293927,0xcd00b6293926,0xd400bd2a3926,0xc800b22a3925,0xd000b92b3925,0xc400af2b3924,0xcb00b62c3924,0xbf00ab2c3923,0xbb00a82d3922,0xae009c2d3921,0xb700a52e3921,0xac009b2e3a20,0xb400a32f3a20,0xa600962f391f]
  | 61 => #[0xb000a0303a1f,0xa40095303a1e,0xa00092313a1d,0x930086313a1c,0x9d0090323a1c,0x900083323a1b,0x8d0081333a1a,0x8a007f343a19,0x7c0072343a18,0x6d0064343a17,0x7a0071353a17,0x78006f363a16,0x690061363a15,0x680061373a14,0x580052373a13,0x45003f373a12,0x580052383a12,0x460041383a11,0x590053393a11,0x470043393a10,0x32002d393a0f,0x4a00453a3a0f,0x3600323a3a0e,0x1700143a3a0d,0x22001f3b3a0c,0x3b3a0b,0x3c3a0a,0x3c3a09,0x3d3a08,0x3d3a07,0x3d3b07,0x3e3a05,0x3f3b02,0x3d003c403b05,0x470046403b06,0x50004f403b07,0x5a0058403b08,0x630061403b09,0x6d006a403b0a,0x760073403b0b,0x7f007b403b0c,0x870084403b0d,0x90008c403b0e,0x990094403b0f,0xa1009c403b10,0xaa00a4403b11,0xb200ac403b12,0xa900a33f3b12,0xb200ab3f3b13,0xbb00b33f3b14,0xc300bb3f3b15,0xcc00c23f3b16,0xd400ca3f3b17,0xcd00c33e3b17,0xd600cb3e3b18,0xde00d23e3b19,0xe600da3e3b1a,0xe100d43d3c1a,0xe900dc3d3c1b,0xf100e33d3b1c,0xfa00eb3d3c1d,0xfd00ed3c3c1e,0xfc00ec3c3b1e,0x10500f43c3c1f]
  | 62 => #[0x10800f63b3c20,0x11100fd3b3c21,0x11901053b3c22,0x11401003a3c22,0x11c01073a3c23,0x1200109393c24,0x1280110393c25,0x123010b383c25,0x12c0113383c26,0x135011a383c27,0x1300115373c27,0x138011d373c28,0x13c011f363c29,0x1450126363c2a,0x1400122353c2a,0x1490129353c2b,0x14d012c343c2c,0x1560133343c2d,0x151012f333c2d,0x15a0136333c2e,0x1560132323c2e,0x15f0139323c2f,0x15a0134313c2f,0x163013c313c30,0x168013f303c31,0x163013b2f3c31,0x16c01422f3c32,0x17101452e3c33,0x16d01412d3c33,0x17601482d3c34,0x17201442c3c34,0x17b014b2c3c35,0x180014e2b3c36,0x17c014a2a3c36,0x18501522a3c37,0x181014e293c37,0x1860151283c38,0x1910158263c3a,0x710070433a06,0x970095453a09,0xcc00c7483a0e,0xd200cd483a0f,0xde00d9493a10,0xe500de493a11,0xf000e94a3a12,0x10200fa4b3a14,0x10800ff4b3a15,0x11401094c3a16,0x11a010f4c3a17,0x12001144c3a18,0x12501194d3a18,0x12b011e4d3a19,0x12a011d4d3919,0x13101234d3a1a,0x13c012d4e3a1b,0x13b012c4e391b,0x14201314e391c,0x14801374e391d,0x14c013b4f391d,0x15301404f391e,0x15901454f391f,0x15f014a4f3920,0x166014f4f3921,0x16a0153503921]
  | 63 => #[0x1700158503922,0x177015d503923,0x17d0162503924,0x1840167503925,0x18e016f513926,0x1940174513927,0x19b0179513928,0x1a2017e513929,0x1a8018351392a,0x1af018851392b,0x1ae018651382b,0x1b6018c51392c,0x1bc019151392d,0x1bb018f51382d,0x1c2019451382e,0x1c9019851382f,0x1c6019650382f,0x1cd019a503830,0x1d0019d513830,0x1d4019f503831,0x1db01a3503832,0x1e101a8503833,0x1e801ac503834,0x1e601aa4f3834,0x1ed01ae4f3835,0x1f101b04e3836,0x1f801b44e3837,0x1f601b14e3737,0x1fc01b64d3838,0x1fb01b34d3738,0x20201b74d3739,0x1ff01b54c3739,0x20601b94c373a,0x20401b74b373a,0x20b01bb4b373b,0x20801b94a373b,0x20d01bb49373c,0x20a01b948373c,0x21201bd48373d,0x20f01bb47373d,0x21601bf47373e,0x21401bd46373e,0x21201ba46363e,0x20f01b745363e,0x20d01b544363e,0x20f01b542363f,0x20c01b341363f,0x20a01b140363f,0x20701af3f363f,0x20401ac3e363f,0x1ff01a73d353f,0x1fb01a43c353f,0x1f801a23b353f,0x1f1019d3b353e,0x1ed019b3a353e,0x1ea019839353e,0x1e7019538353e,0x1df019138353d,0x1dc018e37353d,0x1d6018836343d,0x1d8018b36353d,0x1d0018636353c,0x1cb018035343c,0x1bf017834343b]
  | 64 => #[0x1bc017533343b,0x1b4017033343a,0x1b0016c32343a,0x1a80167323439,0x1a40164313439,0x19b015e313438,0x1960158303338,0x18f0154303437,0x185014c303336,0x18101482f3336,0x17801422f3335,0x16f013c2f3334,0x16201312e3333,0x159012a2e3332,0x15001232e3331,0x14201182d3330,0x14101162d3230,0x13901112d332f,0x12e01072d322e,0x12500ff2d322d,0x11b00f82d322c,0x11100f02d322b,0x10800e72d322a,0xfe00df2d3229,0xf300d62d3228,0xe900cd2d3227,0xde00c42d3226,0xdd00c22d3126,0xd200b92d3125,0xc600af2d3124,0xba00a42d3123,0xc200ac2e3123,0xb700a22e3122,0xaa00972e3121,0x9d008b2e3120,0x90007f2e311f,0x9a00882f311f,0x8c007c2f311e,0x7e006e2f311d,0x7c006c2f301d,0x6d005f2f311c,0x7a006c30311c,0x68005b30301b,0x55004930301a,0x520046313019,0x3a002f313018,0x37002d323017,0x323016,0x343010,0x352f10,0x352f0f,0x362f0e,0x362f0d,0x372f0c,0x372f0b,0x382f0a,0x392f08,0x3c2e03,0x8a0088452d07,0x9d009b462d09,0xbd00b8482d0c,0xe500de4b2c10,0xf500ec4c2c12,0x10000f64d2c13]
  | 65 => #[0x1250116502c17,0x1340123512c19,0x1330122512b19,0x1470133532b1b,0x156013f542b1d,0x15f0146552b1e,0x169014e562b1f,0x1780159572b21,0x181015f582b22,0x1890164592a23,0x197016e5a2a25,0x1a001745b2a26,0x1b701835d2a29,0x1fe019e632833,0x20c01a2642835,0x20b019d642735,0x21801a0652737,0x22001a2662738,0x22601a2662739,0x22c01a366273a,0x22a019d66263a,0x22f019d66263b,0x232019e67263b,0x237019e67263c,0x235019e66263c,0x23d019f67263d,0x238019766253d,0x23e019766253e,0x23f019065243f,0x241019765253f,0x23d019064243f,0x23a019063243f,0x236018862233f,0x233018761233f,0x22e018761233e,0x22b018760233e,0x22901865f233e,0x227017f5f223e,0x224017f5e223e,0x21f017e5e223d,0x21c017e5d223d,0x21a017d5c223d,0x214017d5c223c,0x212017c5b223c,0x20f01755b213c,0x20d01745a213c,0x20701745a213b,0x204017359213b,0x1ff017259213a,0x1fc017258213a,0x1f9017157213a,0x1f40170572139,0x1ef0168562039,0x1e90168562038,0x1e60166552038,0x1de0164542037,0x1d50162532036,0x1cc015f522035,0x1ca0159521f35,0x1c10157511f34,0x1be0155501f34,0x1b80153501f33,0x1af01504f1f32,0x1ac014e4e1f32]
  | 66 => #[0x1a6014c4e1f31,0x1a0014a4e1f30,0x19b01434d1e30,0x19501414d1e2f,0x192013f4c1e2f,0x18c013d4c1e2e,0x188013b4b1e2e,0x18201384b1e2d,0x17f01364a1e2d,0x17901334a1e2c,0x16f012e491e2b,0x16d012a491d2b,0x1670127491d2a,0x15e0121481d29,0x154011b471d28,0x14d0118471d27,0x1430111461d26,0x13d010e461d25,0x137010a461d24,0x1310103451c24,0x12b00ff451c23,0x12000f8441c22,0x11900f4441c21,0x10e00eb431c20,0x10800e7431c1f,0x10100e3431c1e,0xfc00de421c1e,0xf400d7421b1d,0xee00d2421b1c,0xe700ce421b1b,0xe100c8411b1b,0xdb00c3411b1a,0xd400be411b19,0xc700b3401b18,0xc000ad401b17,0xb900a8401b16,0xb700a6401a16,0xb000a1401a15,0xa9009b401a14,0xa20095401a13,0x99008c3f1a13,0x9100853f1a12,0x89007f3f1a11,0x8100783f1a10,0x7900713f1a0f,0x71006a3f1a0e,0x7000693f190e,0x6800613f190d,0x5f00593f190c,0x5600513f190b]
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
  k < 4274 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4256 : ∀ i : Fin 18, validPacked (4256+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4274) : validPacked i := by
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
def localPhase0 : Phase := ⟨0,73,1664,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080008000700060005000400030002000200010000,0x1800170016001500150014001300130012001100110010000f000e000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a001a0019,0x2f002f002e002e002d002c002c002c002b002a002900280028002700270026,0x3d003d003c003b003a00390038003700360035003500340033003200310030,0x46004500450045004400440044004300430042004100410040003f003e003e,0x50004f004e004e004d004c004c004b004a0049004900490048004800470046,0x59005800570057005700560056005500530054005300530052005100510050,0x5e005e005d005d005d005c005c005c005c005b005b005b005b005a00590059,0x62006200610061006100600060005f005f0060005f005f005f005f005f005e,0x66006600650064006400640064006400640063006300630063006300620062,0x6c006c006c006b006b006b006b006a006a0069006800670067006700670066,0x750075007400730073007200720071007100710070006f006f006e006d006d,0x810080007f007e007d007c007c007b007b007a007900780078007700760076,0x8e008d008c008b008a00890088008700860085008500840084008300820081,0x9c009b009a009900980097009600950094009300920091009100900090008f,0xaa00aa00a900a800a700a600a500a400a300a200a100a000a0009f009e009d,0xb800b700b600b500b400b300b300b200b100b000af00ae00ad00ad00ac00ab,0xc500c400c300c300c200c100c000bf00be00bd00bc00bc00bb00ba00ba00b9,0xd000cf00cf00ce00ce00cd00cc00cc00cb00ca00ca00c900c800c700c600c5,0xdb00da00d900d900d800d700d700d600d600d500d400d400d300d200d200d1,0xe500e400e400e300e300e200e200e100e000e000df00df00de00dd00dd00dc,0xee00ee00ed00ed00ec00eb00ea00ea00e900e900e800e800e700e600e600e6,0xf700f700f600f600f500f400f400f300f300f200f200f200f100f000ef00ef,0x10100ff010000ff00fe00fd00fd00fc00fb00fa00fa00fa00f900f800f800f8,0x10c010b010b010a010901080108010801070106010501050104010301030102,0x1140114011301130113011201110111011001100110010f010f010d010e010d,0x11b011a01190119011801180118011701170117011601160116011501150115,0x12201210121012101200120011f011f011e011e011e011d011c011c011b011b,0x12a012a01290128012801280127012701260126012501240124012301230122,0x133013301330132013201310130012f012e012d012d012c012c012b012b012a,0x13b013b013a0139013801380138013701370136013601350135013501340134,0x14601450145014401440143014201410140013f013f013e013d013d013d013c,0x15201510150014f014e014d014d014c014b014b014a014a0149014801470146,0x1600160015f015e015d015c015b015a01590158015701560156015501540153,0x16e016e016d016c016b016a0169016801670166016601650164016301620161,0x17b017b017a017901780176017701760175017401740173017201710170016f,0x18a01890188018701860185018401840183018201810180017f017e017d017c,0x198019701960196019501940193019201910190018f018f018e018d018c018b,0x1a401a401a301a201a101a001a0019f019f019e019d019c019b019a019a0199,0x1b001af01af01ae01ad01ac01ab01aa01aa01a901a901a801a801a701a601a5,0x1ba01ba01b901b801b801b701b701b601b501b401b301b201b201b101b101b1,0x1c201c201c101c101c101c001c001c001bf01bf01bf01be01bd01bc01bb01bb,0x1c801c701c701c701c601c601c501c501c401c401c401c401c301c301c301c2,0x1cd01cc01cc01cc01cc01cb01cb01cb01cb01ca01c901c901c901c901c901c8,0x1d301d301d201d201d201d101d101d101d101d001d001d001cf01cf01ce01ce,0x1da01d901d901d801d801d801d701d701d601d501d501d501d401d401d401d3,0x1e401e301e301e301e201e101e001e001e001df01de01dd01dc01dc01db01db,0x1ee01ed01ec01ec01eb01ea01ea01e901e901e901e801e801e701e601e501e4,0x1fb01fa01f901f801f701f601f601f501f401f301f201f201f101f001f001ef,0x20602050204020402030202020102010200020001ff01ff01fe01fe01fd01fc,0x2110210020f020f020e020d020d020c020c020b020a02090208020802080207,0x21c021c021b021b021a02190219021802170217021602150214021302130212,0x229022802280227022602260225022402240223022202210220021f021e021d,0x23602360235023402330233023202310230022f022f022e022d022c022b022a,0x243024202410240023f023f023e023d023c023b023a023a0239023802380237,0x24f024e024d024c024b024a024a024902490248024702470246024502450244,0x25d025c025b025a025902580257025702560255025402530252025102510250,0x2690268026702660265026502640264026302630262026202610260025f025e,0x274027302720271027102700270026f026f026e026e026d026c026b026b026a,0x27d027c027c027c027b027b027a027902790278027802780277027602750275,0x286028602860285028402840284028302820282028202810280027e027f027e,0x28c028c028c028c028c028b028b028a028a028a028902890289028802870286,0x28d028d028d028d028d028d028d028d028d028d028e028d028d028c028c028c,0x29002900290028f028f028f028d028f028f028d028d028d028d028d028d028d,0x297029602950294029402930292029202920291029102900290029002900290,0x29c029c029c029b029b029a029a029a029a0299029902990298029702970297,0x2a902a802a802a702a602a602a502a402a402a302a202a102a0029f029e029d,0x2b302b202b202b102b102b002af02ae02ae02ad02ad02ac02ac02ab02aa02aa,0x2be02bd02bc02bb02ba02ba02b902b902b802b802b702b702b602b502b502b4,0x2ca02ca02ca02c902c802c702c702c602c502c402c302c202c102c002c002bf,0x2d602d502d502d402d302d302d202d102d102d002d002cf02ce02cd02cc02cb,0x2e302e202e202e102e002df02de02dd02dc02dc02db02db02da02d902d802d7,0x2ed02ec02ec02eb02ea02e902e902e802e802e702e602e602e502e402e402e4,0x2f902f802f802f702f602f502f502f402f402f302f202f202f102f002ef02ee,0x305030403030302030103010300030002ff02fe02fd02fc02fb02fb02fa02fa,0x310030f030f030f030e030d030c030b030b030a030a03090308030703060306,0x31c031b031a031a031903180317031603150315031403140313031203110311,0x32403230323032303220322032203210321032003200320031f031e031d031d,0x32e032d032d032c032c032b032a032a03290328032703270326032503250324,0x3360335033503350334033303320332033203310331033003300330032f032e,0x33d033d033c033c033c033c033b033b033a0339033903390338033803370337,0x3410341034103410340034003400340033f033f033f033e033e033e033e033d,0x347034603450345034503450345034403440344034303430343034303430342,0x34b034a034a034a034903490349034903480348034803480347034703470347,0x35003500350034f034f034e034e034e034d034d034d034c034c034c034b034b,0x35a035903590358035703560356035503550354035303520352035203510351,0x36503640363036203620361036103600360035f035f035e035d035c035c035b,0x37103700370036f036e036d036c036b036b036a036a03690368036703660366,0x37f037e037d037c037b037b037a037903780377037603750374037403730372,0x38e038d038c038b038a03890388038703860386038503840383038203810380,0x39b039a039903980397039603950394039303930393039203910390038f038f,0x3a803a703a703a603a503a403a303a203a103a103a0039f039f039e039d039c,0x3b203b103b103b003b003af03ae03ae03ad03ac03ac03ab03aa03aa03a903a9,0x3be03bd03bd03bc03bb03ba03b903b903b803b703b603b503b503b403b303b3,0x3c803c703c703c703c603c503c503c403c303c203c103c003c003bf03bf03be,0x3cf03cf03ce03ce03ce03cd03cd03cc03cc03cb03cb03cb03ca03c903c903c9,0x3d803d703d603d503d503d403d403d403d303d203d103d103d103d003d003d0,0x3de03dd03dc03dc03dc03dc03db03db03db03db03da03da03da03da03d903d8,0x3e603e503e403e403e303e203e203e203e203e103e103e003df03df03de03de,0x3ec03eb03eb03eb03eb03ea03e903e903e903e803e803e803e803e703e703e6,0x3f503f403f403f303f203f103f003f003f003ef03ef03ee03ed03ed03ec03ec,0x3fc03fb03fb03fa03fa03f903f903f903f803f803f803f703f603f603f503f5,0x40504050404040304030403040204010401040003ff03ff03fe03fe03fd03fd,0x40f040e040d040c040b040b040b040a040a0409040904080408040704060406,0x417041704170416041504150414041404130413041204120411041104100410,0x42304220422042104200420041f041e041d041c041c041b041b041a04190418,0x430042f042f042e042d042c042b042a042a0429042804270426042604250424,0x43d043c043c043b043a04390438043704360436043504340434043304320431,0x44b044a044904480447044704460445044404430443044204410440043f043e,0x4590458045704560455045404540453045204510450044f044f044e044d044c,0x46704660465046404630462046104610460045f045f045e045d045c045b045a,0x473047204720471047104700470046f046e046d046d046c046b046a04690468,0x47d047c047b047a047a04790479047804780477047604760475047504740474,0x4880488048704870486048504850484048404830482048104810480047f047e,0x49004900490048f048e048d048d048d048d048c048c048b048b048a04890489,0x497049604960496049604950495049504940493049304930493049204910491,0x49a049b049a049a049a049a049a049904990499049904990499049804970497,0x49f049f049e049e049d049d049d049d049d049d049c049c049c049c049b049a,0x4a604a604a504a404a404a304a204a104a104a104a004a004a004a0049f049f,0x4ad04ad04ac04ab04ab04aa04a904a904a804a804a804a704a704a704a604a6,0x4b604b604b504b504b404b304b304b204b104b104b004af04af04ae04ae04ad,0x4c404c304c304c204c104c004c004bf04be04bd04bc04bb04ba04b904b804b7,0x4d004cf04ce04cd04cc04cb04ca04c904c904c804c804c704c604c604c504c5,0x4db04da04da04d904d904d804d704d604d504d504d504d404d304d204d104d1,0x4e804e704e704e604e504e404e304e304e204e104e004df04de04dd04dc04dc,0x4f604f504f404f304f204f104f104f004ef04ee04ed04ec04ec04eb04ea04e9,0x5010501050004ff04fe04fd04fc04fb04fb04fa04f904f904f804f7]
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

def localPhase1 : Phase := ⟨0,73,1728,64⟩
def refs1 : Array ℕ := #[0x50f050e050d050c050b050a0509050805070506050605050504050405030502,0x51a05190519051805180517051605160515051405130512051105100510050f,0x5270526052505250524052305230522052105210520051f051e051d051c051b,0x5320532053105310530052f052f052e052d052c052b052a052a052905290528,0x53f053f053e053d053c053b053b053a05390538053805370536053505340533,0x548054705470547054605460546054505450544054305430542054105400540,0x552055105500550054f054e054e054d054c054b054b054b054a054a05490548,0x55b055a05590559055905580558055705550556055505550554055305530552,0x5600560055f055f055f055e055e055e055e055d055d055d055d055c055b055b,0x564056405630563056305620562056105610562056105610561056105610560,0x569056905680566056605670566056605660565056505650565056505640564,0x56f056f056f056e056e056e056e056d056d056c056b056a056a056a056a0569,0x578057805780577057705760575057405740574057305720572057105700570,0x5840583058205810580057f057f057e057e057d057c057b057b057a05790579,0x58f058e058d058c058b058b058a058905880587058705860586058505850584,0x59d059c059b059a059905980597059605950594059405930593059205910590,0x5a905a905a805a705a605a505a505a405a305a205a105a005a0059f059f059e,0x5b605b505b405b305b205b105b105b005af05ae05ae05ad05ac05ac05ab05aa,0x5c205c105c005c005bf05be05be05bd05bc05bb05ba05ba05b905b805b805b7,0xd000cf00cf00ce00ce00cd00cc00cc00cb00ca00ca05c405c300c700c705c2,0x5c805c700d905c605c500d700d700d600d600d500d400d400d300d200d200d1,0x5d205d105d105d005d005cf05cf05ce05cd05cd05cc05cc05cb05ca05ca05c9,0x5dc05dc05db05db05da05d905d805d805d705d705d605d605d505d305d405d3,0x5e605e605e505e505e405e305e305e205e205e105e005e005df05de05dd05dd,0x5f005ef05ef05ef05ee05ed05ec05eb05ea05e905e905e905e805e705e705e7,0x5fb05fb05fa05f905f805f705f705f705f605f405f505f405f305f205f205f1,0x603060306020602060206000601060005ff05fe05fe05fd05fd05fc05fc05fc,0x60b060a06090609060806080608060706070607060606060606060506040604,0x6130612061206120610061006110610060f060e060e060d060c060c060b060b,0x61b061b061a0619061906190618061806170617061606160616061506140613,0x6240624062406230623062206210620061f061e061e061d061d061c061c061b,0x62b062b062a0629062806280628062706270626062606250625062505450545,0x63606350635063406340633063206310630062f062f062e062d062d062d062c,0x64206410640063f063e063d063d063c063b063b063a063a0639063806370636,0x64f064f064e064d064c064b064a064906480648064706460646064506440643,0x65e065e065d065c065b065a0659065806570656065506540653065206510650,0x66906690668066706660665050205020503066406640663066206610660065f,0x678067706760675067406730672067206710670066f066e066d066c066b066a,0x6860685068406840683068206810680067f067e067d067d067c067b067a0679,0x6930693069206910690068f068e068d068d068c068b068a0689068806880687,0x69f069e069e069d069c069b069b069a069a0699069806970697069606950694,0x6a906a906a806a706a706a606a606a506a406a306a306a206a206a106a006a0,0x6b106b106b006b006b006af06ae06ae06ad06ad06ad06ac06ab06aa06aa06aa,0x6b706b606b606b606b506b506b506b506b406b406b306b306b206b206b206b1,0x6bd06bc06bb06bb06bb06ba06ba06ba06ba06b906b906b906b906b906b806b7,0x6c306c306c206c106c106c006c006c006c006bf06bf06bf06be06be06be06be,0x6ca06c906c906c806c806c806c706c706c606c506c506c506c406c406c406c3,0x6d406d306d306d306d206d106d006d006d006cf06ce06cd06cc06cc06cb06cb,0x6de06dd06dc06dc06db06da06da06d906d906d906d806d706d606d506d506d4,0x6eb06ea06ea06e906e806e706e706e606e506e406e306e306e206e106e006df,0x6f606f506f406f406f306f206f106f106f006f006ef06ef06ee06ee06ed06ec,0x70006ff06fe06fe06fd06fc06fc06fb06fb06fa06fa06f906f806f806f806f7,0x70a070a07090709070807070707070607050705070407040703070207020701,0x717071607150714071307130712071107110710070f070e070d070c070c070b,0x72307230722072107200720071f071e071d071c071c071b071a071907190718,0x730072f072e072d072c072c072b072a07290728072707270726072507250724,0x73b073a073a0739073807370737073607360735073407340733073207320731,0x74a07490748074707460745074407440743074207410740073f073e073d073c,0x756075507540753075207520751075107500750074f074f074e074d074c074b,0x76207610760075f075f075e075e075d075d075c075b075a0759075807580757,0x76b076a076a076a076907690768076707670766076607660765076407630763,0x2970297077202980299077107710770076f076f076f076e076d076c076c076c,0x775077507750775077507740774077307730773029402940294029602960297,0x777077707770777077707770777077707770777077707770777077607750775,0x779077907790778077807780777077707770777077707770777077707770777,0x77e077d077d077c077c077c077b077b077b077a077a07790779077907790779,0x78407840784078307830782078207820782078007810780077f077e077e077e,0x790078f078f078e078d078d078c078b078b078a078907880787078607860785,0x79a079907990798079807970797079607960795079507940794079307920791,0x7a507a407a307a207a107a107a007a0079f079f079e079e079d079c079c079b,0x7b107b107b107b007af07ae07ae07ad07ac07ab07ab07aa07a907a807a707a6,0x7bd07bc07bc07bb07ba07ba07b907b807b807b707b707b607b507b407b307b2,0x7ca07c907c907c807c707c607c507c407c307c207c107c107c007bf07bf07be,0x7d407d307d307d207d107d007d007cf07cf07ce07cd07cd07cc07cb07cb07cb,0x7df07de07de07dd07dc07db07db07da07da07d907d807d807d707d607d607d5,0x7ec07eb07ea07e907e807e707e607e607e507e407e307e207e107e107e007e0,0x7f707f607f607f607f507f407f407f307f307f207f207f107f007ef07ee07ed,0x803080208010801080007ff07fe07fd07fc07fc07fb07fb07fa07f907f807f8,0x80b080a080a080a080908090809080808080807080708070806080508040804,0x32e08130813032c032c0812081108110810080f080e080e080d080c080c080b,0x33603350335033503340333033203320332033103310330033003300814032e,0x33d033d033c033c033c033c033b033b033a0339033903390338033803370337,0x3410341034103410340034003400340033f033f033f033e033e033e033e033d,0x347034603450345034503450345034403440344034303430343034303430342,0x34b034a034a034a034903490349034903480348034803480347034703470347,0x35003500350034f034f034e034e034e034d034d034d034c034c034c034b034b,0x35a035903590358035703560356035503550354035303520352035203510351,0x36508150363036203620361036103600360035f035f035e035d035c035c035b,0x81f081e081e081d081c081b081a081908190818081803690368081708160366,0x82d082c082b082a082908290828082708260825082408230822082208210820,0x83c083b083a08390838083708360835083408340833083208310830082f082e,0x84808470846084508440843084207cc07cb084107cb0840083f083e083d083d,0x85408530853085208510850084f084e084d084d084c084b084b084a08490849,0x85f085e085d085c085c085b085a085a08590858085808570856085608550855,0x86c086b086b086a086908680867086708660865086408630863086208610860,0x87608750874087408730872087208710870086f086f086e086e086d086d086c,0x87e087e087d087d087d087c087c087b087b087a087a087a0879087808780877,0x887088608860885088508840883088308820881088008800880087f087f087f,0x88c088b088a088a088a088a0889088908890889088808880888088808870887,0x894089408930893089208910891089108910890088f088e088d088d088c088c,0x89b089a08990899089908980897089708970896089608960896089508950894,0x8a308a208a208a108a008a0089f089f089f089e089e089d089c089c089b089b,0x8ab08aa08aa08a908a908a808a808a808a708a708a708a608a508a408a308a3,0x8b408b408b308b208b208b208b108b008b008af08ae08ae08ad08ad08ac08ac,0x8be08bd08bd08bc08ba08bb08ba08b908b908b808b808b708b708b608b508b5,0x8c708c708c608c508c408c408c308c308c208c208c108c108c008c008bf08bf,0x8d308d208d108d008cf08cf08ce08cd08cc08cb08cb08ca08ca08c908c908c8,0x73707380738073908dc073a08db08da08da08d908d808d708d608d608d508d4,0x8e808e708e708e608e508e408e408e308e208e208e108e008e008df08de08dd,0x8f10720072007210722072208f008ef08ee08ed08ed08ec08eb08ea08e9072b,0x8fe08fd08fc08fb08fa08f908f908f808f708f608f508f408f408f308f2071d,0x90c090b090a09090908090709060906090509040904090309020901090008ff,0x918091709170916091609150915091409130912091209110910090f090e090d,0x92209210920091f091f091e091e091d091d091c091b091b091a091a09190919,0x92c092c092b092b092a09290929092809280927092609250925092409240923,0x93409340934093309320931093009300930092f092f092e092e092d092d092d,0x93b093a093a093a093a09390938093809370936093609360936093509350935,0x93e093e093e093e093e093e093e093d093d093d093c093c093c093b093b093b,0x942094209420942094109410941094109410941093f09400940093f093e093e,0x947094709460946094609450945094409440944094309430943094309420942,0x94e094e094d094c094c094b094a094a09490949094909480948094809470947,0x957095709560956095509540954095309520952095109500950094f094f094e,0x965096409630962096109600960095f095e095d095c095c095b095a09590958,0x970096f096f096e096d096c096b096a096a0969096909680967096709660966,0x97b097a097a0979097909780978097709760976097509740973097209710971,0x9880987098609850984098309820982098109800980097f097e097d097c097c,0x995099409940993099209910990098f098e098d098c098b098b098a098a0989,0x502050209a009a0099f099e099e099d099c099b099a09990998099809970996]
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

def localPhase2 : Phase := ⟨73,73,1664,64⟩
def refs2 : Array ℕ := #[0x9a409a309a209a209a100080008000700060005000400030002000200010000,0x9b109b009af09ae09ae09ad09ac09ac09ab09aa09a909a809a709a609a509a4,0x9be09bd09bc09bc09bb09ba09b909b809b709b709b609b609b509b409b309b2,0x9cb09ca09c909c909c809c709c709c609c509c409c309c209c109c009c009bf,0x9da09da09d909d809d709d609d509d409d309d209d109d009cf09ce09cd09cc,0x9e309e209e209e209e109e109e109e009e009df09de09de09dd09dc09db09db,0x9ed09ec09eb09eb09ea09e909e909e809e709e609e609e609e509e509e409e3,0x9f509f509f409f409f309f309f309f209f109f009ef09ef09ef09ee09ed09ed,0x9fb09fb09fa09fa09fa09f909f909f909f909f809f709f709f709f709f609f6,0x9fe09fe09fd09fd09fd09fd09fd09fc09fc09fd09fc09fc09fc09fb09fb09fb,0xa010a0100650064006400640a000a000a0009ff09ff09ff09ff09ff09fe09fe,0x6c006c006c006b006b006b006b00680068006900680067006700670a020a01,0xa050a0500740a040073007200720071007100710071006f006f006e0a03006d,0xa0d0a0c00800a0b007e0a0a0a0a0a090a09007a0a080a07007800780a060076,0xa18008e0a170a160a150a140a130a1200870a110a110a100a100a0f0a0e0a0d,0xa230a22009b0a2100990a2000970a1f0a1e0a1d0a1c0a1b0a1b0a1a0a1a0a19,0xa2d0a2d00a900a900a70a2c0a2b0a2a0a2900a30a280a270a270a260a250a24,0xb80a3400b600b500b500b300b30a3300b10a320a310a300a2f00ad0a2e00ab,0xa360a3500c300c300c200c100c000bf00be00bc00bc00bc00bb00ba00ba00b9,0xa3f0a3e0a3e0a3d0a3d0a3c0a3b0a3b00cb0a3a0a3a0a3900c80a380a3700c5,0xa4a0a490a480a480a470a460a460a450a450a440a430a430a420a410a410a40,0xa550a540a540a530a530a520a510a500a4f0a4f0a4e0a4d0a4c0a4b0a4b0a4a,0xa5e0a5e0a5d0a5c0a5b0a5b0a5a0a5a0a590a590a580a580a570a560a560a56,0xa660a660a650a650a650a640a640a630a630a620a620a620a610a600a5f0a5f,0xa710a6f0a700a6f0a6e0a6d0a6d0a6c0a6b0a6a0a690a690a690a680a670a67,0xa7c0a7b0a7b0a7a0a790a790a780a780a770a760a750a750a740a730a720a72,0xa840a840a830a830a830a820a810a810a800a800a800a7f0a7f0a7e0a7d0a7c,0xa8b0a8a0a890a890a880a880a880a870a870a870a860a860a860a850a850a85,0xa910a910a900a900a8f0a8f0a8e0a8e0a8e0a8e0a8d0a8d0a8c0a8c0a8b0a8b,0xa980a980a970a970a970a970a960a960a960a950a930a940a940a930a920a91,0xaa00aa00aa00a9f0a9f0a9f0a9e0a9d0a9c0a9b0a9a0a990a990a990a990a98,0xaa80aa80aa70aa60aa50aa50aa50aa40aa40aa30aa30aa20aa20aa20aa10aa1,0xab40ab30ab30ab20ab20ab10ab00aaf0aae0aad0aad0aac0aab0aaa0aaa0aa9,0x1510abf0abe014e0abd0abc0abc0abb0aba0aba0ab90ab80ab70ab60ab50ab4,0x1600ac6015e015e0ac5015c015b0ac401590ac30ac201560ac1015401540ac0,0x16e016e0aca016c016b016a016901680ac901660166016501640ac801620ac7,0x17b017b017a017901780176017701760175017401740173017201710170016f,0x18a01890188018701860185018401840183018201810180017f017e017d017c,0x198019701960196019501940193019201910190018f018f018e018d018c018b,0x1a401a401a301a201a101a001a0019f019f019e019d019c019b019a019a0199,0xad20ad10ad10ad00ad00acf0ace0acd0acd0acc0acc01a80acb01a601a601a5,0xadc0adc0adb0ada0ada0ad90ad90ad80ad80ad70ad60ad50ad50ad40ad40ad3,0xae30ae30ae20ae20ae20ae10ae10ae10ae00ae00ae00adf0adf0ade0add0add,0xae80ae80ae80ae80ae70ae70ae60ae60ae50ae50ae50ae50ae40ae40ae40ae3,0xaee0aed0aed0aed0aed0aec0aec0aec0aec0aeb0aea0aea0aea0aea0ae90ae8,0xaf40af30af20af20af10af10af10af00af00af00aef0aef0aef0aef0aee0aee,0xafa0afa0afa0af90af90af80af70af70af60af60af60af50af50af50af40af4,0xb030b020b020b020b010b000aff0aff0aff0afe0afd0afc0afc0afc0afb0afb,0xb0d0b0c0b0b0b0b0b0a0b0a0b090b080b080b070b060b060b050b040b030b03,0xb180b180b170b160b150b140b140b130b120b110b110b100b0f0b0f0b0e0b0d,0xb200b200b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b1a0b190b19,0xb2c0b2c0b2b0b2b0b2a0b290b280b270b270b260b250b240b230b220b220b21,0xb370b370b360b360b350b340b340b330b320b320b310b300b2f0b2e0b2e0b2d,0x2290b430b430b420b410b410b400b3f0b3e0b3d0b3d0b3c0b3b0b3a0b390b38,0x23602360235023402330233023202300230022f022f0b470b460b450b44022a,0x2430b4e0b4d02400b4c023f023e023e023c0b4b0b4a023a0b49023802380b48,0xb5c0b5b0b5a0b590b580b570b560b550b540b530b520b520b510b500b500b4f,0xb670b660b650b640b630b620b6202580b610b600b600b5f0b5e0b5d0b5d0251,0xb750b740b730b720b710b700b6f0b6e0b6d0b6c0b6b0b6a0b690b680b680b67,0xb7c02740b7b0b7b02720b7a0b7a0b790b790b780b780b770b770b760b760b75,0x27d027c027c027c027b027b027a027a02790b7f0b7f02780b7e0b7d0b7d0276,0x286028602860285028402840284028302820282028202810280027e027f027e,0x28c028c028c028c028c028b028b028a028a028a028902890289028802870286,0x28d028d028d028d028d028d028d028d028d028d028e028d028d028c028c028c,0x29002900290028f028f028f028d028f028f028d028d028d028d028d028d028d,0x298029602950296029602930292029202920291029102900290029002900290,0xb860b850b850b840b840b830b820b820b820b810b810b810b800b8002980298,0xb900b900b8f0b8e0b8d0b8c0b8c0b8b0b8b0b8a0b890b890b880b880b870b86,0xb9d0b9c0b9c0b9b0b9a0b990b980b970b960b950b940b930b920b920b910b91,0xbaa0ba90ba80ba70ba60ba60ba50ba40ba30ba20ba10ba00b9f0b9e0b9e0b9d,0xbb80bb80bb70bb60bb50bb40bb40bb30bb20bb10bb00baf0bae0bad0bac0bab,0xbc60bc50bc50bc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bba0bba0bb9,0x2e30bcd02e202e102e002e00bcc02dd0bcb0bcb0bca02db0bc90bc802d80bc7,0xbd10bd00bd00bcf0bce02e902e902e802e802e702e602e602e502e402e402e4,0xbde0bdd0bdc0bdb0bda0bd90bd90bd80bd80bd70bd60bd60bd50bd40bd30bd2,0xbea0be90be90be80be70be60be50be50be40be30be20be10be00be00bdf0bdf,0xbf60bf50bf40bf40bf30bf20bf10bf00bef0bee0bee0bed0bec0bec0beb0beb,0xc020c010c000bff0bfe0bfe0bfd0bfd0bfc0bfb0bfa0bfa0bf90bf90bf80bf7,0xc0d0c0c0c0b0c0b0c0a0c090c090c080c080c070c060c060c050c040c030c03,0xc170c160c150c140c140c130c120c120c120c110c110c100c0f0c0f0c0e0c0d,0xc1f0c1f0c1e0c1e0c1e0c1d0c1d0c1c0c1c0c1c0c1b0c1a0c190c190c180c17,0x34103410340034003400340033f033f0c230c230c220c220c210c210c210c20,0xc260c260c250c250c250c250c240c240c240c24034203420342034203410341,0xc2b0c2a0c290c290c290c290c290c280c280c280c280c270c270c270c270c26,0xc320c310c310c310c2f0c300c2f0c2f0c2e0c2e0c2e0c2d0c2b0c2b0c2b0c2c,0xc390c390c39034f0c380c370c370c360c350c350c350c340c330c330c320c32,0x35a0359035903580357035603560355035503540353035203520c3a03510351,0x36503640363036203620361036103600360035f035f035e035d035c035c035b,0x37103700370036f036e036d036c036b036b036a036a03690368036703660366,0x37f037e037d037c037b037b037a037903780377037603750374037403730372,0x38e038d038c038b038a03890388038703860386038503840383038203810380,0x39b0c3b039903980397039603950394039303930393039203910390038f038f,0xc400c3f0c3f0c3e03a503a303a303a203a103a10c3d039f039f039e039d0c3c,0xc4a0c490c490c480c470c460c450c450c440c430c4303ab0c420c4203a90c41,0xc560c550c550c540c530c520c510c510c500c4f0c4f0c4e0c4d0c4c0c4b0c4b,0xc600c5f0c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c580c580c570c570c56,0xc690c690c680c680c680c670c670c660c650c640c630c630c620c610c610c61,0xc710c700c6f0c6f0c6f0c6e0c6e0c6e0c6d0c6d0c6c0c6c0c6c0c6b0c6b0c6a,0xc7a0c790c780c780c780c780c770c770c770c760c750c750c740c740c730c72,0xc8103eb0c800c800c7f0c7f0c7e0c7e0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c7a,0xc850c850c840c840c840c830c8303ee03ee03ee03ed03ed03ed03ed03ec0c82,0xc8e0c8e0c8d0c8c0c8a0c8b0c8a0c890c890c890c880c870c870c860c860c85,0xc950c950c940c930c930c920c920c920c910c910c910c900c8f0c8f0c8e0c8e,0xc9d0c9d0c9d0c9c0c9c0c9c0c9b0c9a0c9a0c990c980c980c970c970c960c96,0xca50ca50ca40ca30ca20ca20ca20ca10ca10ca00ca00c9f0c9f0c9f0c9e0c9e,0xcad0cad0cad0cac0cab0cab0caa0caa0ca90ca90ca80ca80ca70ca70ca60ca6,0xcba0cb90cb90cb80cb70cb60cb50cb50cb40cb30cb30cb20cb10cb00caf0cae,0xcc70cc60cc60cc50cc40cc40cc30cc20cc10cc00cbf0cbe0cbd0cbd0cbc0cbb,0x43d0cd00cd0043b0ccf04390cce0ccd04360ccc0ccb0cca0cca04320cc90cc8,0x44b044a044904480447044704460445044404430cd1044204400440043f043d,0x4590cd40457045704550cd3045404530cd204510451044f044f044e044d044c,0xcd9046604660464046404620cd80cd80cd7045f045f0cd6045d045c045b0cd5,0xce0047204720cdf04710cde04700cdd046e0cdc0cdc046c046c0cdb0cda0468,0x47d047c047c047a047a047904790ce404780ce3047604760ce204750ce10474,0x4880488048704870486048504850484048404820482048104810480047f047e,0xce70ce70ce7048e048e0ce60ce60ce60ce6048c048c0ce50ce5048a04890489,0xcee0cec0ced0ced0cec0ceb0ceb0ceb0ceb0cea0cea0cea0cea0ce90ce80ce8,0xcf20cf30cf20cf20cf20cf20cf20cf10cf10cf10cf00cf00cf00cef0cee0cee,0xcf60cf60cf50cf50cf50cf50cf50cf40cf40cf40cf40cf40cf40cf40cf30cf2,0xcfc0cfc0cfc0cfb0cfb0cfa0cf90cf80cf80cf80cf70cf70cf70cf70cf60cf6,0xd060d060d050d040d030d030d020d010d000d000cff0cff0cff0cfe0cfd0cfc,0xd0f0d0f0d0e0d0e0d0d0d0d0d0c0d0c0d0b0d0b0d0a0d090d080d080d070d06,0xd1a0d1a0d190d180d170d160d160d150d150d140d130d120d100d110d100d0f,0xd260d250d240d240d230d220d220d210d210d200d1f0d1f0d1e0d1d0d1c0d1b,0xd310d300d300d2f0d2f0d2e0d2d0d2c0d2b0d2b0d2a0d290d280d280d270d27,0xd3d0d3c0d3c0d3b0d3a0d3a0d390d390d380d370d360d350d340d340d330d32,0x4f70d490d480d470d460d450d450d440d430d430d420d410d410d400d3f0d3e,0x5010501050004ff04fe04fd04fc04fb04fb04fa04f904f904f804f7]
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

def localPhase3 : Phase := ⟨73,73,1728,64⟩
def refs3 : Array ℕ := #[0xd4e0d4d0d4c0d4b0d4a050a0509050805070506050605050504050405030502,0xd590d580d580d570d570d560d550d550d540d530d520d510d500d4f0d4f0d4e,0xd650d640d630d630d620d610d610d600d5f0d5f0d5e0d5e0d5d0d5c0d5b0d5a,0xd720d710d700d700d6f0d6e0d6e0d6d0d6c0d6b0d6a0d690d680d670d670d66,0xd800d800d7f0d7e0d7d0d7c0d7c0d7b0d7a0d790d780d770d760d750d740d73,0xd890d880d880d880d870d870d870d860d860d850d840d840d830d820d810d81,0xd930d920d910d910d900d8f0d8f0d8e0d8d0d8c0d8c0d8c0d8b0d8b0d8a0d89,0xd9b0d9b0d9a0d9a0d990d990d990d980d970d960d950d950d950d940d930d93,0xda10da10da00da00da00d9f0d9f0d9f0d9f0d9e0d9d0d9d0d9d0d9d0d9c0d9c,0xda40da40da30da30da30da30da30da20da20da30da20da20da20da10da10da1,0x568056805680566056605670da60da60da60da50da50da50da50da50da40da4,0x56f056f056f056e056e056e056e056c056c056c056b056a056a056a0da70568,0xdaa0daa05780da905770576057505740574057405740572057205710da80570,0xdb30db20db10db005810daf0daf0dae0dae057d0dad0dac057b057b0dab0579,0xdbb058f0dba058d0db90db90db80db705890db60db60db50db50db40db40db3,0xdc60dc5059c0dc4059a0dc305980dc20dc10dc00dc00dbf0dbf0dbe0dbd0dbc,0xdce0dce05a805a805a60dcd0dcd0dcc0dcb05a30dca0dc90dc90dc80dc80dc7,0x5b605b605b405b305b305b105b10dd305af0dd20dd20dd10dd005ac0dcf05aa,0xdd50dd405c005c005bf05be05be05bd05bc05ba05ba05ba05b905b805b805b7,0xa3f0a3e0a3e0a3d0a3d0a3c0a3b0a3b00cb0a3a0a3a0dd605c30a380a3805c2,0xdda0dd90a480dd80dd70a460a460a450a450a440a430a430a420a410a410a40,0xde50de40de40de30de30de20de10de00ddf0ddf0dde0ddd0ddc0ddb0ddb0dda,0xdef0def0dee0ded0dec0dec0deb0deb0dea0dea0de90de90de80de60de70de6,0xdf80df80df70df70df70df60df60df50df50df40df30df30df20df10df00df0,0xe020e010e010e010e000e000dff0dfe0dfd0dfc0dfb0dfb0dfb0dfa0df90df9,0xe0e0e0d0e0c0e0b0e0a0e0a0e090e090e080e060e070e060e050e040e030e03,0xe170e170e160e160e160e150e140e130e120e110e110e100e100e0f0e0e0e0e,0xe1f0e1e0e1d0e1d0e1c0e1c0e1c0e1b0e1b0e1b0e1a0e1a0e1a0e190e180e18,0xe260e260e250e250e240e240e220e230e230e220e210e210e200e200e1f0e1f,0xe2c0e2c0e2b0e2b0e2b0e2b0e2a0e2a0e2a0e290e280e280e280e280e270e26,0xe330e330e330e320e320e3205480e310e300e2f0e2e0e2d0e2d0e2d0e2d0e2c,0xe3a0e3a0e390e380e370e370e370e360e360e350e350e340e340e340d860d86,0xe460e450e450e440e440e430e420e410e400e3f0e3f0e3e0e3d0e3c0e3c0e3b,0x6410e510e50063e0e4f0e4e0e4e0e4d0e4c0e4c0e4b0e4a0e490e480e470e46,0x64f0e58064d064d0e57064b064a0e5606480e550e5406460e53064406440e52,0x65e065e0e5b065c065b065a065906580e5a0656065506540653065106510e59,0x66906690668066706660665050205020503066406640663066206610660065f,0x678067706760675067406730672067206710670066f066e066d066c066b066a,0x6860685068406840683068206810680067f067e067d067d067c067b067a0679,0x6930693069206910690068f068e068d068d068c068b068a0689068806880687,0xe630e620e620e610e610e600e600e5f0e5f0e5e0e5d06970e5c069506950694,0xe6d0e6d0e6c0e6b0e6b0e6a0e6a0e690e690e680e680e670e670e660e650e64,0xe740e740e730e730e730e720e710e710e700e700e700e6f0e6f0e6e0e6e0e6e,0xe7a0e7a0e7a0e7a0e790e790e780e780e770e770e760e760e750e750e750e74,0xe810e800e7f0e7f0e7f0e7e0e7e0e7e0e7e0e7d0e7c0e7c0e7c0e7c0e7b0e7a,0xe870e850e860e8506c60e840e840e830e830e830e820e820e820e820e810e81,0xe8d0e8d0e8d0e8c0e8c0e8b0e8a0e8a0e890e890e890e880e880e880e870e87,0xe960e950e950e950e940e930e920e920e920e910e900e8f0e8f0e8f0e8e0e8e,0xea00e9f0e9f0e9f0e9e0e9e0e9d0e9c0e9c0e9b0e9a0e990e980e970e960e96,0xeac0eab0eaa0ea90ea80ea70ea70ea60ea50ea40ea40ea30ea20ea20ea10ea0,0xeb50eb50eb40eb40eb30eb30eb20eb20eb10eb10eb00eb00eaf0eaf0eae0ead,0xec00ec00ebf0ebf0ebe0ebd0ebc0ebb0ebb0eba0eba0eb90eb80eb70eb70eb6,0xeca0eca0ec90ec90ec80ec70ec70ec60ec50ec50ec40ec40ec30ec20ec20ec1,0x7170ed60ed50ed40ed30ed30ed20ed10ed00ecf0ecf0ece0ecd0ecc0ecc0ecb,0x72307230722072107200720071f071d071d071c071c0ed90ed80ed70ed70718,0x7300ede08e5072d08e7072c072b072b07290edd0edc07270edb072507250eda,0xee90ee80ee80ee70ee60ee50ee40ee308dd08de0ee20ee20ee10ee00ee00edf,0xef40ef30ef30ef20ef10ef00ef007450eef0eee0eee0eed0eec0eeb0eea073e,0xf020f010f010f000eff0efe0efd0efc0efb0efa0ef90ef80ef70ef60ef50ef4,0xf0a07620f090f0907600f080f080f070f070f060f050f040f040f030f030f02,0x76b076a076a076a0769076907680f0e07670f0d0f0d07660f0c0f0b0f0b0764,0x2970297077202980299077107710770076f076f076f076e076d076c076c076c,0x775077507750775077507740774077307730773029402940294029602960297,0x777077707770777077707770777077707770777077707770777077607750775,0x779077907790778077807780777077707770777077707770777077707770777,0xf0f077d077d077d077d077c077b077b077b077a077a07790779077907790779,0xf180f170f170f160f160f150f140f140f140f120f130f120f110f100f0f0f0f,0xf230f220f210f200f1f0f1e0f1e0f1d0f1d0f1c0f1b0f1b0f1a0f1a0f190f18,0xf300f2f0f2f0f2e0f2d0f2c0f2c0f2b0f2a0f290f280f270f260f260f250f24,0xf3d0f3c0f3b0f3a0f390f390f380f370f360f350f340f330f320f310f310f30,0xf4a0f4a0f490f480f470f460f460f450f440f430f430f420f410f400f3f0f3e,0xf580f570f570f560f550f540f530f520f510f500f4f0f4e0f4d0f4c0f4c0f4b,0x7ca0f6007c907c807c707c70f5f07c40f5e0f5d0f5c07c10f5b0f5a07bf0f59,0xf640f630f630f620f6107d007d007cf07cf07ce07cd07cd07cc07cb07cb07cb,0xf700f6f0f6e0f6d0f6c0f6b0f6b0f6a0f6a0f690f680f680f670f660f660f65,0xf7c0f7b0f7b0f7a0f790f780f770f770f760f750f740f730f720f720f710f71,0xf880f870f860f860f850f840f840f830f820f810f810f800f7f0f7f0f7e0f7d,0xf940f930f920f910f900f900f8f0f8f0f8e0f8d0f8c0f8c0f8b0f8b0f8a0f89,0xf9f0f9e0f9d0f9d0f9c0f9b0f9b0f9a0f9a0f990f980f980f970f960f950f95,0xc170c170fa50c140c140c140fa40fa40fa40fa30fa30fa20fa10fa10fa00f9f,0xc1f0c1f0c1e0c1e0c1e0c1d0c1d0c1c0c1c0c1c0c1b0c1a0c190c190c190c17,0x34103410340034003400340033f033f0c230c230c220c220c210c210c210c20,0xc260c260c250c250c250c250c240c240c240c24034203420342034203410341,0xc2b0c2a0c290c290c290c290c290c280c280c280c280c270c270c270c270c26,0xc320c310c310c310c2f0c300c2f0c2f0c2e0c2e0c2e0c2d0c2b0c2b0c2b0c2c,0xc390c390c39034f0c380c370c370c360c350c350c350c340c330c330c320c32,0x35a0359035903580357035603560355035503540353035203520c3a03510351,0x36508150363036203620361036103600360035f035f035e035d035c035c035b,0x81f081e081e081d081c081b081a081908190818081803690368081708160366,0x82d082c082b082a082908290828082708260825082408230822082208210820,0x83c083b083a08390838083708360835083408340833083208310830082f082e,0x84808460846084508440843084207cc07cb084107cb0840083f083e083d083d,0xfaa0fa90fa90fa80851084f084f084e084d084d0fa7084b084b084a08490fa6,0xfb50fb40fb30fb20fb10fb00faf0faf0fae0fad0fad08570fac0fac08550fab,0xfc20fc10fc10fc00fbf0fbe0fbd0fbd0fbc0fbb0fbb0fba0fb90fb80fb70fb6,0xfcb0fca0fc90fc90fc80fc70fc70fc70fc60fc50fc50fc40fc40fc30fc30fc2,0xfd50fd50fd40fd40fd40fd30fd30fd20fd10fd00fcf0fcf0fce0fcd0fcd0fcc,0xfde0fdd0fdd0fdc0fdc0fdb0fda0fda0fd90fd90fd80fd80fd80fd70fd70fd6,0xfe60fe50fe40fe40fe40fe40fe30fe30fe30fe20fe10fe10fe00fe00fdf0fdf,0x8990899089808980fec0fec0feb0feb0feb0fea0fe90fe80fe70fe70fe60fe6,0xff20ff20ff10ff10ff10ff00ff00fef0fef0fef0fee0fee0fee0fee0fed0fed,0xffa0ffa0ff90ff80ff70ff70ff70ff60ff60ff60ff50ff40ff40ff30ff30ff2,0x100210021001100010000fff0fff0fff0ffe0ffe0ffe0ffd0ffc0ffb0ffa0ffa,0x100a100a100a1009100910091008100710071006100510051004100410031003,0x1012101210121011100f1010100f100e100e100d100d100c100c100c100b100b,0x101b101b101a1019101810181017101710161016101510151014101410131013,0x10281027102610251024102310221022102110201020101f101e101d101d101c,0xee40ee60ee60ee70ee80ee8102f102e073d102d102d102c102b102b102a1029,0x8e81038103808e6103708e41036103508e21034103310321032103110300ee3,0x8f10720072007210722072208f008ef08ee08ed103908ec08ea08ea08e908e8,0x8fe103c08fc08fc08fa103b08f908f8103a08f608f608f408f408f308f2071d,0x1040090b090b090909090907103f103f103e09040904103d0902090109000900,0x104709170917104609161045091510440913104310430911091110421041090d,0x9220921104c091f091f091e091e104b091d104a091b091b1049091a10480919,0x92c092c092b092b092a09290929092809280926092609250925092409240923,0x10501050105009320932104f104e104e104e092f092f104d104d092d092d092d,0x1057105510561056105510541053105310531052105210521052105110511051,0x105b105b105b105b105b105b105b105a105a105a105910591059105810571057,0x105f105f105e105e105e105e105e105c105c105c105c105d105d105c105b105b,0x10651065106410631063106310621061106110611060106010601060105f105f,0x106f106f106e106d106c106c106b106a10691069106810681068106710661065,0x107810781077107710761076107510751074107410731072107110711070106f,0x1082108210811080107f107e107e107d107d107c107b107b107a107a10791078,0x108e108d108d108d108c108b108a108910891088108710871086108510841083,0x10981097109710961096109510951094109310931092109110901090108f108f,0x10a510a410a310a210a110a110a010a0109f109e109d109c109b109b109a1099,0x99610b110b110b010af10ae10ad10ac10ab10ab10aa10a910a910a810a710a6,0x502050209a009a0099f099e099e099d099c099b099a09990998099809970996]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
    by_cases hcut1 : γ ≤ ((1728:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1728:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1728:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((1728:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((1664:ℝ)*(Real.pi/2048)) ((1728:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((1728:ℝ)*(Real.pi/2048)) ((1792:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
