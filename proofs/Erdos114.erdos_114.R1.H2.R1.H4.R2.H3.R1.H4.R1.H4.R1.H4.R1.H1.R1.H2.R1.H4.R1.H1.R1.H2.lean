import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
  | 0 => #[0x3f1800,0x401800,0xd000d401801,0x380038411802,0x3d003d411803,0x540053421804,0x590058421805,0x6b0069431806,0x6b006a431906,0x71006e431907,0x80007d441908,0x860082441909,0x94008f45190a,0xa1009c46190b,0xa600a046190c,0xb300ab47190d,0xb800af47190e,0xb800b0471a0e,0xc400bb481a0f,0xca00bf481a10,0xd000c5491a10,0xd500c9491a11,0xe000d24a1a12,0xeb00db4b1a13,0xf000df4b1a14,0xfa00e74c1a15,0xff00ea4c1a16,0x10500f14d1b16,0x10a00f44d1b17,0x11400fc4e1b18,0x11900ff4e1b19,0x11e01034f1b19,0x12301064f1b1a,0x12c010d501b1b,0x1360113511b1c,0x13b0116511b1d,0x13f0119521b1d,0x145011f521c1e,0x1490122531c1e,0x14e0125531c1f,0x157012a541c20,0x15c012c541c21,0x160012f551c21,0x1650131551c22,0x1690134561c22,0x16e0136561c23,0x177013a571c24,0x178013e571d24,0x1810142581d25,0x1860144581d26,0x1890146591d26,0x18e0147591d27,0x19201495a1d27,0x197014a5a1d28,0x19f014d5b1d29,0x1a8014f5c1d2a,0x1ad01505c1d2b,0x1b101585d1e2b,0x1b701585d1e2c,0x1ba015a5e1e2c,0x1bf015a5e1e2d,0x1c2015b5f1e2d,0x1c7015c5f1e2e,0x1cf015d601e2f]
  | 1 => #[0x1d7015e611e30,0x1d90165611f30,0x1e10166621f31,0x1e60166621f32,0x1e90167631f32,0x1ee0167631f33,0x1f60168641f34,0x1fe0168651f35,0x2000170652035,0x2050170652036,0x2070170662036,0x20d0170662037,0x20f0171672037,0x2140171672038,0x2170171682038,0x21c0171682039,0x21e0179682139,0x224017968213a,0x226017969213a,0x22b017969213b,0x22d01796a213b,0x23301796a213c,0x23501816a223c,0x23a01816a223d,0x23d01816b223d,0x24201816b223e,0x24401896b233e,0x24a018a6b233f,0x24c01916b243f,0x24a01916a243f,0x248019169243f,0x24a019969253f,0x245019869253e,0x242019868253e,0x240019867253e,0x23b019867253d,0x238019766253d,0x23b019e66263d,0x238019e65263d,0x233019d65263c,0x230019d64263c,0x22b019c64263b,0x228019b63263b,0x220019a62263a,0x22201a062273a,0x220019f61273a,0x21a019e612739,0x217019d602739,0x212019c602738,0x20f019b5f2738,0x20901995f2737,0x20701985e2737,0x203019b5e2836,0x200019a5d2836,0x1f801945d2735,0x1f701975c2835,0x1f501955b2835,0x1ef01935b2834,0x1e6018f5a2833,0x1dd018b592832,0x1d50187582831,0x1d00188582930,0x1cd0186572930,0x1c4018156292f]
  | 2 => #[0x1be017e56292e,0x1bb017b55292e,0x1b5017855292d,0x1b2017654292d,0x1ac017354292c,0x1a9017053292c,0x1a3016d53292b,0x19b0169522a2a,0x1900160512929,0x1910162512a29,0x18b015e512a28,0x188015b502a28,0x1810158502a27,0x17e01544f2a27,0x17801504f2a26,0x174014d4e2a26,0x16e01494e2a25,0x16801454e2a24,0x16401414d2a24,0x15e013d4d2a23,0x15a01394c2a23,0x15501374c2b22,0x14a012e4b2b21,0x144012a4b2b20,0x13901214a2b1f,0x133011c4a2b1e,0x12f0118492b1e,0x1280113492b1d,0x122010e492b1c,0x1170104482b1b,0x11000ff482b1a,0x10c00fa472b1a,0x10500f5472b19,0x10600f6472c19,0xfa00ec462c18,0xf300e6462c17,0xed00e1462c16,0xe000d5452c15,0xda00d0452c14,0xcd00c4442c13,0xc600be442c12,0xbf00b8442c11,0xb800b1432c11,0xb100aa432c10,0xaa00a4432c0f,0x9b0096422d0e,0x940090422d0d,0x8d0089422d0c,0x860082422d0b,0x7b0078412d0b,0x740071412d0a,0x6c0069412d09,0x640062412d08,0x5c005b412d07,0x440042402d06,0x3a0039402d05,0x30002f402d04,0x260025402e03,0x1b001b402e02,0xf000f402e01,0x402e00,0x3f2e00,0x3f2e01,0x3f2e02]
  | 3 => #[0x3f2e03,0x3f2e04,0x1600153f2e05,0x2900283f2f06,0x3700363f2f07,0x4400423f2f08,0x4f004d3f2f09,0x5900573f2f0a,0x6300603f2f0b,0x6d00693f2f0c,0x7600723f2f0d,0x80007b3f2f0e,0x8800833f2f0f,0x91008b3f2f10,0x92008c3f3010,0x9b00943f3011,0xa3009c3f3012,0xab00a33f3013,0xb400ac403013,0xbc00b3403014,0xc400ba403015,0xcc00c1403016,0xd400c8403017,0xe100d4413018,0xe900db413019,0xf000e141301a,0xf800e841301b,0x10500f442311c,0x10c00f942301d,0x10d00fa42311d,0x114010142311e,0x120010b43311f,0x1270111433120,0x133011b443121,0x13a0121443122,0x1410126443123,0x145012a453123,0x14c0130453124,0x1570139463125,0x15e013e463126,0x1630143473226,0x16a0149473227,0x171014e473228,0x1750151483228,0x17c0156483229,0x186015e49322a,0x18d016349322b,0x197016b4a322c,0x1a101734b322d,0x1a801774b322e,0x1ab017a4c322e,0x1b401814c332f,0x1bd01884d3330,0x1bc01864d3230,0x1c1018b4e3330,0x1c7018f4e3331,0x1d101964f3332,0x1d8019a4f3333,0x1db019c503333,0x1e401a2513334,0x1eb01a6513335,0x1ee01a8523335,0x1f701ae533336,0x1fa01b0543336]
  | 4 => #[0x20201b7543437,0x20501b9553437,0x20a01b9553338,0x20c01bc553438,0x20e01be563438,0x21501c1563439,0x21701c3573439,0x22101c858343a,0x22a01cd59343b,0x22c01cf5a343b,0x23501d35b343c,0x23901d85c353c,0x24001db5c353d,0x23e01d85c343d,0x24201dd5d353d,0x24501de5e353d,0x24b01e15e353e,0x24d01e25f353e,0x25001e460353e,0x25901e761353f,0x25b01e962353f,0x25f01ee63363f,0x26101ef64363f,0x26301f065363f,0x26501f266363f,0x25f01f066363e,0x26101f366373e,0x25a01f166373d,0x25c01f267373d,0x25601f067373c,0x25001ee67373b,0x24d01ec66373b,0x24701ea66373a,0x24101e7663739,0x23a01e4663738,0x23c01e7663838,0x23901e6653838,0x23101e0653737,0x23301e3653837,0x22c01e0653836,0x22601dd653835,0x22401db643835,0x21d01d8643834,0x21501d2633833,0x20e01cf633832,0x20c01cd623832,0x20501c9623831,0x1ff01c6623830,0x1fc01c4613830,0x1f601c061382f,0x1f301be60382f,0x1ed01ba60382e,0x1e701b660382d,0x1e501b65f392d,0x1df01b25f392c,0x1d501a95e382b,0x1d601ab5e392b,0x1cd01a45d392a,0x1c701a05d3929,0x1c4019d5c3929,0x1be01995c3928,0x1b701955c3927,0x1b401925b3927,0x1ae018e5b3926]
  | 5 => #[0x1ab018b5a3926,0x1a501865a3925,0x19c017f593924,0x1920177583923,0x18c0173583922,0x183016b573921,0x1790163563920,0x16f015b55391f,0x169015655391e,0x160014d54391d,0x156014553391c,0x150014053391b,0x14c013d523a1b,0x1460138523a1a,0x13c012e513919,0x13c012f513a19,0x136012a513a18,0x1320126503a18,0x128011c4f3a17,0x12201174f3a16,0x117010d4e3a15,0x11101084e3a14,0x10c01034d3a14,0x10600fe4d3a13,0xfb00f44c3a12,0xf000e94b3a11,0xe400de4a3a10,0xde00d94a3a0f,0xd200ce493a0e,0xc600c2483a0d,0xc000bd483a0c,0xb300b0473a0b,0xad00ab473a0a,0xa600a3463a0a,0xa0009e463a09,0x910090453a08,0x820081443a07,0x7c007b443a06,0x710070433a06,0x6b006a433a05,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0xf000f403a01,0x403b00,0x3f3b00,0x3f3a00,0x3e3b01,0x3d3b02,0x3d3b03,0x3c3b03,0x3c3b04,0x3b3b05,0x3a3b06,0x3a3b07,0x393b08,0x393b09,0x383b0a,0x383b0b,0x373b0c,0x363b0d,0x363b0e,0x40003353b0f]
  | 6 => #[0xb0007353b10,0x11000c343b11,0x170010343b12,0x170010333b12,0x1c0014333b13,0x220018333b14,0x27001b323b15,0x35002d323b16,0x390030313b17,0x520049313b18,0x66005c313b19,0x56004c303b19,0x6a005f303b1a,0x7b006f303b1b,0x8a007d303b1c,0x7e00722f3b1c,0x8e00802f3b1d,0x9c008d2f3b1e,0xa000902e3b1f,0xae009e2e3c20,0xbb00a92e3c21,0xba00a82e3b21,0xc600b32e3b22,0xc700b42e3c22,0xd300bf2e3c23,0xd600c12d3b24,0xd700c22d3c24,0xe200cc2d3c25,0xed00d62d3c26,0xf800df2d3c27,0x10200e92d3c28,0x10d00f12d3c29,0x11700fa2d3c2a,0x12101032d3c2b,0x12b010b2d3c2c,0x13401132d3c2d,0x13e011b2d3c2e,0x14801232d3c2f,0x151012b2d3c30,0x15a01322d3c31,0x15f01362e3c31,0x168013e2e3c32,0x17101452e3c33,0x17a014c2e3c34,0x17e01502f3c34,0x18701562f3c35,0x190015d2f3c36,0x1940161303c36,0x19d0167303c37,0x1a90171313c38,0x1b20177313c39,0x1b5017b323c39,0x1be0181323c3a,0x1c20184333c3a,0x1ca018a333c3b,0x1cd018d343c3b,0x1d90195353c3c,0x1dd0198363c3c,0x1e5019e363c3d,0x1e801a1373c3d,0x1eb01a3383c3d,0x1f301a9383c3e,0x1f701ab393c3e,0x1fa01ae3a3c3e]
  | 7 => #[0x1fd01b13b3c3e,0x20501b63b3c3f,0x20801b83c3c3f,0x20b01bb3d3c3f,0x20e01bd3e3c3f,0x21101c03f3c3f,0x21401c2403c3f,0x21701c4413c3f,0x21901c7423c3f,0x21c01c9433c3f,0x21f01cb443c3f,0x21701c6443c3e,0x21901c8453c3e,0x21c01cb463c3e,0x21701c8473c3d,0x21a01ca483c3d,0x21201c6483c3c,0x21501c8493c3c,0x21701ca4a3c3c,0x21001c64a3c3b,0x21301c84b3c3b,0x20b01c44b3c3a,0x20e01c64c3c3a,0x20701c24c3c39,0x20901c44d3c39,0x20201bf4d3c38,0x1fd01bd4e3c37,0x1f601b94e3c36,0x1f901bb4f3c36,0x1f201b74f3c35,0x1eb01b24f3c34,0x1e601b0503c33,0x1df01ab503c32,0x1d801a7503c31,0x1d401a4513c30,0x1cd01a0513c2f,0x1c7019b513c2e,0x1c00196513c2d,0x1b90191513c2c,0x1b2018c513c2b,0x1ab0187513c2a,0x1a40182513c29,0x19e017d513c28,0x1970178513c27,0x1900173513c26,0x186016b503c25,0x18a016e513c25,0x1800166503c24,0x1790160503c23,0x172015b503c22,0x16c0156503c21,0x162014d4f3c20,0x15b01484f3c1f,0x15401424f3b1e,0x15501424f3c1e,0x14a01394e3c1d,0x14301334e3b1c,0x13d012e4e3c1b,0x13701294e3c1a,0x13201244d3b1a,0x12c011f4d3b19,0x12501194d3b18,0x11a010f4c3b17,0x114010a4c3b16]
  | 8 => #[0x10e01044c3b15,0x10901004b3b15,0x10300fa4b3b14,0xf700ef4a3b13,0xf100ea4a3b12,0xeb00e44a3b11,0xdf00d9493b10,0xd900d4493b0f,0xcc00c8483b0e,0xbf00bc473b0d,0xb900b6473b0c,0xac00a9463b0b,0xa600a3463b0a,0x970095453b09,0x910090453b08,0x820081443b07,0x7c007b443b06,0x6b006a433b05,0x660065433b04,0x580057423b04,0x520052423b03,0x400040413b03,0x3a003a413b02,0x380038413b01,0xf000f403b01,0x3e3b00,0x3b3b04,0x3b3a05,0x393a07,0x393a08,0x383a08,0x383a09,0x373a0a,0x363a0b,0x363a0c,0x353a0d,0x343a0e,0x343a0f,0x333a0f,0x40003333a10,0xb0007323a11,0x11000b313a12,0x16000f303a13,0x1b0013303a14,0x2000172f3a15,0x25001a2e3a16,0x2a001d2e3a17,0x2a001d2d3a17,0x2e00202c3a18,0x3200232c3a19,0x3600262b3a1a,0x3a00282a3a1b,0x3d002b2a3a1c,0x3d002b293a1c,0x41002d293a1d,0x440030283a1e,0x470032273a1f,0x41002d27391f,0x5b004c273a20,0x4a003a263a20,0x60004f263921,0x4e003f253921,0x670056253922,0x7c0069253923]
  | 9 => #[0x6f005c243923,0x82006f243924,0x760063233924,0x890074233925,0x7d0069223925,0x8f007a223926,0x96007f213927,0xa6008e213928,0x9d0085203928,0xad0094203929,0xb300991f392a,0xc200a61f392b,0xba009e1e392b,0xc800ab1e392c,0xc000a31d392c,0xce00b01d392d,0xd500b51c392e,0xe200c11c392f,0xdb00ba1b392f,0xe600c31b3830,0xe200bf1a3930,0xef00cb1a3931,0xe600c2193831,0xf300cd193832,0x10000d8193833,0xf900d2183833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11f00f0163837,0x11900eb153837,0x12500f5153838,0x13100fe153839,0x13c010715383a,0x13a010415373a,0x143010c14383b,0x140010914373b,0x14c011214373c,0x150011615373c,0x15b011f15373d,0x166012715373e,0x16b012b16373e,0x175013316373f,0x177013417363f,0x17c013818363f,0x180013b19363f,0x184013f1a363f,0x18801431b363f,0x18c01471c363f,0x182013f1c363e,0x18401401d353e,0x18801441e353e,0x18c01471f353e,0x18301411f353d,0x187014420353d,0x18b014821353d,0x182014121353c,0x186014522353c,0x18a014823353c,0x180014223353b,0x184014524353b,0x182014324343b,0x189014925353b]
  | 10 => #[0x17f014225353a,0x17d013f25343a,0x181014326343a,0x178013d263439,0x17c0140273439,0x177013d283438,0x172013b293437,0x177013e2a3437,0x16e01382a3436,0x172013c2b3436,0x16d01392c3435,0x16201302c3334,0x16901362d3434,0x16201312e3333,0x15e012e2f3332,0x15501282f3331,0x159012c303331,0x1550129313330,0x14c012331332f,0x151012732332f,0x14d012533332e,0x144011e33332d,0x149012234332d,0x141011b34332c,0x13f011934322c,0x13d011935332b,0x138011536322a,0x12f010e363229,0x1340113373229,0x12c010c373228,0x128010a383227,0x1200104383226,0x11d0102393225,0x11400fb393224,0x11a01003a3224,0x11200f93a3223,0x10900f23a3222,0x10700f13b3221,0x10500ef3b3121,0xfd00e83b3120,0x10300ee3c3120,0xfb00e73c311f,0xf300e03c311e,0xf100df3d311d,0xe800d83d311c,0xe000d13d311b,0xde00d03e311a,0xd600c93e3119,0xce00c23e3118,0xc600ba3e3117,0xcc00c13f3017,0xcd00c23f3117,0xc500ba3f3116,0xbc00b23f3015,0xb400ab3f3014,0xac00a4403012,0xa4009d403011,0x9c0096403010,0x93008e40300f,0x8b008640300e,0x83007e40300d,0x7a007740300c,0x72006e40300b,0x69006640300a]
  | 11 => #[0x690066402f0a,0x60005d402f09,0x570055402f08,0x4d004c402f07,0x440043402f06,0x3a003a402f05,0x300030402f04,0x260026402f03,0x1b001b402f02,0xf000f402f01,0x402f00,0x3f2f00,0x3e2e03,0x3e2e04,0x3d2e05,0x3d2e06,0x3d2e07,0x3c2e08,0x3c2e09,0x3c2e0a,0x3c2d0a,0x3b2d0b,0x3b2d0c,0x3a2d0d,0x23001f3a2d0e,0x190014392d0f,0x370031392d10,0x33002d382d11,0x480041382d12,0x47003f372d13,0x580050372d14,0x46003d362d14,0x57004d362c15,0x57004d352c16,0x67005c352c17,0x68005d342c18,0x77006a342c19,0x6a005d332c19,0x79006b332c1a,0x7b006c322c1b,0x890079322c1c,0x7d006e312c1c,0x8b007b312c1d,0x8e007c302c1e,0x990086302b1f,0x8f007c2f2b1f,0x92007e2e2b20,0x9f008a2e2b21,0xa3008c2d2b22,0xa6008f2c2b23,0xaa00922b2b24,0xb7009c2b2b25,0xae00942a2b25,0xbb009f2a2b26,0xbf00a2292b27,0xb7009a282b27,0xc100a2282a28,0xc500a5272a29,0xc900a8262a2a,0xce00ab252a2b,0xd300ae242a2c,0xd700b1232a2d,0xd900b222292e,0xdc00b5222a2e]
  | 12 => #[0xe100b8212a2f,0xde00b521292f,0xe300b8202930,0xef00c2202931,0xe800bb1f2931,0xed00bf1e2932,0xf300c21d2933,0xf800c61c2934,0xee00bc1b2834,0xfa00c51b2835,0xf400c01a2835,0x10000c91a2836,0xf900c3192836,0x10500cc192837,0xff00c7182837,0x10a00d0182838,0x10400ca172838,0x10d00cf172739,0x10a00ce162839,0x10c00cd15273a,0x10600c814273a,0x11200d114273b,0x10c00cb13273b,0x11800d413273c,0x11200cf12273c,0x10c00ca11273c,0x10800c511263c,0x11400ce11263d,0x10e00c910263d,0x11a00d210263e,0x11600cd10253e,0x12200d510253f,0x11e00d110243f,0x11200c810243e,0x10e00c310233e,0x10200bb10233d,0x10800c011233d,0x10400bb11223d,0xf800b211223c,0xfe00b812223c,0xf200af12223b,0xf900b413223b,0xed00ab13223a,0xe800a613213a,0xe300a3142139,0xd60099142138,0xdd009f152138,0xd00095152137,0xca0092162136,0xc6008d162036,0xb80082162035,0xc00089172035,0xb2007e172034,0xba0085182034,0xac007a182033,0xa60076192032,0x910064191f31,0x9b006d1a1f31,0x8b005f1a1f30,0x9600691b1f30,0x85005b1b1f2f,0x7f00571c1f2e,0x7900521d1f2d,0x72004e1e1f2c]
  | 13 => #[0x6d00481e1e2c,0x7a00541f1e2c,0x6600431f1e2b,0x60003f201e2a,0x47002a201e29,0x5a003a211e29,0x3f0024211e28,0x530036221e28,0x36001d221e27,0x4d0031231e27,0x2c0016231e26,0x3f0025241d26,0xc0002241d25,0x380020251d25,0x251d24,0x31001a261d24,0x261d23,0x271d22,0x281d21,0x291d20,0x291d1f,0x2a1c1f,0x2a1c1e,0x2b1c1e,0x2b1c1d,0x2c1c1c,0x2d1c1b,0x2d1c1a,0x2e1c1a,0x2e1c19,0x2f1c19,0x2f1c18,0x301b17,0x311b16,0x311b15,0x321b15,0x321b14,0x331b14,0x331b13,0x341b12,0x351b11,0x351b10,0x351a10,0x361a0f,0x371a0e,0x371a0d,0x381a0c,0x391a0b,0x391a0a,0x3a1a09,0x3a1a08,0x3b1908,0x3b1907,0x3c1906,0x3c1905,0x3d1904,0x3d1903,0x3e1902,0x3e1901,0x3f1901,0x3f1900,0x430042411804,0x490048411805,0x5e005c421806]
  | 14 => #[0x640061421707,0x690066421708,0x7b0076431709,0x80007b43170a,0x86008043170b,0x8c008543170c,0x8b008443160c,0x91008a43170d,0x97008f43170e,0xa5009a44160f,0xaa009f441610,0xb000a3441611,0xb600a7441612,0xbc00ac441613,0xc200b0441614,0xc100ae441514,0xc600b2441515,0xcc00b6441516,0xd200ba441517,0xd800be441518,0xde00c2441519,0xe400c544151a,0xea00c944151b,0xee00c944141c,0xf400cc44141d,0xfa00cf44141e,0x10000d244141f,0x10500d5441420,0x10600d4431421,0x10c00d7431422,0x11200d9431423,0x11000d4431323,0x11600d7431324,0x11100d3421324,0x11700d6421325,0x11d00d8421326,0x12300da421327,0x12000d4421227,0x12400d9411328,0x12a00db411329,0x12700d4411229,0x12900d440122a,0x12f00d540122b,0x13000d43f122c,0x13600d63f122d,0x13300ce3f112d,0x13400cd3e112e,0x13a00cf3e112f,0x13b00ce3d1130,0x13d00cd3c1131,0x14300ce3c1132,0x13e00cc3b1132,0x14000c53b1033,0x14200c43a1034,0x14300c3391035,0x13f00c1381035,0x14000b9380f36,0x14500c3381036,0x14700c2371037,0x14100b9370f37,0x14300b8360f38,0x13f00b6350f38,0x14500b7350f39,0x14000b5340f39]
  | 15 => #[0x14100ad340e3a,0x13c00ab330e3a,0x13800a9320e3a,0x13e00ab320e3b,0x13900a9310e3b,0x14000aa310e3c,0x13b00a8300e3c,0x13700a62f0e3c,0x130009c2f0d3c,0x136009d2f0d3d,0x132009b2e0d3d,0x12d00992d0d3d,0x12f00992c0d3e,0x127008e2c0c3e,0x12a00972b0d3e,0x122008c2b0c3e,0x11d008a2a0c3e,0x11f0089290c3f,0x11a0087280c3f,0x111007c280b3f,0x10b007a270b3f,0x1060077260b3f,0x1010075250b3f,0xfb0072240b3f,0xf00067240a3f,0xea0064230a3f,0xe40061220a3f,0xd5005a210a3e,0xc9004f21093e,0xc2004b20093e,0xb9004720093d,0xb100431f093d,0xa100371f083d,0x8d002e1e083c,0x8100281e083b,0x6b001c1e073b,0x7500231d083b,0x4a000f1d073a,0x3200071d0739,0x1d0738,0x1d0638,0x1d0637,0x1d0636,0x1d0635,0x1d0634,0x1d0533,0x1d0532,0x1e0531,0x1e0530,0x1e0430,0x1e042f,0x1e042e,0x1f042e,0x1f042d,0x1f042c,0x20042c,0x20042b,0x20032a,0x21032a,0x210329,0x210328,0x220328,0x220327,0x220326]
  | 16 => #[0x230226,0x230326,0x230325,0x240224,0x240223,0x250223,0x250222,0x260221,0x260220,0x270220,0x27011f,0x28011f,0x28011e,0x29011d,0x29011c,0x2a011c,0x2a011b,0x2b001a,0x2b011a,0x2c0119,0x2c0018,0x2d0017,0x2e0017,0x2e0016,0x2e0015,0x2f0015,0x300014,0x300013,0x310012,0x320011,0x320010,0x33000f,0x34000f,0x34000e,0x34000d,0x35000d,0x36000c,0x36000b,0x37000a,0x380009,0x380008,0x390007,0x3a0007,0x3a0006,0x3a0005,0x3b0005,0x3c0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x380038410001,0x380038410002,0x4f004f420003,0x4f004f420004,0x610061430005,0x700070440005,0x700070440006,0x7d007d450007,0x7d007d450008,0x890089460009]
  | 17 => #[0x94009447000a,0x94009447000b,0x9e009e48000b,0x9e009e48000c,0xa800a849000d,0xa800a849000e,0xb100b14a000e,0xb100b14a000f,0xb900b94b0010,0xb900b94b0011,0xc200c24c0011,0xc200c24c0012,0xc200c24c0013,0xca00ca4d0013,0xca00ca4d0014,0xd100d14e0015,0xd900d94f0016,0xd900d94f0017,0xe000e0500018,0xe000e0500019,0xe700e751001a,0xe700e751001b,0xed00ed52001b,0xed00ed52001c,0xed00ed52001d,0xf400f453001e,0xf400f453011f,0xfa00fa54011f,0xfa00fa540020,0xfa00fa540120,0x1000100550121,0x1000100550122,0x1000100550123,0x1060106560123,0x1060106560124,0x1060106560225,0x10c010c570226,0x10c010c570227,0x10c010c570228,0x1120112580228,0x1120112580229,0x122011258032a,0x112011258022b,0x124011859032b,0x124011859032c,0x124011859032d,0x125011859032e,0x125011859032f,0x141011859042f,0x144011d5a0430,0x145011d5a0431,0x146011d5a0432,0x147011d5a0433,0x147011d5a0434,0x15d011d5a0534,0x15e011d5a0535,0x15f011d5a0536,0x15e0118590536,0x161011d5a0537,0x16f0118590637,0x1710118590638,0x1730118590639,0x175011859063a,0x173011258063a]
  | 18 => #[0x181011258073a,0x183011258073b,0x181010c57073b,0x183010c57073c,0x18f010656083d,0x183010656073d,0x18d010055083d,0x190010055083e,0x18d00fa54083e,0x19800fa54093e,0x19600f453093e,0x19600ed52093f,0x19400e751093f,0x19e00e7510a3f,0x19b00e0500a3f,0x19200e050093f,0x19900d94f0a3f,0x19600d14e0a3f,0x19300ca4d0a3f,0x19c00ca4d0b3f,0x19900c24c0b3f,0x19600b94b0b3f,0x19300b94b0b3e,0x19000b14a0b3e,0x18d00a8490b3e,0x19400a8490c3e,0x19200a4480c3e,0x18a00a4470c3d,0x18700a4460c3d,0x18e00b0460d3d,0x18600b0450d3c,0x18000a4450c3c,0x18300b0440d3c,0x17b00b0430d3b,0x17800af420d3b,0x17300af420d3a,0x17900bb420e3a,0x17600bb410e3a,0x17000bb410e39,0x16d00ba400e39,0x16400b93f0e38,0x15a00b83e0e37,0x15a00c23e0f36,0x15600c13d0f36,0x15000c13d0f35,0x14c00bf3c0f35,0x14600be3c0f34,0x14100bd3b0f34,0x13600bb3b0f32,0x13500c13a1032,0x12f00c03a1031,0x12900be3a1030,0x12400bc391030,0x11d00ba39102f,0x11b00bf39112e,0x11600bc38112e,0x10f00b938112d,0x10800b738112c,0x10200b337112c,0xfb00b037112b,0xf400ac37112a,0xed00a9371129,0xf100af371229,0xe300a6361228]
  | 19 => #[0xdb00a1361227,0xd4009d361226,0xcc0098361225,0xc40093361224,0xc70098361324,0xbf0092361323,0xb30088361222,0xb6008d361322,0xae0086361321,0xa5007f351321,0xa50080361320,0x9b007936131f,0x87006835131e,0x92007236131e,0x8b006e36141d,0x80006636141c,0x75005d36141b,0x69005336141a,0x5c0048361419,0x4d003b361418,0x3c002b361417,0x230015361416,0x440035371516,0x300023371515,0xa0003371514,0x371513,0x371512,0x381512,0x381511,0x381510,0x38150f,0x39150e,0x39160e,0x39160d,0x39160c,0x39160b,0x3a160b,0x3a160a,0x3b1609,0x3b1608,0x3b1708,0x3b1707,0x3c1606,0x3c1706,0x3c1705,0x3d1704,0x3d1703,0x3e1702,0x3e1701,0x3f1d00,0x401d00,0xe000e401d01,0x390038411d02,0x3e003d411d03,0x3e003d411e03,0x550054421e04,0x5a0059421e05,0x6d006b431e06,0x720070431e07,0x82007f441e08,0x870084441e09,0x960092451e0a,0xa3009e461e0b,0xa4009f461f0b]
  | 20 => #[0xa900a4461f0c,0xb600af471f0d,0xbb00b4471f0e,0xc700bf481f0f,0xcd00c3481f10,0xd300c9491f10,0xd800ce491f11,0xe300d84a1f12,0xee00e14b1f13,0xef00e24b2013,0xf400e64b2014,0xff00ef4c2015,0x10400f34c2016,0x10900f84d2016,0x10e00fc4d2017,0x11901044e2018,0x11e01084e2019,0x122010c4f2019,0x12801104f201a,0x131011750201b,0x132011950211b,0x13c012051211c,0x141012451211d,0x145012752211d,0x14b012b52211e,0x14f012e53211e,0x154013253211f,0x15d0138542120,0x163013b542121,0x166013e552121,0x16c0141552122,0x1700147562222,0x1760149562223,0x17f014f572224,0x1870154582225,0x18d0157582226,0x190015a592226,0x196015c592227,0x199015e5a2227,0x19e01605a2228,0x1a701655b2229,0x1a801695b2329,0x1b1016d5c232a,0x1b6016f5c232b,0x1b901715d232b,0x1bf01725d232c,0x1c201745e232c,0x1c701765e232d,0x1ca01785f232d,0x1cf01795f232e,0x1d9018160242f,0x1e20184612430,0x1ea0186622431,0x1ef0187622432,0x1f20188632432,0x1f70189632433,0x200018b642434,0x2010191642534,0x2090193652535,0x208018c652435,0x20f0193652536,0x2110194662536,0x2170195662537,0x2190195672537]
  | 21 => #[0x21f0196672538,0x2210196682538,0x2270197682539,0x229019d682639,0x22e019e68263a,0x231019e69263a,0x236019f69263b,0x239019f6a263b,0x23e019f6a263c,0x24001a66a273c,0x24601a76a273d,0x24801a76b273d,0x24e01a76b273e,0x25001ae6b283e,0x25501ae6b283f,0x25301ae6a283f,0x25501b46a293f,0x25301b469293f,0x24e01b369293e,0x24d01b9682a3e,0x24b01b368293e,0x24b01b8672a3e,0x24501b8672a3d,0x24301b7662a3d,0x24101b6652a3d,0x23b01b5652a3c,0x23d01bb652b3c,0x23b01ba642b3c,0x23501b8642b3b,0x23201b7632b3b,0x22a01b5622b3a,0x22701b4612b3a,0x22101b2612b39,0x21f01b1602b39,0x21901af602b38,0x21801b25f2c38,0x21201b05f2c37,0x21001af5e2c37,0x20901ad5e2c36,0x20701ab5d2c36,0x20101a95d2c35,0x1fe01a75c2c35,0x1fc01a55b2c35,0x1f501a35b2c34,0x1ed019e5a2c33,0x1e40199592c32,0x1e5019c592d32,0x1dc0197582d31,0x1d60194582d30,0x1d30192572d30,0x1ca018c562d2f,0x1c40189562d2e,0x1c10186552d2e,0x1ba0183552d2d,0x1b70180542d2d,0x1b1017d542d2c,0x1ae017a532d2c,0x1a80176532d2b,0x1a90179532e2b,0x19f0172522e2a,0x196016b512e29,0x1900167512e28,0x18c0164502e28,0x186015f502e27]
  | 22 => #[0x182015c4f2e27,0x17c01584f2e26,0x17901554e2e26,0x17201504e2e25,0x16c014c4e2e24,0x16801484d2e24,0x16201444d2e23,0x15e01404c2e23,0x158013d4c2f22,0x14e01344b2f21,0x148012f4b2f20,0x13d01264a2f1f,0x13701214a2f1e,0x132011d492f1e,0x12c0118492f1d,0x1250113492f1c,0x11a0109482f1b,0x1130103482f1a,0x10f00ff472f1a,0x10800f9472f19,0x10900fa473019,0xfd00f0463018,0xf600ea463017,0xef00e4463016,0xe300d9453015,0xdc00d3453014,0xcf00c7443013,0xc800c0443012,0xc100ba443011,0xba00b3433011,0xb300ad433010,0xac00a643300f,0x9d009842300e,0x9d009842310e,0x96009242310d,0x8e008a42300c,0x87008442310b,0x7d007a41310b,0x75007241310a,0x6d006b413109,0x650063413108,0x5d005c413107,0x450043403106,0x3b003a403105,0x310030403104,0x260026403103,0x1b001b403102,0xf000f403101,0xf000f403201,0x403200,0x3f3200,0x3f3201,0x3f3202,0x3f3203,0x3f3204,0x1800173f3205,0x2a00293f3206,0x3800373f3207,0x4500433f3208,0x50004e3f3309,0x5b00583f330a,0x6500623f320b,0x6500623f330b,0x6f006b3f330c]
  | 23 => #[0x7800743f330d,0x82007d3f330e,0x8b00853f330f,0x94008e3f3310,0x9c00963f3311,0xa5009e3f3312,0xad00a63f3313,0xb600ae403313,0xbe00b5403314,0xc600bc403315,0xce00c3403316,0xd600cb403417,0xe300d7413318,0xe400d8413418,0xec00df413419,0xf300e541341a,0xfb00ec41341b,0x10800f742341c,0x10f00fe42341d,0x117010442341e,0x123010f43341f,0x12a0115433420,0x136011f443421,0x13d0125443422,0x145012c443523,0x1490130453523,0x14f0134453424,0x1500136453524,0x15b013f463525,0x1630144463526,0x1660148473526,0x16d014d473527,0x1740153473528,0x1780156483528,0x17f015b483529,0x18a016449352a,0x191016949352b,0x19b01714a352c,0x1a501794b352d,0x1ac017d4b352e,0x1af01804c352e,0x1b001824c362e,0x1b701874c362f,0x1c1018e4d3630,0x1c401914e3630,0x1cb01954e3631,0x1d5019c4f3632,0x1dc01a14f3633,0x1df01a3503633,0x1e901aa513634,0x1ef01ae513635,0x1f201b0523635,0x1fc01b6533636,0x1fe01b8543636,0x20501bc543637,0x20801be553637,0x20f01c2553638,0x21001c5553738,0x21301c7563738,0x21901ca563739,0x21c01cc573739,0x22501d158373a,0x22f01d759373b,0x23101d85a373b]
  | 24 => #[0x23a01dd5b373c,0x23c01df5c373c,0x24301e25c373d,0x24601e35d373d,0x24801e55e373d,0x25001eb5e383e,0x25201ed5f383e,0x25101e95f373e,0x25501ee60383e,0x25e01f261383f,0x26001f462383f,0x26201f563383f,0x26401f664383f,0x26601f865383f,0x26801fb65393f,0x26a01fd66393f,0x26401fa66393e,0x25d01f866393d,0x25f01f967393d,0x25901f767393c,0x25301f467393b,0x25001f366393b,0x24a01f066393a,0x24301ed663939,0x24501f0663a39,0x23d01ea663938,0x23e01ed663a38,0x23c01eb653a38,0x23501e8653a37,0x22f01e5653a36,0x22901e2653a35,0x22601e0643a35,0x22001dc643a34,0x21701d7633a33,0x21101d3633a32,0x20e01d1623a32,0x20801ce623a31,0x20101ca623a30,0x1ff01c8613a30,0x1f801c4613a2f,0x1f601c2603a2f,0x1ef01be603a2e,0x1e901ba603a2d,0x1e601b75f3a2d,0x1e001b35f3a2c,0x1d701ad5e3a2b,0x1ce01a65d3a2a,0x1c801a25d3a29,0x1c501a05c3b29,0x1bf019c5c3b28,0x1b801965c3a27,0x1b601955b3b27,0x1b001905b3b26,0x1ad018d5a3b26,0x1a601895a3b25,0x19d0181593b24,0x1940179583b23,0x18e0175583b22,0x184016d573b21,0x17a0165563b20,0x171015c553b1f,0x16b0158553b1e,0x161014f543b1d,0x1570146533b1c]
  | 25 => #[0x1510142533b1b,0x14d013e523b1b,0x1470139523b1a,0x13d0130513b19,0x137012b513b18,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x11101094e3b14,0x10d01044d3b14,0x10700ff4d3b13,0xfc00f44c3b12,0xf000ea4b3b11,0xe500df4a3b10,0xdf00da4a3b0f,0xd300ce493b0e,0xc600c2483b0d,0xc000bd483b0c,0xb300b0473b0b,0xad00ab473b0a,0xa0009e463b09,0x920090453c08,0x710070433c06,0x6b006b433c05,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x10000f403c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c02,0x3d3c03,0x3c3c03,0x3c3c04,0x3b3c05,0x3a3c06,0x3a3c07,0x393c08,0x393c09,0x383c0a,0x383c0b,0x373c0c,0x363c0d,0x30002363c0e,0xa0007353c0f,0x11000c353c10,0x170010343c11,0x1d0015343c12,0x1d0015333c12,0x230018333c13,0x28001c333c14,0x2d0020323c15,0x37002f323c16,0x3b0033313c17,0x54004b313c18,0x67005d313c19,0x58004e303c19,0x6b0060303c1a,0x7c0070303c1b,0x8b007e303c1c,0x8000732f3c1c]
  | 26 => #[0x8f00822f3c1d,0x9d008f2f3c1e,0xa100922e3c1f,0x21101c64b3b3b,0x20c01c44c3b3a,0x20801c14d3b39,0x20101bd4d3b38,0x1fc01bb4e3b37,0x1f501b74e3b36,0x1f801b94f3b36,0x1f101b44f3b35,0x1e901b04f3b34,0x1e501ae503b33,0x1de01a9503b32,0x1d701a5503b31,0x1d301a3513b30,0x1cc019e513b2f,0x1c50199513b2e,0x1bf0194513b2d,0x1b80190513b2c,0x1b1018b513b2b,0x1aa0186513b2a,0x1a30181513b29,0x19d017c513b28,0x1960177513b27,0x18f0172513b26,0x185016a503b25,0x189016d513b25,0x17f0164503b24,0x178015f503b23,0x177015e503a23,0x172015a503b22,0x16a0154503a21,0x160014b4f3a20,0x15a01464f3a1f,0x15301414f3a1e,0x14901374e3a1d,0x14201324e3a1c,0x13c012d4e3a1b,0x13601284e3a1a,0x13101234d3a1a,0x12b011e4d3a19,0x12501194d3a18,0x11a010f4c3a17,0x11401094c3a16,0x10d01044c3a15,0x10800ff4b3a15,0x10200fa4b3a14,0xf700ef4a3a13,0xf000e94a3a12,0xea00e44a3a11,0xde00d9493a10,0xd800d3493a0f,0xcc00c7483a0e,0xbf00bb473a0d,0xb900b6473a0c,0xac00a9463a0b,0xa500a346390a,0x970095453a09,0x820080443907,0x7c007b443906,0x6b006a433905,0x660065433904,0x580057423904]
  | 27 => #[0x520052423903,0x400040413903,0x3a003a413902,0x380038413901,0xf000f403901,0x403900,0x3f3900,0x3e3900,0x3e3901,0x3d3902,0x3c3903,0x3c3904,0x3b3904,0x3b3905,0x3a3906,0x3a3907,0x393907,0x393908,0x383908,0x383909,0x37390a,0x37380a,0x36390b,0x36390c,0x35380d,0x34380e,0x34380f,0x33380f,0x333810,0x323811,0x30002313812,0x90006303813,0xe000a303814,0x13000d2f3815,0x1800112e3816,0x1d00142e3817,0x1d00142d3817,0x2100172c3818,0x25001a2c3819,0x29001c2b381a,0x2d001f2a381b,0x3100222a381c,0x31002229381c,0x2a001d29371c,0x34002429381d,0x38002628381e,0x35002527371f,0x520043273720,0x3d002f263720,0x5a004a263721,0x470038253721,0x620050253722,0x770064253723,0x690057243723,0x7d006a243724,0x71005d233724,0x84006f233725,0x780063223725,0x8b0075223726,0x91007a213727,0xa20089213728,0x980080203728,0xa8008f203729,0xaf00941f372a]
  | 28 => #[0xbe00a11f372b,0xb500991e372b,0xc400a61e372c,0xb9009c1d362c,0xc800a81d362d,0xce00ad1c362e,0xdc00b91c362f,0xd400b21b362f,0xe200be1b3630,0xdb00b71a3630,0xe800c31a3631,0xe100bc193631,0xee00c8193632,0xfb00d2193633,0xf500cc183633,0x10100d7183634,0xfb00d1173634,0x10800dc173635,0x10e00e0163636,0x10c00dd163536,0x11800e7163537,0x11200e2153537,0x11e00ec153538,0x12a00f5153539,0x13500ff15353a,0x13b010314353b,0x147010c14353c,0x144010914343c,0x14c011015353c,0x154011515343d,0x15f011e15343e,0x163012216343e,0x16e012a16343f,0x170012a17333f,0x172012d17343f,0x174012e18333f,0x179013219333f,0x17d01361a333f,0x181013a1b333f,0x183013a1c323f,0x185013d1c333f,0x17901331c323e,0x17d01371d323e,0x181013b1e323e,0x186013e1f323e,0x17c01371f323d,0x180013b20323d,0x184013f21323d,0x17b013821323c,0x17f013c22323c,0x181013d23313c,0x178013623313b,0x17c013a24313b,0x180013d25313b,0x177013725313a,0x17b013b26313a,0x1720134263139,0x1760138273139,0x1710135283138,0x16c0132293137,0x16a0130293037,0x17101362a3137,0x166012d2a3036,0x16a01312b3036]
  | 29 => #[0x166012e2c3035,0x15d01282c3034,0x161012c2d3034,0x15d012a2e3033,0x15801272f3032,0x15001212f3031,0x1540125303031,0x1500123313030,0x146011a312f2f,0x14a011e322f2f,0x147011c332f2e,0x13e0115332f2d,0x143011a342f2d,0x13a0113342f2c,0x1370111352f2b,0x133010f362f2a,0x12b0109362f29,0x130010d372f29,0x1280107372f28,0x1260105372e28,0x1230103382e27,0x11b00fd382e26,0x11800fb392e25,0x10f00f4392e24,0x11500fa3a2e24,0x10d00f33a2e23,0x10400ec3a2e22,0x10200eb3b2e21,0xfa00e43b2e20,0x10000ea3c2e20,0xf800e33c2e1f,0xf600e13c2d1f,0xee00db3c2d1e,0xec00da3d2d1d,0xe400d33d2d1c,0xdc00cc3d2d1b,0xdb00cc3e2d1a,0xd300c53e2d19,0xcb00be3e2d18,0xc200b63e2d17,0xca00be3f2d17,0xc200b73f2d16,0xba00af3f2d15,0xb900af3f2c15,0xb100a73f2c14,0xa900a03f2c13,0xa000983f2c12,0xa900a1402c12,0xa1009a402c11,0x990093402c10,0x91008b402c0f,0x890084402c0e,0x81007c402c0d,0x780075402c0c,0x70006d402c0b,0x670065402c0a,0x670064402b0a,0x5e005c402b09,0x550053402b08,0x4c004b402b07,0x430042402b06,0x3a0039402b05,0x30002f402b04,0x250025402b03]
  | 30 => #[0x1b001a402b02,0xf000f402b01,0x402b00,0x3f2b00,0x3f2a00,0x3f2a01,0x3f2a02,0x3e2a03,0x3e2a04,0x3d2a05,0x3d2a06,0x3d2a07,0x3d2907,0x3c2a08,0x3c2a09,0x3c290a,0x3b290b,0x3b290c,0x3a290d,0x1a00153a290e,0x39290f,0x30002a392910,0x2a0024382911,0x42003a382912,0x400038382812,0x3d0035372813,0x500047372814,0x3b0033362814,0x500046362815,0x4f0045352816,0x600055352817,0x610055342818,0x700063342819,0x620055332819,0x70006133271a,0x72006333281a,0x73006432281b,0x80006f32271c,0x73006331271c,0x82007031271d,0x84007130271e,0x91007d30271f,0x8700732f271f,0x8a00752e2720,0x9700812e2721,0x9a00832d2722,0x9e00852c2723,0x9b00822c2623,0x9f00842b2624,0xab008f2b2625,0xa200872a2625,0xaf00922a2626,0xb30094292627,0xaa008c282627,0xb70097282628,0xbb0099272629,0xbc009926252a,0xc1009b25252b,0xc5009e24252c,0xc900a123252d,0xce00a422252e,0xd300a721252f,0xd000a321242f,0xd700aa202530]
  | 31 => #[0xe300b4202531,0xd900a91f2431,0xde00ac1e2432,0xe300af1d2433,0xe800b31c2434,0xe100ac1b2434,0xed00b61b2435,0xe600b01a2435,0xf200b91a2436,0xef00b51a2336,0xe800af192336,0xf400b8192337,0xed00b2182337,0xf900bb182338,0xf300b5172338,0xfe00be172339,0xf800b8162339,0xfe00bc15233a,0xfa00b715223a,0xf300b114223a,0xff00ba14223b,0x10500bd13223c,0xf400ad11213c,0x10000b611213d,0xf900b110213d,0x10500b910213e,0x10100b410203e,0x10d00bc10203f,0x10800b7101f3f,0x10300b1101e3f,0xf700a9101e3e,0xeb00a0101e3d,0xe6009a101d3d,0xed00a0111d3d,0xe00097111d3c,0xe7009d121d3c,0xdb0094121d3b,0xd5008e121c3b,0xdc0094131c3b,0xd0008b131c3a,0xca0087141c39,0xbd007d141c38,0xc50084151c38,0xb10074151b37,0xac0070161b36,0x9c0064161b35,0xa6006d171b35,0x970061171b34,0xa10069181b34,0x91005d181b33,0x8a0056181a33,0x840053191a32,0x720044191a31,0x7e004f1a1a31,0x6b003f1a1a30,0x79004b1b1a30,0x64003b1b1a2f,0x5e00361c1a2e,0x55002e1c192e,0x4e00291d192d,0x4600241e192c,0x5900341f192c,0x3e001f1f192b,0x36001920192a]
  | 32 => #[0x201929,0x2d0013211929,0x211928,0x221828,0x221827,0x231827,0x231826,0x241826,0x241825,0x251825,0x251824,0x261824,0x261823,0x271822,0x281721,0x291720,0x29171f,0x2a171f,0x2a171e,0x2b171e,0x2b171d,0x2c161c,0x2c171c,0x2d171b,0x2d161a,0x2e161a,0x2e1619,0x2f1619,0x2f1618,0x301617,0x311616,0x311615,0x321515,0x321514,0x331514,0x331513,0x341512,0x351511,0x351510,0x36150f,0x37150e,0x37150d,0x37140d,0x38140c,0x39140b,0x39140a,0x3a1409,0x3a1408,0x3b1408,0x3b1407,0x3c1406,0x3c1405,0x3c1305,0x3d1304,0x3d1303,0x3e1302,0x3e1301,0x3f1301,0x3f1300,0x3f1200,0x401300,0xd000d401201,0x380038411202,0x3c003c411203]
  | 33 => #[0x410040411204,0x470045411205,0x5c005a421206,0x61005e421107,0x670063421108,0x780072431109,0x7d007643110a,0x82007b43110b,0x87007f43110c,0x8d008343110d,0x92008743110e,0xa0009344110f,0x9f009144100f,0xa50095441010,0xaa0098441011,0xaf009c441012,0xb5009f441013,0xba00a2441014,0xb9009f440f14,0xc000a5441015,0xc500a8441016,0xc400a5440f16,0xc900a7440f17,0xce00aa440f18,0xd400ac440f19,0xd900ae440f1a,0xdf00b1440f1b,0xe200ac440e1c,0xe700ae440e1d,0xed00af440e1e,0xf200b1440e1f,0xf700b2440e20,0xf800b0430e21,0xfd00b2430e22,0x10300b3430e23,0xff00aa430d23,0x10500ab430d24,0x10000a9420d24,0x10500a9420d25,0x10b00aa420d26,0x11000ab420d27,0x10c00a1420c27,0x11100aa410d28,0x11600ab410d29,0x11200a0410c29,0x113009f400c2a,0x11800a0400c2b,0x119009f3f0c2c,0x11e00a03f0c2d,0x11900943f0b2d,0x11900943e0b2e,0x11f00943e0b2f,0x11f00933d0b30,0x12000933c0b31,0x12500933c0b32,0x12000923b0b32,0x11f00873b0a33,0x12000863a0a34,0x1200086390a35,0x11b0084380a35,0x1190079380936,0x1210085380a36,0x1220084370a37,0x11a0078370937]
  | 34 => #[0x11a0078360938,0x1150076350938,0x11b0077350939,0x1160076340939,0x112006a34083a,0x10d006933083a,0x108006732083a,0x10d006832083b,0x108006731083b,0x102005b31073c,0x109006630083c,0xf800582f073c,0xfe00592f073d,0xf800572e073d,0xf300562d073d,0xf300552c073e,0xe500482c063e,0xdf00462b063e,0xd900442a063e,0xd9004429063f,0xd3004128063f,0xc1003428053f,0xba003227053f,0xb3002f26053f,0xab002d25053f,0x92001f25043f,0x89001c24043f,0x7f001923043f,0x74001622043f,0x5d000f21043e,0x12000021033e,0x20033e,0x20033d,0x1f023d,0x1f033d,0x1e023c,0x1e023b,0x1e013b,0x1d013b,0x1d013a,0x1d0139,0x1d0039,0x1d0138,0x1d0038,0x1d0037,0x1d0036,0x1d0035,0x1d0034,0x1d0033,0x1d0032,0x1e0031,0x1e0030,0x1e002f,0x1e002e,0x1f002e,0x1f002d,0x1f002c,0x20002c,0x20002b,0x20002a,0x21002a,0x210029,0x210028,0x220028]
  | 35 => #[0x220027,0x220026,0x230026,0x230025,0x240024,0x240023,0x250023,0x250022,0x260021,0x260020,0x270020,0x27001f,0x28001f,0x28001e,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2c0019,0x37010a,0x380109,0x380108,0x390107,0x3a0107,0x3a0106,0x3a0105,0x3b0105,0x3c0104,0x3c0103,0x3c0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x380038410201,0x380038410302,0x4f004f420303,0x4f004f420203,0x4f004f420304,0x610061430305,0x700070440305,0x700070440306,0x7d007d450307,0x7e007d450308,0x8a0089460309,0x8c0089460409,0x97009447040a,0x9a009447040b,0xa2009e48040b,0xa4009e48040c,0xae00a849040d,0xb100a849040e,0xb800b14a040e,0xbb00b14a040f,0xc400b94b0410,0xc600b94b0411,0xcf00c24c0511,0xd200c24c0512,0xd500c24c0513,0xdb00ca4d0513,0xde00ca4d0514,0xe600d14e0515]
  | 36 => #[0xee00d94f0516,0xf100d94f0616,0xf400d94f0617,0xfc00e0500618,0xff00e0500619,0x10700e751061a,0x10a00e751061b,0x10f00ed52061b,0x11200ed52061c,0x11500ed52061d,0x11c00f453061e,0x12000f453071e,0x12300f453071f,0x12800fa54071f,0x12b00fa540720,0x1320100550721,0x1350100550722,0x1380100550723,0x1400106560823,0x1440106560824,0x13f0106560724,0x1470106560825,0x14e010c570826,0x151010c570827,0x154010c570828,0x1580112580828,0x15b0112580829,0x1600112580929,0x163011258092a,0x167011258092b,0x16a011859092b,0x16d011859092c,0x171011859092d,0x17a0118590a2e,0x177011859092f,0x17d0118590a2f,0x183011d5a0a30,0x187011d5a0a31,0x18a011d5a0a32,0x190011d5a0b32,0x194011d5a0b33,0x197011d5a0b34,0x19b011d5a0b35,0x19e011d5a0b36,0x19b0118590b36,0x1a1011d5a0b37,0x1a50118590c37,0x1a90118590c38,0x1ac0118590c39,0x1b60118590d3a,0x1b40112580d3a,0x1ad0112580c3a,0x1b70112580d3b,0x1b5010c570d3b,0x1b9010c570d3c,0x1bf010c570e3c,0x1c00106560e3d,0x1be0100550e3d,0x1c20100550e3e,0x1bf00fa540e3e,0x1c500fa540f3e,0x1c300f4530f3e,0x1c400ed520f3f,0x1c200e7510f3f]
  | 37 => #[0x1c700e751103f,0x1c500e050103f,0x1bf00e0500f3f,0x1c200d94f103f,0x1bf00d34e103f,0x1bd00d34d103f,0x1c200df4d113f,0x1bf00df4c113f,0x1bd00de4b113f,0x1b800de4b113e,0x1b500de4a113e,0x1b200de49113e,0x1b700e949123e,0x1b400e948123e,0x1ac00e947123d,0x1a900e846123d,0x1ae00f346133d,0x1a600f245133c,0x1a100e845123c,0x1a300f244133c,0x19a00f143133b,0x19700f042133b,0x19100ef42133a,0x19500f942143a,0x19200f841143a,0x18c00f7411439,0x18900f6401439,0x17f00f43f1438,0x17500f13e1437,0x17300f83e1536,0x16f00f63d1536,0x16900f43d1535,0x16500f23c1535,0x15e00f03c1534,0x15a00ee3b1534,0x15400ec3b1533,0x14d00ea3b1532,0x14c00ee3a1632,0x14500eb3a1631,0x13f00e83a1630,0x13a00e5391630,0x13300e239162f,0x12c00df39162e,0x12a00e038172e,0x12300dd38172d,0x12000d838162d,0x11c00d938172c,0x11700d537172c,0x10f00d137172b,0x10800cc37172a,0x10000c8371729,0x10300cc371829,0xf500c2361828,0xee00bd361827,0xe600b8361826,0xdd00b2361825,0xd500ac361824,0xcd00a6361823,0xc400a0361822,0xc700a3361922,0xbe009d361921,0xb60095351921,0xb50096361920,0xac008f36191f]
  | 38 => #[0x99007e35191e,0xa2008736191e,0x98007f36191d,0x8e007636191c,0x83006d36191b,0x850070361a1b,0x7a0066361a1a,0x6e005c361a19,0x600050361a18,0x510042361a17,0x3f0032361a16,0x540045371a16,0x430036371a15,0x2d0022371a14,0x371a13,0x70002371b13,0x371b12,0x1a0012381b12,0x381b11,0x381b10,0x381b0f,0x391b0e,0x391b0d,0x391b0c,0x391b0b,0x3a1c0b,0x3a1c0a,0x3b1c09,0x3b1c08,0x3b1c07,0x3c1c06,0x3c1c05,0x3d1c04,0x3d1c03,0x3d1d03,0x3e1d02,0x3e1d01,0x380038411801,0x50004f421803,0x7c0079441907,0x8f008b451909,0x9c009846190a,0xae00a747190c,0xbf00b648190e,0xbf00b7481a0e,0xcb00c1491a0f,0xd600cb4a1a10,0xdb00ce4a1a11,0xe600d84b1a12,0xf000e04c1a13,0xf500e44c1a14,0xff00ec4d1a15,0x10400ef4d1a16,0x10a00f54e1b16,0x10f00f94e1b17,0x11901004f1b18,0x1220107501b19,0x12c010e511b1a,0x1310111511b1b,0x13a0117521b1c,0x143011d531b1d,0x14d0125541c1e,0x1520128541c1f,0x15b012d551c20]
  | 39 => #[0x1640132561c21,0x16d0136571c22,0x1720138571c23,0x17a013c581c24,0x17c0140581d24,0x1840144591d25,0x18d01485a1d26,0x195014b5b1d27,0x19a014c5b1d28,0x1a2014e5c1d29,0x1ab01515d1d2a,0x1b001515d1d2b,0x1ca015c601e2e,0x1d2015d611e2f,0x1da015e621e30,0x1dc0166621f30,0x1f10167641f33,0x1f80168651f34,0x230017969213c,0x233018169223c,0x24001816a223e,0x24201896a233e,0x24701896a233f,0x245018969233f,0x246019168243f,0x243019167243f,0x246019867253f,0x23e019766253e,0x23c019765253e,0x239019764253e,0x234019664253d,0x231019663253d,0x234019c63263d,0x22c019b62263c,0x229019b61263c,0x223019a61263b,0x221019960263b,0x21b019860263a,0x21b019d5f273a,0x212019b5e2739,0x21001995d2739,0x20a01985d2738,0x20801975c2738,0x20201955c2737,0x1ff01945b2737,0x1f801955a2836,0x1f0018f5a2735,0x1ef0192592835,0x1ed0190582835,0x1e7018e582834,0x1de018a572833,0x1d50185562832,0x1cc0181552831,0x1c4017f542930,0x1bb017a53292f,0x1b2017452292e,0x1ac017152292d,0x1a9016e51292d,0x1a2016b51292c,0x19f016850292c,0x199016450292b,0x19101604f2a2a,0x18601574e2929,0x18701594e2a29]
  | 40 => #[0x18101554e2a28,0x17d01524d2a28,0x177014e4d2a27,0x16d01474c2a26,0x163013f4b2a25,0x15c013a4b2a24,0x15201324a2a23,0x14d012f4a2b22,0x149012b492b22,0x1420127492b21,0x13c0122492b20,0x137011e482b20,0x1310119482b1f,0x126010f472b1e,0x11f010a472b1d,0x1140100462b1c,0x10d00fb462b1b,0x10700f6462b1a,0x10100f1452b1a,0xfb00eb452b19,0xfb00ec452c19,0xef00e1442c18,0xe800db442c17,0xe100d5442c16,0xd400ca432c15,0xcd00c3432c14,0xc600bd432c13,0xb800b0422c12,0xb100aa422c11,0xaa00a3422c10,0xa2009c422c0f,0x9a0094412c0f,0x93008e412d0e,0x8b0087412d0d,0x83007f412d0c,0x680065402d0a,0x5f005d402d09,0x560054402d08,0x4d004b402d07,0x71006e402f0b,0x7a0076402f0c,0x82007e402f0d,0x8b0086402f0e,0x93008d402f0f,0x9b0095402f10,0xac00a5413011,0xb300ac413012,0xbb00b3413013,0xc300ba413014,0xd100c7423015,0xd800cd423016,0xe000d4423017,0xe700da423018,0xed00e0433018,0xf400e6433019,0xfb00ec43301a,0x10700f744301b,0x10f00fe44311c,0x116010344301d,0x11b010845311d,0x122010e45311e,0x129011445311f,0x12e011846311f,0x134011e463120]
  | 41 => #[0x13b0123463121,0x146012d473122,0x14d0132473123,0x1510136483123,0x158013b483124,0x1630144493125,0x16a0149493126,0x16b014a493226,0x17501534a3227,0x17c01584a3228,0x17f015b4b3228,0x18601604b3229,0x19001684c322a,0x197016c4c322b,0x19a016f4d322b,0x1a101744d322c,0x1a401774e322c,0x1ab017b4e322d,0x1b501824f322e,0x1c0018c50332f,0x1c70190503330,0x1c80190513230,0x1ca0192513330,0x1d30199523331,0x1da019d523332,0x1dd019f533332,0x1e301a3533333,0x1e601a5543333,0x1ed01a9543334,0x1ef01ab553334,0x1f601af553335,0x1f901b1563335,0x1ff01b5563336,0x20201b7573336,0x20d01bf583437,0x21401c1593338,0x21601c4593438,0x21f01c95a3439,0x22201cb5b3439,0x22801ce5b343a,0x22b01d05c343a,0x23101d25c343b,0x23401d45d343b,0x23601d65e343b,0x23c01d85e343c,0x23f01da5f343c,0x24001dd5f353c,0x24901e160353d,0x24801de60343d,0x24c01e361353d,0x25401e662353e,0x25701e863353e,0x25f01eb64353f,0x26101ec65353f,0x26801f367363f,0x26a01f468363f,0x26301f268363e,0x26501f668373e,0x25f01f468373d,0x25801f268373c,0x25201ef68373b,0x24c01ed68373a,0x24901eb67373a,0x24301e9673739]
  | 42 => #[0x23d01e6673738,0x23e01e9673838,0x23401e2663737,0x23501e5663837,0x22f01e2663836,0x21701d4643833,0x1a20183593925,0x198017c583924,0x189016f573922,0x17f0167563921,0x175015f553920,0x166015254391e,0x15c014a53391d,0x14c013c52391b,0x1420134513a1a,0x138012b503a19,0x12e01214f3a18,0x11d01134e3a16,0x10100f94c3a13,0xf600ef4b3a12,0x880086443a08,0x3b3b06,0x3a3b08,0x393b0a,0x383b0c,0x373b0d,0x373b0e,0x40003363b0f,0xb0007363b10,0x11000c353b11,0x170010353b12,0x1c0014343b13,0x2f0028343b14,0x490042343b15,0x31002a333b15,0x4c0044333b16,0x600057333b17,0x710067333b18,0x740069323b19,0x830078323b1a,0x910085323b1b,0x940087313b1c,0xa20094313b1d,0xae009f313b1e,0xba00aa313b1f,0xc700b6313c20,0xcb00b9303c21,0xc900b7303b21,0xd400c1303b22,0xd600c3303c22,0xe100cd303c23,0xea00d5303b24,0xeb00d6303c24,0xf600df303c25,0x10000e8303c26,0x10a00f1303c27,0x11400f9303c28,0x11d0102303c29,0x127010a303c2a,0x1300112303c2b,0x13a011a303c2c,0x1430121303c2d,0x1480126313c2d,0x151012d313c2e]
  | 43 => #[0x15a0134313c2f,0x163013c313c30,0x16c0143313c31,0x1700147323c31,0x179014e323c32,0x1820154323c33,0x18e015f333c34,0x1970165333c35,0x19b0169343c35,0x1a3016f343c36,0x1af0178353c37,0x1b8017e353c38,0x1bb0182363c38,0x1c40187363c39,0x1c7018b373c39,0x1cf0190373c3a,0x1d30193383c3a,0x1db0199383c3b,0x1de019c393c3b,0x1ea01a43a3c3c,0x1ed01a73b3c3c,0x1f501ac3b3c3d,0x1f801ae3c3c3d,0x1fb01b13d3c3d,0x20301b63d3c3e,0x20601b93e3c3e,0x20901bb3f3c3e,0x20c01be403c3e,0x22101cd453c3f,0x22401cf463c3f,0x22601d1473c3f,0x22901d3483c3f,0x22b01d5493c3f,0x22401d1493c3e,0x22601d34a3c3e,0x22901d54b3c3e,0x22401d34c3c3d,0x22601d54d3c3d,0x21f01d14d3c3c,0x22201d34e3c3c,0x21d01d14f3c3b,0x21801cf503c3a,0x21401cd513c39,0x20d01c8513c38,0x20f01cb523c38,0x20801c6523c37,0x20101c2523c36,0x1fd01c0533c35,0x1f601bc533c34,0x1ef01b7533c33,0x1eb01b5543c32,0x1e401b1543c31,0x1dd01ac543c30,0x1d601a8543c2f,0x1cf01a3543c2e,0x1c9019e543c2d,0x1c2019a543c2c,0x1bb0195543c2b,0x1b50190543c2a,0x1ab0188533c29,0x1ae018b543c29,0x1a40183533c28,0x19e017e533c27,0x1970179533c26]
  | 44 => #[0x1900174533c25,0x187016c523c24,0x1800167523c23,0x17a0162523c22,0x16f0159513c21,0x1690154513c20,0x163014f513c1f,0x1580145503b1e,0x1580146503c1e,0x1520141503c1d,0x14b013b503b1c,0x14101334f3c1b,0x13b012d4f3c1a,0x13a012d4f3b1a,0x13001234e3b19,0x12a011e4e3b18,0x11f01144d3b17,0x119010f4d3b16,0x11301094d3b15,0x10800ff4c3b14,0xfc00f54b3b13,0xf600ef4b3b12,0x8c008a453b07,0xed00c81a3831,0x10c00e2193834,0x11200e7183835,0x11e00f1183836,0x12a00fa183837,0x12400f5173837,0x13000ff173838,0x13b0108173839,0x146011117383a,0x144010e17373a,0x151011917383b,0x14f011617373b,0x15a011f17373c,0x165012717373d,0x169012b18373d,0x174013318373e,0x178013719373e,0x182013e19373f,0x18601421a373f,0x190014a1d363f,0x194014e1e363f,0x19801511f363f,0x19c015520363f,0x197015221363e,0x195014f21353e,0x198015222353e,0x19c015623353e,0x193014f23353d,0x197015324353d,0x19b015625353d,0x192015025353c,0x196015326353c,0x19a015727353c,0x191015027353b,0x195015428353b,0x193015128343b,0x198015729353b,0x190015129353a,0x19201522a343a,0x18d014f2b3439,0x19101532c3439]
  | 45 => #[0x188014c2c3438,0x18c01502d3438,0x183014a2d3437,0x187014d2e3437,0x182014b2f3436,0x187014e303436,0x17e0148303435,0x1780143313334,0x17a0146313434,0x17e0149323434,0x1730141323333,0x1780145333333,0x16f013e333332,0x1670138333331,0x16b013c343331,0x167013a353330,0x15f013435332f,0x163013836332f,0x15b013136332e,0x15f013537332e,0x157012f37332d,0x153012d38332c,0x152012b38322c,0x14b012738332b,0x150012b39332b,0x146012339322a,0x14301213a3229,0x13b011b3a3228,0x13f011f3b3228,0x13701193b3227,0x12f01123b3226,0x13401173c3226,0x12c01113c3225,0x124010a3c3224,0x12a010f3d3224,0x12201093d3223,0x11a01023d3222,0x11701013e3221,0x11600ff3e3121,0x10e00f93e3120,0x10700f23e311f,0x10c00f83f311f,0x10400f13f311e,0xfd00eb3f311d,0xf500e43f311c,0xfb00ea40311c,0xf300e440311b,0xec00dd40311a,0xe400d6403119,0xdc00cf403118,0xd400c9403117,0xda00cf413117,0xd300c8413116,0xca00c0413015,0xa4009e413010,0x9c009741300f,0x94008f41300e,0x8c008841300d,0x85008141300c,0x7d007941300b,0x75007241300a,0x740072412f0a,0x6c006a412f09,0x650063412f08]
  | 46 => #[0x5d005b412f07,0x550054412f06,0x4e004d412f05,0x3e2e02,0x3d2e04,0x3c2e07,0x3b2e09,0x3b2e0a,0x3b2d0a,0x3a2d0b,0x3a2d0c,0x392d0d,0x392d0e,0x382d0f,0x372d10,0x372d11,0x2f0029372d12,0x362d12,0x2d0026362d13,0x2b0024352d14,0x43003a352c15,0x28001f342c15,0x44003a342c16,0x45003a332c17,0x46003b322c18,0x5b004e322c19,0x48003c312c19,0x5d0050312c1a,0x600052302c1b,0x710062302c1c,0x6300542f2c1c,0x7400642f2c1d,0x7700662e2c1e,0x7800662d2b1f,0x7c00692c2b20,0x8b00772c2b21,0x8f00792b2b22,0x93007c2a2b23,0x97007f292b24,0xa5008c292b25,0x9c0082282b25,0xa00086272b26,0xae0092272b27,0xa50089262b27,0xb00092262a28,0xa7008a252a28,0xb50096252a29,0xac008d242a29,0xb90099242a2a,0xb10091232a2a,0xbe009c232a2b,0xb60094222a2b,0xc300a0222a2c,0xbb0098212a2c,0xc800a3212a2d,0xc0009c202a2d,0xcb00a420292e,0xc600a01f2a2e,0xd300ab1f2a2f,0xd000a71f292f,0xc800a01e292f,0xd500ab1e2930,0xda00af1d2931,0xd300a81c2931]
  | 47 => #[0xe000b21c2932,0xd900ac1b2932,0xe500b61b2933,0xde00af1a2933,0xeb00ba1a2934,0xe400b3192934,0xe100b0192834,0xe700b3182835,0xf300bd182836,0xec00b7172836,0xf900c1172837,0xf200bb162837,0xf800bf152838,0xfa00bf142739,0xfe00c3142839,0x10000c213273a,0x10600c612273b,0xb50082192033,0xaf007e1a2032,0xa500761b1f31,0xa000721c1f30,0x9a006e1d1f2f,0x8a00611d1f2e,0x95006b1e1f2e,0x85005d1e1f2d,0x9000671f1f2d,0x7f00591f1f2c,0x86005f201e2c,0x81005b211e2b,0x6f004c211e2a,0x690048221e29,0x770055231e29,0x640045231e28,0x5f0041241e27,0x6e004e251e27,0x59003d251e26,0x540037251d26,0x4e0033261d25,0x600043271d25,0x490030271d24,0x44002c281d23,0x400029291d22,0x170008291d21,0x3b00262a1d21,0x3700232b1d20,0x2b1d1f,0x2b1c1f,0x2c1c1e,0x2800172d1c1e,0x2d1c1d,0x2d1c1c,0x2e1c1c,0x2e1c1b,0x2f1c1a,0x301c19,0x311c18,0x311b17,0x321b17,0x321b16,0x331b15,0x341b14,0x341b13,0x351b12,0x361b11]
  | 48 => #[0x361b10,0x361a10,0x371a0f,0x381a0d,0x391a0c,0x3a1a0a,0x3b1a09,0x3b1a08,0x3c1907,0x3d1905,0x3e1903,0x180018401802,0x4f004d411806,0x560053411707,0x6f006b421709,0x75007142170a,0x7c007642170b,0x82007b42170c,0x81007a42160c,0x88008142170d,0x8f008642170e,0x94008a42160f,0x9a008f421610,0xa9009c431611,0xaf00a0431612,0xb500a5431613,0xbb00a9431614,0xba00a8431514,0xc000ac431515,0xc600b0431516,0xc500ae421517,0xcc00b2421518,0xd200b7421519,0xd800bb42151a,0xde00bf42151b,0xe300bf42141c,0xe900c342141d,0xe900c241141e,0xf000c541141f,0xf600c9411420,0xfc00cc411421,0xf700c7401421,0xfd00cb401422,0x10300ce401423,0x10100c9401323,0x10700cc401324,0x10200c83f1324,0x10800cb3f1325,0x10e00cd3f1326,0x10f00cc3e1327,0x10c00c63e1227,0x11500cf3e1328,0x11c00d23e1329,0x11300c83d1229,0x11a00ca3d122a,0x11b00c93c122b,0x11c00c83b122c,0x12200ca3b122d,0x11f00c33b112d,0x12000c23a112e,0x12700c43a112f,0x12100c139112f,0x12800c4391130,0x12900c3381131]
  | 49 => #[0x13000c5381132,0x12b00c2371132,0x12d00bc371033,0x12800b9361033,0x12f00bb361034,0x12a00b8351034,0x13000ba351035,0x12c00b8341035,0x12d00b1340f36,0x12d00b7331036,0x13400b9331037,0x12a00ae320f37,0x12c00ad310f38,0x12700aa300f38,0x12e00ac300f39,0x12900aa2f0f39,0x12900a32f0e3a,0x12400a02e0e3a,0x12600a02d0e3b,0x121009d2c0e3b,0x128009f2c0e3c,0x123009c2b0e3c,0x11e009a2a0e3c,0x11700902a0d3c,0x1190090290d3d,0x114008d280d3d,0x11b008f280d3e,0x116008c270d3e,0x10d0082270c3e,0x110008a260d3e,0x1080080260c3e,0x102007d250c3e,0x10a007f250c3f,0x104007c240c3f,0xff0079230c3f,0xf5006f230b3f,0xef006c220b3f,0xe90068210b3f,0xe30065200b3f,0xdc00611f0b3f,0xd000561f0a3f,0xc900521e0a3f,0xc2004e1d0a3f,0xb8004a1d0a3e,0xaa003e1d093e,0xa1003a1c093e,0x9600351c093d,0x8c002f1b093d,0x7800231b083d,0x6a001c1b083c,0x5b00161a083c,0x47000e1a083b,0x600001a073b,0x1a073a,0x1a0739,0x1a0738,0x1a0638,0x1a0637,0x1a0636,0x1a0635,0x1a0634,0x1b0634,0x1b0533,0x1b0532]
  | 50 => #[0x1b0531,0x1c0531,0x1c0530,0x1c0430,0x1c042f,0x1d042e,0x1d042d,0x1e042d,0x1e042c,0x1e042b,0x1f042b,0x1f032a,0x200329,0x200328,0x210327,0x220226,0x230224,0x9e009e48000d,0xa800a849000f,0xb100b14a0010,0xca00ca4d0015,0xd100d14e0016,0xd100d14e0017,0xd900d94f0018,0xd900d94f0019,0xe000e050001a,0xe000e050001b,0xe700e751001c,0xe700e751001d,0xed00ed52001e,0xed00ed52011f,0xf400f4530020,0xf400f4530120,0xf400f4530121,0xf400f4530122,0xfa00fa540122,0xfa00fa540123,0xfa00fa540124,0x1000100550225,0x1000100550226,0x1000100550227,0x1000100550228,0x1060106560228,0x1060106560229,0x11e010656032a,0x106010656022b,0x11f010656032b,0x120010656032c,0x121010c57032c,0x122010c57032d,0x122010c57032e,0x123010c57032f,0x13d010c57042f,0x13e010c570430,0x13f010c570431,0x140010c570432,0x142010c570433,0x143010c570434,0x156010c570534,0x1550106560535,0x1570106560536,0x1590106560537,0x1680106560637,0x16a0106560638]
  | 51 => #[0x1680100550638,0x16a0100550639,0x16a00fa54063a,0x17700fa54073a,0x17a00fa54073b,0x17700f453073b,0x17a00f453073c,0x17700ed52073c,0x18600ed52083d,0x17800e751073d,0x18300e751083d,0x18400e050083e,0x18100d94f083e,0x18c00d94f093e,0x18900d14e093e,0x18c00d14e093f,0x18a00ca4d093f,0x18700c24c093f,0x19100c24c0a3f,0x18500b94b093f,0x18e00b94b0a3f,0x18b00b14a0a3f,0x18900a8490a3f,0x186009e480a3f,0x18e009e480b3f,0x18b0097470b3f,0x1890097460b3f,0x1840097460b3e,0x1810097450b3e,0x17e0097440b3e,0x18600a4440c3e,0x18300a4430c3e,0x17b00a4420c3d,0x17800a3410c3d,0x17b00af400d3d,0x17700af400d3c,0x17000a3400c3c,0x17300af3f0d3c,0x16a00ae3e0d3b,0x16600ae3d0d3b,0x16100ad3d0d3a,0x16700b83d0e3a,0x16300b83c0e3a,0x15d00b73c0e39,0x15900b63b0e39,0x15300b63b0e38,0x14f00b43a0e38,0x14900b43a0e37,0x14500b2390e37,0x14400bb390f36,0x13a00b8380f35,0x13500b6370f35,0x12f00b5370f34,0x11d00af360f32,0x12200b7361032,0x11b00b5361031,0x10f00af351030,0x10800ad35102f,0x10500b135112e,0xff00ad34112e,0xf800a934112d,0xf100a634112c,0xe900a234112b,0xe3009d33112b]
  | 52 => #[0xdb009933112a,0xd30094331129,0xd7009a331229,0xce0095331228,0xc60090331227,0xbd008a331226,0xb40084331225,0xab007e331224,0xaf0083331324,0xa6007c331323,0x980070331222,0x9c0075331322,0x92006d331321,0x870065331320,0x7b005c33131f,0x6f005233131e,0x66004c33141d,0x57003f33141c,0x59004234141b,0x48003434141a,0x330022341419,0xb0003341418,0x19000d351417,0x351416,0x351516,0x351515,0x351514,0x361513,0x361512,0x361511,0x371510,0x37150f,0x38160e,0x38160d,0x38160c,0x39160a,0x3a1609,0x3a1608,0x3a1708,0x3b1606,0x3b1706,0x3c1704,0x3d1702,0x3e1800,0x380038411d01,0x500050421e03,0x7d007b441e07,0x91008d451e09,0x9e009a461e0a,0xb100ab471f0c,0xc200bb481f0e,0xce00c5491f0f,0xd900cf4a1f10,0xde00d34a1f11,0xe900dd4b1f12,0xf400e74c2013,0xfa00eb4c2014,0x10400f44d2015,0x10e00fd4e2016,0x11301004e2017,0x11d01084f2018,0x1270110502019,0x131011851201a,0x136011b51201b]
  | 53 => #[0x137011d51211b,0x140012452211c,0x149012b53211d,0x153013254211e,0x158013554211f,0x161013b552120,0x16a0141562121,0x16f0144562122,0x174014a572222,0x179014c572223,0x1820152582224,0x18b0157592225,0x194015c5a2226,0x19c01615b2227,0x1a101635b2228,0x1aa01675c2229,0x1ab016b5c2329,0x1b4016f5d232a,0x1d2017b60232e,0x1dc018261242f,0x1e40185622430,0x1fa018a642433,0x2040192652534,0x23c019f69263c,0x23e01a669273c,0x24b01a76a273e,0x24e01ae6a283e,0x25101ad69283f,0x25101b368293f,0x24f01b367293f,0x24701b266293e,0x24901b8662a3e,0x24701b7652a3e,0x24401b6642a3e,0x23e01b5642a3d,0x23c01b4632a3d,0x23401b2622a3c,0x23601b8622b3c,0x23401b7612b3c,0x22d01b5612b3b,0x22b01b4602b3b,0x22501b3602b3a,0x22301b15f2b3a,0x21a01ae5e2b39,0x21801ad5d2b39,0x21101ab5d2b38,0x21101ae5c2c38,0x20a01ab5c2c37,0x20801aa5b2c37,0x1ff01a65a2c36,0x1f901a35a2c35,0x1f601a1592c35,0x1f4019f582c35,0x1ed019d582c34,0x1e40198572c33,0x1db0193562c32,0x1dd0196562d32,0x1d40191552d31,0x1ca018b542d30,0x1c10185532d2f,0x1b8017f522d2e,0x1b1017b522d2d,0x1ae0178512d2d,0x1a80175512d2c]
  | 54 => #[0x1a50172502d2c,0x19e016e502d2b,0x19f0170502e2b,0x19601694f2e2a,0x18c01624e2e29,0x185015e4e2e28,0x182015a4d2e28,0x17b01564d2e27,0x171014e4c2e26,0x16701464b2e25,0x16101414b2e24,0x15601394a2e23,0x15101354a2f22,0x14d0132492f22,0x146012d492f21,0x13f0127492f20,0x13b0123482f20,0x135011e482f1f,0x1290115472f1e,0x123010f472f1d,0x1170105462f1c,0x1100100462f1b,0x10a00fa462f1a,0x10500f5452f1a,0xfe00ef452f19,0xfe00f0453019,0xf200e5443018,0xeb00df443017,0xe400d9443016,0xd700cd433015,0xd000c7433014,0xc900c0433013,0xbb00b3423012,0xb300ac423011,0xac00a5423010,0xa4009f42300f,0x95009041310e,0x8d008941310d,0x69006740310a,0x60005e403109,0x570055403108,0x4e004d403107,0x6a006740330a,0x72006f40320b,0x73007040330b,0x7b007840330c,0x84008040330d,0x8d008840330e,0x95009040330f,0x9d0097403310,0xad00a7413311,0xb500ae413312,0xbd00b5413313,0xc500bc413314,0xd300c9423315,0xda00d0423316,0xe200d7423417,0xe900dd423318,0xef00e3433418,0xf700ea433419,0xfe00f043341a,0x10a00fb44341b,0x112010144341c,0x119010744341d]
  | 55 => #[0x11e010c45341d,0x125011245341e,0x12c011745341f,0x130011c46341f,0x1370121463420,0x13e0127463421,0x1490131473422,0x1510138473523,0x155013b483523,0x15b013f483424,0x15c0141483524,0x167014a493525,0x16e014f493526,0x17801584a3527,0x17f015d4a3528,0x18301604b3528,0x18901654b3529,0x194016d4c352a,0x19b01724c352b,0x19e01754d352b,0x1a5017a4d352c,0x1a8017d4e352c,0x1af01814e352d,0x1b901894f352e,0x1ba018b4f362e,0x1c4019250362f,0x1ca0196503630,0x1cd0199513630,0x1d701a0523631,0x1de01a4523632,0x1e101a6533632,0x1e701aa533633,0x1ea01ad543633,0x1f101b1543634,0x1f401b3553634,0x1fa01b7553635,0x1fd01b9563635,0x20401bd563636,0x20601bf573636,0x21001c4583637,0x21901ca593638,0x21a01cd593738,0x22401d25a3739,0x22601d45b3739,0x22d01d75b373a,0x22f01d95c373a,0x23601dc5c373b,0x23801de5d373b,0x23b01df5e373b,0x24101e25e373c,0x24401e45f373c,0x24c01e860373d,0x24f01ea61373d,0x25901f162383e,0x25801ee62373e,0x25b01f363383e,0x26901f966383f,0x26b01fa67383f,0x26f01ff68393f,0x26d01fc68383f,0x26801fd68393e,0x26201fb68393d,0x25b01f868393c,0x25501f668393b]
  | 56 => #[0x24e01f368393a,0x24c01f267393a,0x24601ef673939,0x24701f2673a39,0x23f01ec673938,0x24101ef673a38,0x23801ea663a37,0x23101e7663a36,0x21901d9643a33,0x1b501935b3a27,0x1a30186593b25,0x19a017e583b24,0x18a0172573b22,0x181016a563b21,0x1770161553b20,0x1670154543b1e,0x15d014b533b1d,0x1430135513b1a,0x139012b503b19,0x12e01224f3b18,0x11d01134e3b16,0x10200fa4c3b13,0x880087443c08,0x3b3c06,0x3a3c08,0x393c0a,0x383c0c,0x373c0d,0x30002373c0e,0xa0007363c0f,0x11000c363c10,0x170010353c11,0x1d0015353c12,0x230018343c13,0x31002a343c14,0x4b0044343c15,0x34002c333c15,0x4d0045333c16,0x610058333c17,0x720068333c18,0x75006b323c19,0x840079323c1a,0x920086323c1b,0x960089313c1c,0xa30095313c1d,0xaf00a0313c1e,0xbb00ab313c1f,0x21c01ce4f3b3b,0x21701cc503b3a,0x21201ca513b39,0x20b01c6513b38,0x20e01c8523b38,0x20701c4523b37,0x20001c0523b36,0x1fc01be533b35,0x1f501ba533b34,0x1ee01b5533b33,0x1ea01b3543b32,0x1e301af543b31,0x1dc01aa543b30,0x1d501a6543b2f,0x1ce01a1543b2e,0x1c8019d543b2d,0x1c10198543b2c]
  | 57 => #[0x1ba0193543b2b,0x1b4018f543b2a,0x1aa0187533b29,0x1ad018a543b29,0x1a30182533b28,0x19d017d533b27,0x1960178533b26,0x1900173533b25,0x186016b523b24,0x17f0166523b23,0x17e0165523a23,0x1790161523b22,0x16e0157513a21,0x1680152513a20,0x161014d513a1f,0x1570144503a1e,0x151013f503a1d,0x14b013a503a1c,0x14001314f3a1b,0x13a012c4f3a1a,0x12f01224e3a19,0x129011d4e3a18,0x11e01134d3a17,0x118010e4d3a16,0x11201094d3a15,0x10700ff4c3a14,0xfc00f44b3a13,0x8b008a453907,0x10700dd193634,0x10e00e1183635,0x11a00eb183636,0x11700e8183536,0x12300f2183537,0x11d00ed173537,0x12900f6173538,0x13400ff173539,0x13f010817353a,0x14a011117353b,0x155011917353c,0x153011617343c,0x15d011e17343d,0x162012218343d,0x16c012a18343e,0x171012e19343e,0x17b013519343f,0x17f01391a343f,0x183013d1b343f,0x18901411d333f,0x18d01451e333f,0x19101481f333f,0x18f01451f323f,0x195014c20333f,0x18e014521323e,0x192014922323e,0x196014c23323e,0x18c014623323d,0x191014a24323d,0x194014d25323d,0x18b014725323c,0x18f014a26323c,0x193014e27323c,0x191014b27313c,0x188014527313b,0x18c014828313b]
  | 58 => #[0x190014c29313b,0x187014629313a,0x18b01492a313a,0x18701472b3139,0x18b014a2c3139,0x18201442c3138,0x18601482d3138,0x17d01422d3137,0x17b013f2d3037,0x18101452e3137,0x17b01402f3036,0x17f0144303036,0x177013e303035,0x172013c313034,0x177013f323034,0x16e0139323033,0x172013d333033,0x16a0137333032,0x1620131333031,0x1660135343031,0x1620133353030,0x158012b352f2f,0x15d012f362f2f,0x1540129362f2e,0x159012d372f2e,0x1510127372f2d,0x14d0125382f2c,0x145011f382f2b,0x14a0123392f2b,0x142011d392f2a,0x13f011b3a2f29,0x13701153a2f28,0x13a01183b2e28,0x13201123b2e27,0x12a010b3b2e26,0x12f01103c2e26,0x128010a3c2e25,0x12001043c2e24,0x12501093d2e24,0x11d01033d2e23,0x11500fc3d2e22,0x11300fb3e2e21,0x10b00f53e2e20,0x10300ee3e2e1f,0x10800f33f2d1f,0x10100ec3f2d1e,0xf900e63f2d1d,0xf100df3f2d1c,0xf700e5402d1c,0xf000df402d1b,0xe800d9402d1a,0xe100d2402d19,0xd900cb402d18,0xd100c5402d17,0xd700cb412d17,0xd000c4412d16,0xc800be412d15,0xc800bd412c15,0xc000b6412c14,0xb900b0412c13,0xb100a9412c12,0xa900a2412c11,0xa2009b412c10,0x92008d412c0e]
  | 59 => #[0x8b0086412c0d,0x83007f412c0c,0x7b0078412c0b,0x730070412c0a,0x730070412b0a,0x6b0069412b09,0x630061412b08,0x5c005a412b07,0x540053412b06,0x4d004c412b05,0x3e2a02,0x3d2a04,0x3c2a07,0x3c2907,0x3b2a09,0x3b290a,0x3a290b,0x3a290c,0x39290d,0x39290e,0x38290f,0x372910,0x372911,0x25001e372912,0x362812,0x1d0015362813,0x180010352814,0x3a0031352815,0x15000d342815,0x3a002f342816,0x3a002f332817,0x3b002f322818,0x520045322819,0x3d0030312819,0x51004331271a,0x53004631281a,0x56004730281b,0x65005530271c,0x5500462f271c,0x6800572f271d,0x6b00592e271e,0x6e005b2d271f,0x72005d2c2720,0x82006c2c2721,0x85006e2b2722,0x8900712a2723,0x86006e2a2623,0x8a0071292624,0x99007d292625,0x8e0074282625,0x930077272626,0xa10083272627,0x97007a262627,0xa50086262628,0x9c007d252628,0xaa0089252629,0xa00080242629,0xab008924252a,0xa2008023252a,0xb0008c23252b,0xa7008322252b,0xb5008f22252c,0xac008721252c,0xb9009221252d]
  | 60 => #[0xb1008a20252d,0xbe009620252e,0xb6008e1f252e,0xc300991f252f,0xb8008d1e242f,0xc9009c1e2530,0xce00a01d2531,0xca009c1d2431,0xc200941c2431,0xcf009f1c2432,0xc800981b2432,0xd500a31b2433,0xcd009c1a2433,0xda00a61a2434,0xd3009f192434,0xd800a3182435,0xe500ad182436,0xda00a2172336,0xe700ac172337,0xe000a6162337,0xe500a9152338,0xeb00ad142339,0xf100b013233a,0x950060191a33,0x90005c1a1a32,0x8a00591b1a31,0x8500551c1a30,0x7f00521d1a2f,0x6d00431d1a2e,0x7400481e192e,0x5f00381e192d,0x6e00451f192d,0x69004120192c,0x64003e21192b,0x4d002c21192a,0x470027221929,0x5a0037231929,0x410023231928,0x36001a231828,0x2f0015241827,0x48002a251827,0x280011251826,0x1f000b261825,0x3f0024271825,0x160006271824,0x40000281823,0x291822,0x291721,0x2a1721,0x2b1720,0x2b171f,0x2c171e,0x2d171e,0x2d171d,0x2d161c,0x2e171c,0x2e171b,0x2f161a,0x301619,0x311618,0x311617,0x321617,0x321616,0x331615]
  | 61 => #[0x331515,0x341514,0x341513,0x351512,0x361510,0x38150d,0x38140d,0x39140c,0x3a140a,0x3b1409,0x3c1407,0x3d1305,0x3e1303,0x170017401202,0x4d004b411206,0x530050411107,0x6c0067421109,0x72006c42110a,0x78007042110b,0x7d007542110c,0x83007a42110d,0x89007e42110e,0x8f008342110f,0x8e008142100f,0x940085421010,0xa20091431011,0xa80095431012,0xad0098431013,0xb3009c431014,0xb20099430f14,0xb9009f431015,0xbe00a2431016,0xbd009f430f16,0xbc009c420f17,0xc1009f420f18,0xc700a2420f19,0xcd00a5420f1a,0xd300a8420f1b,0xd600a5420e1c,0xdc00a7420e1d,0xdc00a5410e1e,0xe100a7410e1f,0xe700a9410e20,0xed00aa410e21,0xe700a7400e21,0xed00a9400e22,0xf300ab400e23,0xf000a3400d23,0xf600a4400d24,0xf000a13f0d24,0xf500a23f0d25,0xfb00a43f0d26,0xfb00a23e0d27,0xf700993e0c27,0x10100a33e0d28,0x10700a53e0d29,0xfd00993d0c29,0x103009a3d0c2a,0x10300993c0c2b,0x10300973b0c2c,0x10900993b0c2d,0x104008e3b0b2d,0x104008d3a0b2e,0x10a008e3a0b2f]
  | 62 => #[0x105008c390b2f,0x10b008d390b30,0x10b008c380b31,0x111008d380b32,0x10c008b370b32,0x10b0081370a33,0x106007f360a33,0x10b0080360a34,0x106007f350a34,0x10c0080350a35,0x107007e340a35,0x1050073340936,0x108007d330a36,0x10e007e330a37,0x1000071320937,0x1000070310938,0xfb006e300938,0x101006f300939,0xfc006d2f0939,0xf800622f083a,0xf200602e083a,0xf3005f2d083b,0xed005d2c083b,0xe700522c073c,0xee005c2b083c,0xdb004e2a073c,0xdb004d29073d,0xd5004b28073d,0xdc004c28073e,0xd6004a27073e,0xc6003d27063e,0xbf003b26063e,0xb8003825063e,0xbf003a25063f,0xb8003724063f,0xb1003423063f,0x9b002723053f,0x92002322053f,0x89002021053f,0x5b000e20043f,0x4c000a1f043f,0x3800051e043f,0x1600001d043f,0x1d043e,0x1d033e,0x1c033e,0x1c033d,0x1b023d,0x1b033d,0x1b023c,0x1a023c,0x1a023b,0x1a013b,0x1a013a,0x1a0139,0x1a0039,0x1a0138,0x1a0038,0x1a0037,0x1a0036,0x1a0035,0x1a0034,0x1b0034,0x1b0033]
  | 63 => #[0x1b0032,0x1b0031,0x1c0031,0x1c0030,0x1c002f,0x1d002e,0x1d002d,0x1e002d,0x1e002c,0x1e002b,0x1f002b,0x1f002a,0x200029,0x200028,0x210027,0x230024,0xa7009e48040d,0xb400a849040f,0xbd00b14a0410,0xc900b94b0511,0xe100ca4d0515,0xe900d14e0516,0xec00d14e0616,0xef00d14e0617,0xf700d94f0618,0xfa00d94f0619,0x10200e050061a,0x10500e050061b,0x10d00e751061c,0x11000e751061d,0x11800ed52061e,0x11c00ed52071e,0x11f00ed52071f,0x12600f4530720,0x12a00f4530721,0x12d00f4530722,0x13100fa540722,0x13400fa540723,0x13900fa540823,0x13c00fa540824,0x13700fa540724,0x1430100550825,0x1460100550826,0x14a0100550827,0x14d0100550828,0x1510106560828,0x1540106560829,0x1590106560929,0x15d010656092a,0x160010656092b,0x163010656092c,0x167010c57092c,0x16a010c57092d,0x173010c570a2e,0x171010c57092f,0x177010c570a2f,0x17a010c570a30,0x17e010c570a31,0x181010c570a32,0x187010c570b32,0x18b010c570b33,0x18f010c570b34,0x18f0106560b35,0x1930106560b36]
  | 64 => #[0x1970106560b37,0x19d0106560c37,0x1a10106560c38,0x19e0100550c38,0x1a20100550c39,0x1a900fa540d3a,0x1a300fa540c3a,0x1ad00fa540d3b,0x1aa00f4530d3b,0x1ae00f4530d3c,0x1ac00ed520d3c,0x1b200ed520e3c,0x1b600ed520e3d,0x1b300e7510e3d,0x1b500e0500e3e,0x1b200d94f0e3e,0x1b800d94f0f3e,0x1b500d14e0f3e,0x1ba00d14e0f3f,0x1b700ca4d0f3f,0x1b400c84c0f3f,0x1ba00d34c103f,0x1b200c84b0f3f,0x1b700d34b103f,0x1b500d34a103f,0x1b200d349103f,0x1af00d348103f,0x1b400de48113f,0x1b200de47113f,0x1af00de46113f,0x1aa00de46113e,0x1a700de45113e,0x1a400dd44113e,0x1a900e844123e,0x1a600e743123e,0x19d00e742123d,0x19a00e641123d,0x19c00ef40133d,0x19600ef40133c,0x19200e540123c,0x19300ee3f133c,0x18900ec3e133b,0x18500eb3d133b,0x17f00ea3d133a,0x18400f33d143a,0x18000f13c143a,0x17a00f03c1439,0x17600ee3b1439,0x17000ed3b1438,0x16c00eb3a1438,0x16500ea3a1437,0x16100e8391437,0x15e00ed391536,0x15a00eb381536,0x15400e8381535,0x14f00e6371535,0x14800e3371534,0x14200e1371533,0x13d00de361533,0x13600db361532,0x13900e1361632,0x13200de361631,0x12600d7351630,0x11f00d335162f]
  | 65 => #[0x11700cf35162e,0x11500d034172e,0x10e00cc34172d,0x10a00c734162d,0x10600c734172c,0xfe00c334172b,0xf800bd33172b,0xf000b833172a,0xe800b3331729,0xeb00b7331829,0xe200b2331828,0xda00ac331827,0xd100a6331826,0xc8009f331825,0xbf0098331824,0xb60091331823,0xac008a331822,0xaf008d331922,0xa50085331921,0x9a007d331920,0x8f007433191f,0x84006a33191e,0x77006033191d,0x6a005433191c,0x6a005534191b,0x6d0059341a1b,0x5f004c341a1a,0x4e003d341a19,0x3a002b341a18,0x3c002e351a17,0x210015351a16,0x351a15,0x351a14,0x361a13,0x361b13,0x361b12,0x371b10,0x371b0f,0x371b0e,0x381b0e,0x381b0d,0x381b0c,0x391c0b,0x391c0a,0x3a1c09,0x3a1c08,0x3b1c06,0x3c1c04,0x3d1d02,0x3e1d00]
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
  k < 4210 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4192 : ∀ i : Fin 18, validPacked (4192+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4210) : validPacked i := by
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
  have hh := validCert_4192 ⟨i-4192,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,73,256,64⟩
def refs0 : Array ℕ := #[0xc000b000a000a000900080007000600050004000400030002000200010000,0x180017001700160016001500140013001200110010000f000e000d000d000c,0x260025002400230022002100210020001f001e001d001d001c001b001a0019,0x340033003200310030002f002e002e002d002c002b002a0029002800280027,0x3f003f003e003e003d003c003c003b003a0039003800370036003600360035,0x49004800470047004600460046004500450044004300430042004100400040,0x5300520052005200510050004f004f004e004d004d004d004c004b004a004a,0x59005900580058005800580057005700560056005500550055005400530053,0x5c005c005b005b005b005b005b005b005b005a005a005a005a005a00590059,0x610060005e005f005f005e005e005d005d005d005d005d005d005d005d005d,0x68006700670066006500650064006400630062006200620061006100610061,0x7100710070006f006e006e006e006d006c006c006b006a006a006900690068,0x7b007b007b007a007a00790079007800770077007600750074007300730072,0x8700860086008500840083008200810080007f007f007e007e007d007c007c,0x95009500940093009200910090008f008e008d008c008b008a008900880087,0xa200a100a0009f009e009d009d009c009b009a009900980098009700970096,0xad00ad00ac00ac00ab00aa00a900a800a700a700a600a500a500a400a400a3,0xb900b900b800b700b700b600b600b500b400b300b300b200b100b000af00ae,0xc400c300c200c200c100c000c000bf00be00bd00bd00bd00bc00bb00bb00ba,0xcf00ce00cd00cc00cc00cb00ca00ca00c900c800c800c700c600c500c500c4,0xdb00da00d900d900d800d700d700d600d600d500d400d400d300d200d100d0,0xe600e500e500e400e300e200e200e100e000e000df00df00de00dd00dc00db,0xf000f000ef00ef00ee00ee00ed00ed00ec00ec00eb00ea00e900e800e700e7,0xfb00fb00fa00fa00f900f800f800f700f700f600f500f400f300f200f200f1,0x1060106010501050104010301020101010000ff00fe00fe00fe00fd00fd00fc,0x10e010e010d010c010b010a010a010a01090109010801080108010701070107,0x114011401130113011301120112011201110111011101110110010f010f010e,0x117011701170117011601160116011601160115011501150115011501140114,0x11c011c011b011b011a011a0119011901190119011901190118011801170117,0x12101210120012001200120011f011f011e011e011d011d011d011d011d011c,0x12a012a012a0129012901280127012701260126012501240123012201220121,0x1350134013401330132013101310130012f012e012e012d012c012c012b012b,0x142014101410140013f013e013d013c013b013a013a01390138013801370136,0x14c014b014a0149014901480148014701460146014501450144014301430142,0x159015901580158015701560155015401530153015201510150014f014e014d,0x1660165016401630163016201610160015f015e015e015d015c015b015b015a,0x1730172017101700170016e016f016e016d016c016b016a0169016801680167,0x17e017d017d017c017c017b017a017a01790178017801770176017501750174,0x18a01890188018801870186018601850185018401830182018101800180017f,0x197019601950194019301920192019101910190018f018e018d018c018c018b,0x1a101a001a0019f019f019e019e019d019d019c019c019b019b019a01990198,0x1a901a901a801a801a701a601a601a501a501a401a401a301a301a201a201a2,0x1b101b101b001b001b001af01af01ae01ad01ad01ad01ac01ab01aa01aa01aa,0x1b801b801b801b801b701b701b701b601b501b501b401b401b301b301b201b1,0x1c101c001bf01bf01be01be01be01bd01bd01bc01bb01bb01bb01ba01ba01b9,0x1c701c601c601c601c501c501c501c401c401c401c301c301c201c201c201c1,0x1cd01cd01cd01cc01cc01cc01cb01cb01ca01c901c901c901c801c801c801c7,0x1d501d401d401d301d301d201d201d101d101d101d001cf01cf01ce01ce01ce,0x1dd01dc01db01db01da01da01da01d901d901d901d801d801d701d601d601d6,0x1e301e301e301e201e101e101e101e001e001df01df01df01de01de01de01dd,0x1eb01eb01ea01ea01e901e901e801e801e701e701e601e601e501e501e401e4,0x1f601f501f401f401f301f201f201f101f101f001f001ef01ed01ee01ed01ec,0x20202020201020001ff01fe01fe01fd01fc01fc01fb01fa01f901f801f801f7,0x20d020c020c020b020a020a0209020802080207020702060205020402040203,0x219016e016e016d021802170216021502140213021202110210020f020f020e,0x22102200220021f021e021d021c01770176021b021a01740173017101710170,0x22d022c022c022b022a02290229022802280227022602250224022302230222,0x23a023902380237023602350235023402330232023202310230022f022f022e,0x2490248024702460245024502440243024202410240023f023e023d023c023b,0x254025302520252025102500250024f024f024e024d024c024b024a024a0249,0x25e025d025d025d025c025c025b025b025a0259025902580257025602560255,0x265026502650264026202630262026102610261026102600260025f025f025f,0x269026902690269026902680268026802680268026602670266026602660265,0x26e026d026d026d026d026d026c026c026c026c026b026b026b026a026a026a,0x27302730272027102710271027002700270026f026f026f026f026e026e026e,0x27c027b027a027a027902790278027702770277027602750274027402740273,0x28602860286028502850284028402840283028202810280027f027e027d027c,0x2900290028f028e028d028d028d028c028c028b028a028a0289028902880287,0x29b029a029a0299029902980297029602950294029402930293029202910291,0x2a702a602a502a402a302a302a202a102a002a0029f029f029e029d029d029c,0x2b302b202b102b002af02ae02ae02ad02ac02ac02ac02ab02aa02a902a902a8,0x2bd02bc02bc02bb02ba02ba02b902b802b802b700d000d102b602b502b502b4,0x2c902c802c802c702c602c602c502c402c302c302c202c202c102c002bf02be,0x2d102d002d002cf02ce02cd02cd02cc02cc00bf00be00be00bd00bd02cb02ca,0x2dd02dc02dc02db02da02d902d902d802d802d702d602d602d502d402d302d2,0x2ea02e902e802e702e602e602e502e402e302e202e202e102e002e002df02de,0x2f502f402f402f302f202f102f102f002f002ef02ef02ee02ed02ec02eb02eb,0x2ff02fe02fd02fd02fc02fc02fb02fb02fa02fa02f902f902f802f802f702f6,0x309030803070307030603060306030503050304030403030302030103010300,0x3130313031303120312031103100310030f030e030e030d030c030b030b030a,0x31c031c031b031b031b031a0319031803180318031703160316031503150314,0x31f031f031f031f031f031f031f031f031e031e031d031d031d031d031d031d,0x3200320032003200320032003200320032003200320031f031f0320031f031f,0x326032503240324032403230323032203220322032203220322032203210320,0x32d032c032c032c032b032b032a032a03290328032803280327032703260326,0x3360336033603350334033303330332033103310330032f032f032f032e032d,0x3410340033f033e033e033d033d033c033c033b033a03390339033803370337,0x350034f034e034d034c034b034a034903480347034603450344034303430342,0x35d035c035b035a035903590358035703560355035403530352035203510351,0x36b036a036903680367036703660365036403630362036103600360035f035e,0x377037603760375037403730372037103700370036f036e036e036d036d036c,0x37e037d037d0004000300020002000100000000037c037b037a037903780378,0x38a0389038903880387038603850384038303830382038103810380037f037f,0x39503940394039303930392039103910390038f038e038d038c038c038b038b,0x3a0039f039e039d039c039c039b039b039a0399039903980398039703960396,0x3ab03aa03aa03aa03a903a803a803a703a603a503a403a303a303a203a203a1,0x3b403b403b303b303b203b103b103b003b003af03af03af03ae03ad03ac03ac,0x3be03bd03bd03bc03bc03bb03bb03ba03b903b803b703b603b603b503b503b5,0x3c903c803c703c603c603c503c403c403c303c303c203c103c103c003bf03bf,0x3d103d103d103d103d003d003cf03ce03cc03cd03cc03cc03cb03cb03ca03ca,0x3d903d803d703d703d603d603d603d603d503d503d503d403d403d303d203d2,0x3df03df03de03dd03dd03dd03dd03db03db03dc03db03da03da03da03d903d9,0x3e503e503e503e403e403e303e203e203e103e103e103e103e003e003df03df,0x3eb03eb03eb03ea03ea03ea03ea03e903e903e803e703e703e603e603e603e6,0x3f403f403f303f203f103f103f003ef03ef03ee03ee03ed03ed03ed03ec03ec,0x401040003ff03fe03fd03fc03fb03fb03fa03f903f803f803f703f603f503f5,0x40e040d040d040c040b040a0409040804070406040604050404040304030402,0x41c041b041b041a04190418041704160415041404140413041204110410040f,0x42904280428042704260425042504240423042204210420041f041e041e041d,0x43704360435043404330433043204310430042f042f042e042d042c042b042a,0x4440443044204410440043f043f043e043d043c043c043b043a043904380438,0x45104500450044f044f044e044d044c044b044a044904480447044704460445,0x45e045d045c045b045a04590459045804570456045504540454045304530452,0x4690468046804670466046504650464046404630462046204610460045f045f,0x47204720471047104710470046f046e046e046d046d046c046c046b046a0469,0x47b047b047a0479047804770477047704770476047504740474047304730473,0x48304820482048104810480047f047f047e047d047d047d047d047c047c047c,0x48a048904880488048804870487048604860484048504840484048304830483,0x491049004900490048e048e048f048e048d048c048c048b048b048b048a048a,0x499049904980498049704970496049504950494049404940493049304920491,0x4a104a104a104a004a0049e049f049e049d049c049c049c049b049b049a049a,0x4ab04aa04a904a904a804a804a804a804a704a704a604a504a504a404a304a2,0x4b404b404b304b204b104b104b003b403b404af04ae04ae04ad04ac04ac04ab,0x4bf04be04bd04bd04bc04bb04bb04ba04b904b804b804b804b704b604b504b5,0x4cb04ca04ca04c904c804c704c604c504c404c304c304c204c104c104c004c0,0x4d704d604d504d404d304d304d204d204d104d004d004cf04ce04ce04cd04cc,0x4e504e404e304e204e104e004df04de04dd04dd04dc04db04da04d904d904d8,0x4f004f004ef04ee04ee04ed04ec04eb04ea04e904e804e704e604e5]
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

def localPhase1 : Phase := ⟨439,73,320,64⟩
def refs1 : Array ℕ := #[0x4fd04fc04fb04fb04fa04f904f904f804f704f604f504f404f304f304f204f1,0x50a05090508050705070506050505040503050205020501050004ff04fe04fd,0x519051805170516051505140513051205110510050f050f050e050d050c050b,0x52605250524052305220521052105210520051f051e051d051c051b051b051a,0x5320532053105310530052f052f052e052d052c052b052a0529052905280527,0x53c053a053b053a053905380538053705370536053505350534053305330533,0x54605450545054505440543054205420541054005400540053f053e053d053d,0x54c054c054b054b054b054b054a054a05490549054805480548054705460546,0x54e054e054e054e054e054e054e054e054e054d054c054d054d054c054c054c,0x5530552055105510551055105510550055005500550055005500550054f054f,0x55b055a05590558055705570557055705560555055505550553055305540553,0x563056305620561056005600560055f055e055e055e055d055d055c055c055b,0x56e056e056d056c056c056b056b056a05690569056805670566056505650564,0x57b057a057905780577057605750574057305720572057105710570056f056f,0x588058805870586058505840583058205810580057f057e057d057c057c057b,0x595059405930592059105900590058f058e058d058c058b058b058a058a0589,0x5a105a0059f059f059e059d059c059b059a059a059905980598059705970596,0x5ad05ad05ac05ab05ab05aa05aa05a905a805a705a705a605a505a405a305a2,0x5b905b805b705b705b605b505b505b405b305b205b205b205b105b005af05ae,0x5c405c305c305c205c205c105c005c005bf05be05bd05bc05bb05ba05ba05b9,0x5d105d005cf05cf05ce05cd05cc05cb05cb05ca05c905c905c805c705c605c5,0x5dc05db05da05d905d805d705d705d605d505d505d405d405d305d205d205d1,0x5e605e605e505e505e405e405e305e305e205e205e105e005df05de05dd05dd,0x5f105f105f005f005ef05ee05ee05ed05ed05ec05eb05eb05ea05e905e805e7,0x5fc05fc05fb05fb05fa05f905f805f705f605f505f405f405f405f305f305f2,0x603060306020602060106000600060005ff05ff05fe05fe05fe05fd05fd05fd,0x60a060a06090609060906080608060806060606060706060605060406040603,0x60e060d060d060d060c060c060c060c060c060b060b060b060b060b060a060a,0x61206120611061106100610061006100610061006100610060f060f060d060e,0x618061706160616061606160615061506140614061306130613061306130612,0x62006200620061f061f061e061d061d061c061c061c061b061a061a06190618,0x62b062a062a0629062806270627062606250624062406230622062206210621,0x63706360636063506340633063206310630062f062f062e062d062d062d062c,0x6410640063f063e063e063d063d063c063b063b063a063a0639063806380637,0x64d064d064c064c064b064a0649064806470647064606450644064306430642,0x6570210020f065606560655020c065406530652065206510650064f064f064e,0x6630662066106600660065f065f065f065e065d065c065b065a065902130658,0x66e066d066d066c066c066b066a066a06690668066806670666066506650664,0x67a06790678067806770676067606750675067406730672067106700670066f,0x197019701940194019306820682068106810680067f067e067d067c067c067b,0x1a101a001a0019f019f019e019e019d019d019c019c019b019b019a019a0198,0x1a901a901a801a801a701a601a601a501a501a401a401a301a301a201a201a2,0x1b101b101b001b001b001af01af01ae01ad01ad01ad01ac01ab01aa01aa01aa,0x1b801b801b801b801b701b701b701b601b501b501b401b401b301b301b201b1,0x1c101c001bf01bf01be01be01be01bd01bd01bc01bb01bb01bb01ba01ba01b9,0x1c701c601c601c601c501c501c501c401c401c401c301c301c201c201c201c1,0x1cd01cd01cd01cc01cc01cc01cb01cb01ca01c901c901c901c801c801c801c7,0x1d5068301d401d301d301d201d201d101d101d101d001cf01cf01ce01ce01ce,0x68a068906880688068706870687068606860686068501d801d70684068401d6,0x69006900690068f068e068e068e068d068d068c068c068c068b068b068b068a,0x698069806970697069606960695069506940694069306930692069206910691,0x6a306a306a206a206a106a006a0069f069f069e069d069c069a069b069a0699,0x6af06af06ae06ad06ac06ab06ab06aa06a906a906a806a706a606a506a506a4,0x6ba06b9016106b806b706b706b606b506b506b406b406b306b206b106b106b0,0x6c706c606c606c506c406c306c206c106c006bf06be06bd06bc06bb06bb0163,0x6d606d506d406d306d206d106d006cf06ce06cd06cc06cb06ca06c906c906c8,0x6e206e106e106e006df06de06de06dd06dd06dc06db06da06d906d806d806d7,0x6ef06ee06ee06ed06ec06eb06ea06e906e806e706e706e606e506e406e406e3,0x6fe06fd06fc06fb06fa06fa06f906f806f706f606f506f406f306f206f106f0,0x70907080707070707060705070507040704070307020701070006ff06ff06fe,0x7140713071207120711071107100710070f070e070e070d070c070b070b070a,0x719071907190719071807180718071707170717071707160716071507150715,0x71e071e071e071e071e071d071d071d071d071d071b071c071a071b071a0719,0x724072307230723072307230721072207220721072007200720071f071f071f,0x72a072a07290728072807270726072607260725072507250725072407240724,0x73307320731073107300730072f072e072e072e072d072c072b072b072b072a,0x73b073c073b073a073a07390739073907380737073607360735073407340733,0x74607460745074407430743074307420742074107400740073f073f073e073d,0x750074f074f074e074e074d074d074c074b074a074a07490749074807470747,0x75c075b075b075a075907590758075707560756075507550754075307520751,0x768076807670766076507640764076307620762076207610760075f075e075d,0x77507740774077307720772077107700770076f076e076d076c076b076a0769,0x78107800780077f077e077e077d077c077b077b077a077a0779077807770776,0x78d078c078b078a078907880788078707870786078507850784078407830782,0x799079807970796079507940794079307930792079107910790078f078f078e,0x7a707a607a507a407a307a207a107a0079f079e079e079d079c079c079b079a,0x7b307b207b207b107b007af07ae07ad07ad07ac07ac07ab07aa07a907a807a8,0x7bc07bc07bb07bb07ba07ba07b907b907b807b807b707b707b607b607b507b4,0x7c607c507c407c407c307c307c307c207c207c107c107c007bf07be07bd07bd,0x7d207d207d107d007d007cf07ce07ce07cd07cc07cc07cb07ca07c907c807c7,0x7d807d807d707d707d707d6032603270327032707d50329032907d407d407d3,0x7db07db07db07db07db07db07db07db07da07da07d907d907d907d907d907d9,0x7dd07dd07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07db07db,0x7e207e107e107e107e107e007df07de07de07de07de07de07de07de07de07dd,0x7e907e807e807e807e707e707e707e707e607e507e407e407e307e307e207e2,0x7f207f207f107f007ef07ee07ee07ed07ec07ec07ec07eb07eb07eb07ea07e9,0x7fd07fc07fc07fb07fb07fa07f907f807f807f707f607f507f507f407f307f3,0x80c080b080a080908080807080608050804080308020801080007ff07ff07fe,0x81a0819081808170816081508140813081208110810080f080e080e080d080d,0x827082608260825082408240823082208210820081f081e081d081d081c081b,0x83508340833083208310830082f082e082d082d082c082b082b082a08290828,0x84108400840083f083e083d083d083c083a083b083a08390838083708360836,0x84d084c084b084a084908480848084708460846084508440844084308420842,0x85908580858085708570856085508540853085208510850084f084f084e084e,0x86408630862086108600860085f085f085e085d085d085c085c085b085a085a,0x86f086e086e086e086d086c086c086b086a0869086808670867086608660865,0x878087808770877087608750875087408740873087308730872087108700870,0x8820881088108800880087f087f087e087d087c087b087a087a087908790879,0x88c088b088b088a088a08890888088808870887088608850885088408830883,0x893089308930893089208920891089108900890088f088f088e088e088d088d,0x89b089a089a089a089908990898089808970897089708960896089508940894,0x8a208a108a0089f089f089f089f089e089e089e089d089c089c089c089b089b,0x8a708a708a708a608a608a508a408a408a308a308a308a308a108a108a108a2,0x8ae08ae08ae08ad08ad08ad08ad08ac08ac08ab08ab08aa08a808a908a808a8,0x8b608b608b508b408b308b308b308b208b208b108b108b008b008b008af08af,0x8c208c208c108c008bf08be08bd08bd08bc08bb08ba08ba08b908b808b708b7,0x8cf08ce08ce08cd08cc08cb08ca08c908c808c708c708c608c508c408c408c3,0x41c041b041b041a041904180417041604150414041408d20411041108d108d0,0x8d608d5042808d408d30425042504240423042204210420041f041e041e041d,0x8e508e408e308e208e108e108e008df08de08dd08dc08db08da08d908d808d7,0x8f408f308f208f108f008ef08ee08ed08ec08eb08eb08ea08e908e808e708e6,0x9020901090008ff08ff08fe08fd08fc08fb08fa08f908f808f708f708f608f5,0x90f090e090e090d090c090b090a090909080907090609050905090409040903,0x91c091b091a0919091809170917091609160915091409130912091109100910,0x9250925092409240924092309220921092109200920091f091f091e091d091c,0x92e092e092d092c092b092a092a092a092a0929092909280928092709260926,0x936093509350934093409320933093209310930093009300930092f092f092f,0x93d093c093b093b093b093a093a093909390938093809380938093709360936,0x94409430943094309410941094209410940093f093f093e093e093e093d093d,0x94c094c094b094b094a094a0949094809480947094709470946094609450944,0x95409540954095309530951095209510950094f094f094f094e094e094d094d,0x95e095d095c095c095b095b095b095b095a095a095909580958095709560955,0x968096809670966096509650964096309630962096109610960095f095f095e,0x974097309720972097109700970096f096e096c096d096c096b096a09690969,0x97f097e097e097d097c097b097a097909780978097809770976097609750975,0x98c098b098a0989098809880987098709860985098409830982098209810980,0x99a099909980997099609950995099409930993099209910990098f098e098d,0x4f104f109a409a409a309a209a109a0099f099e099e099d099c099c099b099a]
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

def localPhase2 : Phase := ⟨512,74,256,64⟩
def refs2 : Array ℕ := #[0xc09a8000a000a09a7000800070006000509a60004000309a5000200010000,0x9b209b1001709b009b009af09ae001409ad09ac09ab000f09aa000d000d09a9,0x9bd002609bc002409bb09ba09ba09b909b8001f09b709b709b609b509b409b3,0x9c7003409c609c609c509c409c309c309c209c1002c09c0002a09bf09bf09be,0x9cd003f09cc09cc003d003d003d003b003b003909cb09ca09c909c909c909c8,0x4a00480047004709d10046004609d00045004400440044004209cf09ce0040,0x5300520052005100510050004f004f004d004d004d004d004c004b004a004a,0x9d409d4005700570057005700570057005609d309d209d209d2005300530053,0x5e005e09d709d709d709d709d609d609d609d509d509d509d509d509d409d4,0x9db09db09d909da09da09d909d909d809d809d809d809d809d8005e005e005e,0x9e109e109e109e009e009e009df09de09de09dd09dc09dc09dc09dc09db09db,0x9ea09ea09e909e809e809e709e709e609e609e609e509e409e409e309e309e2,0x9f309f309f309f209f209f109f109f009ef09ef09ee09ed09ed09ec09ec09eb,0x9fd09fc09fc09fb09fa09f909f809f709f709f609f609f509f509f509f409f4,0xa080a070a060a060a050a050a040a030a030a020a020a010a0009ff09fe09fd,0xa150a140a130a120a110a100a100a0f0a0e0a0d0a0d0a0c0a0c0a0b0a0a0a09,0xa200a200a1f0a1e0a1d0a1c0a1c0a1b0a1a0a1a0a190a180a180a170a170a16,0xb900b900b800b700b700b600b60a260a250a240a240a2300b100b10a220a21,0xc400c300c200c200c100c000c000bf00be00bd00bd00bd00bd00bb00bb00ba,0xa2d02b90a2c0a2b0a2b0a2a0a290a290a280a270a2702c000c600c500c500c4,0xa390a380a370a370a360a350a340a330a330a320a310a310a300a2f0a2f0a2e,0xa450a440a440a430a420a410a410a400a3f0a3f0a3e0a3d0a3c0a3b0a3a0a39,0xa510a510a500a4f0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a490a480a470a460a46,0xa5d0a5c0a5b0a5b0a5a0a590a580a570a570a560a550a540a530a520a520a52,0xa660a650a650a650a640a640a630a620a620a610a610a610a600a5f0a5e0a5e,0xa6f0a6f0a700a6f0a6e0a6d0a6c0a6c0a6b0a6a0a6a0a6a0a690a680a680a67,0xa750a740a740a740a740a730a730a730a730a720a720a720a720a710a710a71,0xa770a760a760a760a760a760a760a760118011801180118011801170a750a75,0xa7a0a7a0a7a0a7a0a790a790a780a780a780a780a780a780a770a770a770a77,0xa7f0a7f0a7e0a7d0a7d0a7d0a7c0a7c0a7c0a7c0a7b0a7b0a7b0a7b0a7b0a7a,0x12a012a012a01280128012801270a840a830a830a8201230a810a800a800a7f,0x135013401340133013101310131012f012f012e012e012c012c012c012b0a85,0x1420a8601410140013f013e013e013c013b013a013a01390138013801370136,0x14c0a8d014a0a8c01490a8b0a8b01470a8a01460a8901450a88014301430a87,0x6b201590a9301580a920156015601540a91015301520a9001510a8f014e0a8e,0x166016501640a94016306ba01610161015f06b706b7015d015c06b406b4015a,0x1720172017101700170016e016f016e016d016c016b016a0169016801680167,0xa9a0a990a990a980a98017b017a0a9701790a960a9601770a95017501750174,0xaa60aa50aa40aa40aa30aa20aa10aa00aa00a9f0a9e0a9e0a9d0a9c0a9c0a9b,0xab10ab00aaf0aae0aad0aac0aac0aab0aab0aaa0aa90aa90aa80aa70aa70aa6,0xabb0aba0aba0ab90ab90ab80ab80ab70ab70ab60ab60ab50ab50ab40ab30ab2,0xac40ac40ac30ac30ac20ac10ac10ac00ac00abf0abf0abe0abd0abc0abc0abc,0xacc0acb0aca0aca0aca0ac90ac90ac90ac80ac70ac70ac60ac60ac50ac50ac5,0xad40ad30ad30ad30ad20ad20ad20ad10ad00ad00acf0acf0ace0acd0acd0acc,0x1c60adb0ada0ada0ada0ad90ad90ad90ad80ad70ad70ad60ad60ad50ad50ad4,0xadd0add0adc0adc0adc01ca01ca01ca01c901c901c801c801c801c701c701c7,0xae30ae30ae30ae30ae20ae20ae10ae10ae00adf0adf0adf0ade0ade0ade0add,0xae90ae80ae80ae80ae80ae70ae70ae70ae70ae60ae60ae50ae50ae40ae40ae4,0xaef0aee0aee0aee0aed0aed0aed0aec0aec0aeb0aea0aea0aea0ae90ae90ae9,0xaf50af50af50af40af30af30af30af20af20af10af10af10af00af00af00aef,0xafe0afe0afd0afd0afc0afb0afa0afa0af90af90af80af80af70af70af60af6,0xb080b070b060b060b050b040b040b030b030b020b020b010b000b000b000aff,0xb130b1302000b120b110b100b100b0f0b0e0b0e0b0d0b0c0b0b0b0a0b0a0b09,0x655020c020c0653020a065206510208065002070207064e02050b150b150b14,0x219016e016e016d021802170216021402140212021202110210020f0b16020e,0x22102200220021f021e021d021c01770176021b021a01740173017101710170,0x22d022c022c022b022a02290229022802280227022602250224022302230222,0x23a023902380237023602350235023402330232023202310230022f022f022e,0x2490248024702460245024502440243024202410240023f023e023d023c023b,0x254025302520252025102500250024f024f024e024d024c024b024a024a0249,0xb1b0b1a0b1a0b1a0b190b19025a025a0b18025802580258025702560b170255,0xb220b220b220b210b1f0b200b1f0b1e0b1e0b1e0b1e0b1d0b1d0b1c0b1c0b1c,0xb270b260b260b260b260b250b250b250b250b240b230b230b230b230b230b22,0x2710271027102710270027002700270026f026f0b290b290b280b270b270b27,0xb2f0b2f0b2e0b2d0b2d0b2c0b2c0b2c0b2c0b2b0b2b0b2b0b2b0b2a0b2a0b2a,0xb380b370b370b360b360b350b340b340b330b330b320b310b310b300b300b30,0xb430b420b420b410b400b3f0b3e0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b390b39,0xb4e0b4e0b4d0b4c0b4b0b4a0b4a0b490b480b470b460b460b450b440b440b43,0xb5a0b590b590b580b570b560b550b540b540b530b520b510b510b500b4f0b4f,0xb670b660b650b640b630b630b620b610b600b600b5f0b5e0b5d0b5c0b5b0b5a,0xb7300d60b720b710b700b6f0b6f0b6e0b6d0b6c0b6c0b6b0b6a0b690b680b67,0xb7a0b790b790b780b770b770b760a2d0a2d0a2e0a2e0a2f0a300b750b750b74,0x2c902c802c802c702c602c60b820b810b800b800b7f0b7f0b7e0b7d0b7c0b7b,0x2d10b850b8502cf02ce0b840b8402cc02cc0b8300be00be00bd00bd02cb02ca,0xb920b910b900b8f0b8e0b8d0b8d0b8c0b8c0b8b0b8a0b8a0b890b880b870b86,0xb9f0b9e0b9d0b9c0b9b0b9b0b9a0b990b980b970b970b960b950b940b930b93,0xba90ba80ba80ba70ba60ba50ba50ba40ba40ba30ba30ba20ba10ba10ba00ba0,0xbb90bb80bb70bb60bb50bb40bb30bb20bb10bb00baf0bae0bad0bac0bab0baa,0xbc70bc60bc50bc40bc30bc20bc20bc10bc00bbf0bbe0bbe0bbd0bbc0bbb0bba,0xbcf0bcf0bcf0bce0bce0bcd0bcc0bcc0bcc0bcb0bcb0bca0bc90bc90bc80bc7,0x31c031c031b031b031b031a031903190318031803180bd00bd00bd00bd00bcf,0x31f031f031f031f031f031f031f031f031e031e031d031d031d031d031d031d,0x3200320032003200320032003200320032003200320031f031f0320031f031f,0x326032503240324032403230323032203220322032203220322032203210320,0x32d032c032c032c032b032b032a032a03290328032803280327032703260326,0xbd10336033603350334033303330332033103310330032f032f032f032e032d,0xbdb0bdb0bda0bd90bd80bd70bd60bd50bd50bd40bd40bd30bd303390bd20bd2,0xbe80be70be70be60be50be40be30be20be10be00be00bdf0bde0bdd0bdd0bdc,0xbf60bf50bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0bea0be90be9,0xc020c010c000bff0bfe0bfe0bfd0bfc0bfc0bfb0bfb0bfa0bf90bf80bf70bf6,0x3770c09037603750c0803730c070c060c050c05036f0c040c040c030c03036c,0x37e037d037d00040c0b00020002000100000000037c037b037a03790c0a0378,0xc160c150c150c140c130c120c110c100c0f0c0f0c0e038103810c0d0c0c0c0c,0xc210c200c200c1f0c1f0c1e0c1d0c1d0c1c0c1b0c1a0c190c180c180c170c17,0xc2d0c2c0c2b0c2a0c290c280c270c270c260c250c250c240c240c230c220c22,0xc380c370c370c370c360c350c350c340c330c320c310c300c300c2f0c2f0c2e,0xc430c420c410c410c400c3f0c3f0c3e0c3e0c3d0c3c0c3c0c3b0c3a0c390c39,0xc4e0c4d0c4c0c4c0c4c0c4b0c4b0c4a0c490c480c470c470c460c450c450c44,0xc580c570c560c550c550c540c530c530c520c520c510c510c510c500c4f0c4e,0xc610c610c610c600c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5a0c590c590c580c58,0xc680c680c670c660c660c660c650c650c650c640c640c640c640c630c620c62,0xc6f0c6f0c6e0c6d0c6d0c6d0c6d0c6b0c6b0c6c0c6b0c6a0c690c690c690c68,0xc750c750c750c730c730c740c730c730c720c720c720c710c700c700c6f0c6f,0xc7b0c7b0c7b0c7a0c7a0c7a0c7a0c790c790c780c770c770c760c760c760c76,0xc850c850c850c840c830c830c820c810c800c7f0c7f0c7e0c7e0c7e0c7d0c7c,0x3ff0c8f03ff0c8e03fc0c8d0c8c0c8c0c8b0c8b0c8a0c890c880c880c870c86,0x40e040d040d040c040b040a04090408040704060406040504040c900c900402,0x41c041b041b041a04190418041704160415041404140413041204110410040f,0x42904280428042704260425042504240423042204210420041f041e041e041d,0x43704360435043404330433043204310430042f042f042e042d042c042b042a,0xc910443044204410440043f043f043e043d043c043c043b043a043904380438,0xc960c950c950c940c94044e044c044c044b044904490c9304470c9204450445,0xca10ca00c9f0c9e0c9e0c9d0c9d0c9c0c9b04550c9a0c990c990c980c980c97,0xcac0cab0cab0caa0ca90ca80ca80ca70ca70ca60ca50ca50ca40ca40ca30ca2,0xcb60cb60cb50cb50cb50cb40cb30cb20cb20cb10cb10cb00caf0cae0cad0cac,0xcbe0cbe0cbd0cbc0cbc0cbb0cbb0cbb0cbb0cba0cb90cb80cb80cb70cb70cb7,0xcc60cc50cc50cc50cc40cc30cc20cc20cc20cc10cc10cc10cc10cc00cbf0cbf,0xcce0ccd0ccc0ccc0ccb0ccb0ccb0cca0cca0cca0cc90cc80cc80cc70cc70cc6,0xcd60cd60cd50cd50cd50cd40cd30cd20cd20cd10cd00cd00cd00ccf0cce0cce,0xcdf0cde0cdd0cdd0cdc0cdc0cdb0cda0cda0cd90cd90cd90cd80cd80cd70cd6,0xce70ce60ce60ce50ce50ce50ce40ce30ce20ce10ce10ce10ce00ce00cdf0cdf,0xcf10cf10cf00cef0cee0cee0cee0ced0cec0cec0ceb0cea0cea0ce90ce80ce7,0xcf80cf80cf80cf70cf60cf60cf50c430c420cf40cf40cf40cf30cf20cf203b8,0xd030d020d010d010d000cff0cfe0cfd0cfd0cfc0cfc0cfc0cfb0cfa0cf90cf9,0xd0e0d0d0d0d0d0c0d0c0d0b0d0a0d090d080d070d070d060d050d050d040d04,0xd190d180d170d160d150d150d140d140d130d120d120d110d100d100d0f0d0f,0xd2304e304e30d220d210d2008280d1f0d1e0d1e0d1d0d1c0d1c0d1b0d1b0d1a,0xd2b04f004f00d2a04ee04ee0d2904ec0d280d2704e90d260d250d2404e5]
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

def localPhase3 : Phase := ⟨512,74,320,64⟩
def refs3 : Array ℕ := #[0x4fd0d2f04fb04fb0d2e04f904f904f804f70d2d04f504f40d2c04f304f204f1,0xd380d3705080d360d360d350d3405050d330d320d3205010d3104ff04fe0d30,0xd4305190d4205170d410d400d3f0d3e0d3d05110d3c0d3c0d3b0d3a050d0d39,0xd4d05260d4c0d4c0d4b0d4a0d4a0d4a0d490d480d470d46051d0d450d450d44,0xd5305320d520d52053005300530052e052e052c052c0d510d500d500d4f0d4e,0x53d053a053b053a0d56053805380d55053705360536053605340d540d540533,0x54605450545054405440543054205420540054005400540053f053e053d053d,0xd590d59054a054a054a054a054a054a05490d580d570d570d57054605460546,0xd5b0d5b0d5b0d5b0d5b0d5b054f054f054f0d5a0d590d5a0d5a0d590d590d59,0xd5f0d5e0d5d0d5d0d5d0d5d0d5d0d5c0d5c0d5c0d5c0d5c0d5c05510d5b0d5b,0xd650d650d640d630d630d630d630d620d620d610d600d600d600d600d5e0d5f,0xd6e0d6e0d6d0d6c0d6c0d6b0d6b0d6a0d6a0d6a0d690d680d680d670d670d66,0xd780d780d770d760d760d750d750d740d730d730d720d710d710d700d700d6f,0xd830d820d810d800d7f0d7e0d7d0d7c0d7c0d7b0d7b0d7a0d7a0d7a0d790d79,0xd8d0d8c0d8b0d8b0d8a0d8a0d890d880d880d870d870d860d850d840d840d83,0xd9a0d990d980d970d960d950d950d940d930d920d920d910d910d900d8f0d8e,0xda40b780b770da30da20da10da10da00d9f0d9f0d9e0d9d0d9d0d9c0d9c0d9b,0x5ad05ad05ac05ab05ab05aa05aa0da90da80da70da70da605a505a50b7a0da5,0x5b905b805b705b705b605b505b505b405b305b205b205b205b205b005af05ae,0xdb20db10db10db00db00daf0dae0dae0dad0dac0dab0daa05bb05ba05ba05b9,0xdbe0dbd0dbc0dbc0dbb0dba0db90db80db80db70db60db60db50db40db40db3,0xdcb0dca0dc90dc80dc70dc60dc60dc50dc40dc40dc30dc20dc10dc00dbf0dbe,0xdd60dd60dd50dd40dd30dd20dd10dd10dd00dd00dcf0dce0dcd0dcc0dcc0dcc,0xde20de10de00de00ddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dd90dd80dd70dd7,0xdeb0dea0dea0dea0de90de90de80de70de70de60de60de60de50de40de30de3,0xdf30df30df30df30df20df20df10df10df00def0def0def0dee0ded0ded0dec,0x60d060c060c060c060c0df70df70df70df70df50df60df50df50df40df40df4,0xdfa0df90df90df90df90df90df90df90df80df80df80df80df8060d060d060d,0xdfd0dfd0dfd0dfd0dfc0dfc0dfc0dfc0dfc0dfc0dfc0dfc0dfa0dfa0dfb0dfa,0xe030e020e010e000e000e000dff0dff0dff0dff0dfe0dfe0dfe0dfe0dfe0dfd,0x62006200620061e061e061e061d0e070e060e060e06061a0e050e050e040e03,0x62b062a062a0629062706270627062506250624062406220622062206210e08,0x6370e0a06360635063406330e0906310630062f062f062e062d062d062d062c,0x6410641063f0e10063e0e0f0e0f063c0e0e063b0e0d063a0e0c063806380e0b,0x205064d0b15064c0e15064a064a06480e14064706460e1306450e1206430e11,0x6570210020f0e160656020d020c020c0653020a020a0651065002070207064e,0x6620662066106600660065f065f065f065e065d065c065b065a065902130658,0xe1c0e1b0e1b0e1a0e1a066b066a0e1906690e180e1806670e17066506650664,0xe280e270e260e260e250e240e230e220e220e210e200e200e1f0e1e0e1e0e1d,0xab10ab10aae0aae0aad0e2e0e2e0e2d0e2d0e2c0e2b0e2b0e2a0e290e290e28,0xabb0aba0aba0ab90ab90ab80ab80ab70ab70ab60ab60ab50ab50ab40ab40ab2,0xac40ac40ac30ac30ac20ac10ac10ac00ac00abf0abf0abe0abd0abc0abc0abc,0xacc0acb0aca0aca0aca0ac90ac90ac90ac80ac70ac70ac60ac60ac50ac50ac5,0xad40ad30ad30ad30ad20ad20ad20ad10ad00ad00acf0acf0ace0acd0acd0acc,0x1c60adb0ada0ada0ada0ad90ad90ad90ad80ad70ad70ad60ad60ad50ad50ad4,0xadd0add0adc0adc0adc01ca01ca01ca01c901c901c801c801c801c701c701c7,0xae30ae30ae30ae30ae20ae20ae10ae10ae00adf0adf0adf0ade0ade0ade0add,0xae90e2f0ae80ae80ae80ae70ae70ae70ae70ae60ae60ae50ae50ae40ae40ae4,0xe360e350e350e350e340e340e340e330e330e320e310aea0aea0e300e300ae9,0xe3c0e3c0e3c0e3b0e3a0e3a0e3a0e390e390e380e380e380e370e370e370e36,0xe450e450e440e440e430e420e410e410e400e400e3f0e3f0e3e0e3e0e3d0e3d,0xe4f0e4f0e4e0e4e0e4d0e4c0e4c0e4b0e4b0e4a0e490e480e470e470e470e46,0xe590e5906ad0e580e570e560e560e550e540e540e530e530e520e510e510e50,0x16206b90161015f06b7015e015d06b5015c06b406b4015a06b20a930a930e5a,0x6c706c606c606c506c406c306c206c006c006be06be06bd06bc06bb0e5b0163,0x6d606d506d406d306d206d106d006cf06ce06cd06cc06cb06ca06c906c906c8,0x6e206e106e106e006df06de06de06dd06dd06dc06db06da06d906d806d806d7,0x6ef06ee06ee06ed06ec06eb06ea06e906e806e706e706e606e506e406e406e3,0x6fe06fd06fc06fb06fa06fa06f906f806f706f606f506f406f306f206f106f0,0x70907080707070707060705070507040704070307020701070006ff06ff06fe,0xe600e5f0e5e0e5e0e5d0e5d070f070f0e5c070d070d070d070c070b070a070a,0xe650e650e650e650e640e640e640e630e630e630e630e620e620e610e610e61,0xe6b0e6a0e6a0e6a0e6a0e690e690e690e690e680e670e660e660e670e660e65,0x7280728072807280726072607260e6e0e6d07250e6d0e6d0e6c0e6b0e6b0e6b,0xe740e740e740e730e730e720e710e710e710e700e700e700e700e6f0e6f0e6f,0xe7e0e7d0e7c0e7b0e7b0e7a0e790e790e780e780e770e760e760e750e750e75,0xe890e880e870e860e850e840e830e830e830e820e820e810e800e7f0e7f0e7f,0xe930e930e920e910e900e8f0e8f0e8e0e8d0e8d0e8c0e8c0e8b0e8a0e8a0e89,0xe9e0e9d0e9d0e9c0e9b0e9a0e9a0e990e990e980e970e960e960e950e940e94,0xeaa0ea90ea90ea80ea70ea70ea60ea50ea40ea40ea30ea20ea10ea00e9f0e9e,0xeb60eb50eb50eb40eb30eb20eb20eb10eb00eaf0eaf0eae0ead0eac0eab0eaa,0xec10ec00ec00ebf0a1f0a1f0ebe0ebd0ebd0ebc0ebc0ebb0eba0eb90eb80eb7,0x78107800780077f077e077e0ec90ec80ec70ec70ec60ec60ec50ec40ec30ec2,0x78d0ecd0ecc078a07890ecb0ecb078707870eca078507850784078407830782,0xed90ed80ed70ed60ed50ed40ed40ed30ed30ed20ed10ed10ed00ecf0ecf0ece,0xee70ee60ee50ee40ee30ee20ee10ee00edf0ede0ede0edd0edc0edb0eda0eda,0xef20ef10ef10ef00eef0eee0eed0eec0eec0eeb0eeb0eea0ee90ee90ee80ee8,0xf020f010f000eff0efe0efd0efc0efb0efa0ef90ef80ef70ef60ef50ef40ef3,0xf0f0f0e0f0e0f0d0f0c0f0b0f0b0f0a0f090f080f070f060f050f040f030f03,0x32a032a0f160f150f150f150f140f140f140f130f130f120f110f110f100f0f,0x7d807d807d707d707d707d6032603260327032703270328032803280328032a,0x7db07db07db07db07db07db07db07db07da07da07d907d907d907d907d907d9,0x7dd07dd07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07dc07db07db,0x7e207e107e107e107e107e007df07de07de07de07de07de07de07de07de07dd,0x7e907e807e807e807e707e707e707e707e607e507e407e407e307e307e207e2,0xf1707f207f107f007ef07ee07ee07ed07ec07ec07ec07eb07eb07eb07ea07e9,0xf200f2007fd0f1f0f1e0f1d0f1c0f1b0f1b0f1a0f1a0f190f1907f50f180f18,0xf2d0f2c0f2c0f2b0f2a0f290f290f280f270f260f250f240f230f220f220f21,0xf3a0f390f390f380f370f360f350f340f330f320f320f310f300f2f0f2e0f2e,0xd1f0f440f440d1d0f430f430f420f410f410f400f3f0f3e0f3d0f3c0f3b0f3a,0x8350f4b083308320f4a083008300f490f480f48082c0f470f470f460f450828,0x84108400840083f0f4d083d083d083c083a083b083a0839083808370f4c0836,0xf580f570f560f550f540f530f530f520f510f510f50084408440f4f0f4e0f4e,0xf640f630f630f620f620f610f600f5f0f5e0f5d0f5c0f5b0f5a0f5a0f590f59,0xf700f6f0f6e0f6d0f6c0f6b0f6a0f6a0f690f680f680f670f670f660f650f65,0xf7b0f7a0f7a0f7a0f790f780f780f770f760f750f740f730f730f720f720f71,0xf860f850f840f840f830f820f820f810f810f800f7f0f7f0f7e0f7d0f7c0f7c,0xf910f900f8f0f8f0f8f0f8e0f8e0f8d0f8c0f8b0f8a0f8a0f890f880f880f87,0xf9a0f990f990f980f980f970f960f960f950f950f940f940f940f930f920f91,0xfa20fa20fa20fa10fa00fa00f9f0f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f9a,0xfa80fa80fa80fa70fa70fa70fa60fa60fa60fa50fa50fa50fa50fa40fa30fa3,0xfb00faf0fae0fad0fad0fad0fad0fac0fac0fac0fab0faa0fa90fa90fa90fa8,0xfb50fb50fb50fb40fb40fb40fb30fb30fb20fb20fb20fb10faf0faf0faf0fb0,0xfbc0fbc0fbc0fbb0fbb0fbb0fbb0fba0fba0fb90fb90fb80fb60fb70fb60fb6,0xfc50fc50fc50fc40fc30fc30fc30fc20fc10fc00fc00fbf0fbf0fbf0fbe0fbd,0x8c108c108c10fce08be0fcd0fcc0fcc0fcb0fcb0fca0fc90fc80fc80fc70fc6,0x8cf08ce08ce08cd08cc08cb08ca08c908c808c708c708c608c50fcf0fcf08c3,0x41c041b041b041a041904180417041604150414041408d20411041108d108d0,0x8d608d5042808d408d30425042504240423042204210420041f041e041e041d,0x8e508e408e308e208e108e108e008df08de08dd08dc08db08da08d908d808d7,0xfd008f308f208f108f008ef08ee08ed08ec08eb08eb08ea08e908e808e708e6,0xfd70fd60fd50fd40fd408fe08fc08fc08fb0fd308f90fd208f70fd108f508f5,0xfe20fe10fe10fe00fe00fdf0fde0fdd0fdc09060fdb0fda0fda0fd90fd90fd8,0xff00fef0fee0fed0fec0feb0feb0fea0fea0fe90fe80fe70fe60fe50fe40fe3,0xff90ff90ff80ff80ff80ff70ff60ff50ff50ff40ff40ff30ff20ff10ff10ff0,0x1001100110000fff0fff0ffe0ffe0ffe0ffe0ffd0ffd0ffc0ffc0ffb0ffa0ffa,0x1009100810081008100710051006100510051004100410041004100310021002,0x10111010100f100f100e100e100e100d100d100d100d100c100c100b100a1009,0x1019101910181018101810171016101510151014101310131013101210111011,0x1022102110201020101f101f101e101d101d101c101c101c101b101b101a1019,0x102a102910291028102810281027102610251024102410241023102310221022,0x10341034103310321031103110311030102f102f102e102d102d102c102b102a,0x103e103e103e103d103c103c103b103a10391038103810381037103610361035,0x104a1049104810481047104610451044104410421043104210411040103f103f,0x1054105310531052105210511050104f104e104e104e104d104c104c104b104b,0x105f105e105e105d105c105c105b105b105a1059105810571056105610551055,0x106b106a099810691068106710661065106410640bff10631063106210611060,0x4f1107109a409a4107009a209a1106f099f106e106e099d106d106d106c099a]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((512:ℝ)*(Real.pi/2048))
  · have hL0_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut0⟩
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
  · have hR0_p : φ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((586:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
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
