import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x400003,0x400004,0x400005,0x400006,0x28000e400107,0x2d000e400108,0x400008,0x31000e400109,0x36000e40010a,0x4d003841010b,0x50003841010c,0x53003841010d,0x56003841010e,0x5f003841020e,0x6f004f42020f,0x72004f420210,0x76004f420211,0x79004f420212,0x860061430213,0x910061430314,0x940061430315,0x980070440216,0xa00070440316,0xa30070440317,0xa70070440318,0xae007d450318,0xb1007d450319,0xb4007d45031a,0xbe008946031b,0xc5008946041b,0xc9008946041c,0xd2009447041d,0xd6009447041e,0xdb009e48041e,0xde009e48041f,0xe2009e480420,0xea00a8490421,0xf200b14a0422,0xfa00b14a0522,0xfd00b14a0523,0x10500b94b0524,0x10c00c24c0525,0x11000c24c0526,0x11f00ca4d0627,0x12600d14e0628,0x12900d14e0629,0x12d00d94f0629,0x13000d94f062a,0x13700e050062b,0x13a00e050062c,0x13d00e751062c,0x14000e751062d,0x14900e751072d,0x14c00ed52072d,0x14f00ed52072e,0x15300f453072e,0x15600f453072f,0x15c00fa540730,0x15f0100550730,0x16a0100550831]
  | 1 => #[0x1700106560832,0x1680106560732,0x176010c570833,0x17c0112580834,0x1810118590835,0x18a0118590935,0x190011d5a0936,0x19201235b0936,0x19501235b0937,0x19a01285c0938,0x19d012d5d0938,0x19f012d5d0939,0x1a201325e0939,0x1ab01325e0a39,0x1ad01325e0a3a,0x1b001385f0a3a,0x1b5013d600a3b,0x1b70141610a3b,0x1c20141610b3c,0x1c40146620b3c,0x1bc0146620a3c,0x1c9014b630b3d,0x1cb0150640b3d,0x1d60150640c3e,0x1d80154650c3e,0x1da0159660c3e,0x1df015e670c3f,0x1e7015e670d3f,0x1e90162680d3f,0x1eb0166690d3f,0x1f20166690e3f,0x1f4016b6a0e3f,0x1f8016b6a0f3e,0x1f4016b6a0f3d,0x1fa016b6a103d,0x1f7016b6a103c,0x1f5016669103c,0x1f1016669103b,0x1f6016669113b,0x1ed016669103a,0x1f2016669113a,0x1f0016268113a,0x1ec0162681139,0x1e6015e671138,0x1ea015e671238,0x1e6015e671237,0x1e40159661237,0x1e00159661236,0x1dc0159661235,0x1d90154651235,0x1d30150641234,0x1d60150641334,0x1d20150641333,0x1cb014b631332,0x1c40146621331,0x1c00146621330,0x1bd0141611330,0x1b8014161132f,0x1b8013d60142f,0x1b4013d60142e,0x1ad01385f142d,0x1a801385f142c,0x1a501325e142c,0x1a101325e142b]
  | 2 => #[0x19d012d5d142b,0x199012d5d142a,0x19101285c1429,0x19301285c1529,0x18c01235b1528,0x184011d5a1527,0x17f011d5a1526,0x17c0118591526,0x1770118591525,0x16f0112581524,0x1710113581624,0x16c0113581623,0x167010c571523,0x1640113571622,0x1600112561622,0x15b0111561621,0x1530110551620,0x14a010d54161f,0x142010a53161e,0x13e010e53171d,0x135010a52171c,0x12f010452161b,0x12c010551171b,0x127010351171a,0x12300ff50171a,0x11e00fd501719,0x11a00f94f1719,0x11500f74f1718,0x10b00f04e1717,0x10700ee4e1716,0x10700f04e1816,0xfe00e84d1815,0xf300e04c1814,0xef00dd4c1813,0xe900d84b1813,0xe400d54b1812,0xda00cc4a1811,0xcf00c3491810,0xca00bf49180f,0xc300b948180f,0xbf00b648190e,0xb300ab47190d,0xae00a747190c,0xa1009c46190b,0x9c009846190a,0x8f008b451909,0x80007d441908,0x7c0079441907,0x6b006a431906,0x6c006a431a06,0x670066431a05,0x590058421a05,0x540053421a04,0x50004f421a03,0x3d003d411a03,0x380038411a02,0xd000d401a01,0x401a00,0x3f1a00,0x3e1b00,0x3e1b01,0x3e1b02,0x3d1b03,0x3d1b04]
  | 3 => #[0x3c1b05,0x3b1b06,0x3b1b07,0x3a1b08,0x3a1c08,0x3a1c09,0x391c0a,0x391c0b,0x391c0c,0x381c0d,0x381c0e,0x371c0f,0x371c10,0x371d10,0x361d11,0x361d12,0x361d13,0x351d14,0x351d15,0x300024351d16,0x470039351d17,0x450037341d18,0x49003a341e18,0x5a004b341e19,0x6a0058341e1a,0x770064341e1b,0x84006f341e1c,0x780064331e1c,0x85006f331e1d,0x91007a331e1e,0x9c0083331e1f,0xa9008f331f20,0xb30098331f21,0xbd00a0331f22,0xc700a8331f23,0xd000af331f24,0xda00b6331f25,0xe300bd331f26,0xee00c7332027,0xf700ce332028,0xf400cb331f28,0xff00d4332029,0x10800da33202a,0x11000e033202b,0x11600e534202b,0x11e00eb34202c,0x12600f134202d,0x12e00f634202e,0x13500fe35212e,0x13d010335212f,0x1450108352130,0x1510111362131,0x1590115362132,0x160011a362133,0x165011d372133,0x16e0125372234,0x17a012d382235,0x1810131382236,0x1850134392236,0x18d0138392237,0x190013b3a2237,0x198013e3a2238,0x19a01423a2338,0x19e01453b2338]
  | 4 => #[0x1a501493b2339,0x1a9014b3c2339,0x1b0014f3c233a,0x1b301513d233a,0x1ba01543d233b,0x1be01573e233b,0x1c3015e3f243b,0x1ca01603f243c,0x1c8015c3f233c,0x1ce016340243c,0x1d5016540243d,0x1d7016741243d,0x1da016942243d,0x1e4016d43243e,0x1e7016f44243e,0x1e9017444253e,0x1ec017645253e,0x1f5017946253f,0x1f8017b47253f,0x1fb017c48253f,0x200018349263f,0x1fd017e49253f,0x20201854a263f,0x20501864b263f,0x20801874c263f,0x20a01894d263f,0x20f018f4e273f,0x209018e4e273e,0x20b018f4f273e,0x20e019050273e,0x20a019051273d,0x20d019152273d,0x206019052273c,0x208019552283c,0x20b019653283c,0x205019453283b,0x207019654283b,0x201019454283a,0x204019555283a,0x1fd0193552839,0x1ff0198552939,0x1f70191552838,0x1f90196552938,0x1fc0197562938,0x1f50195562937,0x1ef0193562936,0x1e90191562935,0x1ec0192572935,0x1e60190572934,0x1e70194572a34,0x1e10191572a33,0x1df018e572933,0x1db018f572a32,0x1d5018c572a31,0x1cf0189572a30,0x1c90186572a2f,0x1c30183572a2e,0x1bd0180572a2d,0x1be0183572b2d,0x1b5017d562b2c,0x1ad0177562a2b,0x1af017a562b2b,0x1a90176562b2a,0x1a30173562b29]
  | 5 => #[0x19d016f562b28,0x1930169552b27,0x18e0165552b26,0x1880161552b25,0x17f015c542c24,0x1780156542b23,0x1790158542c23,0x1730154542c22,0x16a014d532c21,0x1640149532c20,0x15b0141522c1f,0x155013d522c1e,0x14f0138522c1d,0x14b0135512c1d,0x1450130512c1c,0x13f012c512c1b,0x13c0129502d1b,0x1360125502d1a,0x130011f502c19,0x12c011c4f2d19,0x12601174f2d18,0x11c010e4e2d17,0x116010a4e2d16,0x10c01004d2d15,0x10600fc4d2d14,0xfb00f24c2d13,0xf600ed4c2d12,0xf000e84b2d12,0xeb00e34b2d11,0xdf00d84a2d10,0xda00d44a2d0f,0xd400ce492e0f,0xcf00c9492e0e,0xc900c4492e0d,0xbd00b9482e0c,0xb000ad472e0b,0xab00a8472e0a,0xa300a0462e0a,0x9d009b462e09,0x980096462e08,0x8f008d452e08,0x80007e442e07,0x7b0079442e06,0x6a0069432e05,0x650064432e04,0x570056422e04,0x510051422f03,0x3a0039412f02,0x380038412e01,0x380038412f01,0x402f00,0x3f2f00,0x3e2f01,0x3d2f01,0x3d2f02,0x3c2f03,0x3b2f04,0x3b2f05,0x3a2f05,0x3a2f06,0x392f07,0x392f08,0x383008,0x383009]
  | 6 => #[0x37300a,0x36300b,0x36300c,0x35300c,0x35300d,0x34300d,0x34300e,0x33300f,0x333010,0x323010,0x323011,0x313012,0x303013,0x303014,0x2f3014,0x2f3015,0x2e3115,0x2e3116,0x2d3117,0x2c3118,0x2c3119,0x2b3119,0x2b311a,0x2a311b,0x2a311c,0x29311c,0x1000129311d,0x5000328311e,0x8000527311f,0x3d002d273120,0x450035263121,0x2b001b253121,0x4e003c253122,0x520040253222,0x5a0047243223,0x6d0058243124,0x61004d233224,0x770061233225,0x7d0067223226,0x84006c213227,0x8b0072203228,0x9c0081203229,0x9200771f3229,0xa200861f322a,0xb200941f322b,0xb800991e322c,0xbe009d1d322d,0xcc00aa1d322e,0xce00ac1d332e,0xdc00b81d332f,0xd400b11c332f,0xe200bc1c3330,0xee00c71c3331,0xe800c11b3331,0xf400cc1b3332,0x10000d61b3333,0x10c00e01b3334,0x10600da1a3334,0x11200e41a3335,0x11e00ed1a3336,0x12900f61a3337,0x13601021a3438,0x141010a1a3439,0x14c01131a343a]
  | 7 => #[0x156011b1a343b,0x16101231a343c,0x16501271b343c,0x16f012e1b343d,0x180013c1c353e,0x17e01391c343e,0x18401401d353e,0x18e01471d353f,0x192014b1e353f,0x196014e1f353f,0x19a015220353f,0x19e015521353f,0x1a2015922353f,0x1a6015c23353f,0x1a8015f23363f,0x1ac016224363f,0x1a9015f24353f,0x1af016625363f,0x1a6015f25363e,0x1aa016326363e,0x1ae016627363e,0x1b1016928363e,0x1a9016328363d,0x1ac016629363d,0x1b0016a2a363d,0x1a701642a363c,0x1ab01672b363c,0x1af016a2c363c,0x1a601642c363b,0x1aa01672d363b,0x1a501652e363a,0x1a901682f363a,0x1a001622f3639,0x1a40166303639,0x19f0163313638,0x1a10165313738,0x19a0160323637,0x19c0163323737,0x1a00166333737,0x1980160333736,0x19b0164343736,0x193015e343735,0x1970161353735,0x18f015b353734,0x192015f363734,0x18a0159363733,0x18e015c373733,0x1860156373732,0x18a015a383732,0x1820154383731,0x1860158393731,0x17e0152393730,0x176014c39372f,0x17a014f3a372f,0x17201493a372e,0x176014d3b372e,0x16e01473b372d,0x16a01453c372c,0x162013f3c372b,0x15f013d3d372a,0x15701373d3729,0x15b013b3e3729,0x15301353e3728,0x14c012e3e3727]
  | 8 => #[0x15101343f3827,0x14a012e3f3826,0x14101263f3725,0x14201283f3825,0x13f0126403824,0x1370120403823,0x12f0119403822,0x12c0117413821,0x1250111413820,0x11d010a41381f,0x115010441381e,0x11a010842381e,0x112010242381d,0x10b00fb42381c,0x10300f542381b,0xfc00ee42381a,0xf400e8423819,0xed00e1423818,0xe500da423817,0xe300d9433816,0xdc00d3433815,0xd400cc433814,0xcd00c5433813,0xc600bf433812,0xbe00b8433811,0xb700b1433810,0xaf00aa43380f,0xa800a342380f,0xa0009c42380e,0x98009542380d,0x91008d42380c,0x89008642380b,0x82007f42380a,0x7a0078423809,0x730071423808,0x5f005d413807,0x570056413806,0x4f004e413805,0x470047413804,0x400040413903,0x270027403903,0x1c001c403802,0xf000f403801,0xf000f403901,0x403900,0x3f3800,0x3f3900,0x3f3901,0x3e3902,0x3e3903,0x3d3904,0x3d3905,0x3c3906,0x3c3907,0x3b3907,0x3b3908,0x3a3909,0x3a390a,0x39390b,0x39390c,0x38390d,0x38390e,0x37390f,0x363910]
  | 9 => #[0x40003363911,0xa0007353912,0x10000b343913,0x2a0023343914,0x2c0025333915,0x300028323916,0x4b0042323917,0x34002b313917,0x4e0045313918,0x520048303919,0x66005b30391a,0x57004b2f391a,0x6a005e2f391b,0x6f00622e391c,0x6000532d391c,0x7300652d391d,0x7800692c391e,0x8800792c391f,0x7d006d2b391f,0x8d007d2b3920,0x8200722a3920,0x9200812a3921,0x870076293921,0x970085293922,0x9c0089283923,0xa2008d273924,0xa70092263925,0xad0096253926,0xb2009b243927,0xc000a7243928,0xb8009f233928,0xc600ac233929,0xbe00a4223929,0xcb00b022392a,0xd100b521392b,0xca00ae20392b,0xd700b920392c,0xdd00be1f392d,0xe300c31e392e,0xe900c71d392f,0xe200c11c392f,0xef00cc1c3930,0xe900c61b3930,0xf500d11b3931,0xef00cb1a3931,0xfc00d61a3932,0x10200da193933,0x10800df183934,0x10200d9173934,0x10f00e4173935,0x11500e9163936,0x12100f3163937,0x11c00ed153937,0x12800f7153938,0x12200f2143938,0x12e00fc143939,0x12900f7133939,0x134010113393a,0x140010a13393b,0x13b010512393b,0x147010e12393c,0x142010a11393c,0x14d011311393d,0x148010e10393d]
  | 10 => #[0x154011810393e,0x15f012010393f,0x151011510383e,0x146010b10383d,0x14b011011383d,0x13f010711383c,0x144010c12383c,0x139010212383b,0x13e010713383b,0x13200fe13383a,0x12c00f9143839,0x12500f5153838,0x11f00f0163837,0x12400f5173837,0x11800eb173836,0x11e00f1183836,0x11200e7183835,0x11800ec193835,0x10c00e2193834,0x11200e81a3834,0x10600de1a3833,0x10c00e31b3833,0x10600df1c3832,0xfa00d41c3831,0x10000da1d3831,0xfa00d61e3830,0xee00cb1e382f,0xf400d21f382f,0xee00cd20382e,0xe900c921382d,0xe300c522382c,0xde00c123382b,0xd800bc24382a,0xd600ba24372a,0xcc00b1243829,0xd300b8253829,0xcc00b2263728,0xbf00a7263727,0xba00a3273726,0xb5009f283725,0xb0009b293724,0xab00972a3723,0xa700942b3722,0x9900872b3721,0xa200902c3721,0x9400832c3720,0x9e008d2d3720,0x9000802d371f,0x8c007c2e371e,0x8800792f371d,0x78006b2f371c,0x84007730371c,0x74006830371b,0x71006531371a,0x6e0063323719,0x5c0052323718,0x5a0050333717,0x58004f343716,0x43003b343715,0x56004e353715,0x41003a353714,0x41003a363713,0x24001e363712,0x21001c363612]
  | 11 => #[0x260021373711,0x270022383610,0x38360f,0x39360e,0x39360d,0x3a360c,0x3a360b,0x3b360a,0x3b3609,0x3c3608,0x3c3607,0x3d3606,0x3d3605,0x3d3604,0x3e3604,0x3e3603,0x3e3602,0x3f3601,0x3f3600,0x403600,0xf000f403601,0x1c001b403602,0x270027403603,0x320031403604,0x310031403504,0x4f004e413605,0x560055413606,0x5e005d413507,0x660064413508,0x6e006c413509,0x76007441350a,0x7e007b41350b,0x86008341350c,0x8e008a41350d,0x96009241350e,0x9e009941350f,0xa600a1413510,0xae00a8413511,0xb600af413512,0xbe00b6413513,0xc600bd413514,0xce00c4413515,0xd500cb413516,0xdd00d2413517,0xd600cb403417,0xdf00d3403518,0xe700da403519,0xe600d9403419,0xee00e040341a,0xf600e740341b,0xfd00ed40341c,0xf800e83f341c,0xff00ee3f341d,0x10700f53f341e,0x10f00fc3f341f,0x10900f63e341f,0x11100fd3e3420,0x11901043e3421,0x11c01053d3422,0x124010c3d3423,0x127010d3c3424,0x12f01143c3425,0x13201163b3426,0x13a011c3b3427]
  | 12 => #[0x14101213b3328,0x13c011c3a3328,0x14401233a3329,0x147012539332a,0x150012b39332b,0x14b012738332b,0x153012d38332c,0x14f012937332c,0x157012f37332d,0x15f013537332e,0x15b013136332e,0x163013836332f,0x15f013435332f,0x167013a353330,0x16b013c343331,0x16f013e333332,0x1730141323333,0x172013e323233,0x1760141313234,0x17a0143303235,0x17f01462f3236,0x17b01422e3236,0x18301482e3237,0x17f01442d3237,0x188014b2d3238,0x18401472c3238,0x18d014d2c3239,0x18901492b3239,0x18d014c2a323a,0x18b01492a313a,0x189014829323a,0x190014c29313b,0x18c014828313b,0x191014b27313c,0x18d014726313c,0x189014425313c,0x192014a25313d,0x18e014624313d,0x18a014323313d,0x193014923313e,0x18f014622313e,0x18b014221313e,0x189013f21303e,0x185013b20303e,0x18e014220303f,0x18a013e1f303f,0x186013b1e303f,0x18201371d303f,0x17e01331c303f,0x17901301b303f,0x177012c1b2f3f,0x17301281a2f3f,0x16e0125192f3f,0x164011d192f3e,0x1600119182f3e,0x1550112182f3d,0x152010e182e3d,0x14e010a172e3d,0x1430102172e3c,0x13800fa172e3b,0x12d00f2172e3a,0x12200e9172e39,0x11f00e6172d39,0x11400dd172d38]
  | 13 => #[0x10800d3172d37,0x10200cf182d36,0xf600c6182d35,0xea00bb182d34,0xe400b7192d33,0xe100b4192c33,0xd600ac192d32,0xd300a9192c32,0xcd00a41a2c31,0xbf00981a2c30,0xc700a01b2c30,0xb900941b2c2f,0xb3008f1c2c2e,0xa400821c2c2d,0xad008b1d2c2d,0x9d007d1d2c2c,0x9a00791d2b2c,0xa700861e2c2c,0x9700781e2c2b,0x8d006f1f2b2a,0x7b005f1f2b29,0x87006a202b29,0x74005a202b28,0x6d0054212b27,0x66004e222b26,0x5f0048232b25,0x450030232b24,0x54003e242a24,0x3b0028242b23,0x30001f252b22,0x290018252a22,0x252a21,0x1a000c262a21,0x272a20,0x272a1f,0x282a1e,0x292a1d,0x292a1c,0x2a2a1c,0x2a2a1b,0x2b2a1a,0x2b291a,0x2b2a19,0x2c2a19,0x2c2918,0x2d2917,0x2e2916,0x2e2915,0x2f2915,0x2f2914,0x302914,0x302913,0x312912,0x322911,0x322910,0x332810,0x33290f,0x34290e,0x34280d,0x35280d,0x35280c,0x36280c,0x36280b,0x37280a]
  | 14 => #[0x382809,0x382808,0x392808,0x392807,0x3a2806,0x3a2805,0x3b2705,0x3b2704,0x3c2703,0x3d2702,0x3d2701,0x3e2701,0x3f2700,0x402700,0xe000e402701,0x380038412701,0x390039412702,0x510050422703,0x560055422704,0x640063432604,0x690068432605,0x790078442606,0x7f007d442607,0x8e008b452608,0x9b0099462609,0xa1009d46260a,0xae00aa47260b,0xb300ae47260c,0xba00b548250c,0xc000ba48260d,0xcc00c549260e,0xd100c949250f,0xdc00d44a2510,0xe100d84a2511,0xec00e24b2512,0xf200e74b2513,0xfd00f04c2514,0x10200f54c2515,0x10d00fe4d2516,0x11101014d2417,0x11c01094e2418,0x121010d4e2419,0x12b01164f241a,0x131011a4f241b,0x13b012250241c,0x140012550241d,0x146012950241e,0x149012b51231e,0x14f013151241f,0x1550134512420,0x1540132512320,0x1590136512321,0x15d0139522321,0x163013c522322,0x1690140522323,0x16e0143522324,0x1770149532325,0x17d014c532326,0x183014f532327,0x181014c532227,0x187014f532228,0x18d0152532229,0x1900154542229,0x196015754222a]
  | 15 => #[0x19c015954222b,0x1a1015c54222c,0x1a7015e54222d,0x1a6015a54212d,0x1ab015c54212e,0x1b1015e54212f,0x1b70160542130,0x1bd0161542131,0x1c30163542132,0x1c3015e532033,0x1c9015f532034,0x1cf0161532035,0x1d50162532036,0x1d20161522036,0x1d80162522037,0x1d6015c521f37,0x1de0163522038,0x1d9015c511f38,0x1df015d511f39,0x1e2015c501f3a,0x1e5015c4f1f3b,0x1e501554e1e3c,0x1e301544d1e3c,0x1e901554d1e3d,0x1e601544c1e3d,0x1ec01554c1e3e,0x1e901544b1e3e,0x1e6014d4b1d3e,0x1e4014c4a1d3e,0x1e1014b491d3e,0x1e7014c491d3f,0x1e4014b481d3f,0x1e2014a471d3f,0x1de0143471c3f,0x1dc0142461c3f,0x1d90141451c3f,0x1d60140441c3f,0x1d3013e431c3f,0x1d00137431b3f,0x1cd0136421b3f,0x1ca0135411b3f,0x1c70134401b3f,0x1c10132401b3e,0x1be01313f1b3e,0x1b701283e1a3e,0x1b301273d1a3e,0x1ad01253d1a3d,0x1a901233c1a3d,0x1a601213b1a3d,0x19f01203b1a3c,0x19c011e3a1a3c,0x19801173a193c,0x18e011339193b,0x18a011138193b,0x183010e38193a,0x17f010c37193a,0x179010a371939,0x1710101361839,0x16a00fe361838,0x16600fc351838,0x15f00f9351837,0x15800f6351836,0x15300f3341836,0x14c00f0341835]
  | 16 => #[0x14400e6331735,0x13d00e3331734,0x13600e0331733,0x13100dc321733,0x12900d8321732,0x12600d2321632,0x11c00d0311731,0x11100c6311630,0x10900c231162f,0x10100bd31162e,0xfb00b830162e,0xf300b330162d,0xe700a930152c,0xea00ae30162c,0xe200a930162b,0xde00a430152b,0xd5009e30152a,0xcc0098301529,0xc30092301528,0xba008b301527,0xb00084301526,0xac007f301426,0xa20078301425,0x970070301424,0x8c0067301423,0x80005e301422,0x730053301421,0x650048301420,0x730054311420,0x60004431131f,0x50003631131e,0x3c002531131d,0x1e000d31131c,0x3e002832131c,0x22001132131b,0x32131a,0x321319,0x321318,0x331218,0x331217,0x331216,0x331215,0x341215,0x341214,0x341213,0x351212,0x351211,0x351210,0x361110,0x36110f,0x37110e,0x37110d,0x38110c,0x38110b,0x38100b,0x39110a,0x391109,0x3a1008,0x3a1007,0x3b1007,0x3b1006,0x3b1005,0x3c1005,0x3c1004]
  | 17 => #[0x3d1003,0x3d0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0xc000c400f01,0x380038410f02,0x3c003b410f03,0x4f004f420f03,0x520051420e04,0x640062430e05,0x680065430e06,0x740071440e06,0x780074440e07,0x860081450e08,0x8a0083450e09,0x8a0082450d09,0x97008f460e0a,0x9b0091460e0b,0xa30097470d0b,0xa70099470d0c,0xb200a1480d0d,0xb600a3480d0e,0xbd00a8490d0e,0xc100a9490d0f,0xc800b14a0d0f,0xcc00b14a0d10,0xd600b94b0d11,0xd500b94b0c11,0xd900b94b0c12,0xe200c24c0c13,0xec00ca4d0c14,0xf000ca4d0c15,0xf500d14e0c15,0xf900d14e0c16,0xfe00d94f0c16,0x10200d94f0c17,0x10b00e0500c18,0x10f00e0500c19,0x10d00e0500b19,0x11500e7510b1a,0x11a00ed520b1a,0x11d00ed520b1b,0x12600f4530b1c,0x12900f4530b1d,0x13100fa540b1e,0x12f00fa540a1e,0x1390100550b1f,0x13e0106560a20,0x1410106560a21,0x149010c570a22,0x1500112580a23,0x1570118590a24,0x1560118590925,0x15d011d5a0926,0x16401235b0927,0x16a01285c0928,0x16d01285c0929,0x171012d5d0929,0x174012d5d092a,0x17701325e092a,0x17a01325e092b]
  | 18 => #[0x17401325e082b,0x17901385f082c,0x17c01385f082d,0x17f013d60082d,0x182013d60082e,0x187014161082f,0x17e014161072f,0x1890141610830,0x18c0146620830,0x1830146620730,0x1850146620731,0x189014b630732,0x18d0150640733,0x18f0150640734,0x1810150640634,0x1830154650635,0x1840154650636,0x1860159660636,0x1870159660637,0x189015e670638,0x170015e670538,0x170015e670539,0x171015e67053a,0x171016268053a,0x162016268043a,0x162016268043b,0x162016268043c,0x162016268043d,0x162016268033d,0x162016268033e,0x162016268023e,0x162016268023f,0x15e015e67023f,0x15e015e67013f,0x159015966013f,0x154015465003f,0x154015465013f,0x150015064003f,0x150015064003e,0x14b014b63003e,0x146014662003e,0x141014161003d,0x13d013d60003d,0x13801385f003c,0x13201325e003c,0x13201325e003b,0x12d012d5d003b,0x12801285c003a,0x12301235b003a,0x12301235b0039,0x11d011d5a0039,0x11d011d5a0038,0x1180118590038,0x1120112580038,0x1120112580037,0x10c010c570036,0x1060106560036,0x1060106560035,0x1000100550035,0x1000100550034,0xfa00fa540034,0xfa00fa540033,0xf400f4530033,0xf400f4530032]
  | 19 => #[0xed00ed520032,0xed00ed520031,0xe700e7510030,0xe000e0500030,0xe000e050002f,0xd900d94f002e,0xd900d94f002d,0xd100d14e002d,0xca00ca4d002c,0xca00ca4d002b,0xc200c24c002b,0xc200c24c002a,0xc200c24c0029,0xb900b94b0029,0xb100b14a0028,0xb100b14a0027,0xb100b14a0026,0xa800a8490026,0xa800a8490025,0x9e009e480024,0x940094470023,0x940094470022,0x890089460021,0x890089460020,0x7d007d45001f,0x7d007d45001e,0x7d007d45001d,0x70007044001d,0x70007044001c,0x70007044001b,0x61006143001a,0x610061430019,0x610061430018,0x4f004f420018,0x4f004f420017,0x4f004f420016,0x4f004f420015,0x380038410014,0x380038410013,0x380038410012,0x380038410011,0x380038410010,0x400010,0x40000f,0x40000e,0x40000d,0x40000c,0x40000b,0x40000a,0x3f000a,0x3f0009,0x3f0008,0x3f0007,0x3f0006,0x3f0005,0x3f0004,0x3f0003,0x3f0002,0x3f0001,0x410038410107,0x440038410108,0x380038410008,0x470038410109,0x4a003841010a]
  | 20 => #[0x5c004f42010b,0x5e004f42010c,0x61004f42010d,0x64004f42010e,0x76006143020e,0x7a006143020f,0x7d0061430210,0x800061430211,0x8c0070440212,0x8f0070440213,0xa1007d450314,0xa4007d450315,0x9f007d450216,0xaf0089460316,0xb20089460317,0xb50089460318,0xbe0094470319,0xc1009447031a,0xca009e48031b,0xd1009e48041b,0xd5009e48041c,0xdd00a849041d,0xe100a849041e,0xe600b14a041e,0xe900b14a041f,0xf100b94b0420,0xf400b94b0421,0xf800c24c0421,0xfb00c24c0422,0x10300c24c0522,0x10b00ca4d0523,0x10e00ca4d0524,0x11200d14e0524,0x11500d14e0525,0x11c00d94f0526,0x12700d94f0627,0x12b00e0500627,0x12e00e0500628,0x13500e7510629,0x13800ed520629,0x13b00ed52062a,0x13e00ed52062b,0x14100f453062b,0x14400f453062c,0x14800fa54062c,0x14a00fa54062d,0x15300fa54072d,0x156010055072d,0x159010055072e,0x15c010656072e,0x15f010656072f,0x165010c570730,0x1680112580730,0x1730112580831,0x1790118590832,0x1700118590732,0x17f011d5a0833,0x18401235b0834,0x18901285c0835,0x19201285c0935,0x197012d5d0936,0x19a01325e0936,0x19c01325e0937,0x1a201385f0938]
  | 21 => #[0x1a4013d600938,0x1a6013d600939,0x1a90141610939,0x1b20141610a39,0x1b40141610a3a,0x1b60146620a3a,0x1bb014b630a3b,0x1bd0150640a3b,0x1c90150640b3c,0x1c00150640a3c,0x1cb0154650b3c,0x1cd0154650b3d,0x1cf0159660b3d,0x1d1015e670b3d,0x1dc015e670c3e,0x1de0162680c3e,0x1e00166690c3e,0x1e30166690c3f,0x1ed016b6a0d3f,0x1f6016f6b0e3f,0x1ef016f6b0d3f,0x1fa016f6b0f3e,0x1f6016f6b0f3d,0x1f3016b6a103b,0x1cf014b631333,0x1c80146621332,0x1c10141611331,0x1ba013d601330,0x1b6013d60132f,0x1b101385f142e,0x1aa01325e142d,0x1a2012d5d142c,0x19a01285c142b,0x19601285c142a,0x18e01235b1429,0x19001235b1529,0x188011d5a1528,0x1800118591527,0x1780112581526,0x1740112581525,0x16b010c571524,0x16d0113571624,0x1690113571623,0x1630109561523,0x15c0111551622,0x1580110551621,0x14f010e541620,0x146010b53161f,0x13e010852161e,0x13a010b52171d,0x131010651171c,0x12b010151161b,0x128010150171b,0x11f00fb4f171a,0x11500f54e1719,0x11000f34e1718,0x10600ec4d1717,0x10100e94d1716,0x10200eb4d1816,0xf800e44c1815,0xee00db4b1814,0xe300d34a1813,0xdf00cf4a1812,0xd400c6491811]
  | 22 => #[0xb800af47190e,0xa600a046190c,0x99009345190b,0x94008f45190a,0x860082441909,0x71006e431907,0x3f1b00,0x3c1b06,0x3c1b07,0x3b1b08,0x3b1c08,0x3a1c0a,0x3a1c0b,0x391c0d,0x391c0e,0x381c0f,0x381c10,0x381d10,0x381d11,0x371d12,0x1a0011371d13,0x38002d371d14,0x4b003f371d15,0x5b004d371d16,0x59004b361d17,0x680058361d18,0x6a005b361e18,0x770066361e19,0x830071361e1a,0x8e007a361e1b,0x990084361e1c,0xa3008c361e1d,0xad0095361e1e,0xb6009d361e1f,0xae0095351e1f,0xc200a7361f20,0xcb00ae361f21,0xcc00ae351f22,0xd400b5361f22,0xdc00bc361f23,0xe500c3361f24,0xee00c9361f25,0xf600cf361f26,0x10000d8362027,0x10800de362028,0x10600db361f28,0x11600e9372029,0x11e00ee37202a,0x12600f437202b,0x12d00f937202c,0x13200fd38202c,0x13a010238202d,0x141010738202e,0x148010e39212e,0x150011339212f,0x1570117392130,0x163011f3a2131,0x16a01233a2132,0x175012b3b2133,0x18301363c2234,0x18a01393c2235,0x18e013c3d2235,0x19501403d2236,0x19901433e2236]
  | 23 => #[0x19f01463e2237,0x1a301493f2237,0x1aa014c3f2238,0x1ac01503f2338,0x1b70156402339,0x1ba0158412339,0x1c1015b41233a,0x1c4015d42233a,0x1ca015f42233b,0x1cd016143233b,0x1d3016844243b,0x1d9016a44243c,0x1d7016544233c,0x1dc016c45243c,0x1e3016e45243d,0x1e6017046243d,0x1e8017247243d,0x1eb017348243d,0x1f2017548243e,0x1f4017749243e,0x1f7017c49253e,0x1f9017d4a253e,0x1fc017f4b253e,0x20301814b253f,0x20501824c253f,0x20801834d253f,0x20d018a4e263f,0x20a01854e253f,0x20f018b4f263f,0x212018d50263f,0x214018e51263f,0x217018f52263f,0x21c019653273f,0x215019453273e,0x218019654273e,0x21a019755273e,0x214019555273d,0x217019756273d,0x210019556273c,0x215019b57283c,0x20f019a57283b,0x211019b58283b,0x20b019a58283a,0x2080199592839,0x20a019e592939,0x2020198592838,0x204019c592938,0x1fd019a592937,0x200019c5a2937,0x1fa019a5a2936,0x1f401985a2935,0x1ee01965a2934,0x1ef01995a2a34,0x1e901975a2a33,0x1e801935a2933,0x1e301955a2a32,0x1dd01925a2a31,0x1d7018f5a2a30,0x1ce018b592a2f,0x1c80188592a2e,0x1c30185592a2d,0x1c40188592b2d,0x1be0185592b2c,0x1b7017f592a2b]
  | 24 => #[0x1b80181592b2b,0x1b5017f582b2b,0x1af017c582b2a,0x1a90178582b29,0x1a30175582b28,0x19a016e572b27,0x194016b572b26,0x18b0164562b25,0x1860162562c24,0x17c015a552b23,0x17d015b552c23,0x1770157552c22,0x1710153552c21,0x16e0150542c21,0x168014c542c20,0x1620148542c1f,0x1590140532c1e,0x153013c532c1d,0x1490134522c1c,0x1440130522c1b,0x140012d512d1b,0x13a0129512d1a,0x1300120502d19,0x12b011c502d18,0x12101134f2d17,0x11b010e4f2d16,0x11101054e2d15,0x10100f74d2d13,0xf000e84c2d11,0xe500de4b2d10,0xda00d44a2e0f,0xb700b4482e0b,0x8a0088452e07,0x70005b243224,0x83006d243225,0x890072233226,0x8f0077223227,0x96007c213228,0xa5008a213229,0xac008f20322a,0xba009c20322b,0xc800a820322c,0xc000a01f322c,0xce00ac1f322d,0xdb00b81f322e,0xdd00ba1f332e,0xe300bf1e332f,0xef00c91e3330,0xfb00d31e3331,0xf500cd1d3331,0x10100d71d3332,0x10c00e11d3333,0x11800ea1d3334,0x12300f31d3335,0x12e00fc1d3336,0x13901051d3337,0x14501101d3438,0x15001181d3439,0x15a01201d343a,0x16401271d343b,0x169012b1e343b,0x17301331e343c,0x17c013a1e343d,0x181013e1f343d]
  | 25 => #[0x185014120343d,0x191014b20353e,0x18e014820343e,0x195014f21353e,0x1ad016325353f,0x1b1016626353f,0x1b5016927353f,0x1b8016c28353f,0x1ba016f28363f,0x1bc016f29353f,0x1be017229363f,0x1b901702a363e,0x1bc01732b363e,0x1c001762c363e,0x1bb01732d363d,0x1bf01762e363d,0x1ba01742f363c,0x1bd017730363c,0x1c1017a31363c,0x1b8017431363b,0x1bc017732363b,0x1b7017533363a,0x1bb017834363a,0x1b30173343639,0x1b60176353639,0x1ae0170353638,0x1b30176363738,0x1a9016e363637,0x1af0174373737,0x1aa0171383736,0x1a6016f393735,0x19e0169393734,0x1a2016d3a3734,0x19a01673a3733,0x19e016a3b3733,0x19601653b3732,0x19901683c3732,0x19201633c3731,0x19501663d3731,0x18e01603d3730,0x186015b3d372f,0x18a015e3e372f,0x18201593e372e,0x17e01563f372d,0x17701513f372c,0x173014f40372b,0x16c014940372a,0x1680147413729,0x1600141413728,0x15d013e423727,0x15e0140423827,0x156013a423826,0x14e0133423725,0x14f0134423825,0x1530138433825,0x14b0132433824,0x144012c433823,0x13c0126433822,0x1350120433821,0x1390124443821,0x132011e443820,0x12b011844381f,0x123011144381e,0x11c010b44381d]
  | 26 => #[0x115010544381c,0x10d00ff44381b,0x10600f844381a,0xff00f2443819,0xf800ec443818,0xf000e5443817,0xe900df443816,0xe200d9443815,0xdb00d2443814,0xd300cc443813,0xcc00c5443812,0xc500bf443811,0xbe00b8443810,0xb700b244380f,0xb000ab44380e,0xa800a443380e,0xa1009d43380d,0x9a009643380c,0x92009043380b,0x8b008943380a,0x6c006a423807,0x650064423806,0x5e005d423805,0x3e3901,0x3d3903,0x3c3904,0x3c3905,0x3a3908,0x39390a,0x38390c,0x37390d,0x37390e,0x36390f,0x353910,0x40003353911,0x40003343911,0xa0007343912,0xa0007333912,0x10000b333913,0x15000e333914,0x1a0012323915,0x1f0015313916,0x230018303917,0x28001b2f3918,0x3e00342f3919,0x4300382e391a,0x49003d2d391b,0x4f00432c391c,0x5500482b391d,0x6a005c2b391e,0x7000612a391f,0x760066293920,0x7b006b283921,0x81006f273922,0x92007f273923,0x870075263923,0x980084263924,0x8d007a253924,0x9e0089253925,0x94007f243925,0xa3008d243926,0x9a0084233926,0xa90092233927,0xaf0097223928]
  | 27 => #[0xb6009c213929,0xbc00a120392a,0xc200a61f392b,0xc800ab1e392c,0xce00b01d392d,0xd500b51c392e,0xdb00ba1b392f,0xe200bf1a3930,0xe800c4193931,0xf500d0193932,0xfc00d4183933,0x143010c14383b,0x13c010715383a,0x1360103163839,0x13b0108173839,0x13000ff173838,0x12a00fa183837,0x12f00ff193837,0x12400f6193836,0x12900fb1a3836,0x12300f71b3835,0x11800ed1b3834,0x11d00f21c3834,0x11700ee1d3833,0x11d00f31e3833,0x11200ea1e3832,0x10600e01e3831,0x10c00e61f3831,0x10600e2203830,0x10100de21382f,0x10700e322382f,0xfb00d922382e,0x10100df23382e,0xf600d523382d,0xfc00db24382d,0xf000d124382c,0xeb00ce25382b,0xf200d426382b,0xe600ca26382a,0xe400c826372a,0xe100c6273829,0xdb00c0283728,0xd600bd293727,0xca00b2293726,0xd100b92a3726,0xc500ae2a3725,0xcd00b62b3725,0xc000ab2b3724,0xc800b32c3724,0xbc00a82c3723,0xb800a52d3722,0xab00992d3721,0xb400a12e3721,0xa700962e3720,0xb0009f2f3720,0xa300932f371f,0xac009c30371f,0xa0009030371e,0x9c008e31371d,0x8f008131371c,0x99008b32371c,0x8c007f32371b,0x89007d33371a,0x86007b343719]
  | 28 => #[0x78006e343718,0x690060343717,0x76006d353717,0x75006c363716,0x66005e363715,0x65005d373714,0x55004e373713,0x41003b373712,0x54004d383612,0x42003d383711,0x560050393711,0x43003e393610,0x2c002739360f,0x4600413a360f,0x31002d3a360e,0xa00073a360d,0x1d00193b360c,0x3b360b,0x3c360a,0x3c3609,0x3d3608,0x3d3607,0x3e3605,0x3f3602,0x3c003b403605,0x460045403606,0x4f004e403507,0x580057403508,0x620060403509,0x6b006840350a,0x74007140350b,0x7c007940350c,0x85008140350d,0x8d008940350e,0x96009140350f,0x9e0099403510,0xa700a0403511,0xaf00a8403512,0xa6009f3f3512,0xaf00a73f3513,0xb700af3f3514,0xc000b63f3515,0xc800be3f3516,0xd000c53f3517,0xc800bd3e3417,0xd100c63e3518,0xda00cd3e3519,0xd900cc3e3419,0xe100d33e341a,0xda00cd3d341a,0xe300d43d341b,0xeb00db3d341c,0xf300e33d341d,0xf600e43c341e,0xfe00eb3c341f,0x10000ec3b3420,0x10900f33b3421,0x11100fa3b3422,0x10b00f53a3422,0x11400fc3a3423,0x11700fe393424,0x11f0105393425,0x11a0100383425,0x1230107383426]
  | 29 => #[0x12b010e383427,0x1260109373427,0x12d010e373328,0x1310110363329,0x139011736332a,0x134011235332a,0x13d011935332b,0x141011b34332c,0x149012234332d,0x144011e33332d,0x14d012533332e,0x148012032332e,0x151012732332f,0x14c012331332f,0x1550129313330,0x159012c303331,0x15501282f3331,0x15e012e2f3332,0x16201312e3333,0x160012f2e3233,0x15c012a2d3233,0x16501312d3234,0x160012d2c3234,0x16901342c3235,0x16e01362b3236,0x16a01322a3236,0x17301392a3237,0x16e0135293237,0x1730138283238,0x178013b273239,0x17d013e26323a,0x177013725313a,0x179013a25323a,0x17c013a24313b,0x178013623313b,0x181013d23313c,0x17d013922313c,0x179013521313c,0x17e013820313d,0x17a01341f313d,0x183013b1f313e,0x17f01371e313e,0x17b01341d313e,0x174012d1c303e,0x175012c1a303f,0x171012819303f,0x16c012418303f,0x165011d172f3f,0x1610119162f3f,0x1560111162f3e,0x151010d152f3e,0x1470105152f3d,0x1440101152e3d,0x13f00fd142e3d,0x13400f4142e3c,0x13900f9152e3c,0x12e00f1152e3b,0x12800ec142e3b,0x12300e8152e3a,0x11d00e3142e3a,0x11700df152e39,0x11400db152d39,0x10800d2152d38,0xfc00c8152d37]
  | 30 => #[0x10200ce162d37,0xf600c4162d36,0xe900b9162d35,0xf000c0172d35,0xe300b5172d34,0xdd00b0182d33,0xda00ad182c33,0xc6009d192c31,0x560055422604,0x6e006d432606,0x930090452609,0xb300ae47250c,0xc500bf48260e,0xca00c348250f,0xd600ce492510,0xdb00d2492511,0xe700dd4a2512,0xf700eb4b2514,0xfd00f04b2515,0x10800f94c2516,0x10d00fc4c2417,0x11201004c2418,0x11701054d2418,0x11d01094d2419,0x122010d4d241a,0x12c01164e241b,0x132011a4e241c,0x138011e4e241d,0x13c01214f241d,0x14201254f241e,0x14101244f231e,0x14701294f241f,0x14d012d4f2420,0x14c012b4f2320,0x152012f4f2321,0x1560132502321,0x15b0136502322,0x1610139502323,0x167013d502324,0x16d0140502325,0x1760146512326,0x17c0149512327,0x17b0147512227,0x1800149512228,0x186014c512229,0x18c014f51222a,0x192015251222b,0x198015551222c,0x19e015751222d,0x19c015351212d,0x1a2015551212e,0x1a8015851212f,0x1a5015650212f,0x1ab0158502130,0x1ae015a512130,0x1b1015a502131,0x1b7015c502132,0x1ba0159502033,0x1c0015b502034,0x1bd01594f2034,0x1c3015b4f2035,0x1c7015b4e2036,0x1cd015c4e2037,0x1ca01564e1f37]
  | 31 => #[0x1d0015c4d2038,0x1cd01564d1f38,0x1d301584d1f39,0x1d101564c1f39,0x1d701584c1f3a,0x1d401564b1f3a,0x1da01584b1f3b,0x1d701564a1f3b,0x1d80150491e3c,0x1d5014f481e3c,0x1db0150481e3d,0x1d8014f471e3d,0x1de0150471e3e,0x1dc014f461e3e,0x1d90148461d3e,0x1d60147451d3e,0x1d30145441d3e,0x1d90147441d3f,0x1d60145431d3f,0x1d40144421d3f,0x1ce013c411c3f,0x1cb013b401c3f,0x1c701393f1c3f,0x1c401383e1c3f,0x1bd012f3d1b3f,0x1ba012d3c1b3f,0x1b7012c3b1b3f,0x1b0012a3b1b3e,0x1ac01283a1b3e,0x1a90126391b3e,0x1a5011f391a3e,0x1a2011d381a3e,0x19b011b381a3d,0x1970119371a3d,0x1940117361a3d,0x18d0115361a3c,0x1890112351a3c,0x185010c35193c,0x17a010734193b,0x176010533193b,0x16f010233193a,0x16b00ff32193a,0x16400fc321939,0x15c00f3311839,0x15500f0311838,0x15000ed301838,0x14900e9301837,0x14100e6301836,0x13c00e22f1836,0x13500de2f1835,0x13100d82f1735,0x12900d42f1734,0x11c00cc2e1733,0x11400c82e1732,0x11000c22e1632,0x10c00c32e1731,0xfa00b42d1630,0xf100af2d162f,0xe800a92d162e,0xdf00a32d162d,0xd200982d152c,0xd6009d2d162c,0xcd00972d162b,0xc900912d152b]
  | 32 => #[0xbf008b2d152a,0xb500842d1529,0xab007c2d1528,0xa000742d1527,0x94006b2d1526,0x9000662d1426,0x83005c2d1425,0x7600522d1424,0x6700462d1423,0x7500522e1423,0x6600462e1422,0x5600392e1421,0x4200282e1420,0x1400062e131f,0x3a00222f131f,0x1700072f131e,0x2f131d,0x2f131c,0x30131c,0x30131b,0x30131a,0x311319,0x311318,0x311218,0x311217,0x321217,0x321216,0x321215,0x331214,0x331213,0x341212,0x341211,0x341210,0x351110,0x35110f,0x36110e,0x36110d,0x37110c,0x37110b,0x38110a,0x391008,0x3c1003,0x82007e450e07,0x93008b460d09,0xa40099470e0b,0xae00a0480d0c,0xd200b94b0d10,0xdf00c24c0c12,0xe800ca4d0c13,0x10700e0500c17,0x11300e7510c19,0x11100e7510b19,0x12200f4530b1b,0x12e00fa540b1d,0x1330100550a1e,0x13d0106560b1f,0x145010c570a21,0x14c0112580a22,0x1540118590a23,0x15a011d5a0925,0x16101235b0926,0x18b014b630733,0x1820150640635,0x1850154650637]
  | 33 => #[0x1870159660638,0x1700159660538,0x1700159660539,0x170015966053a,0x159015966043a,0x159015966043b,0x15e015e67043b,0x15e015e67043c,0x159015966043c,0x15e015e67043d,0x159015966033d,0x159015966033e,0x159015966023e,0x154015465023f,0x150015064023f,0x150015064013f,0x14b014b63013f,0x146014662003f,0x146014662013f,0x141014161003f,0x141014161003e,0x13d013d60003e,0x13801385f003e,0x13201325e003e,0x13201325e003d,0x12d012d5d003d,0x12801285c003d,0x12801285c003c,0x12301235b003c,0x11d011d5a003c,0x11d011d5a003b,0x118011859003b,0x118011859003a,0x112011258003a,0x10c010c57003a,0x10c010c570039,0x1060106560039,0x1060106560038,0x1000100550038,0xfa00fa540037,0xf400f4530036,0xed00ed520035,0xe700e7510034,0xe000e0500034,0xe000e0500033,0xd900d94f0032,0xd100d14e0032,0xd100d14e0031,0xd100d14e0030,0xca00ca4d0030,0xca00ca4d002f,0xc200c24c002f,0xc200c24c002e,0xb900b94b002e,0xb900b94b002d,0xb100b14a002d,0xb100b14a002c,0xa800a849002b,0xa800a849002a,0x9e009e480029,0x940094470028,0x940094470027,0x890089460026,0x890089460025]
  | 34 => #[0x890089460024,0x7d007d450024,0x7d007d450023,0x700070440022,0x700070440021,0x610061430020,0x61006143001f,0x61006143001e,0x4f004f42001e,0x4f004f42001d,0x4f004f42001c,0x4f004f42001b,0x38003841001b,0x38003841001a,0x380038410019,0x400018,0x400017,0x400016,0x400015,0x400014,0x400013,0x3f0013,0x3f0012,0x3f0011,0x3f0010,0x3f000f,0x3f000e,0x3f000d,0x3f000c,0x3f000b,0x3f0c00,0x400c00,0xc000c400c01,0x150015400c02,0x1e001d400c03,0x260025400c04,0x2e002c400c05,0x360033400c06,0x370034400d06,0x3e003b400d07,0x460041400d08,0x4d0047400d09,0x54004d400d0a,0x680060410d0b,0x700066410e0c,0x76006b410e0d,0x7b006d410d0e,0x7c006f410e0e,0x8c007d420e0f,0x910081420e10,0x970084420e11,0x9d0088420e12,0xaa0092430e13,0xac0095430f13,0xb20099430f14,0xb7009c430f15,0xc400a5440f16,0xc900a7440f17,0xce00aa440f18,0xd500af450f18,0xda00b1450f19,0xdf00b3450f1a,0xea00b8460f1b,0xec00be46101b]
  | 35 => #[0xf100c046101c,0xfc00c547101d,0x10100c647101e,0x10600c948101e,0x10b00ca48101f,0x11000cb481020,0x11d00d6491121,0x12400d04a1022,0x12600d94a1122,0x12b00d94a1123,0x13500db4b1124,0x13e00dd4c1125,0x14300dd4c1126,0x14e00e84d1227,0x15700e94e1228,0x15c00e94e1229,0x16000e94f1229,0x16500e94f122a,0x16d00e950122b,0x17200ea50122c,0x17600ea51122c,0x17b00ea51122d,0x17d00f451132d,0x18100f452132d,0x18600f452132e,0x18900f553132e,0x18e00f553132f,0x19600fa541330,0x1990100551330,0x19e0100551331,0x1a60106561332,0x1a90106561432,0x1b1010c571433,0x1b80112581434,0x1c00118591435,0x1c8011d5a1436,0x1ca01235b1436,0x1d201235b1537,0x1da01285c1538,0x1dc012d5d1538,0x1e1012d5d1539,0x1e401325e1539,0x1ec01325e163a,0x1ee01385f163a,0x1eb01385f153a,0x1f6013d60163b,0x1f8014161163b,0x1fd014161163c,0x1ff014662163c,0x203014662173c,0x20a014b63173d,0x206014b63163d,0x20c015064173d,0x210015064173e,0x213015465173e,0x216015465183e,0x219015966183e,0x21f015e67183f,0x222016268183f,0x225016268193f,0x227016669193f,0x22b0166691a3f,0x22d016b6a1a3f,0x228016b6a1a3e]
  | 36 => #[0x22c016b6a1b3e,0x227016b6a1b3d,0x222016b6a1b3c,0x2200166691b3c,0x21b0166691b3b,0x21e0166691c3b,0x2190166691c3a,0x2170162681c3a,0x2120162681c39,0x20b015e671c38,0x20d015e671d38,0x208015e671d37,0x2060159661d37,0x2010159661d36,0x1fc0159661d35,0x1f90157651d35,0x1f10157641d34,0x1f4015f641e34,0x1ee015f641e33,0x1e7015f631e32,0x1df015e621e31,0x1da015e621e30,0x1d7015e611e30,0x1d2015d611e2f,0x1d10164601f2f,0x1cc0163601f2e,0x1c301625f1f2d,0x1be01615f1f2c,0x1bb01605e1f2c,0x1b6015f5e1f2b,0x1b3015d5d1f2b,0x1ae015c5d1f2a,0x1a601595c1f29,0x19f015b5b2028,0x19501535a1f27,0x19601575a2027,0x19101555a2026,0x18e0153592026,0x1880150592025,0x180014c582024,0x17a0149582023,0x1770147572023,0x1720144572022,0x16e0141562022,0x169013f562021,0x1600139552020,0x161013b552120,0x158013554211f,0x14f012e53211e,0x149012b53211d,0x140012452211c,0x13b012152211b,0x137011d51211b,0x131011951211a,0x12d011550211a,0x1280112502119,0x124010f4f2219,0x11f010b4f2218,0x11501034e2217,0x10f00ff4e2216,0x10500f64d2215,0xfb00ed4c2214,0xf600e94c2213,0xf000e44b2213]
  | 37 => #[0xeb00e04b2212,0xe000d64a2211,0xe000d74a2311,0xd500cc492310,0xd000c849230f,0xc900c248230f,0xc400bd48230e,0xb700b247230d,0xb200ad47230c,0xa500a146230b,0xa0009c46230a,0x92008f452309,0x840081442408,0x7e007c442407,0x6e006c432306,0x6e006c432406,0x690067432405,0x5b005a422405,0x560055422404,0x510050422403,0x3f003e412403,0x390039412402,0xe000e402401,0x402400,0x3f2400,0x3e2500,0x3e2501,0x3e2502,0x3d2503,0x3d2504,0x3c2505,0x3b2506,0x3b2507,0x3a2508,0x3a2609,0x39260a,0x39250b,0x39260b,0x39260c,0x38260d,0x38260e,0x37260f,0x372610,0x362611,0x362612,0x11000b362613,0x180010362713,0x11000a352714,0x37002e352715,0x4d0042352716,0x5f0053352717,0x5f0052342718,0x6e0061342719,0x7c006d34271a,0x89007934271b,0x95008434271c,0x8b007a33271c,0x97008533271d,0x99008733281d,0xa4009133281e,0xaf009b33281f,0xba00a4332820,0xc400ad332821,0xce00b5332822]
  | 38 => #[0xd800be332823,0xe200c6332824,0xed00d0332925,0xf600d7332926,0xf400d5332826,0xff00de332927,0x10800e6332928,0x11100ed332929,0x11a00f333292a,0x12200fa33292b,0x12800ff34292b,0x130010534292c,0x138010b34292d,0x13a010e342a2d,0x1430114342a2e,0x141011134292e,0x1470118352a2e,0x14f011e352a2f,0x1580124352a30,0x164012d362a31,0x16c0133362a32,0x1740138362a33,0x178013c372a33,0x1800141372a34,0x1820144372b34,0x18d014c382b35,0x18b0149382a35,0x1950151382b36,0x1990154392b36,0x1a10159392b37,0x1a4015c3a2b37,0x1ac01603a2b38,0x1af01633b2b38,0x1b701683b2b39,0x1bc016e3c2c39,0x1c401723c2c3a,0x1c501713d2b3a,0x1c701753d2c3a,0x1cf01793d2c3b,0x1d2017b3e2c3b,0x1d5017e3f2c3b,0x1dd01823f2c3c,0x1e00184402c3c,0x1e70188402c3d,0x1ea018a412c3d,0x1ec018d412d3d,0x1ef0190422d3d,0x1ed018c422c3d,0x1f90195432d3e,0x1fb0197442d3e,0x1fe0199452d3e,0x208019e462d3f,0x20a019f472d3f,0x20d01a1482d3f,0x20f01a5482e3f,0x21201a7492e3f,0x21401a94a2e3f,0x21701ab4b2e3f,0x21901ac4c2e3f,0x21c01ae4d2e3f,0x21e01b04e2e3f,0x22001b44e2f3f,0x21a01b14e2f3e,0x21a01af4f2e3e]
  | 39 => #[0x21c01b34f2f3e,0x21f01b4502f3e,0x21a01b3512f3d,0x21d01b5522f3d,0x21601b2522f3c,0x21901b4532f3c,0x21401b553303b,0x21701b754303b,0x21001b454303a,0x21201b655303a,0x20c01b3553039,0x20501b0553038,0x20801b2563038,0x20101af563037,0x1fb01ac563036,0x1f601ab563135,0x1f901ae573135,0x1f201aa573134,0x1ec01a7573133,0x1e501a4573132,0x1df01a0573131,0x1d8019d573130,0x1d2019957312f,0x1cc019557312e,0x1c5019157312d,0x1c7019457322d,0x1bd018d56322c,0x1b6018756312b,0x1b7018956322b,0x1b1018556322a,0x1aa0181563229,0x1a4017d563228,0x19b0176553227,0x1950172553226,0x18f016d553225,0x1850166543224,0x17f0161543223,0x179015d543222,0x16f0155533221,0x16a0152533320,0x160014a52331f,0x15a014552331e,0x154014052331d,0x150013c51331d,0x14a013851331c,0x144013351331b,0x140012f50331b,0x13a012a50331a,0x1340125503319,0x13001214f3319,0x12a011c4f3318,0x11f01134e3317,0x11a010e4e3316,0x10f01044d3315,0x10900ff4d3314,0xfe00f54c3313,0xf800f14c3312,0xf300eb4b3312,0xee00e74b3411,0xe200dc4a3410,0xdc00d74a340f,0xd600d149340f,0xd000cc49340e,0xcb00c649340d]
  | 40 => #[0xbe00bb48340c,0xb200ae47340b,0xac00a947340a,0xa400a246340a,0x9f009c463409,0x990097463408,0x90008e453408,0x810080443407,0x7b007a443406,0x6a006a433405,0x650065433404,0x570057423404,0x520051423403,0x3a003a413402,0x380038413401,0x403500,0x3f3500,0x3f3400,0x3e3501,0x3d3501,0x3d3502,0x3c3503,0x3b3504,0x3b3505,0x3a3505,0x3a3506,0x393507,0x393508,0x383508,0x383509,0x37350a,0x36350b,0x36350c,0x35350c,0x35350d,0x34350d,0x34350e,0x33350f,0x333510,0x323510,0x323611,0x313612,0x313512,0x303613,0x303614,0x2f3614,0x500042f3615,0x500042e3615,0xa00072e3616,0xf000a2d3617,0x14000d2c3618,0x1800102c3619,0x1800102b3619,0x1c00132b361a,0x2000152a361b,0x2300182a361c,0x23001829361c,0x27001a29361d,0x2a001d28361e,0x2e002027361f,0x4f0040273620,0x570047263621,0x440034253621,0x5f004d253622]
  | 41 => #[0x660054243623,0x7b0067243624,0x6e005a233624,0x82006c233625,0x880072223626,0x91007a213727,0x96007d203628,0x980080203728,0xa8008f203729,0x9f00851f3729,0xaf00941f372a,0xbe00a11f372b,0xc400a61e372c,0xca00ab1d372d,0xd800b71d372e,0xe500c21d372f,0xde00bc1c372f,0xeb00c71c3730,0xf700d21c3731,0xf100cc1b3731,0xfd00d61b3732,0x10a00e11b3733,0x11500ea1b3734,0x11000e51a3734,0x11b00ef1a3735,0x12700f81a3736,0x13201011a3737,0x13d010a1a3738,0x13f010d1a3838,0x14801131a3739,0x14a01161a3839,0x155011e1a383a,0x15f01261a383b,0x16a012e1a383c,0x16e01321b383c,0x179013a1b383d,0x18701451c383e,0x18b01491d383e,0x19501501d383f,0x19901541e383f,0x19d01571f383f,0x1a1015b20383f,0x1a4015e21383f,0x1a8016122383f,0x1ac016523383f,0x1b0016824383f,0x1b6016e25393f,0x1ac016825393e,0x1aa016525383e,0x1ae016826383e,0x1b0016b26393e,0x1b2016c27383e,0x1b4016e27393e,0x1b8017228393e,0x1ae016b28393d,0x1b2016f29393d,0x1b601722a393d,0x1ad016c2a393c,0x1b1016f2b393c,0x1b401722c393c,0x1ac016c2c393b,0x1af016f2d393b,0x1aa016c2e393a,0x1ae01702f393a]
  | 42 => #[0x1a5016a2f3939,0x1a9016d303939,0x1a4016a313938,0x19f0168323937,0x1a3016b333937,0x19b0165333936,0x19f0168343936,0x1960162343935,0x19a0166353935,0x1920160353934,0x1960163363934,0x18d015d363933,0x1910161373933,0x189015a373932,0x18d015e383932,0x1850158383931,0x189015c393931,0x1810156393930,0x178014f39392f,0x17c01533a392f,0x174014d3a392e,0x17901513b392e,0x170014b3b392d,0x16d01483c392c,0x16501423c392b,0x16101403d392a,0x159013a3d3929,0x15e013e3e3929,0x15601383e3928,0x14e01313e3927,0x15201363f3927,0x14b012f3f3926,0x14301293f3925,0x1400127403924,0x1380121403923,0x130011a403922,0x12d0118413921,0x1250112413920,0x11e010b41391f,0x116010541391e,0x11b010942391e,0x113010342391d,0x10c00fc42391c,0x10400f642391b,0xfc00ef42391a,0xf500e9423919,0xed00e2423918,0xe600db423917,0xe400da433916,0xdc00d3433915,0xd500cd433914,0xcd00c6433913,0xc600bf433912,0xbf00b8433911,0xb700b2433910,0xb000ab43390f,0xa800a342390f,0xa0009c42390e,0x99009542390d,0x91008e42390c,0x8a008742390b,0x82007f42390a,0x7a0078423909,0x730071423908]
  | 43 => #[0x5f005e413907,0x570056413906,0x4f004e413905,0x470047413904,0x1c001c403902,0x310028313817,0x65005930381a,0x5500492f381a,0x6d00602e381c,0x5e00512d381c,0x7100632d381d,0x7600672c381e,0x8700772c381f,0x7b006b2b381f,0x8b007b2b3820,0x8000702a3820,0x90007f2a3821,0x850074293821,0x950083293822,0x9a0087283823,0xa0008b273824,0xa50090263825,0xab0094253826,0xb00099243827,0xbe00a5243828,0xb6009d233828,0xc400aa233829,0xbc00a2223829,0xca00ae22382a,0xcf00b321382b,0xc800ab20382b,0xd500b720382c,0xdb00bc1f382d,0xe100c01e382e,0xe700c51d382f,0xe000be1c382f,0xed00ca1c3830,0xe600c31b3830,0xf300ce1b3831,0xed00c81a3831,0xf900d31a3832,0x10000d8193833,0x10600dc183834,0x10000d7173834,0x10c00e1173835,0x11300e6163836,0x11000e3163736,0x11900eb153837,0x11700e8153737,0x12300f2153738,0x11d00ec143738,0x12900f6143739,0x12400f1133739,0x13000fb13373a,0x13b010413373b,0x13600ff12373b,0x142010912373c,0x13d010411373c,0x148010d11373d,0x143010810373d,0x14f011110373e,0x15a011a10373f,0x157011710363f,0x14c010e10363e]
  | 44 => #[0x141010510363d,0x146010a11363d,0x13700fe11353c,0x13a010111363c,0x13d010212353c,0x13100f912353b,0x13600fe13353b,0x12b00f513353a,0x12400f0143539,0x11e00ec153538,0x11800e7163537,0x11d00ed173537,0x11100e3173536,0x11700e8183536,0x10b00de183535,0x11100e4193535,0x10300d7193434,0x10b00e01a3534,0xfd00d31a3433,0x10300d91b3433,0xfd00d41c3432,0xf100ca1c3431,0xf700d01d3431,0xf100cc1e3430,0xe500c11e342f,0xec00c81f342f,0xe600c420342e,0xe100bf21342d,0xdb00bb22342c,0xd600b723342b,0xd000b324342a,0xc400a8243429,0xcb00b0253429,0xc600ac263428,0xc400a9263328,0xb7009e263327,0xb2009a273326,0xad0096283325,0xa90093293324,0xa4008f2a3323,0xa0008c2b3322,0x91007f2b3321,0x9b00882c3321,0x8d007b2c3320,0x9700852d3320,0x8900782d331f,0x8500752e331e,0x8100722f331d,0x7100632f331c,0x7e007030331c,0x6e006130331b,0x6a005e31331a,0x69005c31321a,0x66005a323219,0x530049323218,0x510047333217,0x500046343216,0x380030343215,0x4e0046353215,0x380030353214,0x380031363213,0x13000d363212,0x180013373211,0x1e0019383210]
  | 45 => #[0x38320f,0x39320e,0x39320d,0x39310d,0x3a320c,0x3a320b,0x3b310a,0x3b3109,0x3c3108,0x3c3107,0x3d3106,0x3d3105,0x3d3104,0x3e3104,0x3e3103,0x3e3102,0x3f3101,0x3f3100,0x403100,0xf000f403101,0x1b001b403002,0x260026403003,0x310030403004,0x4e004d413005,0x550054413006,0x5d005c413007,0x650063413008,0x6d006a413009,0x75007241300a,0x7d007941300b,0x85008141300c,0x8c008841300d,0x94008f41300e,0x9c009741300f,0x9c0096412f0f,0xa3009d412f10,0xab00a4412f11,0xb300ab412f12,0xba00b2412f13,0xc200b9412f14,0xca00c0412f15,0xd100c6412f16,0xd900cd412f17,0xd300c7402f17,0xda00ce402f18,0xe200d4402f19,0xe900da402e1a,0xea00db402f1a,0xf200e1402f1b,0xf800e7402e1c,0xf200e13f2e1c,0xfa00e73f2e1d,0x10200ee3f2e1e,0x10900f43f2e1f,0x10300ee3e2e1f,0x10b00f53e2e20,0x11300fb3e2e21,0x11500fc3d2e22,0x11d01033d2e23,0x12001043c2e24,0x128010a3c2e25,0x12601083c2d25,0x129010a3b2d26,0x13101103b2d27]
  | 46 => #[0x13901163b2d28,0x13401113a2d28,0x13c01173a2d29,0x13f0119392d2a,0x147011f392d2b,0x142011b382d2b,0x14a0121382d2c,0x146011c372d2c,0x14e0122372d2d,0x1540126372c2e,0x1510124362d2e,0x159012a362d2f,0x1580127362c2f,0x1530123352c2f,0x15b0129352c30,0x15f012b342c31,0x163012d332c32,0x167012f322c33,0x16b0131312c34,0x169012e312b34,0x16f0133302c35,0x17101322f2b36,0x16d012e2e2b36,0x17501342e2b37,0x17101302d2b37,0x17901362d2b38,0x17501322c2b38,0x17e01382c2b39,0x17a01342b2b39,0x17e01362a2b3a,0x17c01332a2a3a,0x17a0133292b3a,0x1800135292a3b,0x17c0131282a3b,0x1810133272a3c,0x17c0130262a3c,0x178012c252a3c,0x1810132252a3d,0x17d012f242a3d,0x17a012b24293d,0x179012b232a3d,0x1820131232a3e,0x17f012d23293e,0x17b012922293e,0x177012621293e,0x172012220293e,0x17c012820293f,0x17701251f293f,0x170011d1e283f,0x17301211e293f,0x16c01191d283f,0x16701161c283f,0x16301121b283f,0x15e010e1a283f,0x15b010a1a273f,0x157010619273f,0x14d00ff19273e,0x14800fb18273e,0x13e00f418273d,0x13500eb17263d,0x12a00e317263c,0x12000dc17263b,0x11500d317263a,0x11100cf17253a]
  | 47 => #[0x10900cb172639,0x10600c7172539,0xfa00be172538,0xee00b5172537,0xe900b1182536,0xdc00a7182535,0xd800a3182435,0xcb0098182434,0xc60095192433,0xb80089192432,0xb200851a2431,0xa300781a2430,0xa8007d1b2330,0x9d00741b242f,0x92006b1c232e,0x81005c1c232d,0x8c00671d232d,0x7a00571d232c,0x8600621e232c,0x7400521e232b,0x6d004d1f232a,0x5600391f2329,0x660048202329,0x4e0033202328,0x47002d202228,0x3e0025212227,0x35001e222226,0x2a0015232225,0x232224,0x1c000b242224,0x242223,0x252222,0x252121,0x262121,0x272120,0x27211f,0x28211e,0x29211d,0x29211c,0x2a211c,0x2a211b,0x2b211a,0x2b201a,0x2b2019,0x2c2019,0x2c2018,0x2d2017,0x2e2016,0x2e2015,0x2f2015,0x2f2014,0x302014,0x302013,0x311f12,0x312012,0x322011,0x321f10,0x331f10,0x331f0f,0x341f0e,0x341f0d,0x351f0d,0x351f0c,0x361f0c]
  | 48 => #[0x361f0b,0x371f0a,0x381f09,0x381f08,0x391e08,0x391e07,0x3a1e06,0x3a1e05,0x3b1e05,0x3b1e04,0x3c1e03,0x3d1e02,0x3d1e01,0x3e1e01,0x3f1e00,0x3f1d00,0x401d00,0xe000e401d01,0x380038411d01,0x390038411d02,0x500050421d03,0x550054421d04,0x630062431d04,0x670066431d05,0x780076441d06,0x7c007a441c07,0x8b0088451c08,0x990095461c09,0x9e0099461c0a,0xaa00a5471c0b,0xaf00a9471c0c,0xb700b0481c0c,0xbb00b4481c0d,0xc700bf491c0e,0xcc00c3491c0f,0xcc00c2491b0f,0xd700cc4a1b10,0xdc00d04a1b11,0xe600d94b1b12,0xeb00dc4b1b13,0xf600e54c1b14,0xfb00e94c1b15,0x10500f14d1b16,0x10900f24d1a17,0x11300fa4e1a18,0x11800fd4e1a19,0x12201044f1a1a,0x12701074f1a1b,0x130010d501a1c,0x135010f501a1d,0x13b0112501a1e,0x13d011251191e,0x143011451191f,0x1480116511920,0x14d0118511921,0x151011b521921,0x156011d521922,0x15b011e521923,0x1600120521924,0x1690123531925,0x167011d531825,0x16c011e531826,0x171011f531827,0x1770120531828]
  | 49 => #[0x17c0121531829,0x17f0122541829,0x184012354182a,0x18a012454182b,0x187011b54172b,0x18d011c54172c,0x192011c54172d,0x197011c54172e,0x19c011c54172f,0x199011354162f,0x1a1011d541730,0x1a40113541631,0x1a90113541632,0x1ab0113531633,0x1b00113531634,0x1ad0109531534,0x1b50113531635,0x1b20109531535,0x1b7010a531536,0x1b40109521536,0x1b90109521537,0x1be0109521538,0x1bc0109511538,0x1b800ff511438,0x1bd00ff511439,0x1bf00ff50143a,0x1c200ff4f143b,0x1c000f44e133c,0x1bd00f44d133c,0x1c200f44d133d,0x1bf00f44c133d,0x1c400f44c133e,0x1c100f44b133e,0x1bd00e94b123e,0x1ba00e94a123e,0x1b700e949123e,0x1bc00e949123f,0x1ba00e948123f,0x1b700e947123f,0x1b200de47113f,0x1af00de46113f,0x1ac00de45113f,0x1a400d244103f,0x1a600dd43113f,0x1a100d243103f,0x19e00d242103f,0x19b00d241103f,0x19800d140103f,0x19200d140103e,0x18d00c6400f3e,0x18900c63f0f3e,0x18600c53e0f3e,0x18200c53d0f3e,0x17d00c43d0f3d,0x17900c33c0f3d,0x16f00b83b0e3d,0x16a00b83b0e3c,0x16600b73a0e3c,0x15c00b5390e3b,0x15600aa390d3b,0x15800b4380e3b,0x14c00a9380d3a,0x14800a7370d3a,0x14200a7370d39]
  | 50 => #[0x13e00a5360d39,0x13800a4360d38,0x12c0098350c38,0x1260097350c37,0x1200096350c36,0x11b0094340c36,0x1150093340c35,0x1100090330c35,0x109008f330c34,0xfc0083330b33,0xf60080320b33,0xef007e320b32,0xe20079310b31,0xdb0076310b30,0xd4006d310a30,0xd40074310b2f,0xc50067310a2e,0xbd0063300a2e,0xb5005f300a2d,0xad005c300a2c,0xa50058300a2b,0x93004a30092a,0x8a0045300929,0x800040300928,0x75003a300927,0x6a0033300926,0x5d002b300925,0x4f0022300924,0x400018300824,0x2b000c300823,0x300822,0x300821,0x300820,0x310820,0x31071f,0x31081f,0x31081e,0x31071d,0x31071c,0x32071c,0x32071b,0x32071a,0x320719,0x320718,0x330618,0x330617,0x330616,0x330615,0x340615,0x340614,0x340613,0x350612,0x350611,0x350610,0x360510,0x36050f,0x37050e,0x37050d,0x38050c,0x38050b,0x38040b,0x39040a,0x390409,0x3a0408]
  | 51 => #[0x3a0407,0x3b0407,0x3b0406,0x3b0405,0x3c0405,0x3c0404,0x3d0403,0x3d0303,0x3d0302,0x3e0301,0x3e0300,0x3f0300,0x400300,0x90009400301,0x90008400201,0x380038410302,0x380038410303,0x4f004f420203,0x4f004f420204,0x610061430205,0x610061430206,0x700070440206,0x700070440207,0x7d007d450208,0x7e007d450209,0x7d007d450109,0x89008946010a,0x89008946010b,0x94009447010b,0x94009447010c,0x9e009e48010d,0x9e009e48010e,0xa800a849010e,0xa800a849000f,0xb100b14a010f,0xb100b14a0110,0xb900b94b0011,0xb900b94b0012,0xc200c24c0013,0xca00ca4d0014,0xca00ca4d0015,0xd100d14e0015,0xd100d14e0016,0xd900d94f0016,0xd900d94f0017,0xe000e0500018,0xe000e0500019,0xe700e751001a,0xed00ed52001a,0xed00ed52001b,0xf400f453001c,0xf400f453001d,0xfa00fa54001e,0x100010055001f,0x1060106560020,0x1060106560021,0x10c010c570022,0x1120112580023,0x1180118590024,0x1180118590025,0x11d011d5a0026,0x12301235b0027,0x12801285c0028,0x12801285c0029]
  | 52 => #[0x12d012d5d0029,0x12d012d5d002a,0x13201325e002a,0x13201325e002b,0x13801385f002c,0x13801385f002d,0x13d013d60002d,0x13d013d60002e,0x141014161002f,0x1410141610030,0x1460146620030,0x1460146620031,0x14b014b630032,0x1500150640033,0x1500150640034,0x1540154650035,0x1540154650036,0x1590159660036,0x1590159660037,0x15e015e670038,0x15e015e670039,0x15e015e67003a,0x162016268003a,0x162016268003b,0x162016268003c,0x162016268003d,0x162016268003e,0x162016268003f,0x15e015e67003f,0x159015966003f,0x13201325e013c,0x12d012d5d013b,0x12801285c013a,0x12301235b013a,0x12301235b0139,0x11d011d5a0239,0x11d011d5a0238,0x1180118590238,0x1120112580238,0x1120112580237,0x10c010c570236,0x125010c570336,0x1240106560336,0x1060106560235,0x1240106560335,0x1230100550335,0x1230100550334,0x12200fa540334,0x12100fa540333,0x12000f4530333,0x11f00f4530332,0x13700f4530432,0x13500ed520432,0x13300ed520431,0x12f00e7510430,0x12c00e0500430,0x12a00e050042f,0x12500d94f042e,0x12300d94f042d,0x11f00d14e042d,0x12c00d14e052d,0x12500ca4d052c,0x12300ca4d052b,0x11f00c24c052b]
  | 53 => #[0x11c00c24c052a,0x11900c24c0529,0x11500b94b0529,0x11d00b94b0629,0x11600b14a0628,0x11200b14a0627,0x10e00b14a0626,0x10a00a8490626,0x10600a8490625,0xfe009e480624,0xf50094470623,0xf10094470622,0xf70094470722,0xee0089460721,0xe90089460720,0xe0007d45071f,0xdb007d45071e,0xd7007d45071d,0xd5007144081d,0xd0007144081c,0xc8007044071b,0xcc007144081b,0xc1007043081a,0xbc0070430819,0xb70070430818,0xb0006f420818,0xab006f420817,0xa6006e420816,0xa90078420916,0xa30077420915,0x960070410914,0x90006e410913,0x8b006c410912,0x85006a410911,0x800067410910,0x75005e400910,0x6f005b40090f,0x69005740090e,0x6b005b400a0e,0x640056400a0d,0x5e0052400a0c,0x57004d400a0b,0x500048400a0a,0x3c00343f0a0a,0x32002c3f0a09,0x2700223f0a08,0x2900243f0b08,0x1c00183f0b07,0x3f0a06,0x3f0b06,0x3f0b05,0x3f0b04,0x3f0b03,0x3f0b02,0x3f0b01,0x51004d410d07,0x560051410d08,0x5c0056410d09,0x62005b410d0a,0x74006b420d0b,0x7b0071420e0c,0x800075420e0d,0x850077420d0e,0x8f0082430e0e]
  | 54 => #[0x950085430e0f,0x9a0089430e10,0xa0008c430e11,0xad0096440e12,0xb20099440e13,0xb3009c440f13,0xc000a5450f14,0xc500a8450f15,0xca00aa450f16,0xd000af460f16,0xd600b1460f17,0xdb00b3460f18,0xe600b9470f19,0xeb00ba470f1a,0xf500bf480f1b,0xf700c548101b,0xfc00c748101c,0x10600cb49101d,0x10b00cc49101e,0x11000ce4a101e,0x11500cf4a101f,0x11e00d14b1020,0x12600da4b1121,0x12a00db4c1121,0x12d00d24c1022,0x12f00dc4c1122,0x13800dd4d1123,0x13d00dd4d1124,0x14100de4e1124,0x14600de4e1125,0x14f00de4f1126,0x15600e94f1227,0x15a00e9501227,0x15f00e9501228,0x16700ea511229,0x16b00ed521229,0x16f00ed52122a,0x17400ed52122b,0x17800f453122b,0x17c00f453122c,0x18000fa54122c,0x18500fa54122d,0x18700fa54132d,0x18b010055132d,0x18f010055132e,0x193010656132e,0x197010656132f,0x19f010c571330,0x1a20112581330,0x1a70112581331,0x1af0118591332,0x1b20118591432,0x1b9011d5a1433,0x1c101235b1434,0x1c801285c1435,0x1d0012d5d1436,0x1d201325e1436,0x1da01325e1537,0x1e201385f1538,0x1e4013d601538,0x1e9013d601539,0x1eb0141611539,0x1f3014161163a,0x1f6014662163a]
  | 55 => #[0x1f2014662153a,0x1fd014b63163b,0x1ff015064163b,0x204015064163c,0x206015465163c,0x20a015465173c,0x20e015465173d,0x20d015966163d,0x210015966173d,0x213015e67173d,0x217015e67173e,0x219016268173e,0x21d016268183e,0x21f016669183e,0x224016669183f,0x226016b6a183f,0x22a016b6a193f,0x22c016f6b193f,0x22f016f6b1a3f,0x22b016f6b1a3e,0x22e016f6b1b3e,0x229016f6b1b3d,0x21d016b6a1b3b,0x1ec015f631e33,0x1e4015f621e32,0x1dc015e611e31,0x1d4015d601e30,0x1cf015d601e2f,0x1c901625f1f2e,0x1c101615e1f2d,0x1b8015e5d1f2c,0x1b0015c5c1f2b,0x1ab015b5c1f2a,0x1a201585b1f29,0x19b01595a2028,0x1910150591f27,0x1930155592027,0x18a0150582026,0x185014e582025,0x17c0149572024,0x1730144562023,0x16a013e552022,0x165013c552021,0x15c0136542020,0x15d0138542120,0x154013253211f,0x14b012b52211e,0x145012752211d,0x13c012051211c,0x132011950211b,0x12901114f211a,0x123010e4f2119,0x120010b4e2219,0x11a01074e2218,0x11000fe4d2217,0x10b00fa4d2216,0x10000f14c2215,0xf600e84b2214,0xeb00df4a2213,0xe500da4a2212,0xda00d0492211,0xda00d1492311,0xbd00b647230e,0xab00a646230c]
  | 56 => #[0x9d009945230b,0x97009445230a,0x890086442309,0x730071432407,0x3f2500,0x3c2506,0x3c2507,0x3b2508,0x3a260a,0x3a250b,0x3a260b,0x39260d,0x39260e,0x38260f,0x382610,0x22001b382611,0x1a0013372612,0x390031372613,0x3b0033372713,0x4f0045372714,0x5f0055372715,0x6d0062372716,0x6d0061362717,0x7a006d362718,0x870079362719,0x92008336271a,0x9d008d36271b,0xa8009636271c,0xb2009f36271d,0xb400a136281d,0xbe00aa36281e,0xc800b236281f,0xc000ab35281f,0xd100ba362820,0xda00c2362821,0xdd00c3352822,0xe300c9362822,0xec00d1362823,0xf500d8362824,0xff00e1362925,0x10800e8362926,0x10600e6362826,0x11100ef362927,0x11900f5362928,0x1270101372929,0x12f010737292a,0x137010d37292b,0x13f011337292c,0x144011738292c,0x14c011d38292d,0x14d011f382a2d,0x1550125382a2e,0x153012238292e,0x15a0129392a2e,0x161012e392a2f,0x1690134392a30,0x175013c3a2a31,0x17d01413a2a32,0x188014a3b2a33,0x19301523c2a34,0x19501553c2b34,0x19d01593c2b35,0x19b01563c2a35,0x1a0015c3d2b35]
  | 57 => #[0x1a801613d2b36,0x1ab01643e2b36,0x1b301683e2b37,0x1b6016b3f2b37,0x1be016f3f2b38,0x1c80175402b39,0x1cd017b412c39,0x1d4017f412c3a,0x1d2017b412b3a,0x1d70181422c3a,0x1de0185422c3b,0x1e10187432c3b,0x1e40189442c3b,0x1eb018d442c3c,0x1ee018f452c3c,0x1f50192452c3d,0x1f80194462c3d,0x1fc0199472d3d,0x1fa0196472c3d,0x1ff019b482d3d,0x206019e482d3e,0x20901a0492d3e,0x20b01a24a2d3e,0x20e01a44b2d3e,0x21501a64b2d3f,0x21701a84c2d3f,0x21a01aa4d2d3f,0x22101b14f2e3f,0x22301b3502e3f,0x22601b4512e3f,0x22801b6522e3f,0x22b01b7532e3f,0x22d01bc532f3f,0x22601b9532f3e,0x22401b5532e3e,0x22901bb542f3e,0x22b01bc552f3e,0x22401ba552f3d,0x22701bb562f3d,0x22001b9562f3c,0x22301bb572f3c,0x21e01bc57303b,0x22101be58303b,0x21a01bb58303a,0x21601ba593039,0x21001b7593038,0x20901b5593037,0x20c01b65a3037,0x20501b45a3036,0x20101b45a3135,0x1fa01b15a3134,0x1f401ad5a3133,0x1ee01aa5a3132,0x1e701a75a3131,0x1e101a45a3130,0x1d8019e59312f,0x1d2019a59312e,0x1cb019759312d,0x1cd019959322d,0x1c6019559322c,0x1bf018f59312b,0x1c0019159322b,0x1bd018f58322b,0x1b7018b58322a]
  | 58 => #[0x1b10187583229,0x1ab0183583228,0x1a1017c573227,0x19b0178573226,0x1920170563225,0x18c016c563224,0x1820165553223,0x17c0160553222,0x176015c553221,0x1730158543221,0x16e0155543320,0x168015154331f,0x15e014953331e,0x158014453331d,0x14e013c52331c,0x148013752331b,0x13e012e51331a,0x12e0121503318,0x12401174f3317,0x11e01134f3316,0x11401094e3315,0x10300fb4d3313,0xf300ec4c3411,0xe800e24b3410,0xb900b648340b,0x8b0089453407,0x8d0077243625,0x93007d233626,0x9c0084223727,0xa00087213628,0xa20089213728,0xb10097213729,0xb7009c20372a,0xc600a920372b,0xd300b520372c,0xcc00ae1f372c,0xd900b91f372d,0xe600c41f372e,0xec00c91e372f,0xf800d41e3730,0x10400de1e3731,0xfe00d81d3731,0x10a00e21d3732,0x11500ec1d3733,0x12100f51d3734,0x12c00fe1d3735,0x13701071d3736,0x14101101d3737,0x14c01181d3738,0x14e011b1d3838,0x15601201d3739,0x15801231d3839,0x163012b1d383a,0x16d01331d383b,0x17101371e383b,0x17b013e1e383c,0x18501451e383d,0x18901491f383d,0x18d014d20383d,0x197015420383e,0x19b015721383e,0x1b4016b25383f,0x1b7016f26383f,0x1bb017227383f]
  | 59 => #[0x1be017528383f,0x1c2017829383f,0x1c4017b29393f,0x1bf01782a393e,0x1bd01752a383e,0x1c2017b2b393e,0x1c4017b2c383e,0x1c6017e2c393e,0x1c1017b2d393d,0x1c4017e2e393d,0x1bf017c2f393c,0x1c3017f30393c,0x1c6018231393c,0x1be017c31393b,0x1c1017f32393b,0x1bc017d33393a,0x1c0018034393a,0x1b8017a343939,0x1bb017d353939,0x1b30178353938,0x1b7017b363938,0x1ae0175363937,0x1b20178373937,0x1ae0176383936,0x1a90173393935,0x1a1016e393934,0x1a501713a3934,0x19d016b3a3933,0x1a0016f3b3933,0x19901693b3932,0x19c016c3c3932,0x19401673c3931,0x198016a3d3931,0x19001643d3930,0x189015e3d392f,0x18c01623e392f,0x185015c3e392e,0x181015a3f392d,0x17901543f392c,0x176015240392b,0x16e014c40392a,0x16a014a413929,0x1620144413928,0x15f0141423927,0x157013b423926,0x1500135423925,0x1540139433925,0x14c0133433924,0x145012d433923,0x13d0127433922,0x1360121433921,0x13a0125443921,0x133011f443920,0x12b011944391f,0x124011244391e,0x11d010c44391d,0x115010644391c,0x10e010044391b,0x10700f944391a,0xff00f3443919,0xf800ed443918,0xf100e6443917,0xea00e0443916,0xe200d9443915]
  | 60 => #[0xdb00d3443914,0xd400cc443913,0xcd00c6443912,0xc500bf443911,0xbe00b9443910,0xb700b244390f,0xb000ac44390e,0xa800a443390e,0xa1009d43390d,0x9a009743390c,0x93009043390b,0x8c008943390a,0x6c006a423907,0x650064423906,0x5e005d423905,0x1d0014303817,0x4000362e381a,0x4c00402c381c,0x5200452b381d,0x68005a2b381e,0x6e005f2a381f,0x730063293820,0x790068283821,0x7f006d273822,0x90007d273823,0x850072263823,0x960082263824,0x8b0077253824,0x9c0086253825,0x91007c243825,0xa1008b243826,0x980082233826,0xa70090233827,0xad0095223828,0xb3009a213829,0xba009f20382a,0xc000a41f382b,0xc600a91e382c,0xcc00ae1d382d,0xd300b31c382e,0xd900b81b382f,0xdf00bd1a3830,0xe600c2193831,0xf300cd193832,0xf900d2183833,0x13f010612363c,0x13b010314353b,0x13500ff15353a,0x12f00fa163539,0x13400ff173539,0x12900f6173538,0x12300f2183537,0x12800f7193537,0x11d00ee193536,0x12200f31a3536,0x11c00ef1b3535,0x10f00e21b3434,0x11700eb1c3534,0x10f00e41d3433,0x11400e91e3433,0x10900e01e3432,0xfd00d61e3431,0x10400dc1f3431,0xfe00d8203430]
  | 61 => #[0xf900d421342f,0xff00da22342f,0xf300d022342e,0xfa00d623342e,0xee00cc23342d,0xf400d224342d,0xe900c924342c,0xe400c525342b,0xea00cb26342b,0xdf00c126342a,0xda00be273429,0xd500ba283428,0xd300b8283328,0xcf00b5293327,0xc300aa293326,0xca00b12a3326,0xbe00a72a3325,0xc600ae2b3325,0xba00a32b3324,0xc200ab2c3324,0xb600a02c3323,0xb2009d2d3322,0xa500922d3321,0xae009a2e3321,0xa1008f2e3320,0xaa00982f3320,0x9d008c2f331f,0xa7009530331f,0x9a008a30331e,0x97008731331d,0x89007b31331c,0x94008532331c,0x86007932331b,0x84007733331a,0x82007633321a,0x800074343219,0x720067343218,0x620058343217,0x700066353217,0x6f0065363216,0x600057363215,0x5f0057373214,0x4e0047373213,0x390033373212,0x4f0048383212,0x3b0035383211,0x50004a393211,0x3e0039393210,0x25002039320f,0x42003d3a320f,0x2c00273a320e,0x3a320d,0x3a310d,0x1500113b320c,0x3b320b,0x3c310a,0x3c3109,0x3d3108,0x3d3107,0x3e3105,0x3f3102,0x3b003a403005,0x440043403006,0x4e004c403007]
  | 62 => #[0x570055403008,0x60005e403009,0x69006640300a,0x72006e40300b,0x7a007740300c,0x83007e40300d,0x8b008640300e,0x93008e40300f,0x93008d402f0f,0x9b0095402f10,0xa3009c402f11,0xab00a4402f12,0xa2009b3f2f12,0xab00a23f2f13,0xb300aa3f2f14,0xbb00b13f2f15,0xc300b93f2f16,0xcc00c03f2f17,0xc400b83e2f17,0xcc00c03e2f18,0xd500c73e2f19,0xdc00cd3e2e1a,0xd600c73d2f1a,0xde00ce3d2f1b,0xe500d43d2e1c,0xee00db3d2e1d,0xef00dc3c2e1e,0xf800e33c2e1f,0xfa00e43b2e20,0x10200eb3b2e21,0x10a00f23b2e22,0x10400ec3a2e22,0x10d00f33a2e23,0x10f00f4392e24,0x11800fb392e25,0x11100f4382d25,0x11900fb382d26,0x1220101382d27,0x11c00fc372d27,0x1250103372d28,0x1280105362d29,0x130010b362d2a,0x12b0106352d2a,0x134010d352d2b,0x137010f342d2c,0x1400115342d2d,0x13b0111332d2d,0x1410115332c2e,0x13e0113322d2e,0x1470119322d2f,0x1450117322c2f,0x1400112312c2f,0x1490119312c30,0x14d011b302c31,0x14801162f2c31,0x151011d2f2c32,0x155011f2e2c33,0x150011b2d2c33,0x15901212d2c34,0x152011a2c2b34,0x15d01232c2c35,0x15f01222b2b36,0x15b011e2a2b36,0x16401252a2b37]
  | 63 => #[0x15f0121292b37,0x1640123282b38,0x1680125272b39,0x16d0128262b3a,0x1660120252a3a,0x1690124252b3a,0x16b0123242a3b,0x167011f232a3b,0x1700125232a3c,0x16b0121222a3c,0x167011d212a3c,0x16c0120202a3d,0x16501181f293d,0x168011c1f2a3d,0x17101221f2a3e,0x16a011b1e293e,0x16501171d293e,0x16101131c293e,0x16a011a1c293f,0x16601161b293f,0x16101121a293f,0x15a010a19283f,0x155010618283f,0x150010217283f,0x14800f916273f,0x13e00f216273e,0x13900ee15273e,0x12e00e615273d,0x12500dd14263d,0x11a00d514263c,0x12000da15263c,0x11400d215263b,0x10f00cc14263b,0x10900c915263a,0xff00bf14253a,0xfd00c0152639,0xf900bc152539,0xed00b2152538,0xe000a8152537,0xe700af162537,0xdb00a4162536,0xcd009a162535,0xd500a1172535,0xd1009c172435,0xc30091172434,0xbd008d182433,0xa9007d192431,0x6c006b431d06,0x90008c451c09,0xc000b8481c0e,0xc600bc481c0f,0xc500bc481b0f,0xd100c6491b10,0xd600ca491b11,0xe100d34a1b12,0xf100e04b1b14,0xf600e44b1b15,0x10000ec4c1b16,0x10400ee4c1a17,0x10900f14c1a18,0x10e00f54d1a18,0x11300f94d1a19,0x11900fc4d1a1a,0x12201034e1a1b]
  | 64 => #[0x12801054e1a1c,0x12d01084e1a1d,0x131010c4f1a1d,0x136010f4f1a1e,0x135010b4f191e,0x13a010e4f191f,0x14001104f1920,0x14501124f1921,0x1490115501921,0x14e0117501922,0x1530119501923,0x159011b501924,0x15e011d501925,0x15c0117501825,0x165011b511826,0x16a011c511827,0x170011d511828,0x175011e511829,0x17a011f51182a,0x17f012051182b,0x17d011851172b,0x183011951172c,0x188011a51172d,0x18d011a51172e,0x192011b51172f,0x18d011150162f,0x194011a501730,0x198011b511730,0x1970112501631,0x19c0112501632,0x1a20112501633,0x1a70112501634,0x1a401124f1634,0x1a101084f1534,0x1a901124f1635,0x1a601094f1535,0x1a801084e1536,0x1ae01094e1537,0x1b001084d1538,0x1ac00fe4d1438,0x1b100ff4d1439,0x1af00fe4c1439,0x1b400fe4c143a,0x1b100fe4b143a,0x1b600fe4b143b,0x1b300fe4a143b,0x1b100f449133c,0x1af00f348133c,0x1b400f348133d,0x1b100f347133d,0x1b600f347133e,0x1b300f346133e,0x1af00e946123e,0x1ac00e845123e,0x1a900e844123e,0x1ae00e844123f,0x1ab00e843123f,0x1a800e742123f,0x1a000dc41113f,0x19d00dc40113f,0x19a00db3f113f,0x19400d13f103f,0x19600db3e113f,0x19100d03e103f]
  | 65 => #[0x18d00d03d103f,0x18a00cf3c103f,0x18600ce3b103f,0x18000ce3b103e,0x17700c23a0f3e,0x17300c1390f3e,0x16f00c0380f3e,0x16a00c0380f3d,0x16600be370f3d,0x15b00b3360e3d,0x15600b2360e3c,0x15100b1350e3c,0x14700ae340e3b,0x14100a4340d3b,0x14200ac330e3b,0x13600a1330d3a,0x131009f320d3a,0x12b009e320d39,0x126009c310d39,0x11f009a310d38,0x113008e300c38,0x10d008c300c37,0x106008a300c36,0x10000872f0c36,0xf900852f0c35,0xf200832f0c34,0xdd00732e0b33,0xd600702e0b32,0xce006d2e0b31,0xbe00652d0b30,0xb6005b2d0a30,0xb600612d0b2f,0xa500532d0a2e,0x9b004f2d0a2d,0x9200492d0a2c,0x8700442d0a2b,0x7200342d092a,0x65002c2d0929,0x5700242d0928,0x47001b2d0927,0x32000f2d0926,0x2d0925,0x2d0924,0x2d0824,0x2d0823,0x2e0823,0x2e0822,0x2e0821,0x2e0820,0x2e071f,0x2f081f,0x2f081e,0x2f071d,0x2f071c,0x30071c,0x30071b,0x30071a,0x310719,0x310718,0x310618,0x310617,0x320617,0x320616,0x320615]
  | 66 => #[0x330614,0x330613,0x340612,0x340611,0x340610,0x350510,0x35050f,0x36050e,0x36050d,0x37050c,0x37050b,0x38040a,0x390408,0x3c0403,0x7d007d450207,0x890089460109,0x9e009e48010c,0xb900b94b0110,0xc200c24c0012,0xca00ca4d0013,0xe000e0500017,0xe700e7510019,0xf400f453001b,0xfa00fa54001d,0x100010055001e,0x106010656001f,0x10c010c570021,0x1120112580022,0x1180118590023,0x11d011d5a0025,0x12301235b0026,0x14b014b630033,0x1500150640035,0x1540154650037,0x1590159660038,0x1590159660039,0x159015966003a,0x159015966003b,0x15e015e67003b,0x15e015e67003c,0x159015966003c,0x15e015e67003d,0x159015966003d,0x159015966003e,0x14b014b63003f,0x12301235b013c,0x11d011d5a013c,0x118011859013b,0x118011859013a,0x112011258013a,0x10c010c57013a,0x10c010c570139,0x1060106560239,0x1060106560238,0x1000100550238,0xfa00fa540237,0xf400f4530236,0x12100f4530336,0xf400ed520235,0x11f00ed520335,0x11d00e7510334,0x11b00e0500334,0x11a00e0500333,0x11700d94f0332]
  | 67 => #[0x12d00d94f0432,0x12a00d14e0432,0x12800d14e0431,0x12600d14e0430,0x12300ca4d0430,0x12000ca4d042f,0x11d00c24c042f,0x11b00c24c042e,0x11700b94b042e,0x11500b94b042d,0x11d00b14a052d,0x11a00b14a052c,0x11300a849052b,0x11000a849052a,0x108009e480529,0x111009e480629,0x1080094470628,0x1050094470627,0xfc0089460626,0xf80089460625,0xf40089460624,0xef007d450624,0xeb007d450623,0xe10070440622,0xe70070440722,0xe30070440721,0xd90063430720,0xd4006343071f,0xcf006343071e,0xc9006342071e,0xc4006342071d,0xc9007042081d,0xc4007042081c,0xbb006342071b,0xb8006e41081b,0xb3006e41081a,0xae006d410819,0xa00069400818,0x9b0068400817,0x950067400816,0x98006e400916,0x93006c400915,0x8d006a400914,0x870067400913,0x7c005f3f0913,0x75005b3f0912,0x6f00573f0911,0x6800533f0910,0x61004e3f090f,0x5a004a3f090e,0x5c004d3f0a0e,0x5400473f0a0d,0x4d00413f0a0c,0x44003b3f0a0b]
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
  k < 4342 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4320 : ∀ i : Fin 22, validPacked (4320+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4342) : validPacked i := by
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
  have hh := validCert_4320 ⟨i-4320,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,0,128⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050004000400030002000200010000,0x170016001600150015001400130013001200110010000f000e000d000d000c,0x25002400230023002200210020001f001e001e001d001c001b001a00190018,0x2f002f002e002e002d002c002c002c002b002a002900280028002700270026,0x3c003c003b003a003900380037003600350034003400330032003100310030,0x4600450044004400430043004300420042004000410040003f003e003d003d,0x50004f004f004f004e004d004c004b004a0049004900490048004800470046,0x58005700560056005600550055005500530053005400530052005100510050,0x5c005c005c005c005c005b005a005a005a0059005900590059005800580058,0x600060005f005f005f005e005e005e005e005e005d005e005e005d005d005c,0x64006400630062006200620061006100610060006000600060006000600060,0x6c006c006b006a006a006a006a006900690068006700660066006500650064,0x750075007500740074007300720071007100710070006f006f006e006d006d,0x810080007f007e007d007c007c007b007b007a007900780078007700760076,0x8e008d008c008b008a00890088008700860085008500840084008300820081,0x9b009a0099009800970096009500940093009200920091009100900090008f,0xa800a800a700a600a500a400a400a300a200a100a0009f009f009e009d009c,0xb600b500b400b300b200b100b000af00ae00ad00ad00ac00ab00ab00aa00a9,0xc200c100c000c000bf00be00be00bd00bc00bb00ba00ba00b900b800b800b7,0xce00cd00cc00cb00cb00ca00c900c900c800c700c700c600c500c400c300c2,0xda00d900d800d800d700d600d500d400d400d300d200d200d100d000d000cf,0xe400e300e300e200e200e100e100e000df00df00de00de00dd00dc00dc00db,0xee00ee00ed00ed00ec00eb00ea00ea00e900e900e800e700e600e500e500e5,0xf700f700f600f600f500f400f400f300f300f200f200f200f100f000ef00ef,0x10101000100010000ff00fe00fd00fc00fb00fa00fa00fa00f900f800f800f8,0x10b010b010b010a010901070108010701060105010501050104010301030102,0x1120112011101110111011001100110010f010f010e010d010d010c010c010c,0x119011801180118011701170117011601160116011501140114011301130113,0x11f011e011e011e011d011d011d011d011c011c011c011b011a011a01190119,0x12801270126012501250125012401240123012301220122012201210120011f,0x13101300130012f012f012e012d012d012c012c012c012b012b012a01290128,0x13a013901390138013701370137013601360135013501340134013401330132,0x1440143014301420142014101410140013f013f013f013e013d013d013c013b,0x150014f014e014d014c014b014b014a01490149014801480147014601450144,0x15c015c015b015a015901580158015701560156015501540154015301520151,0x16a016a01690168016701660165016401630162016201610160015f015e015d,0x1770177017601750174017301730173017201710170016f016e016d016c016b,0x1860185018401830182018101800180017f017e017d017c017b017a01790178,0x19401930192019201910190018f018e018d018c018b018b018a018901880187,0x1a101a0019f019e019d019c019c019b019b019a019901980197019601960195,0x1ac01ab01ab01aa01a901a801a801a701a701a601a601a501a501a401a301a2,0x1b601b601b501b401b401b301b301b201b101b001af01ae01ae01ad01ad01ad,0x1bd01bd01bc01bc01bc01bb01bb01bb01ba01ba01ba01b901b801b701b701b7,0x1c201c101c101c101c001c001c001c001bf01bf01bf01bf01be01be01be01bd,0x1c701c601c601c601c601c401c501c401c401c301c301c301c301c301c301c2,0x1cc01cc01cb01cb01cb01ca01ca01ca01ca01c901c901c901c801c801c801c8,0x1d501d401d401d301d301d301d201d201d101cf01d001cf01ce01cd01cd01cc,0x1de01dd01dd01dd01dc01db01da01da01da01d901d901d801d701d701d601d6,0x1e901e801e701e701e601e501e401e301e301e201e101e101e001df01df01de,0x1f501f401f401f301f201f101f101f001ef01ee01ed01ed01ec01eb01eb01ea,0x20001ff01fe01fe01fd01fc01fb01fb01fa01fa01f901f901f801f801f701f6,0x20b020a02090209020802070207020602060205020502040203020302020201,0x215021502140214021302120212021102100210020f020f020e020d020d020c,0x22102200220021f021e021e021d021c021c021b021a02190218021702170216,0x22e022e022d022c022b022a0229022802270226022602250224022302230222,0x23a02390239023802370237023602350234023302320232023102300230022f,0x24502440244024302420241024102400240023f023e023e023d023c023c023b,0x253025202510250024f024e024d024d024c024b024a02490248024702470246,0x25f025e025d025c025b025b025a025a02590259025802580257025602550254,0x26a026902680267026702660266026502650264026402630262026102610260,0x273027202720272027102710270026f026f026e026e026e026d026c026b026b,0x27b027b027b027a027902790279027802770277027702760275027402740274,0x2800280028002800280027f027f027e027e027e027d027d027d027c027c027b,0x281028102810281028102810281028102810281028102810281028002800280,0x280028002800281028102810281028102810281028102810281028102810281,0x287028602860285028502850284027e027e0283028302800280028202800280,0x28c028c028c028b028b028a028a028a028a0289028902890288028702870287,0x29802970297029602950295029402930293029202910290028f028e028e028d,0x2a202a102a0029f029f029e029e029d029d029c029c029b029b029a02990299,0x2ad02ac02ab02aa02a902a902a802a802a702a702a602a602a502a402a402a3,0x2b802b802b802b702b602b502b502b402b302b202b202b102b002af02af02ae,0x2c502c402c402c302c202c202c102c002c002bf02be02bd02bc02bb02ba02b9,0x2d102d002d002cf02ce02cd02cc02cb02ca02ca02c902c902c802c702c702c6,0x2dc02db02db02da02d902d802d702d602d602d502d402d402d302d202d202d2,0x2e702e602e602e502e402e302e302e202e202e102e002e002df02de02de02dd,0x2f402f302f202f102f002f002ef02ee02ed02ec02eb02ea02e902e902e802e8,0x2fe02fd02fd02fd02fc02fb02fb02fa02fa02f902f902f802f702f602f502f5,0x30a030903080308030703060305030403030303030203020301030002ff02ff,0x313031203120312031103110310030f030f030e030e030e030d030c030b030b,0x31e031d031c031b031b031a0319031903180317031603160315031403140313,0x3260325032503250324032303220322032203210321032003200320031f031e,0x32e032e032d032d032d032d032c032c032b032a032903290328032803270327,0x3330333033303330332033203310331033003300330032f032f032f032f032e,0x33a033903380337033703380337033603360336033503350335033503350334,0x33f033e033d033d033c033c033c033c033b033b033b033b033a033a033a033a,0x3440345034403430343034203420342034103410341034003400340033f033f,0x3510350034f034e034d034c034c034b034b034a034903480348034803470346,0x35c035b035a0359035903580358035703570356035603550354035303530352,0x36a036903680367036603650364036303630362036203610360035f035e035d,0x378037703760375037403740373037203710370036f036e036d036d036c036b,0x3870386038503840383038203810380037f037f037e037d037c037b037a0379,0x3940393039203910390038f038e038d038c038c038c038b038a038903880388,0x3a0039f039f039e039d039c039b039a03990399039803970397039603950395,0x3aa03a903a903a803a803a703a603a603a503a403a403a303a203a203a103a1,0x3b703b603b603b503b403b303b203b103b003af03ae03ad03ad03ac03ab03ab,0x3c103c003c003c003bf03be03be03bd03bc03bb03ba03b903b903b803b803b7,0x3c903c903c803c803c803c703c703c603c603c503c503c503c403c303c203c2,0x3d203d103d103d003d003cf03ce03ce03cd03cc03cb03cb03cb03ca03ca03ca,0x3d703d603d503d503d503d503d403d403d403d403d303d303d303d303d203d2,0x3df03df03de03de03dd03dc03dc03dc03dc03db03da03d903d803d803d703d7,0x3e703e603e503e503e503e403e303e303e303e203e203e203e203e103e003df,0x3ef03ee03ee03ed03ec03ec03eb03eb03eb03ea03ea03e903e803e803e703e7,0x3f703f603f603f503f503f403f403f403f303f303f203f103f003f003ef03ef,0x400040003ff03fe03fe03fe03fd03fc03fc03fb03fa03fa03f903f903f803f8,0x40a040904090408040704070407040604060405040404030403040204010401,0x415041504140413041204120411041104100410040f040e040d040c040b040b,0x420041f041f041e041d041d041c041b041a0419041904180418041704170416,0x42d042c042c042b042a04290428042704270426042504240423042304220421,0x43a0439043904380437043604350434043304330432043104310430042f042e,0x4480447044704460445044504440443044204410440043f043e043d043c043b,0x4570456045504540453045204510450044f044e044d044c044c044b044a0449,0x4660465046404630462046104600460045f045e045d045c045b045a04590458,0x47304720472047104710470046f046e046d046c046c046b046a046904680467,0x47d047c047b047a047a04790479047804780477047604760475047504740474,0x48a048a048904880487048604850484048404830482048104810480047f047e,0x4920492049204910490048f048f048f048f048e048d048c048c048b048b048b,0x49a049904990499049904980497049704960495049504950495049404930493,0x49d049e049d049d049d049d049d049c049c049c049b049b049b049a049a049a,0x4a204a204a204a204a104a104a004a004a004a0049f049f049f049f049e049d,0x4a804a804a704a704a704a604a604a504a504a504a304a404a404a304a204a2,0x4ae04ae04ad04ac04ac04ab04ab04ab04aa04aa04aa04a904a904a904a804a8,0x4b704b704b604b604b504b404b404b304b204b204b104b004b004af04af04ae,0x4c304c204c204c104c004bf04bf04be04bd04bc04bb04bb04ba04b904b904b8,0x4ce04cd04cd04cc04cb04ca04c904c804c804c704c704c604c504c504c404c4,0x4d804d704d704d604d604d504d504d404d304d304d304d204d104d004cf04cf,0x4e404e304e304e204e104e004df04df04de04dd04dd04dc04db04da04d904d9,0x4f004ef04ef04ee04ed04ec04ec04eb04ea04e904e804e704e704e604e604e5,0x4fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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

def localPhase1 : Phase := ⟨73,73,0,128⟩
def refs1 : Array ℕ := #[0x4ff04fe04fd04fc04fb00070007000600050004000400030002000200010000,0x50a0509050905080508050705060506050505040503050205010500050004ff,0x517051605150515051405130512051105100510050f050f050e050d050c050b,0x524052305220522052105200520051f051e051d051c051b051a051905190518,0x532053205310530052f052e052d052c052b052a052905280527052605260525,0x53c053b053a053a053905390539053805380536053705360535053405330533,0x54605450545054505440543054205410540053f053f053f053e053e053d053c,0x54e054e054d054d054c054c054c054b054a054a054905480548054705460546,0x5520552055205520552005d0551055105510550054f054f054f054f054f054f,0x555055505530553055305530553055305530553055405530553055205520552,0x63006300630062006200620556055605560555055505550555055505550555,0x6c006c006b006a006a006a006a006800680068006700660066006505570063,0x5590559007505580074007300720071007100710071006f006f006e006e006d,0x56105600080055f007e055e055e055d055d007a055c055b00780078055a0076,0x56c008e056b056a056905680567056600870565056505640564056305620561,0x5770576009a05750098057405730572057105700570056f056f056e056e056d,0x580058000a700a700a5057f057f057e057d00a2057c057b057b057a05790578,0xb600b600b400b300b300b100b0058500ae058405840583058200ab058100a9,0x588058700c000c000bf00be00be00bd00bc058600ba00ba00b900b800b800b7,0x59205910590058f058f058e058d058d00c8058c058c058b00c5058a058900c2,0x59e059d059c059c059b059a0599059805980597059605960595059405940593,0x5a905a805a805a705a705a605a505a405a305a305a205a105a0059f059f059e,0x5b305b305b205b105b005b005af05af05ae05ae05ad05ac05ab05aa05aa05aa,0x5bb05bb05ba05ba05ba05b905b905b805b805b705b705b705b605b505b405b4,0x5c505c405c405c405c305c305c205c105c005bf05be05be05be05bd05bc05bc,0x5d005cf05cf05ce05cd05cd05cc05cb05ca05c905c905c905c805c705c605c6,0x5d805d805d705d705d705d605d505d505d405d405d305d205d205d105d005d0,0x5df05de05de05de05dd05dd05dd05dc05dc05dc05db05da05da05d905d905d9,0x5e505e505e405e405e305e305e205e205e205e205e105e105e005e005df05df,0x5ec05eb05ea05ea05ea05ea05e905e905e905e805e705e705e705e705e605e5,0x5f405f305f305f205f205f205f105f105f005f005ef05ee05ee05ee05ed05ec,0x5fd05fc05fc05fb05fa05fa05fa05f905f905f805f805f705f705f705f605f5,0x608060706070606060606050605060406030603060306020601060005ff05fe,0x61406130612014c061106100610060f060e060e060d060c060b060a06090608,0x15c061c015a015a061b01580158061a01560619061801540617061601520615,0x16a016a062001680167016601650164061f0162016201610160061e015e061d,0x1770177017601750174017301730173017201710170016f016e016d016c016b,0x1860185018401830182018101800180017f017e017d017c017b017a01790178,0x19401930192019201910190018f018e018d018c018b018b018a018901880187,0x1a101a0019f019e019d019c019c019b019b019a019901980197019601960195,0x628062706270626062606250625062406240623062301a50622062101a301a2,0x6320632063106300630062f062f062e062e062d062c062b062b062a062a0629,0x638063806370637063706360636063606350635063506340634063306330633,0x63d063d063d063d063c063c063b063b063a063a063a063a0639063906390638,0x1cc064306430643064306410642064106410640063f063f063f063f063e063d,0x64606450645064506440644064401d001d001d001cd01cd01cd01cd01cc01cc,0x64d064d064d064c064c064b064b064b064a064a064906480648064706460646,0x6550654065406540653065206510651065106500650064f064f064f064e064e,0x65e065d065d065d065c065c065b065a065a0659065806580657065606550655,0x6690669066806670666066506650664066306620662066106600660065f065e,0x672067106700670066f066f066e066e066d066d066c066c066b066b066a066a,0x67e067e067d067d067c067b067a067906790678067806770676067506740673,0x68806880687068706860685068506840683068306820682068106800680067f,0x221069306930692069106910690068f068e068d068d068c068b068a068a0689,0x22e022e022d022c022b022a0229022702270226022606960695069406940222,0x23a069c069c0238069b0237023602360234069a069902320698023002300697,0x6a906a806a806a706a606a506a406a306a206a106a006a0069f069e069e069d,0x6b306b206b206b106b006af06af024e06ae06ad06ad06ac06ab06aa06aa0247,0x6c006bf06bf06be06bd06bc06bb06ba06b906b806b706b606b506b406b406b3,0x6c7026a06c606c6026806c506c506c406c406c306c306c206c206c106c106c0,0x2730272027202720271027102700270026f06ca06ca026e06c906c806c8026c,0x27b027b027b027a027902790279027802770277027702760275027402740274,0x2800280028002800280027f027f027e027e027e027d027d027d027c027c027b,0x281028102810281028102810281028102810281028102810281028002800280,0x280028002800281028102810281028102810281028102810281028102810281,0x288028602860286028602850284027e027e0283028302800280028202800280,0x6d106d006d006cf06cf06ce06cd06cd06cd06cc06cc06cc06cb06cb02880288,0x6db06db06da06d906d806d706d706d606d606d506d406d406d306d306d206d1,0x6e806e706e606e506e406e306e306e206e106e006df06de06dd06dd06dc06dc,0x6f506f406f306f206f106f106f006ef06ee06ed06ec06eb06ea06e906e906e8,0x70207020701070006ff06fe06fe06fd06fc06fb06fb06fa06f906f806f706f6,0x710070f070f070e070d070c070b070a07090708070707060705070407040703,0x2d1071702d002cf02ce02ce071602cb07150715071402c90713071202c70711,0x71b071a071a0719071802d802d702d602d602d502d402d402d302d202d202d2,0x727072607250724072307220722072107210720071f071f071e071d071d071c,0x73407330733073207310730072f072e072d072c072b072a0729072907280728,0x73f073e073d073d073c073b073b073a07390738073807370736073607350735,0x74b074a07490748074707470746074607450744074307430742074207410740,0x757075607550755075407530752075107510750074f074f074e074d074c074c,0x760075f075e075d075d075d075c075c075c075b075b075a0759075907580757,0x767076707660766076607650765076407640764076307620761076107610760,0x76c076c033103310331033103300330076b076b076a076a0769076907690768,0x7700770076f076f076f076f076e076e076e076e076d076d076d076d076c076c,0x776077507740773077307740773077207720772077207710771077107710770,0x77e077d077c077c077a077b077a077a07790779077907780776077607760777,0x78507860785034307840783078307820781078107810780077f077f077e077e,0x3510350034f034e034d034c034c034b034b034a034903480348078703470346,0x35c035b035a0359035903580358035703570356035603550354035303530352,0x36a036903680367036603650364036303630362036203610360035f035e035d,0x378037703760375037403740373037203710370036f036e036d036d036c036b,0x3870386038503840383038203810380037f037f037e037d037c037b037a0379,0x3940788039203910390038f038e038d038c038c038c038b038a038903880388,0x78e078d078d078c039d078b039b039a03990399078a03970397039603950789,0x798079707970796079507940793079307920791079103a30790079003a1078f,0x7a607a507a507a407a307a207a107a0079f079e079d079c079b079a07990799,0x7af07ae07ae07ae07ad07ac07ac07ac07ab07aa07a907a807a807a707a707a6,0x7b907b907b807b807b807b707b707b607b507b407b307b307b207b107b007b0,0x7c207c107c107c007c007bf07be07be07bd07bd07bc07bc07bc07bb07bb07ba,0x7ca07c907c807c807c807c807c707c707c707c607c507c507c407c407c307c3,0x7d207d207d107d107d007d007cf07cf07cf07ce07cd07cc07cb07cb07ca07ca,0x7d807d807d707d707d707d607d607d507d507d507d407d407d407d407d307d3,0x7e107e107e007df07de07de07dd07dc07dc07dc07db07da07da07d907d907d8,0x7e907e907e807e707e707e607e607e607e507e507e407e307e207e207e107e1,0x7f207f207f107f007f007f007ef07ee07ee07ed07ec07ec07eb07eb07ea07ea,0x7fa07fa07fa07f907f807f807f807f707f707f607f507f407f407f407f307f3,0x80508050804080308020802080108010800080007ff07fe07fd07fc07fb07fb,0x81108100810080f080e080d080c080c080b080a080a08090808080708070806,0x81e081d081d081c081b081b081a081908180817081608150814081408130812,0x43a08280828043808270436082608250433082408230822082208210820081f,0x4480447044704460445044504440443044204410829043f043d043d043c043a,0x457082d0455082c0453082b04510450082a044e044e044c044c044b044a0449,0x8310465046504630463046108300830082f045e045d082e045b045a04590459,0x83804720472083704710836046f0835046d08340834046b046b083308320467,0x47d047c047c047a047a04790479083c0478083b04760476083a047508390474,0x48a048a048904880487048604850484048404820482048104810480047f047e,0x83f083f083f04900490083e083e083e083e048e048d083d083d048b048b048b,0x847084508460846084508440843084308430842084208420842084108400840,0x84b084c084b084b084b084b084b084a084a084a084908490849084808470847,0x8500850084f084f084f084f084e084d084d084d084d084d084d084d084c084b,0x856085608560855085508550854085308530853085108520852085108500850,0x85f085f085e085d085c085c085c085b085a085a085908590859085808570856,0x86808680867086708660866086508650864086408630862086108610860085f,0x87108710870086f086e086d086d086c086c086b086a086a0869086908690868,0x87c087b087b087b087a08790879087808780877087608760875087408730872,0x8860885088508840884088308830882088108810880087f087e087e087d087d,0x892089108910890088f088f088e088e088d088c088b088a0889088908880887,0x4f1089d089d089c089b089a089a089908980898089708960896089508940893,0x4fa04fa04f904f804f804f704f604f504f504f404f304f304f204f1]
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

def localPhase2 : Phase := ⟨0,73,128,128⟩
def refs2 : Array ℕ := #[0x8aa08a908a808a808a708a608a508a408a308a208a208a108a008a0089f089e,0x8b608b508b408b308b308b208b108b108b008af08ae08ad08ac08ab08ab08aa,0x8c308c208c108c108c008bf08be08bd08bc08bc08bb08ba08b908b808b808b7,0x8cd08cd08cc08cc08cb08ca08ca08ca08c908c808c708c608c608c508c508c4,0x8da08da08d908d808d708d608d508d408d308d208d208d108d008cf08cf08ce,0x8e308e208e208e208e108e108e108e008e008df08de08de08dd08dc08db08db,0x8ed08eb08ec08eb08ea08e908e908e808e708e608e608e608e508e508e408e3,0x8f608f508f408f408f408f208f308f208f108f008f008f008ef08ee08ee08ed,0x8fb08fb08fa08fa08fa08f908f908f908f908f808f808f808f808f708f608f6,0x8ff08ff08fe08fe08fe08fd08fc08fc08fc08fc08fc08fc08fc08fc08fc08fb,0x90309030902090109010901090109010901090008ff08ff08ff08ff08ff08ff,0x90a090a09090908090809080908090709070906090609050905090509040903,0x913091309130912091209110910090f090f090f090e090d090d090c090b090b,0x91f091e091d091c091b091a091a091909190918091709160916091509140914,0x92b092a0929092809270927092609250924092309220921092109200920091f,0x9390938093709360935093409330932093109300930092f092f092e092d092c,0x9460946094509440943094209410940093f093e093d093c093c093b093b093a,0x9540953095209510950094f094e094d094c094b094b094a0949094909480947,0x960095f095e095e095d095c095c095b095a0959095809580957095609560955,0x96b096a096a0969096909680967096709660965096409630962096109610960,0x97709760975097509740973097309720972097109700970096f096e096d096c,0x9820981098109800980097f097f097e097d097d097c097c097b097a09790978,0x98d098c098b098b098a09890988098809870987098609860985098309840983,0x9980997099609960995099409940993099309920992099209910990098f098e,0x9a209a109a109a109a0099f099f099e099d099c099c099c099b0999099a0999,0x9ad09ac09ac09ab09aa09a909a909a909a809a709a709a709a609a509a409a3,0x9b409b409b309b309b309b209b209b209b109b109b109b009b009ae09af09ae,0x9bb09ba09ba09ba09b909b909b909b809b809b809b709b709b709b609b509b5,0x9c309c209c209c209c109c109c109c109c009c009bf09be09bd09bc09bb09bb,0x9ca09ca09c909c809c809c809c709c709c609c609c509c509c509c409c409c3,0x9d109d109d109d009d009cf09ce09ce09cd09cd09cd09cc09cc09cb09cb09ca,0x9d909d809d809d709d609d609d609d509d509d409d409d309d309d309d209d2,0x9e309e209e209e109e109e009e009df09de09de09de09dd09dc09dc09db09da,0x9ee09ed09ec09eb09ea09e909e909e809e709e709e609e609e509e409e409e3,0x9fa09fa09f909f809f709f609f609f509f409f409f309f209f209f109f009ef,0xa080a080a070a060a050a040a030a020a010a000a0009ff09fe09fd09fc09fb,0xa150a150a140a130a120a100a110a100a0f0a0e0a0e0a0d0a0c0a0b0a0a0a09,0xa240a230a220a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1a0a190a180a170a16,0xa330a320a310a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a280a270a260a25,0xa3f0a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a390a380a370a360a350a350a34,0xa4b0a4a0a4a0a490a480a470a460a450a450a440a440a430a430a420a410a40,0xa540a540a530a520a520a510a510a500a4f0a4e0a4e0a4d0a4d0a4c0a4c0a4c,0xa5c0a5b0a5a0a5a0a5a0a590a590a590a580a580a580a570a560a550a550a55,0xa620a610a610a610a600a600a600a600a5f0a5f0a5f0a5f0a5e0a5e0a5d0a5c,0xa660a650a650a650a650a640a640a640a640a630a630a630a630a630a630a62,0xa6b0a6b0a6a0a6a0a6a0a690a690a690a690a680a680a680a670a670a670a67,0xa750a740a730a720a720a710a700a6f0a6e0a6d0a6d0a6d0a6c0a6c0a6c0a6b,0xa7e0a7d0a7d0a7d0a7c0a7b0a7a0a7a0a7a0a790a790a780a770a770a760a76,0xa870a860a850a850a840a830a830a820a820a820a810a810a800a7f0a7f0a7e,0xa930a920a920a910a900a8f0a8f0a8e0a8d0a8c0a8b0a8b0a8a0a890a890a88,0xa9e0a9d0a9c0a9c0a9b0a9a0a990a990a980a980a970a970a960a960a950a94,0xaa80aa70aa60aa60aa50aa40aa40aa30aa30aa20aa20aa10aa00aa00aa00a9f,0xab20ab20ab10ab10ab00aaf0aaf0aae0aad0aad0aac0aac0aab0aaa0aaa0aa9,0xabe0abd0abd0abc0abb0abb0aba0ab90ab90ab80ab70ab60ab50ab40ab40ab3,0x22e022e022e022c022b022b0ac4022802270ac30ac30ac20ac10ac00ac00abf,0x23a02390239023802370237023602350234023302320232023102300230022f,0x24502440244024302420241024102400240023f023e023e023d023c023c023b,0xace0acd0acc0acb0aca0ac90ac8024d024c0ac70ac6024902480ac502470246,0xada0ad90ad80ad70ad60ad60ad50ad50ad40ad40ad30ad30ad20ad10ad00acf,0xae50ae40ae30ae20ae20ae10ae10ae00ae00adf0adf0ade0add0adc0adc0adb,0x28c0aee0aed0aed0aec0aec0aeb0aea0aea0ae90ae90ae90ae80ae70ae60ae6,0xaf70af70af70af60af50af50af50af40af30af30af30af20af10af00af00aef,0xafc0afc0afc0afc0afc0afb0afb0afa0afa0afa0af90af90af90af80af80af7,0xafe0afe0afe0afe0afe0afe0afe0afd0afd0afe0afd0afd0afd0afc0afc0afc,0xaff0aff0aff0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe,0xb050b040b040b030b030b020b010b010b010b000b000aff0aff0aff0aff0aff,0xb0a0b0a0b0a0b090b090b080b080b080b080b070b070b070b060b050b050b05,0xb160b150b150b140b130b130b120b110b110b100b0f0b0e0b0d0b0c0b0c0b0b,0xb1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b1a0b190b190b180b170b17,0xb2b0b2a0b290b280b270b270b260b260b250b250b240b240b230b220b210b20,0xb370b370b370b360b350b340b330b320b310b300b300b2f0b2e0b2d0b2d0b2c,0xb440b430b420b410b400b400b3f0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b390b38,0xb500b4f0b4f0b4e0b4d0b4c0b4b0b4a0b490b490b480b480b470b460b460b45,0xb5a0b590b590b580b570b560b560b550b550b540b530b530b520b510b510b51,0xb660b650b650b640b630b620b610b600b600b5f0b5e0b5e0b5d0b5c0b5c0b5b,0xb730b720b710b700b6f0b6e0b6d0b6d0b6c0b6b0b6a0b690b680b680b670b67,0xb7e0b7d0b7c0b7c0b7b0b7a0b7a0b790b790b780b780b770b760b750b740b74,0xb8a0b890b880b880b870b860b850b840b830b830b820b820b810b800b7f0b7f,0xb940b930b920b920b910b910b910b900b900b8f0b8f0b8f0b8e0b8d0b8c0b8b,0xb9f0b9e0b9d0b9c0b9c0b9b0b9a0b9a0b990b980b970b970b960b950b950b94,0xba80ba70ba60ba60ba50ba40ba30ba30ba30ba20ba20ba10ba10ba10ba00b9f,0xbb10bb00baf0baf0baf0baf0bae0bae0bad0bac0bac0bac0bab0bab0baa0ba9,0xbb60bb60bb50bb50bb40bb40bb40bb40bb30bb30bb30bb20bb20bb20bb20bb1,0xbbc0bbb0bba0bba0bba0bba0bba0bb90bb90bb90bb80bb80bb80bb80bb80bb7,0xbc20bc10bc10bc00bbe0bbf0bbe0bbe0bbd0bbd0bbd0bbd0bbc0bbc0bbc0bbc,0xbc80bc80bc80bc70bc70bc60bc50bc50bc40bc40bc40bc30bc30bc30bc20bc2,0xbd20bd10bd10bd00bcf0bce0bce0bcd0bcd0bcc0bcb0bca0bca0bca0bc90bc9,0xbde0bdd0bdc0bdb0bdb0bda0bda0bd90bd90bd80bd70bd60bd50bd40bd40bd3,0xbeb0bea0be90be80be70be60be50be40be40be30be30be20be10be00bdf0bdf,0xbfa0bf90bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bee0bed0bec,0xc090c080c070c060c050c040c030c020c010c010c000bff0bfe0bfd0bfc0bfb,0xc170c160c150c140c130c120c110c100c0f0c0f0c0e0c0d0c0c0c0b0c0a0c0a,0xc240c230c220c210c200c1f0c1e0c1d0c1c0c1c0c1b0c1a0c1a0c190c180c18,0xc2e0c2d0c2d0c2c0c2c0c2b0c2a0c2a0c290c280c280c270c260c260c250c25,0xc3a0c390c390c380c370c360c350c350c340c330c320c310c310c300c2f0c2f,0xc450c440c430c430c420c410c410c400c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3a,0xc4d0c4d0c4c0c4c0c4c0c4b0c4b0c4a0c4a0c490c480c480c470c460c460c46,0xc580c570c560c550c550c540c540c540c530c520c510c500c500c4f0c4e0c4e,0xc5d0c5c0c5b0c5b0c5b0c5b0c5a0c5a0c5a0c5a0c590c590c590c590c580c58,0xc650c650c640c640c630c620c620c620c620c610c600c5f0c5e0c5e0c5d0c5d,0xc6d0c6c0c6c0c6b0c6b0c6a0c690c690c690c680c680c680c680c670c660c65,0xc760c750c750c740c730c730c720c720c720c710c700c6f0c6e0c6e0c6d0c6d,0xc7e0c7d0c7d0c7c0c7c0c7b0c7a0c7a0c790c790c790c780c770c770c760c76,0xc870c870c860c850c850c850c840c830c830c820c810c810c800c800c7f0c7f,0xc910c900c900c8f0c8d0c8e0c8d0c8c0c8c0c8b0c8b0c8a0c8a0c890c880c88,0xc990c990c990c980c970c970c960c960c950c950c940c940c930c930c920c92,0xca60ca50ca50ca40ca30ca20ca10ca00c9f0c9e0c9e0c9d0c9d0c9c0c9b0c9a,0xcb30cb20cb20cb10cb00caf0cae0cad0cad0cac0cab0caa0ca90ca90ca80ca7,0xcc00cbf0cbf0cbe0cbd0cbc0cbb0cba0cb90cb90cb80cb70cb70cb60cb50cb4,0xccf0cce0ccd0ccc0ccb0ccb0cca0cc90cc80cc70cc60cc50cc40cc30cc20cc1,0xcde0cdd0cdc0cdb0cda0cd90cd80cd70cd60cd50cd40cd30cd30cd20cd10cd0,0xcec0ceb0cea0ce90ce80ce70ce60ce60ce50ce40ce40ce30ce20ce10ce00cdf,0xcf70cf60cf60cf50cf50cf40cf40cf30cf20cf10cf10cf00cef0cee0cee0ced,0xd010d000cff0cfe0cfe0cfd0cfd0cfc0cfc0cfb0cfa0cfa0cf90cf90cf80cf8,0xd0b0d0b0d0a0d0a0d090d080d080d070d070d060d050d040d040d030d030d02,0xd120d120d120d110d100d0f0d0f0d0f0d0f0d0e0d0e0d0d0d0d0d0c0d0c0d0c,0xd180d170d170d170d170d160d160d160d150d140d140d140d140d130d130d13,0xd1a0d1a0d1a0d1a0d1a0d1a0d1a0d190d190d190d190d190d190d180d180d18,0xd1d0d1d0d1d0d1d0d1c0d1c0d1c0d1c0d1c0d1c0d1b0d1b0d1b0d1b0d1a0d1a,0x4a804a804a704a704a704a604a604a504a504a504a304a304a304a30d1d0d1d,0xd1f0d1f04ad0d1e0d1e04ab04ab04ab04aa04aa04aa04a904a904a904a804a8,0xd290d280d270d270d260d250d250d240d230d230d220d210d210d200d200d1f,0xd370d360d360d350d340d330d320d310d300d2f0d2e0d2e0d2d0d2c0d2b0d2a,0xd440d430d420d410d400d3f0d3e0d3d0d3d0d3c0d3b0d3a0d390d390d380d38,0xd4f0d4e0d4e0d4d0d4d0d4c0d4b0d4a0d490d490d490d480d470d460d450d45,0xd5d0d5c0d5b0d5a0d590d580d570d570d560d550d540d530d520d510d500d50,0xd6a0d690d690d680d670d660d650d640d630d620d610d600d600d5f0d5f0d5e,0x89e089e0d760d760d750d740d740d730d720d710d700d6f0d6e0d6d0d6c0d6b]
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

def localPhase3 : Phase := ⟨73,73,128,128⟩
def refs3 : Array ℕ := #[0xd7a0d790d780d780d7708a608a508a408a308a208a208a108a008a0089f089e,0xd860d850d840d830d830d820d810d810d800d7f0d7e0d7d0d7c0d7b0d7b0d7a,0xd930d920d910d910d900d8f0d8e0d8d0d8c0d8c0d8b0d8b0d8a0d890d880d87,0xda00d9f0d9e0d9e0d9d0d9c0d9c0d9b0d9a0d990d980d970d960d950d950d94,0xdae0dae0dad0dac0dab0daa0da90da80da70da60da50da40da30da20da20da1,0xdb70db60db60db60db50db50db50db40db40db30db20db20db10db00daf0daf,0xdc10dbf0dc00dbf0dbe0dbd0dbd0dbc0dbb0dba0dba0dba0db90db90db80db7,0xdca0dca0dc90dc90dc80dc80dc70dc60dc50dc40dc30dc30dc30dc20dc10dc1,0xdd00dd00dcf0dcf0dcf0dce0dce0dce0dce0dcd0dcc0dcc0dcc0dcc0dcb0dcb,0xdd30dd30dd20dd20dd20dd20dd10dd10dd10dd10dd10dd10dd10dd00dd00dd0,0x902090209020901090109010dd50dd50dd50dd40dd30dd30dd30dd30dd30dd3,0x90a090a0909090809080908090809060906090609060905090509050dd60902,0xdd80dd809130dd7091209110910090f090f090f090f090d090d090c090c090b,0xde00ddf091e0dde091c0ddd0ddd0ddc0ddc09180ddb0dda091609160dd90914,0xde9092b0de809290de70de70de60de509250de40de30de20de20de10de10de0,0xdf50df40df30df209360df109340df00def0dee0dee0ded0ded0dec0deb0dea,0xdfe0dfe0945094509430dfd0dfc0dfb0dfa093f0df90df80df80df70df70df6,0x9540954095209510951094f094e0e03094c0e020e020e010e0009490dff0947,0xe060e05095e095e095d095c095c095b095a0e04095809580957095609560955,0xe0f0e0e0e0e0e0d0e0d0e0c0e0b0e0b09660e0a0e090e0809620e070e070960,0xe1b0e1a0e190e190e180e170e170e160e160e150e140e140e130e120e110e10,0xe270e260e260e250e250e240e230e220e210e210e200e1f0e1e0e1d0e1c0e1b,0xe320e310e300e2f0e2e0e2e0e2d0e2d0e2c0e2c0e2b0e2b0e2a0e280e290e28,0xe3c0e3b0e3a0e3a0e3a0e390e390e380e380e370e370e370e360e350e340e33,0xe460e450e450e450e440e440e440e430e420e410e400e400e400e3f0e3e0e3d,0xe510e500e500e4f0e4e0e4e0e4d0e4d0e4c0e4b0e4b0e4b0e4a0e490e480e47,0xe590e590e580e580e580e570e560e560e550e550e550e540e540e530e520e51,0xe5e0e5d0e5d0e5d0e5c0e5c0e5c0e5b0e5b0e5b09bc09bc09bc09bb0e5a0e5a,0xe660e660e650e650e640e640e630e630e630e630e620e610e600e5f0e5e0e5e,0xe6c0e6c0e6b0e6b0e6b0e6b0e6a0e6a0e6a0e690e680e680e680e680e670e66,0xe720e720e720e710e710e710e700e700e6f0e6f0e6e0e6d0e6d0e6d0e6d0e6c,0xe7a0e790e790e780e770e770e770e760e760e750e750e740e740e740e730e73,0xe850e840e840e830e830e820e820e810e800e800e800e7f0e7e0e7d0e7c0e7b,0x9ed0e8f0e8e09ea0e8d0e8c0e8c0e8b0e8a0e8a0e890e880e870e860e860e85,0x9fa0e9609f809f80e9509f609f60e9409f40e930e9209f20e9109f009f00e90,0xa080a080e990a060a050a040a030a020e980a000a0009ff09fe09fc09fc0e97,0xa150a150a140a130a120a100a110a100a0f0a0e0a0e0a0d0a0c0a0b0a0a0a09,0xa240a230a220a210a200a1f0a1e0a1e0a1d0a1c0a1b0a1a0a190a180a170a16,0xa330a320a310a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a280a270a260a25,0xa3f0a3f0a3e0a3d0a3c0a3b0a3b0a3a0a3a0a390a380a370a360a350a350a34,0xea10ea00ea00e9f0e9f0e9e0e9d0e9c0e9c0e9b0e9b0a430e9a0a410a410a40,0xeaa0eaa0ea90ea80ea80ea70ea70ea60ea60ea50ea50ea40ea40ea30ea30ea2,0xeb10eb00eaf0eaf0eaf0eae0eae0eae0ead0ead0ead0eac0eac0eab0eab0eab,0xeb70eb70eb70eb70eb60eb60eb50eb50eb40eb40eb40eb40eb30eb30eb20eb1,0xa6b0ebc0ebc0ebc0ebc0ebb0ebb0ebb0ebb0eba0eb90eb90eb90eb90eb80eb7,0xebf0ebe0ebe0ebe0ebd0ebd0ebd0a6d0a6d0a6d0a6c0a6c0a6c0a6c0a6b0a6b,0xec70ec70ec60ec50ec50ec40ec40ec30ec20ec10ec10ec00ec00ec00ebf0ebf,0xecf0ece0ece0ece0ecd0ecc0ecb0ecb0ecb0eca0eca0ec90ec90ec90ec80ec8,0xed80ed70ed70ed70ed60ed60ed50ed40ed40ed30ed20ed20ed10ed00ecf0ecf,0xee30ee30ee20ee10ee00edf0edf0ede0edd0edc0edc0edb0eda0eda0ed90ed8,0xeeb0eeb0eea0eea0ee90ee90ee80ee80ee70ee70ee60ee60ee50ee50ee40ee4,0xef60ef60ef50ef50ef40ef30ef20ef10ef10ef00ef00eef0eee0eed0eed0eec,0xf000f000eff0eff0efe0efd0efd0efc0efb0efb0efa0efa0ef90ef80ef80ef7,0xabe0f0b0f0b0f0a0f090f090f080f070f060f050f050f040f030f020f020f01,0x22e022e022e022c022b022b0ac4022702270ac30ac30f0e0f0d0f0c0f0c0abf,0x23a069c069c0238069b0237023602360234069a069902320698023002300697,0x6a906a806a806a706a606a506a406a306a206a106a006a0069f069e069e069d,0xf150f140f140f130f120f110f11024e06ae0f100f1006ac06ab0f0f06aa0247,0xf220f210f210f200f1f0f1e0f1d0f1c0f1b0f1a0f190f180f170f160f160f15,0xf290ae50f280f280ae30f270f270f260f260f250f250f240f240f230f230f22,0x28c0aee0aed0aed0aec0aec0aeb0aeb0aea0f2c0f2c0ae90f2b0f2a0f2a0ae7,0xaf70af70af70af60af50af50af50af40af30af30af30af20af10af00af00aef,0xafc0afc0afc0afc0afc0afb0afb0afa0afa0afa0af90af90af90af80af80af7,0xafe0afe0afe0afe0afe0afe0afe0afd0afd0afe0afd0afd0afd0afc0afc0afc,0xaff0aff0aff0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe0afe,0xb060b040b040f2d0f2d0b020b010b010b010b000b000aff0aff0aff0aff0aff,0xf340f330f330f320f320f310f300f300f300f2f0f2f0f2f0f2e0f2e0b060b06,0xf3e0f3e0f3d0f3c0f3b0f3a0f3a0f390f390f380f370f370f360f360f350f34,0xf4a0f490f490f480f470f460f460f450f440f430f420f410f400f400f3f0f3f,0xf580f570f560f550f540f540f530f520f510f500f4f0f4e0f4d0f4c0f4b0f4a,0xf660f660f650f640f630f620f610f600f5f0f5e0f5e0f5d0f5c0f5b0f5a0f59,0xf750f740f730f720f710f700f6f0f6e0f6d0f6c0f6b0f6a0f690f680f680f67,0xb500f7c0b4f0b4e0b4d0b4d0f7b0b4a0f7a0f7a0f790b480f780f770b460f76,0xf800f7f0f7f0f7e0f7d0b560b560b550b550b540b530b530b520b510b510b51,0xf8d0f8c0f8b0f8a0f890f880f870f860f860f850f840f840f830f820f820f81,0xf990f980f980f970f960f950f940f940f930f920f910f900f8f0f8f0f8e0f8e,0xfa40fa30fa20fa20fa10fa00fa00f9f0f9e0f9d0f9d0f9c0f9b0f9b0f9a0f9a,0xfb00faf0fae0fad0fac0fac0fab0fab0faa0fa90fa80fa80fa70fa70fa60fa5,0xfbc0fbb0fba0fba0fb90fb80fb80fb70fb70fb60fb50fb50fb40fb30fb20fb1,0xfc50fc40fc30fc20fc20fc20fc10fc10fc10fc00fc00fbf0fbe0fbe0fbd0fbc,0xfcd0fcc0fcb0fcb0fcb0fca0fca0fc90fc90fc90fc80fc70fc60fc60fc60fc5,0xfd40bb50fd30fd30fd30fd30fd20fd20fd10fd10fd00fd00fcf0fcf0fcf0fce,0xfd80fd80fd70fd70fd70fd70fd60fd60fd60fd60fd50fd50fd50fd50bb50fd4,0xfdd0fdc0fdb0fdb0fdb0fdb0fdb0fda0fda0fda0fda0fd90fd90fd90fd90fd8,0xfe50fe40fe40fe30fe10fe20fe10fe10fe00fe00fe00fdf0fdd0fdd0fdd0fde,0xfed0fed0fed0bc70fec0feb0fea0fe90fe80fe80fe80fe70fe60fe60fe50fe5,0xbd20bd10bd10bd00bcf0bce0bce0bcd0bcd0bcc0bcb0bca0bca0fee0bc90bc9,0xbde0bdd0bdc0bdb0bdb0bda0bda0bd90bd90bd80bd70bd60bd50bd40bd40bd3,0xbeb0bea0be90be80be70be60be50be40be40be30be30be20be10be00bdf0bdf,0xbfa0bf90bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bee0bed0bec,0xc090c080c070c060c050c040c030c020c010c010c000bff0bfe0bfd0bfc0bfb,0xc170c150c150c140c130c120c110c100c0f0c0f0c0e0c0d0c0c0c0b0c0a0c0a,0xff40ff30ff20ff10c200c1e0c1e0c1d0c1c0c1c0ff00c1a0c1a0c190c180fef,0xffe0ffd0ffd0ffc0ffb0ffa0ff90ff90ff80ff70ff70c270ff60ff60c250ff5,0x100b100a100a100910081007100610061005100410031002100110000fff0fff,0x101510141013101310121011101110111010100f100f100e100e100d100c100b,0x101e101e101d101d101d101c101c101b101a1019101810181017101610161016,0x102810271026102610261025102510251024102410231022102210211020101f,0x1030102f102e102e102e102e102d102d102d102c102b102b102a102a10291029,0x1038103810371037103610361035103510351034103310321031103110301030,0x10401040103f103e103e103d103c103b103b103b103a103a103a103a10391039,0x1048104810471046104510451045104410441044104310421042104110411040,0x10501050104f104e104e104d104c104c104b104b104b104a1049104910481048,0x1058105810581057105710571056105510551054105310531052105210511051,0x106010601060105f105d105e105d105c105c105b105b105a105a105a10591059,0x1068106810681067106610661065106510641064106310631062106210611061,0x10751074107410731072107110701070106f106e106e106d106c106b106a1069,0x1082108110811080107f107f107e107d107c107b107a10791078107810771076,0xcc0108c108c0cbe108b0cbc108a10890cb91088108710861086108510841083,0xccf0cce0ccd0ccc0ccb0ccb0cca0cc90cc80cc7108d0cc50cc30cc30cc20cc0,0xcde10900cdc0cdc0cda108f0cd80cd7108e0cd50cd50cd30cd30cd20cd10cd0,0x10940ceb0ceb0ce90ce90ce71093109310920ce40ce410910ce20ce10ce00ce0,0x109a0cf60cf610990cf510980cf410970cf2109610960cf00cf0109510950ced,0xd010d000d000cfe0cfe0cfd0cfd109e0cfc109d0cfa0cfa109c0cf9109b0cf8,0xd0b0d0b0d0a0d0a0d090d080d080d070d070d050d050d040d040d030d030d02,0x10a110a110a10d100d1010a010a010a010a00d0e0d0e109f109f0d0c0d0c0d0c,0x10a710a510a610a610a510a410a410a410a410a310a310a310a310a210a210a2,0x10ab10ab10ab10ab10ab10ab10ab10aa10aa10aa10a910a910a910a810a710a7,0x10ac10ac04a504a504a504a504a504a304a304a304a304a304a304a310ab10ab,0x856085608560855085508550854085308530853085108510851085110ac10ac,0x10af10af085e10ae10ad085c085c085b085a085a085908590859085808570856,0x10b910b810b710b710b610b610b510b510b410b410b310b210b110b110b010af,0x10c410c410c310c210c110c010bf10be10be10bd10bc10bc10bb10bb10ba10b9,0x10d010cf10ce10ce10cd10cc10cc10cb10cb10ca10c910c910c810c710c610c5,0x10db10da10da10d910d910d810d710d610d510d510d410d310d210d210d110d1,0x10e910e810e710e610e510e510e410e410e310e210e110e010df10de10dd10dc,0xd6b10f510f510f410f310f210f110f010ef10ef10ee10ed10ed10ec10eb10ea,0x89e089e0d760d760d750d740d740d730d720d710d700d6f0d6e0d6d0d6c0d6b]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    by_cases hcut1 : φ ≤ ((73:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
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
    · have hR1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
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
  · have hR0_g : γ ∈ Icc ((128:ℝ)*(Real.pi/2048)) ((256:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((73:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((0:ℝ)*(Real.pi/2048)) ((73:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL1_p hR0_g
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
    · have hR1_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1_p hR0_g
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
