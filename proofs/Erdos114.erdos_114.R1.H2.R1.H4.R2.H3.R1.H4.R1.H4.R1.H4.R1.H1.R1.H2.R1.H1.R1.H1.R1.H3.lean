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
  | 0 => #[0x3f2200,0x402200,0xe000e402301,0x1a0019402302,0x240024402303,0x2e002d402304,0x380037402305,0x41003f402306,0x4a0048402307,0x520050402308,0x5b0059402409,0x64006140240a,0x78007441240b,0x7f007b41240c,0x87008141240d,0x8e008841240e,0x9e009742240f,0xa5009d422410,0xac00a3422411,0xb400aa422512,0xc100b6432413,0xc200b7432513,0xc900bd432514,0xcf00c3432515,0xdc00ce442516,0xe300d4442517,0xea00d9442518,0xef00df452518,0xf600e4452519,0xfc00e945251a,0x10800f346251b,0x10900f546261b,0x10f00fa46261c,0x11a010347261d,0x121010847261e,0x125010c48261e,0x12c011148261f,0x1320116482620,0x13d011e492621,0x14701264a2622,0x14801284a2722,0x14f012d4a2723,0x15901354b2724,0x163013c4c2725,0x16901404c2726,0x17301484d2727,0x17d014e4e2728,0x18301524e2729,0x18801584f2829,0x18e015b4f282a,0x196015f50272b,0x198016250282b,0x19e016550282c,0x1a1016851282c,0x1a7016b51282d,0x1aa016e52282d,0x1b0017152282e,0x1b4017353282e,0x1ba017653282f,0x1c3017c542830,0x1c70181552930,0x1cd0184552931,0x1d70189562932,0x1df018e572933]
  | 1 => #[0x1e80192582934,0x1f10196592935,0x1fc019e5a2a36,0x1fd019b5b2936,0x20401a25b2a37,0x20d01a55c2a38,0x21001a75d2a38,0x21601a85d2a39,0x21801aa5e2a39,0x21e01ab5e2a3a,0x22101ac5f2a3a,0x22301b15f2b3a,0x22b01b4602b3b,0x22d01b5612b3b,0x23401b7612b3c,0x23601b8622b3c,0x23e01ba632b3d,0x24001bb642b3d,0x24801c1642c3e,0x24b01c2652c3e,0x24d01c3662c3e,0x25501c5672c3f,0x25701c5682c3f,0x25901cb682d3f,0x25c01cc692d3f,0x25e01cc6a2d3f,0x25a01d16a2e3e,0x25401d06a2e3d,0x24e01cf6a2e3c,0x24d01d2692f3c,0x24701d1692f3b,0x24101d0692f3a,0x23f01cf682f3a,0x23901cd682f39,0x23101ca672f38,0x23201ce673038,0x22c01cc673037,0x22a01cb663037,0x22401c9663036,0x21e01c6663035,0x21b01c5653035,0x21301c1643034,0x20d01be643033,0x20401ba633032,0x20601bd633132,0x1fd01b8623131,0x1fc01b5623031,0x1f701b5623130,0x1f401b3613130,0x1ee01b061312f,0x1eb01ae60312f,0x1e501ab60312e,0x1dd01a55f312d,0x1d701a25f312c,0x1d4019f5e312c,0x1ce019c5e312b,0x1cb01995d312b,0x1c501965d312a,0x1bc01905c3129,0x1bd01925c3229,0x1b4018b5b3228,0x1ab01845a3227,0x1a501805a3226,0x1a2017d593226]
  | 2 => #[0x19c0179593225,0x1920172583224,0x18d016e583223,0x189016b573223,0x1830167573222,0x1800164563222,0x17a015f563221,0x1700157553220,0x168015154331f,0x15d014753321e,0x15e014953331e,0x158014453331d,0x14e013c52331c,0x148013752331b,0x144013351331b,0x13e012e51331a,0x13a012a50331a,0x1340125503319,0x13001214f3319,0x12a011c4f3318,0x11f01134e3317,0x11a010e4e3316,0x10f01044d3315,0x10400fb4c3314,0xfe00f54c3313,0xf900f14b3413,0xf300ec4b3412,0xe800e14a3311,0xe800e14a3411,0xdc00d6493410,0xd600d149340f,0xd000cb48340f,0xca00c548340e,0xbd00b947340d,0xb700b447340c,0xaa00a746340b,0xa400a246340a,0x960094453409,0x870085443408,0x810080443407,0x70006f433406,0x6b006a433505,0x5e005d423505,0x570057423404,0x520051423503,0x400040413503,0x3a003a413502,0xf000f403501,0x403500,0x3f3500,0x3e3500,0x3e3501,0x3e3502,0x3d3503,0x3d3504,0x3c3505,0x3b3506,0x3b3507,0x3a3508,0x3a3608,0x3a3609,0x39360a,0x39360b,0x39360c]
  | 3 => #[0x38360d,0x38360e,0x37360f,0x373610,0x363611,0x21001c363612,0x3f0039363613,0x400038353614,0x55004d353615,0x66005d353616,0x75006b353617,0x77006d343618,0x78006e343718,0x86007b343719,0x94008734371a,0xa0009334371b,0xac009e34371c,0xa3009533371c,0xae00a033371d,0xba00aa33371e,0xc500b433371f,0xd000bd333720,0xda00c7333721,0xe400d0333722,0xee00d8333723,0xf800e1333724,0x10100e9333725,0x10b00f1333726,0x11600fb333827,0x11f0103333828,0x11e0101333728,0x128010a333829,0x131011233382a,0x13a011933382b,0x13f011e34382b,0x148012534382c,0x150012c34382d,0x159013334382e,0x15e013735382e,0x166013e35382f,0x16f0144353830,0x17b014f363831,0x1830155363832,0x18c015b363833,0x190015f373833,0x1980165373834,0x1990167373934,0x1a50170383935,0x1a4016e383835,0x1ae0176383936,0x1b10179393936,0x1b9017f393937,0x1bd01823a3937,0x1c501873a3938,0x1c8018a3b3938,0x1d001903b3939,0x1d401933c3939,0x1db01983c393a,0x1df019b3d393a,0x1e701a03d393b,0x1ea01a23e393b,0x1ed01a53f393b,0x1f501aa3f393c,0x1f801ac40393c]
  | 4 => #[0x20001b140393d,0x20201b341393d,0x20401b6413a3d,0x20701b8423a3d,0x20501b542393d,0x21101bf433a3e,0x21401c1443a3e,0x21601c3453a3e,0x22001c9463a3f,0x22301cb473a3f,0x22501cd483a3f,0x22801cf493a3f,0x22a01d14a3a3f,0x22d01d34b3a3f,0x22f01d54c3a3f,0x23201d74d3a3f,0x23401d94e3a3f,0x22d01d54e3a3e,0x23001d74f3a3e,0x23101da4f3b3e,0x23401dc503b3e,0x23201d9503a3e,0x22f01da513b3d,0x23101dc523b3d,0x22a01d8523b3c,0x22d01da533b3c,0x22601d6533b3b,0x22801d8543b3b,0x22101d4543b3a,0x22401d6553b3a,0x21d01d3553b39,0x21601cf553b38,0x21801d1563b38,0x21101cd563b37,0x20a01c9563b36,0x20401c5563b35,0x20601c7573b35,0x1ff01c3573b34,0x1f901bf573b33,0x1f201ba573b32,0x1eb01b6573b31,0x1e401b2573b30,0x1de01ae573b2f,0x1df01af573c2f,0x1d801ab573c2e,0x1d001a5573b2d,0x1d101a6573c2d,0x1c8019f563c2c,0x1c00199563b2b,0x1c1019a563c2b,0x1bb0196563c2a,0x1b40191563c29,0x1ae018c563c28,0x1a40184553c27,0x19e0180553c26,0x197017b553c25,0x18d0173543c24,0x187016e543c23,0x1810169543c22,0x1770160533c21,0x170015b533c20,0x1660153523c1f,0x160014e523c1e,0x15a0149523c1d]
  | 5 => #[0x1560145513c1d,0x1500140513c1c,0x14a013b513c1b,0x1450137503c1b,0x13f0131503c1a,0x139012c503c19,0x13501284f3c19,0x12f01234f3c18,0x12401194e3c17,0x11e01144e3c16,0x113010a4d3c15,0x10d01054d3c14,0x10200fa4c3c13,0xfc00f54c3c12,0xf700f04b3c12,0xf100ea4b3c11,0xe500df4a3c10,0xdf00da4a3c0f,0xd900d4493c0f,0xd300ce493c0e,0xcd00c9493c0d,0xc000bd483c0c,0xb400b1473c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x820081443c07,0x7c007b443c06,0x6b006b433c05,0x660065433c04,0x580057423c04,0x520052423c03,0x3a003a413c02,0x380038413c01,0x403c00,0x3f3c00,0x3e3c01,0x3d3c01,0x3d3c02,0x3c3c03,0x3b3c04,0x3b3c05,0x3a3c05,0x3a3c06,0x393c07,0x393c08,0x383c08,0x383c09,0x373c0a,0x363c0b,0x363c0c,0x353c0c,0x353c0d,0x343c0d,0x30002343c0e,0xa0007333c0f,0x11000c333c10,0x11000c323c10,0x170010323c11,0x1d0015313c12,0x230018303c13,0x28001c303c14]
  | 6 => #[0x28001c2f3c14,0x2d00202f3c15,0x2d00202e3c15,0x3100232e3c16,0x3600262d3c17,0x3a00292c3c18,0x3e002c2c3c19,0x3e002c2b3c19,0x42002f2b3c1a,0x4600312a3c1b,0x4900342a3c1c,0x490034293c1c,0x4d0036293c1d,0x500039283c1e,0x53003b273c1f,0x600051273c20,0x670057263c21,0x590048253c21,0x6f005e253c22,0x760064243c23,0x890076243c24,0x7d006a233c24,0x8f007b233c25,0x960081223c26,0x9d0087213c27,0xa4008c203c28,0xb3009b203c29,0xaa00921f3c29,0xba00a01f3c2a,0xc800ad1f3c2b,0xce00b21e3c2c,0xd500b71d3c2d,0xe200c31d3c2e,0xef00ce1d3c2f,0xe900c81c3c2f,0xf500d31c3c30,0x10200de1c3c31,0xfc00d81b3c31,0x10800e31b3c32,0x11400ed1b3c33,0x12000f71b3c34,0x11a00f21a3c34,0x12600fb1a3c35,0x13101051a3c36,0x13d010e1a3c37,0x14801171a3c38,0x15301201a3c39,0x15d01281a3c3a,0x16801311a3c3b,0x17201391a3c3c,0x17001361a3b3c,0x177013d1b3c3c,0x17f01421b3b3d,0x18101451b3c3d,0x18d014e1c3b3e,0x19101511d3b3e,0x19b01581d3b3f,0x19f015c1e3b3f,0x1a3015f1f3b3f,0x1a70163203b3f,0x1ab0166213b3f,0x1ae016a223b3f,0x1b2016d233b3f,0x1b60170243b3f]
  | 7 => #[0x1ba0174253b3f,0x1b0016d253b3e,0x1b40170263b3e,0x1b80174273b3e,0x1bb0177283b3e,0x1b20170283b3d,0x1b60174293b3d,0x1ba01772a3b3d,0x1b101712a3b3c,0x1af016e2a3a3c,0x1b401742b3b3c,0x1b301712b3a3c,0x1b601752c3a3c,0x1ad016e2c3a3b,0x1b101722d3a3b,0x1ac016f2e3a3a,0x1b001722f3a3a,0x1a7016c2f3a39,0x1ab016f303a39,0x1a6016d313a38,0x1a1016a323a37,0x1a5016d333a37,0x19c0167333a36,0x1a0016b343a36,0x1980164343a35,0x19c0168353a35,0x1930162353a34,0x1970165363a34,0x18f015f363a33,0x1930163373a33,0x18a015c373a32,0x18e0160383a32,0x186015a383a31,0x18a015e393a31,0x1820157393a30,0x17a0151393a2f,0x178014f39392f,0x17e01553a3a2f,0x176014f3a3a2e,0x17901513b392e,0x170014b3b392d,0x16d01483c392c,0x16501423c392b,0x16101403d392a,0x159013a3d3929,0x15e013e3e3929,0x15601383e3928,0x14e01313e3927,0x15201363f3927,0x14b012f3f3926,0x14301293f3925,0x1400127403924,0x1380121403923,0x130011a403922,0x12d0118413921,0x1250112413920,0x11e010b41391f,0x115010441381e,0x11b010942391e,0x113010342391d,0x10b00fb42381c,0x10300f542381b,0xfc00ee42381a,0xf400e8423819]
  | 8 => #[0xed00e1423818,0xe500da423817,0xe300d9433816,0xdc00d3433815,0xd400cc433814,0xcd00c5433813,0xc600bf433812,0xbe00b8433811,0xb700b1433810,0xaf00aa43380f,0xa800a342380f,0xa0009c42380e,0x98009542380d,0x90008d42370c,0x91008d42380c,0x89008642380b,0x81007f42370a,0x7a0078423709,0x730071423708,0x5f005d413707,0x570055413706,0x4f004e413705,0x470047413704,0x400040413703,0x270027403703,0x1c001c403702,0xf000f403701,0x403700,0x3f3700,0x3f3701,0x3e3702,0x3e3703,0x3d3704,0x3d3605,0x3c3606,0x3c3607,0x3b3607,0x3b3608,0x3a360a,0x363610,0x353612,0x343613,0x21001a343614,0x23001c333615,0x200018333515,0x23001b323516,0x43003a323517,0x27001f313517,0x46003c313518,0x4a003f303519,0x5f005430351a,0x4e00432f351a,0x6300572f351b,0x67005a2e351c,0x57004a2d351c,0x6b005d2d351d,0x7000612c351e,0x8100712c351f,0x7500652b351f,0x8600752b3520,0x7a00692a3520,0x8a00782a3521,0x7d006b293421,0x8f007c293522]
  | 9 => #[0x940080283523,0x92007e283423,0x980082273424,0x9d0087263425,0xa2008b253426,0xa8008f243427,0xb6009c243428,0xad0094233428,0xbc00a0233429,0xb30098223429,0xc100a522342a,0xc700a921342b,0xbf00a120342b,0xcc00ad20342c,0xca00ab20332c,0xd200b21f342d,0xd600b41e332e,0xdc00b81d332f,0xd400b11c332f,0xe200bc1c3330,0xdb00b61b3330,0xe800c11b3331,0xe100ba1a3331,0xee00c51a3332,0xf400ca193333,0xfa00ce183334,0xf400c8173334,0xfe00d0173235,0x10000d3173335,0x10600d7163336,0x10400d4163236,0x11000de163237,0x10a00d9153237,0x11600e3153238,0x11000dd143238,0x11c00e7143239,0x11700e2133239,0x12300eb13323a,0x12e00f513323b,0x12900f012323b,0x12600ec12313b,0x13200f512313c,0x12d00f111313c,0x13800fa11313d,0x13300f510313d,0x13e00fe10313e,0x13c00fa10303e,0x147010310303f,0x14400ff102f3f,0x13900f7102f3e,0x13600f3102e3e,0x12a00ea102e3d,0x12f00ef112e3d,0x12400e6112e3c,0x12900eb122e3c,0x11d00e2122e3b,0x11a00de122d3b,0x12000e3132d3b,0x11400da132d3a,0x10e00d6142d39,0x10800d2152d38,0x10200ce162d37,0x10800d3172d37,0xfc00ca172d36]
  | 10 => #[0xf900c6172c36,0xff00cc182c36,0xf300c2182c35,0xfa00c8192c35,0xed00be192c34,0xf400c41a2c34,0xe800ba1a2c33,0xee00c01b2c33,0xe900bc1c2c32,0xdc00b21c2c31,0xe300b91d2c31,0xde00b51e2c30,0xce00a71e2b2f,0xd600ae1f2b2f,0xd000aa202b2e,0xcb00a7212b2d,0xc600a3222b2c,0xc1009f232b2b,0xbc009c242b2a,0xaf0090242b29,0xb70098252b29,0xb30095262b28,0xb00092262a28,0xa20086262a27,0x9e0083272a26,0x990080282a25,0x95007d292a24,0x91007a2a2a23,0x8d00772b2a22,0x7d00692b2a21,0x8700712c2921,0x7a00662c2a20,0x8500712d2a20,0x7300612d291f,0x70005e2e291e,0x6d005c2f291d,0x5b004c2f291c,0x6a005a30291c,0x58004a30291b,0x56004831291a,0x540047322919,0x3e0032322918,0x3d0032332917,0x3a002f332817,0x3a002f342816,0x15000d342815,0x3a0031352815,0x180010352814,0x1d0015362813,0x362812,0x372811,0x382810,0x38270f,0x38280f,0x39280e,0x39270d,0x3a270c,0x3a270b,0x3b270a,0x3b2709,0x3c2708,0x3c2707,0x3d2706,0x3d2705]
  | 11 => #[0x3d2604,0x3e2604,0x3e2603,0x3e2602,0x3f2601,0x3f2600,0x402600,0xe000e402601,0x1a001a402502,0x240024402503,0x2e002e402504,0x4c004b412505,0x530052412506,0x5a0058412507,0x62005f412508,0x690066412509,0x71006d41250a,0x70006d41240a,0x78007441250b,0x80007b41250c,0x95008f41240f,0x9d0095412410,0xa4009c412411,0xac00a2412412,0xb300a8412413,0xba00af412414,0xc100b4412315,0xc800ba412316,0xcf00c0412317,0xc800b9402317,0xd000c0402318,0xd700c6402319,0xde00cc40231a,0xe600d140231b,0xed00d740231c,0xe500cf3f221c,0xed00d53f221d,0xf400db3f221e,0xfb00e03f221f,0xf500db3e221f,0xfc00e03e2220,0x10400e63e2221,0x10500e63d2222,0x10d00ec3d2223,0x10b00e93d2123,0x10d00e93c2124,0x11400ef3c2125,0x11700ef3b2126,0x11e00f43b2127,0x12500fa3b2128,0x12000f53a2128,0x12800fa3a2129,0x12800f839202a,0x13000fd39202b,0x12b00f838202b,0x13200fd38202c,0x12d00f937202c,0x13500fe37202d,0x13d010337202e,0x13800ff36202e,0x13f010336202f,0x13800fc351f2f,0x1400100351f30,0x1430101341f31]
  | 12 => #[0x1460102331f32,0x1490103321f33,0x14c0104311f34,0x14a00ff311e34,0x14d0100301e35,0x15001012f1e36,0x14c00fd2e1e36,0x15401022e1e37,0x14f00fe2d1e37,0x15701032d1e38,0x15300ff2c1e38,0x15700ff2c1d39,0x15300fb2b1d39,0x15600fc2a1d3a,0x15200f8291d3a,0x15a00fd291d3b,0x15600fa281d3b,0x15900fb271d3c,0x15600f5271c3c,0x15100f2261c3c,0x14d00ee251c3c,0x15500f3251c3d,0x15000ef241c3d,0x14c00ec231c3d,0x15400f0231c3e,0x14c00e7221b3e,0x14700e3211b3e,0x14200e0201b3e,0x14b00e5201b3f,0x14600e11f1b3f,0x13d00d71e1a3f,0x13800d31d1a3f,0x13300d01c1a3f,0x12e00cc1b1a3f,0x12900c51b193f,0x12400c11a193f,0x11e00bd19193f,0x11400b719193e,0x10900ac18183e,0xff00a618183d,0xf900a117183d,0xee009a17183c,0xe8009317173c,0xdc008b17173b,0xd1008317173a,0xca007c17163a,0xc4007b171739,0xbe0074171639,0xb1006b171638,0xa30061171637,0x9e005e181636,0x960056181536,0x86004b181535,0x74003e181534,0x6f003a191533,0x59002b191532,0x45001c1a1431,0x1b00051a1430,0x3d00181b1430,0x1b142f,0x1c142e,0x1c142d,0x1d142d,0x1d142c]
  | 13 => #[0x1d132c,0x1e132c,0x1e132b,0x1f132a,0x1f1329,0x201329,0x201328,0x201228,0x211327,0x221226,0x231225,0x231224,0x241224,0x241223,0x251222,0x251121,0x261121,0x271120,0x27111f,0x28111e,0x29111d,0x29111c,0x2a111c,0x2a111b,0x2b111a,0x2b101a,0x2b1019,0x2c1019,0x2c1018,0x2d1017,0x2e1016,0x2e1015,0x2f0f15,0x2f1014,0x301014,0x300f13,0x310f12,0x320f11,0x320f10,0x330f10,0x330f0f,0x340f0e,0x340f0d,0x350e0d,0x350e0c,0x360e0c,0x360e0b,0x370e0a,0x380e09,0x380e08,0x390e08,0x390e07,0x3a0e06,0x3a0e05,0x3b0d05,0x3b0d04,0x3c0d03,0x3d0d02,0x3d0d01,0x3e0d01,0x3f0d00,0x3f0c00,0x400d00,0xc000c400c01]
  | 14 => #[0x380038410c01,0x380038410c02,0x4f004f420c03,0x520050420c04,0x610061430c04,0x640061430c05,0x730070440c06,0x770071440b07,0x85007d450b08,0x920089460b09,0x950089460b0a,0xa10094470b0b,0xa50094470b0c,0xad009e480b0c,0xb1009e480b0d,0xbb00a8490b0e,0xbf00a8490b0f,0xbe00a8490a0f,0xc800b14a0a10,0xcc00b14a0a11,0xd600b94b0a12,0xda00b94b0a13,0xe300c24c0a14,0xe100c24c0914,0xe700c24c0a15,0xf000ca4d0a16,0xee00ca4d0916,0xf200ca4d0917,0xfb00d14e0918,0xfe00d14e0919,0x10700d94f091a,0x10b00d94f091b,0x11000e050081c,0x11300e050081d,0x11700e050081e,0x11b00e751081e,0x11f00e751081f,0x12200e7510820,0x12100e7510721,0x12a00ed520821,0x12d00ed520822,0x12c00ed520723,0x12f00ed520724,0x13600f4530725,0x13a00f4530726,0x13d00f4530727,0x13600f4530627,0x13900f4530628,0x13c00f4530629,0x13f00fa540629,0x14200fa54062a,0x14500fa54062b,0x14800fa54062c,0x14a00fa54062d,0x14000fa54052d,0x14200fa54052e,0x14400fa54052f,0x14700fa540530,0x14900fa540531,0x13800fa540431,0x13a00fa540432,0x13900f4530433,0x13a00f4530434,0x13c00f4530435]
  | 15 => #[0x12100f4530336,0x12000ed520336,0x12100ed520337,0x12100ed520338,0x12000e7510338,0xf400e7510238,0x12100e7510339,0xf400e7510239,0xf400e050023a,0xf400d94f023b,0xd100d14e013c,0xca00ca4d013c,0xca00ca4d013d,0xc200c24c003d,0xc200c24c013d,0xc200c24c013e,0xb900b94b003e,0xb100b14a003e,0xa800a849003e,0xa800a849003f,0x9e009e48003f,0x94009447003f,0x89008946003f,0x7d007d45003f,0x70007044003f,0x61006143003f,0x4f004f42003f,0x38003841003f,0x40003f,0x40003e,0x3f003e,0x3e003e,0x3d003e,0x3d003d,0x3c003d,0x3b003d,0x3b003c,0x3a003c,0x39003b,0x38003b,0x38003a,0x37003a,0x370039,0x360039,0x360038,0x350038,0x350037,0x350036,0x340036,0x340035,0x330035,0x330034,0x330033,0x320033,0x320032,0x310031,0x310030,0x310130,0x31012f,0x31002e,0x31012e,0x30012e,0x30012d,0x30012c]
  | 16 => #[0x30012b,0x30022a,0x300229,0x300228,0x300227,0x300226,0x300326,0x300325,0x300224,0x300324,0x300323,0x300322,0x300321,0x300320,0x310320,0x31041f,0x31041e,0x31041d,0x31041c,0x32041c,0x32041b,0x32041a,0x320419,0x320418,0x330518,0x330517,0x330516,0x330515,0x340515,0x340514,0x340513,0x340613,0x350612,0x350611,0x350610,0x360610,0x36060f,0x37060e,0x37060d,0x38060c,0x38060b,0x38070b,0x39070a,0x390709,0x3a0708,0x3a0707,0x3b0707,0x3b0706,0x3b0705,0x3c0805,0x3c0804,0x3d0703,0x3d0803,0x3d0802,0x3e0801,0x3e0800,0x3f0800,0x400800,0xb000b400801,0xb000b400901,0x380038410902,0x3a0039410903,0x4f004f420903,0x51004f420904]
  | 17 => #[0x630061430905,0x660061430906,0x720070440906,0x760070440a07,0x84007d450a08,0x87007d450909,0x88007d450a09,0x950089460a0a,0x980089460a0b,0xa10094470a0b,0xa40094470a0c,0xb0009e480a0d,0xb3009e480a0e,0xba00a8490a0e,0xc600b14a0b0f,0xca00b14a0b10,0xd400b94b0b11,0xd700b94b0b12,0xe100c24c0b13,0xea00ca4d0b14,0xee00ca4d0b15,0xf400d14e0b15,0xf700d14e0b16,0xfe00d94f0c16,0x10200d94f0c17,0x10b00e0500c18,0x10f00e0500c19,0x11700e7510c1a,0x11c00ed520c1a,0x12000ed520c1b,0x12a00f4530d1c,0x12e00f4530d1d,0x13400fa540c1e,0x13600fa540d1e,0x13e0100550d1f,0x1460106560d20,0x14a0106560d21,0x152010c570d22,0x15c0112580e23,0x1630118590e24,0x1670118590e25,0x16f011d5a0e26,0x17601235b0e27,0x17d01285c0e28,0x18101285c0e29,0x188012d5d0f29,0x18c012d5d0f2a,0x18f01325e0f2a,0x19301325e0f2b,0x19a01385f0f2c,0x19e01385f0f2d,0x1a1013d600f2d,0x1a8013d60102e,0x1ab0141610f2f,0x1af014161102f,0x1b30141611030,0x1b60146621030,0x1ba0146621031,0x1c0014b631032,0x1c4014b631132,0x1cb0150641133,0x1cf0150641134,0x1d50154651135,0x1d90154651136]
  | 18 => #[0x1dc0159661136,0x1e00159661137,0x1e40159661237,0x1ea015e671238,0x1ee015e671239,0x1f6015e67133a,0x1f9016268133a,0x1f5016268123a,0x1fd016268133b,0x201016268133c,0x205016268143c,0x209016268143d,0x20d016268143e,0x212016268153e,0x216016268153f,0x214015e67153f,0x218015e67163f,0x215015966163f,0x213015465163f,0x217015465173f,0x215015064173f,0x210015064173e,0x20e014b63173e,0x210014662183e,0x208014161183d,0x206013d60183d,0x1ff01385f183c,0x20201385f193c,0x20001325e193c,0x1fb01325e193b,0x1f801325d193b,0x1f101325c193a,0x1ee01325b193a,0x1e901325b1939,0x1e9013b5a1a39,0x1e4013b5a1a38,0x1e1013b591a38,0x1df013a581a38,0x1d9013a581a37,0x1d1013a571a36,0x1cf0139561a36,0x1c90139561a35,0x1cc0141561b35,0x1c90141551b35,0x1c40140551b34,0x1c10140541b34,0x1bb013f541b33,0x1b8013e531b33,0x1b3013d531b32,0x1b0013c521b32,0x1aa013b521b31,0x1a10139511b30,0x1a4013f511c30,0x1a0013e501c30,0x19b013c501c2f,0x19201394f1c2e,0x18c01374f1c2d,0x18901354e1c2d,0x18001314d1c2c,0x17a012f4d1c2b,0x17801314c1d2b,0x172012f4c1d2a,0x16c012d4c1d29,0x169012a4b1d29]
  | 19 => #[0x15f01244a1d28,0x15901214a1d27,0x153011e4a1d26,0x14f011b491d26,0x1490118491d25,0x13f0111481d24,0x1410114481e24,0x136010d471e23,0x1300109471e22,0x1260101461e21,0x11f00fd461e20,0x11400f5451e1f,0x10e00f0451e1e,0x10900ee451f1d,0x10400e9441f1d,0xfe00e5441f1c,0xf700e0441f1b,0xeb00d6431f1a,0xe500d1431f19,0xde00cc431f18,0xd800c6421f18,0xd100c0421f17,0xca00bb421f16,0xcb00bc422016,0xc500b7422015,0xb700aa412014,0xb000a4412013,0xa8009e412012,0xa10098412011,0x9a0092412010,0x910089402010,0x8a008240200f,0x82007b40200e,0x83007c40210e,0x7b007540210d,0x73006e40210c,0x6b006740210b,0x62005f40210a,0x52004f3f210a,0x4800453f2109,0x3d003b3f2108,0x31002f3f2107,0x2200213f2106,0x2300223f2206,0xc000b3f2205,0x3f2204,0x3f2203,0x3f2202,0x3f2201,0x3f2700,0x402700,0xe000e402701,0xe000e402801,0x1a001a402802,0x250024402703,0x250025402803,0x2f002e402804,0x390038402805,0x420041402806,0x4b004a402807,0x540052402808,0x5d005b402809,0x66006340280a,0x79007641280b]
  | 20 => #[0x7a007641290b,0x82007d41290c,0x89008441290d,0x91008b41290e,0xa1009b42290f,0xa800a1422910,0xaf00a7422911,0xb600ae422912,0xc400bb432913,0xcc00c2432a14,0xd300c8432a15,0xdf00d3442916,0xe000d4442a16,0xe700d9442a17,0xee00df442a18,0xf300e4452a18,0xfa00ea452a19,0x10100f0452a1a,0x10c00fa462a1b,0x11300ff462a1c,0x11e0109472a1d,0x126010f472b1e,0x12a0114482b1e,0x1310119482b1f,0x137011e482b20,0x1420127492b21,0x14d012f4a2b22,0x15301344a2b23,0x15d013c4b2b24,0x16801444c2b25,0x16e01494c2b26,0x17901524d2c27,0x183015a4e2c28,0x189015e4e2c29,0x18d01614f2c29,0x19301654f2c2a,0x19d016c502c2b,0x1a30170502c2c,0x1a60172512c2c,0x1ad0176512c2d,0x1b00179522c2d,0x1b6017c522c2e,0x1b9017f532c2e,0x1c10185532d2f,0x1ca018b542d30,0x1cd018d552d30,0x1d40191552d31,0x1dd0196562d32,0x1e6019b572d33,0x1ef01a0582d34,0x1f801a5592d35,0x1f901a8592e35,0x20201ad5a2e36,0x20501af5b2e36,0x20b01b15b2e37,0x21401b55c2e38,0x21701b75d2e38,0x21d01b95d2e39,0x21f01bb5e2e39,0x22601bd5e2e3a,0x22801be5f2e3a,0x22a01c25f2f3a,0x23201c6602f3b,0x23501c7612f3b]
  | 21 => #[0x23b01c9612f3c,0x23d01ca622f3c,0x24601cd632f3d,0x24801ce642f3d,0x25001d464303e,0x25201d665303e,0x25501d766303e,0x25d01d967303f,0x25f01da68303f,0x26101df68313f,0x26101db69303f,0x26301e069313f,0x26501e16a313f,0x25f01df6a313e,0x26101e46a323e,0x25b01e36a323d,0x25501e16a323c,0x25301e069323c,0x24c01de69323b,0x24e01e269333b,0x24601dc69323a,0x24801e069333a,0x24601df68333a,0x23f01dd683339,0x23701d9673338,0x23101d7673337,0x22e01d5663337,0x22801d3663336,0x22201d0663335,0x22001cf653335,0x22101d2653435,0x21701ca643334,0x21801cd643434,0x21201ca643433,0x20901c5633432,0x20101c0623431,0x1fb01bd623430,0x1f801bb613430,0x1f201b761342f,0x1ef01b560342f,0x1e901b260342e,0x1e001ac5f342d,0x1db01aa5f352c,0x1d801a85e352c,0x1d101a25e342b,0x1cf01a15d352b,0x1c9019d5d352a,0x1c001975c3529,0x1b701905b3528,0x1ae01895a3527,0x1a801855a3526,0x1a40182593526,0x19e017e593525,0x1950177583524,0x18f0172583523,0x18c016f573523,0x186016b573522,0x1820167563522,0x17c0163563521,0x173015b553520,0x173015c553620,0x16a015454361f,0x160014c53361e,0x15a014753361d]
  | 22 => #[0x150013e52361c,0x14a013a52361b,0x146013651361b,0x140013151361a,0x13c012d50361a,0x1360128503619,0x13201244f3619,0x12c011f4f3618,0x12101154e3617,0x11b01104e3616,0x11001064d3615,0x10500fc4c3614,0xff00f74c3613,0xfa00f24b3613,0xf400ed4b3612,0xe900e24a3611,0xe900e34a3711,0xdd00d7493710,0xd700d249370f,0xd100cc48370f,0xcb00c648370e,0xbe00ba47370d,0xb800b547370c,0xab00a846370b,0xa500a246370a,0x970095453709,0x870086443708,0x810080443707,0x710070433706,0x6b006a433705,0x5e005d423705,0x580057423704,0x520052423703,0x3a003a413702,0x403800,0x3f3800,0x3e3800,0x3e3801,0x3e3802,0x3d3803,0x3d3804,0x3c3805,0x3b3806,0x3b3807,0x3a3808,0x3a3809,0x39380a,0x39380b,0x39380c,0x38380d,0x38380e,0x37380f,0x373810,0x40003363911,0x290023363912,0x42003c363813,0x44003d363913,0x45003e353914,0x590051353915,0x6a0061353916,0x79006f353917,0x7b0071343918,0x89007e343919,0x96008a34391a]
  | 23 => #[0xa2009534391b,0xae00a034391c,0xa5009733391c,0xb100a233391d,0xbc00ad33391e,0xc700b733391f,0xd200c0333920,0xdc00ca333921,0xe700d3333922,0xf100db333923,0xfa00e4333924,0x10500ee333a25,0x10f00f6333a26,0x10d00f4333926,0x11800fe333a27,0x1210106333a28,0x12b010e333a29,0x1340115333a2a,0x13d011d333a2b,0x1420121343a2b,0x14a0128343a2c,0x1530130343a2d,0x15c0136343a2e,0x160013b353a2e,0x1690141353a2f,0x1710148353a30,0x17e0152363a31,0x1860159363a32,0x19b0169373a34,0x1a70172383a35,0x1af0178383a36,0x1b3017b393a36,0x1bc0183393b37,0x1c001863a3b37,0x1c6018a3a3a38,0x1c8018c3a3b38,0x1cb018f3b3b38,0x1d301943b3b39,0x1d701973c3b39,0x1df019d3c3b3a,0x1e2019f3d3b3a,0x1ea01a53d3b3b,0x1ed01a73e3b3b,0x1f001aa3f3b3b,0x1f801af3f3b3c,0x1fb01b2403b3c,0x20301b6403b3d,0x20601b9413b3d,0x20801bb423b3d,0x21301c2433b3e,0x21501c4443b3e,0x21801c6453b3e,0x22201cc463b3f,0x22501ce473b3f,0x22701d0483b3f,0x22a01d2493b3f,0x22c01d44a3b3f,0x22f01d64b3b3f,0x23001d94b3c3f,0x23301db4c3c3f,0x23101d84c3b3f,0x23501dd4d3c3f,0x23401da4d3b3f,0x23801df4e3c3f]
  | 24 => #[0x23001db4e3c3e,0x23301dd4f3c3e,0x23501df503c3e,0x23001dd513c3d,0x23301df523c3d,0x22c01db523c3c,0x22e01dd533c3c,0x22701d9533c3b,0x22a01db543c3b,0x22301d7543c3a,0x22501d9553c3a,0x21e01d5553c39,0x21701d1553c38,0x21a01d3563c38,0x21301cf563c37,0x20c01cb563c36,0x20501c7563c35,0x20701c9573c35,0x20101c5573c34,0x1fa01c1573c33,0x1f301bc573c32,0x1ec01b8573c31,0x1e601b4573c30,0x6c005b253b22,0x870073243b24,0x7b0068233b24,0x94007f223b26,0x9b0084213b27,0xa1008a203b28,0xb10098203b29,0xa800901f3b29,0xb8009e1f3b2a,0xc600ab1f3b2b,0xcc00b01e3b2c,0xd300b51d3b2d,0xe000c11d3b2e,0xed00cc1d3b2f,0xe700c61c3b2f,0xf300d11c3b30,0x10000dc1c3b31,0xfa00d61b3b31,0x10600e01b3b32,0x11200eb1b3b33,0x11e00f51b3b34,0x11800ef1a3b34,0x12400f91a3b35,0x12f01031a3b36,0x13b010c1a3b37,0x14601151a3b38,0x151011d1a3b39,0x15b01261a3b3a,0x15901231a3a3a,0x166012e1a3b3b,0x164012c1a3a3b,0x16e01341a3a3c,0x17301381b3a3c,0x17d013f1b3a3d,0x18b014b1c3a3e,0x18f014e1d3a3e,0x19901561d3a3f,0x19d01591e3a3f,0x1a1015d1f3a3f,0x1a50160203a3f,0x1a90164213a3f]
  | 25 => #[0x1aa016422393f,0x1ac0167223a3f,0x1ae016823393f,0x1b2016b24393f,0x1b6016e25393f,0x1ac016825393e,0x1b0016b26393e,0x1b4016e27393e,0x1b8017228393e,0x1ae016b28393d,0x1b2016f29393d,0x1b601722a393d,0x1ad016c2a393c,0x1b1016f2b393c,0x1b401722c393c,0x1ac016c2c393b,0x1af016f2d393b,0x1ad016d2d383b,0x1aa016c2e393a,0x1ac016d2f383a,0x1a401672f3839,0x1a7016b303839,0x1a30168313838,0x19e0165323837,0x1a20169333837,0x1990163333836,0x19d0166343836,0x1950160343835,0x1980164353835,0x190015d353834,0x1940161363834,0x1870158373832,0x18b015c383832,0x1830156383831,0x1820154383731,0x187015a393831,0x17f0154393830,0x176014c39372f,0x17a014f3a372f,0x17201493a372e,0x176014d3b372e,0x16e01473b372d,0x16a01453c372c,0x162013f3c372b,0x15f013d3d372a,0x15701373d3729,0x15b013b3e3729,0x15301353e3728,0x14c012e3e3727,0x15001333f3727,0x148012d3f3726,0x14101263f3725,0x13e0125403724,0x136011e403723,0x135011d403623,0x12d0117403622,0x12a0115413621,0x123010e413620,0x11b010841361f,0x114010241361e,0x118010642361e,0x111010042361d,0x10900fa42361c,0x10200f342361b]
  | 26 => #[0xfa00ed42361a,0xf300e6423619,0xeb00df423618,0xe400d9423617,0xe200d8433616,0xdb00d1433615,0xd300ca433514,0xcb00c3433513,0xc400bd433512,0xbd00b6433511,0xb500b0433510,0xae00a943350f,0xa700a142350f,0x9f009a42350e,0x97009342350d,0x90008c42350c,0x88008542350b,0x81007e42350a,0x790077423509,0x720070423508,0x5e005d413507,0x5e005c413407,0x560055413506,0x4e004e413505,0x470046413404,0x400040413403,0x270026403403,0x1b001b403402,0xf000f403401,0x403400,0x3f3400,0x3f3401,0x3e3402,0x3e3403,0x3d3404,0x3d3305,0x3c3406,0x3c3407,0x3b3307,0x3b3308,0x3a3309,0x3a330a,0x39330b,0x39330c,0x38330d,0x38330e,0x37330f,0x363310,0x363311,0x353312,0x353212,0x343313,0x14000e343314,0x100009333215,0x14000d323216,0x3c0033323217,0x1a0011313217,0x3f0035313218,0x430038303219,0x59004d30321a,0x47003b2f321a,0x5d00502f321b,0x6100532e321c,0x5000432d321c]
  | 27 => #[0x6500562d321d,0x69005a2c321e,0x7b006b2c321f,0x6c005b2b311f,0x7d006c2b3120,0x71005f2a3120,0x82006f2a3121,0x760063293121,0x870073293122,0x8c0077283123,0x91007b273124,0x96007f263125,0x9c0083253126,0xa10088243127,0xaf0095243128,0xa40089233028,0xb50099233129,0xac0090223129,0xb8009a22302a,0xbd009e21302b,0xb5009620302b,0xc300a320302c,0xc900a71f302d,0xce00ab1e302e,0xd400af1d302f,0xcd00a81c302f,0xda00b41c3030,0xd300ad1b3030,0xe000b81b3031,0xd600ae1a2f31,0xe300b91a2f32,0xe900be192f33,0xef00c2182f34,0xe900bc172f34,0xf500c6172f35,0xfc00cb162f36,0x10800d5162f37,0x10200cf152f37,0xff00cc152e37,0x10b00d5152e38,0x10500d0142e38,0x11100d9142e39,0x10b00d4132e39,0x11700de132e3a,0x12300e7132e3b,0x12600e7122d3c,0x12100e2112d3c,0x12c00eb112d3d,0x12700e6102d3d,0x13200ef102d3e,0x12f00eb102c3e,0x13b00f4102c3f,0x13700f0102b3f,0x12c00e7102b3e,0x12900e3102a3e,0x11d00da102a3d,0x12300df112a3d,0x11700d6112a3c,0x11c00dc122a3c,0x11900d712293c,0x11100d3122a3b,0x10d00ce12293b,0x11300d413293b,0x10700cb13293a]
  | 28 => #[0x10100c7142939,0xfb00c3152938,0xf500bf162937,0xf200bb162837,0xf900c1172837,0xec00b7172836,0xf300bd182836,0xe700b3182835,0xed00ba192835,0xe100b0192834,0xe800b61a2834,0xdb00ac1a2833,0xdf00ae1b2733,0xe200b21b2833,0xdd00af1c2832,0xcd00a01c2731,0xd400a71d2731,0xcf00a41e2730,0xc200991e272f,0xca00a01f272f,0xc5009d20272e,0xc0009921272d,0xbb009622272c,0xb8009322262c,0xb3008f23262b,0xae008c24262a,0xa00080242629,0xaa0089252629,0xa50086262628,0x97007a262627,0x930077272626,0x8b0070282525,0x87006e292524,0x83006b2a2523,0x8000682b2522,0x70005a2b2521,0x7c00662c2521,0x6c00572c2520,0x7900642d2520,0x6900552d251f,0x6600522d241f,0x6500532e251e,0x6300512f251d,0x4c003c2f241c,0x5e004d30241c,0x4a003a30241b,0x48003a31241a,0x470039322419,0x2c0020322418,0x2c0021332417,0x2c0022342416,0x342415,0x2b0021352315,0x352314,0x362313,0x362312,0x372311,0x382310,0x38230f,0x39230e,0x39230d,0x39220d,0x3a220c,0x3a220b]
  | 29 => #[0x3b220a,0x3b2209,0x3c2208,0x3c2207,0x3d2206,0x3d2205,0x3d2104,0x3e2104,0x3e2103,0x3e2102,0x3f2101,0x3f2100,0x402100,0xe000e402101,0x190019402002,0x240023402003,0x2d002d402004,0x4b004a412005,0x520050412006,0x590057412007,0x60005d412008,0x670064412009,0x6e006b41200a,0x6e006a411f0a,0x750071411f0b,0x7d0077411f0c,0x84007e411f0d,0x8b0084411f0e,0x92008b411f0f,0x990091411f10,0xa10097411f11,0xa8009d411f12,0xa7009c411e12,0xae00a2411e13,0xb500a8411e14,0xbc00ae411e15,0xc300b3411e16,0xca00b9411e17,0xc300b2401e17,0xca00b8401e18,0xd100be401e19,0xd700c2401d1a,0xde00c7401d1b,0xe500cc401d1c,0xdf00c63f1d1c,0xe600cb3f1d1d,0xed00d13f1d1e,0xf400d63f1d1f,0xee00d03e1d1f,0xf500d53e1d20,0xfc00da3e1d21,0xfa00d83e1c21,0xfb00d73d1c22,0x10300dc3d1c23,0x10400dc3c1c24,0x10b00e13c1c25,0x10d00e13b1c26,0x11400e53b1c27,0x11900e63b1b28,0x11400e23a1b28,0x11b00e63a1b29,0x11d00e6391b2a,0x12500eb391b2b,0x11f00e6381b2b]
  | 30 => #[0x12700eb381b2c,0x12200e6371b2c,0x12900eb371b2d,0x12e00eb371a2e,0x12900e7361a2e,0x13000eb361a2f,0x12b00e7351a2f,0x13300eb351a30,0x13500eb341a31,0x13800ec331a32,0x13b00ec321a33,0x13700e7321933,0x13a00e7311934,0x13d00e7301935,0x14000e82f1936,0x13b00e42e1936,0x14300e82e1937,0x13a00df2d1837,0x14200e32d1838,0x13d00df2c1838,0x14500e32c1839,0x14100e02b1839,0x14400e02a183a,0x13f00dd29183a,0x14700e129183b,0x13e00d728173b,0x14100d727173c,0x13c00d426173c,0x13300ca25163c,0x14000d425173d,0x13b00d124173d,0x13600ca24163d,0x13100c723163d,0x13a00cb23163e,0x13500c722163e,0x13000c421163e,0x12a00bd21153e,0x12500b920153e,0x12e00bd20153f,0x12900ba1f153f,0x12300b61e153f,0x11e00b21d153f,0x11800ab1d143f,0x11300a71c143f,0x10d00a31b143f,0x107009e1a143f,0x10100971a133f,0xfb009219133f,0xf1008d19133e,0xe3008018123e,0xea008818133e,0xd8007918123d,0xd1007417123d,0xc5006d17123c,0xbd006417113c,0xb0005d17113b,0xa3005417113a,0x95004b171139,0x8a0042171039,0x7a0037171038,0x68002c171037,0x630029181036,0x53001e180f36,0x4b001b181035]
  | 31 => #[0x36000e180f35,0x180f34,0x190f33,0x190f32,0x1a0e31,0x1a0e30,0x1b0e30,0x1b0e2f,0x1c0e2e,0x1c0e2d,0x1d0e2d,0x1d0e2c,0x1d0d2c,0x1e0d2c,0x1e0d2b,0x1f0d2a,0x1f0d29,0x200d29,0x200d28,0x200c28,0x210d27,0x220c26,0x230c25,0x230c24,0x240c24,0x240c23,0x250c22,0x250b21,0x260b21,0x270b20,0x270b1f,0x280b1e,0x290b1d,0x290b1c,0x2a0b1c,0x2a0b1b,0x2b0b1a,0x2b0a1a,0x2b0a19,0x2c0a19,0x2c0a18,0x2d0a17,0x2e0a16,0x2e0a15,0x2f0915,0x2f0a14,0x300a14,0x300913,0x310912,0x320911,0x320910,0x330910,0x33090f,0x34090e,0x34090d,0x35080d,0x35080c,0x36080c,0x36080b,0x37080a,0x380809,0x380808,0x390708,0x390807]
  | 32 => #[0x3a0806,0x3a0705,0x3b0704,0x3c0703,0x3d0702,0x3d0701,0x3e0701,0x3f0700,0x3f0600,0x400600,0xa000a400601,0x380038410601,0x380038410602,0x4f004f420603,0x50004f420604,0x610061430604,0x610061430605,0x710070440606,0x730070440507,0x80007d450508,0x8d0089460509,0x90008946050a,0x9b009447050b,0x9e009447050c,0xa4009e48040c,0xa7009e48040d,0xb100a849040e,0xb400a849040f,0xbd00b14a0410,0xc000b14a0411,0xc900b94b0412,0xcc00b94b0413,0xd400c24c0414,0xd000c24c0314,0xd200c24c0315,0xda00ca4d0316,0xdc00ca4d0317,0xe400d14e0318,0xe600d14e0319,0xdb00d14e0219,0xed00d94f031a,0xef00d94f031b,0xe200d94f021b,0xe700e050021c,0xe800e050021d,0xe900e050021e,0xed00e751021e,0xed00e751021f,0xee00e7510220,0xe700e7510121,0xed00ed520121,0xed00ed520122,0xed00ed520123,0xed00ed520124,0xf400f4530125,0xf400f4530025,0xf400f4530126,0xf400f4530027,0xf400f4530028,0xf400f4530029,0xfa00fa540029,0xfa00fa54002a,0xfa00fa54002b,0xfa00fa54002c]
  | 33 => #[0xfa00fa54002d,0xfa00fa54002e,0xfa00fa54002f,0xfa00fa540030,0xfa00fa540031,0xfa00fa540032,0xf400f4530033,0xf400f4530034,0xf400f4530035,0xf400f4530036,0xed00ed520036,0xed00ed520037,0xed00ed520038,0xe700e7510038,0xe700e7510039,0xe000e050003a,0xd900d94f003b,0xd100d14e003c,0xca00ca4d003c,0xca00ca4d003d,0xc200c24c003e,0xae006143013f,0xad004f42013f,0xac003841013f,0xab000e40013f,0xab000e40013e,0xe2001d40023e,0xdf001d3f023e,0xdc001d3e023e,0xd9001d3d023e,0xd7001d3d023d,0xf4002c3c033d,0xd4001d3c023d,0xf0002b3b033d,0xed002b3b033c,0xe9002b3a033c,0xe1002b39033b,0xf7003939043b,0xf3003938043b,0xef003938043a,0xea003837043a,0xe60038370439,0xe10037360439,0xdc0037360438,0xe80044350538,0xe30043350537,0xde0043350536,0xd80042340536,0xd30041340535,0xda004c330635,0xd4004b330634,0xce004a330633,0xc80048320633,0xc10047320632,0xb30042310631,0xac0040310630,0xb8004c310730,0xb1004a31072f,0xaa004831072e,0xa1004330072e,0x99004030072d,0x90003d30072c,0x9b004830082c,0x93004430082b]
  | 34 => #[0x88003930072b,0x89004030082a,0x80003b300829,0x760036300828,0x6b0030300827,0x5e0029300826,0x6a0033300926,0x5d002b300925,0x4f0022300924,0x3e0018300923,0x26000a300922,0x1b0006300a21,0x300a20,0x310920,0x310a1f,0x310a1e,0x310a1d,0x310a1c,0x320a1c,0x320a1b,0x320b1a,0x320b19,0x320b18,0x330b18,0x330b17,0x330b16,0x330b15,0x340b15,0x340b14,0x340b13,0x340c13,0x350c12,0x350c11,0x350c10,0x360c10,0x360c0f,0x370c0e,0x370c0d,0x370d0d,0x380d0c,0x380c0b,0x380d0b,0x390d0a,0x390d09,0x3a0d08,0x3a0d07,0x3b0d07,0x3b0d06,0x3b0e05,0x3c0e05,0x3c0e04,0x3d0e03,0x3d0e02,0x3e0e01,0x3e0e00,0x3f0e00,0x400e00,0xc000c400e01,0xc000c400f01,0x380038410f02,0x3c003b410f03,0x4f004f420f03,0x520051420f04,0x650062430f05]
  | 35 => #[0x690066430f06,0x740071440f06,0x790075441007,0x870082451008,0x8b0084450f09,0x8b0085451009,0x98009146100a,0x9d009446100b,0xa5009c47100b,0xa9009e47100c,0xb500a848100d,0xb900ab48100e,0xc000b149100e,0xc500b549110f,0xcb00bb4a110f,0xd000bd4a1110,0xda00c54b1111,0xde00c74b1112,0xe800cd4c1113,0xf200d34d1114,0xf700d44d1115,0xfc00d74e1115,0x10000d84e1116,0x10600e14f1216,0x10b00e24f1217,0x11400e5501218,0x11800e6501219,0x12100e851121a,0x12600ed52121a,0x12a00ed52121b,0x13400f453131c,0x13900f453131d,0x14000fa54121e,0x14100fa54131e,0x14a010055131f,0x1520106561320,0x1560106561321,0x15f010c571322,0x1690112581423,0x1710118591424,0x1750118591425,0x17d011d5a1426,0x18501235b1427,0x18d01285c1428,0x19101285c1429,0x197012d5d1529,0x19b012d5d152a,0x19e01325e152a,0x1a301325e152b,0x1aa01385f152c,0x1af01385f152d,0x1b2013d60152d,0x1b7013d60152e,0x1be014161152f,0x1c0014161162f,0x1c50141611630,0x1c80146621630,0x1cc0146621631,0x1d4014b631632,0x1de0150641733,0x1e00150641634,0x1e20150641734,0x1ea0154651735,0x1ee0154651736]
  | 36 => #[0x1f10159661736,0x1f50159661737,0x1f80159661837,0x1ff015e671838,0x204015e671839,0x209015e67183a,0x20b016268183a,0x20e016268193a,0x213016268193b,0x217016268193c,0x21c016268193d,0x21f0162681a3d,0x2240162681a3e,0x22c0162681b3f,0x22a015e671b3f,0x2280159661b3f,0x22b0159661c3f,0x2290154651c3f,0x2260150641c3f,0x2210150641c3e,0x2240157641d3e,0x2220157631d3e,0x2200157621d3e,0x2180157611d3d,0x2160157601d3d,0x219015f601e3d,0x211015f5f1e3c,0x20f015f5e1e3c,0x209015f5e1e3b,0x207015e5d1e3b,0x1ff015e5c1e3a,0x20101665c1f3a,0x1ff01655b1f3a,0x1f901655b1f39,0x1f701645a1f39,0x1f101645a1f38,0x1ee0163591f38,0x1ec0163581f38,0x1e60162581f37,0x1e00167572036,0x1dd0166562036,0x1d80165562035,0x1d50163552035,0x1cf0162552034,0x1cc0161542034,0x1c6015f542033,0x1c3015e532033,0x1be015c532032,0x1c00161532132,0x1bd0160522132,0x1b7015e522131,0x1ae015a512130,0x1ab0158502130,0x1a5015650212f,0x19b01514f212e,0x195014e4f212d,0x192014c4e212d,0x19401504e222d,0x18a014a4d222c,0x18401474d222b,0x18101454c222b,0x17b01414c222a,0x175013e4c2229,0x171013b4b2229]
  | 37 => #[0x16701354a2228,0x16101314a2227,0x15c01304a2326,0x158012d492326,0x1520129492325,0x1480121482324,0x13d0119472323,0x1370115472322,0x12c010c462321,0x1260108462320,0x127010a462420,0x11c010145241f,0x11500fc45241e,0x10f00f745241d,0x10a00f244241d,0x10300ed44241c,0xfd00e844241b,0xf000de43241a,0xea00d8432419,0xe300d3432418,0xde00ce422518,0xd700c8422517,0xcf00c1422416,0xd000c2422516,0xc900bd422515,0xbb00b0412514,0xb400a9412513,0xac00a3412512,0xa5009d412511,0x9e0096412510,0x95008e402510,0x8d008740250f,0x85007f40250e,0x86008040260e,0x7e007940260d,0x76007140260c,0x6d006940260b,0x65006240260a,0x5500523f260a,0x4b00483f2609,0x40003e3f2608,0x3400323f2607,0x2500243f2606,0x2600243f2706,0x1100103f2705,0x3f2704,0x3f2703,0x3f2702,0x3f2701,0x5a0058412307,0x61005f412308,0x690066412409,0x82007e42240b,0x89008442240c,0x90008b42240d,0x97009142240e,0x9f009943240e,0xa6009f43240f,0xad00a5432410,0xb300ab432411,0xc200b8442512,0xc800bd442413,0xc800be442513,0xd500ca452514]
  | 38 => #[0xdc00cf452515,0xe200d4452516,0xe800da462516,0xee00df462517,0xf500e4462518,0xfa00e9472518,0x10000ee472519,0x10600f347251a,0x11200fd48251b,0x11300fe48261b,0x119010348261c,0x124010c49261d,0x12e01154a261e,0x13501194a261f,0x13f01224b2620,0x14501264b2621,0x149012a4c2621,0x14f012e4c2622,0x15001304c2722,0x15a01374d2723,0x160013c4d2724,0x164013f4e2724,0x16a01434e2725,0x174014a4f2726,0x17e0151502727,0x1840154502728,0x18d015b512729,0x1920160522829,0x198016452282a,0x1a0016753272b,0x1a1016a53282b,0x1a7016d53282c,0x1aa017054282c,0x1b1017354282d,0x1b4017555282d,0x1ba017855282e,0x1bd017b56282e,0x1c3017d56282f,0x1c6018057282f,0x1cc0182572830,0x1cf0184582830,0x1d00188582930,0x1d6018a582931,0x1df018f592932,0x1e201915a2932,0x1e801935a2933,0x1f101975b2934,0x1f301995c2934,0x1f9019b5c2935,0x1fc019d5d2935,0x20401a35d2a36,0x20601a45e2a36,0x20401a05e2936,0x20c01a65e2a37,0x20f01a85f2a37,0x21501a95f2a38,0x21701ab602a38,0x22001ae612a39,0x22801b0622a3a,0x22a01b1632a3a,0x22c01b6632b3a,0x23201b7632b3b,0x23501b8642b3b,0x23d01bb652b3c]
  | 39 => #[0x23f01bc662b3c,0x24501bc662b3d,0x24701bd672b3d,0x25101c4682c3e,0x25401c5692c3e,0x25601c66a2c3e,0x25c01c76a2c3f,0x25e01c76b2c3f,0x26001cd6b2d3f,0x26201ce6c2d3f,0x25e01d26c2e3e,0x25801d16c2e3d,0x25601d16b2e3d,0x25001d06b2e3c,0x25201d46b2f3c,0x24c01d36b2f3b,0x24a01d26a2f3b,0x24401d16a2f3a,0x23b01ce692f39,0x23501cd692f38,0x23501cf683038,0x22f01ce683037,0x22601ca673036,0x21501c2653034,0x20f01c0653033,0x20701bc643032,0x20801bf643132,0x20001ba633131,0x1fe01b7633031,0x1e801ad61312e,0x1df01a760312d,0x1b7018e5c3228,0x1ae01875b3227,0x11501094d3316,0x10a01004c3315,0xb000ad46340c,0x9c009945340a,0x3d3505,0x3c3506,0x3c3507,0x3b3508,0x3a360b,0x39360d,0x39360e,0x2c002739360f,0x38360f,0x270022383610,0x41003b383611,0x40003a373612,0x53004d373613,0x64005c373614,0x73006a373615,0x800077373616,0x8c0082373617,0x810077363617,0x8e0083363618,0x8f0085363718,0x9b0090363719,0xa7009a36371a,0xb200a436371b,0xbc00ae36371c,0xc700b736371d,0xd100c036371e,0xdb00c936371f]
  | 40 => #[0xe400d2363720,0xee00da363721,0xf700e2363722,0x10100ea363723,0x10a00f2363724,0x11300fa363725,0x11c0101363726,0x126010a363827,0x12e0112363828,0x12d0110363728,0x13c011e373829,0x145012437382a,0x14d012b37382b,0x156013237382c,0x15a013638382c,0x162013d38382d,0x16b014338382e,0x16f014739382e,0x177014d39382f,0x18301573a3830,0x18b015d3a3831,0x19301633a3832,0x19f016d3b3833,0x1ab01753c3834,0x1ac01783c3934,0x1b4017d3c3935,0x1b3017b3c3835,0x1b801803d3935,0x1bf01863d3936,0x1c301893e3936,0x1cb018e3e3937,0x1d601963f3938,0x1e1019e403939,0x1e401a1413939,0x1eb01a541393a,0x1ee01a842393a,0x1f601ac42393b,0x1f901af43393b,0x1fb01b144393b,0x20301b544393c,0x20601b845393c,0x20d01bc45393d,0x21001be46393d,0x21101c1463a3d,0x21401c3473a3d,0x21201c047393d,0x21701c5483a3d,0x21e01c9483a3e,0x22101cb493a3e,0x22301cd4a3a3e,0x22601cf4b3a3e,0x23701db4f3a3f,0x23901dd503a3f,0x23c01de513a3f,0x23e01e0523a3f,0x24001e2533a3f,0x23901df533a3e,0x23c01e0543a3e,0x23d01e3543b3e,0x23e01e2553a3e,0x24001e5553b3e,0x23901e2553b3d,0x23b01e3563b3d,0x23701e2573b3c]
  | 41 => #[0x23201e0583b3b,0x22b01dc583b3a,0x22e01de593b3a,0x22701db593b39,0x22001d7593b38,0x22201d95a3b38,0x21c01d55a3b37,0x21501d15a3b36,0x20e01ce5a3b35,0x20701ca5a3b34,0x20101c65a3b33,0x1fa01c25a3b32,0x1f301bd5a3b31,0x1ed01b95a3b30,0x1e601b55a3b2f,0x1e701b75a3c2f,0x1e101b25a3c2e,0x1d601aa593b2d,0x1d701ac593c2d,0x1d101a7593c2c,0x1c901a1593b2b,0x1ca01a3593c2b,0x1c4019e593c2a,0x1ba0197583c29,0x1b40192583c28,0x1ae018d583c27,0x1a40186573c26,0x19e0181573c25,0x1940179563c24,0x18e0174563c23,0x184016c553c22,0x17e0167553c21,0x1780162553c20,0x174015f543c20,0x16e015a543c1f,0x1640151533c1e,0x15e014c533c1d,0x1540143523c1c,0x14e013e523c1b,0x1430135513c1a,0x13d0130513c19,0x1330127503c18,0x129011d4f3c17,0x12201184f3c16,0x118010f4e3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xf600f04c3c11,0xeb00e54b3c10,0xd900d54a3c0e,0xbb00b8483c0b,0x8c008b453c07,0x7c006b263c22,0x820070253c23,0x9a0085243c25,0xa0008b233c26,0xaf0099233c27,0xa60090223c27,0xb5009e223c28,0xc400ab223c29,0xbc00a3213c29,0xca00af213c2a,0xd700bb213c2b]
  | 42 => #[0xdd00c0203c2c,0xea00cb203c2d,0xe300c51f3c2d,0xf000d01f3c2e,0xfc00db1f3c2f,0x10200df1e3c30,0x10e00e91e3c31,0x11900f31e3c32,0x12500fd1e3c33,0x12b01011d3c34,0x136010a1d3c35,0x14101131d3c36,0x14b011c1d3c37,0x15601251d3c38,0x161012d1d3c39,0x16b01351d3c3a,0x16f01391e3c3a,0x17901411e3c3b,0x18301491e3c3c,0x18101461e3b3c,0x188014c1f3c3c,0x18f01511f3b3d,0x19101541f3c3d,0x1940155203b3d,0x19d015c203b3e,0x1a1015f213b3e,0x1a50163223b3e,0x1bd0177263b3f,0x1c1017a273b3f,0x1c4017d283b3f,0x1c80180293b3f,0x1c3017d2a3b3e,0x1c601802b3b3e,0x1ca01832c3b3e,0x1c401812d3b3d,0x1c801842e3b3d,0x1c301812f3b3c,0x1c1017e2f3a3c,0x1c60184303b3c,0x1c50181303a3c,0x1c80184313a3c,0x1c0017f313a3b,0x1c30182323a3b,0x1be017f333a3a,0x1c20182343a3a,0x1b9017c343a39,0x1bd0180353a39,0x1b5017a353a38,0x1b8017d363a38,0x1b4017b373a37,0x1ab0175373a36,0x1ab0176393a35,0x1a20170393a34,0x1a601733a3a34,0x19e016d3a3a33,0x1a201713b3a33,0x19a016b3b3a32,0x19e016e3c3a32,0x19601683c3a31,0x19a016c3d3a31,0x19201663d3a30,0x18a01603d3a2f,0x18c01623e392f,0x18e01643e3a2f]
  | 43 => #[0x186015e3e3a2e,0x18901603f392e,0x181015a3f392d,0x17901543f392c,0x17d015840392c,0x176015240392b,0x16e014c40392a,0x172015041392a,0x16a014a413929,0x1620144413928,0x15f0141423927,0x157013b423926,0x1500135423925,0x1540139433925,0x14c0133433924,0x145012d433923,0x13d0127433922,0x1360121433921,0x13a0125443921,0x133011f443920,0x12b011944391f,0x123011144381e,0x124011244391e,0x11d010c44391d,0x115010544381c,0x10d00ff44381b,0x10600f844381a,0xff00f2443819,0xf800ec443818,0xf000e5443817,0xe900df443816,0xe200d9443815,0xdb00d2443814,0xd300cc443813,0xcc00c5443812,0xc500bf443811,0xbe00b8443810,0xb700b244380f,0xb000ab44380e,0xa800a443380e,0xa1009d43380d,0x99009643370c,0x9a009643380c,0x92009043380b,0x8b008943370a,0x840082433709,0x6b006a423707,0x640063423706,0x3e3701,0x3d3703,0x3c3605,0x37360e,0x36360f,0x353611,0x343612,0x333614,0x323515,0x2c0023303518,0x5200462e351b,0x5c004f2c351d,0x7f006d293521,0x840072283522,0x880074273423,0x8d0078263424]
  | 44 => #[0x93007d253425,0x990081243426,0xb9009d21342a,0xc200a31f332c,0xcb00ab1e342d,0x13b00f7112e3e,0x13500f4122e3d,0x12f00f0132e3c,0x12800ec142e3b,0x12b00ed152d3b,0x12000e4152d3a,0x12500e9162d3a,0x11a00e1162d39,0x11f00e6172d39,0x11a00e2182d38,0x10e00d9182d37,0x11400de192d37,0x10e00da1a2d36,0x10b00d71a2c36,0x11100dd1b2c36,0x10600d31b2c35,0x10c00d91c2c35,0x10000d01c2c34,0x10700d51d2c34,0xfb00cc1d2c33,0x10100d21e2c33,0xf600c91e2c32,0xf000c51f2c31,0xf700cb202c31,0xeb00c2202c30,0xf200c8212c30,0xe400bb212b2f,0xea00c1222b2f,0xe600be232b2e,0xda00b4232b2d,0xe100bb242b2d,0xd500b1242b2c,0xdc00b8252b2c,0xd000ae252b2b,0xd800b5262b2b,0xcc00ab262b2a,0xd300b2272b2a,0xc700a8272b29,0xcf00af282b29,0xc300a5282b28,0xc100a2282a28,0xbc009f292a27,0xb00094292a26,0xb8009d2a2a26,0xac00922a2a25,0xb5009a2b2a25,0xa8008f2b2a24,0xb100982c2a24,0xa4008d2c2a23,0xad00952d2a23,0xa1008a2d2a22,0x9d00882e2a21,0x9b00862e2921,0x90007c2e2a20,0x9a00862f2a20,0x8b00782f291f,0x95008230291f,0x88007630291e,0x86007431291d]
  | 45 => #[0x77006731291c,0x83007332291c,0x75006632291b,0x74006533291a,0x720065342919,0x630057342918,0x520046342917,0x600055352817,0x600055362816,0x500046362815,0x500047372814,0x3d0035372813,0x400038382812,0x280021382811,0x43003c392811,0x2e0028392810,0x39270f,0x34002f3a280f,0x1700123a280e,0x3a270d,0x3b270c,0x3b270b,0x3c270a,0x3c2709,0x3d2708,0x3d2707,0x3e2705,0x3f2602,0x380037402505,0x410040402506,0x9c0094402411,0xa4009a402412,0xab00a1402413,0xb300a8402414,0xba00ad402315,0xc100b3402316,0xc100b23f2317,0xc800b93f2318,0xd000bf3f2319,0xd800c53f231a,0xdf00cb3f231b,0xe000cb3e231c,0xdf00c93e221c,0xe600cf3e221d,0xee00d53e221e,0xe700cf3d221e,0xef00d53d221f,0xf600db3d2220,0xf800db3c2221,0x10000e13c2222,0x10100e13b2223,0x10000df3b2123,0x10700e43b2124,0x10f00ea3b2125,0x10900e53a2125,0x11100ea3a2126,0x11900f03a2127,0x11300eb392127,0x11b00f0392128,0x11d00f1382129,0x12300f338202a,0x11e00ee37202a,0x12600f437202b,0x12000ef36202b]
  | 46 => #[0x12800f436202c,0x12b00f535202d,0x13300fa35202e,0x12e00f634202e,0x13600fb34202f,0x13100f733202f,0x12e00f3331f2f,0x13600f8331f30,0x13e00fd331f31,0x13900f9321f31,0x13c00fa311f32,0x14000fb301f33,0x14300fc2f1f34,0x13b00f32e1e34,0x14300f82e1e35,0x14700f92d1e36,0x14a00fa2c1e37,0x14600f72b1e37,0x14e00fb2b1e38,0x14900f82a1e38,0x14e00f82a1d39,0x14a00f4291d39,0x14d00f5281d3a,0x14900f1271d3a,0x15100f6271d3b,0x14c00f2261d3b,0x15000f3251d3c,0x14800ea241c3c,0x14300e7231c3c,0x14700e8221c3d,0x14200e4211c3d,0x14b00e9211c3e,0x13d00dc1f1b3e,0x14100dd1e1b3f,0x13c00d91d1b3f,0x12800c71a1a3f,0x11900b918193f,0x10e00b218193e,0x10900ae17193e,0x10300a717183e,0xe7009416183c,0xe1008d16173c,0xd5008616173b,0xc9007d16173a,0xc2007616163a,0xb5006d161639,0x940056171636,0x8b004e171536,0x3d0d03,0xb4009e480b0e,0xd000b14a0a12,0xf600ca4d0918,0x10200d14e091a,0x10b00d94f081c,0x10f00d94f081d,0x11a00e050081f,0x11e00e0500820,0x12600e7510821,0x12900e7510822,0x12800e7510723,0x13200ed520725,0x13600ed520726,0x13900ed520727,0x13200ed520627]
  | 47 => #[0x13500ed520628,0x13800ed520629,0x13f00f453062a,0x14100f453062b,0x14400f453062c,0x14700f453062d,0x13d00f453052d,0x13f00f453052e,0x14100f453052f,0x13e00ed52052f,0x14100ed520530,0x14300ed520531,0x13300ed520431,0x13500ed520432,0x13700ed520433,0x13800ed520434,0x13600e7510434,0x13700e7510435,0x11f00e7510336,0x11e00e0500337,0x11f00e0500338,0x11d00d94f0338,0xf300d94f0238,0x11e00d94f0339,0xf300d14e0239,0xf300d14e023a,0xf300ca4d023a,0xf300ca4d023b,0xf200c24c023b,0xc200c24c013c,0xb900b94b013c,0xb900b94b013d,0xb100b14a013d,0xb100b14a003d,0xb000a849013e,0x9e009e48003e,0x94009447003e,0x3f003f,0x3e003f,0x3c003e,0x3b003e,0x3a003d,0x39003d,0x38003c,0x37003c,0x37003b,0x36003b,0x35003a,0x350039,0x340039,0x340038,0x330038,0x330037,0x320036,0x310035,0x310034,0x300033,0x300032,0x300031,0x2f0030,0x2f0130,0x2f012f,0x2f002e,0x2f012e]
  | 48 => #[0x2f012d,0x2f012c,0x2f012b,0x2e012b,0x2e022a,0x2f022a,0x2f0229,0x2e0229,0x2e0228,0x2f0228,0x2f0227,0x2e0226,0x2f0226,0x2f0326,0x2f0325,0x2f0224,0x2f0324,0x2f0323,0x2f0322,0x2f0321,0x2f0320,0x30041f,0x30041e,0x30041d,0x31041b,0x31041a,0x320518,0x320517,0x340612,0x36060e,0x37060c,0x38070a,0x81007d450a07,0x900089460909,0x910089460a09,0xa8009e480a0b,0xac009e480a0c,0xd000b94b0b10,0xda00c24c0b11,0xdd00c24c0b12,0xe700ca4d0b13,0xf000d14e0b14,0xf900d94f0b15,0xfd00d94f0b16,0x10300e0500c16,0x10700e0500c17,0x11000e7510c18,0x11300e7510c19,0x12000f4530c1a,0x12400f4530c1b,0x12e00fa540d1c,0x13200fa540d1d,0x1380100550c1e,0x13a0100550d1e,0x1420106560d1f,0x14a010c570d20,0x1510112580d21,0x1550112580d22,0x15f0118590e23,0x167011d5a0e24,0x16b011d5a0e25,0x17201235b0e26,0x17901285c0e27,0x181012d5d0e28]
  | 49 => #[0x185012d5d0e29,0x18b01325e0f29,0x19201385f0f2a,0x19601385f0f2b,0x19d013d600f2c,0x1a40141610f2d,0x1ab014161102e,0x1ae0146620f2f,0x1b2014662102f,0x1b9014b631030,0x1bc014b631031,0x1c30150641032,0x1c70150641132,0x1cd0154651133,0x1d10154651134,0x1d80159661135,0x1e6015e671237,0x1f10162681239,0x20f015e67153e,0x211015966153f,0x211015064163f,0x213014b63173f,0x20c014662173e,0x20a014161173e,0x20d014161183e,0x20b013d60183e,0x20401385f183d,0x20101325e183d,0x1fc01325e183c,0x1fd01325d193c,0x1f601325c193b,0x1f301325b193b,0x1ec01325a193a,0x1e40131591939,0x1e7013b591a39,0x1dc013a571a38,0x1d7013a571a37,0x1d4013a561a37,0x1cc0139551a36,0x1c40138541a35,0x1c60140541b35,0x1be013f531b34,0x1b5013d521b33,0x1ad013b511b32,0x1a40139501b31,0x19e0138501b30,0x19d013c4f1c30,0x197013b4f1c2f,0x19401394e1c2f,0x18e01374e1c2e,0x18b01354d1c2e,0x18501334d1c2d,0x18201314c1c2d,0x17c012f4c1c2c,0x173012a4b1c2b,0x175012f4b1d2b,0x16f012c4b1d2a,0x16501274a1d29,0x1610124491d29,0x15b0121491d28,0x155011e491d27,0x151011b481d27,0x14b0118481d26,0x1410111471d25]
  | 50 => #[0x13b010e471d24,0x13d0111471e24,0x138010d461e24,0x1320109461e23,0x12c0105461e22,0x12100fd451e21,0x11b00f9451e20,0x11600f5441e20,0x11000f0441e1f,0x10900ec441e1e,0xff00e5431f1d,0xf800e0431f1c,0xf200db431f1b,0xec00d6421f1b,0xe600d0421f1a,0xdf00cb421f19,0xd200c0411f18,0xcb00ba411f17,0xc400b5411f16,0xc500b6412016,0xbe00b0412015,0xa8009d402013,0xa00096402012,0x990090402011,0x7600703f200e,0x7700713f210e,0x6e00693f210d,0x6500603f210c,0x5c00583f210b,0x520051412306,0x7b007842240a,0x99009343240d,0xb400ac442410,0xbb00b2442411,0xc800bf452512,0xce00c3452413,0xcf00c4452513,0xdb00d0462514,0xe200d5462515,0xf400e4472517,0xff00ee482518,0x10500f3482519,0x11000fd49251a,0x116010149251b,0x117010349261b,0x11d010749261c,0x12801104a261d,0x13301194b261e,0x139011d4b261f,0x14301254c2620,0x14d012d4d2621,0x15301314d2622,0x15801374e2722,0x15e013b4e2723,0x16801424f2724,0x1720149502725,0x178014d502726,0x17b0150512726,0x1810154512727,0x18b015a522728,0x191015e522729,0x1940161532729,0x1950163532829,0x19e016954282a]
  | 51 => #[0x1a3016a54272b,0x1a4016d54282b,0x1ae017255282c,0x1b7017856282d,0x1c0017d57282e,0x1c9018258282f,0x1d10186592830,0x1d3018a592930,0x1dc018f5a2931,0x1e501935b2932,0x1eb01955b2933,0x1ed01975c2933,0x1f6019b5d2934,0x1fe019e5e2935,0x20901a65f2a36,0x20a01a3602936,0x21101a9602a37,0x21a01ac612a38,0x21c01ad622a38,0x22201af622a39,0x22501b0632a39,0x22d01b2642a3a,0x22f01b7642b3a,0x23701ba652b3b,0x24101bc672b3c,0x24a01be682b3d,0x24c01bf692b3d,0x26401ce6d2d3f,0x26001d36d2e3e,0x23301cb682f38,0x1c201935c312a,0x1ba018f5b3229,0x1b101885a3228,0x1980176583225,0x18f016f573224,0x1860168563223,0x176015c553221,0x16d0154543220,0x164014d53331f,0x15a014552331e,0x154014052331d,0x14a013851331c,0x13601264f331a,0x12501184e3318,0xff00f54b3314,0xf900f04b3313,0xee00e64a3412,0xe200db493411,0xc400bf47340e,0x8d008b443409,0x760075433407,0x3e3503,0x3b3609,0x3b360a,0x3a360c,0xa00073a360d,0x43003e393610,0x54004d383612,0x64005d383613,0x72006a383614,0x7f0076383615,0x8b0082383616,0x98008d373618,0x99008e373718]
  | 52 => #[0xa40099373719,0xaf00a337371a,0xba00ac37371b,0xc400b637371c,0xce00bf37371d,0xd800c737371e,0xe100d037371f,0xeb00d8373720,0xf400e0373721,0xfd00e8373722,0x10600f0373723,0x10f00f8373724,0x11800ff373725,0x126010c383726,0x1300114383827,0x138011b383828,0x137011a383728,0x1410122383829,0x14e012d39382a,0x156013439382b,0x15e013a39382c,0x163013f3a382c,0x16b01453a382d,0x173014b3a382e,0x177014f3b382e,0x17f01553b382f,0x187015b3b3830,0x18b015f3c3830,0x19301653c3831,0x19b016a3c3832,0x19f016e3d3832,0x1a601733d3833,0x1b2017c3e3834,0x1b3017e3e3934,0x1bb01843e3935,0x1bd01853f3835,0x1bf01873f3935,0x1c6018c3f3936,0x1ca018f403936,0x1d10194403937,0x1d40197413937,0x1dc019c413938,0x1df019e423938,0x1e701a3423939,0x1e901a5433939,0x1f401ac44393a,0x1fe01b345393b,0x20101b646393b,0x20801ba46393c,0x20b01bc47393c,0x21501c248393d,0x21801c449393d,0x21901c7493a3d,0x21a01c74a393d,0x21c01c94a3a3d,0x22801d14c3a3e,0x22b01d34d3a3e,0x24301e4543a3f,0x24501e6553a3f,0x24101e4563a3e,0x24201e7563b3e,0x24501e9573b3e,0x24301e6573a3e,0x24001e7583b3d]
  | 53 => #[0x24201e9593b3d,0x23b01e5593b3c,0x23701e45a3b3b,0x23001e05a3b3a,0x23201e25b3b3a,0x22c01df5b3b39,0x22501db5b3b38,0x21e01d75b3b37,0x22101d95c3b37,0x21a01d65c3b36,0x21301d25c3b35,0x20d01ce5c3b34,0x20601ca5c3b33,0x1ff01c65c3b32,0x1fd01c45b3b32,0x1f601c05b3b31,0x1f001bc5b3b30,0x1e901b75b3b2f,0x1ea01b95b3c2f,0x1e401b55b3c2e,0x1dc01af5b3b2d,0x1da01ae5a3c2d,0x1d401aa5a3c2c,0x1cc01a45a3b2b,0x1cd01a55a3c2b,0x1c701a15a3c2a,0x1bd0199593c29,0x1b70195593c28,0x1a70189583c26,0x1a10184583c25,0x197017c573c24,0x187016f563c22,0x181016b563c21,0x1680155543c1e,0x1580147533c1c,0x1470139523c1a,0x137012b513c18,0x12d0122503c17,0xc700c4493c0c,0x860085453c06,0x3a00292d3c18,0x510044293c1e,0x59004b283c1f,0x750065273c21,0x940080253c24,0xa3008f253c25,0xa90094243c26,0xbe00a6233c28,0xd100b7223c2a,0xe400c7213c2c,0xf000d2213c2d,0xf600d6203c2e,0x10200e1203c2f,0x10e00eb203c30,0x11400ef1f3c31,0x11f00f91f3c32,0x12a01021f3c33,0x135010b1f3c34,0x14001141f3c35,0x14a011d1f3c36,0x15501251f3c37,0x15f012d1f3c38,0x16a01351f3c39,0x174013d1f3c3a]
  | 54 => #[0x1820149203c3b,0x18c0150203c3c,0x18a014e203b3c,0x1900154213c3c,0x1980158213b3d,0x199015b213c3d,0x19b015c223b3d,0x1a90166233b3e,0x1ad016a243b3e,0x1cb01832a3b3f,0x1cf01862b3b3f,0x1d201892c3b3f,0x1cd01862d3b3e,0x1d1018a2e3b3e,0x1d4018d2f3b3e,0x1cb01872f3b3d,0x1cf018a303b3d,0x1d2018d313b3d,0x1ca0187313b3c,0x1cc0188323a3c,0x1cd018a323b3c,0x1cf018b333a3c,0x1c70185333a3b,0x1ca0188343a3b,0x1ce018b353a3b,0x1c50185353a3a,0x1c90188363a3a,0x1c40186373a39,0x1bf0183383a38,0x1bb0181393a37,0x1b6017f3a3a36,0x1ba01823b3a36,0x1b2017c3b3a35,0x1ae017a3c3a34,0x1a901773d3a33,0x1a101723d3a32,0x1a501753e3a32,0x19d016f3e3a31,0x1a101733f3a31,0x199016d3f3a30,0x19201673f3a2f,0x194016940392f,0x195016b403a2f,0x18e0165403a2e,0x18d016340392e,0x188016141392d,0x181015b41392c,0x17d015942392b,0x175015342392a,0x1710151433929,0x16a014b433928,0x1620145433927,0x15f0143443926,0x158013d443925,0x1500137443924,0x1490131443923,0x141012b443922,0x146012f453922,0x13e0129453921,0x1370123453920,0x130011d45391f,0x128011645381e,0x129011745391e,0x121011145391d]
  | 55 => #[0x119010a45381c,0x112010445381b,0x10b00fd45381a,0x10400f7453819,0xfd00f1453818,0xf600eb453817,0xef00e5453816,0xe800de453815,0xe000d8453814,0xd900d2453813,0xd200cb453812,0xcb00c5453811,0xc500bf453810,0xa900a544380d,0xa2009e44370c,0xa2009e44380c,0x7d007c433708,0x3c3704,0x38360c,0x37360d,0x333613,0x50004323615,0x30002313516,0x80005303517,0xc00082f3518,0x3200282f3519,0x38002d2e351a,0x3e00322d351b,0x4400372c351c,0x6200532b351e,0x6700572a351f,0x6d005c293520,0x720061283521,0x70005e283421,0x8a0076273523,0x7c0068263423,0x880072243425,0x9e0086233427,0xa4008b223428,0xaa0090213429,0xb0009420342a,0xb700991f342b,0xc500a61f342c,0xce00ac1d332e,0xcd00aa1b332f,0xe700bf193332,0xed00c4183333,0x13e00fb112f3e,0x14000fc122e3e,0x13a00f8132e3d,0x13400f4142e3c,0x12e00f1152e3b,0x13000f2162d3b,0x12a00ee172d3a,0x12500eb182d39,0x11f00e7192d38,0x11a00e31a2d37,0x11f00e91b2d37,0x11400e01b2d36,0x11700e21c2c36,0x11200de1d2c35,0x10c00db1e2c34,0x10700d81f2c33,0x10200d4202c32]
  | 56 => #[0xfd00d1212c31,0xf800ce222c30,0xf100c8232b2f,0xec00c4242b2e,0xe800c1252b2d,0xe300be262b2c,0xdf00bc272b2b,0xda00b9282b2a,0xd600b6292b29,0xcb00ac292b28,0xd000b12a2a28,0xc400a72a2a27,0xc100a42b2a26,0xbd00a22c2a25,0xb900a02d2a24,0xb6009d2e2a23,0xaa00932e2a22,0xa700912f2a21,0xa5008f2f2921,0xa4008f302a20,0x9f008b31291f,0x93008031291e,0x90007f32291d,0x8e007e33291c,0x81007233291b,0x80007134291a,0x710064352918,0x620057352917,0x6f0063362817,0x600056372815,0x52004a382813,0x4700413a2810,0x33002d3a270f,0x23001e3b270d,0x11000e3c270b,0x3e2706,0x4a0049402507,0x530051402508,0x5c0059402509,0x64006140250a,0x6d006940250b,0x75007140250c,0x74007040240c,0x7d007740240d,0x85007f40240e,0x8c008640240f,0x94008d402410,0xa200983f2413,0xaa009f3f2414,0xb100a53f2315,0xb900ac3f2316,0xb900aa3e2317,0xc100b13e2318,0xc900b83e2319,0xd000be3e231a,0xd100be3d231b,0xd900c43d231c,0xd800c23d221c,0xdf00c93d221d,0xe100c83c221e,0xe800cf3c221f,0xea00cf3b2220,0xf200d53b2221,0xfa00db3b2222]
  | 57 => #[0xf300d53a2222,0xfb00db3a2223,0xfa00d93a2123,0xfc00d9392124,0x10400df392125,0x10600e0382126,0x10e00e6382127,0x10800e0372127,0x11000e6372128,0x11300e7362129,0x11800ea36202a,0x11300e535202a,0x11b00ea35202b,0x11e00eb34202c,0x12100ec33202d,0x12900f133202e,0x12400ed32202e,0x12c00f232202f,0x12400ea311f2f,0x12c00f0311f30,0x12f00f1301f31,0x13300f22f1f32,0x13600f32e1f33,0x13900f42d1f34,0x13100eb2c1e34,0x13a00f02c1e35,0x13500ec2b1e35,0x13d00f22b1e36,0x13800ed2a1e36,0x14100f32a1e37,0x13c00ef291e37,0x14500f4291e38,0x14000f0281e38,0x14500f0281d39,0x14000ec271d39,0x13b00e8261d39,0x14400ed261d3a,0x13f00e9251d3a,0x14300eb241d3b,0x13e00e7231d3b,0x14700ec231d3c,0x13e00e3221c3c,0x13900df211c3c,0x13d00e0201c3d,0x13800dc1f1c3d,0x14100e21f1c3e,0x13800d81e1b3e,0x13300d41d1b3e,0x13700d61c1b3f,0x13200d21b1b3f,0x12300c3191a3f,0x11e00bf181a3f,0x11300b417193f,0x10d00b016193f,0x10300a916193e,0xfd00a216183e,0xec009615183d,0xe0008f15183c,0xda008815173c,0xce008015173b,0xc1007715173a,0xba006f15163a,0xb4006d151739,0xad0066151639]
  | 58 => #[0xa80063161638,0x990059161637,0x89004d161636,0x7a0041171535,0x60002f181533,0x2a000c191431,0x3c0d04,0x680064430c06,0x88007f450b09,0xb8009e480b0f,0xc200a8490a10,0xc600a8490a11,0xdd00b94b0a14,0xdc00b94b0914,0xeb00c24c0a16,0xe900c24c0916,0xec00c24c0917,0xf900ca4d0919,0x10600d14e091b,0x10600d14e081c,0x11200d94f081e,0x11600d94f081f,0x11900d94f0820,0x11d00e0500721,0x12100e0500821,0x12500e0500822,0x12400e0500723,0x12700e0500724,0x12f00e7510725,0x13200e7510726,0x13500e7510727,0x12f00e7510627,0x13200e7510628,0x13500e7510629,0x13800e751062a,0x13a00e751062b,0x13d00e751062c,0x14000e751062d,0x13600e751052d,0x13900e751052e,0x13b00e751052f,0x13e00e7510530,0x13a00e0500530,0x13d00e0500531,0x12e00e0500431,0x13000e0500432,0x13100e0500433,0x13100d94f0434,0x13200d94f0435,0x11b00d94f0336,0x11a00d14e0337,0x11b00d14e0338,0x11900ca4d0338,0xf200ca4d0238,0x11a00ca4d0339,0x11900c24c0339,0xf200c24c0239,0xf200c24c023a,0xf100b94b023a,0xf100b94b023b,0xf000b14a023b,0xb100b14a013c,0xb000a849013c,0xb0009e48013d]
  | 59 => #[0xaf009447013d,0x94009447003d,0xaf008946013e,0x89008946003e,0x7d007d45003e,0x70007044003e,0x3d003f,0x3c003f,0x3b003f,0x3a003e,0x39003e,0x38003e,0x38003d,0x37003d,0x36003d,0x35003c,0x34003b,0x33003b,0x33003a,0x32003a,0x320039,0x310039,0x310038,0x300037,0x300036,0x2f0036,0x2f0035,0x2f0034,0x2e0034,0x2e0033,0x2e0032,0x2e0031,0x2d0031,0x2d0030,0x2d0130,0x2d012f,0x2d002e,0x2d012e,0x2d012d,0x2d012c,0x2d012b,0x2d022a,0x2d0229,0x2d0228,0x2d0227,0x2d0226,0x2d0326,0x2d0325,0x2d0224,0x2e0324,0x2e0323,0x2e0322,0x2e0321,0x2e0320,0x2f041f,0x2f041e,0x2f041d,0x30041c,0x30041b,0x30041a,0x310419,0x310418,0x310518,0x310517]
  | 60 => #[0x320516,0x320515,0x330514,0x330513,0x330613,0x340611,0x35060f,0x36060d,0x37060b,0x9d0094470a0a,0xb700a8490a0d,0xc100b14a0a0e,0xcc00b94b0b0f,0xec00d14e0b13,0x11800ed520c19,0x12800fa540c1b,0x1360100550d1d,0x1590118590d22,0x16e01235b0e25,0x1e80159661238,0x1f2015e67123a,0x1fb015e67133b,0x1ff015e67133c,0x203015e67143c,0x207015e67143d,0x20b015e67143e,0x20d015966153e,0x20f015465153f,0x20f014b63163f,0x210014662173f,0x20d014662163f,0x20e014161173f,0x207013d60173e,0x20901385f183e,0x20601325e183e,0x1ff012d5d183d,0x1f701285c183c,0x1f801325b193c,0x1f101325a193b,0x1ee013159193b,0x1e9013159193a,0x1e6013158193a,0x1e4013157193a,0x1de0131571939,0x1e1013a571a39,0x1d9013a561a38,0x1d70139551a38,0x1ce0139541a37,0x1c90138541a36,0x1c60138531a36,0x1be0137521a35,0x1c0013e521b35,0x1b8013d511b34,0x1af013b501b33,0x1a601384f1b32,0x19d01364e1b31,0x19801344e1b30,0x19a013a4e1c30,0x19701394d1c30,0x19101374d1c2f,0x18e01354c1c2f,0x18801334c1c2e,0x17e012f4b1c2d,0x175012a4a1c2c]
  | 61 => #[0x16b0125491c2b,0x16d012a491d2b,0x1670127491d2a,0x15e0121481d29,0x154011b471d28,0x14d0118471d27,0x1470114471d26,0x1430111461d26,0x13d010e461d25,0x1320106451d24,0x1340109451e24,0x12e0105451e23,0x12300fd441e22,0x11c00f9441e21,0x11800f5431e21,0x11100f0431e20,0x10b00ec431e1f,0xff00e2421e1e,0xfa00e0421f1d,0xf300db421f1c,0xe700d0411f1b,0xe000cb411f1a,0xd900c5411f19,0xcb00ba401f18,0xc400b4401f17,0xbd00ae401f16,0xbe00af402016,0xb700a9402015,0xaf00a3402014,0x9f00943f2013,0x97008d3f2012,0x8f00863f2011,0x87007f3f2010,0x7e00773f200f,0x5b0059412807,0x630060412808,0x6a0068412809,0x72006f41280a,0x84008042280b,0x84008142290b,0x8b008742290c,0x92008e42290d,0x9a009442290e,0xa2009c43290e,0xa900a243290f,0xb000a9432910,0xb700af432911,0xc400bb442912,0xcb00c1442913,0xd900ce452a14,0xdf00d4452a15,0xe500d8452916,0xeb00df462a16,0xf200e4462a17,0xf900ea462a18,0x10400f4472a19,0x10b00f9472a1a,0x1160103482a1b,0x11c0108482a1c,0x1270112492a1d,0x12f0118492b1e,0x133011c4a2b1e,0x13901214a2b1f,0x144012a4b2b20]
  | 62 => #[0x14a012e4b2b21,0x14e01324c2b21,0x15501374c2b22,0x15f013f4d2b23,0x16501434d2b24,0x16901474e2b24,0x16f014b4e2b25,0x17901524f2b26,0x18001594f2c27,0x184015c502c27,0x18a0160502c28,0x1940167512c29,0x197016a522c29,0x19d016d522c2a,0x1a30171522c2b,0x1a70174532c2b,0x1ad0178532c2c,0x1b0017a542c2c,0x1b6017e542c2d,0x1b90180552c2d,0x1bf0184552c2e,0x1c20186562c2e,0x1ca018c562d2f,0x1d30192572d30,0x1d60194582d30,0x1dc0197582d31,0x1e5019c592d32,0x1ee01a15a2d33,0x1f701a65b2d34,0x20001ab5c2d35,0x20101ae5c2e35,0x20a01b25d2e36,0x20d01b45e2e36,0x21301b65e2e37,0x21c01ba5f2e38,0x21e01bc602e38,0x22401be602e39,0x22701bf612e39,0x22d01c1612e3a,0x22f01c3622e3a,0x23101c7622f3a,0x23901ca632f3b,0x23c01cb642f3b,0x24201cd642f3c,0x24401ce652f3c,0x24a01d0652f3d,0x24d01d1662f3d,0x24f01d2672f3d,0x25701d867303e,0x25901d968303e,0x25b01da69303e,0x26301dc6a303f,0x26701e26b313f,0x26101e06b313e,0x26301e56b323e,0x25d01e46b323d,0x24f01df6a323b,0x21001c8633433,0x20701c3623432,0x1fe01be613431,0x1f501b8603430,0x1e601af5f342e,0x1dd01a95e342d,0x1d501a55d352c]
  | 63 => #[0x1ce019f5d342b,0x1cc019f5c352b,0x1c6019b5c352a,0x1bd01945b3529,0x1b4018d5a3528,0x1ab0186593527,0x1a1017f583526,0x19b017b583525,0x1920173573524,0x188016c563523,0x17f0164553522,0x1790160553521,0x16f0158543520,0x1700159543620,0x166015053361f,0x15c014852361e,0x156014352361d,0x14c013b51361c,0x142013250361b,0x13801294f361a,0x12d011f4e3619,0x127011a4e3618,0x11c01114d3617,0x116010b4d3616,0x10b01024c3615,0x10000f74b3614,0xf500ed4a3613,0xef00e74a3612,0xe300dc493611,0xe300dd493711,0xc400c047370e,0xb100ae46370c,0xa300a045370b,0x9d009a45370a,0x8e008c443709,0x770076433707,0x3c3806,0x3c3807,0x3b3808,0x3a380a,0x3a380b,0x39380d,0x39380e,0x38380f,0x2b0026383810,0x45003f383911,0x44003e373912,0x56004f373813,0x570050373913,0x670060373914,0x76006e373915,0x83007a373916,0x85007b363917,0x910087363918,0x9d0092363919,0xa9009d36391a,0xb400a736391b,0xbe00b036391c,0xc900ba36391d,0xd300c336391e,0xdd00cc36391f,0xd600c535391f,0xe700d4363920,0xf000dd363921]
  | 64 => #[0xf300df353922,0xfa00e5363922,0x10300ed363923,0x10c00f5363924,0x11600fe363a25,0x11f0106363a26,0x11e0104363926,0x128010d363a27,0x1310115363a28,0x13f0121373a29,0x1470128373a2a,0x150012f373a2b,0x1580136373a2c,0x15d013a383a2c,0x1650140383a2d,0x16d0147383a2e,0x171014b393a2e,0x18e01613a3a31,0x19601673a3a32,0x1b5017f3c3a35,0x1b901833d3a35,0x1c101883d3a36,0x1c4018b3e3a36,0x1ce01933e3b37,0x1d101963f3b37,0x1d701993f3a38,0x1d9019b3f3b38,0x1e401a3403b39,0x1e701a5413b39,0x1ee01aa413b3a,0x1f101ad423b3a,0x1f901b1423b3b,0x1fc01b4433b3b,0x1fe01b6443b3b,0x20601bb443b3c,0x20901bd453b3c,0x21001c1453b3d,0x21301c4463b3d,0x21601c6473b3d,0x21801c8483b3d,0x22001cc483b3e,0x22201ce493b3e,0x22501d04a3b3e,0x22701d24b3b3e,0x23601dc4e3b3f,0x23801de4f3b3f,0x23b01e0503b3f,0x23c01e2503c3f,0x23f01e4513c3f,0x23d01e1513b3f,0x24101e6523c3f,0x24001e3523b3f,0x24401e8533c3f,0x23d01e4533c3e,0x23f01e6543c3e,0x24101e8553c3e,0x23a01e4553c3d,0x23d01e6563c3d,0x23601e3563c3c,0x23801e4573c3c,0x23101e1573c3b,0x23301e3583c3b,0x22d01df583c3a,0x22801dd593c39]
  | 65 => #[0x22101d9593c38,0x21a01d6593c37,0x21d01d85a3c37,0x21601d45a3c36,0x20f01d05a3c35,0x20901cc5a3c34,0x20201c85a3c33,0x1fb01c45a3c32,0x1f401bf5a3c31,0x1ee01bb5a3c30,0x1e401b4593c2f,0x1de01b0593c2e,0x1c701a0583c2b,0x1c1019b583c2a,0x1aa018a573c27,0x19a017e563c25,0x18a0171553c23,0x17a0164543c21,0x9e0089233b26,0xa4008e223b27,0xab0093213b28,0xba00a1213b29,0xc000a6203b2a,0xce00b2203b2b,0xdb00be203b2c,0xd400b71f3b2c,0xe100c31f3b2d,0xee00ce1f3b2e,0xf400d21e3b2f,0x10000dd1e3b30,0x10c00e71e3b31,0x10600e21d3b31,0x11200ec1d3b32,0x11d00f51d3b33,0x12900ff1d3b34,0x13401081d3b35,0x13f01111d3b36,0x14a011a1d3b37,0x15401221d3b38,0x15f012a1d3b39,0x16901331d3b3a,0x16701301d3a3a,0x173013a1d3b3b,0x17101381d3a3b,0x175013c1e3a3b,0x17f01431e3a3c,0x189014b1e3a3d,0x18d014f1f3a3d,0x1920152203a3d,0x19b0159203a3e,0x19f015d213a3e,0x1b0016a233a3f,0x1b4016e243a3f,0x1b80171253a3f,0x1bb0174263a3f,0x1b9017126393f,0x1bf0177273a3f,0x1bd017527393f,0x1c0017828393f,0x1c4017b29393f,0x1bf01782a393e,0x1c2017b2b393e,0x1c6017e2c393e,0x1c1017b2d393d]
  | 66 => #[0x1c4017e2e393d,0x1bf017c2f393c,0x1c3017f30393c,0x1c6018231393c,0x1be017c31393b,0x1c1017f32393b,0x1c0017d32383b,0x1bc017d33393a,0x1bb017a33383a,0x1be017d34383a,0x1b60178343839,0x1ba017b353839,0x1b10175353838,0x1b50178363838,0x1ad0173363837,0x1b00176373837,0x1ac0174383836,0x1a80171393835,0x1a0016b393834,0x1a3016f3a3834,0x19b01693a3833,0x19701673b3832,0x19201633c3731,0x19701683d3831,0x18f01623d3830,0x186015b3d372f,0x18a015e3e372f,0x18201593e372e,0x17e01563f372d,0x17701513f372c,0x173014f40372b,0x16c014940372a,0x1680147413729,0x1600141413728,0x15d013e423727,0x1550139423726,0x14e0133423725,0x1520136433725,0x14a0131433724,0x143012b433723,0x1420129433623,0x13b0123433622,0x133011d433621,0x1370121443621,0x130011b443620,0x129011544361f,0x122010f44361e,0x11a010944361d,0x113010344361c,0x10c00fd44361b,0x10500f744361a,0xfd00f0443619,0xf600ea443618,0xef00e4443617,0xe800de443616,0xe100d7443615,0xd900d0443514,0xd200ca443513,0xcb00c3443512,0xc400bd443511,0xbd00b7443510,0xb600b044350f,0xaf00aa44350e,0xa700a243350e]
  | 67 => #[0xa0009c43350d,0x99009543350c,0x92008f43350b,0x8b008843350a,0x6b006a423507,0x6b0069423407,0x640063423506,0x3e3401,0x3d3403,0x3c3404,0x3c3305,0x3b3407,0x3a3308,0x39330a,0x38330c,0x37330d,0x37330e,0x36330f,0x353310,0x353311,0x343311,0x343312,0x333212,0x333313,0x333314,0x323215,0x313216,0x303217,0x2f3218,0x26001c2f3219,0x2d00222e321a,0x3300282d321b,0x3a002d2c321c,0x4100332b321d,0x5a004b2b321e,0x6000502a321f,0x5d004d2a311f,0x630051293120,0x680056283121,0x6e005b273122,0x81006c273123,0x740060263123,0x860070263124,0x7a0065253124,0x8c0075253125,0x80006a243125,0x91007a243126,0x86006f233126,0x97007e233127,0x9d0083223128,0x9a0080223028,0xa30087213129,0xa6008920302a,0xac008e1f302b,0xb200931e302c,0xb900971d302d,0xbf009c1c302e,0xc500a11b302f,0xcb00a61a3030,0xd900b11a3031,0xd200aa193031,0xcf00a7192f31,0xdc00b3192f32,0xe200b7182f33]
  | 68 => #[0x11700d8132a3b,0x11900d914293b,0x11300d515293a,0x10d00d2162939,0x11300d7172939,0x10800ce172938,0x10200ca182937,0xff00c7182837,0x10500cc192837,0xf900c3192836,0x10000c91a2836,0xfa00c51b2835,0xee00bc1b2834,0xf500c21c2834,0xf000bf1d2833,0xed00bb1d2733,0xf600c51e2833,0xeb00bb1e2832,0xdc00ae1e2731,0xe300b51f2731,0xde00b1202730,0xd900ae21272f,0xe000b522272f,0xd400ab22272e,0xdb00b223272e,0xcf00a823272d,0xd700af24272d,0xcb00a524272c,0xc800a224262c,0xc3009f25262b,0xcb00a626262b,0xbf009c26262a,0xbb0099272629,0xb70097282628,0xb30094292627,0xa60089292626,0xaf00922a2626,0xa000842a2525,0xa9008c2b2525,0x9c00812b2524,0xa6008a2c2524,0x99007f2c2523,0x96007d2d2522,0x8800712d2521,0x93007b2e2521,0x85006f2e2520,0x90007a2f2520,0x82006e2f251f,0x8b007630241f,0x80006c30251e,0x7d006b31251d,0x6c005b31241c,0x79006832241c,0x6b005b32241b,0x69005a33241a,0x69005a342419,0x59004b342418,0x46003a342417,0x58004c352417,0x59004d362416,0x47003d362415,0x45003a362315,0x47003d372314,0x310029372313]
  | 69 => #[0x372312,0x36002e382312,0x160010382311,0x3a0033392311,0x21001b392310,0x39230f,0x2b00253a230f,0x3a230e,0x3a230d,0x3a220d,0x3b220c,0x3b220b,0x3c220a,0x3c2209,0x3d2208,0x3d2207,0x3e2205,0x3f2102,0x370036402005,0x40003e402006,0x490047402007,0x51004f402008,0x5a0057402009,0x62005e40200a,0x61005e401f0a,0x6a0065401f0b,0x72006d401f0c,0x790074401f0d,0x81007b401f0e,0x890081401f0f,0x910088401f10,0x98008f401f11,0xa00095401f12,0x95008b3f1e12,0x9d00913f1e13,0xa500983f1e14,0xac009e3f1e15,0xb400a53f1e16,0xbb00ab3f1e17,0xb300a33e1e17,0xbb00a93e1e18,0xc300b03e1e19,0xc900b43e1d1a,0xc100ad3d1d1a,0xc900b33d1d1b,0xd100b93d1d1c,0xd800bf3d1d1d,0xd900be3c1d1e,0xe100c43c1d1f,0xe200c33b1d20,0xe900c93b1d21,0xe800c63b1c21,0xef00cc3b1c22,0xe900c63a1c22,0xf100cc3a1c23,0xf200cc391c24,0xfa00d1391c25,0xf400cc381c25,0xfc00d1381c26,0x10300d6381c27,0xfe00d1371c27,0x10300d3371b28,0x10500d3361b29,0x10d00d8361b2a]
  | 70 => #[0x10700d3351b2a,0x10f00d8351b2b,0x11100d9341b2c,0x11900de341b2d,0x11400d9331b2d,0x11900da331a2e,0x11400d5321a2e,0x11c00da321a2f,0x11600d6311a2f,0x11e00db311a30,0x12100db301a31,0x11c00d72f1a31,0x12400db2f1a32,0x12700dc2e1a33,0x12300d72e1933,0x11e00d32d1933,0x12600d72d1934,0x12100d32c1934,0x12900d82c1935,0x12c00d92b1936,0x12700d52a1936,0x12f00d92a1937,0x12a00d5291937,0x12600d0291837,0x12a00d0281838,0x12d00d1271839,0x13000d226183a,0x12b00ce25183a,0x12f00ce24183b,0x12a00c824173b,0x12500c423173b,0x12e00c923173c,0x12800c522173c,0x12300c121173c,0x11e00bb21163c,0x12700c220173d,0x12200bb20163d,0x11c00b71f163d,0x12500bc1f163e,0x12000b81e163e,0x11b00b41d163e,0x10f00a91c153e,0x11900ae1c153f,0x11300aa1b153f,0x10d00a61a153f,0x101009a19143f,0xfb009518143f,0xf5009117143f,0xe7008416133f,0xdc007e16133e,0xd5007815133e,0xcd007015123e,0xc1006915123d,0xb9006314123d,0xac005a14123c,0xb5006115123c,0xa2005114113c,0x9e004f15113b,0x94004814113b,0x8f004615113a,0x84003e14113a,0x7f003b151139,0x720031151039,0x5e0024151038]
  | 71 => #[0x440015151037,0x580021161037,0x3c0011161036,0x1d0004160f36,0x161035,0x170f35,0x170f34,0x180f33,0x190e31,0x640061430606,0x83007d450509,0x9c009447040c,0xaa009e48040e,0xac009e48040f,0xb600a8490410,0xb900a8490411,0xc300b14a0412,0xce00b94b0414,0xca00b94b0314,0xcc00b94b0315,0xd400c24c0316,0xd700c24c0317,0xd900c24c0318,0xdf00ca4d0318,0xe100ca4d0319,0xd700ca4d0219,0xe300ca4d031a,0xea00d14e031b,0xde00d14e021b,0xdf00d14e021c,0xe100d14e021d,0xe500d94f021d,0xe600d94f021e,0xe700d94f021f,0xe800d94f0220,0xd900d94f0121,0xe000e0500121,0xe000e0500122,0xe000e0500123,0xe000e0500124,0xe000e0500125,0xe000e0500025,0xe700e7510126,0xe700e7510027,0xe700e7510028,0xe700e7510029,0xe700e751002a,0xe700e751002b,0xe700e751002c,0xe700e751002d,0xe700e751002e,0xe700e751002f,0xe000e050002f,0xe000e0500030,0xe700e7510030,0xe000e0500031,0xe000e0500032,0xe000e0500033,0xe000e0500034,0xd900d94f0034,0xd900d94f0035,0xd100d14e0036,0xd100d14e0037,0xca00ca4d0038]
  | 72 => #[0xca00ca4d0039,0xc200c24c0039,0xc200c24c003a,0xb900b94b003a,0xb900b94b003b,0xb100b14a003b,0xa800a849003c,0x9e009e48003c,0x9e009e48003d,0xa8000e3e013f,0xa5000e3d013f,0xa3000e3c013f,0xa0000e3b013f,0x9f000e3b013e,0xce001d3a023e,0xca001d39023e,0xc6001c38023e,0xc4001c38023d,0xbf001c37023d,0xdf002a37033d,0xda002a36033d,0xd6002a36033c,0xd1002935033c,0xc8002834033b,0xdf003634043b,0xd9003533043b,0xd5003533043a,0xcf003432043a,0xca0033320439,0xc40032310439,0xbe0031310438,0xca003c300538,0xc4003b300537,0xbe003a300536,0xb700382f0536,0xb000362f0535,0xc000432f0635,0xb900412f0634,0xaa003c2e0633,0xa2003a2e0632,0x9a00372e0631,0x88002f2d0630,0x96003b2d0730,0x8d00382d072f,0x8400342d072e,0x7a002f2d072d,0x6f002a2d072c,0x7c00352d082c,0x71002f2d082b,0x6300242d072b,0x6500292d082a,0x5800212d0829,0x4800192d0828,0x34000e2d0827,0x1000012d0826,0x32000f2d0926,0x2d0925,0x2d0924,0x2d0923,0x2e0923,0x2e0922,0x2e0a21,0x2e0a20,0x2e0920]
  | 73 => #[0x2e0a1f,0x2f0a1f,0x2f0a1e,0x2f0a1d,0x2f0a1c,0x300a1c,0x300a1b,0x300b1a,0x310b19,0x310b18,0x310b17,0x320b17,0x320b16,0x320b15,0x330b14,0x330b13,0x330c13,0x340c12,0x340c11,0x340c10,0x350c0f,0x360c0e,0x360c0d,0x370d0c,0x370c0b,0x380d0a,0x390d08,0x3c0e03,0x83007f451007,0x94008e461009,0xb000a648100c,0xd600c34b1110,0xe400cc4c1112,0xee00d14d1113,0x10500db4f1116,0x10f00e5501217,0x11d00e8511219,0x12e00f453121b,0x13d00fa54131d,0x145010055131e,0x14e010656131f,0x15a010c571321,0x1620112581322,0x16c0118591423,0x179011d5a1425,0x18101235b1426,0x194012d5d1429,0x1db014b631733,0x1e70150641735,0x1f30154651737,0x1f60154651837,0x1fd0159661838,0x2020159661839,0x206015966183a,0x209015966193a,0x20e015966193b,0x210015e67193b,0x215015e67193c,0x213015966193c,0x21a015e67193d,0x21b0159661a3d,0x2200159661a3e,0x2250154651b3f,0x2230150641b3f]
  | 74 => #[0x224014e631c3f,0x222014e621c3f,0x220014e611c3f,0x21a014e611c3e,0x21b0157601d3e,0x21901575f1d3e,0x21601565e1d3e,0x21101565e1d3d,0x20f01565d1d3d,0x20f015e5c1e3d,0x20a015e5c1e3c,0x207015e5b1e3c,0x205015e5a1e3c,0x1ff015d5a1e3b,0x1fd015d591e3b,0x1f7015d591e3a,0x1f70164581f3a,0x1f50163571f3a,0x1ef0162571f39,0x1ec0162561f39,0x1e60161561f38,0x1e40160551f38,0x1db015e541f37,0x1d50162532036,0x1cc015f522035,0x1c3015c512034,0x1c0015b502034,0x1ba0159502033,0x1b101554f2032,0x1b3015a4f2132,0x1b001584e2132,0x1aa01564e2131,0x1a401534e2130,0x1a101514d2130,0x19b014f4d212f,0x198014c4c212f,0x192014a4c212e,0x18e01474b212e,0x18801444b212d,0x18601454a222d,0x18001424a222c,0x176013c49222b,0x170013949222a,0x1660132482229,0x15c012b472228,0x1560127472227,0x14d0122462326,0x146011e462325,0x140011a462324,0x13b0116452324,0x1350111452323,0x12a0109442322,0x1230104442321,0x11800fb432320,0x11900fd432420,0x11200f843241f,0x10c00f343241e,0x10700ee42241e,0x10000e942241d,0xf900e342241c,0xf200de42241b,0xec00d841241b,0xe500d341241a,0xde00cd412419]
  | 75 => #[0xd100c1402418,0xd200c2402518,0xca00bc402517,0xc200b5402416,0xc300b6402516,0xbb00af402515,0xb400a9402514,0xac00a2402513,0xa300993f2513,0x9b00923f2512,0x93008b3f2511,0x8b00833f2510,0x82007c3f250f,0x7a00743f250e,0x7a00753f260e,0x71006c3f260d,0x6800643f260c,0x5f005b3f260b]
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
  k < 4818 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4800 : ∀ i : Fin 18, validPacked (4800+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4818) : validPacked i := by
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
  have hh := validCert_4800 ⟨i-4800,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨0,73,384,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x1600150014001300130012001100110010000f000f000e000d000c000c000b,0x230022002100210020001f001e001d001c001c001b001a0019001800180017,0x2d002d002c002c002b002a002a002a00290028002700260026002500250024,0x3a003a00390038003700360036003500340033003200310030002f002f002e,0x42004100410041004000400040003f003f003e003e003e003d003c003b003b,0x4c004b004a004a004900480048004700460045004500450044004400430042,0x530052005100510051005000500050004f004f004f004f004e004d004d004c,0x57005700560056005600550055005500550054005400540054005300530053,0x5a005a00590059005900580058005800580058005800580058005800580057,0x5d005d005c005b005b005b005b005b005b005a005a005a005a005a005a005a,0x6300630062006100610061006100600060005f005f005e005e005e005e005d,0x6c006b006b006a006a00690069006800680068006700660066006500640064,0x79007800770076007500740074007300730072007100700070006f006e006d,0x85008400830082008100810080007f007e007d007d007c007c007b007a0079,0x93009200910090008f008e008d008c008b008a008900880088008700870086,0xa000a0009f009e009d009c009b009a00990098009700960096009500950094,0xad00ac00ab00aa00a900a800a800a700a600a500a500a400a300a300a200a1,0xb900b800b700b700b600b500b500b400b300b200b100b100b000af00af00ae,0xc400c300c300c200c200c100c000c000bf00be00be00bd00bc00bb00ba00b9,0xd000cf00ce00ce00cd00cc00cb00ca00ca00c900c800c800c700c600c600c5,0xda00d900d900d800d800d700d700d600d500d500d400d400d300d200d200d1,0xe400e400e300e300e200e100e000e000df00df00de00dd00dc00db00db00db,0xee00ed00ec00ec00eb00ea00ea00e900e900e800e800e800e700e600e500e5,0xf800f700f700f700f600f500f500f400f300f200f200f200f100ef00f000ef,0x10201010101010000ff00fe00fe00fe00fd00fc00fc00fc00fb00fa00fa00f9,0x109010901080108010801070107010701060106010601050105010301040103,0x10f010e010e010e010d010d010d010c010c010c010b010b010b010a010a010a,0x1170116011601160114011401150114011301120112011101100110010f010f,0x11e011e011d011c011c011c011b011b011a011a011901190119011801180117,0x125012501250124012401230122012201210121012101200120011f011f011e,0x12e012d012d012c012b012a012a012901290128012801270127012701260126,0x13801370137013601360135013501340133013301330132013101310130012f,0x143014201410140013f013e013e013d013c013c013b013b013a013901390138,0x14f014f014e014d014c014b014b014a01490149014801470147014601450144,0x15d015d015c015b015a01590158015701560155015501540153015201510150,0x1690169016801670166016501650165016401630163016201610160015f015e,0x178017701760175017401730172017201710170016f016e016d016c016b016a,0x1860185018401840183018201810180017f017e017d017d017c017b017a0179,0x192019201910190018f018e018e018d018d018c018b018a0189018801880187,0x19d019c019c019b019a01990199019801980197019701960196019501940193,0x1a601a601a501a401a401a301a301a201a101a001a0019f019f019e019e019e,0x1ad01ad01ac01ac01ac01ab01ab01ab01aa01aa01aa01a901a801a701a701a7,0x1b301b201b101b101b001b001b001b001af01af01af01af01ae01ae01ae01ad,0x1b801b701b701b701b701b601b601b601b601b401b401b501b501b401b401b3,0x1bd01bd01bc01bc01bc01bb01bb01bb01bb01ba01ba01ba01b901b901b901b9,0x1c401c301c301c201c201c201c101c101c001bf01bf01bf01be01be01be01bd,0x1cf01ce01ce01ce01cd01cc01cb01ca01ca01c901c801c701c601c601c501c5,0x1d801d701d601d601d501d401d401d301d301d301d201d201d101d001d001cf,0x1e501e401e301e201e101e001e001df01de01dd01dc01dc01db01da01da01d9,0x1f001ef01ee01ee01ed01ec01eb01eb01ea01ea01e901e901e801e801e701e6,0x1fa01f901f801f801f701f601f601f501f501f401f401f301f201f201f201f1,0x204020402030203020202010201020001ff01ff01fe01fe01fd01fc01fc01fb,0x21102100210020f020e020d020c020b020b020a020902080207020602060205,0x21c021c021c021b021a021a0219021802170216021602150214021302130212,0xbe0226022600bc02250225022402230222022102200220021f021e021e021d,0x22d022c022b022a02290228022800c400c4022700c200c200c100c000c000bf,0x23b023a02390238023702360235023502340233023202310230022f022f022e,0x24802470246024502440244024302430242024202410240023f023e023d023c,0x254025302520251025102500250024f024f024e024d024c024b024a024a0249,0x25f025e025e025d025c025b025a025902590258025802580257025602550255,0x268026802670266026502650265026402630263026302620261026002600260,0x26d026e026d026d026d026c026c026b026b026b026a026a026a026902690268,0x26f026f026f026f026f026f026f026f026f026f026f026f026f026e026e026d,0x2710271027102700270027002700270027002700270027002700270026f026f,0x277027602760275027502750274027402740273027302720272027202710271,0x27d027d027d027c027c027b027b027b027b027a027a027a0279027802770277,0x28a0289028902880287028702860285028502840283028202810280027f027e,0x293029202920291029102900290028f028f028e028e028d028d028c028b028b,0x29f029e029d029c029b029b029a029a02990299029802980297029602950294,0x2ab02ab02aa02a902a802a702a702a602a502a402a402a302a202a102a102a0,0x2b802b702b702b602b502b402b302b202b202b102b102b002af02ae02ad02ac,0x2c402c302c302c202c102c002bf02be02bd02bd02bc02bc02bb02ba02ba02b9,0x2ce02cd02cd02cc02cb02ca02ca02c902c902c802c702c702c602c502c502c5,0x2d802d702d702d602d502d402d4000f000f000e000d02d302d202d102d002cf,0x2e402e302e202e102e002e002df02df02de02dd02dc02db02da02da02d902d9,0x2ef02ee02ee02ee02ed02ec02eb02ea02ea02e902e902e802e702e602e502e5,0x2fb02fa02f902f902f802f702f602f502f402f402f302f302f202f102f002f0,0x3040303030203020301030103010300030002ff02ff02ff02fe02fd02fc02fc,0x30e030d030d030c030c030b030a030a03090308030703070306030503050304,0x3170316031603160315031403130313031303120311031003100310030f030e,0x31e031e031d031d031d031d031c031c031b031a031a031a0319031903180318,0x3230323032303230322032203210321032003200320031f031f031f031f031e,0x329032803270327032703270327032603260326032503250325032503250324,0x330032f032f032e032c032d032c032c032b032b032b032b032a032a03290329,0x336033603360335033503340334033403330333033203310331033103300330,0x3410340033f033e033d033c033c033b033b033a033903380338033803370337,0x34d034c034b034a034a03490349034803480347034603450344034303430342,0x35a035903580357035603550354035303530352035203510350034f034e034e,0x368036703660365036403640363036203610360035f035e035d035d035c035b,0x3770376037503740373037203710370036f036f036e036d036c036b036a0369,0x38503840383038203810380037f037e037c037d037c037b037a037903780378,0x39203910390038f038e038d038c038b038a038a038903880388038703860386,0x39e039d039d039c039c039b039a039903980397039603950394039403930393,0x3aa03a903a903a803a703a603a503a503a403a303a203a103a103a0039f039f,0x3b403b303b303b303b203b103b103b003af03ae03ad03ac03ac03ab03ab03aa,0x3bd03bd03bc03bc03bc03bb03ba03b903b903b803b803b803b703b603b503b5,0x3c603c503c403c303c303c203c203c203c103c003bf03bf03bf03be03be03be,0x3cc03cb03ca03ca03ca03ca03c903c903c903c903c803c803c803c803c703c6,0x3d403d403d303d303d203d103d103d103d103d003d003cf03ce03cd03cc03cc,0x3da03d903d903d903d903d803d703d703d703d603d603d603d603d503d503d4,0x3e203e103e103e003df03df03de03de03de03dd03dd03dc03db03db03da03da,0x3e903e803e803e703e703e603e603e603e503e503e503e403e303e303e203e2,0x3f203f203f103f003f003f003ef03ee03ee03ed03ec03ec03eb03eb03ea03ea,0x3fd03fc03fb03fa03f903f803f803f703f703f603f603f503f503f403f303f3,0x4060405040504040403040304020402040104010400040003ff03ff03fe03fe,0x412041104110410040f040f040e040d040c040b040b040a040a040904080407,0x420041f041e041d041c041b041a041904190418041704160415041504140413,0x42d042c042c042b042a04290428042704260426042504240424042304220421,0x43c043b043a04390438043804370436043504340433043204310430042f042e,0x44b044a04490448044704460445044404430442044104400440043f043e043d,0x4580457045604550454045304520452045104500450044f044e0390044d044c,0x464046304630462046204610460045f045e045d045d045c045b045a045a0459,0x46e046d046c046b046b046a046a046904690468046704670466046604650465,0x47904790478047804770476047504740474047304720471047104700470046f,0x482048204810480047f047e047e047e047e047d047d047c047c047b047a047a,0x489048804880488048804860487048604850484048404840484048304830483,0x48d048d048c048c048c048c048c048b048b048b048b048b048b048a04890489,0x49104910491049104900490048f048f048f048f048e048e048e048e048d048d,0x497049704960496049604950495049404940494049204930493049204910491,0x49e049e049d049c049c049b049a049a04990499049904980498049804970497,0x4a704a704a604a604a504a404a404a304a204a204a104a004a0049f049f049e,0x4b504b404b304b204b104b004b004af04ae04ad04ac04ac04ab04aa04a904a8,0x4c004bf04bf04be04bd04bc04bb04ba04ba04b904b904b804b704b704b604b6,0x4cb04ca04ca04c904c904c804c804c704c604c604c504c404c304c204c104c1,0x4d804d704d604d504d404d304d204d204d104d004d004cf04ce04cd04cc04cc,0x4e504e404e404e304e204e104e004df04de04dd04dc04db04db04da04da04d9,0x4f004f004ef04ee04ee04ed04ec04eb04ea04e904e804e804e704e6]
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

def localPhase1 : Phase := ⟨0,73,448,64⟩
def refs1 : Array ℕ := #[0x4fe04fd04fc04fc04fb04fa04fa04f904f804f704f604f504f404f304f204f1,0x509050805080507050705060505050505040503050305020501050004ff04fe,0x516051505140514051305120512051105100510050f050e050d050c050b050a,0x51f051f051e051e051d051c051c051c051b051a051a05190519051805180517,0x52b052b052a0529052805270527052605250524052405230522052105210520,0x53405330532053205310531053105300530052f052f052f052e052d052c052c,0x53e053d053c053c053b053a053a053905380537053705370536053605350534,0x545054405430543054305420542054205410541054105410540053f053f053e,0x549054805480548054805470547054705470546054605460546054505450545,0x54d054d054c054c054c054b054b054b054b054b054b054b054b054b054a0549,0x55105510550054f054f054f054f054f054f054e054e054e054e054e054d054d,0x558055805580557055705570557055605560555055405530553055205520551,0x56205620562056105610560055f055e055e055d055c055b055b055a05590559,0x56e056d056c056b056a05690569056805680567056605650565056405630563,0x579057805770576057505750574057305720571057105700570056f056f056e,0x5870586058505840583058205810580057f057e057e057d057d057c057b057a,0x59405940593059205910590058f058e058d058c058b058a058a058905890588,0x21705a0059f059e059d059c059c059b059a0599059905980597059705960595,0x5ab05aa05a905a905a805a705a705a605a505a4021c05a305a2021a021a05a1,0x5b505b405b405b305b305b205b105b105b005af05af05ae05ad05ac05ac05ab,0x5c105c005bf05bf05be05bd05bd05bc05bc05bb05ba05ba05b905b805b705b6,0x5cb05ca05ca05c905c905c805c805c705c605c605c505c505c405c305c305c2,0x5d505d505d405d405d305d205d105d105d005d005cf05cf05ce05cc05cd05cc,0x5dc05dc01dd01dd01dc05db05db05da05da05d905d905d905d805d705d605d6,0x5e605e505e505e505e405e305e205e105e005df05df05df05de05dd05dd05dd,0x5ef05ef05ef05ee05ed05ec05ec05ec05eb05ea05ea05ea05e905e805e805e7,0x5f505f505f405f405f405f305f305f305f205f205f205f105f105f005f005f0,0x5fd05fc05fc05fb05fa05f905f905f805f805f805f705f705f705f605f605f6,0x6040603060306030602060206020602060106010601060005ff05ff05fe05fd,0x60b060b060a0609060906090608060806070607060606060606060506050604,0x61206120612061106110610060f060f060e060e060e060d060d060c060c060b,0x12e012e012e012c012b012b012b061606160615061506140614061406130613,0x13801370137013601360135013501340133013301330132013101310131012f,0x143014201410140013f013e013e013d013c013c013b013b013a013901390138,0x14f014f014e014d014c014b014b014a01490149014801470147014601450144,0x15d015d015c015b015a01590158015701560155015501540153015201510150,0x1690169016801670166016501650165016401630163016201610160015f015e,0x178017701760175017401730172017201710170016f016e016d016c016b016a,0x1860185018401840183018201810180017f017e017d017d017c017b017a0179,0x192061701910190018f018e018e018d018d018c018b018a0189018801880187,0x620061f061f061e061d061c061c061b061b061a061a01960196061906180193,0x629062906280627062706260626062506240623062306220622062106210621,0x6300630062f062f062f062e062e062e062d062d062d062c062b062a062a062a,0x637063606360636063506350635063406320633063206320631063106310630,0x63b063a063a063a063a06390639063906390638063806380638063806380637,0x6410640063f063f063f063e063e063e063e063d063d063d063c063c063c063c,0x648064706470646064606460645064506440643064306430642064206420641,0x652065106500650064f064e064d064d064d064c064c064b064a064a06490649,0x65b065a06590659065806570657065606560656065506550654065306530652,0x6660665066506640663066206610660065f00ec00eb00eb065e065d065d065c,0x6710670066f066f066e066d066c066c066b066b066a066a0669066906680667,0x67c067b067a067a067906780678067706770676067506740673067306730672,0x68606860685068506840683068306820681068106800680067f067e067e067d,0x692069106910690068f068f068e068d068d068c068b068a0689068806880687,0x69e069e069e069d069c069c069b069a06990698069806970696069506940693,0x6aa06a906a906a806a706a706a606a506a406a306a206a206a106a006a0069f,0x6b606b506b506b406b306b206b106b006b006af06ae06ae06ad06ac06ac06ab,0x6c406c306c206c106c006bf06be06be06bd06bc06bb06ba06b906b806b806b7,0x6d006cf06ce06cd06cc06cc06cb06cb06ca06ca06c906c906c806c706c606c5,0x6db06da06d906d806d806d706d706d606d606d506d506d406d306d206d206d1,0x6e406e306e306e306e206e206e106e006e006df06df06df06de06dd06dc06dc,0x2770277027706ec06eb06eb06eb06ea06e906e906e906e806e706e606e506e5,0x6f106f106f106f106f106f006f006ef06ef06ef06ee06ee06ee06ed02760277,0x6f306f306f306f306f306f306f306f306f306f306f306f306f306f206f106f1,0x6f506f506f506f406f406f406f406f406f406f406f406f406f406f406f306f3,0x6fc06fb06fa06f906f906f906f806f806f806f706f706f606f606f606f506f5,0x7030703070207010701070007000700070006ff06ff06ff06fe06fd06fd06fc,0x710070f070f070e070d070c070b070a070a0709070807070706070507050704,0x71a071907190718071807170716071507150714071407130713071207110711,0x7250724072307220721072107200720071f071f071e071e071d071c071c071b,0x731073107310730072f072e072e072d072c072b072b072a0729072807270726,0x73e073d073c073b073a073a0739073807380737073707360735073407330732,0x74a07490749074807470746074507440743074307420742074107400740073f,0x754075307530752075107500750074f074f074e074d074d074c074b074b074b,0x7610760075f075e075d075c075c075b075b075a075907590758075707560755,0x76d076c076b076a076907690768076807670766076507640763076307620762,0x778077707770777077607750775077407740773077207710770076f076e076e,0x78407830782078207810780077f077e077d077d077c077c077b077a07790779,0x78d078c078c078c078b078b078a078907890788078807880787078607850785,0x79707960796079507950794079307930792079107900790078f078e078e078d,0x7a0079f079f079e079d079c079b079b079b079a079a07990799079907980797,0x7a807a807a707a707a707a707a607a607a507a407a307a307a207a207a107a1,0x7ae07ae07ad07ad07ac07ac07ac07ac07ab07ab07ab07aa07aa07aa07a907a8,0x7b507b407b307b307b307b307b307b207b207b107b007b007b007b007b007af,0x7bb07ba07b907b907b807b807b807b807b707b707b707b707b607b607b507b5,0x7c207c207c207c107c107c007c007bf07bd07be07bd07bc07bc07bc07bb07bb,0x7cd07cc07cb07ca07c907c807c807c707c707c607c507c407c407c407c307c3,0x7d907d807d707d607d607d507d507d407d407d307d207d107d007cf07cf07ce,0x7e607e507e407e307e207e107e007df07df07de07de07dd07dc07db07da07da,0x7f407f307f207f107f007f007ef07ee07ed07ec07eb07ea07e907e907e807e7,0x80204300801080007ff07fe07fd07fc07fb07fb07fa07f907f807f707f607f5,0x810080f080e080d080c080b080a080908080808080708060805080408030803,0x81c081b081b081a081908180817081608150815081408130813081208110811,0x8280827082608250825082408230823082208210820081f081e081e081d081d,0x8350834083408330832083108300830082f082e082d082c082c082b082a0829,0x83f083e083e083e083d083c083c083b083a0839083908380838083708360835,0x846084608450845084508440844084308430842084208420841084008400840,0x84e084d084d084c084c084b084b084b084a0849084808480848084708470847,0x853085208510851085108510850085008500850084f084f084f084f084e084e,0x3d403d403d303d303d203d103d103d103d103d003d0085403cd03cd08530853,0x856085503d90855085503d803d703d703d703d603d603d603d603d503d503d4,0x85f085e085e085d085c085c085b085b085b085a085908580857085708560856,0x86808670867086608660865086408640863086308630862086108610860085f,0x87108710870086f086f086f086e086d086d086c086b086b086a086a08690869,0x87b087a087a0879087808780877087608760875087508740874087308720872,0x8860886088508840883088308820882088108810880087f087e087d087c087c,0x89108900890088f088e088e088d088c088b088a088a08890889088808880887,0x89f089e089d089c089b089a0899089808980897089608950894089408930892,0x8ad08ac08ac08ab08aa08a908a808a708a608a508a408a308a308a208a108a0,0x8bb08ba08b908b808b708b708b608b508b408b308b308b208b108b008af08ae,0x8ca08c908c808c708c608c508c408c308c208c108c008bf08bf08be08bd08bc,0x8d808d708d608d508d408d308d208d208d108d008d008cf08ce08cd08cc08cb,0x8e408e308e308e208e208e108e008df08de08dd08dd08dc08db08da08da08d9,0x8ee08ed08ec08eb08eb08ea08ea08e908e908e808e708e708e608e608e508e5,0x8f908f908f808f808f708f608f508f408f408f308f208f108f108f008f008ef,0x90209020901090008ff08fe08fe08fe08fe08fd08fc08fb08fb08fa08fa08fa,0x909090809080908090809070906090609050904090409040904090309030903,0x90c090c090c090c090c090c090c090b090b090b090a090a090a090909090909,0x9100910090f090f090e090e090e090e090e090e090d090d090d090d090c090c,0x916091609150915091509140913091209120912091109110911091109100910,0x91d091d091c091b091b091a091a091a09190919091809170917091709160916,0x927092709260926092509240924092309220922092109200920091f091e091d,0x93409330933093209310930092f092e092d092c092b092b092a092909290928,0x940093f093f093e093d093c093b093a093a0939093809370936093609350935,0x94b094a09490948094809470947094609450945094509440943094209410941,0x9580957095609550954095309520952095109500950094f094e094d094c094c,0x965096409640963096209610960095f095e095d095c095b095b095a095a0959,0x4f104f109700970096f096e096e096d096c096b096a09690968096809670966]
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

def localPhase2 : Phase := ⟨73,36,384,64⟩
def refs2 : Array ℕ := #[0x2d1097309720972097100070007000600050004000400030002000200010000,0x97f097e097d097c097c097b097a097a097909780977097609750974097402d1,0x98c098c098b098b098a09890988098709860986098509840983098209810980,0x99809980997099709960995099509940993099209910990098f098e098e098d,0x9a609a509a409a309a209a209a109a0099f099e099d099c099b099a099a0999,0x9b209b109b109b009af09ae09ae09ad09ad09ac09ab09ab09aa09a909a809a7,0x9bd09bc09bb09ba09ba09b909b909b909b809b809b809b709b609b509b409b3,0x9c309c309c209c209c209c209c109c109c009bf09bf09bf09bf09be09be09be,0x9c809c809c709c709c609c609c609c609c609c509c409c409c409c409c309c3,0x9ca09ca09c909c909c909c909c909c909c909c909c909c909c909c809c809c8,0x9ce09ce09cd09cc09cb09cb09cb09cb09cb09ca09ca09ca09ca09ca09ca09ca,0x9d409d409d309d209d209d209d209d109d109d109d109d009cf09cf09cf09ce,0x9da09d909d9006a09d809d709d7006700670067006709d609d6006409d509d5,0x790077007700750075007409de007309dd00710071006f006f006f09dc09db,0x85008400830082008100810080007f007e007d09e0007c09df007b007a0079,0x93009200920090008f008e008e008c008b008a008900880088008700870086,0xa000a0009f009e009d009c009b009a00990098009709e2009609e100950094,0xad00ad00ab00aa00a900a800a800a700a600a500a509e400a300a309e300a1,0x9e709e600b709e500b600b500b500b400b300b100b100b100b000af00af00ae,0x9ef09ee09ee09ed09ec09eb09ea09ea00bf09e909e9022600bc022509e800b9,0x9fc09fb09fa09fa09f909f809f709f609f509f409f309f309f209f109f109f0,0xa050a040a040a030a030a020a020a010a000a0009ff09ff09fe09fd09fd09fc,0xa0f0a0f0a0e0a0d0a0c0a0c0a0b0a0b0a0a0a0a0a090a080a070a060a060a06,0xa180a170a160a160a160a150a150a140a140a13066406640a120a110a100a10,0xa210a200a200a200a1f0a1f0a1f0a1e0a1e0a1d0a1d0a1c0a1c0a1b0a1a0a19,0xa2b0a2a0a2a0a290a280a280a270a270a260a250a250a240a240a230a230a22,0x10e010e010e010d010d0a320a310a310a300a300a300a2f0a2f0a2e0a2d0a2c,0xa360a350a350a350a340a340a340a330a330a33011001100110010f010f010f,0xa3e0a3e0a3e0a3d0a3c0a3c0a3b0a3a0a3a0a390a390a380a370a370a360a36,0xa430a430a420a420a420a410a400a400a400a400a3f0a3f0a3f0a3f0a3f0a3e,0xa490a490a490a480a480a480a470a470a460a460a460a450a450a440a440a43,0xa520a510a510a500a4f0a4e0a4e0a4d0a4d0a4c0a4c0a4b0a4b0a4b0a4a0a4a,0xa5c0a5b0a5b0a5a0a5a0a590a590a580a570a570a570a560a550a550a540a53,0xa660a660a650a640a640a630a630a620a610a600a5f0a5f0a5e0a5d0a5d0a5c,0x14f0a70014d0a6f0a6e014b0a6d0a6c0a6b0a6b0a6a0a690a690a680a680a67,0x15d015d0a74015b015a0159015701570a730155015501540a72015101510a71,0x169016901680167016601650165016501640163016301620161015f015f015e,0x178017701760175017401730172017201710170016f016e016d016c016b016a,0x1860185018401840183018201810180017f017e017d017d017c017b017a0179,0x1920a7501900190018f018e018e018d018d018c018b018a0189018801880187,0xa7f0a7e0a7e0a7d0a7c0a7b0a7b0a7a0a790a780a780a770a77019401940a76,0xa870a870a860a860a860a850a850a840a840a830a830a820a810a800a800a80,0xa8d0a8d0a8c0a8c0a8c0a8b0a8b0a8b0a8a0a8a0a8a0a890a890a880a880a88,0xa940a930a920a920a910a910a910a910a900a900a8f0a8f0a8e0a8e0a8e0a8d,0x1bd0a9a0a990a990a990a990a980a980a980a970a970a960a960a950a950a94,0xa9c0a9c0a9b0a9b0a9b01c001c001bf01bf01bf01bf01be01be01be01bd01bd,0xaa10aa10aa10aa00aa00aa00a9f0a9f0a9e0a9e0a9e0a9d0a9d0a9d0a9d0a9c,0xaab0aaa0aaa0aa90aa90aa80aa70aa60aa60aa50aa40aa30aa30aa30aa20aa2,0xab305de05de0ab20ab10ab10ab10ab00ab00aaf0aae0aad0aad0aac0aab0aab,0xabf0abe0abd0abc0abb0aba0aba0ab90ab80ab70ab70ab60ab50ab50ab40ab3,0xaca0aca0ac90ac90ac80ac80ac70ac60ac50ac50ac40ac30ac20ac20ac10ac0,0xad60ad50ad40ad40ad30ad20ad10ad00ad00acf0acf0ace0acd0acc0acc0acb,0xae00ae00adf0adf0ade0add0add0adc0adb0adb0ada0ada0ad90ad80ad80ad7,0xaed0aec0aec0aeb0aea0ae90ae80ae70ae60ae50ae50ae40ae30ae20ae20ae1,0x21c021c021c021b021a021a02190217021702160216059e0aef0aee0aee0212,0xbe00bd022600bc022502250224022302220af2022002200af1021e021e0af0,0x22d0af8022b0af702290af602280af500c402270af400c20af300c000c000bf,0x23c023a023a02380afb0236023602350afa0233023302310af9022f022f022f,0x2480247024702450b0102440b0002430aff02420afe02400afd023e0afc023c,0x2540253025202510251025002500b04024f0b03024d024c024b0b020b020249,0x25f025e025e025d025c025b025a025902590258025802580257025602560255,0x268026802670266026502650265026402630263026302620261026002600260,0x26d026e026d026d026d026c026c026b026b026b026a026a026a026902690268,0x26f026f026f026f026f026f026f026f026f026f026f026f026f026e026e026d,0x2710271027102700270027002700270027002700270027002700270026f026f,0xb080b070b070b070b0702760b060b060b06027402740b050b05027202710271,0xb100b100b0f0b0e0b0e0b0d0b0d0b0d0b0c0b0b0b0b0b0a0b090b090b080b08,0xb1c0b1b0b1b0b1a0b190b190b180b170b160b160b150b140b130b120b110b10,0xb2a0b290b280b270b260b250b240b230b220b210b210b200b200b1f0b1e0b1d,0xb3a0b390b380b370b360b350b340b330b320b310b300b2f0b2e0b2d0b2c0b2b,0xb470b470b460b450b440b430b430b420b410b400b400b3f0b3e0b3d0b3c0b3b,0xb540b530b530b520b510b500b4f0b4e0b4d0b4c0b4c0b4b0b4a0b490b490b48,0x2c40b5b02c302c202c102c10b5a02be0b590b590b5802bc0b570b5602ba0b55,0x2ce02cd02cd0b5d0b5c02ca02ca02c902c902c802c702c702c602c502c502c5,0xb600b5f0b5f0b5e02d502d402d4000f000f000e000d02d302d202d102d002cf,0xb6b0b6a0b690b680b670b670b660b660b650b6402dd0b630b620b620b610b61,0xb770b760b760b750b740b730b720b710b710b700b700b6f0b6e0b6e0b6d0b6c,0xb830b820b810b810b800b800b7f0b7e0b7d0b7c0b7b0b7b0b7a0b7a0b790b78,0xb8e0b8d0b8c0b8c0b8b0b8b0b8b0b8a0b8a0b890b890b880b870b860b850b84,0xb960b960b960b950b950b940b930b930b920b910b910b900b8f0b8f0b8f0b8e,0xb9e0b9d0b9d031703170b9c0b9c0b9b0b9b03140b9a0b990b990b990b980b97,0x320031f0ba20ba20ba20ba10ba10ba10ba00ba00ba0031b031b031b0b9f0b9f,0xba4032403240324032403230ba30ba30ba30321032103210321032003200320,0x3290328032803280328032803280ba70ba70ba70ba60ba50ba50ba50ba50ba4,0x330032f0bad032e0bab0bac0bab0bab0baa0baa0baa0baa0ba90ba90ba80329,0x336033603360335033503340334033403330baf0bae03310331033103300330,0x3410340033f033e033d033c033c033b033b033a033903380338033803370337,0x34d034c034b034a034a03490349034803480347034603450344034303430342,0x35a035903580357035603550354035303530352035203510350034f034e034e,0x368036703660365036403640363036203610360035f035e035d035d035c035b,0x3770376037503740373037203710370036f036f036e036d036c036b036a0369,0x38503840383038203810380037f037e037c037d037c037b037a03790bb00378,0x392039103900bb1038e038d038c038b038a038a038903880388038703860386,0xbb4039d039d039c0bb3039b039a0399039803970396039503940bb203930393,0x3aa0bbb0bbb0bba0bb903a603a50bb80bb703a203a203a10bb60bb5039f039f,0xbc40bc30bc30bc30bc20bc10bc10bc10bc00bbf0bbe0bbd0bbd0bbc0bbc03aa,0xbce0bce0bcd0bcd0bcd0bcc0bcb0bca0bca0bc90bc90bc80bc70bc60bc50bc5,0xbd70bd60bd50bd40bd40bd30bd30bd30bd20bd20bd10bd10bd10bd00bd00bcf,0xbdf0bde0bde0bdd0bdd0bdd0bdc0bdb0bdb0bdb0bda0bd90bd90bd90bd80bd7,0x3d603d603d603d50be40be40be40be30be30be303d20be20be00be10be00be0,0x3dc03dc03dc03db03db03db03da03da03d903d903d903d803d803d803d703d7,0xbe90be90be90be80be80be70be70be703e003e003e00be60be60be50be50be5,0xbef0bef0bef0bee0bee0bee0bee0bed0bec0beb0beb0beb0bea0bea0bea0be9,0xbf60bf60bf60bf50bf50bf50bf50bf40bf40bf30bf30bf20bf10bf10bf10bf0,0xbff0bff0bfe0bfd0bfc0bfb0bfb0bfa0bfa0bf90bf90bf80bf80bf80bf70bf7,0xc0d0c0c0c0b0c0a0c090c080c070c060c050c040c030c020c010c010c000c00,0x4120c170c170c160c150c15040d0c140c130c120c120c110c110c100c0f0c0e,0xc1c041f041e041d041b041b041a04190c1b0c1a041704160c190c190c180412,0x42d042c07fe042b0c1f042904280c1e042604260c1d04240424042204220421,0x43c043b043a04390438043804370436043504340433043204310430042f042e,0x44b0c240c23044904470c220c2104440c200442044204400440043f043e043d,0xc2d0c2c0c2b0c2a04550c290c280c280c270c2604500c25044e044e044d044d,0xc380c370c370c360c360c350c340c330c320c310c310c30045c0c2f0c2f0c2e,0x46f0c410c400c3f0c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3b0c3a0c3a0c390c39,0xc4a0c4a0c490c4904780c480c470c460c460c4504730c440c440c430c430c42,0xc500c500481048004800c4f0c4f0c4f047e0c4e0c4e0c4d047c0c4c0c4b0c4b,0x489048804880488048804860487048604860c510c510c510484048304830483,0x48d048d048c048c048c048c048c048b048b048b048b048b048b048a04890489,0x492049204920491049104910c53048f048f048f048f048f048f048f0c52048d,0xc580c580c570c560c560c5604960c550c5504940c5404940494049204920492,0xc5e0c5e0c5e0c5d0c5d0c5d0c5c0c5c0c5b0c5a0c5a0c5a049904990c590c58,0xc6604a80c650c640c630c6304a504a50c620c620c610c600c600c6004a00c5f,0xc6e0c6e0c6d0c6c0c6b0c6b0c6b0c6a0c6a0c690c690c690c680c680c670c66,0xc7b0c7a0c790c790c780c770c760c750c750c740c730c730c720c710c700c6f,0xc880c870c860c850c850c840c840c830c820c810c800c7f0c7e0c7e0c7d0c7c,0xc940c930c920c910c9004d40c8f0c8f0c8e0c8d0c8c0c8b0c8a0c8a0c890c89,0x4e60c9c0c9c0c9b0c9a0c990c9804df04de04de0c970c960c960c950c9504d9,0x4f004f004ef04ee04ee04ed04ec04eb04ea04e904e804e804e704e6]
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

def localPhase3 : Phase := ⟨109,37,384,64⟩
def refs3 : Array ℕ := #[0xc9e09730972097209710c9d0c9d000600050004000400030002000200010000,0xca50ca40ca30ca2097c0ca10ca00ca00979097809780c9f0975097409740c9e,0xcaf0caf0cae0cae0cad0cac0cab0caa0ca90ca90ca809850ca7098209820ca6,0xcba0cba0cb90cb80cb70cb60cb60cb60cb50cb40cb30cb209900cb10cb10cb0,0xcc50cc50cc40cc40cc30cc30cc30cc20cc20cc10cc00cbf0cbe0cbd0cbc0cbb,0xcce0ccd0ccd0ccd0ccc0ccc09af0ccb0cca0cc90cc909ac0cc80cc70cc60cc6,0x9be0cd60cd50cd509bb0cd40cd30cd30cd20cd10cd10cd10cd00cd00ccf0cce,0x9c409c40cda0cd90cd90cd90cd909c20cd80cd809c009c009c00cd70cd70cd7,0x9c909c909c709c709c709c709c709c709c709c509c509c509c509c509c409c4,0xcdc0cdc0cdb0cdb0cdb0cdb09c909c909c909c909c909c909c909c909c909c9,0x9ce09ce09cd09cb09cb09cb09cb09cb09cb09ca09ca09ca09ca0cdc09ca0cdc,0x9d409d40cdd09d209d209d209d209d109d109d109d109d009cf09cf09cf09ce,0x6c006b09d9006a006a09d709d7006800670067006709d609d60064006409d5,0x7900780078007600760074007400730073007200710070006f006f006e09db,0x8500850ce300830ce200810ce1007f007f007d007d0ce0007c0cdf007a0cde,0xceb009200920cea0090008e008e0ce90ce80ce700890ce600880ce50ce50ce4,0xcf000a0009f009f009d0cef009b0cee00990ced0cec09e209e209e109e10094,0xad00ad00ab00aa00aa00a800a80cf200a60cf100a509e400a300a309e300a1,0x9e709e600b709e500b600b50cf300b400b300b100b100b100b000af00af00ae,0x9ef0cf80cf809ec09ec09eb09ea0cf70cf609e909e90cf50cf4022509e809e7,0xd030d020d010d010d000cff0cfe09f509f50cfd0cfc0cfc0cfb0cfa0cfa0cf9,0xd0c0d0b0d0b0d0a0d0a0d090d090d080d070d070d060d060d050d040d040d03,0xd160d160d150d140d130d130d120d120d110d110d100d0f0d0e0d0d0d0d0d0d,0xd210d200d1f0d1f0d1f0d1e0d1d0d1c0d1c0d1b0d1a0d1a0d190d180d170d17,0xd2c0d2c0d2c0d2b0d2a0d2a0d290d280d270d260d260d260d250d240d230d22,0xd340d330d320d320d310d310d310d300d2f0d2f0d2e0d2e0a260d2d0d2d0d2d,0xa33011001100110010f0d380d380d370d370d370a320a320a310d360d350d34,0xd390d390d390a370a370a370a360a360a350a350a350a350a340a340a340a33,0xd3f0d3f0d3f0d3f0d3d0d3d0d3e0d3d0d3c0d3b0d3b0d3b0d3a0d3a0d3a0d39,0xd450d450d440d440d430d430d420d420d420d420d410d410d410d410d410d40,0xd4b0d4b0d4b0d4a0d4a0d4a0d490d490d480d480d470d460d460d460d460d45,0xd550d540d540d530d520d510d510d500d500d4f0d4f0d4e0d4d0d4d0d4c0d4c,0xd5e0a5b0d5d0d5c0d5c0a590a590d5b0d5a0d5a0d5a0d590d580d580d570d56,0xa660a660d620a640a640d610d610a620a600a600a5f0d600d5f0a5d0a5d0d5e,0xa700a70014d0a6f0a6e0a6d0a6d0a6c0a6b0a6b0d650a690d640a680a680d63,0x15d0d670a74015b015a0159015701570a7301550d6601540a72015101510a71,0x169016901680167016601650165016501640163016301620161015f015f015e,0x178017701760175017401730172017201710170016f016e016d016c016b016a,0x1860d68018401840183018201810180017f017e017d017d017c017b017a0179,0xa750a7501900d6b018f0d6a0d6a018d0d69018c018b018a0189018801880186,0xa7f0d700d700a7c0a7c0d6f0d6f0a790a790d6e0d6e0a770d6d0d6c0d6c0a76,0xd770d770d760d760d760d750d750d740d740d730d730a810d720d710d710d71,0xd7d0d7d0d7c0d7c0d7c0d7b0d7b0d7b0d7a0d7a0d7a0d790d790d780d780d78,0xd810d820d810d810d800d800d800d800d7f0d7f0d7f0d7f0d7e0d7e0d7e0d7d,0x1bf0d880d880d870d870d870d870a9a0a9a0d860d860d850d850d840d840d83,0xa9e0a9e0a9e0a9d0a9d0a9d0a9c0a9c0a9b0a9b0a9b0a9b01c001c001c001bf,0xd8e0d8e0d8d0d8d0d8c0d8c0d8c0aa10d8b0d8b0d8a0d8a0d890d890d890d89,0xd990d980d970d970d960d950d950d940d940d930d920d910d900d900d900d8f,0xda00d9f0d9e0d9e0d9d0d9d0d9d0d9c0d9c0d9c0d9b0d9b0d9b0d9a0d9a0d9a,0xdaa0da90da80da70da60da60da50da40da30da20da20da20da10da10da10da0,0xdb30db30db20db20db10db10db00db00daf0daf0dae0dae0dad0dad0dac0dab,0xdbe0dbd0dbc0dbc0dbb0dba0dba0db90db80db70db70db60db50db50db50db4,0xdc80dc80dc70dc70dc60dc50dc50dc40dc30dc30dc20dc20dc10dc00dc00dbf,0xaed0aec0aec0aeb0dcf0dce0dcd0ae60ae60ae50ae50dcc0dcb0dca0dca0dc9,0x21c021c021c021b021a021a02190217021702160216059e0aef0aee0aee0dd0,0xbe00bd00bd00bc00bb02250224022402220af20dd102200af1021e021e0af0,0xdd60af80dd50af70dd40af60af60af50af502270af40af40af30dd300c00dd2,0x23c0dde0dde0ddd0afb0ddc0ddc02360ddb0dda0dda0dd90dd80dd70dd7022f,0x2490de602470de50b010b010de40b000aff0aff0de30de20afd0de10de00ddf,0x25402540dec025202520deb0deb0b040b040b030dea0de9024c0de80b020de7,0x25f025e025e025d025c025b025a025a02590dee0dee02580ded025602560256,0x268026802670266026502650265026402630263026302620261026002600260,0x26d026e026d026d026d026c026c026b026b026b026a026a026a026902690268,0x26f026f026f026f026f026f026f026f026f026f026f026f026f026e026e026d,0xdef0271027102700270027002700270027002700270027002700270026f026f,0xdf30df20df20df20b070b070df10df10b060b060b060df00b050b050def0def,0xdf80df80df80df70df70df60df60df60b0d0df50df50b0b0df40df40df30df3,0xe000e000b1c0dff0dfe0dfe0b190dfd0dfd0b170dfc0b150dfb0b130dfa0df9,0xb2b0e070b290e060b270e050e050e040e040e030e030e020e020b200e010e01,0xb3b0e120e110e100e0f0b360e0e0b340e0d0b320e0c0e0c0e0b0e0a0e090e08,0xe1c0e1c0e1b0e1a0b440e190e190e180e170b410b410e160e150e140b3d0e13,0xb540e210e210b520b510e200e1f0b4e0b4e0b4c0b4c0e1e0b4a0e1d0e1d0b48,0x2c40b5b0b5b02c202c102c10b5a0e230b590b590b580b580b570b560b560e22,0xe250e240e240b5d0b5c02ca02ca02c902c902c802c702c702c602c502c502c5,0xe2f0b5f0b5f0b5e0e2e0e2d0e2d0e2c0e2c0e2b0e2a0e290e28000b0e270e26,0xe3a0e390e380e370e360e360e350e350e340e330b640e320e310e310e300e30,0xe450e440e440e440e430e420e410e400e3f0e3e0e3e0e3d0e3c0e3c0e3b0e3b,0xe500e4f0e4e0e4e0e4d0e4d0e4c0e4c0e4b0e4a0e490e490e480e480e470e46,0xe590e580e570e570e560e560e560e550e550e540e540e540e530e520e510e51,0xe650e640e640e630e620e610e600e600e5f0e5e0e5e0e5d0e5c0e5b0e5b0e5a,0xe6c0e6b0e6b0e6b0b9e0e6a0e6a0e690e690b9c0e680e670e660e660e660e65,0x32103210e710e710e700e700e700e700e6f0e6f0e6f0e6f0e6e0e6e0e6d0e6d,0xe740e740e740e740ba40ba40e730e730e720e720e720e720ba30ba30ba30ba3,0xe790e780e780e780e780e780e780e770e770e770e760e760e760e760e760e75,0xe800bad0e7f0e7e0e7c0e7d0e7c0e7c0e7b0e7b0e7b0e7b0e7a0e7a0e790e79,0xe840e840e84033503350e830e830e830baf0baf0e820e810e810e810e800e80,0x3410340033f033e033d033c033c033b033b033a0339033803380e8503370337,0x34d034c034b034a034a03490349034803480347034603450344034303430342,0x35a035903580357035603550354035303530352035203510350034f034e034e,0x368036703660365036403640363036203610360035f035e035d035d035c035b,0xe86037608b003740373037203710370036f036f036e036d036c036b036a0369,0x38503830383038203810380037f037e037c037d037c037b037b03790bb00378,0xe8a03910e890bb1038e038c038c038b038a038a0e8803880388038703860e87,0xbb40e910e910bb30bb30e900e8f0e8e03980e8d0e8c03950bb20bb203930e8b,0xe9b0e9a0e9a0e990e980e970bb80e960e950e940e940bb60bb60e930e920e92,0xea40ea30ea30ea30ea20ea10ea10ea10ea00e9f0e9e0e9d0e9d0e9c0e9c0e9b,0xeae0eae0ead0ead0ead0eac0eab0eaa0ea90ea80ea80ea80ea70ea60ea50ea5,0xeb60eb50eb40eb40eb30eb20eb20eb20eb10eb10eb00eb00eb00eaf0eaf0eaf,0xebf0ebe0ebe0ebe0ebd0ebd0ebc0ebc0ebb0ebb0eba0eba0eb90eb90eb80eb7,0x3d903d903d903d80ec50ec40ec40ec40ec30ec30ec30ec20ec00ec10ec00ebf,0xec60ec60be60be60be60be50be50be503dc03dc03db03db03db03da03da03da,0xecd0ecc0ecc0ecb0eca0eca0eca0eca0ec90ec90be80ec80ec70ec70ec70ec7,0xed30ed20ed20ed10ed00ed00ed00ed00ecf0ecf0ecf0ecf0ece0ece0ecd0ecd,0xeda0eda0eda0ed90ed80ed80ed80ed70ed70ed60ed60ed60ed50ed40ed40ed4,0xee50ee50ee40ee30ee20ee10ee10ee00edf0ede0ede0edd0edd0edd0edc0edb,0xeee0eed0eed0eec0eeb0eeb0eea0eea0ee90ee90ee80ee80ee70ee70ee60ee6,0xef90ef80ef80ef70ef60ef60ef50ef50ef40ef30ef30ef20ef20ef10ef00eef,0xc1c0f040f030f02041b0f010f000c1b0eff0efe0efd0efc0efb0efb0efa0ef9,0x42d07fe07fe042b0c1f04290f080c1e04260f070c1d04240f06042204220f05,0x43c043b043a04390438043804370436043504340433043204310430042f042d,0xf0a0c240c2304490f090c220c2104440c200442044204400440043f043e043e,0xc2d0c2c0c2b0c2a04550c290f0d0c280c270c260c260c250f0c044e0f0b044d,0xc380c370c370c360c360c350c340f100c320f0f0c310c30045c0f0e0c2f0c2e,0x46f0c410c400c3f0c3f0c3e0c3e0c3d0c3d0f120c3b0c3b0c3a0c3a0f110c39,0xc4a0c4a0c49047804780c4804750c460c46047304730c440c440c430c43046f,0x4820482048104800480047e047e047e047e0c4e047d047c047c0c4c0c4b047a,0xf160f150f150f150f1504850f1404850485048404840484048404830f130f13,0xf1a0c520f190f190f190f190f190f180f180f180f180f180f180f170f160f16,0xc540c540c540c54049204920f1b0f1b0f1b0f1b0c530c530c530c530f1a0f1a,0xf210c590f200f200f200c570c570f1f0f1d0f1d0f1e0f1d0c550f1c0f1c0f1c,0xf260f260f260f250f250f250f240f240f230f230f230f230c5b0c5b0f220f21,0xf310f300f2f0f2f0f2e0f2e0f2d0f2d0f2c0f2c0f2b0f2a0f290f290f280f27,0xf3a0f390f380f370f360f360f360f350f350f340f340f340f330f330f320f31,0xf440f430f430f430f420f410f400f3f0f3f0f3e0f3e0f3e0f3d0f3d0f3c0f3b,0xf500f4f0f4f0f4e0f4d0f4c0f4c0f4b0f4a0f4a0f490f480f470f460f450f45,0xf5b0f5a0f590f580f570c900f560f560f550f540f540f530f520f520f510f51,0x4e60c9c0c9c0c9b0c9a0c990c980f610f600f600f5f0f5e0f5e0f5d0c950f5c,0x4f004f004ef04ee04ee04ed04ec04eb04ea04e904e804e804e704e6]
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

def localPhase4 : Phase := ⟨73,73,448,64⟩
def refs4 : Array ℕ := #[0xf650f640f630f630f6204fa04fa04f904f804f704f604f504f404f304f204f1,0xf710f700f700f6f0f6f0f6e0f6d0f6d0f6c0f6b0f6a0f690f680f670f660f65,0xf7d0f7c0f7b0f7b0f7a0f790f790f780f770f770f760f760f750f740f730f72,0xf890f880f870f870f860f850f850f840f830f820f820f810f800f7f0f7f0f7e,0xf960f960f950f940f930f920f920f910f900f8f0f8e0f8d0f8c0f8b0f8b0f8a,0xf9f0f9e0f9d0f9d0f9c0f9c0f9c0f9b0f9b0f9a0f9a0f9a0f990f980f970f97,0xfa90fa80fa70fa70fa60fa50fa50fa40fa30fa20fa20fa20fa10fa10fa00f9f,0xfb00fb00faf0faf0fae0fae0fae0fad0fac0fac0fab0fab0fab0faa0fa90fa9,0x54c0fb30fb30fb30fb3054a054a054a054a0fb20fb10fb10fb10fb10fb10fb1,0xfb50fb50fb40fb40fb40fb40fb40fb40fb40fb40fb40fb40fb4054c0fb3054c,0x55005500550054f054f054f0fb70fb70fb70fb60fb60fb60fb60fb60fb50fb5,0x55805580558055705570557055705550555055505540553055305520fb80550,0xfba0fba05620fb905610560055f055e055e055d055d055b055b055a055a0559,0xfc20fc10fc00fbf056b0fbe0fbe0fbd0fbd056705670fbc056505650fbb0563,0xfca05790fc905770fc80fc80fc70fc605730fc50fc50fc40fc40fc30fc30fc2,0xfd50fd405860fd305840fd205820fd10fd00fcf0fcf0fce0fce0fcd0fcc0fcb,0xfde0fde0593059305910fdd0fdc0fdb0fda058d0fd90fd80fd80fd70fd70fd6,0x2170217059f059e059e059c059c0fe3059a0fe20fe20fe10fe005970fdf0595,0xfe50fe405a905a905a805a705a705a605a505a3021c05a305a2021a021a05a1,0xfed0fec0fec0feb0feb0fea0fe90fe905b00fe80fe80fe705ad0fe60fe605ab,0xff90ff80ff70ff70ff60ff50ff50ff40ff40ff30ff20ff20ff10ff00fef0fee,0x10041003100310021002100110000fff0ffe0ffe0ffd0ffc0ffb0ffa0ffa0ff9,0x100e100e100d100c100b100b100a100a10091009100810081007100510061005,0xda10da10ab70ab70ab7101210121011101101e201e201e201e31010100f100f,0x101c101b101b101b101a101a1019101810171016101510151015101410131013,0x102610251025102410231023102210221021102010201020101f101e101d101d,0x5fc05fc05f905f905f9102b102a102a10291029102910281028102710261026,0x1032103110311030102f102e102e102d102d102d102c102c102c05fe05fe05fe,0x1039103910381038103710371036103610361036103510351034103410331032,0x103f103f103e103e103e103e103d103d103d103c103b103b103b103b103a1039,0x104510451045104410441044104310431042104210411040104010401040103f,0xa520a520a52104b104a104a104a104910491048104810471047104710461046,0xa5c104f104f0a5a0a5a104e104e0a580a570a570a57104d104c0a550a550a53,0x1420a660a65013f0a640a630a630a620a610a6110510a5f0a5e105010500a5c,0x14f0a70014d014d0a6e014b014b0a6c01490a6b0a6a01470a69014501450a67,0x15d015d0a74015b015a0159015801570a730155015501540153015101510a71,0x1690169016801670166016501650165016401630163016201610160015f015e,0x178017701760175017401730172017201710170016f016e016d016c016b016a,0x1860185018401840183018201810180017f017e017d017d017c017b017a0179,0x192061701910190018f018e018e018d018d018c018b018a0189018801880187,0x1057105610561055105510541054105310531052105201960a77061806180193,0x10601060105f105e105e105d105d105c105c105b105b105a105a105910591058,0x1066106610651065106510641064106410631063106310621062106110611061,0x106d106d106d106d106c106c106b106a10681069106810681067106710671066,0x641107210721072107210711071107110711070106f106f106f106f106e106d,0x1078107710761076107510751075107410741074107310731073107306410641,0x107e107e107e107d107d107c107c107c107b107b107b107a107a107a10791078,0x10871086108510851084108310821082108210811081108010801080107f107f,0x1091109010901090108f108f108e108d108d108c108b108b108a108910881087,0x109a109a10991098109710960d1c0d1d10950a160a1610941093109310921091,0x10a210a210a110a110a010a0109f109f109e109e109d109d109c109c109b109b,0x10ae10ae10ad10ad10ac10ab10aa10a910a910a810a710a610a510a410a410a3,0x10b810b810b710b710b610b510b510b410b310b310b210b210b110b010b010af,0x69210c310c310c210c110c110c010bf10be10bd10bd10bc10bb10ba10ba10b9,0x69e069e069e069d069c069c069b069906990698069800aa10c610c510c40693,0x6aa10cd10cd06a810cc06a706a610cb06a410ca10c906a210c806a006a010c7,0x10da10d910d910d810d710d610d510d410d310d210d110d110d010cf10cf10ce,0x10e510e410e310e210e110e010e006bf10df10de10de10dd10dc10db10db06b8,0x10f310f210f110f010ef10ee10ed10ec10eb10ea10e910e810e710e610e610e5,0x10fa06db10f910f906d910f810f810f710f710f610f610f510f510f410f410f3,0x6e406e306e306e306e206e206e106e106e010ff10ff06df10fe10fd10fc10fb,0x2770277027706ec06eb06eb06eb06ea06e906e906e906e806e706e606e506e5,0x6f106f106f106f106f106f006f006ef06ef06ef06ee06ee06ee06ed02760277,0x6f306f306f306f306f306f306f306f306f306f306f306f306f306f206f106f1,0x6f506f506f506f406f406f406f406f406f406f406f406f406f406f406f306f3,0x110006fb06fa06fa06fa06f906f806f806f806f706f706f606f606f606f506f5,0x1108110711061105110511041103110311031102110211021101110106fe1100,0x11131113111211111110110f110e110d110d110c110b110b110a110a11091108,0x1120111f111f111e111d111c111b111a11191118111711161115111511141114,0x112d112c112b112a112911291128112711261125112411231122112111211120,0x113a113a113911381137113611361135113411331133113211311130112f112e,0x114a1149114811471146114511441143114211411140113f113e113d113c113b,0x74a1151074907480747074711500744114f114f114e0742114d114c0740114b,0x1155115411541153115207500750074f074f074e074d074d074c074b074b074b,0x116211611160115f115e115d115d115c115c115b115a115a1159115811571156,0x116e116d116d116c116b116a1169116911681167116611651164116411631163,0x117a1179117811781177117611761175117411731172117111701170116f116f,0x118611851184118311821182118111811180117f117e117e117d117d117c117b,0x1192119111901190118f118e118d118c118c118b118a118a1189118811871187,0x119b119b119a1199119911991198119811981197119611951194119411931192,0x11a511a511a411a311a311a211a111a011a011a0119f119e119d119d119c119b,0x11ac11ac11ab11ab11ab11ab11aa11aa11a911a911a811a811a711a711a711a6,0x11b011b011af11af11af11af11ae11ae11ae11ae11ad11ad11ad11ad11ac11ac,0x11b611b511b411b411b411b411b411b211b211b311b211b111b111b111b111b0,0x11bf11be11bd11bd11bb11bc11bb11bb11ba11ba11ba11b911b811b811b611b7,0x11c711c711c707c111c611c511c511c411c211c311c211c111c011c011bf11bf,0x7cd07cc07cb07ca07c907c807c807c707c707c607c507c407c411c807c307c3,0x7d907d807d707d607d607d507d507d407d407d307d207d107d007cf07cf07ce,0x7e607e507e407e307e207e107e007df07df07de07de07dd07dc07db07da07da,0x7f407f307f207f107f007f007ef07ee07ed07ec07eb07ea07e907e907e807e7,0x80204300801080007ff07fe07fd07fc07fb07fb07fa07f907f807f707f607f5,0x810080e080e080d080c080b080a080908080808080708060805080408030803,0x11ce11cd11cd11cc081911cb081708160815081511ca081308130812081111c9,0x11da11d911d811d711d611d511d411d411d311d211d1081f11d011d0081d11cf,0x11e711e611e611e511e411e311e211e211e111e011e011df11de11dd11dc11db,0x11f011ef11ef11ef11ee11ed11ed11ed11ec11eb11eb11ea11ea11e911e811e7,0x11f911f911f811f811f811f711f711f611f511f411f311f311f211f111f111f1,0x120011ff11ff11ff11ff11fe11fe11fe11fd11fd11fc11fc11fc11fb11fb11fa,0x1208120712061206120612061205120512051204120312031202120212011201,0x3d903d903d803d80ec50ec50ec40ec40ec40ec30ec30be40ec10ec112081208,0x120a120a0be6120912090be50be503dc03dc03dc03db03db03db03db03da03da,0x1213121212111210120f120f120f120e120e120e120d120c120c120b120b120a,0x121b121b121a1219121912181217121712161216121612151214121412121213,0x122412241223122212221222122112201220121f121e121e121d121d121c121c,0x122c122c122c122b122a122a1229122812281227122712261226122612251225,0x123712371236123512341234123312331232123212311230122f122e122d122d,0x124412431243124212411240123f123e123d123c123c123b123a123912391238,0x12511250124f124e124d124d124c124b124a1249124912481247124712461245,0x8ad125a125a08ab125908a91258125708a6125612551254125408a112531252,0x8bb08ba08b908b808b708b708b608b508b408b3125b08b208b008b008af08ad,0x8ca125e08c808c808c6125d08c408c3125c08c108c108bf08bf08be08bd08bc,0x126308d7126208d508d508d312611261126008d008d0125f08ce08cd08cc08cc,0x126908e308e3126808e2126708e0126608de1265126508dc08dc1264126408d9,0x8ee08ed126e08eb08eb08ea08ea126d08e9126c08e708e7126b08e6126a08e5,0x8f908f908f808f808f708f608f508f408f408f208f208f108f108f008f008ef,0x12721272127108ff08ff127012701270127008fd08fc126f126f08fa08fa08fa,0x1279127712781278127712761275127512751274127412741274127312731273,0x127d127d127d127d127d127d127d127c127c127c127b127b127b127a12791279,0x12801280127f127f127f127f127f127e127e127e127e127e127e127e127d127d,0x1285128512851284128412841283128212821282128112811281128112801280,0x128e128e128d128c128b128b128b128a12891289128812881288128712861285,0x12971297129612961295129512941294129312931292129112901290128f128e,0x12a112a112a0129f129e129d129c129b129b129a129912991298129812981297,0x12ac12ab12ab12ab12aa12a912a912a812a812a712a612a612a512a412a312a2,0x12b712b612b512b412b412b312b312b212b112b112b012af12ae12ae12ad12ad,0x12c512c412c312c212c112c012bf12bf12be12bd12bc12bb12ba12ba12b912b8,0x96612d112d112d012cf12ce12cd12cc12cb12cb12ca12c912c912c812c712c6,0x4f104f109700970096f096e096e096d096c096b096a09690968096809670966]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
    by_cases hcut1 : γ ≤ ((448:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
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
    · have hR1_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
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
    by_cases hcut1 : γ ≤ ((448:ℝ)*(Real.pi/2048))
    · have hL1_g : γ ∈ Icc ((384:ℝ)*(Real.pi/2048)) ((448:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((109:ℝ)*(Real.pi/2048))
      · have hL2_p : φ ∈ Icc ((73:ℝ)*(Real.pi/2048)) ((109:ℝ)*(Real.pi/2048)) := ⟨hR0_p.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL2_p hL1_g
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
      · have hR2_p : φ ∈ Icc ((109:ℝ)*(Real.pi/2048)) ((146:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut2).le,hR0_p.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR2_p hL1_g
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
    · have hR1_g : γ ∈ Icc ((448:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR0_p hR1_g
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
