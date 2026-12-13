import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1e00,0x401e00,0xe000e401e01,0x1a0019401e02,0x2f002e411e03,0x370036411e04,0x450044421e05,0x4d004c421e06,0x5a0058431e07,0x61005f431e08,0x62005f431f08,0x6d006a441f09,0x750071441f0a,0x780075451f0a,0x80007b451f0b,0x870082451f0c,0x8a0085461f0c,0x91008c461f0d,0x94008e471f0d,0x9b0095471f0e,0xa3009b471f0f,0xa5009e481f0f,0xac00a4481f10,0xaf00a6491f10,0xb600ac491f11,0xc000b54a1f12,0xc700ba4a1f13,0xc900bd4b1f13,0xd000c24b1f14,0xd200c44c1f14,0xd900ca4c1f15,0xdb00cc4d1f15,0xe300d24d1f16,0xec00d94e1f17,0xf500e04f1f18,0xfe00e7501f19,0x10700ee511f1a,0x11000f4521f1b,0x11700f9521f1c,0x11900fa531f1c,0x12000ff531f1d,0x1220100541f1d,0x1290105541f1e,0x12a0106551f1e,0x132010a551f1f,0x1300108551e1f,0x1320109561e1f,0x1290104551e1e,0x1270102541e1e,0x12000fe541e1d,0x11f00fd531e1d,0x11600f7521e1c,0x10d00f0511e1b,0x10400ea501e1a,0xfb00e34f1e19,0xf200dd4e1e18,0xe900d64d1e17,0xe200d04d1e16,0xdf00ce4c1e16,0xd800c94c1e15,0xd600c74b1e15,0xcf00c14b1e14,0xcd00bf4a1e14,0xc600b94a1e13]
  | 1 => #[0xbc00b1491e12,0xb300a9481e11,0xa900a0471e10,0xa2009a471e0f,0x980091461e0e,0x91008b461e0d,0x8e0088451e0d,0x860081451e0c,0x860081451d0c,0x7b0077441d0b,0x740070441d0a,0x680065431d09,0x61005e431d08,0x550053421d07,0x4d004b421d06,0x3f003e411d05,0x360036411d04,0x2e002e411d03,0x1a0019401d02,0xe000e401d01,0x401d00,0x3f1d00,0x3f1d01,0x3f1d02,0x3e1d03,0x3e1d04,0x1600153e1d05,0x2800263e1d06,0x3500333e1d07,0x40003e3e1c08,0x4b00483e1c09,0x5500513e1c0a,0x5e005a3e1c0b,0x6700623e1c0c,0x70006b3e1c0d,0x7900733e1c0e,0x82007a3e1c0f,0x8f00873f1c10,0x97008e3f1c11,0xa000953f1c12,0xa40099401c12,0xac009f401c13,0xb400a6401c14,0xbe00af411c15,0xc600b5411c16,0xd000bd421c17,0xce00bb421b17,0xd800c3431b18,0xe000c9431b19,0xe200ca441b19,0xe900d0441b1a,0xeb00d2451b1a,0xf300d7451b1b,0xf500d8461b1b,0xfc00de461b1c,0xfe00df471b1c,0x10600e4471b1d,0x10800e5481b1d,0x10900e7491b1d,0x11100eb491b1e,0x11200ed4a1b1e,0x11100ea4a1a1e,0x11200eb4b1a1e,0x11a00ef4b1a1f]
  | 2 => #[0x11b00f14c1a1f,0x11d00f24d1a1f,0x11f00f34e1a1f,0x12000f54f1a1f,0x12000f250191f,0x11900ef50191e,0x11200eb50191d,0x11400ec51191d,0x10d00e951191c,0x10600e551191b,0x10400e350191b,0xfc00dc50181a,0xf500d8501819,0xee00d4501818,0xec00d24f1818,0xe500ce4f1817,0xdf00c94f1816,0xd600c34e1815,0xcf00be4e1814,0xcd00bc4d1814,0xc700b74d1813,0xc600b64d1713,0xbd00af4c1712,0xb600aa4c1711,0xb400a74b1711,0xae00a24b1710,0xa5009b4a170f,0x9e00964a170e,0x9b009349170e,0x95008e49170d,0x8f008849170c,0x8b008548170c,0x85008048170b,0x82007d47170b,0x7b007747170a,0x71006d461609,0x660063451608,0x60005e451607,0x550053441606,0x4f004e441605,0x490048431605,0x430042431604,0x360035421603,0x260026411602,0x200020411601,0x401600,0x3f1600,0x3f1500,0x3e1500,0x3e1501,0x3d1502,0x3c1503,0x3c1504,0x3b1505,0x3a1506,0x391507,0x391508,0x381509,0x381409,0x38140a,0x37140a,0x37140b,0x7000437140c,0x36140c]
  | 3 => #[0x15000f36140d,0x2f002836140e,0x1e001735140e,0x35002d35140f,0x45003c351410,0x4a0040341411,0x560049341312,0x620054341313,0x5b004d331313,0x670058331314,0x720061331315,0x7d006a331316,0x870073331317,0x8e0077331218,0x98007e331219,0xa1008533121a,0xaa008c33121b,0xb7009534121c,0xbd009734111d,0xc0009a35111d,0xc9009f35111e,0xcc00a236111e,0xcf00a537111e,0xd700a937111f,0xd800a738101f,0xdb00a939101f,0xde00ab3a101f,0xe100ae3b101f,0xe400b03c101f,0xe100aa3c0f1f,0xe400ac3d0f1f,0xe000ab3e0f1e,0xe300ad3f0f1e,0xdc00ab3f0f1d,0xdf00ad400f1d,0xdc00a7400e1d,0xde00a8410e1d,0xd700a6410e1c,0xda00a7420e1c,0xd300a5420e1b,0xce00a3430e1a,0xc800a0430e19,0xc7009d440d19,0xc1009a440d18,0xbb0097440d17,0xbd0099450d17,0xb70096450d16,0xb00093450d15,0xa8008b450c14,0xa20088450c13,0x9c0085450c12,0x960081450c11,0x90007d450c10,0x8a007a450c0f,0x840076450c0e,0x7c006f450b0d,0x76006b450b0c,0x6d0063440b0b,0x67005f440b0a,0x61005a440b09,0x5b0056440b08,0x51004c430b07,0x50004b430a07,0x4a0047430a06]
  | 4 => #[0x440041420a06,0x3e003c420a05,0x380037420a04,0x330032420a03,0x2a0029410a03,0x240024410a02,0x200020410a01,0xc000c400a01,0x400a00,0x3f0a00,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3d0903,0x3c0904,0x3b0904,0x3b0905,0x3a0906,0x3a0806,0x390807,0x390808,0x380808,0x380809,0x37080a,0x36080b,0x36080c,0x35080c,0x35080d,0x34080d,0x34070e,0x34070f,0x33070f,0x330710,0x320710,0x320711,0x310712,0x310713,0x300713,0x300614,0x2f0614,0x2f0615,0x2e0616,0x2e0617,0x2d0617,0x1100032d0618,0x2c0618,0x2c0518,0x2c0519,0x2b051a,0x500002a051b,0x2b000d2a051c,0x2a041c,0x29041c,0x5000029041d,0x15000328041e,0x28031f,0x16000229031f,0x29021f,0x2a021f,0x2b021f,0x2b021e,0x2c011e,0x2d011e]
  | 5 => #[0x2d011d,0x2e011d,0x2f011c,0x2f001c,0x30001b,0x31001b,0x31001a,0x32001a,0x320019,0x330019,0x330018,0x340018,0x350017,0x360016,0x360015,0x370015,0x370014,0x380014,0x380013,0x390012,0x3a0011,0x3a0010,0x3b000f,0x3b000e,0x3c000d,0x3c000c,0x3d000c,0x3d000b,0x3d000a,0x3e0009,0x3e0108,0x3e0107,0x800023f0106,0x3f0105,0x3f0104,0x3f0103,0x3f0102,0x3f0202,0x3f0201,0x3f0200,0x3f0203,0x3f0303,0x3f0304,0x3e0305,0x3e0306,0x3e0307,0x3d0307,0x3d0308,0x3d0309,0x1a000f3d030a,0x3c040a,0x1b00103c040b,0x1300083b040c,0x2400153b040d,0x2100113a040e,0x2e001a3a040f,0x2c0017390410,0x2b0015380411,0x35001f380511,0x400027380512,0x35001e370512,0x410026370513,0x420025360514,0x430025350515]
  | 6 => #[0x4e002b350516,0x450024340516,0x580034340617,0x50002e330617,0x53002f320618,0x560030310619,0x59003030061a,0x65003b2f071b,0x5e00362e071b,0x69003c2e071c,0x6200372d071c,0x6d003d2d071d,0x6600392c071d,0x68003d2b081d,0x7300442b081e,0x6d003f2a081e,0x72004129081f,0x6c003c28081f,0x74004628091f,0x7b004e280a1f,0x700047280a1e,0x64003f280a1d,0x6b0044290a1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x4b00312b0b19,0x5a003f2c0c19,0x4c00342c0c18,0x54003c2d0c18,0x4500302d0c17,0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x210014300d13,0x17000c310d12,0x20000320d11,0x320d10,0x330d0f,0x340d0e,0x340e0e,0x350e0d,0x350e0c,0x360e0c,0x370e0b,0x370e0a,0x380e0a,0x380e09,0x390e09,0x390e08,0x3a0e07,0x3a0e06,0x3b0f06,0x3b0f05,0x3c0f05,0x3c0f04,0x3d0f03,0x3d0f02,0x3e0f02,0x3e0f01]
  | 7 => #[0x3e0f00,0x3f0f00,0x400f00,0x401000,0xd000d401001,0x250025411002,0x2c002b411003,0x3b003a421004,0x41003f421005,0x480045421006,0x540051431007,0x5a0056431008,0x61005d431109,0x68006343110a,0x73006c44110b,0x79007244110c,0x80007744110d,0x87007c44110e,0x8d008244110f,0x940087441110,0x950089441210,0x9c008e441211,0xa30093441212,0xaa0098441213,0xb0009d441214,0xae009a431214,0xb5009f431215,0xbc00a4431216,0xc300a8431217,0xc200a9421317,0xc900ae421318,0xd100b2421319,0xce00b0411319,0xd600b541131a,0xdb00b740131b,0xdf00b93f131c,0xe100bd3f141c,0xde00ba3e141c,0xe600be3e141d,0xe300bc3d141d,0xea00c03d141e,0xe700be3c141e,0xe400bb3b141e,0xe900be3a141f,0xec00c13a151f,0xe900bf39151f,0xe500bc38151f,0xe200ba37151f,0xdf00b736151f,0xdc00b535151f,0xdf00b835161f,0xdb00b534161f,0xd300b034161e,0xcf00ad33161e,0xc600a633161d,0xc300a332161d,0xba009d32161c,0xae009531171b,0xa5008d31171a,0x9b0085311719,0x90007d311718,0x860074311717,0x7b006b311716,0x800070321716]
  | 8 => #[0x750067321715,0x770069321815,0x6b005f321814,0x5f0053321813,0x59004f331812,0x4b0041331811,0x44003c341810,0x33002b34180f,0x2b002535180e,0x16000f35180d,0x24001e36180d,0x12000c36180c,0x15000e36190b,0x15000e37190b,0x10000b37190a,0xa0007381909,0x40003391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x3f1a00,0x401a00,0x200020411a01,0x260026411a02,0x300030421a02,0x360036421a03,0x440043431a04,0x4a0049431a05,0x560055441a06,0x620060451a07,0x680066451a08,0x6c006a461a08,0x73006f461a09,0x7d0079471a0a,0x870082481a0b,0x8d0088481a0c,0x8e0088481b0c,0x980091491b0d,0xa1009a4a1b0e,0xa8009f4a1b0f,0xb100a74b1b10,0xb800ad4b1b11,0xc100b44c1b12,0xc800ba4c1b13,0xca00bc4d1b13,0xd100c14d1b14,0xd700c64d1b15,0xd900c84e1b15,0xe000cd4e1b16,0xe700d24e1b17,0xf000d94f1b18,0xf100db4f1c18,0xf800e04f1c19,0xff00e44f1c1a,0x10700e94f1c1b,0x10e00ee4f1c1c,0x11500f24f1c1d]
  | 9 => #[0x11c00f64f1c1e,0x11b00f54e1c1e,0x12200f94e1c1f,0x12100f84d1c1f,0x12200fb4d1d1f,0x12100fa4c1d1f,0x11f00f84b1d1f,0x11d00f74a1d1f,0x11c00f5491d1f,0x11400f1491d1e,0x11200ef481d1e,0x11100ee471d1e,0x10700e7461d1d,0x10500e6451d1d,0xfe00e1451d1c,0xfc00df441d1c,0xf400da441d1b,0xf200d8431d1b,0xea00d2431d1a,0xea00d2421e1a,0xe200cc421e19,0xe000cb411e19,0xd800c4411e18,0xd600c2401e18,0xce00bc401e17,0xc600b6401e16,0xc200b23f1e16,0xba00ac3f1e15,0xb200a53f1e14,0xae00a13e1e14,0xa6009a3e1e13,0x9d00933e1e12,0x95008c3e1e11,0x87007f3d1e10,0x7e00773d1e0f,0x75006f3d1e0e,0x6c00673d1e0d,0x62005e3d1e0c,0x5800543d1e0b,0x4e004b3d1e0a,0x4300403d1e09,0x3600343d1e08,0x2800263d1e07,0x1600113d1e06,0xd000a3d1e05,0x200013e1e04,0x3e1e03,0x3e1e02,0x3e1e01,0x3f1e01,0x3f1f00,0x401f00,0xe000e401f01,0x1a001a401f02,0x2f002e411f03,0x370036411f04,0x460045421f05,0x4d004c421f06,0x5a0058431f07,0x11700f8531e1c,0xd500c54b1d15,0xce00c04b1d14,0xcc00be4a1d14,0xc500b84a1d13]
  | 10 => #[0xbb00b0491d12,0xb200a8481d11,0xa8009f471d10,0xa10099471d0f,0x970090461d0e,0x90008a461d0d,0x8d0087451d0d,0xe000e401c01,0x401c00,0x3f1c00,0x3f1c01,0x3f1c02,0x3e1c03,0x3e1c04,0x1500143e1c05,0x2700263e1c06,0x3400323e1c07,0x7800723e1b0e,0x8100793e1b0f,0x8e00853f1b10,0x96008c3f1b11,0x9e00933f1b12,0xa30097401b12,0xab009e401b13,0xb200a4401b14,0xbd00ad411b15,0xc400b3411b16,0xe000c8441a19,0xe800ce441a1a,0xea00cf451a1a,0xf100d4451a1b,0xf300d6461a1b,0xfb00db461a1c,0xfd00dd471a1c,0x10400e1471a1d,0x10600e3481a1d,0x10800e4491a1d,0x10f00e9491a1e,0x11800ec4b191f,0x11a00ee4c191f,0x11b00ef4d191f,0x11d00f04e191f,0x11e00f14f191f,0x11700ec50181e,0x11000e850181d,0x11200e951181d,0x10b00e651181c,0x10400e251181b,0x10200e050181b,0xfa00da50171a,0xf300d6501719,0xed00d2501718,0xeb00d04f1718,0xe400cc4f1717,0xde00c74f1716,0xd500c14e1715,0xce00bc4e1714,0xcc00ba4d1714,0xc500b44d1613,0xbc00ad4c1612,0xb500a84c1611,0xb300a64b1611,0xad00a14b1610,0xa4009a4a160f]
  | 11 => #[0x9d00944a160e,0x9b009249160e,0x94008d49160d,0x8e008749160c,0x8b008448160c,0x85007f48160b,0x81007c47160b,0x7b007647160a,0x70006c461509,0x660063451508,0x60005d451507,0x550053441506,0x4f004d441505,0x490048431505,0x430042431504,0x360035421503,0x260026411502,0x200020411501,0x401500,0x401400,0x3f1400,0x3e1400,0x3e1401,0x3d1402,0x3c1403,0x3c1404,0x3b1405,0x3a1406,0x391407,0x391308,0x381309,0x38130a,0x37130a,0x37130b,0x37130c,0x36130c,0xe000936130d,0x2c002536130e,0x19001335130e,0x32002a35130f,0x2f002635120f,0x400036351210,0x45003a341211,0x530047341212,0x5f0051341213,0x58004a331213,0x640055331214,0x70005e331215,0x7a0067331216,0x82006c331117,0x8c0074331118,0x95007b331119,0x9e008233111a,0xa7008833111b,0xb1008d34101c,0xba009234101d,0xbd009535101d,0xc6009a35101e,0xc9009d36101e,0xc60098360f1e,0xc9009b370f1e,0xd1009f370f1f,0xd400a1380f1f,0xd800a4390f1f]
  | 12 => #[0xdb00a63a0f1f,0xdb00a23b0e1f,0xde00a43c0e1f,0xe100a63d0e1f,0xdd00a63e0e1e,0xe000a83f0e1e,0xdd00a13f0d1e,0xd6009f3f0d1d,0xd900a1400d1d,0xdb00a2410d1d,0xd400a0410d1c,0xd700a1420d1c,0xd0009f420d1b,0xcd0098420c1b,0xc90098430c1a,0xc20095430c19,0xc50097440c19,0xbe0094440c18,0xb80092440c17,0xbb0094450c17,0xb2008b450b16,0xac0089450b15,0xa60086450b14,0xa00084450b13,0x9a0081450b12,0x94007d450b11,0x920079450a11,0x8c0076450a10,0x860073450a0f,0x800070450a0e,0x7b006c450a0d,0x750069450a0c,0x6b0061440a0b,0x66005d440a0a,0x64005b44090a,0x5f0057440909,0x590053440908,0x4f004a430907,0x490046430906,0x430040420906,0x3d003b420905,0x380036420904,0x330032420903,0x290028410803,0x240023410802,0x200020410801,0xb000b400801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3d0803,0x3c0704,0x3b0704,0x3b0705,0x3a0706,0x390707,0x390708,0x380708,0x380709,0x37070a,0x37060a,0x36060b]
  | 13 => #[0x36060c,0x35060c,0x35060d,0x34060d,0x34060e,0x34060f,0x33060f,0x330610,0x320510,0x320511,0x310512,0x310513,0x300513,0x300514,0x2f0514,0x2f0515,0x2e0416,0x2e0417,0x2d0417,0x2d0418,0x2c0418,0x2c0419,0x2b041a,0x2a031b,0x2a031c,0x29031c,0x29031d,0x28021e,0x28021f,0x28011f,0x29011f,0x2a011f,0x2a001f,0x2b001f,0x2b001e,0x2c001e,0x2d001e,0x2d001d,0x2e001d,0x390112,0x3a0111,0x3a0110,0x3b010f,0x3b010e,0x3c010d,0xf00043c020c,0x2700123d020c,0x1c000c3d020b,0xb00033d020a,0x1b000e3e0209,0xd00053e0208,0x3e0207,0x14000d3f0206,0x1900133f0306,0xc00083f0305,0x3f0302,0x3f0301,0x3f0300,0x3f0400,0x3f0401,0x3f0402,0x3f0403,0x3f0404,0x3e0405]
  | 14 => #[0x3e0406,0xe00083e0407,0x3d0507,0x3d0508,0x1a00123d0509,0x27001d3d050a,0x1000083c050a,0x2200173c050b,0x1e00123b050c,0x2c001d3b050d,0x3000213a060e,0x3c002a3a060f,0x3c0029390610,0x3c0028380611,0x47002f380612,0x3d0027370612,0x48002e370613,0x500036360714,0x530036350715,0x5d003d350716,0x550037340716,0x5f003d340717,0x580037330717,0x5b0038320718,0x620040320818,0x650041310819,0x69004330081a,0x6d00442f081b,0x66003f2e081b,0x7100452e081c,0x6a00402d081c,0x7c004f2d091d,0x76004b2c091d,0x7000462b091d,0x7b004c2b091e,0x7500482a091e,0x810052290a1f,0x820056280b1f,0x77004e280b1e,0x7d0056280c1e,0x71004d280c1d,0x770052290c1d,0x6b004a290c1c,0x72004f2a0c1c,0x6500462a0c1b,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x4a00372e0e16,0x3900282e0e15,0x4400322f0e15,0x3100222f0e14,0x3d002d300e14,0x29001c300e13,0x200015310e12,0x15000c320e11,0x320f10,0x330f0f,0x340f0e,0x350f0d]
  | 15 => #[0x350f0c,0x360f0c,0x370f0b,0x370f0a,0x380f0a,0x380f09,0x391009,0x391008,0x3a1007,0x3a1006,0x3b1006,0x3b1005,0x3c1005,0x3c1004,0x3d1003,0x3d1002,0x3e1002,0x3e1001,0x3e1100,0x3f1100,0x401100,0xd000d401101,0x250025411102,0x2c002b411103,0x3b003a421104,0x410040421105,0x490047421206,0x550052431207,0x5b0058431208,0x62005e431209,0x69006443120a,0x74006d44120b,0x7a007344120c,0x81007844120d,0x88007e44120e,0x90008544130f,0x96008a441310,0x9d0090441311,0xa40095441312,0xab009a441313,0xb2009f441314,0xaf009d431314,0xb600a2431315,0xb800a4431415,0xbf00a9431416,0xc600ae431417,0xc400ac421417,0xcb00b1421418,0xd200b5421419,0xd000b3411419,0xd800b841141a,0xdd00bb40141b,0xdf00be40151b,0xe300c03f151c,0xe000bd3e151c,0xe800c23e151d,0xe500c03d151d,0xed00c43d151e,0xea00c23c151e,0xe700bf3b151e,0xe900c33b161e,0xee00c53a161f,0xeb00c339161f,0xe800c038161f]
  | 16 => #[0xe500be37161f,0xe200bb36161f,0xe100bc35171f,0xde00b934171f,0xd500b334171e,0xd200b033171e,0xc900aa33171d,0xc500a632171d,0xbc00a032171c,0xb1009831181b,0xa7009031181a,0x9d0088311819,0x930080311818,0x880077311817,0x7d006d311816,0x820072321816,0x79006b321915,0x6d0061321914,0x610056321913,0x5b0051331912,0x4d0044331911,0x46003e341910,0x35002e34190f,0x2e002835190e,0x1d001435190d,0x26002136190d,0x19001236190c,0x170010371a0a,0x12000c381a09,0xc0008391a08,0x50003391a07,0x500033a1a07,0x3a1a06,0x3b1a05,0x3c1a04,0x3c1a03,0x3d1a03,0x3d1a02,0x3e1a01,0x270026411b02,0x300030421b02,0x370036421b03,0x440043431b04,0x4b004a431b05,0x570055441b06,0x620060451b07,0x690066451b08,0x6d006a461b08,0x730070461b09,0x7e007a471b0a,0x870083481b0b,0xb200a84b1c10,0xb800ae4b1c11,0xc200b64c1c12,0xc800bb4c1c13,0xcb00bd4d1c13,0xd200c24d1c14,0xd800c84d1c15,0xda00ca4e1c15,0xe100cf4e1c16,0xe800d44e1c17,0x10f00f04f1d1c,0x11700f54f1d1d,0x11e00f94f1d1e]
  | 17 => #[0x11c00f84e1d1e,0x12400fc4e1d1f,0x11400f2481e1e,0x11200f0471e1e,0x10900ea461e1d,0x10700e8451e1d,0xff00e3451e1c,0xfd00e1441e1c,0xf500dc441e1b,0xf400da431e1b,0xec00d4431e1a,0x3f1f01,0xda00cb4d1e15,0xeb00d74e1e17,0xf400de4f1e18,0xfd00e5501e19,0x10600ec511e1a,0x10e00f2521e1b,0x11400f4521d1c,0x10b00ee511d1b,0x10300e8501d1a,0xfa00e24f1d19,0xf100db4e1d18,0xe800d44d1d17,0xe000cf4d1d16,0xde00cd4c1d16,0xd700c74c1d15,0x850080451c0c,0x7a0076441c0b,0x73006f441c0a,0x680065431c09,0x60005e431c08,0x540052421c07,0x4c004b421c06,0x3e003d411c05,0x360035411c04,0x2e002e411c03,0x190019401c02,0x3e1b04,0x1400133e1b05,0x2600253e1b06,0x3400323e1b07,0x3f003d3e1b08,0x4a00473e1b09,0x5400503e1b0a,0x5d00593e1b0b,0x6700613e1b0c,0x70006a3e1b0d,0x9d00923f1a12,0xa20096401a12,0xa9009c401a13,0xb100a3401a14,0xbb00ab411a15,0xc300b1411a16,0xcd00b9421a17,0xd700c1431a18,0xde00c6431a19,0xf000d245191b,0xf200d446191b,0xf900d846191c,0xfb00da47191c,0x10200de47191d,0x10400e048191d,0x10600e149191d]
  | 18 => #[0x10d00e649191e,0x10f00e74a191e,0x11100e84b191e,0x11800ea4c181f,0x11900eb4d181f,0x11b00ed4e181f,0x11d00ee4f181f,0x11e00ef50181f,0x11500e850171e,0x10e00e550171d,0x11000e651171d,0x10900e351171c,0x10300df51171b,0x10100de50171b,0xf800d750161a,0xf200d3501619,0xeb00cf501618,0xe900cd4f1618,0xe300c94f1617,0xdc00c54f1616,0xd400bf4e1615,0xcd00bb4e1614,0xcb00b94d1614,0xc300b24d1513,0xbb00ab4c1512,0xb400a74c1511,0xb200a44b1511,0xac00a04b1510,0xa300984a150f,0x9d00934a150e,0x9a009149150e,0x93008b49150d,0x8d008649150c,0x8a008348150c,0x84007e48150b,0x80007a47140b,0x7a007547140a,0x70006c461409,0x660062451408,0x5f005d451407,0x540052441406,0x4e004d441405,0x490047431405,0x430042431404,0x350035421403,0x260025411402,0x200020411301,0x401300,0x3f1300,0x3e1300,0x3e1301,0x3d1302,0x3c1303,0x3c1304,0x3b1305,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x38120a,0x37120a,0x37120b,0x37120c]
  | 19 => #[0x36120c,0x36120d,0x29002236120e,0xa000535110e,0x2b002335110f,0x3d0033351110,0x420037341111,0x500044341112,0x5d004e341113,0x550047331113,0x620052331114,0x6a0058331015,0x750060331016,0x7f0069331017,0x890070331018,0x920077331019,0x9b007e33101a,0x980079330f1a,0xa1007f330f1b,0xae0089340f1c,0xb6008e340f1d,0xba0091350f1d,0xbf0090350e1e,0xc20093360e1e,0xc60095370e1e,0xce0099370e1f,0xd1009c380e1f,0xd4009e390e1f,0xd10098390d1f,0xd4009a3a0d1f,0xd7009c3b0d1f,0xda009e3c0d1f,0xd900983d0c1f,0xd600983e0c1e,0xd9009a3f0c1e,0xd200983f0c1d,0xd6009a400c1d,0xd8009b410c1d,0xce0092410b1c,0xd00093420b1c,0xca0091420b1b,0xc60091430b1a,0xbf008f430b19,0xbf0089440a19,0xb90087440a18,0xb30085440a17,0xb50087450a17,0xaf0085450a16,0xa90083450a15,0xa30081450a14,0x9b0079450913,0x950077450912,0x900074450911,0x8a0072450910,0x84006f45090f,0x7f006c45090e,0x77006545080d,0x72006245080c,0x69005c44080b,0x63005844080a,0x5e0055440809,0x580051440808,0x4e0049430807,0x490045430806]
  | 20 => #[0x42003d420706,0x3c0039420705,0x370035420704,0x320031420703,0x290027410703,0x230023410702,0x200020410701,0xb000b400701,0x400700,0x3f0700,0x3f0600,0x3e0600,0x3e0601,0x3d0602,0x3d0603,0x3c0604,0x3b0604,0x3b0605,0x3a0606,0x3a0506,0x390507,0x390508,0x380508,0x380509,0x37050a,0x36050b,0x36050c,0x35050c,0x35040d,0x34040d,0x34040e,0x34040f,0x33040f,0x330410,0x320410,0x320411,0x310412,0x310413,0x300413,0x300314,0x2f0314,0x2f0315,0x2e0316,0x2e0317,0x2d0317,0x2d0318,0x2c0318,0x2c0218,0x2c0219,0x2b021a,0x2a021b,0x2a021c,0x2a011c,0x29011c,0x29011d,0x28011e,0x28001e,0x28001f,0x29001f,0x32011a,0x320119,0x330119,0x330118,0x340118]
  | 21 => #[0x350117,0x360116,0x1c0006360215,0x2d000d370215,0x200007370214,0x2f000e380214,0x23000a380213,0x27000c390212,0x2b000f3a0211,0x1f00093a0210,0x2f00173a0310,0x32001a3b030f,0x2700133b030e,0x2b00183c030d,0x2000103c030c,0x30001d3d030c,0x2600173d030b,0x2200173d040a,0x28001e3e0409,0x1e00163e0408,0x1d00183f0406,0x11000d3f0405,0x3f0502,0x3f0501,0x3f0500,0x3f0503,0x3f0603,0x3f0604,0x3e0605,0x3e0606,0x1800133e0607,0x3d0607,0xa00053d0608,0x1f00183d0609,0x2b00223d060a,0x1e00163c070a,0x2c00223c070b,0x2a001f3b070c,0x3600293b070d,0x3600283a070e,0x4100303a070f,0x41002f390710,0x460035390810,0x470035380811,0x52003c380812,0x490035370812,0x54003c370813,0x56003d360814,0x59003d350815,0x620044350816,0x5b003e340816,0x6b004c340917,0x640046330917,0x680047320918,0x6b0049310919,0x6f004a30091a,0x7900532f0a1b,0x73004e2e0a1b,0x7d00552e0a1c,0x7800502d0a1c,0x8200572d0a1d,0x7d00522c0a1d,0x77004e2b0a1d,0x8100542b0a1e]
  | 22 => #[0x87005c2b0b1e,0x8200582a0b1e,0x87005a290b1f,0x88005d280c1f,0x82005c280d1e,0x770054280d1d,0x7d0059290d1d,0x760056290e1c,0x7c005b2a0e1c,0x7000522a0e1b,0x7600582b0e1b,0x6a004f2b0e1a,0x5d00442b0e19,0x64004b2c0e19,0x5b00452c0f18,0x62004c2d0f18,0x5500412d0f17,0x4f003c2e0f16,0x3e002e2e0f15,0x4800372f0f15,0x3700282f0f14,0x420032300f14,0x2f0022300f13,0x2d0021311012,0x24001a321011,0x321010,0x33100f,0x34100e,0x35100d,0x35100c,0x36100c,0x37110b,0x37110a,0x38110a,0x381109,0x391109,0x391108,0x3a1107,0x3a1106,0x3b1106,0x3b1105,0x3c1105,0x3c1104,0x3d1203,0x3d1202,0x3e1202,0x3e1201,0x3e1200,0x3f1200,0x401200,0xd000d401201,0x260025411202,0x2c002c411203,0x3b003a421204,0x420041421305,0x490047421306,0x550053431307,0x5c0059431308,0x63005f431309,0x6a006543130a,0x74006e44130b,0x7b007444130c,0x7c007544140c,0x83007b44140d]
  | 23 => #[0x8a008144140e,0x91008644140f,0x98008c441410,0x9e0091441411,0xa50097441412,0xac009c441413,0xb300a1441414,0xb200a1431514,0xba00a6431515,0xc100ab431516,0xc800b0431517,0xc600ae421517,0xcd00b3421518,0xd400b8421519,0xd200b6411519,0xd900bb41151a,0xe100c140161b,0xe500c33f161c,0xe200c13e161c,0xea00c53e161d,0xe700c33d161d,0xef00c83d161e,0xec00c53c161e,0xeb00c63b171e,0xf000c93a171f,0xed00c639171f,0xea00c438171f,0xe700c137171f,0xe400be36171f,0xe300bf35181f,0xe000bc34181f,0xd700b634181e,0xd400b333181e,0xcb00ad33181d,0xc700aa32181d,0xbe00a332181c,0xb3009b31191b,0xa9009331191a,0x9f008b311919,0x950082311918,0x8a0079311917,0x7f0070311916,0x840075321916,0x6f0063321a14,0x630058321a13,0x5d0053331a12,0x4f0046331a11,0x480041341a10,0x370030341a0f,0x30002a351a0e,0x24001a351a0d,0x290024361a0d,0x200017361a0c,0x1c0014361a0b,0x1c0014371a0b,0xc0008391b07,0xc00083a1b07,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1b03,0x3d1b03,0x3d1b02,0x3e1b01]
  | 24 => #[0x3f1b00,0x401b00,0x200020411b01,0x570056441c06,0x620060451c07,0x690066451c08,0x6d006b461c08,0x740071461c09,0x7e007a471c0a,0x880083481c0b,0x8f0089481c0c,0x980092491c0d,0xa2009a4a1c0e,0xa800a04a1c0f,0xdb00cb4e1d15,0xe200d04e1d16,0xe900d64e1d17,0xf200dd4f1d18,0x10100e64f1d1a,0x10800eb4f1d1b,0x12400fe4d1e1f,0x12200fc4c1e1f,0x12100fb4b1e1f,0x11f00f94a1e1f,0x11d00f8491e1f,0x11600f3491e1e,0x63005f3d1f0c,0x5900553d1f0b,0x4f004b3d1f0a,0x4300413d1f09,0x3700353d1f08,0x2800273d1f07,0x1c00153d1f06,0x13000e3d1f05,0x800063e1f04,0x3e1f03,0x3e1f02,0x3e1f01,0x6d006a441e09,0x740071441e0a,0x780074451e0a,0x7f007b451e0b,0x890084461e0c,0x94008e471e0d,0x9b0094471e0e,0xa5009d481e0f,0xac00a3481e10,0xae00a5491e10,0xb500ab491e11,0xbf00b34a1e12,0xc700ba4b1d13,0xd000c24c1d14,0xd900c94d1d15,0xfb00e3501d19,0x10400ea511d1a,0x10d00f0521d1b,0x11600f6531d1c,0x11d00fa531d1d,0x11f00fb541d1d,0x1260100541d1e,0x1270101551d1e,0x12f0105551d1f,0x1300106561d1f,0x12d0102551c1f]
  | 25 => #[0x12600fe551c1e,0x12400fd541c1e,0x11d00f9541c1d,0x11c00f8531c1d,0x11300f2521c1c,0x10a00ec511c1b,0x10100e6501c1a,0xef00d94e1c18,0xe600d24d1c17,0xdf00cd4d1c16,0xdc00c94c1b16,0xd500c44c1b15,0xd300c24b1b15,0xcc00bd4b1b14,0xca00bb4a1b14,0xc300b54a1b13,0xba00ae491b12,0xb000a5481b11,0xa7009d471b10,0xa00097471b0f,0x96008e461b0e,0x8f0088461b0d,0x8c0085451b0d,0x84007f451b0c,0x7a0075441b0b,0x73006f441b0a,0x670064431b09,0x60005d431b08,0x540052421b07,0x4c004a421a06,0x3e003d411a05,0x360035411a04,0x2e002d411a03,0x190019401a02,0xe000e401a01,0x3f1a01,0x3f1a02,0x3e1a03,0x3e1a04,0x1300123e1a05,0x1200113e1905,0x2500233e1906,0x3200303e1907,0x3e003b3e1908,0x4800453e1909,0x52004e3e190a,0x5c00573e190b,0x6500603e190c,0x6e00683e190d,0x76006f3e190e,0x7f00773e190f,0x8c00833f1910,0x94008a3f1911,0x9b008f3f1812,0x9f0093401812,0xa70099401813,0xaf009f401814,0xb900a8411815,0xc000ad411816,0xca00b5421817,0xd400bd431818,0xdb00c2431819,0xdd00c4441819,0xe500c944181a]
  | 26 => #[0xe500c845171a,0xec00cd45171b,0xee00ce46171b,0xf600d346171c,0xf800d447171c,0xff00d847171d,0x10100da48171d,0x10200db49171d,0x10a00df49171e,0x10b00e04a171e,0x10b00de4b161e,0x11200e14b161f,0x11400e34c161f,0x11500e44d161f,0x11700e54e161f,0x11900e64f161f,0x11600e24f151f,0x11800e350151f,0x11100e050151e,0x10b00dd50151d,0x10c00df51151d,0x10600dc51151c,0x10400d851141c,0xfd00d551141b,0xfc00d350141b,0xf500d050141a,0xef00cd501419,0xe800c9501418,0xe600c84f1418,0xe000c44f1417,0xde00c14f1317,0xd800be4f1316,0xd000b84e1315,0xc900b44e1314,0xc700b24d1314,0xc100ae4d1313,0xb800a84c1312,0xb200a34c1311,0xb000a14b1311,0xaa009d4b1310,0xa9009b4b1210,0xa000944a120f,0x9a008f4a120e,0x97008d49120e,0x91008849120d,0x8b008349120c,0x88008048120c,0x82007b48120b,0x7e007847120b,0x78007347120a,0x6f006a461209,0x640061451208,0x5e005c451207,0x5e005b451107,0x530051441106,0x4d004c441105,0x480046431105,0x420041431104,0x350034421103,0x200020411101,0x3f1000,0x3e1000,0x3c1003,0x391007]
  | 27 => #[0x390f08,0x370f0c,0x360f0d,0x1c0015360f0e,0x350f0e,0x23001a350f0f,0x1d0014350e0f,0x330028350e10,0x38002b340e11,0x470039340e12,0x540044340e13,0x4b003c330e13,0x580047330e14,0x640050330e15,0x6b0054330d16,0x75005c330d17,0x7f0063330d18,0x88006a330d19,0x920070330d1a,0x9a0076330d1b,0x960070330c1b,0xa30079340c1c,0xab007d340c1d,0xaf0080350c1d,0xb70084350c1e,0xb70080360b1e,0xba0082370b1e,0xc20085370b1f,0xc50087380b1f,0xc80089390b1f,0xc40081390a1f,0xc700833a0a1f,0xcb00853b0a1f,0xce00873c0a1f,0xd100883d0a1f,0xc9007f3e091e,0xcd00803f091e,0xc6007f3f091d,0xca008040091d,0xcc008141091d,0xc1007641081c,0xc4007642081c,0xbe007642081b,0xbb007643081a,0xb50075430819,0xb3006b440719,0xad006a440718,0xa8006a440717,0xab006b450717,0xa5006a450716,0xa0006a450715,0x9b0069450714,0x92005d450613,0x8d005d450612,0x87005d450611,0x82005c450610,0x7d005b45060f,0x78005a45060e,0x71004f45050d,0x6c004f45050c,0x63004d44050b,0x5e004b44050a,0x59004a440509,0x550048440508]
  | 28 => #[0x4a0042430507,0x49003d430407,0x45003c430406,0x3e0036420406,0x390034420405,0x350031420404,0x31002e420403,0x270025410403,0x220021410402,0x200020410401,0xa000a400401,0x400300,0x3e0300,0x3e0301,0x3d0302,0x3d0303,0x3c0304,0x3b0304,0x3b0305,0x3a0306,0x3a0206,0x390207,0x390208,0x380208,0x380209,0x37020a,0x36020b,0x36020c,0x35020c,0x35010d,0x34010d,0x34010e,0x34010f,0x33010f,0x330110,0x320110,0x320111,0x310112,0x310013,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2d0018,0x2c0018,0x2c0019,0x2b001a,0x2a001b,0x2a001c,0x29001c,0x29001d,0x1100012f021c,0x10000130021b,0x26000731021b,0x10000131021a,0x26000732021a,0x120001320219,0x270008330219,0x140002330218,0x400018340318,0x400018350317]
  | 29 => #[0x3f0019360316,0x350014360315,0x40001b370315,0x350016370314,0x40001c380314,0x360017380313,0x420025390412,0x4200273a0411,0x3900213a0410,0x3a00243b040f,0x30001d3b040e,0x3300213c040d,0x2f00213c050c,0x3b002c3d050c,0x3200253d050b,0x2c00233e0509,0x22001b3e0508,0x14000f3e0507,0x20001b3f0506,0x22001e3f0606,0x1700143f0605,0x3f0602,0x3f0601,0x3f0701,0x3f0702,0x3f0703,0x500033f0704,0x3e0705,0x300013e0706,0x1b00173e0707,0x3d0807,0x1600113d0808,0x2600203d0809,0x32002a3d080a,0x22001b3c080a,0x3000273c080b,0x2e00243b080c,0x3a002e3b080d,0x3e00313a090e,0x49003a3a090f,0x4a003a390910,0x4c003a380911,0x560042380912,0x4e003b370912,0x580042370913,0x5f0048360a14,0x62004a350a15,0x6c0051350a16,0x66004b340a16,0x6f0052340a17,0x69004c330a17,0x6d004e320a18,0x710050310a19,0x760056310b19,0x7a0058300b1a,0x7e005a2f0b1b,0x7900552e0b1b,0x83005c2e0b1c,0x7d00572d0b1c,0x8d00642d0c1d,0x8800602c0c1d,0x82005c2b0c1d,0x8d00632b0c1e,0x88005e2a0c1e]
  | 30 => #[0x8d0061290c1f,0x920068290d1f,0x8d0064280d1f,0x92006a280e1f,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x860064290f1d,0x7b005c290f1c,0x8000612a0f1c,0x7400582a0f1b,0x7a005d2b0f1b,0x6e00542b0f1a,0x62004a2b0f19,0x6c00552c1019,0x5f004a2c1018,0x6600502d1018,0x5900452d1017,0x5300412e1016,0x4300332e1015,0x4c003c2f1015,0x3c002d2f1014,0x460037301014,0x39002c301113,0x310026311112,0x2a001f321111,0x321110,0x33110f,0x34110e,0x35110d,0x35120c,0x391209,0x3a1207,0x3b1206,0x3c1205,0x3c1204,0x3d1303,0x3e1302,0xd000d401301,0x260025411302,0x2c002c411303,0x3c003b421304,0x430041421405,0x4a0048421406,0x560053431407,0x5d0059431408,0x630060431409,0x6a006643140a,0x75006f44140b,0x8b008244150e,0x92008844150f,0x99008d441510,0xa00093441511,0xa70099441512,0xae009e441513,0xb500a3441514,0xbb00a8431615,0xc200ae431616,0xc900b3431617,0xc700b1421617,0xcf00b6421618,0xd600bb421619,0xd400b9411619,0xdb00be41161a]
  | 31 => #[0xe700c63f171c,0xe400c43e171c,0xec00c93e171d,0xe900c63d171d,0xf100cb3d171e,0xee00c93c171e,0xef00c939181f,0xec00c738181f,0xe900c437181f,0xe600c236181f,0xd600b633191e,0xcd00b033191d,0xca00ac32191d,0xc000a532191c,0x8c007c311a17,0x810072311a16,0x860077321a16,0x7b006d321a15,0x2b0026361b0d,0x27001c361b0c,0x220019361b0b,0x220019371b0b,0x1e0015371b0a,0x180012381b09,0x12000d391b08,0x370036421c03,0x440044431c04,0x4b004a431c05,0x450044421d05,0x590058431d07,0x6c0069441d09,0x770074451d0a,0x7e007a451d0b,0x890084461d0c,0x93008d471d0d,0x9a0093471d0e,0xa4009c481d0f,0xab00a2481d10,0xad00a4491d10,0xb400aa491d11,0xbe00b24a1d12,0x10300e8511c1a,0x10c00ee521c1b,0x11500f3531c1c,0x12f0103561c1f,0x12b00ff551b1f,0x12400fb551b1e,0x12300fa541b1e,0x11c00f6541b1d,0x11a00f5531b1d,0x11100ef521b1c,0x10900ea511b1b,0x10000e4501b1a,0xf700de4f1b19,0xf600db4f1a19,0xed00d54e1a18,0xe400ce4d1a17,0xdd00ca4d1a16,0xdb00c84c1a16,0xd400c34c1a15,0xd200c14b1a15,0xcb00bb4b1a14,0xc900b94a1a14,0xc200b44a1a13]
  | 32 => #[0xb900ac491a12,0xaf00a4481a11,0xa6009c471a10,0x9f0096471a0f,0x94008c46190e,0x8d008746190d,0x8a008345190d,0x83007d45190c,0x79007444190b,0x72006d44190a,0x660063431909,0x5f005c431908,0x530051421907,0x4b004a421906,0x3d003c411905,0x350035411904,0x2e002d411903,0x190019401902,0xe000e401801,0x401800,0x3f1800,0x3f1801,0x3f1802,0x3e1803,0x3e1804,0x1100103e1805,0x2400233e1806,0x3200303e1807,0x3d003b3e1808,0x4800443e1809,0x4700443e1709,0x51004d3e170a,0x5a00553e170b,0x63005d3e170c,0x6c00653e170d,0x74006d3e170e,0x7d00743e170f,0x8a00803f1710,0x9200873f1711,0x9a008d3f1712,0x9e0091401712,0xa50096401613,0xac009c401614,0xb600a4411615,0xbe00a9411616,0xd100b8431618,0xd800bd431619,0xda00bf441619,0xe100c344161a,0xe200c245151a,0xe900c645151b,0xeb00c846151b,0xf200cc46151c,0xf400ce47151c,0xfb00d147151d,0xfd00d348151d,0xfe00d449151d,0x10500d849151e,0x10700d94a151e,0x10500d54a141e,0x10700d64b141e,0x10e00d94b141f,0x10f00da4c141f,0x11100db4d141f]
  | 33 => #[0x11300dc4e141f,0x11000d74e131f,0x11200d84f131f,0x11400d950131f,0x10d00d750131e,0x10700d550131d,0x10600d151121d,0x10000cf51121c,0xf900cc51121b,0xf800cb50121b,0xf100c950121a,0xeb00c6501219,0xe900c2501119,0xe300bf501118,0xe100be4f1118,0xdb00bb4f1117,0xd500b74f1116,0xcd00b24e1115,0xc700af4e1114,0xc400ad4d1114,0xbe00a94d1113,0xbd00a74d1013,0xb500a14c1012,0xaf009d4c1011,0xac009b4b1011,0xa600974b1010,0x9e00904a100f,0x98008c4a100e,0x95008949100e,0x8f008549100d,0x89008149100c,0x85007c480f0c,0x7f0078480f0b,0x7c0074470f0b,0x760070470f0a,0x6d0068460f09,0x63005f450f08,0x5d005a450f07,0x520050440f06,0x4d004b440f05,0x470045430f05,0x410040430e04,0x340033420e03,0x250025410e02,0x200020410e01,0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x380d0a,0x370c0a,0x370c0b,0x370c0c,0x360c0c,0x360c0d]
  | 34 => #[0x360c0e,0x350c0e,0x90003350c0f,0x2a001e350c10,0x2e0021340c11,0x3a002b340b12,0x480036340b13,0x3e002d330b13,0x4c0039330b14,0x580042330b15,0x63004b330b16,0x730053330a18,0x7c0059330a19,0x85005f330a1a,0x8e0064330a1b,0x96006434091c,0x9d006834091d,0xa2006b35091d,0xa9006e35091e,0xa7006736081e,0xab006937081e,0xb2006b37081f,0xb6006d38081f,0xb9006f39081f,0xb3006439071f,0xb700663a071f,0xba00673b071f,0xbe00683c071f,0xc100693d071f,0xb8005d3e061e,0xbb005d3f061e,0xb6005d3f061d,0xb9005d40061d,0xbc005e41061d,0xb0005041051c,0xb2005042051c,0xad005042051b,0xab005043051a,0xa60050430519,0xa10041440419,0x9d0041440418,0x980041440417,0x9b0048450417,0x960048450416,0x920048450415,0x870048450314,0x830048450313,0x7f0048450312,0x7a0048450311,0x760048450310,0x72004845030f,0x6e004845030e,0x65004845020d,0x61004845020c,0x59004044020b,0x55004044020a,0x520040440209,0x4e0040440208,0x450037430207,0x410037430107,0x3e0037430106,0x37002d420106,0x34002d420105,0x31002d420104]
  | 35 => #[0x2e002d420103,0x230020410103,0x200020410102,0x200020410101,0x80007400101,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3d0003,0x3c0004,0x3b0004,0x3b0005,0x3a0006,0x390007,0x390008,0x380008,0x380009,0x37000a,0x36000b,0x36000c,0x35000c,0x35000d,0x34000d,0x34000e,0x34000f,0x33000f,0x330010,0x320010,0x320011,0x310012,0x2900082a031f,0x37000d2b031f,0x2600072b031e,0x4b001b2c041e,0x5300202d041e,0x48001b2d041d,0x50001f2e041d,0x4e001f2f041c,0x5c002c2f051c,0x59002b30051b,0x60003031051b,0x56002b31051a,0x5d003032051a,0x54002b320519,0x5b0030330519,0x51002b330518,0x61003a340618,0x5f003a350617,0x5d003a360616,0x540034360615,0x5b003a370615,0x520035370614,0x5a003b380614,0x56003d380713,0x55003d390712,0x54003e3a0711,0x4b00373a0710,0x4a00393b070f,0x4100323b070e,0x4100333c070d,0x3b00303c080c,0x4500393d080c]
  | 36 => #[0x3c00323d080b,0x34002d3e0809,0x2a00253e0808,0x1e001a3e0807,0x2500223f0806,0x2700243f0906,0x1c001a3f0905,0xc000a3f0904,0x3f0903,0x3f0902,0x3f0901,0x3f0a01,0x3f0a02,0x3f0a03,0xe000c3f0a04,0x3e0a05,0x12000f3e0a06,0x22001f3e0a07,0x400023d0b07,0x1f001b3d0b08,0x2d00283d0b09,0x3800323d0b0a,0x2b00253c0b0a,0x3800303c0b0b,0x38002f3b0b0c,0x4300393b0b0d,0x47003c3a0c0e,0x5200453a0c0f,0x540046390c10,0x560047380c11,0x60004f380c12,0x590048370c12,0x630050370c13,0x670052360c14,0x6d0058350d15,0x77005f350d16,0x71005a340d16,0x7b0061340d17,0x7a005e320d18,0x7e0061310d19,0x830063300d1a,0x870068300e1a,0x8b006b2f0e1b,0x8600662e0e1b,0x90006d2e0e1c,0x8c00692d0e1c,0x9500702d0e1d,0x91006c2c0e1d,0x90006d2b0f1d,0x9a00742b0f1e,0x9600702a0f1e,0x9b0073290f1f,0x97006f280f1f,0x9b007528101f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x83006629111c,0x8c006f2a121c,0x8000662a121b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219]
  | 37 => #[0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5d004d2e1316,0x4f00402e1315,0x5700482f1315,0x48003a2f1314,0x510043301314,0x410034301313,0x39002e311312,0x320028321311,0x16000e321310,0x33130f,0xc000633140f,0x34140e,0x35140d,0x35140c,0x391409,0x391408,0x3a1407,0x3b1506,0x3c1505,0x3d1503,0x3e1502,0xd000d401501,0x2d002d411603,0x3c003b421604,0x430042421605,0x4a0049421606,0x570054431607,0x5e005b431608,0x650061431609,0x6c006743160a,0x77007144160b,0x7e007744160c,0x7e007844170c,0x85007e44170d,0x8c008444170e,0x94008a44170f,0x9b0090441710,0xa20096441711,0xa9009c441712,0xb000a1441713,0xb700a7441714,0xb500a5431714,0xbc00aa431715,0xbe00ac431815,0xc500b2431816,0xcc00b7431817,0xd200bb421818,0xd900c0421819,0xd700be411819,0xdf00c341181a,0xe400c740181b,0xe900c93f181c,0xe800c93e191c,0xf000cf3e191d,0xed00cc3d191d,0xf500d13d191e,0xf200cf3c191e,0xef00cc3b191e,0xf400cf3a191f,0xf200cd39191f,0xef00ca38191f]
  | 38 => #[0xec00c737191f,0xee00ca371a1f,0xeb00c8361a1f,0xe800c5351a1f,0xe400c2341a1f,0xdb00bc341a1e,0xd800b9331a1e,0xcf00b2331a1d,0xcc00af321a1d,0xc200a8321a1c,0xc400ab321b1c,0xb700a0311b1b,0xad0098311b1a,0xa3008f311b19,0x980087311b18,0x8e007e311b17,0x830074311b16,0x880079321b16,0x7d006f321b15,0x710065321b14,0x65005a321b13,0x5f0055331b12,0x510048331b11,0x4c0044341c10,0x3b0035341c0f,0x34002f351c0e,0x310024351c0d,0x310028361c0d,0x2d0021361c0c,0x28001e361c0b,0x28001e371c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03,0x3d1c03,0x3d1c02,0x3e1c01,0x200020411c01,0x270027411d02,0x310030421d02,0x370036421d03,0x440044431d04,0x4b004a431d05,0x570056441d06,0x630061451d07,0x690067451d08,0x6d006b461d08,0x740071461d09,0x7e007b471d0a,0x880084481d0b,0x8f008a481d0c,0x990093491d0d,0xa2009b4a1d0e,0xa900a14a1d0f,0xb200a94b1d10,0xb900af4b1d11,0xc200b74c1d12,0xc900bc4c1d13]
  | 39 => #[0xcc00be4d1d13,0xd200c44d1d14,0x11100f24f1e1c,0x11800f74f1e1d,0x11f00fc4f1e1e,0x11e00fa4e1e1e,0x12500ff4e1e1f,0x770073451c0a,0x7e0079451c0b,0x880083461c0c,0x8f0089461c0d,0x92008c471c0d,0x990092471c0e,0xa00098471c0f,0xa3009b481c0f,0xaa00a1481c10,0xad00a3491c10,0xb400a9491c11,0xbd00b14a1c12,0xc400b74a1c13,0xc600b94b1c13,0xcd00be4b1c14,0xcf00c04c1c14,0xd600c64c1c15,0xfa00e1501c19,0x10200e5511b1a,0x10a00eb521b1b,0x11300f1531b1c,0x12d0100561b1f,0x12b00fd561a1f,0x12a00fc551a1f,0x12300f8551a1e,0x12100f7541a1e,0x11a00f3541a1d,0x11900f2531a1d,0x11700ef53191d,0x10e00ea52191c,0xfd00df50191a,0xf400d94f1919,0xec00d34e1918,0xe300cd4d1917,0xdc00c84d1916,0xda00c64c1916,0xd300c14c1915,0xd000bd4b1815,0xc900b84b1814,0xc700b64a1814,0xc000b14a1813,0xb700a9491812,0xad00a2481811,0xa4009a471810,0x9d009447180f,0x93008b46180e,0x8d008646180d,0x89008345180d,0x82007d45180c,0x78007344180b,0x70006c44170a,0x650062431709,0x5e005b431708,0x520050421707,0x4b0049421706,0x3d003c411705,0x350034411704]
  | 40 => #[0x2d002d411703,0x190018401702,0xe000d401701,0x401700,0x3f1601,0x3f1602,0x3e1603,0x3e1604,0xe000d3e1605,0x2300213e1606,0x30002e3e1607,0x3c00393e1608,0x4600433e1609,0x4500423e1509,0x4f004b3e150a,0x5800533e150b,0x61005b3e150c,0x6a00633e150d,0x72006a3e150e,0x7b00713e150f,0x88007d3f1510,0x9000843f1511,0x9600883f1412,0x9a008c401412,0xa20092401413,0xa90098401414,0xb3009f411415,0xba00a5411416,0xcd00b3431418,0xd300b4431319,0xd500b6441319,0xdc00ba44131a,0xde00bc45131a,0xe500c045131b,0xe700c146131b,0xee00c546131c,0xf000c647131c,0xf700ca47131d,0xf800cb48131d,0xf600c648121d,0xf800c849121d,0xff00ca49121e,0x10000cc4a121e,0x10200cd4b121e,0x10900cf4b121f,0x10b00d04c121f,0x10c00d14d121f,0x10a00cc4d111f,0x10b00cc4e111f,0x10d00cd4f111f,0x10f00ce50111f,0x10800cc50111e,0x10600c650101e,0x10000c550101d,0x10100c651101d,0xfb00c451101c,0xf900be510f1c,0xf300bd510f1b,0xf100bc500f1b,0xeb00ba500f1a,0xe500b8500f19,0xdf00b6500f18,0xdd00b54f0f18,0xd700b24f0f17]
  | 41 => #[0xd500ad4f0e17,0xcf00ab4f0e16,0xc800a74e0e15,0xc200a54e0e14,0xc000a34d0e14,0xba00a04d0e13,0xb2009b4c0e12,0xac00984c0e11,0xa800934b0d11,0xa200904b0d10,0x9a008a4a0d0f,0x9400864a0d0e,0x910084490d0e,0x8c0080490d0d,0x86007c490d0c,0x830079480d0c,0x7e0075480d0b,0x7a0072470d0b,0x75006d470d0a,0x6a0064460c09,0x61005c450c08,0x5b0057450c07,0x51004e440c06,0x4c0049440c05,0x460044430c05,0x40003f430c04,0x340033420c03,0x250024410c02,0x200020410b01,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x380a0a,0x370a0a,0x370a0b,0x37090c,0x36090c,0x36090d,0x36090e,0x35090e,0x35090f,0x100006350910,0x16000b340911,0x260016340812,0x370024340813,0x2a0018330813,0x3b0025330814,0x48002f330815,0x540038330816,0x62003e330718,0x6b0043330719,0x74004833071a,0x7d004c33071b,0x82004934061c,0x8a004c34061d]
  | 42 => #[0x8f004e35061d,0x96005035061e,0x91004736051e,0x96004837051e,0x9c004937051f,0xa0004b38051f,0xa4004c39051f,0x9a003e39041f,0x9e003f3a041f,0xa100403b041f,0xa500403c041f,0x9c00313d031f,0x9b00323e031e,0x9f00323f031e,0x9b00323f031d,0x9e003240031d,0xa1003241031d,0x8e002241021c,0x90002d42021c,0x8d002d42021b,0x8c003743021a,0x890037430219,0x750040440119,0x730040440118,0x710040440117,0x740048450117,0x720048450116,0x700048450115,0x480048450014,0x480048450013,0x480048450012,0x480048450011,0x480048450010,0x48004845000f,0x48004845000e,0x48004845000d,0x48004845000c,0x40004044000b,0x40004044000a,0x400040440009,0x400040440008,0x370037430007,0x370037430006,0x2d002d420006,0x2d002d420005,0x2d002d420004,0x2d002d420003,0x200020410003,0x200020410002,0x200020410001,0x400001,0x310213,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0216,0x2e0217,0x2d0217,0x2c0319,0x2b031a,0x36001228051e,0x46001a28051f,0x4f002029051f]
  | 43 => #[0x5d002c29061f,0x6400312a061f,0x6b00352b061f,0x6a003a2b071e,0x71003e2c071e,0x7600432d071e,0x7300422e071d,0x6f00412f071c,0x76004a2f081c,0x73004930081b,0x78004d31081b,0x6f004731081a,0x75004c32081a,0x6c0046320819,0x72004b330819,0x680046330818,0x740052340918,0x710051350917,0x6e0050360916,0x65004a360915,0x6b004f370915,0x620049370914,0x68004f380914,0x63004e380a13,0x61004d390a12,0x5f004d3a0a11,0x5600463a0a10,0x5400463b0a0f,0x4b003e3b0a0e,0x4a003f3c0a0d,0x43003a3c0b0c,0x4c00433d0b0c,0x43003b3d0b0b,0x3a00343e0b09,0x30002b3e0b08,0x2400213e0b07,0x2900273f0b06,0x2a00283f0c06,0x1f001d3f0c05,0x11000f3f0c04,0x3f0c03,0x3f0c02,0x3f0c01,0x3f0c00,0x3f0d01,0x3f0d02,0x3f0d03,0x1200113f0d04,0x3e0d05,0x1800163e0d06,0x2700243e0d07,0xf000d3d0d07,0x2400203d0d08,0x32002e3d0e09,0x3e00383d0e0a,0x32002d3c0e0a,0x3e00373c0e0b,0x3f00373b0e0c,0x4a00413b0e0d,0x4c00423a0e0e,0x56004b3a0e0f,0x59004c390e10,0x5b004f390f10,0x5e0051380f11]
  | 44 => #[0x680059380f12,0x620053370f12,0x6c005b370f13,0x6f005d360f14,0x730060350f15,0x7d0067350f16,0x780062340f16,0x84006d341017,0x84006b321018,0x89006e311019,0x8e007130101a,0x9300742f101b,0x9100742e111b,0x9b007c2e111c,0x9700772d111c,0xa1007f2d111d,0x9c007b2c111d,0x9800772b111d,0xa2007e2b111e,0x9e007a2a111e,0xa1007f2a121e,0xa7008229121f,0xa3007f28121f,0xa6008328131f,0x9c007b28131e,0x90007328131d,0x95007729131d,0x99007b29141d,0x8d007229141c,0x9200772a141c,0x87006e2a141b,0x8c00722b141b,0x8000692b141a,0x74005f2b1419,0x7a00652c1419,0x71005e2c1518,0x7700632d1518,0x6a00592d1517,0x6300532e1516,0x5500472e1515,0x5d004e2f1515,0x4e00412f1514,0x560049301514,0x47003b301513,0x400035311512,0x3c0032321611,0x26001e321610,0x1b001433160f,0xa000634160e,0x5000335160d,0x1000035160c,0x1000036160c,0x37160b,0x37160a,0x38160a,0x381609,0x391609,0x391608,0x3a1707,0x3a1706,0x3b1706,0x3b1705,0x3c1705,0x3c1704]
  | 45 => #[0x3d1703,0x3d1702,0x3e1702,0x3e1701,0x3e1700,0x3f1700,0x260026411802,0x2e002d411803,0x3d003c421804,0x440043421805,0x4b0049421806,0x580055431807,0x5f005c431808,0x660062431809,0x6d006943180a,0x7f007944180c,0x86007f44180d,0x8e008744190e,0x95008d44190f,0x9d0093441910,0xa40099441911,0xab009f441912,0xb300a5441913,0xba00ab441914,0xb700a8431914,0xbf00ae431915,0xc600b4431916,0xce00b9431917,0xcc00b7421917,0xd300bd421918,0xd500bf421a18,0xdc00c5421a19,0xda00c3411a19,0xe200c8411a1a,0xe800cc401a1b,0xed00cf3f1a1c,0xea00cc3e1a1c,0xf200d13e1a1d,0xef00cf3d1a1d,0xf700d43d1a1e,0xf400d23c1a1e,0xf300d23b1b1e,0xf800d53a1b1f,0xf600d2391b1f,0xf300d0381b1f,0xf000cd371b1f,0xed00cb361b1f,0xea00c8351b1f,0xe700c5341b1f,0xde00bf341b1e,0xda00bc331b1e,0xd300b8331c1d,0xd000b4321c1d,0xc600ad321c1c,0xb900a2311c1b,0xaf009a311c1a,0xa50092311c19,0x9a0089311c18,0x900080311c17,0x850076311c16,0x8a007b321c16,0x7f0071321c15,0x730067321c14,0x66005c321c13]
  | 46 => #[0x600057331c12,0x54004c331d11,0x4e0046341d10,0x3d0037341d0f,0x3a0031351d0e,0x360028351d0d,0x36002a361d0d,0x330026361d0c,0x2e0022361d0b,0x2e0022371d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d03,0x3d1d02,0x3e1d01,0x200020411d01,0x90008b481e0c,0x990093491e0d,0xa3009c4a1e0e,0xaa00a24a1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xc300b84c1e12,0xca00be4c1e13,0xcc00c04d1e13,0xd300c54d1e14,0xdc00cd4e1e15,0xe300d24e1e16,0x10200e84f1e1a,0x10900ed4f1e1b,0xad00a03e1d14,0xa500993e1d13,0x9c00923e1d12,0x94008a3e1d11,0x86007e3d1d10,0x7e00763d1d0f,0x74006e3d1d0e,0x6b00663d1d0d,0x62005d3d1d0c,0x5800543d1d0b,0x4d004a3d1d0a,0x42003f3d1d09,0x3500333d1d08,0x2700253d1d07,0x11000f3d1d06,0x700053d1d05,0x3e1d02,0x450044421c05,0x590057431c07,0x6b0068441b09,0x760072451b0a,0x7d0079451b0b,0x880082461b0c,0x92008b471b0d,0x990091471b0e,0xa2009a481b0f,0xa900a0481b10]
  | 47 => #[0xac00a2491b10,0xb300a8491b11,0xbc00b04a1b12,0xc500b84b1b13,0xce00bf4c1b14,0xde00cb4d1b16,0xe600d04e1a17,0xef00d74f1a18,0xf800dd501a19,0x10000e3511a1a,0x10900e9521a1b,0x11000ed521a1c,0x11200ee531a1c,0x11f00f454191e,0x12100f555191e,0x12800f855191f,0x12900f956191f,0x12600f555181f,0x11f00f255181e,0x11e00f054181e,0x11700ed54181d,0x11500ec53181d,0x10d00e752181c,0xf100d44f1719,0xe900ce4e1718,0xe000c84d1717,0xd900c44d1716,0xd700c24c1716,0xd100bd4c1715,0xce00bb4b1715,0xc800b64b1714,0xc400b24a1614,0xbe00ae4a1613,0xb500a6491612,0xab009f481611,0xa20097471610,0x9b009247160f,0x92008946160e,0x8b008446160d,0x88008045160d,0x81007b45160c,0x6f006a44150a,0x640060431509,0x5d005a431508,0x51004f421507,0x4a0048421506,0x3c003b411505,0x340033411504,0x2d002c411503,0x180018401502,0xd000d401401,0x3f1401,0x3f1402,0x3e1403,0x3e1404,0xb000a3e1405,0x21001f3e1406,0x2e002b3e1307,0x3900363e1308,0x4300403e1309,0x4d00483e130a,0x5600513e130b,0x5f00593e130c,0x6800603e130d]
  | 48 => #[0x7000673e130e,0x78006e3e130f,0x8400783f1210,0x8c007e3f1211,0x9300843f1212,0x980088401212,0x9f008e401213,0xa60093401214,0xb0009a411215,0xb7009f411216,0xc000a6421217,0xbf00a3421117,0xc800a9431118,0xcf00ad431119,0xd100af441119,0xd800b344111a,0xda00b445111a,0xe100b845111b,0xe300b946111b,0xe700b746101c,0xe900b947101c,0xef00bb47101d,0xf100bc48101d,0xf300be49101d,0xfa00c049101e,0xfb00c14a101e,0xfa00bc4b0f1e,0x10100bd4b0f1f,0x10200be4c0f1f,0x10400bf4d0f1f,0x10600bf4e0f1f,0x10300b84e0e1f,0x10400b84f0e1f,0x10600b9500e1f,0x10000b8500e1e,0xfd00b0500d1e,0xf700af500d1d,0xf900b0510d1d,0xf300af510d1c,0xee00ae510d1b,0xec00ae500d1b,0xe300a5500c1a,0xde00a4500c19,0xd800a3500c18,0xd600a24f0c18,0xd100a14f0c17,0xcb00a04f0c16,0xc4009d4e0c15,0xc100974e0b15,0xbc00954e0b14,0xba00944d0b14,0xb400934d0b13,0xad008f4c0b12,0xa7008d4c0b11,0xa5008b4b0b11,0x9f00894b0b10,0x9e00844b0a10,0x9600804a0a0f,0x90007d4a0a0e,0x8d007b490a0e,0x880078490a0d,0x830075490a0c,0x800072480a0c,0x7a006f480a0b]
  | 49 => #[0x77006c470a0b,0x720068470a0a,0x690061460a09,0x5e0058450908,0x590054450907,0x4f004b440906,0x4a0047440905,0x440041430905,0x3f003d430904,0x240023410902,0x3c0803,0x38070a,0x37070b,0x37060c,0x36060d,0x36060e,0x35060e,0x35060f,0x350610,0x340611,0x340512,0x120005340513,0x330513,0x150006330514,0x2c0013330515,0x3b001d330516,0x3a0019330417,0x46001f330418,0x500024330419,0x59002833041a,0x62002c33041b,0x53001f33031b,0x62002434031c,0x69002634031d,0x6f002935031d,0x75002a35031e,0x68001c36021e,0x6d001e37021e,0x72001e37021f,0x77001f38021f,0x7b002039021f,0x5f000f39011f,0x6300103a011f,0x6700103b011f,0x6b00113c011f,0x3d001f,0x3e001e,0x3f001e,0x3f001d,0x40001d,0x20002041001d,0x20002041001c,0x2d002d42001c,0x2d002d42001b,0x37003743001a,0x370037430019,0x400040440019,0x400040440018,0x400040440017,0x480048450017,0x480048450016,0x480048450015,0x400200,0x3e0200]
  | 50 => #[0x3e0201,0x3d0202,0x3d0203,0x3c0204,0x3b0204,0x390307,0x390308,0x380308,0x380309,0x37030a,0x36030b,0x36030c,0x35030c,0x2e0516,0x2e0517,0x2d0517,0x1b00082c0619,0x24000c2b061a,0x2b000f2a061b,0x3b001c2a071b,0x4b00262a071c,0x41001f29071c,0x50002829071d,0x55002b28071e,0x60003528081e,0x7a004a29091f,0x7f004e2a091f,0x8500522b091f,0x8600592c0a1e,0x8b005c2d0a1e,0x87005b2e0a1d,0x8300592f0a1c,0x8800602f0b1c,0x84005e300b1b,0x890062310b1b,0x7f005c310b1a,0x850061320b1a,0x7b005b320b19,0x81005f330b19,0x770059330b18,0x810063340c18,0x7d0061350c17,0x790060360c16,0x700059360c15,0x76005e370c15,0x6d0058370c14,0x73005d380c14,0x6a0056380c13,0x6a0059390d12,0x6700583a0d11,0x5e00503a0d10,0x5c004f3b0d0f,0x5200473b0d0e,0x5000473c0d0d,0x47003f3c0d0c,0x4f00473d0d0c,0x4800413d0e0b,0x3e00393e0e09,0x3400303e0e08,0x2800253e0e07,0x2c002a3f0e06,0x2100203f0e05,0x1300123f0e04,0x3f0f03]
  | 51 => #[0x3f0f02,0x3f0f01,0x3f1003,0x1500143f1004,0x3e1005,0x1d001b3e1006,0x2b00283e1007,0x1700143d1007,0x2800253d1008,0x3500313d1009,0x40003b3d100a,0x3500303c100a,0x41003b3c100b,0x43003d3c110b,0x44003e3b110c,0x4f00483b110d,0x5200493a110e,0x5c00523a110f,0x5f0054391110,0x630056381111,0x6d005f381112,0x68005b371212,0x730064371213,0x770067361214,0x7b0069351215,0x850071351216,0x80006c341216,0x8a0074341217,0x84006f331217,0x890073321218,0x8e0076311219,0x910079311319,0x96007d30131a,0x9c00802f131b,0x97007c2e131b,0xa100842e131c,0x9d00802d131c,0xa700872d131d,0xa300832c131d,0xa200832b141d,0xac008b2b141e,0xa800872a141e,0xae008b29141f,0xaa008728141f,0xad008b28151f,0xa2008328151e,0xa5008728161e,0x9a007e28161d,0x9f008329161d,0x93007a29161c,0x98007e2a161c,0x8d00752a161b,0x9200792b161b,0x8600702b161a,0x7a00662b1619,0x82006e2c1719,0x7600642c1718,0x7c00692d1718,0x6f005f2d1717,0x6900592e1716,0x5b004d2e1715,0x6200542f1715,0x5400472f1714,0x5c004f301714]
  | 52 => #[0x4d0041301713,0x46003b311712,0x410038321811,0x2d0025321810,0x23001c33180f,0x1a001234180e,0x12000c35180c,0xd000937180b,0x8000637180a,0x8000638180a,0x30002381809,0x30002391809,0x391808,0x3a1807,0x3a1806,0x3b1906,0x3c1905,0x3e1902,0x3e1900,0x401900,0xe000e401901,0x260026411902,0x3d003c421904,0x440043421905,0x580056431a07,0x60005d431a08,0x670064431a09,0x6e006a431a0a,0x790075441a0b,0x80007b441a0c,0x880081441a0d,0x8f0088441a0e,0x96008e441a0f,0x9e0094441a10,0xa5009a441a11,0xac00a0441a12,0xad00a2441b12,0xb500a8441b13,0xbc00ae441b14,0xba00ab431b14,0xc100b1431b15,0xc900b7431b16,0xd100bd431b17,0xd600c1421b18,0xde00c7421b19,0xdc00c5411b19,0xe300ca411b1a,0xe900ce401b1b,0xee00d13f1b1c,0xeb00ce3e1b1c,0xf300d43e1b1d,0xf500d63e1c1d,0xf200d43d1c1d,0xfa00da3d1c1e,0xf800d73c1c1e,0xf500d43b1c1e,0xfa00d83a1c1f,0xf700d5391c1f,0xf500d3381c1f,0xf200d0371c1f,0xef00cd361c1f,0xec00cb351c1f,0xe900c8341c1f,0xdf00c1341c1e]
  | 53 => #[0xde00c1331d1e,0xd500ba331d1d,0xd100b7321d1d,0xc800b0321d1c,0xbb00a4311d1b,0xb1009c311d1a,0xa60094311d19,0x9c008b311d18,0x910082311d17,0x860078311d16,0x8b007d321d16,0x800073321d15,0x750069321d14,0x68005e321d13,0x620059331d12,0x1e0016391e07,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x200020411e01,0x270027411e02,0x310030421e02,0x370037421e03,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x6e006b461e08,0x750072461e09,0x7f007b471e0a,0x890085481e0b,0xe800d0421d1a,0xe000cb421d19,0xde00c9411d19,0xd700c3411d18,0xd400c1401d18,0xcc00ba401d17,0xc500b4401d16,0xc100b13f1d16,0xb900aa3f1d15,0xb100a43f1d14,0x4c00493d1c0a,0x41003e3d1c09,0x3500323d1c08,0x2600243d1c07,0xf000e3d1c06,0x100013d1c05,0x3e1c02,0x3e003d421e04,0x530051431e06,0x660063441e08,0x660064441f08,0x83007f461f0b,0x9e0097481f0e,0xa800a0491f0f,0xb100a94a1f10,0xb800af4a1f11,0xc200b74b1f12,0xcb00bf4c1f13]
  | 54 => #[0xd400c64d1f14,0xdd00ce4e1f15,0xe500d34e1f16,0xee00db4f1f17,0xf700e2501f18,0xf800e3511f18,0x10000e9511f19,0x10800ef521f1a,0x11100f6531f1b,0x11a00fc541f1c,0x1230102551f1d,0x12c0107561f1e,0x133010b561f1f,0x11400f5511e1c,0xf900e24e1e19,0xf000db4d1e18,0xc400b7491e13,0xba00af481e12,0x9f0097461e0f,0x82007d441d0c,0x70006c431d0a,0x5c005a421d08,0x470045411d06,0x240024401d03,0x400043f1d03,0x1c001c3f1d04,0x2a00293f1d05,0x5300503f1c09,0x5c00583f1c0a,0x6500613f1c0b,0x6e00693f1c0c,0x7600703f1c0d,0x7f00783f1c0e,0x84007d401c0e,0x8c0084401c0f,0x94008b401c10,0x9c0092401c11,0x9f0095411c11,0xa6009b411c12,0xae00a2411c13,0xb800ab421c14,0xc000b1421c15,0xc200b3431c15,0xca00b9431c16,0xd400c1441c17,0xd300bf441b17,0xdc00c7451b18,0xe400cc451b19,0xe600ce461b19,0xed00d3461b1a,0xef00d5471b1a,0xf700da471b1b,0xf900dc481b1b,0x10000e1481b1c,0x10200e2491b1c,0x10b00e84a1b1d,0x10d00ea4b1b1d,0x11400ee4b1b1e,0x11600f04c1b1e,0x11400ed4c1a1e,0x11600ee4d1a1e,0x12200f6501a1f,0x12300f7511a1f,0x12200f451191f]
  | 55 => #[0x11c00f152191e,0x11500ee52191d,0x10700e652191b,0xff00df52181a,0xfd00de51181a,0xf700da511819,0xf000d6511818,0xe700d0501817,0xe100cb501816,0xd800c54f1815,0xc900b94e1813,0xbf00b14d1712,0xa7009d4b170f,0x750071471609,0x6b0068461608,0x3a1507,0x391509,0x38140b,0x2a002337140d,0x3b003437140e,0x40003836140f,0x4e0045361410,0x530048351411,0x5d0051351312,0x68005b351313,0x730064351314,0x780067341315,0x82006f341316,0x8c0077341317,0x93007c341218,0x980080351218,0xa10086351219,0xa9008d35121a,0xb2009335121b,0xb6009636121b,0xbe009c36121c,0xc700a037111d,0xd300a738111e,0xd600aa39111e,0xe100b03a111f,0xe700b23d101f,0xea00b43e101f,0xea00b03f0f1f,0xed00b2400f1f,0xe600af400f1e,0xe800b1410f1e,0xe300af420f1d,0xe200ab430e1d,0xdc00a8430e1c,0xde00aa440e1c,0xd700a7440e1b,0xd900a9450e1b,0xd300a6450e1a,0xcc00a4450e19,0xcc00a0460d19,0xc6009d460d18,0xbf009b460d17,0xb90098460d16,0xbc009a470d16,0xb50097470d15,0xad008f470c14,0xa7008c470c13,0xa10089470c12,0x9b0086470c11]
  | 56 => #[0x930080460c10,0x8d007c460c0f,0x870079460c0e,0x800072460b0d,0x710067450b0b,0x6b0063450b0a,0x560052440b07,0x3c0903,0x2a000a29041e,0x1600022c021f,0x2900062d021f,0x1400012d021e,0x2e011e,0x2f011e,0x2f011d,0x30011d,0x31011c,0x31001c,0x32001b,0x33001b,0x33001a,0x34001a,0x340019,0x350019,0x350018,0x360018,0x360017,0x370017,0x370016,0x380016,0x380015,0x390015,0x390014,0x3a0013,0x3a0012,0x3b0012,0x3b0011,0x3b0010,0x3c0010,0x3c000f,0x3d000e,0x3d000d,0x3e000c,0x3e000b,0x3e000a,0x3f0009,0x1d000c3f0108,0x1500093f0107,0x14000e400103,0xe000c400102,0x10000f400202,0x90008400201,0x3e0304,0x3c030a,0x3b040b,0x700013a040d,0x1d000d39040f,0x1a000a380410,0x270014370511,0x36001d360513,0x37001d350514,0x39001d340515,0x480028320617,0x4b0029310618]
  | 57 => #[0x4e002a300619,0x51002b2f061a,0x5f00342b071d,0x67003a29081e,0x320023310d13,0x2b001e320d12,0x240019330d11,0x330d10,0x340d0f,0x350d0e,0x350e0e,0x360e0d,0x370e0c,0x3a0e08,0x3b0e06,0x330032411004,0x4e004b421007,0x6f006843110b,0x76006e43110c,0x7c007443110d,0x83007943110e,0x8a007f43110f,0x910084431110,0x920086431210,0x99008b431211,0xa00090431212,0xa70095431213,0xb2009d421215,0xb900a2421216,0xc000a7411317,0xc700ac411318,0xcc00ae401319,0xd300b340131a,0xd000b03f131a,0xd800b53f131b,0xdc00b63e131c,0xdb00b73d141c,0xe000b93c141d,0xe100b93a141e,0xde00b639141e,0xe600bb39141f,0xd900b234151f,0xd800b333161f,0xcc00aa32161e,0xbf00a031161d,0xb6009931161c,0xa0008930171a,0x960081301719,0x6f0061311715,0x710063311815,0x510047321812,0x3a0032331810,0x50004f441a05,0x5b005a451a06,0xee00d74e1b18,0x11300f14e1c1d,0x11900f44d1c1e,0x11a00f4481d1f,0x10f00ec461d1e,0x10400e4441d1d,0xfa00dd431d1c,0xf000d6421d1b,0xe800d1411e1a,0xde00c9401e19]
  | 58 => #[0xd200bf3f1e18,0xca00b93f1e17,0xbf00af3e1e16,0xb600a83e1e15,0xa200963d1e13,0x99008f3d1e12,0x9000873d1e11,0x7900723c1e0f,0x7000693c1e0e,0x6600603c1e0d,0x5b00573c1e0c,0x51004d3c1e0b,0x4500423c1e0a,0x3800353c1e09,0x200013d1e04,0x71006e451f09,0x7c0078461f0a,0x8d0088471f0c,0x970091481f0d,0xe600d54f1f16,0xef00dc501f17,0x10100ea521f19,0x1260101531e1e,0x11d00fb521e1d,0x10b00ef501e1b,0xe700d44c1e17,0xdd00cc4b1e16,0xd400c54a1e15,0xcb00bd491e14,0xb000a6471e11,0xa6009e461e10,0x95008e451e0e,0x83007e441e0c,0x2e002d401d04,0x3600343f1d06,0x40003e3f1d07,0x4900473f1c08,0x73006e401c0c,0x7c0076401c0d,0x97008e411c10,0xa9009e421c12,0xb100a4421c13,0xbb00ad431c14,0xcc00bb441c16,0xd500c1451b17,0xde00c9461b18,0xe800d0471b19,0xf100d7481b1a,0xfa00dd491b1b,0x10400e44a1b1c,0x10e00eb4c1b1d,0x11700f14d1b1e,0x11700ef4e1a1e,0x12500f8521a1f,0x12300f552191f,0x11e00f353191e,0x11000eb53191c,0xf800db521819,0xd200c04f1814,0x3a1508,0x39140a,0x25001f38140c,0x5b0050361411,0x640057361312]
  | 59 => #[0x7d006c351315,0x870074351316,0x91007c351317,0xa5008a361219,0xad009036121a,0xba009a37121b,0xc2009f37121c,0xc600a238121c,0xcb00a338111d,0xce00a539111d,0xd900ac3a111e,0xdc00af3b111e,0xe400b33b111f,0xed00b63f101f,0xf000b840101f,0xef00b3410f1f,0xea00b2420f1e,0xec00b3430f1e,0xe500b1430f1d,0xe700b2440f1d,0xe400ac440e1d,0xe000ab450e1c,0xdb00aa460e1b,0xd500a8460e1a,0xce00a5460e19,0xce00a1470d19,0xc8009f470d18,0xc2009c470d17,0x960083470c10,0x90007f470c0f,0x7a006e460b0c,0x74006b460b0b,0x65005f450b09,0x550050440a07,0x450042430a05,0x2400082a041d,0x3700112a041e,0x4100122c031f,0x36000a2e021f,0x2800062e021e,0x30011e,0x31011d,0x32011c,0x32001c,0x34001b,0x35001a,0x360019,0x370018,0x380017,0x390016,0x3a0014,0x3b0013,0x3c0012,0x3c0011,0x3d000f,0x3e000d,0x3f000a,0x240011400106,0x1f0011400105,0x1a0010400104,0x3e0303,0x3d0306,0x3c0308,0x3c0309]
  | 60 => #[0x3b040a,0x3a040c,0x39040e,0x38040f,0x180008370411,0x270013360512,0x280013350513,0x2a0013340514,0x3e0020310617,0x410022300618,0x4500232f0619,0x4800242e061a,0x5700302d071b,0x5b00322c071c,0x58002e2a071d,0x6200382a081d,0x3d0f04,0x170017401002,0x3a0038411005,0x550052421008,0x5d0058421109,0x9d008e421212,0xa40093421213,0xab0098421214,0xbe00a4411217,0xbe00a5401317,0xc500aa401318,0xc900ab3f1319,0xcd00ad3e131a,0xd400b23e131b,0xd100af3d131b,0xd900b43d131c,0xd800b53c141c,0xdc00b73b141d,0xd900b43a141d,0xdb00b438141e,0xe300b938141f,0xd600af33151f,0xd500b032161f,0xc800a731161e,0xbb009d30161d,0xb2009630161c,0xaa009130171b,0x8c0078301718,0x81006f301717,0x750065301716,0x650058311814,0xae00a54a1b10,0xf600de4e1c19,0xfe00e34e1c1a,0x10500e84e1c1b,0x10c00ec4e1c1c,0x11200ef4d1c1d,0x11700f24c1c1e,0x11f00f74c1c1f,0x11d00f54b1c1f,0x11800f3471d1f,0x11700f1461d1f,0x10d00eb451d1e,0x10b00e9441d1e,0x10200e3431d1d,0xf800dc421d1c,0xee00d4411d1b,0xe400cd401d1a]
  | 61 => #[0xe600cf401e1a,0xdb00c63f1e19,0xcf00bc3e1e18,0xc700b63e1e17,0xbb00ac3d1e16,0xb300a53d1e15,0xaa009d3d1e14,0x9d00923c1e13,0x94008a3c1e12,0x8c00833c1e11,0x82007a3c1e10,0x2800263c1e08,0x270027411f02,0x3e003e421f04,0x530051431f06,0x12f0106541e1f,0x11200f4501e1c,0xf700e04d1e19,0xd300c34a1d15,0xca00bc491d14,0xc300b6491d13,0xc000b4481d13,0xb900ae481d12,0xaf00a5471d11,0xa6009d461d10,0x9e0096461d0f,0x94008d451d0e,0x770073431d0b,0x200013f1c03,0x1c001b3f1c04,0x83007c401b0e,0x8b0083401b0f,0x93008a401b10,0x9b0091401b11,0x9e0093411b11,0xa5009a411b12,0xad00a0411b13,0xb700a9421b14,0xbf00af421b15,0xe400cc461a19,0xec00d1461a1a,0xee00d3471a1a,0xf500d8471a1b,0xf700d9481a1b,0xfe00de481a1c,0x10000e0491a1c,0x10900e64a1a1d,0x10b00e74b1a1d,0x11b00f051191e,0x11900ed51181e,0x11a00ee52181e,0x11400eb52181d,0xfc00db51171a,0xf500d7511719,0xe600ce501717,0xd700c34f1715,0xbe00af4d1612,0x5b0059441507,0x3b1406,0x391309,0x38130b,0x27002037130d,0x3e003536130f,0x3b003236120f]
  | 62 => #[0x4e0043351211,0x5b004e351212,0x660058351213,0x710061351214,0x6b005b341214,0x750064341215,0x870071341117,0x900078341118,0x9e0083351119,0xa7008935111a,0xaf008f35111b,0xb3009236111b,0xb9009436101c,0xc5009b37101d,0xd000a238101e,0xd300a539101e,0xd000a0390f1e,0xde00a83b0f1f,0xe400a83e0e1f,0xe700aa3f0e1f,0xea00ac400e1f,0xe300a9400e1e,0xe500ab410e1e,0xe400a5420d1e,0xdd00a3420d1d,0xdf00a4430d1d,0xd900a2430d1c,0xdb00a4440d1c,0xd400a1440d1b,0xd1009b440c1b,0xd3009c450c1b,0xcd009a450c1a,0xc70098450c19,0xc9009a460c19,0xc30098460c18,0xbd0095460c17,0xb4008d460b16,0xb1008d470b15,0xab008a470b14,0xa50088470b13,0x9f0085470b12,0x9a0082470b11,0x95007c460a11,0x8f0079460a10,0x890076460a0f,0x840073460a0e,0x7e006f460a0d,0x6f0065450a0b,0x6a0061450a0a,0x69005f45090a,0x54004f440907,0x29021e,0x2b011f,0x2c001f,0x2e001e,0x2f001e,0x2f001d,0x30001d,0x30001c,0x1900043a0112,0x2a00093b0112,0x2100063b0111,0x1500033b0110,0x2800093c0110]
  | 63 => #[0x1f00073c010f,0x28000b3d010e,0x1f00083d010d,0x34001a3e020c,0x2d00183e020b,0x2500143e020a,0x2d001b3f0209,0x2600183f0208,0x1e00133f0207,0x180016400303,0x110010400302,0xa0009400301,0x3e0403,0x3e0404,0x3d0406,0x3d0407,0x3c0508,0x3c0509,0x3b050a,0x3b050b,0x3a050c,0x19000d3a050d,0x21001339060e,0x30002039060f,0x20001238060f,0x30001e380610,0x30001d370611,0x32001d360612,0x33001d350613,0x48002f350714,0x3e0026340714,0x4a002f340715,0x410027330715,0x4d0030330716,0x440029320716,0x500031320717,0x47002a310717,0x530032310718,0x530034300818,0x5e003c300819,0x5700362f0819,0x62003d2f081a,0x5b00382e081a,0x5f003a2d081b,0x64003b2c081c,0x5d00362b081c,0x6a00412a091d,0x6f004329091e,0x68003e28091e,0x13000b330f10,0x340f0f,0x390f09,0x3a1008,0x170017401102,0x330032411104,0x3a0039411105,0x50004d421207,0x570053421208,0x5e0059421209,0x70006a43120b,0x77006f43120c,0x7e007543120d,0x84007b43120e,0x8c008243130f]
  | 64 => #[0x930087431310,0x9a008d431311,0x9f0090421312,0xa60095421313,0xad009a421314,0xb2009d411315,0xc200aa411417,0xbf00a8401417,0xc700ad401418,0xcb00af3f1419,0xd200b33f141a,0xcf00b13e141a,0xd600b53e141b,0xd500b63d151b,0xdd00bb3d151c,0xda00b83c151c,0xdf00ba3b151d,0xdb00b83a151d,0xe400bd3a151e,0xe000ba39151e,0xdd00b738151e,0xe000bb38161e,0xdb00b633171f,0xd700b332171f,0xce00ad32171e,0xcb00aa31171e,0xc100a331171d,0xbe00a030171d,0xb4009930171c,0xad009430181b,0xa900902f181b,0x9e00882f181a,0x94007f2f1819,0x980084301819,0x8e007b301818,0x830072301817,0x770068301816,0x730066311915,0x67005b311914,0x5a004f311913,0x530049321912,0x43003b321911,0x3c0034331910,0x21001734190e,0x84007f471b0b,0x9e0097491b0e,0xaf00a64a1c10,0xbf00b34b1c12,0x10e00ef4e1d1c,0x11300f24d1d1d,0x11b00f64d1d1e,0x11900f54c1d1e,0x11100ef461e1e,0x10f00ed451e1e,0x10d00ec441e1e,0x10500e7441e1d,0x10300e5431e1d,0xfa00de421e1c,0xf000d6411e1b,0x1e00163c1e07,0xed00d94f1e17,0xf500e0501e18,0xfe00e7511e19,0x10700ed521e1a]
  | 65 => #[0x11000f3531e1b,0x11100f1501d1c,0x10a00ed501d1b,0xf800e04e1d19,0xf600de4d1d19,0xef00d94d1d18,0xe600d24c1d17,0xdc00cb4b1d16,0x82007c441c0c,0x770072431c0b,0x6f006c431c0a,0x5c0059421c08,0x470045411c06,0x240023401c03,0x1c001b3f1b04,0x52004f3f1b09,0x5b00583f1b0a,0x6400603f1b0b,0x6d00683f1b0c,0x75006f3f1b0d,0x7e00773f1b0e,0xa40099411a12,0xac009f411a13,0xb600a7421a14,0xbe00ae421a15,0xc000b0431a15,0xc800b6431a16,0xd100bd441a17,0xdb00c5451a18,0xe200ca451a19,0xf500d748191b,0xfd00db48191c,0xff00dd49191c,0x10800e34a191d,0x10900e44b191d,0x11200ea4c191e,0x11400eb4d191e,0x12000f051181f,0x11700e951171e,0x11900ea52171e,0x11200e752171d,0x10b00e452171c,0xfa00d851161a,0xf400d5511619,0xe500cb501617,0xd600c14f1615,0xbd00ae4d1512,0x5b0058441407,0x38120b,0x24001d37120d,0x25001e36110e,0x38002f36110f,0x4c0040351111,0x58004b351112,0x640055351113,0x6f005e351114,0x680058341114,0x70005e341015,0x7b0066341016,0x8e0074341018,0x9b007f351019,0xa4008535101a,0xa10081350f1a,0xaa0087350f1b]
  | 66 => #[0xae008a360f1b,0xb6008f360f1c,0xc10097370f1d,0xc90098380e1e,0xcd009a390e1e,0xd700a03a0e1f,0xdd00a03d0d1f,0xe000a13e0d1f,0xe300a33f0d1f,0xe0009c3f0c1f,0xe3009d400c1f,0xdc009c400c1e,0xde009d410c1e,0xe0009e420c1e,0xda009c420c1d,0xdc009d430c1d,0xd20094430b1c,0xd40095440b1c,0xce0093440b1b,0xd00094450b1b,0xca0093450b1a,0xc40091450b19,0xc3008b460a19,0xbd008a460a18,0xb70088460a17,0xb20087460a16,0xae0086470a15,0xa90085470a14,0xa1007c470913,0x9b007a470912,0x960079470911,0x930076460911,0x8d0074460910,0x88007246090f,0x82006f46090e,0x7b006846080d,0x6d005f45080b,0x67005c45080a,0x53004e440807,0x480043430706,0x3c0603,0x29011e,0x29001e,0xa000034011a,0x340119,0x130001350119,0x350118,0x190002360118,0x360117,0x1f0004370117,0xd0000370116,0x240005380116,0x390012380215,0x430017390215,0x3b0014390214,0x3d00163a0213,0x3500133a0212,0x3f00183b0212,0x3800163b0211,0x2f00123b0210,0x4500253c0310,0x3d00223c030f,0x4000253d030e,0x3800213d030d]
  | 67 => #[0x3c00253e030c,0x3400223e030b,0x2c001d3e030a,0x3100243e040a,0x36002a3f0409,0x2e00253f0408,0x26001f3f0407,0x1a0018400403,0x120011400402,0x130012400502,0xa000a400501,0x400500,0x3e0603,0x3e0604,0x3d0606,0x3c0608,0x3c0609,0x1800103c060a,0x3b070a,0x1900113b070b,0x16000d3a070c,0x29001d3a070d,0x28001b39070e,0x36002639070f,0x28001a38070f,0x370026380710,0x3c002c380810,0x3e002c370811,0x40002c360812,0x42002d350813,0x4e0036350814,0x45002e340814,0x510037340815,0x4c0031320816,0x5d0040320917,0x56003a310917,0x610042310918,0x5a003c300918,0x650044300919,0x5e003e2f0919,0x6900452f091a,0x6200402e091a,0x6d00492d0a1b,0x72004c2c0a1c,0x6c00472b0a1c,0x7100492a0a1d,0x76004c290a1e,0x7d0053290b1e,0x1b0012331010,0xf000834100f,0x35100e,0x36100d,0x37100c,0x3a1108,0x180017401202,0x330032411204,0x3b003a411305,0x50004d421307,0x570054421308,0x5e005a421309,0x71006b43130b,0x78007143130c,0x78007243140c,0x7f007843140d]
  | 68 => #[0x86007e43140e,0x8e008343140f,0x950089431410,0x9c008f431411,0xa00092421412,0xa70097421413,0xae009c421414,0xb0009f421514,0xb500a2411515,0xbc00a7411516,0xc300ac411517,0xc100aa401517,0xc800af401518,0xcd00b13f1519,0xd400b63f151a,0xd100b43e151a,0xda00bc3e161b,0xd700b93d161b,0xdf00be3d161c,0xdc00bb3c161c,0xe100be3b161d,0xde00bb3a161d,0xe600c03a161e,0xe300be39161e,0xe200be38171e,0xdd00b933181f,0xda00b732181f,0xd100b032181e,0xcd00ad31181e,0xc400a631181d,0xc000a330181d,0xb6009c30181c,0xaf009730191b,0xab00932f191b,0xa0008b2f191a,0x9600822f1919,0x9a0086301919,0x90007e301918,0x850074301917,0x79006a301916,0x69005d311a14,0x5c0051311a13,0x55004b321a12,0x46003d321a11,0x3e0037331a10,0x28001c341a0e,0x850080471c0b,0x9f0098491c0e,0xff00e54e1d1a,0x10600ea4e1d1b,0x11c00f7481e1f,0x11a00f5471e1f,0x5c00583c1f0c,0x51004e3c1f0b,0x4600423c1f0a,0x3900363c1f09,0x2a00273c1f08,0x23001b3c1f07,0x800063d1f04,0x82007e461e0b,0x9e0097481e0e,0xa7009f491e0f,0xb800ae4a1e11,0xc100b64b1e12]
  | 69 => #[0xc800bb4b1e13,0xeb00d74f1d17,0xf400de501d18,0xfd00e5511d19,0x10600eb521d1a,0x10f00f1531d1b,0x12c0101541c1f,0x12300fc531c1e,0x11a00f6521c1d,0x11100f1511c1c,0x10f00ef501c1c,0x10800eb501c1b,0xf500dc4d1c19,0xed00d74d1c18,0xe400d04c1c17,0xdb00c94b1c16,0xda00c74b1b16,0xd100c04a1b15,0xc800b9491b14,0xc100b3491b13,0xbe00b1481b13,0xb700ab481b12,0xae00a3471b11,0xa4009b461b10,0x9d0095461b0f,0x93008c451b0e,0x81007c441b0c,0x760072431b0b,0x6f006b431b0a,0x5b0059421b08,0x460044411a06,0x230023401a03,0x3f1a03,0x1b001a3f1a04,0x51004e3f1909,0x5a00563f190a,0x63005e3f190b,0x6b00663f190c,0x74006d3f190d,0x7c00753f190e,0x81007a40190e,0x89008140190f,0x910087401910,0x99008e401911,0x9c0091411911,0xa20096411812,0xaa009c411813,0xb400a4421814,0xbb00aa421815,0xcf00b9441817,0xd800c0451818,0xdf00c6451819,0xe100c7461819,0xe900cc46181a,0xe900cb47171a,0xf000d047171b,0xf200d148171b,0xf900d648171c,0xfb00d749171c,0x10400dd4a171d,0x10600de4b171d,0x10d00e24b171e,0x10f00e34c171e,0x10e00e14d161e]
  | 70 => #[0x11a00e750161f,0x11c00e851161f,0x11a00e451151f,0x11300e151151e,0x11500e252151e,0x10e00e052151d,0x10700dd52151c,0x10600d952141c,0xf700d251141a,0xf000ce511419,0xe200c6501417,0xe000c3501317,0xd200ba4f1315,0xbb00aa4d1312,0x590056441107,0x380f0b,0x160010370f0d,0x320029360f0f,0x2e0025360e0f,0x430036350e11,0x500041350e12,0x5b004b350e13,0x660054350e14,0x60004e340e14,0x6a0056340e15,0x840068340d18,0x920072350d19,0x9b0078350d1a,0xa3007d350d1b,0x9f0077350c1b,0xa4007b360c1b,0xab007f360c1c,0xb70086370c1d,0xc2008c380c1e,0xbe0085380b1e,0xc10087390b1e,0xcc008b3a0b1f,0xcf008d3b0b1f,0xd400893e0a1f,0xd7008b3f0a1f,0xda008c400a1f,0xd0008140091e,0xd2008241091e,0xd4008242091e,0xce008242091d,0xd0008243091d,0xc6007743081c,0xc8007744081c,0xc2007744081b,0xc5007745081b,0xbf007745081a,0xba0077450819,0xb8006b460719,0xb2006b460718,0xad006b460717,0xa8006b460716,0xa5006b470715,0xa0006b470714,0x97005e470613,0x93005e470612,0x8e005e470611,0x8b005d460611,0x86005d460610,0x81005d46060f]
  | 71 => #[0x7c005c46060e,0x74005046050d,0x67004f45050b,0x62004e45050a,0x500047440507,0x3c0303,0x30011c,0x34000b31021c,0x34000c32021b,0x3e001033021b,0x34000c33021a,0x3e001034021a,0x34000d340219,0x3f0011350219,0x35000e350218,0x510021360318,0x49001d360317,0x510022370317,0x49001f370316,0x510023380316,0x490020380315,0x510024390315,0x490022390314,0x4a00233a0313,0x4b002b3a0412,0x5300303b0412,0x4b002d3b0411,0x4300293b0410,0x4c002f3c0410,0x45002b3c040f,0x46002e3d040e,0x3e002a3d040d,0x4500343e050c,0x3d002f3e050b,0x35002a3e050a,0x39002f3f0509,0x3100293f0508,0x2900233f0507,0x1c001a400603,0x130013400602,0xb000b400601,0x400600,0x3e0703,0x3e0704,0x3d0706,0x3d0707,0x3c0808,0xc00073c0809,0x3b080a,0x1f00173b080b,0x1d00143a080c,0x2e00223a080d,0x32002739090e,0x3f003139090f,0x34002638090f,0x410031380910,0x430032370911,0x450032360912,0x480034350913,0x580042350a14,0x50003b340a14,0x5b0043340a15,0x54003d330a15,0x5f0045330a16]
  | 72 => #[0x57003f320a16,0x630047320a17,0x5b0041310a17,0x660049310a18,0x600043300a18,0x6b004a300a19,0x69004b2f0b19,0x7400532f0b1a,0x6e004e2e0b1a,0x7300502d0b1b,0x7800532c0b1c,0x72004e2b0b1c,0x7d00572a0c1d,0x82005a290c1e,0x210018331110,0x17001034110f,0x36110d,0x3a1208,0x180017401302,0x340033411304,0x3c003a411405,0x51004e421407,0x580055421408,0x5f005b421409,0x71006c43140b,0x87007f43150e,0x8f008543150f,0x96008b431510,0x9d0090431511,0xa10093421512,0xa90099421513,0xc500af411617,0xc300ad401617,0xca00b2401618,0xce00b43f1619,0xd600b93f161a,0xd300b63e161a,0xe100c13d171c,0xde00be3c171c,0xe300c13b171d,0xe000be3a171d,0xe800c33a171e,0xe500c139171e,0xcf00b031191e,0xc600a931191d,0xc200a630191d,0xb9009f30191c,0x870077301a17,0x7b006d301a16,0x750068311a15,0x2b001f351b0d,0x3e003d421d04,0x520051431d06,0x650063441d08,0x82007d461d0b,0x9d0096481d0e,0xa6009e491d0f,0xb700ad4a1d11,0xc000b54b1d12,0x10500e9521c1a,0x10d00ef531c1b,0x12a00fe541b1f,0x12100f9531b1e,0x11800f4521b1d]
  | 73 => #[0x11000ee511b1c,0x10e00ed501b1c,0x10700e8501b1b,0xfe00e24f1b1a,0xf500dc4e1b19,0xf200d84d1a19,0xeb00d34d1a18,0xe200cd4c1a17,0xd900c64b1a16,0xd000bf4a1a15,0xc700b7491a14,0xc000b2491a13,0xbd00af481a13,0xb600aa481a12,0xad00a2471a11,0xa30099461a10,0x9c0093461a0f,0x91008a45190e,0x80007a44190c,0x75007043190b,0x6e006a43190a,0x5a0058421908,0x450044411906,0x230023401903,0x3f1803,0x1a00193f1804,0x50004d3f1809,0x50004c3f1709,0x5800543f170a,0x61005c3f170b,0x6a00643f170c,0x72006b3f170d,0x7a00723f170e,0x7f007840170e,0x87007e40170f,0x8f0085401710,0x97008b401711,0x99008e411711,0xa10094411712,0xa70098411613,0xb100a1421614,0xb900a6421615,0xcc00b5441617,0xd500bc451618,0xdc00c0451619,0xde00c2461619,0xe500c746161a,0xe600c647151a,0xed00ca47151b,0xef00cb48151b,0xf600cf48151c,0xf700d149151c,0x10000d64a151d,0x10200d74b151d,0x10900da4b151e,0x10b00db4c151e,0x10900d74c141e,0x10a00d84d141e,0x11400dd4f141f,0x11600de50141f,0x11500da51131f,0x10f00d851131e,0x11000d952131e,0x10a00d752131d]
  | 74 => #[0x10800d252121d,0x10100d052121c,0xf300ca51121a,0xed00c7511219,0xdd00bc501117,0xcf00b44f1115,0xb700a34d1012,0x580055440f07,0x3b0d06,0x3a0d07,0x390d09,0x380c0a,0x380c0b,0x370c0d,0x25001b360c0f,0x3b002d350c11,0x450034350b12,0x51003e350b13,0x5c0047350b14,0x540040340b14,0x600049340b15,0x6a0050340b16,0x790058340a18,0x870062350a19,0x8f0066350a1a,0x97006b350a1b,0x9b006e360a1b,0x9e006a36091c,0xaa007037091d,0xb5007538091e,0xaf006b38081e,0xb3006d39081e,0xbd00703a081f,0xc000723b081f,0xc4006a3e071f,0xc7006a3f071f,0xcb006b40071f,0xbf005e40061e,0xc1005e41061e,0xc3005e42061e,0xbe005e42061d,0xc0005e43061d,0xb4005043051c,0xb6005044051c,0xb2005044051b,0xb4005045051b,0xaf005045051a,0xab0050450519,0xa6004f460419,0xa2004f460418,0x9d004f460417,0x99004f460416,0x970055470415,0x8d0055470314,0x890055470313,0x850055470312,0x810055470311,0x7e004f460311,0x7a004f460310,0x76004f46030f,0x72004f46030e,0x69004f46020d,0x5e004845020b,0x5a004845020a]
  | 75 => #[0x4b0040440207,0x3c0003,0x3f00122d031e,0x5b00242e041e,0x6100282f041e,0x5800242f041d,0x5f002830041d,0x56002430041c,0x5d002831041c,0x69003431051c,0x66003432051b,0x6d003833051b,0x64003433051a,0x6a003834051a,0x620034340519,0x680038350519,0x600034350518,0x6e0043360618,0x66003f360617,0x6c0043370617,0x64003f370616,0x6a0043380616,0x62003f380615,0x690044390615,0x610040390614,0x6500483a0713,0x5c00433a0712,0x6300493b0712,0x5b00443b0711,0x53003f3b0710,0x5b00453c0710,0x5300403c070f,0x5200413d070e,0x4a003c3d070d,0x4e00423e080c,0x46003c3e080b,0x3d00353e080a,0x4000383f0809,0x3700323f0808,0x2f002a3f0807,0x1e001d400903,0x150014400902,0xc000b400901,0x400900,0x3e0a03,0x3e0a04,0x3d0a06,0x3d0a07,0x3c0b08,0x1b00163c0b09,0x1800133b0b0a,0x2b00243b0b0b,0x2b00233a0b0c,0x39002f3a0b0d,0x3d0033390c0e,0x49003d390c0f,0x3f0034380c0f,0x4b003e380c10,0x4e003f370c11,0x510041360c12,0x550043350c13,0x60004c350c14,0x590045340c14,0x670052340d15]
  | 76 => #[0x60004c330d15,0x65004f320d16,0x6f0057320d17,0x690051310d17,0x740059310d18,0x6e0054300d18,0x79005c300d19,0x7300572f0d19,0x7d005e2f0d1a,0x7c005f2e0e1a,0x8100622d0e1b,0x8600652c0e1c,0x8100602b0e1c,0x8c00682b0e1d,0x8700632a0e1d,0x8b00692a0f1d,0x91006c290f1e,0x8c0068280f1e,0x2a0021331310,0x26001f34140f,0x3a1408,0x180018401602,0x350034411604,0x3c003b411605,0x52004f421607,0x590056421608,0x60005d421609,0x73006e43160b,0x7a007443160c,0x7b007543170c,0x82007b43170d,0x89008143170e,0x91008743170f,0x98008d431710,0x9f0093431711,0xa40097421712,0xab009d421713,0xb300a2421714,0xb700a6411715,0xc800b3411817,0xc600b1401817,0xcd00b7401818,0xd200b93f1819,0xda00bf3f181a,0xd600bc3e181a,0xde00c13e181b,0xdb00be3d181b,0xe300c43d181c,0xe000c13c181c,0xe200c43c191c,0xe700c73b191d,0xe400c43a191d,0xec00ca3a191e,0xe900c739191e,0xe600c438191e,0xe900c536191f,0xe500c235191f,0xe100c0331a1f,0xde00bd321a1f,0xd500b6321a1e,0xd200b3311a1e,0xc800ac311a1d,0xc500a9301a1d,0xbb00a1301a1c]
  | 77 => #[0xbd00a4301b1c,0xb3009c301b1b,0xaf00982f1b1b,0xa500902f1b1a,0x9a00872f1b19,0x9e008b301b19,0x940082301b18,0x890079301b17,0x7d006f301b16,0x77006a311b15,0x6b005f311b14,0x5e0053311b13,0x57004e321b12,0x48003f321b11,0x43003b331c10,0x340026341c0e,0x850081471d0b,0xa00099491d0e,0xb000a74a1d10,0x10f00f14e1e1c,0x11500f44d1e1d,0x11c00f94d1e1e,0x11b00f84c1e1e,0x81007d461c0b,0x9c0095481c0e,0xa6009e491c0f,0xb600ab4a1c11,0xea00d64f1c17,0xf300dc501c18,0xfc00e3511c19,0x10300e7521b1a,0x10c00ed531b1b,0x12800fb541a1f,0x12000f6531a1e,0x11700f1521a1d,0x10b00e750191c,0xfb00dd4f191a,0xf200d74e1919,0xf100d64d1919,0xea00d14d1918,0xe100cb4c1917,0xd800c44b1916,0xcf00bd4a1915,0xce00bb4a1815,0xc400b4491814,0xbe00af491813,0xbb00ac481813,0xb400a7481812,0xab009f471811,0xa10097461810,0x9a009146180f,0x90008845180e,0x74006f43180b,0x6c006843170a,0x590057421708,0x450043411706,0x230022401703,0x3f1603,0x1900183f1604,0x4f004b3f1609,0x4e004b3f1509,0x5700523f150a,0x5f005a3f150b,0x6800623f150c]
  | 78 => #[0x7000693f150d,0x7800703f150e,0x7d007540150e,0x85007b40150f,0x8d0082401510,0x940088401511,0x97008b411511,0x9d008f411412,0xa50095411413,0xb600a2421415,0xc900b0441417,0xd200b6451418,0xd700b8451319,0xd900b9461319,0xe000bd46131a,0xe200bf47131a,0xe900c347131b,0xeb00c448131b,0xf200c848131c,0xf300c949131c,0xfa00cc49131d,0xfc00ce4a131d,0xfc00ca4b121d,0x10400ce4c121e,0x10600cf4d121e,0x10e00d24e121f,0x11000d34f121f,0x11000cf51111f,0x10a00cd51111e,0x10700c751101e,0x10900c852101e,0x10300c752101d,0xfd00c552101c,0xfb00bf520f1c,0xed00bb510f1a,0xe700b9510f19,0xd900b4500f17,0xd700af500e17,0xca00a94f0e15,0xb4009d4d0e12,0xab00954c0d11,0x560053440c07,0x3b0a06,0x3a0a07,0x390a09,0x380a0b,0x37090d,0x8000236090f,0x2a001c350911,0x340022350812,0x690043340718,0x77004c350719,0x7f004f35071a,0x87005335071b,0x8c005636071b,0x8c004f36061c,0x97005337061d,0xa2005638061e,0x9a004a38051e,0x9e004b39051e,0xa7004d3a051f,0xab004e3b051f,0xa800413d041f,0xac00413e041f]
  | 79 => #[0xaf00413f041f,0xa300323f031f,0xa6003240031f,0xa2003240031e,0xa5003241031e,0xa7003242031e,0xa3003242031d,0xa5003743031d,0x92003743021c,0x95004044021c,0x92004044021b,0x94004845021b,0x91004845021a,0x8e0048450219,0x79004f460119,0x78004f460118,0x76004f460117,0x74004f460116,0x750055470115,0x550055470014,0x550055470013,0x550055470012,0x550055470011,0x4f004f460011,0x4f004f460010,0x4f004f46000f,0x4f004f46000e,0x4f004f46000d,0x48004845000b,0x48004845000a,0x400040440007,0x41001929051e,0x5700252a051f,0x7100392c061f,0x7c00462e071e,0x81004a2f071e,0x7800462f071d,0x7e004930071d,0x75004530071c,0x7a004931071c,0x81005231081c,0x7e005132081b,0x83005533081b,0x7b005033081a,0x80005434081a,0x770050340819,0x7d0054350819,0x74004f350818,0x7f005a360918,0x760055360917,0x7c005a370917,0x740055370916,0x790059380916,0x710054380915,0x770059390915,0x6f0054390914,0x7000593a0a13,0x6700533a0a12,0x6e00593b0a12,0x6600533b0a11,0x5d004d3b0a10,0x6400533c0a10,0x5c004d3c0a0f,0x5b004d3d0a0e]
  | 80 => #[0x5200473d0a0d,0x54004a3e0b0c,0x4c00443e0b0b,0x43003c3e0b0a,0x44003e3f0b09,0x3c00373f0b08,0x33002f3f0b07,0x1f001e400c03,0x160016400c02,0xc000c400c01,0x400c00,0x3e0d03,0x3e0d04,0x3d0d06,0x3c0d08,0x23001f3c0e09,0x22001d3b0e0a,0x32002c3b0e0b,0x33002c3a0e0c,0x4000383a0e0d,0x430039390e0e,0x4e0043390e0f,0x45003b380e0f,0x510045380e10,0x530048380f10,0x57004a370f11,0x5b004c360f12,0x5e004f350f13,0x690058350f14,0x630051340f14,0x6d005a340f15,0x670054330f15,0x72005d330f16,0x6c0057320f16,0x7a0063321017,0x74005e311017,0x7e0066311018,0x790061301018,0x83006a301019,0x7e00652f1019,0x89006d2f101a,0x8300682e101a,0x8e00702e101b,0x89006b2d101b,0x8c00702d111b,0x9200732c111c,0x8d006f2b111c,0x9300732a111d,0x99007629111e,0x9d007b29121e,0x98007728121e,0x34002c331610,0x2d002634160f,0x25001f35160e,0x1d001836160d,0x15001037160c,0x3a1608,0x190018401802,0x350034411804,0x3d003c411805,0x520050421807,0x5a0057421808,0x61005e421809,0x7c007643180c]
  | 81 => #[0x83007c43180d,0x8b008343190e,0x92008a43190f,0x9a0090431910,0xa10096431911,0xa6009a421912,0xad00a0421913,0xb500a6421914,0xba00aa411915,0xc200af411916,0xc900b5411917,0xc700b3401917,0xcf00b9401918,0xd000bb401a18,0xd500be3f1a19,0xdd00c33f1a1a,0xda00c13e1a1a,0xe200c63e1a1b,0xdf00c43d1a1b,0xe700c93d1a1c,0xe400c63c1a1c,0xe900c93b1a1d,0xe600c73a1a1d,0xee00cd3a1a1e,0xeb00ca391a1e,0xed00cd391b1e,0xea00ca381b1e,0xe300c2331b1f,0xe000c0321b1f,0xd700b9321b1e,0xd400b6311b1e,0xcc00b1311c1d,0xc900ae301c1d,0xbf00a6301c1c,0xb5009e301c1b,0xb1009b2f1c1b,0xa700922f1c1a,0x9c00892f1c19,0xa0008e301c19,0x960085301c18,0x8b007b301c17,0x7f0071301c16,0x79006c311c15,0x6d0061311c14,0x600055311c13,0x590050321c12,0x4c0044321d11,0x45003d331d10,0x3a002b341d0e,0xa00099491e0e,0xb100a84a1e10,0xd100c34c1e14,0x10000e74e1e1a,0x10800ec4e1e1b,0xa9009c3d1d14,0x9c00913c1d13,0x9300893c1d12,0x8a00813c1d11,0x8100793c1d10,0x7800713c1d0f,0x6f00683c1d0e,0x65005f3c1d0d,0x5b00563c1d0c,0x50004c3c1d0b]
  | 82 => #[0x4400413c1d0a,0x3700343c1d09,0x2700253c1d08,0x1800123c1d07,0x3d1d04,0x270026411c02,0x3e003d421c04,0x520050431c06,0x650062441c08,0x640062441b08,0x81007c461b0b,0x9b0094481b0e,0xa5009d491b0f,0xb500aa4a1b11,0xbe00b24b1b12,0xe900d44f1b17,0xe800d24f1a17,0xf100d8501a18,0xf900df511a19,0x10200e5521a1a,0x10b00ea531a1b,0x12400f354181f,0x11c00ef53181e,0x10900e450181c,0xf800d84f171a,0xf000d34e1719,0xee00d14d1719,0xe700cd4d1718,0xde00c64c1717,0xd500c04b1716,0xcc00b94a1715,0xc600b44a1714,0xc200b0491614,0xbb00ab491613,0xb900a9481613,0xb200a4481612,0xa9009c471611,0x9f0094461610,0x99008f46160f,0x8f008645160e,0x6b006643150a,0x580055421508,0x440042411506,0x220022401503,0x3f1403,0x1800173f1404,0x4d00493f1309,0x5500503f130a,0x5e00583f130b,0x66005f3f130c,0x6e00663f130d,0x76006d3f130e,0x7b007240130e,0x83007840130f,0x89007d401210,0x900083401211,0x930085411211,0x9a008b411212,0xa20090411213,0xc500aa441217,0xc300a7441117,0xcc00ad451118,0xd300b1451119,0xd500b2461119]
  | 83 => #[0xdc00b646111a,0xde00b747111a,0xe500bb47111b,0xe600bc48111b,0xeb00ba48101c,0xed00bb49101c,0xf500bf4a101d,0xf700c04b101d,0xfd00c24b101e,0xff00c34c101e,0xfe00bd4d0f1e,0x10700c04f0f1f,0x10900c1500f1f,0x10800b9510e1f,0x10200b9510e1e,0x10400b9520e1e,0x10100b1520d1e,0xfb00b0520d1d,0xf500b0520d1c,0xe500a5510c1a,0xe000a5510c19,0xd300a2500c17,0xc6009f4f0c15,0xaf00914d0b12,0x3b0706,0x3a0707,0x390709,0x38070b,0x37060d,0x36060f,0x350611,0x100004350512,0x44001f340417,0x4e0024340418,0x5f002d350419,0x66003035041a,0x6e003235041b,0x61002535031b,0x67002836031b,0x6e002936031c,0x79002c37031d,0x84002e38031e,0x72001f38021e,0x77002039021e,0x8000213a021f,0x8400213b021f,0x6f00113d011f,0x7200113e011f,0x7500113f011f,0x3f001f,0x40001f,0x40001e,0x20002041001e,0x2d002d42001e,0x2d002d42001d,0x37003743001d,0x37003743001c,0x40004044001c,0x40004044001b,0x48004845001b,0x48004845001a,0x480048450019,0x4f004f460019,0x4f004f460018]
  | 84 => #[0x4f004f460017,0x4f004f460016,0x550055470015,0x3c0203,0x5d003029071e,0x7800452a081f,0x8a00562c091f,0x9000602e0a1e,0x9500642f0a1e,0x8c005f2f0a1d,0x910062300a1d,0x88005d300a1c,0x8d0061310a1c,0x920068310b1c,0x8e0066320b1b,0x92006a330b1b,0x8a0065330b1a,0x8e0069340b1a,0x860064340b19,0x8b0068350b19,0x820062350b18,0x8b006c360c18,0x820066360c17,0x87006a370c17,0x7f0065370c16,0x840069380c16,0x7c0063380c15,0x810068390c15,0x790062390c14,0x7600613a0c13,0x70005e3a0d12,0x7600643b0d12,0x6d005d3b0d11,0x6500573b0d10,0x6b005d3c0d10,0x6200563c0d0f,0x6100563d0d0e,0x58004f3d0d0d,0x57004f3e0d0c,0x5000493e0e0b,0x4700423e0e0a,0x4800433f0e09,0x3f003b3f0e08,0x3600333f0e07,0x20001f400f03,0x170016400f02,0xd000c400f01,0x3e1003,0x3e1004,0x3d1006,0x12000f3c1008,0x2700233c1009,0x2700233b100a,0x3600303b100b,0x3800323b110b,0x3a00333a110c,0x46003f3a110d,0x49004139110e,0x55004b39110f,0x4c004338110f,0x58004d381110,0x5c004f371111,0x600052361112,0x620055361212]
  | 85 => #[0x750062321216,0x7f006b321217,0x7a0065311217,0x84006e311218,0x7f0069301218,0x8a0071301219,0x8700702f1319,0x9200782f131a,0x8d00742e131a,0x9300782d131b,0x99007b2c131c,0x9400772b131c,0x9e007f2b131d,0x9a007b2a131d,0x9d007f2a141d,0xa3008329141e,0x9f007f28141e,0x1c001737180c,0x3a1808,0x3b1806,0x530051421a07,0x5b0058421a08,0x63005f421a09,0x760071431a0b,0x7d0077431a0c,0x84007e431a0d,0x8c0085431a0e,0x93008b431a0f,0x9b0091431a10,0xa20098431a11,0xa7009b421a12,0xa8009d421b12,0xb000a3421b13,0xcc00b9411b17,0xca00b7401b17,0xd200bd401b18,0xd600c03f1b19,0xde00c63f1b1a,0xdb00c33e1b1a,0xe300c93e1b1b,0xe000c63d1b1b,0xe800cc3d1b1c,0xe500c93c1b1c,0xeb00cc3b1b1d,0xec00cf3b1c1d,0xe900cc3a1c1d,0xf200d23a1c1e,0xef00cf391c1e,0xec00cd381c1e,0xe500c5331c1f,0xe200c2321c1f,0xd900bc321c1e,0xd600b9311c1e,0xd800bb311d1e,0xce00b4311d1d,0xcb00b1301d1d,0xc100a9301d1c,0xb700a1301d1b,0xb3009d2f1d1b,0xa800952f1d1a,0x9e008c2f1d19,0xa20090301d19,0x980087301d18,0x8d007d301d17]
  | 86 => #[0x810073301d16,0x7b006e311d15,0x6f0063311d14,0x610057311d13,0x5b0052321d12,0x860081471e0b,0xdc00c7401d19,0xd900c43f1d19,0xd100be3f1d18,0xce00ba3e1d18,0xc600b43e1d17,0xbd00ad3e1d16,0xba00aa3d1d16,0xb100a33d1d15,0x4300403c1c0a,0x3600333c1c09,0x2600243c1c08,0x12000d3c1c07,0x3d1c04]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 5523 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5504 : ∀ i : Fin 19, validPacked (5504+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5523) : validPacked i := by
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
  have hh := validCert_5504 ⟨i-5504,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨146,36,464,16⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050005000400030002000200010000,0x1b001a00190019001800170016001500140013001200110010000f000e000d,0x2400240024002300230022002200220021002100200020001f001e001d001c,0x2b002b002b002b002a002a0029002900290028002700270026002500250025,0x2d002d002d002d002e002e002e002e002e002e002e002e002d002c002c002c,0x3300330033003300320032003200310030003000300030002f002f002d002d,0x3c003b003a0039003800380037003700360036003600350035003500340034,0x4800470046004500440043004300420041004100400040003f003f003e003d,0x5300520052005100500050004f004e004e004d004c004c004b004a004a0049,0x5d005c005c005b005a005a0059005800580057005600560055005500540054,0x67006600660065006500640063006300620062006100600060005f005e005e,0x7100710070006f006f006e006e006d006c006c006b006b006a006a00690068,0x7d007c007b007a007900790079007800770077007600750074007400730072,0x8300820082008200820081008100810081008000800080007f007f007e007d,0x88008800870087008700860085008500850085008500850084008300830083,0x900090008f008f008e008d008c008c008c008b008b008a0089008900880088,0x9d009c009b009a009900990098009700960096009500940093009200910091,0xaa00aa00a900a800a700a600a500a500a400a300a300a200a100a0009f009e,0xb600b600b500b500b400b300b200b200b100b000af00ae00ad00ad00ac00ab,0xc500c400c300c300c200c100c000bf00be00bd00bc00bb00ba00b900b800b7,0xce00cd00cd00cc00cc00cb00cb00ca00ca00c900c900c800c700c600c600c5,0xd400d300d300d200d200d100d100d100d100d000d000d000cf00cf00ce00ce,0xdb00da00da00d900d900d900d800d800d800d700d700d600d500d500d500d4,0xe300e200e200e100e000e000df00df00df00de00de00dd00dd00dc00db00db,0xec00ec00eb00eb00ea00e900e800e800e800e700e700e700e600e500e500e4,0xf500f500f400f400f300f300f200f200f100f000f000ef00ef00ee00ee00ed,0x1020101010000ff00fe00fd00fc00fb00fa00fa00f900f900f800f700f700f6,0x1110110010f010e010d010d010c010b010a0109010801070106010501040103,0x120011f011e011d011c011b011a011901180118011701160115011401130112,0x12d012c012b012a012a01290129012801270126012501240124012301220121,0x1360136013601350134013301320132013201310131013101300130012f012e,0x139013901390138013801380138013801380137013701370137013701370136,0x140013f013e013e013e013d013d013c013b013b013b013b013b013a013a0139,0x14b014a01490148014701470146014501440144014301420142014101410140,0x15501550154015301530152015201510150014f014e014d014d014c014c014b,0x1600160015f015e015e015d015c015c015b015a015901580158015701560156,0x169016801650166016601670167016701670166016501640163016201620161,0x17601750175017401730173017201710170016f016e016d016c016c016b016a,0x18201810180017f017f017e017e017d017c017b017a01790178017801770177,0x18b018a018a0189018801870187018601860186018501850184018401830183,0x192019101900190019001900190018f018f018f018e018e018d018c018c018c,0x194019401940194019401930193019201920192019201920192019201920192,0x19d019c019b019b019a01990199019801980197019701960196019601950194,0x1a801a701a701a601a601a501a401a301a201a101a101a001a0019f019e019d,0x1b601b501b401b301b201b101b001af01ae01ad01ac01ab01aa01aa01a901a8,0x1c501c401c301c201c101c101c001bf01be01bd01bc01bb01ba01b901b801b7,0x1cf01cf01ce01ce01cd01cc01cc01cb01ca01ca01c901c801c801c701c601c6,0x1da01da01d901d801d701d701d601d601d501d501d401d301d201d101d101d0,0x1e401e301e201e201e201e101e101e001e001df01de01de01dd01dc01db01db,0x1ed01ec01ec01eb01ea01ea01ea01e901e901e801e701e701e601e601e501e4,0x1f401f401f301f201f201f101f001f001f001ef01ef01ef01ee01ee01ee01ed,0x1fa01fa01f901f901f901f801f801f801f701f701f701f601f601f501f501f4,0x2040203020202020201020001ff01fe01fd01fd01fd01fc01fc01fb01fb01fb,0x20f020f020e020d020c020b020a020902080208020702060206020502050204,0x21c021c021b021a021902190218021702160215021402140213021202110210,0x229022802280227022602250224022302230222022102210220021f021e021d,0x2340234023302320231023102300230022f022e022e022d022c022c022b022a,0x23d023d023c023c023c023b023b023b023a0239023802380237023702360235,0x2420242024102410241024002400240023f023f023f023f023e023e023e023e,0x248024802470247024702460246024602460245024502450244024402440243,0x25102510250024f024f024e024d024c024c024c024b024b024b024a024a0249,0x25d025c025b025b025a02590258025802570256025602550254025302530252,0x26702660265026502640264026302620262026102610260025f025f025e025e,0x2710270026f026e026d026d026c026b026b026a0269026902680267]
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

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨146,36,480,16⟩
def refs1 : Array ℕ := #[0xc000b000a000a027a02790279027802770277027602750274027402730272,0x1b001a00190019001800170016001500140013001200110010000f000e000d,0x2400240024002300230022002200220021002100200020001f001e001d001c,0x2f002f002f002f003000300031003100310032027b027b0033002500250025,0x2d002d002d002d002e002e002e002e002e002e002e002e002d002d002d002d,0x3300330033003300320032003200310030003000300030002f002f002d002d,0x27c003b003a0039003800380037003700360036003600350035003500340034,0x4800480286028502840283028302820281028102800280027f027f027e027d,0x28700520052005100500050004f004e004e004d004c004c004b004a004a0049,0x5d02900290028f028e028e028d028c028c028b028a028a0289028902880288,0x295029402940293029302920291006300620062006100600060005f005e005e,0x29b00710070006f006f006e006e006e029a029a029902990298029802970296,0x7d007d02a502a402a302a302a302a202a102a102a0029f029e029e029d029c,0x2aa02a902a902a902a902a802a802a802a802a702a702a702a6007f007e007d,0x2ae02ae02ad02ad02ad02ac02ab02ab02ab02ab02ab0085008402aa02aa02aa,0x2b602b602b502b502b402b302b202b202b202b102b102b002af02af02ae02ae,0x2c202c102c002bf02be02be02bd02bc02bb02bb02ba009502b902b802b702b7,0x2cf02cf02ce02cd02cc02cb02ca02ca02c902c802c802c702c602c502c402c3,0x2db02db02da02da02d902d802d702d702d602d502d402d402d302d202d102d0,0x2ea02e902e802e702e602e502e402e302e202e102e002df02de02de02dd02dc,0x2f302f202f202f102f102f002f002ef02ef02ee02ee02ed02ec02eb02eb02ea,0x2f902f802f802f702f702f602f602f602f602f502f502f502f402f402f302f3,0x3010300030002ff02ff02ff02fe02fe02fe02fd02fd02fc02fb02fa02fa02f9,0x308030803080307030603050304030403040303030303020302030203010301,0x3120312031103110310030f030e030e030e030d030d030c030b030a030a0309,0x31c031c031b031b031a03190318031803170316031603150315031403140313,0x32903280327032603250325032403230322032103200320031f031e031e031d,0x337033603350334033303330332033103300330032f032e032d032c032b032a,0x346034503440343034203410340033f033e033d033c033b033a033903380338,0x3530352035103500350034f034f034e034d034c034b034a034a034903480347,0x35a035a035a0359035803580357035703570356035603560355035503540354,0x35e035e035e035d035d035c035c035c035c035b035b035b035b035b035b035a,0x3650364036303630363036203620361036003600360035f035f035e035e035e,0x14b014a01490148014701470146014501440144014301430143036603660365,0x36903690368036703670152015201510150014f014e014d014d014c014c014b,0x3750374037303720372037103700370036f036e036d036c036c036b036a036a,0x37d037d037c037b037b037a037a037903790378037703770169016a016a0376,0x38a0389038903880387038703860385038403830382038103800380037f037e,0x3950394039303920392039103910390038f038e038d038d038c038c038b038b,0x39f039e039e039d039c039b039b039a039a039a039903990398039703960396,0x193019303a403a403a403a403a403a303a303a303a203a203a103a003a003a0,0x3a703a603a603a603a603a503a503a503a503a503a501930193019301930193,0x3b003af03ae03ae03ad03ac03ac03ab03ab03aa03aa03a903a903a903a803a7,0x3bb03ba03ba03b903b903b803b703b603b503b403b403b303b303b203b103b0,0x3c803c703c603c503c403c303c203c103c003bf03be03be03bd03bd03bc03bb,0x3d603d503d403d403d303d303d203d103d003cf03ce03cd03cc03cb03ca03c9,0x3e003e003df03df03de03dd03dd03dc03db03db03da03d903d903d803d703d7,0x3eb03ea03e903e803e703e703e603e603e503e503e403e403e303e203e203e1,0x3f503f503f403f303f303f203f203f103f103f003ef03ef03ee03ed03ec03ec,0x3fe03fd03fd03fd03fc03fb03fb03fa03fa03f903f803f803f703f703f603f5,0x404040404030402040201f204010401040104000400040003ff03ff03ff03fe,0x40a040a04090409040904080408040804070407040704060406040504050404,0x41304120411041104100201040f040e040d040d040d040c040c040b040b040b,0x41c041c041b020d020c041a0419041804170417041604150415041404140413,0x21c021c021b021b042604260425042404230422042104210420041f041e041d,0x432043104310430042f042e042d042c042c042b042a042a042904280427021d,0x43804380437043604350435043404340433022e022e022d022c022c022b022b,0x23d023d023c023c023c023b023b023b023a023a043c043c043b043b043a0439,0x4410441044004400440043f043f043f043e043e043e043e043d043d043d023e,0x248024802470247024702460246024602460245024502450244024402440244,0x449044904480447044704460445044404440444044304430443044204420249,0x25d025c025b025b025a0259025802580257025602560255025402530253044a,0x26702660265026502640264026302620262026102610260025f025f025e025e,0x2720272044b0270026f026e026d026d026c026b026b026a0269026902680267]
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

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨146,36,496,16⟩
def refs2 : Array ℕ := #[0xc000b000a000a027a02790279027802770277027602750274027402730272,0x1b001a00190019001800170016001500140013001200110010000f000e000d,0x45004500450044f044f044e044e044e044d044d00390039044c001e001d001c,0x2f002f002f002f003000300031003100310032027b027b0033045104510451,0x2d002d002d002d002e002e002e002e002e002e002e002e002d002d002d002d,0x45200330033003300320032003200310030003000300030002f002f002d002d,0x27c045a04590458045704570456045604550455045504540454045404530453,0x45b00480286028502840283028302820281028102800280027f027f027e027d,0x287046504650464046304630462046104610460045f045f045e045d045d045c,0x46a046904690468046704670466028c028c028b028a028a0289028902880288,0x4700294029402930293029202910291046f046f046e046d046d046c046b046b,0x29b029b04780477047704760476047604750475047404740473047304720471,0x48104810480047f047e047e047e047d047c047c047b047a0479029e029d029c,0x486048504850485048504840484048404840483048302a702a602a604820481,0x48b048b048a048a048a04890488048804880488048802ab0487048604860486,0x49304930492049204910490048f048f048f048e048e048d048c048c048b048b,0x49f049e049d049c049b049b049a049904980498049702ba0496049504940494,0x4ac04ac04ab04aa04a904a804a704a704a604a504a504a404a304a204a104a0,0x4b804b804b704b604b504b404b304b304b204b104b004b004af04af04ae04ad,0x4c604c504c404c404c304c204c104c004bf04be04bd04bc04bb04bb04ba04b9,0x4cf04ce04ce04cd04cd04cc04cc04cb04cb04ca04ca04c904c804c704c704c6,0x4d604d504d504d404d404d304d304d304d304d204d204d204d104d004cf04cf,0x4de04dd04dd04dc04dc04db04da04da04da04d904d904d804d704d704d704d6,0x4e404e404e404e304e204e204e104e104e104e004e004df04df04df04de04de,0x4ed04ed04ec04ec04eb04ea04e904e904e904e804e804e804e704e604e604e5,0x4f604f604f504f504f404f404f304f304f204f104f104f004f004ef04ef04ee,0x5020501050004ff04fe04fe04fd04fc04fb04fb04fa04fa04f904f804f804f7,0x5110510050f050e050d050d050c050b050a0509050805070506050505040503,0x520051f051e051d051c051b051a051905180518051705160515051405130512,0x52d052c052b052a052a05290529052805270526052505240524052305220521,0x5360536053605350534053305320532053205310531053105300530052f052e,0x53a053a053a0539053905390539053905390538053805370537053705370536,0x365036403630363036303620362036103600360036003600360053a053a053a,0x53f053e053d053c053b01470146014501440144014301430143036603660365,0x54a05490548054705470546054605450544054305420541054105400540053f,0x55405540381055305530552055101710550054f054e054d054d054c054b054b,0x55a0559055605570557055805580558055805570556037c037d037e037e0555,0x567056605660565056405640563056205610560055f055e055d055d055c055b,0x5730572057105700570056f056f056e056d056c056b056b056a056905680568,0x57c057b057b057a057905780578057705770577057605760575057505740574,0x58303a5058205820582058205820581058105810580057f057e057d057d057d,0x584058405840584058405830583058305830583058305830583058305830583,0x58d058c058b058b058a05890589058805880587058705860586058605850584,0x598059705970596059605950594059305920591059105900590058f058e058d,0x5a505a405a305a205a105a0059f059e059d059c059b059b059a059a05990598,0x5b305b205b105b105b005b005af05ae05ad05ac05ab05aa05a905a805a705a6,0x5be05bd05bc05bc05bb05ba05ba05b905b805b805b705b605b605b505b405b4,0x5c805c805c705c605c505c505c405c405c305c305c205c205c105c005c005bf,0x5d105d105d005d005d005cf05cf05ce05ce05cd05cc05cc05cb05ca05c905c9,0x5d905d805d805d805d703fc03fc05d605d605d505d405d405d305d305d205d1,0x5df05df05de05dd05dd040205dc05dc05dc05db05db05db05da05da05da05d9,0x5e505e505e405e405e405e305e305e305e205e205e205e105e105e005e005df,0x5ed05ec05eb04110410041005ea05e905e805e805e805e705e705e605e605e6,0x41c041c041b05f605f505f405f305f205f105f105f005ef05ef05ee05ee05ed,0x60106010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f7041d,0x60906080608060706060605060406030603042b042a042a0429042804270602,0x43804380437043604350435043404340433060d060d060c060b060b060a060a,0x61306130612061206120455045504550611061106100610060f060f060e0439,0x4410441044004400440043f043f043f043e043e043e043e043d043d043d043d,0x618061806170617061706160616061606160615061506150614061406140244,0x449044904480447044704460445044404440444044304430443044204420619,0x25d025c025b025b025a0259025802580257025602560255025402530253044a,0x61c061b061a026502640264026302620262026102610260025f025f025e025e,0x2720272044b06250624062306220622062106200620061f061e061e061d061c]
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

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨146,36,512,32⟩
def refs3 : Array ℕ := #[0x627062600090009000800070007000600050005000400030002000200010000,0x632003f063106310630062f062e062d0043062c062b0045062a004706290628,0x636063606360635063506110611061106100610045804580634045a0633027d,0x63c063c063c063c063b063b063a063a063a0639063806380452063706370637,0x63f063d063d063d063e063e063e063e063e063e063e063e063d063d063d063d,0x6440644064406440643064306430642064106410641064106400640063f063f,0x64c064b064a06490648064806470647023b023b023b06460646064606450645,0x65706570656065506540653065306520651065106500650064f064f064e064d,0x662066106610660065f065f065e065d065d065c065b065b065a065906590658,0x66b066a066a066906680667066606650665066406630663021b021b021c021c,0x675067406740673067306720671067106700670066f066e066e066d066c066c,0x67e067e067d067c067c067b067b067b067a067a067906790678067806770676,0x68906890688068706860686068606850684068406830682068106810680067f,0x68f068e068e068e068e068d068d068d068d068c068c068c068b068b068a0689,0x69606950694069406940693069206920692069206920692069106900690068f,0x69f069f069e069d069c069b069a069a069a0699069906980697069706960696,0x6ac06ab06aa06a906a806a706a606a506a406a406a306a306a206a106a006a0,0x6ba06ba06b906b806b706b606b506b406b306b206b206b106b006af06ae06ad,0x3c903c903cb03cb03cd06be03cf03cf03d106bd06bc03d303d403d406bb03d6,0x6c806c706c606c506c406c306c203c106c103c203c303c403c503c506c006bf,0x6d106d006d006cf06cf06ce06ce06cd06cd06cc06cc06cb06ca06c906c906c8,0x6d806d706d706d606d606d506d506d506d506d406d406d306d206d206d106d1,0x6e006df06df06de06de06dd06dc06dc06dc06db06db06da06d906d906d906d8,0x6e606e606e606e506e406e406e306e306e306e206e206e106e106e106e006e0,0x6ef06ef06ee06ee06ed06ec06eb06eb06eb06ea06ea06ea06e906e806e806e7,0x6f806f806f706f706f606f606f506f506f406f306f306f206f206f106f106f0,0x7050704070307020701070006ff06fe06fd06fd06fc06fc06fb06fa06fa06f9,0x71207110710070f070e070e070d070c03790379070b070a0709070807070706,0x7210720071f071e071d071c071b071a07190719071807170716071507140713,0x72e072d072c072b072b072a072a072907280727072607250725072407230722,0x7350735073507340733073307320732073207310731073107300730072f072f,0x53a053a053a0539053905390539053905390538053805380538053805380735,0x140013f013e013e013e03620362036103600360036003600360053a053a053a,0x73e073d073c073b073a073a0739073807370737073601420142014101410140,0x748074807470746074607450745074407430742074107400740073f073f073e,0x7530752075107500750074f03850385074e074d074c074b074b074a07490749,0x759075907580757075705090509050a050a075607550755055a055b055b0754,0x76607650765076407630763076207610760075f075e075d075c075c075b075a,0x7710770076f076e076e076d076d076c076b076a076907690768076807670767,0x77b077a077a0779077807770777077607760776077507740773077307720772,0x782078207810781078107800780077f077f077f077e077e077d077c077c077c,0x784078407840784078407830783078307830782078207820782078207820782,0x78e078d078c078c078b078a078a078907890788078807870787078607850784,0x7990798079807970797079607950794079307920792079107910790078f078e,0x7a004ba079f04bb04bc04bd04be04c0079e079d079c079c079b079b079a0799,0x7a707a604af04af04b004b004b104b207a504b307a407a307a204b707a104b8,0x5be05be07b007b007af07ae07ae07ad07ac07ac07ab07aa07aa07a907a807a8,0x7b805c805c707b707b607b607b507b507b407b407b307b307b207b107b105bf,0x7c005d105d005d005d007bf07bf07be07be07bd07bc07bc07bb07ba07b907b9,0x7c605d805d805d805d705d705d707c507c507c407c307c307c207c207c107c0,0x5df05df05de05dd05dd05dd07c907c907c907c807c807c807c707c707c707c6,0x5e505e505e405e405e407cd07cd07cd07cc07cc07cc07cb07cb07ca07ca05df,0x5ed05ec05eb05eb07d107d107d007cf07ce07ce07ce05e705e705e605e605e6,0x7d707d707d607d507d407d307d205f205f105f105f005ef05ef05ee05ee05ed,0x60106010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f707d8,0x6090608060806070606060506040603060307db07da07da07d9042804270602,0x43804380437043604350435043404340433060d060d060c060b060b060a060a,0x61306130612061206120455045504550611061106100610060f060f060e0439,0x4410441044004400440043f043f043f043e043e043e043e043d043d043d043d,0x248024802470247024702460246024602460245024502450244024402440244,0x449044904480447044704460445044404440444044304430443044204420249,0x25d025c025b025b025a0259025802580257025602560255025402530253044a,0x26702660265026502640264026302620262026102610260025f025f025e025e,0x2710270026f026e026d026d026c026b026b026a0269026902680267]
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

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨146,36,544,32⟩
def refs4 : Array ℕ := #[0x4a07de004c004c07dd004e004e07dc00500050005100520053005300540055,0x632027f07e807e807e707e607e507e4028307e307e2028507e1004807e007df,0x7e9063606360635063506110611061106100610045804580634045a0633027d,0x64006400640064006410641064206420642064307eb07eb064407ea07ea07ea,0x7ed07ed07ed063f07ec07ec07ec07ec07ec07ec07ec07ec063f063f063f063f,0x7f207f207f207f207f107f107f107f007ef07ef07ef07ef07ee07ee07ed07ed,0x7fc07fb07fa07f907f807f807f707f707f607f507f507f407f407f407f307f3,0x8070807080608050804080308030802080108010800080007ff07ff07fe07fd,0x812081108110810080f080f080e080d080d080c080b080b080a080908090808,0x81c081b081b081a081908190818081708170816081508150814081408130813,0x827082608260825082508240823082308220822082108200820081f081e081d,0x82f082f082e082d082d07bb07bb07bb082c082c082b082b082a082a08290828,0x83b083a08390838083708370837083608350835083408330832083208310830,0x8420841084108400840083f083f083f083f083e083e083e083d083d083c083b,0x847084708460846084608450844084408440844084408440843084208420842,0x8500850084f084f084e084d084c084b084b084a084a08490848084808470847,0x85d085c085b085a085908590858085708560856085508540853085208510851,0x86a086a086908680867086608650865086408630863086208610860085f085e,0x87608760875087508740873087208710870086f086e086e086d086d086c086b,0x88408830882088208810880087f087e087d087c087b087a0879087908780877,0x88c088b088b07720772088a088a088908890888088808870886088508850884,0x8920891089108900890088f088f088f088f088e088e088e088d088d088c088c,0x89a089908990898089808970896089608960895089508940893089308930892,0x8a008a008a0089f089e089e089d089d089d089c089c089b089b089b089a089a,0x8a908a908a808a808a708a608a508a508a508a408a408a408a308a208a208a1,0x8b208b208b108b108b008b008af08af08ae08ad08ad08ac08ac08ab08ab08aa,0x8bf08be08bd08bc08bb08ba08b908b808b708b708b608b608b508b408b408b3,0x8cd08cc08cb08ca08c908c908c808c708c608c608c508c408c308c208c108c0,0x8db08da08d908d808d708d608d508d408d308d308d208d108d008cf08ce08ce,0x72e072d072c072b072b072a072a072907280727072608df08df08de08dd08dc,0x5360536053605350534073307320732073207310731073107300730072f072f,0x139013a013a035c035c035c035c035c035c035b035b05370537053705370536,0x8e508e408e308e308e308e208e208e108e008e008e008e008e0013901390139,0x8f008ef08ee08ed08ec08ec08eb08ea08e908e908e808e708e708e608e608e5,0x8fa08fa08f908f808f808f708f708f608f508f408f308f208f208f108f108f0,0x9050904090309020902090107610761090008ff08fe08fd08fd08fc08fb08fb,0x90d090d090c090b090b01090109010a010a090a090909090908090709070906,0x91a0919091909180917091709160915091409130912091109100910090f090e,0x9250924092309220922092109210920091f091e091d091d091c091c091b091b,0x92e092d092d092c092b092a092a092909290928092709270926092606cf06cf,0x935093409330933093309330933093209320932093109310930092f092f092f,0x936093609360936093609350935093509350935093509350935093509350935,0x93f093e093d093d093c093b093b093a093a0939093909380938093809370936,0x94a09490949094809480947094609450944094309430942094209410940093f,0x9530952095100ba00bb00bc00bd00bf0950094f094e094e094d094c094b094a,0xab095802d202d200af00af00b000b1095700b2095600b4095500b5095402db,0x9630962096109610960095f095f095e095d095d095c095b095b095a09590959,0x96e096d096c096b096a096a0969096909680968096709670966096509650964,0x97609760975097509750974097409730973097209710971067b0970096f096f,0x97e097d097d097d097c097c097c097b097b097a097909790978097809770976,0x98509850984098309830983098209820982098109810980097f097f097f097e,0x98c098c098b098b098b098a098a098909880988098809870987098609860985,0x9950994099309930992099209910990098f098f098f098e098e098d098d098d,0x9a009a0099f099e099d099c099b099a09990999099809970997099609960995,0x28802880289028909aa09aa09a909a809a709a609a509a509a409a309a209a1,0x9b709b609b609b509b409b309b209b109b109b009af09af09ae09ad09ac09ab,0x9c109c109c009bf09be09be09bd09bd09bc09bb09bb09ba09b909b909b809b8,0x61306130612061206120455045504550611061106100610060f060f060e0634,0x9c609c609c509c509c509c409c409c409c309c309c309c309c209c209c2043d,0x618061806170617061706160616061606160615061506150614061406140614,0x449044904480447044704460445044404440444044304430443044204420619,0x25d025c025b025b025a0259025802580257025602560255025402530253044a,0x26702660265026502640264026302620262026102610260025f025f025e025e,0x55000002710270026f026e026d026d026c026b026b026a0269026902680267]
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

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨146,36,576,32⟩
def refs5 : Array ℕ := #[0x45d07de004c004c07dd004e004e07dc00500050005100520053005300540055,0x9d409d309d209d209d109d009cf09ce09cd09cc09cb09ca09c9045b09c809c7,0x9d909d909d909d809d8023a023a023a043c043c06490649043909d709d609d5,0x7ee07ee07ee07ee07ef07ef07f007f007f007f109db09db07f209da09da09da,0x9de09de09de09de09dd09dd09dd09dd09dd09dc09dc09dc07ed07ed07ed07ed,0x9e409e409e409e409e309e209e209e109e009e009e009e009df09df09de09de,0x9ec09eb09ea09e909e809e809e709e709e609e609e609e509e509e500890089,0x9f709f709f609f509f409f309f309f209f109f109f009f009ef09ef09ee09ed,0xa020a010a010a0009ff09ff09fe09fd09fd09fc09fb09fb09fa09f909f909f8,0xa0b0a0a0a0a0a090a080a080a070a060a060a050a040a0400ae00ae00ad0a03,0xa160a150a150a140a140a130a120a120a110a110a100a0f0a0f0a0e0a0d0a0c,0xa1e0a1e0a1d0a1c0a1c03ee03ee03ee0a1b0a1b0a1a0a1a0a190a190a180a17,0xa2a0a2a0a290a280a270a260a260a250a240a240a230a220a210a210a200a1f,0xa310a300a300a300a300a2f0a2f0a2e0a2e0a2d0a2d0a2d0a2c0a2c0a2b0a2a,0xa370a370a360a360a360a350a340a340a340a340a340a330a320a310a310a31,0xa410a410a400a3f0a3e0a3d0a3c0a3c0a3c0a3b0a3b0a3a0a390a390a380a37,0xa4d0a4c0a4b0a4a0a490a490a480a470a460a460a450a450a440a430a420a42,0xa5a0a5a0a590a580a570a560a550a550a540a530a530a520a510a500a4f0a4e,0xa650a650a640a640a630a620a610a610a600a5f0a5e0a5e0a5d0a5d0a5c0a5b,0xa730a720a710a710a700a6f0a6e0a6d0a6c0a6b0a6a0a690a680a680a670a66,0xa7b0a7a0a7a039603960a790a790a780a780a770a770a760a750a740a740a73,0xa810a800a800a7f0a7f0a7e0a7e0a7e0a7e0a7d0a7d0a7d0a7c0a7c0a7b0a7b,0xa890a880a880a870a870a860a850a850a850a840a840a830a820a820a820a81,0xa8f0a8f0a8f0a8e0a8d0a8d0a8c0a8c0a8c0a8b0a8b0a8a0a8a0a8a0a890a89,0xa980a980a970a970a960a950a940a940a940a930a930a930a920a910a910a90,0xaa10aa10aa00aa00a9f0a9f0a9e0a9e0a9d0a9c0a9c0a9b0a9b0a9a0a9a0a99,0xaad0aac0aab0aaa0aa90aa90aa80aa70aa60aa60aa50aa50aa40aa30aa30aa2,0x8cd08cc08cb08ca08c908c908c808c708c608c608c50ab20ab10ab00aaf0aae,0x7210720071f071e071d08d608d508d408d308d308d208d108d008cf08ce08ce,0x52d0aba0ab90ab80ab80ab70ab70ab60ab50ab40ab307250725072407230722,0x136013601360135013403580357035703570abc0abc0abc0abb0abb052e052e,0xac00abf0abf0abe0abe0abe0abe0abe0abe0abd0abd01370137013701370136,0x18b0ac50ac40ac40ac40ac30ac30ac20ac10ac10ac10ac10ac10ac00ac00ac0,0xad00acf0ace0acd0acc0acc0acb0aca0ac90ac90ac80ac70ac70ac60ac6018b,0xada0ada0ad90ad80ad80ad70ad70ad60ad50ad40ad30ad20ad20ad10ad10ad0,0xae50ae40ae30ae20ae20ae1091509150ae00adf0ade0add0add0adc0adb0adb,0xaee0aee0aed0aec0aec0aeb0aeb0aeb0aeb0aea0ae90ae90ae80ae70ae70ae6,0xafb0afa0afa0af90af80af80af70af60af50af40af30af20af10af10af00aef,0xb070b060b050b040b040b030b030b020b010b000aff0aff0afe0afd0afc0afc,0xb0f0b0e0b0e0b0d0b0c0b0b0b0b0b0a0b0a0b0a0b090b090b080b0804cd04cd,0xb160b160b150b150b150b150b150b140b140b130b120b120b110b100b100b10,0xb180b180b180b180b180b170b170b170b170b170b170b160b160b160b160b16,0xb220b210b200b200b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190b18,0xb2d0b2c0b2c0b2b0b2b0b2a0b290b280b270b260b260b250b250b240b230b22,0xb3a0b390b380b370b360b350b340b330b320b310b300b300b2f0b2f0b2e0b2d,0xb460a020a030a030b450b450b440b430b420b410b400b3f0b3e0b3d0b3c0b3b,0xb4f0b4f09f809f80b4e0b4d0b4d0b4c0b4b0b4b0b4a0b490b490b480b470b47,0xb590b590b580b570b560b560b550b550b540b540b530b530b520b510b510b50,0xb630b630b620b620b620b610b610b600b600b5f0b5e0b5d0b5c0b5b0b5a0b5a,0xb6b0b6a0b6a0b6a0b690b690b690b680b680b670b660b660b650b650b640b63,0xb710b710b700b6f0b6f0b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6c0b6c0b6c0b6b,0xb770b770b760b760b760b750b750b750b740b740b740b730b730b720b720b71,0xb800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7a0b7a0b7a0b790b790b780b780b78,0xb8b0b8b0b8a0b890b880b870b860b850b840b840b830b820b820b810b810b80,0x540054005500550b950b950b940b930b920b910b900b900b8f0b8e0b8d0b8c,0x9b709b609b609b509b409b309b209b109b109b009af09af09ae09ad09ac0b96,0xba00ba00b9f0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b9a0b990b980b980b9709b8,0xba40ba40ba30ba30ba3003600360036044e044e044d044d0ba20ba20ba1044c,0x9c609c609c509c509c509c409c409c409c309c309c309c309c209c209c209c2,0x618061806170617061706160616061606160615061506150614061406140614,0x449044904480447044704460445044404440444044304430443044204420619,0xba5025c025b025b025a0259025802580257025602560255025402530253044a,0xbaf0bae0bad0bad0bac0bac0bab0baa0baa0ba90ba90ba80ba70ba70ba60ba6,0x55005500560b950bb50058005900590bb40bb30bb30bb20bb10bb10bb00baf]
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

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨146,36,608,32⟩
def refs6 : Array ℕ := #[0x6590bb8065b045f0bb7046104610bb604630463046404650287028702880289,0xbc3064f0bc20bc20bc10bc00bbf0bbe06530bbd0bbc06550bbb06570bba0bb9,0xbc90bc90bc90bc80bc80bc70bc70bc70bc602380bc50bc50235064b0bc4064d,0xbce0bce0bce0bce0bcd09e009e109e109e109e20bcc0bcc0bcb0bca0bca0bca,0xbd10bcf0bcf0bcf0bd00bd00bd00bd00bd00bd00bd00bd00bcf0bcf0bcf0bcf,0xbd60bd60bd60bd60bd50bd50bd50bd40bd30bd30bd30bd30bd20bd20bd10bd1,0xbdd0bdc0bdb0bda0bd90bd90bd80bd80bd70bd70bd702b102b102b1048c02af,0xbe80be80be70be60be50be40be40be30be20be20be10be10be00be00bdf0bde,0xbf20bf10bf10bf00bef0bef0bee0bed0bed0bec0beb0beb0bea0be90be90961,0xbfa0bf90bf90bf80bf70bf70bf60bf50bf50bf40bf30bf302d402d402d302d3,0xc040c030c030c020c020c010c000c000bff0bff0bfe0bfd0bfd0bfc0bfb0bfb,0xc0e0c0e0c0d0c0c0c0c0c0b0c0b0c0a0c090c090c080c080c070c070c060c05,0xc190c190c180c170c160c160c160c150c140c140c130c120c110c110c100c0f,0xc200c1f0c1f0c1e0c1e0c1d0c1d0c1d0c1d0c1c0c1c0c1c0c1b0c1b0c1a0c19,0xc260c260c250c250c250c240c230c220c220c220c220c220c210c200c200c20,0xc2e0c2e0c2d0c2d0c2c0c2b0c2a0c2a0c2a0c290c290c280c270c270c260c26,0xc3c0c3b0c3a0c390c380c370c360c350c340c340c330c330c320c310c300c2f,0x32a032a0c480c470c460c450c440c440c430c420c420c410c400c3f0c3e0c3d,0x33803380337033703350c4a033303330332033103300330032f032f032d0c49,0xc530c520c510c510c500c4f0c4e03400c4d0c4c033d0c4b033c033c033a0339,0xc5c0c5b0c5b0c5a0c5a0c590c590c580c580c570c570c560c550c540c540c53,0xc630c620c620c610c610c600c600c600c600c5f0c5f0c5e0c5d0c5d0c5c0c5c,0xc6b0c6a0c6a0c690c690c680c670c670c670c660c660c650c640c640c640c63,0xc710c710c710c700c6f0c6f0c6e0c6e0c6e0c6d0c6d0c6c0c6c0c6c0c6b0c6b,0xc7a0c7a0c790c790c780c770c760c760c760c750c750c750c740c730c730c72,0xaa10aa10aa00aa00a9f0a9f0a9e0a9e0a9d0a9c0a9c0c7d0c7d0c7c0c7c0c7b,0x8bf08be08bd08bc08bb0aa90aa80aa70aa60aa60aa50aa50aa40aa30aa30aa2,0x7120c840c830c820c810c810c800c7f016701670c7e08c408c308c208c108c0,0x520051f051e051d051c0c8c0c8b0c8a0c890c890c880c870c860c8507130713,0x12d0c8f0c8e0c8d0c8d034f034f034e034d034c034b05240524052305220521,0xc960c960c960c950c940c940c930c920c920c910c910c910c900c90012e012e,0xc99019001900191019101910191019101910c980c980c970c970c970c970c96,0x57c0c9d0c9c0c9c0c9c057f057f0c9b0c9a0c9a0c9a0c9a0c9a0c990c990c99,0xca80ca70ca60ca50ca40ca40ca30ca20ca10ca10ca00c9f0c9f0c9e0c9e057c,0xcb20cb20cb10cb00cb00caf0caf0cae0cad0cac0cab0caa0caa0ca90ca90ca8,0xcbc0cbc0cbb0cba0cba0cb90af60af60cb80cb70cb60cb50cb50cb40cb30cb3,0xcc20cbf0cc00cc10cc101c101c101c101c10cc10cc00cc00cbf0cbe0cbe0cbd,0xcd00ccf0ccf0cce0ccd0ccc0ccb0cca0cc90cc80cc70cc60cc50cc50cc40cc3,0xcdb0cda0cd90cd80cd80cd70cd70cd60cd50cd40cd30cd30cd20cd20cd10cd1,0xce50ce40ce40ce30ce20ce10ce10ce00ce00ce00cdf0cde0cdd0cdd0cdc0cdc,0xceb0ceb0cea0cea0cea0cea0cea0ce90ce90ce90ce80ce80ce70ce60ce60ce6,0xcee0ced0ced0ced0ced0cec0cec0cec0cec0cec0cec0cec0cec0cec0cec0ceb,0xcf70cf60cf50cf50cf40cf30cf30cf20cf20cf10cf10cf00cf00cf00cef0cee,0xd020d010d010d000d000cff0cfe0cfd0cfc0cfb0cfb0cfa0cfa0cf90cf80cf7,0xd0d0d0c0d0b0d0a0d090d080d07020b0d0602090d050d050d040d040d030d02,0xd150d140d130d13021a021a0d1202190d110218021702150d1002140d0f0d0e,0xd1d0d1d0d1c0d1c0d1b0d1a0d1a0d190d180d18065d0d170d170d1608100810,0xd280d280d270d260d250d250d240d230d220d220d210d210d200d1f0d1f0d1e,0xd300d300d2f0d2f0d2f0d2e0d2e0d2d0d2d0d2c0d2b0d2b006e0d2a0d290d29,0xd390d380d380d380d370d370d370d360d360d350d340d340d330d320d310d30,0xd3f0d3f0d3e0d3d0d3d0d3d0d3c0d3c0d3c0d3b0d3b0d3b0d3a0d3a0d3a0d39,0xd450d450d440d440d440d430d430d430d420d420d420d410d410d400d400d3f,0xd4e0d4d0d4c0d4c0d4b0d4b0d4a0d490d480d480d480d470d470d460d460d46,0xb8b0b8b0b8a0b890b880b870b860b850b840b840b830b820b820b810b810d4e,0x1000100000000027002700d560d550d540d530d520d520d510d500d4f0b8c,0xd630d620d620d610d600d5f0d5e0d5d0d5d0d5c0d5b0d5b0d5a0d590d580d57,0xba00ba00b9f0b9e0b9d0b9d0b9c0b9c0b9b0b9a0b9a0b990b980b980b970b97,0xba40ba40ba30ba30ba3003600360036044e044e044d044d0ba20ba20ba1044c,0x9c609c609c509c509c509c409c409c409c309c309c309c309c209c209c209c2,0x248061806170617061706160616061606160615061506150614061406140614,0x25102510250024f024f024e024d024c024c024c024b024b024b024a024a0249,0xba50d6d0d6c0d6c0d6b0d6a0d690d690d680d670d670d660d650d640d640252,0xd6e0bae0bad0bad0bac0bac0bab0baa0baa0ba90ba90ba80ba70ba70ba60ba6,0x2890289028a09aa0d74028c028d028d0d730d720d720d710d700d700d6f0d6e]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨182,18,464,16⟩
def refs7 : Array ℕ := #[0xd000b0d780d7700080d76000700060d75000500040d580002000200010000,0xd7f001b0d7e0d7e0d7d0d7c00170d7b00150d7a00120012001000100d79000d,0xd870d870d870d860d860d850d840d840d830d830d820d820d81001f0d80001d,0xd8b0d8b0d8b002b002b002b0d8a0d8a002900290d890d8900270d880d880d88,0x2d002e002e002e002e002e002e002e002e002e002e002e002e0d8c0d8c0d8c,0xd8d0033003300330032003200320031003000300030002f002f002f002d002d,0x3c003c003a003a003800380d8f00370d8e003600360ba30035003500340034,0xd9300470046004600440d9200430042004100410d9100400d90003f003e003e,0x53005200520d9700500050004f0d96004e004d0d95004c004b0d94004a0049,0x5d005c005c005b005a0d9a0d990d980d980057005600560055005500540054,0xda60da50da40da30da30da20da10da00d9f0d9f0d9e0d9d0d9d0d9c0d9b0d9b,0xdb00db00daf0dae0dae0dad0dad0dac0dab0dab0daa0da90da80da80da70da6,0xdbb0dba0db90db80db80db70db70db70db60db60db50db40db40db30db20db1,0xdbe0dbe0dbd0dbd0dbd0dbd008300830083008200820082008100810dbc0dbb,0x9e409e40dc10dc10dc10dc10dc00dc00dc00dc00dc00dc00dbf0dbe0dbe0dbe,0x900dc80dc70dc7008d0dc60dc50dc50dc50dc40dc30dc20dc20dc209e409e4,0x9d009b009b0dcc00990099009700970dcb0dcb00950dca009200920dc90dc9,0xaa00aa00a900a800a700a600a500a50dce00a30dcd00a200a100a0009f009e,0xb6095400b500b500b400b300b200b200b100b000af00ae00ad00ad00ac00ab,0xdd60dd50dd40dd400c10dd30dd200be00be0dd100bb00bb09510dd000b80dcf,0xddf0dde0ddd0ddc0ddc0ddb0ddb0dda0dda0dd90dd90dd80dd80dd70dd70dd6,0xde50de40de40de40de40de30de30de30de30de20de10de10de00de00ddf0ddf,0xde80de800dc00dc00dc00db00db00db00da0de70de70de60de60de60de50de5,0xdef0dee0dee0dee0ded0ded0ded0dec0dec0deb0dea0dea0dea0de90de90de9,0xdf80df80df70df70df60df50df40df40df40df30df20df20df10df10df00def,0xe010e010e000e000dff0dff0dfe0dfe0dfd0dfc0dfc0dfb0dfb0dfa0df90df8,0x102010100ff00ff00fe0e0600fc00fb0e050e050e040e0400f80e030e030e02,0x1110110010f0e07010d010d010c010b010a0109010801070106010501040103,0x120011f011e011d011c011b011a011901180118011701160115011401130112,0x12d012c012b012a012a01290129012801270126012501240124012301220121,0x1360136013601350134013301320132013201310131013101300130012f012e,0x8e008e008e008e008e008e00139013901390e080e080e080e080e080e080136,0xe0e0e0d0e0c0e0c0e0c0e0b0e0b0e0a0e090e090e090e09013c013c013c08e1,0xe190e180e170e160e150e150e140e130e120e120e110e100e100e0f0e0f0e0e,0xe260e250e240e230e220e210e210e200e200e1f0e1e0e1d0e1c0e1b0e1a0e19,0x16001600e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2a015a0e290e290e280e270e27,0x16901680165016601660167016701670c7e0e330e320e310e30016201620161,0x1760e37017501740e36017301720e350170016f016e016e016c016c016b0e34,0x1830c5901810e3d017f0e3c017e0e3b017c017c0e3a01790e3901780e380e38,0x18c018a018a018a0188018801870e410e4101860e4001850e3f01840e3e0e3e,0x1920191019101910190019001900e43018f018f018f018f018d0e42018c018c,0x194019401940194019401930193019201920192019201920192019201920192,0x19d019c019b019b019a01990199019801980197019701960196019601950194,0x1a80e4501a70e4401a601a501a401a301a201a101a101a001a0019f019e019d,0x1b60e4d01b401b401b201b201b00e4c01af0e4b0e4a0e490e480e480e470e46,0x1c501c401c301c201c101c101c101bf01be01bd01bc01bb01ba01ba01b80e4e,0xe520e520e510e5101cd01cc01cc01cb0e500e5001c901c801c80e4f01c601c6,0xe5b0e5b01d901d90e5a0e5a0e590e590e580e580e570e560e550e540e540e53,0x1e50e630e620e620e620e610e600e5f0e5f01e00e5e0e5e0e5d0c0a0e5c0e5c,0x1ee01ee01ed0e680e670e660e660e6601ea01ea0e650e650e6501e70e640e64,0x1f501f50e6a0e6a01f30e690e6901f101f101f101f001f001ef01ef01ef01ee,0xe6e0e6e01f901f901f90e6d0e6d0e6d0e6c0e6c0e6c01f701f70e6b0e6b0e6b,0xe720203020202020e710e7001fe01fe01fd01fd01fd01fc01fc01fb0e6f0e6f,0x20f020f020e020d020c020b020a020902080d05020702060e73020502050204,0x21c021c021b021a021902190218021702160215021402140213021202110210,0x2290228022802270226022502240e7502230e74022102210220021f021e021d,0x2340234023302320231023102300230022f022e022e022d022c022c022b022a,0x23d023d023c023c023c023b023b023b023a0e76023802380237023702360235,0x24302430e780e7802410241024102410e770e77023f023f023e023e023e023e,0xe790e7902480248024802470247024702460246024602460245024502450243,0xe7d0e7d02510e7c0e7c024f0e7b0e7b024d024d0e7a0e7a0e7a024b024b024b,0x25d025d0e830e830e82025a0e810e810e80025702570e7f02550e7e0e7e0d64,0xe8c0e8b0e8a0e8a0e890e890e880e870e87026102610e860e850e850e840e84,0x2710270026f026e026d0e8e026c026b026b026a026902690e8d0e8c]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨200,19,464,16⟩
def refs8 : Array ℕ := #[0xd0e8f0d780d7700080d760d7600060d75000500040d580002000200010000,0xd7f0d7f0d7e0d7e0d7d0d7c00170d7b0d7b0d7a0e9200120e9100100d790e90,0xd870d870d870e950d860d850d840d840e940d830e930d820d810d810d800d80,0xd8b0d8b0d8b002b002b002b0d8a0d8a0d8a00290d890d890d890d880d880d88,0x2d002d002d002e002e002e002e002e002e002e002e002e002e0d8c0d8c0d8c,0xd8d0d8d0d8d00330e970e97003200320e960030003000300030002f002d002d,0xe9b003c0e9a003a0e990e990d8f0d8f0d8e0d8e0d8e0ba30ba300350e980e98,0xd930ea0004600460e9f0d920d920e9e0e9d0e9d0d910d910d900d900e9c003e,0x53005200520d970ea10050004f0d960d96004d0d950d95004b0d940d940049,0xea40ea30ea30ea20d9a0d9a0d990d980d980057005600560055005500540054,0xea80da50da50ea70ea70da20da10da10ea60ea60ea50d9d0d9d0d9c0d9b0d9b,0xeae0eae0db00ead0ead0eac0eac0dac0eab0eab0daa0daa0eaa0eaa0ea90ea8,0xdbc0eb30dba0eb20eb20db80db80db80eb10eb10db60eb00eb00db40eaf0db2,0xeb50dbe0dbe0dbe0dbe0dbd0dbd0dbd0dbd008300830083008200820eb40dbc,0xeb80eb809e309e309e309e30eb70eb70eb70dc00dc00dc00eb60eb50eb50eb5,0xdc80dc80dc70dc70dc60dc60dc50dc50eb90dc30dc30dc20dc20dc209e409e4,0x9d009b009b0dcc00990099009700970dcb0dcb00950dca00920eba0dc90dc9,0xaa00aa00a900a800a700a600a500a500a400a300a300a200a100a0009f009e,0xb6095400b5095500b400b300b200b200b100b000af00ae00ad00ad00ac00ab,0xebe0dd50dd40dd40dd30dd30dd200be0ebd0dd100bb0ebc09510dd00ebb0dcf,0xec30dde0dde0ec20ec20ec10ec10ec00ec00dd90dd90dd80dd80ebf0ebf0ebe,0xde60ec90ec80ec80ec80ec70ec60ec60ec60ec50de20de20ec40ec40ec30ec3,0xecd0de90de90de80de80de800dc00dc00dc0ecc0ecc0ecb0eca0eca0eca0de6,0xed40ed30ed20ed20ed10ed00ed00ed00ded0ecf0ecf0deb0deb0ece0ecd0ecd,0xedb0edb0eda0eda0ed90ed80ed70ed70ed70ed60ed60df30ed50ed50ed50ed4,0xedd0edd0edc0edc0dff0dff0dfe0dfe0dfd0dfc0dfc0dfb0dfb0dfa0dfa0edb,0x1020ee200ff00ff0ee10e0600fc0ee00e050e050e040edf0ede0e030e030e02,0x1110110010f0e07010d010d010c010b010a0109010801070106010501030103,0x120011f011e011d011c011b011a011901180118011701160115011401130112,0x12d012c012b012a012a01290129012801270126012501240124012301220121,0xee30ee30ee301340134013301320132013201310131013101300130012f012e,0x8e108e108e108e108e008e008e008e008e00ee40ee40ee40ee40ee40e080ee3,0xe0f0ee80e0d0e0d0e0d0ee70ee70ee60e0a0e0a0e0a0e090e090e090e090ee5,0xeef0e190eee0e170eed0eed0e150eec0e130e130eeb0eea0eea0ee90ee90e0f,0xe260e260ef50ef40e230ef30ef30ef20ef20e1f0e1f0ef10e1d0ef00e1b0eef,0xef901600e2f0e2e0e2e0e2d0ef80ef80e2b0e2a0e2a0ef70ef70e280ef60ef6,0xefc01680165016601660167016701670c7e0e330e320e310e300efb0efb0efa,0xf020e370e370f010e360e360f000e350eff0efe016e016e0efd016c016b0e34,0xe3e0c590c590e3d0e3d0f070e3c0f060f050f050e3a0f040e390e390f030e38,0xe420f0d0f0d018a0f0c0f0c01880f0b0e410e410f0a0e400f090e3f0f080e3e,0x1920191019101910191019101910e430e430e430e43018f0f0f0f0e0e420e42,0x194019401940194019401930193019201920192019201920192019201920192,0x19d019c019b019b019a01990199019801980197019701960196019601950194,0x1a80e4501a70e4401a601a501a501a301a301a101a101a001a0019f019e019d,0x1b60e4d01b401b401b201b201b00e4c01af0e4b0e4a0e490e480e480e470e46,0xf1101c401c301c201c101c101c101bf01be01bd01bc0f1001ba01ba01b80e4e,0xe520e520e510e5101cd01cc0f140f130e500e5001c901c80f120e4f01c601c6,0xc080e5b0f170f170f160f160f150e590e580e580e570e560e550e540e540e53,0xf200f1f0f1e0f1d0f1d0f1c0e610f1b0f1b0e5f0f1a0f1a0f190f180c090c09,0x1f001ef01ef0f240f230f230e670e670e670e660f220f210f210e650f200f20,0xf270e6b0f260f260f260f250f250e690e690e690e6901f101f101f001f001f0,0xe6e0e6e0f2a0f2a0f2a0f290f290f290f280f280f280e6c0e6c0f270f270f27,0xe7202030f2e0f2e0e710e700f2d0f2d0f2c0f2c0f2c0f2b0f2b0e6f0e6f0e6f,0x20f020f020e020d020c020b020902090d050d0502070e730e7302050d020e72,0x21c021c021b021a021902190218021702160215021402140213021202110210,0x2290228022802270226022502240e7502230e74022102210220021f021e021d,0x23402340232023202310231023002300f2f022e022e022d022c022c022b022a,0xf320f320f310f310f310f300f300f3006470e76023802380bc50bc502350235,0xf360f360f350f350f350e780e780e780f340e770e770e770f330f330f330f33,0xf390f380f380e790e790e790248024802480247024702470247024602460f37,0xf3e0f3e0f3e0f3d0f3d0e7c0f3c0f3c0f3c0e7b0f3b0f3a0f3a0f3a0e7a0e7a,0xf460f460f450f450f440e820f430f430f420e800e800f410f410f400f400f3f,0xe8c0e8b0e8a0e8a0e890e890e880e870e870f4a0f4a0f490f480f480f470e84,0x2710270026f026e0e8e0e8e026c026b026b026a0f4b0f4b0e8d0e8c]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_768 : ∀ i : Fin 32, refOK localPhase8 refs8 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_800 : ∀ i : Fin 32, refOK localPhase8 refs8 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_832 : ∀ i : Fin 32, refOK localPhase8 refs8 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_864 : ∀ i : Fin 32, refOK localPhase8 refs8 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_896 : ∀ i : Fin 32, refOK localPhase8 refs8 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_928 : ∀ i : Fin 32, refOK localPhase8 refs8 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_960 : ∀ i : Fin 32, refOK localPhase8 refs8 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_992 : ∀ i : Fin 32, refOK localPhase8 refs8 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 1024) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked8_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked8_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked8_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked8_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked8_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked8_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked8_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked8_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨182,37,480,16⟩
def refs9 : Array ℕ := #[0xd000b0d780d78027a0f4e027902780f4d027702760f4c0274027402730272,0xd7f001b0d7e00190d7d001700170d7b00150d7a00120012001000100d79000d,0xd87002400240d8600230d840d8400220d830d830d820d82001f001f0d80001d,0x2f002f002f002f002f00300031003100310031027b027b027b0d8800250025,0x2d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d,0xf500d8d0d8d0d8d0e970e970e9700320e960e960e960030003000300f4f0f4f,0xf520e9b0e9a0e9a0e990e990d8f0d8f0f510d8e0d8e0ba30ba30ba30e980e98,0xd930d93028602860f5a0f590f590f580f570f570f560f560f550f540f53027e,0x287005200520d9700500050004f0d960d96004d0d950d95004b0d940d940f5b,0x5d02900290028f028e028e0f5d0f5c0f5c028b028a028a0289028902880288,0xf630f620f610f600f600f5f0f5e0da00d9f0d9f0d9e0d9d0d9d0d9c0d9b0d9b,0xf670db00daf0dae0dae0dad0dad0dad0d290d290d280f660f650f650f640f63,0xdbb0dbb007e0f6f0f6f0f6e0f6e02a40f6d0f6d0f6c0f6b0f6b0f6a0f690f68,0xdbf008400840084008402aa02aa02aa02aa02a902a902a902a800810dbc0dbb,0xbd60bd60f730f730f730f730f720f720f720f710f710f700dbf0dbf0dbf0dbf,0x2b602b60f760f7602b302b302b20f750f750f740f7402af02af02af0bd60bd6,0x2c202c102c002bf02be02be02bc02bc02bb0f7802ba009502b802b802b70f77,0x2cf02cf02ce02cd02cd02cb0f7902ca02c902c802c802c702c602c502c402c3,0x2db0f7a02da02da02d902d802d702d702d602d502d402d402d302d202d102d0,0xf8002e90f7f0f7e02e502e50f7d02e202e20f7c02df02df0f7b0f7b02dd0953,0xf880f870f870f860f860cda0cda0f850f850f840f830f820f820f810f810f80,0xf8e0f8d0f8d0f8d0f8d0f8c0f8c0f8c0f8c0f8b0f8a0f8a0f890f890f880f88,0x30300de00dd00dd00dd0f910f910f910300030003000f900f900f8f0f8e0f8e,0xf990f980f980f980f970f960f960f950f950f940f930f930f930f920f920f92,0xfa30fa30fa20fa20fa10fa00f9f0f9f0f9f0f9e0f9d0f9c0f9b0f9b0f9a0f99,0xfac0fac0fab0fab0faa0fa90fa80fa80fa70fa60fa60fa50fa50fa40fa40fa3,0x32903280326032603250fb2032403230fb10fb00faf0faf031f0fae0fae0fad,0x337033603350c4a033303330332033103300330032f032e032d032c032b032a,0x346034503440343034203410340033f033e033d033c033b033a033903380338,0x3530352035103500350034f034f034e034d034c034b034a034a034903480347,0x35a035a035a0359035803580357035703570356035603560355035503540354,0x35f035f035f035f035e013a013a013a013a0fb30fb30fb30fb30fb30fb3035a,0xfb80fb70fb60fb60364036403640fb50fb50fb50fb50fb40fb40fb40fb4035f,0xe190e180e170e160e150e140e140e130e120e120e110e110fba0fb90fb90fb8,0xfbf0fbe0fbd0fbc0fbb0e210e210e200e200e1f0e1e0e1d0e1c0e1b0e1a0e19,0x37503740fc80fc70fc70fc60fc50fc50fc40fc3036e0fc20fc20fc10fc00fc0,0xfcc037d037c037b037b037a037a0379070b0fcb0fca0fca0fc9016a016a0376,0xfd60fd50fd50fd40fd30fd30fd203860fd10fd003820fcf0fce0380037f0fcd,0xfe30fe20fe10fe00fdf0fde0fdd0fdc0fdb0fdb0fda0fda0fd90fd90fd80fd7,0x3a10fed0fec0fec0feb0feb039c0fea0fea0fe90fe80fe70fe60fe50fe40fe3,0x1930193019301930193019301930ff00fef0fef0fef0fef0fee0fee03a103a1,0x3a703a603a603a603a603a503a503a503a503a503a501930193019301930193,0x3b003af03ae03ae03ad03ac03ac03ab03ab03aa03aa03a903a903a903a803a7,0x3bb03ba03ba03b903b903b803b703b603b503b403b403b303b303b203b103b0,0x3c80ff403c60ff303c403c403c206c103c106c206c403be0ff203bd0ff103bb,0xff503d503d403d403d303d303d303d103d003cf03ce03cd03cc03cb03ca03ca,0xffc0ffc0ffb0ffb03de03dd0ffa0ff90ff80ff803da03d90ff70ff603d703d7,0xa1a100510041004100310031002100210011001100010000fff0ffe0ffe0ffd,0x100e100e100d100c100c100b100a10091009100910081008100710060a1b0a1b,0x4000400040004001015101410131013101210121011101010101010100f100f,0x101910181017101710160e6a0e6a0e6a01f301f301f301f201f201f204010401,0x101f101f101d101e101d101c101c101c101b101b101b101b101a101910191019,0x102810271026102610250e711024102410231023102310221022102110211020,0x41c041c041b020d020c041a04180418102b102b0416102a102a041410291028,0x21c021c021b021b042604260425042404230422042104210420041f041e041d,0x102c043104310430042f042e042d042c042c042b042a042a042904280427021d,0x9d609d604360436102f102f04340434102e022e022e102d022c022c022b022b,0xf320f320f310f310f310f300f300f3006470647064806480649064904390439,0x245024510331033103310321032103210311031103110311030103010300f33,0xf380f380f380f380e790e790248024802480248024702470247024602460246,0x103a103a103a1039103910391038103810371037103610351035103510340e7a,0xf460f460f450f450f440e820f430f430f420e800e800f410e7f0f400f400f40,0xe8c0e8b0e8a0e8a0e890e890e880e870e870f4a0f4a0f490f480f480f470f47,0x2720272044b0270026f026e0e8e0e8e026c026b026b103b0f4b0f4b0e8d0e8c]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_768 : ∀ i : Fin 32, refOK localPhase9 refs9 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_800 : ∀ i : Fin 32, refOK localPhase9 refs9 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_832 : ∀ i : Fin 32, refOK localPhase9 refs9 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_864 : ∀ i : Fin 32, refOK localPhase9 refs9 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_896 : ∀ i : Fin 32, refOK localPhase9 refs9 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_928 : ∀ i : Fin 32, refOK localPhase9 refs9 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_960 : ∀ i : Fin 32, refOK localPhase9 refs9 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_992 : ∀ i : Fin 32, refOK localPhase9 refs9 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 1024) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked9_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked9_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked9_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked9_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked9_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked9_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked9_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked9_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 7 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨182,37,496,16⟩
def refs10 : Array ℕ := #[0xd000b0d780d78027a0f4e027902780f4d027702760f4c0274027402730272,0xd7f001b0d7e00190d7d001700170d7b00150d7a00120012001000100d79000d,0x103f04500450103e044f103d103d044e103c103c0ba20ba2044c001f0d80001d,0x2f002f002f002f002f00300031003100310031027b027b027b104004510451,0x2d002d002d002d002d002d002d002d002d002d002d002d002d002d002d002d,0x10410d8d0d8d0d8d0e970e970e9700320e960e960e960030003000300f4f0f4f,0xf520f5210471047104610461045104510441043104306120612061210421042,0x10480d93028602860f5a0f590f590f580f570f570f560f560f550f540f53027e,0x28704650465104d046304630462104c104c0460104b104b045e104a104a1049,0x46a04690469046804670467104e0f5c0f5c028b028a028a0289028902880288,0x10550f620f610f600f600f5f0f5e1054105310531052105110511050104f104f,0xf670f67105d105c105c105b105b105b105a105a105910581057105710561055,0x1063106304821062106210611061047f10601060105f105e105e0f6a0f690f68,0x1065048704870487048704860486048604860485048502a902a802a810641063,0x106910691068106810681068106710671067106610660f711065106510651065,0x4930493106c106c04900490048f106b106b106a106a048c048c048c10691069,0x49f049e049d049c049b049b049904990498106e049702ba049504950494106d,0x4ac04ac04ab04aa04aa04a8106f04a704a604a504a504a404a304a204a104a0,0x4b807a104b704b604b504b404b304b304b204b104b004b004af04af04ae04ad,0x107404c510731073107204c2107104bf04bf107004bc04bc079f079f04ba07a0,0x107c107b107b0b070b07107a107a107910791078107710761076107510751074,0x1083108210821082108210811081108110811080107f107f107e107d107c107c,0x1086108604df04df04df03010301030110851085108510841084108410831083,0x108f108e108e108e108d108c108c108b108b108a108910881088108710871087,0x109810981097109710961095109410941094109310921092109110911090108f,0x10a110a110a010a0109f109e109d109d109c109b109b109a109a109910991098,0x502050110a704ff04fe10a604fd04fc10a510a510a410a404f910a310a310a2,0x5110510050f10a8050d050d050c050b050a0509050805070506050505040503,0x520051f051e051d051c051b051a051905180518051705160515051405130512,0x52d052c052b052a052a05290529052805270526052505240524052305220521,0x5360536053605350534053305320532053205310531053105300530052f052e,0x360036003600360053a053a053a053a053a10aa10aa10a910a910a910a90536,0xfb80fb70fb60fb60364036403640fb50fb50fb50fb503610361036103610360,0x10af10ae10ad10ac10ab0e140e140e130e120e120e110e110fba0fb90fb90fb8,0x10bc10bb10ba10b910b810b710b710b610b610b510b410b310b210b110b010af,0x554055410c610c510c510c410c310c210c110c0054f10bf10bf10be10bd10bd,0x10cc055905560557055705580558055810cb10ca10c910c810c7037e037e0555,0x10d610d510d510d410d310d310d210d110d010cf055f055f10ce055d055c10cd,0x10e210e10a790a7810e010df10de10dd10dc10dc10db10db10da10d910d810d7,0x57e10ec10eb10eb10ea10ea057910e910e910e810e710e610e510e410e310e2,0x58303a503a503a503a503a503a503a610ef10ef10ef10ee10ed10ed057e057e,0x584058405840584058405830583058305830583058305830583058305830583,0x58d058c058b058b058a05890589058805880587058705860586058605850584,0x598059705970596059605950594059305920591059105900590058f058e058d,0x5a510f505a305a305a105a1059f10f4059e10f310f2059b10f1059a10f00598,0x10f605b205b105b105b005b005b005ae05ad05ac05ab05aa05a905a805a705a7,0x10fe10fd10fc10fc05bb05ba10fb10fa10f910f905b705b610f810f705b405b4,0x11081108110711061105110511041104110311031102110211011100110010ff,0x11121112111111101110110f110e110d110d110d110c110c110b110a11091109,0x5db05db05db05db111810151117111711161116111511141114111411131113,0x111c111b111a111a111910161016101604030403040304020402040205dc05dc,0x11221122112011211120111f111f111f111e111e111e111e111d111c111c111c,0x112a112911281026102510251127112711261126112611251125112411241123,0x41c041c041b05f605f505f405f205f2112d112d05f0112c112c05ee112b112a,0x60106010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f7041d,0x112e06080608060706060605060406030603042b042a042a0429042804270602,0x9d609d604360436102f102f04340434102e060d060d112f060b060b060a060a,0x1131113111301130113010431043104304560456045704570458045806340439,0x245024510331033103310321032103210311031103110311030103010301030,0x1133113311331133113211320618061806180618061706170617061606160246,0x103a103a103a1039103910391038103810371037103610351035103510341034,0xf460f460f450f450f440e820f430f430f420e800e800f410e7f0f400f400f40,0x1136113511340e8a0e890e890e880e870e870f4a0f4a0f490f480f480f470f47,0x2720272044b062506240623113a113a06210620062011391138113811371136]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_768 : ∀ i : Fin 32, refOK localPhase10 refs10 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_800 : ∀ i : Fin 32, refOK localPhase10 refs10 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_832 : ∀ i : Fin 32, refOK localPhase10 refs10 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_864 : ∀ i : Fin 32, refOK localPhase10 refs10 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_896 : ∀ i : Fin 32, refOK localPhase10 refs10 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_928 : ∀ i : Fin 32, refOK localPhase10 refs10 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_960 : ∀ i : Fin 32, refOK localPhase10 refs10 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_992 : ∀ i : Fin 32, refOK localPhase10 refs10 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 1024) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked10_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked10_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked10_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked10_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked10_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked10_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked10_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked10_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 7 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨182,37,512,32⟩
def refs11 : Array ℕ := #[0x62806260d770d7700080d76000700060d75000500040d580002000200010000,0x9bf1140113f0631113e062f062f113d062d113c062b062b062a062a113b0628,0x1144063606361143063511421142061111411141060f060f0634063409c10633,0x63c063c063c063c063c063b063a063a063a063a063806380638114506370637,0x63f063d063d063d063d063d063d063d063d063d063d063d063d063d063d063d,0x114a114911491149114811481148064311471147114706410641064111461146,0x115111511150114f114e114e114d114d114c0f300f30023c023c023c114b114b,0x115a115a0656065611591158115811571156115611551155115411531152064e,0x66206610661115f065f065f065e115e115e065c115d115d065a115c115c115b,0x66b066a066a066906680667116111601160066406630663021b021b021c021c,0x116d116c116b116a116a11691168116711661166116511641164116311621162,0x11741174117311721172117111711171096f096f096e1170116f116f116e116d,0x117e117e117d117c117c117b117b0687117a117a117911781178117711761175,0x11811180118011801180068f068f068f068f068e068e068e068d068d117f117e,0x1187118611851185118511851184118411841183118311831182118211821181,0x69f069f118b118a069b069b069a118911891188118806970697069711871187,0x6ac06ab06aa06a906a806a706a506a506a4118d06a306a306a106a106a0118c,0x6ba06ba06b906b806b806b6118e06b406b306b206b206b106b006af06ae06ad,0x3c903ca03cb03cb03cd06be03cf03cf03d106bd06bc03d303d403d406bb03d6,0x119306c71192119106c306c3119006c106c1118f03c403c40ff30ff306c003c8,0x119a119911990925092509240924119811981197119611951195119411941193,0x11a111a011a011a011a0119f119f119f119f119e119d119c119b119b119a119a,0x6e206e206e106e106e111a511a511a511a411a411a411a311a311a311a211a1,0x11ad11ac11ac11ac11ab11aa11aa11a911a911a811a711a711a711a611a611a6,0x11b611b611b511b511b411b311b211b211b211b111b011b011af11af11ae11ad,0x11bf11bf11be11be11bd11bc11bb11bb11ba11b911b911b811b811b711b711b6,0x705070407020702070111c406ff06fe11c311c311c211c206fb11c111c111c0,0x7120711071011c5070e070e070d070c03790379070b070a0709070807070706,0x7210720071f071e071d071c071b071a07190719071807170716071507140713,0x72e072d072c072b072b072a072a072907280727072607250725072407230722,0x7350735073507340733073307320732073207310731073107300730072f072f,0x360036003600360053a053a053a053a053a10aa10aa10aa10aa10aa10aa0735,0xe0e0e0d0e0c0e0c013f036403640fb50fb50fb50fb503610361036103610360,0x11cf11ce11cd11cc11cb11ca11ca11c911c811c811c70e1011c60e0f0e0f0e0e,0x11dc11db11da11d911d811d711d711d611d611d511d411d311d211d111d011cf,0x753075211e511e411e411e311e211e211e111e0074d11df11df11de11dd11dd,0x11ea075907580757075705090509050a11e911e811e711e711e6055b055b0754,0x11f411f311f311f211f111f111f0076211ef11ee075e11ed11ec075c075b11eb,0x1201120011ff11fe11fd11fc11fb11fa11f911f911f811f811f711f711f611f5,0x77d120b120a120a120912090778120812081207120612051204120312021201,0x78207820782078207820583058303a7120d120d120d120d120c120c077d077d,0x784078407840784078407830783078307830782078207820782078207820782,0x78e078d078c078c078b078a078a078907890788078807870787078607850784,0x7990798079807970797079607950794079307920792079107910790078f078e,0x7a01211079f079f04bc04bc04be04bf04c0121004c3079c120f079b120e0799,0x121207a604af04af04b004b004b004b207a504b307a407a307a204b707a107a1,0x10fe10fe1218121807af07ae121712161215121507ab07aa1214121307a807a8,0x82b110811071107121e121e121d121d121c121c121b121b121a1219121910ff,0x1225111211111110111012241223122212221222122112211220121f082c082c,0x7c805db05db05db11181118122a122a12291229122812271227122712261226,0x111c111b111a111a111911191119111905de05de05de05dd05dd05dd07c907c9,0x11221122112011211120122e122e122e122d122d122d122d122c122b122b111c,0x112a1129112811281231123112301230122f122f122f11251125112411241123,0x7d707d707d607d507d407d3123205f2112d112d05f0112c112c05ee112b112a,0x60106010600060005ff05ff05fe05fd05fc05fb05fa05fa05f905f805f707d8,0x112e0608060806070606060506040603060307db07da07da07d9042804270602,0x9d609d604360436102f102f04340434102e060d060d112f060b060b060a060a,0x1131113111301130113010431043104304560456045704570458045806340439,0x245024510331033103310321032103210311031103110311030103010301030,0xf380f380f380f380e790e790248024802480248024702470247024602460246,0x103a103a103a1039103910391038103810371037103610351035103510340e7a,0xf460f460f450f450f440e820f430f430f420e800e800f410e7f0f400f400f40,0xe8c0e8b0e8a0e8a0e890e890e880e870e870f4a0f4a0f490f480f480f470f47,0x2710270026f026e0e8e0e8e026c026b026b103b0f4b0f4b0e8d0e8c]
def localHeights11 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs11 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_0 : ∀ i : Fin 32, refOK localPhase11 refs11 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_32 : ∀ i : Fin 32, refOK localPhase11 refs11 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_64 : ∀ i : Fin 32, refOK localPhase11 refs11 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_96 : ∀ i : Fin 32, refOK localPhase11 refs11 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_128 : ∀ i : Fin 32, refOK localPhase11 refs11 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_160 : ∀ i : Fin 32, refOK localPhase11 refs11 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_192 : ∀ i : Fin 32, refOK localPhase11 refs11 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_224 : ∀ i : Fin 32, refOK localPhase11 refs11 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_256 : ∀ i : Fin 32, refOK localPhase11 refs11 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_288 : ∀ i : Fin 32, refOK localPhase11 refs11 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_320 : ∀ i : Fin 32, refOK localPhase11 refs11 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_352 : ∀ i : Fin 32, refOK localPhase11 refs11 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_384 : ∀ i : Fin 32, refOK localPhase11 refs11 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_416 : ∀ i : Fin 32, refOK localPhase11 refs11 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_448 : ∀ i : Fin 32, refOK localPhase11 refs11 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_480 : ∀ i : Fin 32, refOK localPhase11 refs11 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_512 : ∀ i : Fin 32, refOK localPhase11 refs11 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_544 : ∀ i : Fin 32, refOK localPhase11 refs11 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_576 : ∀ i : Fin 32, refOK localPhase11 refs11 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_608 : ∀ i : Fin 32, refOK localPhase11 refs11 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_640 : ∀ i : Fin 32, refOK localPhase11 refs11 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_672 : ∀ i : Fin 32, refOK localPhase11 refs11 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_704 : ∀ i : Fin 32, refOK localPhase11 refs11 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_736 : ∀ i : Fin 32, refOK localPhase11 refs11 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_768 : ∀ i : Fin 32, refOK localPhase11 refs11 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_800 : ∀ i : Fin 32, refOK localPhase11 refs11 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_832 : ∀ i : Fin 32, refOK localPhase11 refs11 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_864 : ∀ i : Fin 32, refOK localPhase11 refs11 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_896 : ∀ i : Fin 32, refOK localPhase11 refs11 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_928 : ∀ i : Fin 32, refOK localPhase11 refs11 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_960 : ∀ i : Fin 32, refOK localPhase11 refs11 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked11_992 : ∀ i : Fin 32, refOK localPhase11 refs11 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked11 (i : ℕ) (hi : i < 1024) : refOK localPhase11 refs11 i := by
  by_cases h0 : i < 32
  · have hh := refChecked11_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked11_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked11_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked11_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked11_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked11_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked11_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked11_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked11_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked11_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked11_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked11_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked11_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked11_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked11_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked11_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked11_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked11_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked11_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked11_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked11_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked11_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked11_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked11_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked11_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked11_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked11_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked11_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked11_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked11_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked11_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked11_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 7 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨182,37,544,32⟩
def refs12 : Array ℕ := #[0x7df07de1235123507dd1234004e07dc12330050005109ac0053005300540055,0x9bf0632123a07e8123907e607e6123807e4123707e207e207e107e1123607df,0x123b063606361143063511421142061111411141060f060f0634063409c10633,0x64006400640064006400641064206420642064207eb07eb07eb123c07ea07ea,0x7ed07ed07ed063f063f063f063f063f063f063f063f063f063f063f063f063f,0x1241124012401240123f123f123f07f1123e123e123e07ef07ef07ef123d123d,0x1249124912481248124712471246124612451244124412431243124312421242,0x1252125208060806125112501250124f124e124e124d124d124c124b124a07fe,0x812081108111257080f080f080e12561256080c12551255080a125412541253,0x81c081b081b081a081908191259125812580816081508150814081408130813,0x12661265126412631263126212611260125f125f125e125d125d125c125b125a,0x126d126d126c126b126b126a126a126a07b907b907b812691268126812671266,0x12781277127612751275127412740838127312731272127112711270126f126e,0x127c08430843127b127b127a127a127a127a084008400840083f083f12791278,0x12811281128012801280127f127e127e127e127d127d127d127c127c127c127c,0x850085012841284084d084d084c128312831282128208480848084812811281,0x85d085c085b085a085908590857085708561286085508540852085208511285,0x86a086a086908680868086612870865086408630863086208610860085f085e,0x87612880875087508740873087208710870086f086e086e086d086d086c086b,0x128f0883128e128e08800880128d087d087d128c128b087a128a128a08781289,0x129712961296077107711295129512941294129312921291129112901290128f,0x129d129c129c129c129c129b129b129b129b129a129912991298129812971297,0x89c089c089b089b089b12a112a112a112a012a012a0129f129f129f129e129d,0x12a912a812a812a812a712a612a612a512a512a412a312a312a312a212a212a2,0x12b212b212b112b112b012af12ae12ae12ae12ad12ac12ac12ab12ab12aa12a9,0x12bb12bb12ba12ba12b912b812b712b712b612b512b512b412b412b312b312b2,0x8bf08be08bc08bc08bb12c008b908b812bf12bf12be12be08b512bd12bd12bc,0x8cd08cc08cb12c108c908c908c808c708c608c608c508c408c308c208c108c0,0x8db08da08d908d808d708d608d508d408d308d308d208d108d008cf08ce08ce,0x72e072d072c072b072b072a072a072907280727072608df08df08de08dd08dc,0x5360536053605350534073307320732073207310731073107300730072f072f,0x8e0013b013b013b013a013a013a013a013a0fb30fb310a910a910a910a90536,0x12c512c412c312c308e412c212c20ee50ee50ee50ee508e108e108e108e108e0,0x12d112d012cf12ce12cd12cc12cc12cb12ca12ca12c912c812c712c612c612c5,0x12de12dd12dc12db12da12d912d912d812d812d712d612d512d412d312d212d1,0x905090412e712e612e612e512e412e412e312e208ff12e112e112e012df12df,0x12ec090d090c090b090b01090109010a12eb12ea12e912e912e8090709070906,0x12f612f512f512f412f312f312f2091612f112f0091212ef12ee0910090f12ed,0x1302130106ce130012ff12fe12fd12fc12fb12fb12fa12fa12f912f912f812f7,0x130d130c130b130b130a130a092b130913091308130713061305130413031302,0x93509340934093409340934093413111310131013101310130f130e130d130d,0x936093609360936093609350935093509350935093509350935093509350935,0x93f093e093d093d093c093b093b093a093a0939093909380938093809370936,0x94a09490949094809480947094609450944094309430942094209410940093f,0x95313140951095100bb00bb00bd00be00bf00c000c2094e1313094c1312094a,0x1315095802d202d200af00af00af00b1095700b2095600b4095500b509540f7a,0x131d131c131b131b0960095f131a131913181318095c095b1317131609590959,0x679132613251325132413241323132313221322132113211320131f131f131e,0x132f132f132e132d132d132c132b132a132a132a1329132913281327067a067a,0x980098009800980133613361335133513341334133313321332133213311330,0x133c133b133a133a133913391339133909840984098413381338133813371337,0x1343134313411342134113401340133f133e133e133e133e133d133c133c133c,0x134c134b134a134a134913491348134813471347134713461346134513451344,0x9a009a0099f099e099d099c099a099a134f134f0998134e134e0996134d134c,0x28802880289028909aa09aa09a909a809a709a609a509a509a409a309a209a1,0x135009b609b609b509b409b309b209b109b109b009af09af09ae09ad09ac09ab,0x633063309bf09bf123a123a09bd09bd135209bb09bb135109b909b909b809b8,0x1131113111301130113010431043104304560456045704570458045806340634,0x615061513561356135613551355135513541354135413541353135313531030,0x1133113311331133113211320618061806180618061706170617061606160616,0x103a103a103a1039103910391038103810371037103610351035103510341034,0xf460f460f450f450f440e820f430f430f420e800e800f410e7f0f400f400f40,0xe8c0e8b0e8a0e8a0e890e890e880e870e870f4a0f4a0f490f480f480f470f47,0x55000002710270026f026e0e8e0e8e026c026b026b103b0f4b0f4b0e8d0e8c]
def localHeights12 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs12 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_0 : ∀ i : Fin 32, refOK localPhase12 refs12 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_32 : ∀ i : Fin 32, refOK localPhase12 refs12 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_64 : ∀ i : Fin 32, refOK localPhase12 refs12 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_96 : ∀ i : Fin 32, refOK localPhase12 refs12 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_128 : ∀ i : Fin 32, refOK localPhase12 refs12 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_160 : ∀ i : Fin 32, refOK localPhase12 refs12 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_192 : ∀ i : Fin 32, refOK localPhase12 refs12 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_224 : ∀ i : Fin 32, refOK localPhase12 refs12 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_256 : ∀ i : Fin 32, refOK localPhase12 refs12 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_288 : ∀ i : Fin 32, refOK localPhase12 refs12 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_320 : ∀ i : Fin 32, refOK localPhase12 refs12 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_352 : ∀ i : Fin 32, refOK localPhase12 refs12 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_384 : ∀ i : Fin 32, refOK localPhase12 refs12 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_416 : ∀ i : Fin 32, refOK localPhase12 refs12 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_448 : ∀ i : Fin 32, refOK localPhase12 refs12 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_480 : ∀ i : Fin 32, refOK localPhase12 refs12 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_512 : ∀ i : Fin 32, refOK localPhase12 refs12 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_544 : ∀ i : Fin 32, refOK localPhase12 refs12 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_576 : ∀ i : Fin 32, refOK localPhase12 refs12 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_608 : ∀ i : Fin 32, refOK localPhase12 refs12 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_640 : ∀ i : Fin 32, refOK localPhase12 refs12 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_672 : ∀ i : Fin 32, refOK localPhase12 refs12 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_704 : ∀ i : Fin 32, refOK localPhase12 refs12 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_736 : ∀ i : Fin 32, refOK localPhase12 refs12 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_768 : ∀ i : Fin 32, refOK localPhase12 refs12 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_800 : ∀ i : Fin 32, refOK localPhase12 refs12 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_832 : ∀ i : Fin 32, refOK localPhase12 refs12 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_864 : ∀ i : Fin 32, refOK localPhase12 refs12 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_896 : ∀ i : Fin 32, refOK localPhase12 refs12 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_928 : ∀ i : Fin 32, refOK localPhase12 refs12 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_960 : ∀ i : Fin 32, refOK localPhase12 refs12 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked12_992 : ∀ i : Fin 32, refOK localPhase12 refs12 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked12 (i : ℕ) (hi : i < 1024) : refOK localPhase12 refs12 i := by
  by_cases h0 : i < 32
  · have hh := refChecked12_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked12_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked12_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked12_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked12_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked12_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked12_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked12_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked12_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked12_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked12_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked12_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked12_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked12_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked12_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked12_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked12_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked12_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked12_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked12_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked12_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked12_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked12_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked12_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked12_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked12_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked12_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked12_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked12_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked12_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked12_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked12_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 7 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨182,37,576,32⟩
def refs13 : Array ℕ := #[0x9c707de1235123507dd1234004e07dc12330050005109ac0053005300540055,0x43609d4102f09d2135a09d009d0135909ce135809cb09cb09c909c9135709c7,0x135e09d909d9135d09d8135c135c023a135b135b043b043b04390439043809d6,0x7ee07ee07ee07ee07ee07ef07f007f007f007f009db09db09db135f09da09da,0x9de09de09de09de09de09de09de09de09de07ed07ed07ed07ed07ed07ed07ed,0x13630088008800880dc11362136209e213611361136109e009e009e013601360,0x136b136a136913691368136813671367136613651365136413641364008a008a,0xb4f0b4f09f609f6137313721372137113701370136f136f136e136d136c09ee,0xa020a010a01137809ff09ff09fe1377137709fc1376137609fa137513751374,0xa0b0a0a0a0a0a090a080a08137a137913790a050a040a0400ae00ae00ad0a03,0x1387138613851384138413831382138113801380137f137e137e137d137c137b,0x138d138d138c138b138b138a138a138a03ec03ec03eb13891106110613881387,0x139713970a2b13961396139513951394139313931392139113911390138f138e,0x139b0a320a320a320a320a310a31139a139a1399139913990a2e0a2e13981397,0x13a013a0139f139f139f139f139e139e139e139d139d139c139b139b139b139b,0xa410a4113a513a40a3d0a3d0a3c13a313a313a213a20a390a390a3913a113a0,0xa4d0a4c0a4b0a4a0a490a4913a80a470a4613a70a450a450a430a430a4213a6,0xa5a0a5a0a590a580a580a5613a90a550a540a530a530a520a510a500a4f0a4e,0xa6513aa0a640a640a630a620a610a610a600a5f0a5e0a5e0a5d0a5d0a5c0a5b,0x13b00a7213af13af0a6f0a6f13ae0a6c0a6c13ad0a690a6913ac13ac0a6713ab,0x13b313b213b2039503950572057210e010e010df10de10dd10dd13b113b113b0,0x13b913b813b813b813b813b713b713b713b713b613b513b513b413b413b313b3,0x13be13be0a8a0a8a0a8a13bd13bd13bd13bc13bc13bc13bb13bb13bb13ba13b9,0x13c713c613c613c613c513c413c413c313c313c213c113c013c013bf13bf13bf,0x13d013d013cf13cf13ce13cd13cc13cc13cc13cb13ca13ca13c913c913c813c7,0x13d913d913d813d813d713d613d513d513d413d313d313d213d213d113d113d0,0xaad0aac0aaa0aaa0aa913de0aa80aa713dd13dd13dc13dc0aa413db13db13da,0x8cd08cc08cb12c108c908c908c808c708c608c608c50ab20ab10ab00aaf0aae,0x7210720071f071e071d08d608d508d408d308d308d208d108d008cf08ce08ce,0x52d0aba0ab90ab80ab80ab70ab70ab60ab50ab40ab307250725072407230722,0x136013601360135013403580357035703570abc0abc0abc0abb0abb052e052e,0xac113e013e013e00abf0abf0abf0abf0abf13df13df0e080e080e080e080136,0x13e413e313e213e20ac50ac50ac513e113e113e113e10ac20ac20ac20ac20ac1,0x13f013ef13ee13ed13ec13eb13eb13ea13e913e913e813e713e613e513e513e4,0x13fd13fc13fb13fa13f913f813f813f713f713f613f513f413f313f213f113f0,0xae50ae4140614051405140414031403140214010adf1400140013ff13fe13fe,0x140b0aee0aed0aec0aec0aeb0aeb0aeb140a14091408140814070ae70ae70ae6,0x14141413141314121411141114100af7140f140e0af30af3140d0af10af0140c,0x142214211420141f141e141d141c141b141a141a141914191418141714161415,0xb11142e142d142d142c142b142a142914291428142714261425142414231422,0xb160b160b160b160b160b160b1614321431143014301430142f142f0b110b11,0xb180b180b180b180b180b170b170b170b170b170b170b160b160b160b160b16,0xb220b210b200b200b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b190b18,0xb2d0b2c0b2c0b2b0b2b0b2a0b290b280b270b260b260b250b250b240b230b22,0xb3a14380b380b380b360b360b3414370b33143614350b3014340b2f14330b2d,0x14390a020a030a030b450b450b450b430b420b410b400b3f0b3e0b3d0b3c0b3c,0x143f143f137413740b4e0b4d143e143d143c143c0b4a0b49143b143a0b470b47,0x1448144814471447144614461445144514441444144314431442144114411440,0x145314531452145114511450144f144e144e144e144d144c144b144a14491449,0xb6d0b6d0b6d0b6d145a145a1459145814571457145614551455145514541454,0x145e145d145c145c145b145b145b145b0b700b700b700b6f0b6f0b6f0b6e0b6e,0x146414641462146314621461146114611460146014601460145f145e145e145e,0x146d146c146b146b146a146a1469146914681468146814671467146614661465,0xb8b0b8b0b8a0b890b880b870b850b85147014700b83146f146f0b81146e146d,0x540054005500550b950b950b940b930b920b910b900b900b8f0b8e0b8d0b8c,0x135009b609b609b509b409b309b209b109b109b009af09af09ae09ad09ac0b96,0x147314730b9e0b9e113f113f0b9c0b9c14720b9a0b9a14710b980b980b9709b8,0x147514751474147414740d8e0d8e0d8e003700370038003800390039044c044c,0x615061513561356135613551355135513541354135413541353135313531353,0x1133113311331133113211320618061806180618061706170617061606160616,0x103a103a103a1039103910391038103810371037103610351035103510341034,0x14760f460f450f450f440e820f430f430f420e800e800f410e7f0f400f400f40,0x1480147f147e147e147d147d147c147b147b147a147a14791478147814771477,0x55005500560b950bb50058148414840bb40bb30bb314831482148214811480]
def localHeights13 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs13 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_0 : ∀ i : Fin 32, refOK localPhase13 refs13 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_32 : ∀ i : Fin 32, refOK localPhase13 refs13 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_64 : ∀ i : Fin 32, refOK localPhase13 refs13 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_96 : ∀ i : Fin 32, refOK localPhase13 refs13 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_128 : ∀ i : Fin 32, refOK localPhase13 refs13 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_160 : ∀ i : Fin 32, refOK localPhase13 refs13 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_192 : ∀ i : Fin 32, refOK localPhase13 refs13 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_224 : ∀ i : Fin 32, refOK localPhase13 refs13 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_256 : ∀ i : Fin 32, refOK localPhase13 refs13 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_288 : ∀ i : Fin 32, refOK localPhase13 refs13 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_320 : ∀ i : Fin 32, refOK localPhase13 refs13 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_352 : ∀ i : Fin 32, refOK localPhase13 refs13 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_384 : ∀ i : Fin 32, refOK localPhase13 refs13 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_416 : ∀ i : Fin 32, refOK localPhase13 refs13 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_448 : ∀ i : Fin 32, refOK localPhase13 refs13 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_480 : ∀ i : Fin 32, refOK localPhase13 refs13 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_512 : ∀ i : Fin 32, refOK localPhase13 refs13 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_544 : ∀ i : Fin 32, refOK localPhase13 refs13 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_576 : ∀ i : Fin 32, refOK localPhase13 refs13 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_608 : ∀ i : Fin 32, refOK localPhase13 refs13 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_640 : ∀ i : Fin 32, refOK localPhase13 refs13 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_672 : ∀ i : Fin 32, refOK localPhase13 refs13 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_704 : ∀ i : Fin 32, refOK localPhase13 refs13 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_736 : ∀ i : Fin 32, refOK localPhase13 refs13 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_768 : ∀ i : Fin 32, refOK localPhase13 refs13 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_800 : ∀ i : Fin 32, refOK localPhase13 refs13 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_832 : ∀ i : Fin 32, refOK localPhase13 refs13 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_864 : ∀ i : Fin 32, refOK localPhase13 refs13 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_896 : ∀ i : Fin 32, refOK localPhase13 refs13 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_928 : ∀ i : Fin 32, refOK localPhase13 refs13 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_960 : ∀ i : Fin 32, refOK localPhase13 refs13 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked13_992 : ∀ i : Fin 32, refOK localPhase13 refs13 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked13 (i : ℕ) (hi : i < 1024) : refOK localPhase13 refs13 i := by
  by_cases h0 : i < 32
  · have hh := refChecked13_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked13_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked13_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked13_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked13_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked13_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked13_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked13_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked13_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked13_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked13_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked13_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked13_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked13_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked13_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked13_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked13_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked13_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked13_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked13_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked13_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked13_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked13_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked13_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked13_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked13_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked13_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked13_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked13_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked13_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked13_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked13_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 7 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨182,37,608,32⟩
def refs14 : Array ℕ := #[0xbb90bb8148914880bb7148704610bb614860463046414850287028702880289,0x2320bc3148e0bc2148d0bc00bc0148c0bbe148b0bbc0bbc0bbb0bbb148a0bb9,0x14930bc90bc914920bc8149114910bc71490148f023702370235023502340bc4,0xbce0bce0bce0bce0bce09e009e109e109e109e10bcc0bcc0bcc14940bca0bca,0xbd10bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf0bcf,0x149702ae02ae02ae0f730f730f730bd51496149614960bd30bd30bd314951495,0x149e149e149d149d149c149c149b149b149a14991499149814981498048d02b0,0x96209620be70be714a714a614a614a514a414a414a314a314a214a114a0149f,0xbf20bf10bf114ab0bef0bef0bee14aa14aa0bec14a914a90bea14a814a8131b,0xbfa0bf90bf90bf80bf70bf714ad14ac14ac0bf40bf30bf302d402d402d302d3,0x14b914b814b714b614b614b514b414b314b214b214b114b014b014af14ae14ae,0x14bf14bf14be14bd14bd14bc14bc14bb01db01db01da0e5b0f170f1714ba14b9,0x14c914c914c814c714c714c614c60c1714c514c514c414c314c314c214c114c0,0x14cd0c210c2114cc14cc14cb14cb14cb14cb0c1e0c1e0c1e0c1d0c1d14ca14c9,0x14d214d214d114d114d114d114d014cf14cf14ce14ce14ce14cd14cd14cd14cd,0xc2e0c2e14d514d50c2b0c2b0c2a14d414d414d314d30c270c270c2714d214d2,0xc3c0c3b0c3a0c390c380c370c350c350c3414d70c330c330c310c310c3014d6,0x32a032a0c480c470c470c450fb20c440c430c420c420c410c400c3f0c3e0c3d,0x33814d80337033703350c4a033303330332033103300330032f032f032d0c49,0x14de0c5214dd14dd0c4f0c4f14dc0c4d0c4d14db0c4b0c4b14da14da033a14d9,0x14e214e114e114e014e0018101810e3d0e3d0f070e3c0f060f0614df14df14de,0x14e914e814e814e814e814e714e714e714e714e614e514e414e314e314e214e2,0x14ee14ee0c6c0c6c0c6c14ed14ed14ed14ec14ec14ec14eb14eb14eb14ea14e9,0x14f714f614f614f614f514f414f414f314f314f214f114f014f014ef14ef14ef,0x1500150014ff14ff14fe14fd14fc14fc14fc14fb14fa14fa14f914f914f814f7,0x13d913d913d813d813d713d613d513d513d413d313d315021502150115011500,0x8bf08be08bc08bc08bb13de0aa80aa713dd13dd13dc13dc0aa413db13db13da,0x7120c840c8315030c810c810c800c7f016701670c7e08c408c308c208c108c0,0x520051f051e051d051c0c8c0c8b0c8a0c890c890c880c870c860c8507130713,0x12d0c8f0c8e0c8d0c8d034f034f034e034d034c034b05240524052305220521,0xc960c960c960c950c940c940c930c920c920c910c910c910c900c90012e012e,0xc9a150515051505019001900190019001900e430e4315041504150415040c96,0x15091508150715070c9d0c9d0c9d15061506150615060c9b0c9b0c9b0c9b0c9a,0x1515151415131512151115101510150f150e150e150d150c150b150a150a1509,0x152215211520151f151e151d151d151c151c151b151a15191518151715161515,0xcbc0cbc152b152a152a152915281528152715260cb715251525152415231523,0x152f0cbf0cc00cc10cc101c101c101c101c2152e152d152d152c0cbe0cbe0cbd,0x15391538153815371536153515340ccb153315320cc70cc715310cc50cc41530,0x1541154002f002ef0f850f840f830f82153f153e153d153d153c153c153b153a,0x154c154b154a154a154915490ce2154815481547154615451544154315421541,0xceb0ceb0ceb0ceb0ceb0ceb0ceb1550154f154f154f154f154e154d154c154c,0xcee0ced0ced0ced0ced0cec0cec0cec0cec0cec0cec0cec0cec0cec0cec0ceb,0xcf70cf60cf50cf50cf40cf30cf30cf20cf20cf10cf10cf00cf00cf00cef0cee,0xd020d010d010d000d000cff0cfe0cfd0cfc0cfb0cfb0cfa0cfa0cf90cf80cf7,0xd0d15520d0b0d0b0d090d090d071551020b020a02080d0502070d040e730d02,0x8110d140d130d13021a021a021a02190d110218021702150d1002140d0f1553,0x15581558155715570d1b0d1a1556155515541554065d0d17080e080f08100810,0x29902990f650f6515601560155f155e155d155d155c155c155b155a155a1559,0x15691569156815671567156615651564156415641563156315621561029a029a,0xd3b0d3b0d3b0d3b15701570156f156f156e156e156d156c156c156b156a156a,0x157415731572157215711571157115710d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c,0x157b157b1579157a157915781578157815771577157715771576157515751574,0x15841583158215821581158115801580157f157f157f157e157e157d157d157c,0xb8b0b8b0b8a0b890b880b870b850b85147014700b83146f146f0b81146e1584,0x1000100000000027002700d560d550d540d530d520d520d510d500d4f0b8c,0x15850d620d620d610d600d5f0d5e0d5d0d5d0d5c0d5b0d5b0d5a0d590d580d57,0x147314730b9e0b9e113f113f0b9c0b9c14720b9a0b9a14710b980b980b970b97,0x147514751474147414740d8e0d8e0d8e003700370038003800390039044c044c,0x615061513561356135613551355135513541354135413541353135313531353,0xf38113311331133113211320618061806180618061706170617061606160616,0xf3e0f3e0f3e0f3d0f3d0f3d0f3c0f3c0e7b0e7b0f3b0f3a0f3a0f3a0e7a0e7a,0x14761476158d158d158c158b158a158a158915881588158715860f3f0f3f0f3f,0x158e147f147e147e147d147d147c147b147b147a147a14791478147814771477,0x2890289028a09aa0d74028c159215920d730d720d72159115901590158f158e]
def localHeights14 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs14 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_0 : ∀ i : Fin 32, refOK localPhase14 refs14 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_32 : ∀ i : Fin 32, refOK localPhase14 refs14 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_64 : ∀ i : Fin 32, refOK localPhase14 refs14 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_96 : ∀ i : Fin 32, refOK localPhase14 refs14 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_128 : ∀ i : Fin 32, refOK localPhase14 refs14 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_160 : ∀ i : Fin 32, refOK localPhase14 refs14 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_192 : ∀ i : Fin 32, refOK localPhase14 refs14 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_224 : ∀ i : Fin 32, refOK localPhase14 refs14 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_256 : ∀ i : Fin 32, refOK localPhase14 refs14 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_288 : ∀ i : Fin 32, refOK localPhase14 refs14 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_320 : ∀ i : Fin 32, refOK localPhase14 refs14 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_352 : ∀ i : Fin 32, refOK localPhase14 refs14 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_384 : ∀ i : Fin 32, refOK localPhase14 refs14 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_416 : ∀ i : Fin 32, refOK localPhase14 refs14 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_448 : ∀ i : Fin 32, refOK localPhase14 refs14 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_480 : ∀ i : Fin 32, refOK localPhase14 refs14 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_512 : ∀ i : Fin 32, refOK localPhase14 refs14 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_544 : ∀ i : Fin 32, refOK localPhase14 refs14 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_576 : ∀ i : Fin 32, refOK localPhase14 refs14 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_608 : ∀ i : Fin 32, refOK localPhase14 refs14 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_640 : ∀ i : Fin 32, refOK localPhase14 refs14 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_672 : ∀ i : Fin 32, refOK localPhase14 refs14 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_704 : ∀ i : Fin 32, refOK localPhase14 refs14 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_736 : ∀ i : Fin 32, refOK localPhase14 refs14 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_768 : ∀ i : Fin 32, refOK localPhase14 refs14 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_800 : ∀ i : Fin 32, refOK localPhase14 refs14 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_832 : ∀ i : Fin 32, refOK localPhase14 refs14 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_864 : ∀ i : Fin 32, refOK localPhase14 refs14 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_896 : ∀ i : Fin 32, refOK localPhase14 refs14 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_928 : ∀ i : Fin 32, refOK localPhase14 refs14 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_960 : ∀ i : Fin 32, refOK localPhase14 refs14 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked14_992 : ∀ i : Fin 32, refOK localPhase14 refs14 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked14 (i : ℕ) (hi : i < 1024) : refOK localPhase14 refs14 i := by
  by_cases h0 : i < 32
  · have hh := refChecked14_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked14_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked14_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked14_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked14_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked14_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked14_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked14_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked14_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked14_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked14_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked14_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked14_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked14_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked14_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked14_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked14_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked14_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked14_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked14_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked14_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked14_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked14_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked14_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked14_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked14_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked14_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked14_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked14_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked14_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked14_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked14_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 7 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : φ ≤ ((182:ℝ)*(Real.pi/1024))
  · have hL0 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((512:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((496:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
            244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
            244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((576:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((544:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
            244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((608:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((512:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((200:ℝ)*(Real.pi/1024))
        · have hL3 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((200:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((200:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : γ ≤ ((496:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((496:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((496:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((576:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        by_cases hcut3 : γ ≤ ((544:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨hL2.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hL2.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((608:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase13,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase13 localHeights13
            244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
