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
  | 5 => 151/200
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1b00,0x401b00,0xe000e401b01,0x270026411b02,0x2e002e411b03,0x3d003d421b04,0x450044421b05,0x520050431b06,0x590057431b07,0x640062441b08,0x6f006c451b09,0x760072451b0a,0x7a0076461b0a,0x81007c461b0b,0x8b0085471b0c,0x8a0085471a0c,0x91008a471a0d,0x94008d481a0d,0x9b0093481a0e,0xa4009c491a0f,0xae00a44a1a10,0xb700ab4b1a11,0xbd00b14b1a12,0xc700b84c1a13,0xcf00bf4d1a14,0xd800c74e1a15,0xdf00cb4e1a16,0xe100cd4f1a16,0xe800d24f1a17,0xe900d2501917,0xef00d6501918,0xf100d8511918,0xf800dc511919,0x10100e252191a,0x10900e853191b,0x11000eb53191c,0x11200ed54191c,0x11900f054191d,0x11700ed54181d,0x11f00f255181e,0x12600f555181f,0x12300f054171f,0x12100ef53171f,0x11a00ec53171e,0x11900ea52171e,0x11200e752171d,0x11000e651171d,0x10e00e251161d,0x10600de50161c,0x10400dd4f161c,0xfd00d94f161b,0xfc00d84e161b,0xf500d44e161a,0xf300d24d161a,0xec00ce4d1619,0xea00cd4c1619,0xe300c84c1618,0xe100c74b1618,0xdb00c24b1617,0xd700be4a1517,0xd000ba4a1516,0xc700b3491515,0xbe00ac481514,0xb800a7481513]
  | 1 => #[0xb500a5471513,0xaf00a0471512,0xac009d461512,0xa50098461511,0x9c0090451510,0x94008945140f,0x8a008144140e,0x83007b44140d,0x78007243140c,0x71006c43140b,0x66006242140a,0x5f005b421409,0x580055421408,0x530050411408,0x4b0049411407,0x430041411306,0x340032401305,0x2b002a401304,0x210021401303,0x180017401302,0xd000d401301,0x401300,0x3f1300,0x3f1301,0x3f1201,0x3f1202,0x3f1203,0x1600153f1204,0x2400233f1205,0x2f002d3f1206,0x3900373f1207,0x4300403f1208,0x4c00483f1209,0x4b00473f1109,0x5b005640110a,0x62005c40110b,0x6a006340110c,0x71006940110d,0x7c007341110e,0x84007841110f,0x8b007e411110,0x8e0081421110,0x930084421011,0x9a0089421012,0x9d008c431012,0xa40090431013,0xab0095431014,0xad0097441014,0xb4009b441015,0xbd00a2451016,0xc400a5451017,0xc600a7461017,0xca00a7460f18,0xcc00a9470f18,0xd300ac470f19,0xd500ad480f19,0xdb00b0480f1a,0xdd00b1490f1a,0xe400b4490f1b,0xe600b54a0f1b,0xec00b74a0f1c,0xee00b84b0f1c,0xeb00b24b0e1c,0xf100b34b0e1d]
  | 2 => #[0xf300b44c0e1d,0xf500b54d0e1d,0xfb00b64d0e1e,0xfd00b74e0e1e,0xfb00af4f0d1e,0x10100b04f0d1f,0x10300b0500d1f,0x10500b1510d1f,0x10600b1520d1f,0x10300a7520c1f,0x10400a7530c1f,0xff00a7530c1e,0xfb009d530b1e,0xf6009d530b1d,0xf1009d530b1c,0xef009c520b1c,0xea009c520b1b,0xe60091520a1b,0xe10091520a1a,0xda0091510a19,0xd50091510a18,0xd30091500a18,0xce0091500a17,0xc90090500a16,0xc400854f0916,0xbf00854f0915,0xb700854e0914,0xb000834d0913,0xab00834d0912,0xa800824c0912,0xa300814c0911,0x9f00774b0811,0x9a00774b0810,0x9200744a080f,0x8d00734a080e,0x8a007149080e,0x85007049080d,0x7d006b48080c,0x74006647080b,0x6f006447080a,0x65005a460709,0x5c0054450708,0x570051450707,0x52004c440707,0x4e0049440706,0x430040430705,0x370035420704,0x320031420703,0x280027410603,0x230022410602,0x200020410601,0x400600,0x3f0600,0x3e0600,0x3e0601,0x3d0602,0x3d0502,0x3c0503,0x3c0504,0x3c0505,0x3b0505,0x3b0506,0x3a0507,0x3a0508]
  | 3 => #[0x390509,0x390409,0x39040a,0x38040b,0x38040c,0x38040d,0x37040e,0x37040f,0x37030f,0x370310,0x360311,0x360312,0x140004360313,0x28000e360314,0x350014360315,0x2b000b360216,0x36000f360217,0x3f0012360218,0x4f0018370219,0x56001a37021a,0x3a000a37011a,0x40000b37011b,0x48000d38011b,0x4d000d38011c,0x53000e39011c,0x57000f39011d,0x3a001d,0x3a001e,0x3b001e,0x3c001e,0x3c001f,0x3d001f,0x3e001f,0x3f001f,0x40001f,0x20002041001f,0x2d002d42001f,0x37003743001e,0x40004044001e,0x40004044001d,0x48004845001d,0x4f004f46001c,0x4f004f46001b,0x55005547001b,0x55005547001a,0x550055470019,0x7d005b480119,0x7c005b480118,0x7a005b480117,0x79005b480116,0x77005b480115,0x86005b480214,0x83005b480213,0x80005b480212,0x7d005b480211,0x760055470210,0x73005547020f,0x79005547030f,0x75005547030e,0x71005547030d,0x6e004f46030d,0x6a004f46030c,0x66004f46030b,0x5e004845030a]
  | 4 => #[0x5a0048450309,0x510040440308,0x4d0040440307,0x4f0040440407,0x45003c430406,0x40003a430405,0x350031420404,0x31002e420403,0x220021410402,0x200020410401,0xa000a400401,0x400500,0x3f0500,0x3e0500,0x3e0501,0x3b0504,0x3b0605,0x3a0606,0x390607,0x390608,0x380608,0x380609,0x37060a,0x36060b,0x36070c,0x35070c,0x35070d,0x34070d,0x34070e,0x34070f,0x33070f,0x330710,0x320710,0x320711,0x310812,0x310813,0x300813,0x300814,0x2f0814,0x2f0815,0x1400062e0816,0x3000192e0817,0x1f000c2d0817,0x3f00262d0918,0x34001c2c0918,0x4500292c0919,0x4b002c2b091a,0x5100302a091b,0x5900382a0a1b,0x6500412a0a1c,0x7100492a0a1d,0x7c00502a0a1e,0x8200582a0b1e,0x8c005e2a0b1f,0x9100622b0b1f,0x9600662c0b1f,0x9b006c2c0c1f,0x9f00702d0c1f,0xa400732e0c1f,0x9f00722f0c1e,0xa400782f0d1e,0xa8007b300d1e,0xac007e310d1e,0xa30079310d1d]
  | 5 => #[0xa7007d320d1d,0xa3007b330d1c,0x9f0079340d1b,0xa2007e340e1b,0xa60082350e1b,0x9e007d350e1a,0xa20080360e1a,0x9a007b360e19,0x9e007f370e19,0x960079370e18,0x9a007d380e18,0x95007b380f17,0x99007f390f17,0x91007a390f16,0x96007e3a0f16,0x8e00783a0f15,0x8a00763b0f14,0x8200703b0f13,0x8700753c0f13,0x7f006f3c0f12,0x7e00703d1011,0x76006a3d1010,0x6e00633d100f,0x7400693e100f,0x6c00623e100e,0x64005b3e100d,0x62005b3f100c,0x5a00543f100b,0x52004d3f100a,0x4a00453f1009,0x4b0048401108,0x430040401107,0x3b0039401106,0x330031401105,0x2a0029401104,0x210020401103,0x170017401102,0xd000d401101,0x401200,0x3f1200,0x3e1202,0x3e1203,0x3e1204,0x3d1205,0x3d1206,0x3d1306,0x3c1307,0x1a00173c1308,0x1900163b1309,0x2d00293b130a,0x2f002a3a130b,0x32002c39130c,0x40003939130d,0x44003c38130e,0x50004738130f,0x4a004137140f,0x56004d371410,0x4e0045361410,0x5b0050361411,0x530048351411,0x5f0053351412,0x58004c341412,0x640057341413,0x69005b331414]
  | 6 => #[0x740064331415,0x6e005f321415,0x7a0068321416,0x740063311416,0x81006f311517,0x7c006a301517,0x82006e2f1518,0x8800722e1519,0x8e00762d151a,0x94007b2c151b,0x8f00762b151b,0x9a007f2b151c,0x9d00822b161c,0x98007e2a161c,0xa300872a161d,0x9f008329161d,0xa5008728161e,0xb0008f28161f,0xb3009328171f,0xa8008b28171e,0xab008e28181e,0xa0008528181d,0xa4008929181d,0x99008029181c,0x9e00852a181c,0x92007b2a181b,0x9700802b181b,0x8b00762b181a,0x80006c2b1819,0x8700742c1919,0x7b006a2c1918,0x81006f2d1918,0x7400642d1917,0x6e005f2e1916,0x6700592f1915,0x600054301914,0x5a004f311913,0x530049321912,0x4d0044331911,0x480041341a10,0x370030341a0f,0x42003b351a0f,0x30002a351a0e,0x3c0036361a0e,0x290024361a0d,0x22001d371a0c,0x1c0016381a0b,0x170010381a0a,0x170010391a0a,0x12000c391a09,0x12000c3a1a09,0xc00083a1a08,0x500033a1a07,0x3b1a06,0x3c1a05,0x3d1a04,0x3d1b03,0x3e1b02,0x3e1b01,0x190019401b02,0x360035411b04,0x3e003d411b05,0x460045411b06,0x4e004c411b07]
  | 7 => #[0x540052421b07,0x5b0059421b08,0x630060421b09,0x6b0067421b0a,0x72006e421b0b,0x73006f421c0b,0x7b0076421c0c,0x83007d421c0d,0x8a0083421c0e,0x92008a421c0f,0x9a0091421c10,0x97008e411c10,0x9f0095411c11,0xa6009b411c12,0xae00a2411c13,0xac009f401c13,0xb400a6401c14,0xbb00ac401c15,0xb800a93f1c15,0xc000af3f1c16,0xc800b63f1c17,0xc400b23e1c17,0xcc00b93e1c18,0xd100bc3d1c19,0xd800c13c1d1a,0xe000c73c1d1b,0xdd00c53b1d1b,0xe600cb3b1d1c,0xe200c83a1d1c,0xdf00c5391d1c,0xe800cc391d1d,0xe500c9381d1d,0xeb00cc371d1e,0xe800ca361d1e,0xe500c7351d1e,0xee00cd351d1f,0xeb00cb341d1f,0xe700c8331d1f,0xe400c5321d1f,0xe100c2311d1f,0xde00bf301d1f,0xd100b52f1d1e,0xd300b72f1e1e,0xc500ac2e1e1d,0xbb00a42e1e1c,0xb1009c2e1e1b,0xa600932e1e1a,0x9b008a2e1e19,0x9000802e1e18,0x89007b2f1e17,0x7d00702f1e16,0x77006b301e15,0x6a005f301e14,0x630059311e13,0x55004c311e12,0x4e0046321e11,0x460035321e10,0x46003f331e10,0x430032331e0f,0x400030341e0e,0x3c002d351e0d,0x38002a361e0c,0x340027361e0b,0x340027371e0b]
  | 8 => #[0x2f0024371e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x401e00,0x200020411e01,0x270027411e02,0x310030421e02,0x370037421e03,0x3e003d421e04,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x750072461e09,0x7b0078461e0a,0x7f007b471e0a,0x860081471e0b,0x90008b481e0c,0x970091481e0d,0xa00099491e0e,0xa7009f491e0f,0xaa00a24a1e0f,0xb100a84a1e10,0xb800ae4a1e11,0xc100b64b1e12,0xc800bb4b1e13,0xcf00c14b1e14,0xd100c34c1e14,0xd800c94c1e15,0xdf00ce4c1e16,0xe700d44c1e17,0xee00d94c1e18,0xf700e04d1e19,0xf500de4c1e19,0xfd00e44c1e1a,0xfe00e54d1e1a,0x10400e94c1e1b,0x10c00ee4c1e1c,0x11300f34c1e1d,0x11100f14b1e1d,0x11900f64b1e1e,0x11700f54a1e1e,0x11f00f94a1e1f,0x11d00f8491e1f,0x11c00f7481e1f,0x11a00f5471e1f,0x11800f4461e1f,0x11700f1461d1f,0x11500f0451d1f,0x11300ee441d1f,0x10b00e9441d1e,0x10a00e8431d1e,0x10800e6421d1e]
  | 9 => #[0xfe00e0411d1d,0xfc00de401d1d,0xf400d8401d1c,0xf100d63f1d1c,0xe900d03f1d1b,0xe600cd3e1d1b,0xde00c73e1d1a,0xd300be3d1d19,0xca00b73d1d18,0xc700b43c1d18,0xbf00ad3c1d17,0xb600a63c1d16,0xb200a33b1d16,0xaa009b3b1d15,0xa100943b1d14,0x9f00923b1c14,0x97008b3b1c13,0x8e00833b1c12,0x89007e3a1c12,0x84007b3b1c11,0x76006d3a1c10,0x6b00643a1c0f,0x61005b3a1c0e,0x5d00573b1c0d,0x52004d3b1c0c,0x4600423b1c0b,0x3900353b1c0a,0x2800263b1c09,0x1900123b1c08,0x2600243c1c08,0x12000d3c1c07,0xa00073c1c06,0x100013d1c05,0x3d1c04,0x3d1c03,0x3f1a00,0x401a00,0xe000e401a01,0x260026411a02,0x2e002d411a03,0x3d003c421a04,0x440043421a05,0x510050431a06,0x580056431a07,0x640061441a08,0x6f006c451a09,0x75007145190a,0x79007546190a,0x80007b46190b,0x8a008447190c,0x90008a47190d,0x93008d48190d,0x9a009248190e,0xa3009a49190f,0xad00a24a1910,0xb600aa4b1911,0xbd00af4b1912,0xc600b74c1913,0xce00be4d1914,0xcd00bc4d1814,0xd600c34e1815,0xdd00c84e1816,0xdf00c94f1816,0xe500ce4f1817]
  | 10 => #[0xe700d0501817,0xee00d4501818,0xf000d6511818,0xf700da511819,0xff00df52181a,0x10800e553181b,0x10d00e553171c,0x10e00e654171c,0x11500ea54171d,0x11d00ee55171e,0x12400f155171f,0x12200ed55161f,0x12100eb54161f,0x11f00ea53161f,0x11800e853161e,0x11600e453151e,0x11500e252151e,0x10e00e052151d,0x10c00df51151d,0x10400da50151c,0x10200d94f151c,0xfc00d64f151b,0xf800d14e141b,0xf100cd4e141a,0xef00cc4d141a,0xe900c84d1419,0xe700c74c1419,0xe000c34c1418,0xde00c14b1418,0xd800bd4b1417,0xd600bb4a1417,0xcf00b74a1416,0xc600b1491415,0xc500ae491315,0xbc00a8481314,0xb500a3481313,0xb300a1471313,0xac009c471312,0xa9009a461312,0xa30095461311,0x99008d451310,0x93008845130f,0x89007f44130e,0x82007a44130d,0x81007844120d,0x77006f43120c,0x70006a43120b,0x65006042120a,0x5e0059421209,0x570053421208,0x51004e411208,0x4a0047411207,0x420040411206,0x401100,0x3f1100,0x3f1101,0x3f1001,0x3f1002,0x3f1003,0x1500143f1004,0x2300213f1005,0x2e002c3f1006,0x3800353f1007,0x41003e3f1008]
  | 11 => #[0x5a005440100a,0x60005a400f0b,0x680060400f0c,0x6f0066400f0d,0x7a006f410f0e,0x810074410f0f,0x88007a410f10,0x8b007d420f10,0x920082420f11,0x970084420e12,0x9a0086430e12,0xa0008b430e13,0xa7008f430e14,0xaa0091440e14,0xb00095440e15,0xb9009a450e16,0xbf009e450e17,0xbf009b460d17,0xc6009d460d18,0xc8009f470d18,0xce00a1470d19,0xd000a2480d19,0xd600a4480d1a,0xd800a6490d1a,0xde00a7490d1b,0xe000a84a0d1b,0xe300a24a0c1c,0xe500a34b0c1c,0xeb00a44b0c1d,0xed00a44c0c1d,0xef00a54d0c1d,0xf500a54d0c1e,0xf600a64e0c1e,0xf5009c4f0b1e,0xfa009c4f0b1f,0xfc009c500b1f,0xfd009d510b1f,0xf90091510a1f,0xfb0091520a1f,0xfd0091530a1f,0xf80091530a1e,0xf3008c53091e,0xee008c53091d,0xea008c53091c,0xe8008852091c,0xe3008852081c,0xdf008852081b,0xda008852081a,0xd30084510819,0xcf0084510818,0xcc0081500818,0xc80081500817,0xc40081500717,0xc00081500716,0xbd007c4f0716,0xb9007c4f0715,0xb200784e0714,0xab00744d0713,0xa600744d0712,0xa0006f4c0612,0x9c006f4c0611,0x99006a4b0611,0x95006a4b0610,0x8d00654a060f]
  | 12 => #[0x8900654a060e,0x86006049060e,0x81006049060d,0x79005e48060c,0x77005b48050c,0x6f005547050b,0x6b005547050a,0x62004f460509,0x59004c450508,0x55004b450507,0x500047440507,0x4c0045440506,0x270025410403,0x400400,0x3f0400,0x3f0300,0x3e0300,0x3e0301,0x3d0302,0x3c0303,0x3c0304,0x3c0305,0x3b0305,0x3b0306,0x3a0307,0x3a0208,0x390209,0x39020a,0x38020b,0x38020c,0x38020d,0x37020e,0x37010e,0x37010f,0x370110,0x360111,0x360112,0x360113,0x360014,0x360015,0x360016,0x360017,0x360018,0x370019,0x37001a,0x37001b,0x38001b,0x38001c,0x39001c,0x39001d,0x79002041011f,0x7b002d42011f,0x7b003743011e,0x7c004044011e,0x7b004044011d,0x99004845021d,0x99004f46021c,0x96004f46021b,0x98005547021b,0xa3005547031a,0xa00055470319,0xa2005b480319,0x9e005b480318,0x9b005b480317]
  | 13 => #[0x97005b480316,0x9a005b480415,0x96005b480414,0x92005b480413,0x8d005b480412,0x89005b480411,0x820055470410,0x860055470510,0x81005547050f,0x7c005547050e,0x78005547050d,0x74005046050d,0x70005046050c,0x6b005046050b,0x62004e45050a,0x64005545060a,0x600053450609,0x56004c440608,0x51004a440607,0x470041430606,0x42003e430605,0x360034420604,0x320030420603,0x230023410702,0x200020410701,0xb000b400701,0x400700,0x3f0700,0x3e0700,0x3e0701,0x3d0702,0x3d0802,0x3c0803,0x3c0804,0x3b0804,0x3b0805,0x3a0806,0x390807,0x390808,0x380808,0x380809,0x37080a,0x37090a,0x36090b,0x36090c,0x35090c,0x35090d,0x34090d,0x34090e,0x34090f,0x33090f,0x330910,0x320a10,0x320a11,0x310a12,0x18000b310a13,0x300a13,0x210011300a14,0x2f0a14,0x2900172f0a15,0x30001c2e0a16,0x4900312e0b17,0x3f00292d0b17,0x4e00352d0b18]
  | 14 => #[0x45002d2c0b18,0x5400392c0b19,0x5a003c2b0b1a,0x6500462a0c1b,0x72004f2a0c1c,0x7d00572a0c1d,0x88005e2a0c1e,0x8d00652a0d1e,0x97006c2a0d1f,0x9b006f2b0d1f,0xa000732c0d1f,0xa400792c0e1f,0xa9007c2d0e1f,0xad00802e0e1f,0xac00832f0f1e,0xb00086300f1e,0xb30089310f1e,0xab0084310f1d,0xaf0087320f1d,0xaa0085330f1c,0xad008a33101c,0xa9008734101b,0xad008b35101b,0xa4008535101a,0xa8008936101a,0xa00083361019,0xa40087371019,0x9b0081371018,0xa00085381018,0x97007f381017,0x9c0083391017,0x960080391116,0x9a00843a1116,0x92007e3a1115,0x8e007c3b1114,0x8600763b1113,0x8b007a3c1113,0x8300743c1112,0x8000723d1111,0x78006c3d1110,0x79006e3d1210,0x7100673d120f,0x77006c3e120f,0x6f00663e120e,0x66005f3e120d,0x65005e3f120c,0x5d00573f120b,0x54004f3f120a,0x4d0049401308,0x440042401307,0x3c003a401306,0x3f1400,0x3f1401,0x3e1402,0x3e1403,0x3e1404,0x3d1405,0x3d1406,0x3c1407,0x1c00193c1408,0x1e001a3b1509,0x30002c3b150a,0x32002e3a150b,0x35003039150c]
  | 15 => #[0x44003d39150d,0x48004038150e,0x54004c38150f,0x4c004337150f,0x58004f371510,0x500047361510,0x5d0052361511,0x57004d351611,0x630058351612,0x5c0051341612,0x68005c341613,0x6e0060331614,0x79006a331615,0x730064321615,0x7e006e321616,0x790068311616,0x840072311617,0x7e006c301617,0x8400712f1618,0x8a00752e1619,0x8d00782e1719,0x93007d2d171a,0x9900812c171b,0x94007d2b171b,0x9f00862b171c,0x9b00812a171c,0xa6008a2a171d,0xa1008629171d,0xb6009628181f,0xb8009a28191f,0xae009128191e,0xa2008828191d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x9700812a1a1b,0x9c00862b1a1b,0x90007c2b1a1a,0x8400722b1a19,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x69005c2f1a15,0x620056301a14,0x5c0051311a13,0x57004e321b12,0x510048331b11,0x4a0043341b10,0x390033341b0f,0x44003d351b0f,0x32002c351b0e,0x3e0038361b0e,0x2b0026361b0d,0x27001f371b0c,0x220019381b0b,0x1e0015381b0a,0x1e0015391b0a,0x180012391b09,0x1800123a1b09,0x12000d3a1b08,0xc00083a1b07,0x400033b1b06]
  | 16 => #[0x3c1b05,0x3d1b04,0x3e1c02,0x3e1c01,0x3f1c00,0x401c00,0xe000e401c01,0x190019401c02,0x2e002e411c03,0x360035411c04,0x3e003d411c05,0x470045411c06,0x4f004d411c07,0x540052421c07,0x5c0059421c08,0x640061421c09,0x6b0068421c0a,0x8b0084421d0e,0x93008b421d0f,0x9b0092421d10,0x98008f411d10,0xa00096411d11,0xa7009d411d12,0xaf00a3411d13,0xad00a1401d13,0xb500a7401d14,0xbd00ae401d15,0xb900aa3f1d15,0xc100b13f1d16,0xc900b73f1d17,0xc600b43e1d17,0xce00ba3e1d18,0xec00cf371e1e,0xe900cc361e1e,0xe600c9351e1e,0xef00d0351e1f,0xec00cd341e1f,0xe900ca331e1f,0xe600c8321e1f,0xe300c5311e1f,0xe000c2301e1f,0x10a00ec4c1d1c,0x11200f04c1d1d,0x11000ef4b1d1d,0x11700f44b1d1e,0x11600f24a1d1e,0x11d00f74a1d1f,0x11c00f5491d1f,0x11a00f4481d1f,0x11800f3471d1f,0xfd00dd411c1d,0xfb00db401c1d,0xf300d6401c1c,0xf000d33f1c1c,0xe800ce3f1c1b,0xe500cb3e1c1b,0xdd00c53e1c1a,0xc900b53d1c18,0xc600b23c1c18,0xbd00ac3c1c17,0xb500a53c1c16,0xb100a13b1c16,0xa8009a3b1c15,0x88007d3a1b12]
  | 17 => #[0x83007a3b1b11,0x74006c3a1b10,0x6a00633a1b0f,0x6000593a1b0e,0x5c00563b1b0d,0x51004c3b1b0c,0x4500413b1b0b,0x3800343b1b0a,0x2700243b1b09,0x12000d3b1b08,0x2500233c1b08,0xc00083c1b07,0x400033c1b06,0x3d1b05,0x3e1a02,0x3e1a01,0x200020411b01,0x4b004a431b05,0x5e005b441b07,0x690066451b08,0x84007f471b0b,0x9e0096491a0e,0xa7009e4a1a0f,0xb000a64b1a10,0xc000b34c1a12,0xc900ba4d1a13,0xd200c24e1a14,0xea00d4501a17,0xfa00de521919,0x11e00f054181e,0x12400f354181f,0x11f00ed52171f,0x11700e951171e,0x10e00e550171d,0x10d00e34f171d,0x10b00e04f161d,0x10200db4e161c,0xfa00d64d161b,0xf100d14c161a,0xe800cb4b1619,0xdf00c54a1618,0xd600bf491617,0xd500bc491517,0xcc00b6481516,0xc500b1481515,0xc300af471515,0xbc00aa471514,0xb300a3461513,0xa9009b451512,0xa20096451511,0xa00093441511,0x99008d441510,0x91008644140f,0x8e008343140f,0x86007e43140e,0x7f007843140d,0x75006e42140c,0x6d006842140b,0x62005d41140a,0x5a0056411409,0x450043401407,0x330032401205,0x3c003a401206,0x440041401207]
  | 18 => #[0x4c0049401208,0x540050401209,0x53004f401109,0x5f005a41110a,0x67006041110b,0x6e006741110c,0x75006d41110d,0x79007042110d,0x80007642110e,0x87007b42110f,0x910084431110,0x960087431011,0x990089441011,0xa0008e441012,0xa90095451013,0xb00099451014,0xb900a0461015,0xbf00a4461016,0xc200a6471016,0xc800a9471017,0xca00ab481017,0xcf00aa480f18,0xd100ac490f18,0xd700af490f19,0xd900b04a0f19,0xdf00b34a0f1a,0xe100b44b0f1a,0xe800b64b0f1b,0xea00b74c0f1b,0xf000b94c0f1c,0xf200ba4d0f1c,0xef00b44d0e1c,0xf700b64e0e1d,0xf900b64f0e1d,0xff00b74f0e1e,0x10000b8500e1e,0xfd00b0500d1e,0x10800b1530d1f,0x10600a7540c1f,0x10100a7540c1e,0xfd009d540b1e,0xf8009d540b1d,0xec009c530b1b,0xe80091530a1b,0xdc0091520a19,0x9700754a0810,0x6b006046080a,0x610056450709,0x480043430706,0x3e0602,0x3d0503,0x3b0507,0x3a0509,0x3a0409,0x39040b,0x39040c,0x38040e,0x38040f,0x38030f,0x380310,0x1b0009380311,0x2b0011380312,0x360017380313,0x40001c380314]
  | 19 => #[0x490020380315,0x410015380216,0x490017380217,0x500019380218,0x5d001d390219,0x63001e39021a,0x4a000d39011a,0x55000f3a011b,0x59000f3a011c,0x5e00103b011c,0x6600103c011d,0x3c001d,0x3d001d,0x3d001e,0x3e001e,0x3f001e,0x37003743001f,0x40004044001f,0x48004845001f,0x48004845001e,0x4f004f46001e,0x55005547001d,0x5b005b48001d,0x5b005b48001c,0x5b005b48001b,0x60006049001b,0x60006049001a,0x600060490019,0x7e0060490119,0x7d0060490118,0x7f00654a0118,0x7e00654a0117,0x7d00654a0116,0x7c00654a0115,0x7a0060490115,0x890060490214,0x860060490213,0x830060490212,0x800060490211,0x7a005b480210,0x77005b48020f,0x7d005b48030f,0x79005b48030e,0x6e005547030c,0x62004f46030a,0x560048450308,0x4b0040440406,0x3c0038430404,0x5300342c091a,0x5900362b091b,0x60003e2b0a1b,0x6c00472b0a1c,0x77004e2b0a1d,0x8100542b0a1e,0x8c00602c0b1e,0x9a00692d0b1f,0x9f006c2e0b1f,0xa800772f0c1f,0xac007a300c1f,0xa80078310c1e,0xb00081320d1e,0xb40084330d1e,0xab0080330d1d,0xaf0083340d1d]
  | 20 => #[0xab0082350d1c,0xaf0085360d1c,0xa70080360d1b,0xaa0085360e1b,0xae0089370e1b,0xa60084370e1a,0xaa0087380e1a,0xa30082380e19,0xa70086390e19,0x9f0081390e18,0xa300843a0e18,0x9e00833a0f17,0xa200873b0f17,0x9a00823b0f16,0x9700803c0f15,0x8f007b3c0f14,0x94007f3d0f14,0x8c00793d0f13,0x8900783e0f12,0x8400753e1011,0x7c006f3e1010,0x8100743f1010,0x7a006e3f100f,0x7200683f100e,0x6a00623f100d,0x70006740100d,0x69006140100c,0x61005b40100b,0x52004e401009,0x3e1201,0x3d1204,0x3c1306,0x3b1307,0x3b1308,0x1b00173a130a,0x1e001939130b,0x22001c38130c,0x35002e38130d,0x39003237130e,0x48003f37130f,0x40003836140f,0x45003c351410,0x4a0040341411,0x500044331412,0x5d0050331413,0x630054321414,0x680059311415,0x6e005d301416,0x7600642f1517,0x7c00692e1518,0x82006d2d1519,0x8900722c151a,0x83006d2b151a,0x8a00712a151b,0x95007a2a151c,0x93007a29161c,0x9a007e28161d,0x8500712c1819,0x7a006a2e1917,0x7400652f1916,0x6d0060301915,0x67005b311914,0x610056321913,0x5b0051331912]
  | 21 => #[0x55004c341911,0x370031371a0d,0x31002d381a0c,0xc00083b1a08,0x500033b1a07,0x3c1a06,0x3d1a05,0x240023401b03,0x570054411b08,0x5f005b411b09,0x670063411b0a,0x6f006a411b0b,0x6f006b411c0b,0x770072411c0c,0x7f0079411c0d,0x870080411c0e,0x84007d401c0e,0x8c0084401c0f,0x94008b401c10,0x9c0092401c11,0xa000953f1c12,0xa8009b3f1c13,0xac009e3e1c14,0xb400a53e1c15,0xb800a83d1c16,0xcb00b63b1c19,0xc700b23a1c19,0xd100bb3a1d1a,0xd700bf391d1b,0xdc00c2381d1c,0xd900bf371d1c,0xdf00c3361d1d,0xdb00c0351d1d,0xe100c4341d1e,0xde00c1331d1e,0xdb00bc2f1d1f,0xd700b92e1d1f,0xca00af2d1d1e,0xcc00b12d1e1e,0xc200a92d1e1d,0xbe00a52c1e1d,0xb3009d2c1e1c,0xa900942c1e1b,0xad00982d1e1b,0xa2008f2d1e1a,0x9700852d1e19,0x8b007b2d1e18,0x8400762e1e17,0x78006b2e1e16,0x7100652f1e15,0x5c0052301e13,0x5f005d441e07,0x8d0088471e0c,0x9e0097481e0e,0xae00a5491e10,0xb500ab491e11,0xbf00b34a1e12,0xc600b94a1e13,0xcd00bf4a1e14,0xd600c74b1e15,0xdd00cc4b1e16,0xe500d24b1e17,0xec00d74b1e18,0xf300dd4b1e19]
  | 22 => #[0xfb00e24b1e1a,0x10200e74b1e1b,0x10800eb4a1e1c,0x11000f04a1e1d,0x10e00ee491e1d,0x11600f3491e1e,0x11400f2481e1e,0x11700f3451e1f,0x11500f1441e1f,0x11200ed431d1f,0x11000ec421d1f,0x10e00ea411d1f,0x10600e5411d1e,0x10400e3401d1e,0x10200e13f1d1e,0xfa00db3f1d1d,0xf700d93e1d1d,0xec00d03d1d1c,0xe300ca3d1d1b,0xd500be3b1d1a,0xcc00b83b1d19,0xc300b13b1d18,0xc000ad3a1d18,0xb700a63a1d17,0xae009f3a1d16,0xa10093391d15,0x98008c391d14,0x97008a391c14,0x8d0082391c13,0x84007a391c12,0x7a0071391c11,0x700068391c10,0x65005e391c0f,0x5a0053391c0e,0x4e0048391c0d,0x5600503a1c0d,0x4a00453a1c0c,0x3c00383a1c0b,0x2c00283a1c0a,0x12000d3b1c07,0x100013c1c05,0x3c1c04,0x3d1b02,0x200020411a01,0x4a0049431a05,0x5d005b441a07,0x680066451a08,0x83007e47190b,0x9d009549190e,0xa6009d4a190f,0xaf00a54b1910,0xbf00b24c1912,0xc800b94d1913,0xcf00be4e1814,0xf800db521819,0x11c00ed54171e,0x11d00e952161f,0x11700e752161e,0x11300e151151e,0x10b00dd50151d,0x10900dc4f151d,0x10000d84e151c,0xf800d34d151b,0xf600cf4d141b]
  | 23 => #[0xee00ca4c141a,0xe500c54b1419,0xdc00bf4a1418,0xd300ba491417,0xcb00b3481416,0xc400af481415,0xc000aa471315,0xb900a6471314,0xb0009f461313,0xa70097451312,0xa00092451311,0x9d0090441311,0x96008a441310,0x90008544130f,0x8c008243130f,0x85007c43130e,0x7f007643130d,0x7e007543120d,0x73006c42120c,0x6c006642120b,0x60005b41120a,0x590055411209,0x320030401005,0x3a0038401006,0x430040401007,0x4a0047401008,0x5f005941100a,0x65005e410f0b,0x6c0064410f0c,0x730069410f0d,0x77006d420f0d,0x7d0072420f0e,0x840078420f0f,0x8e0080430f10,0x950084430f11,0x980087440f11,0x9d0089440e12,0xa6008f450e13,0xac0093450e14,0xb50099460e15,0xbb009c460e16,0xbe009e470e16,0xc400a1470e17,0xc2009c470d17,0xc4009e480d17,0xca00a0480d18,0xcc00a2490d18,0xd200a4490d19,0xd400a54a0d19,0xda00a74a0d1a,0xdc00a84b0d1a,0xe200a94b0d1b,0xe400aa4c0d1b,0xe700a44c0c1c,0xe900a44d0c1c,0xf100a54e0c1d,0xf200a64f0c1d,0xf800a64f0c1e,0xfa00a6500c1e,0xf6009c500b1e,0xff009d520b1f,0x101009d530b1f,0xfe0091540a1f,0xf90091540a1e]
  | 24 => #[0xf5009054091e,0xf0009054091d,0xe5008c53081c,0xe1008c53081b,0xd50088520819,0xa3006f4c0712,0x9200654a0610,0x67005046050a,0x5e004d450509,0x46003f430506,0x3e0302,0x3d0303,0x3b0307,0x3a0209,0x39020b,0x39020c,0x38020e,0x38010e,0x38010f,0x380110,0x380111,0x380112,0x380113,0x380014,0x380015,0x380016,0x380017,0x380018,0x390019,0x39001a,0x3a001b,0x3a001c,0x3b001c,0x7d004044011f,0x7f004845011f,0x7e004845011e,0x7f004f46011e,0x7f005547011d,0x9d005547021d,0x9f005b48021d,0x9d005b48021c,0x9a005b48021b,0x9c006049021b,0xa8006049031a,0xa40060490319,0xa10060490318,0xa300654a0318,0xa000654a0317,0x9c00654a0316,0x9f00654a0415,0x9d0060490415,0x990060490414,0x940060490413,0x900060490412,0x8c0060490411,0x85005b480410,0x89005b480510,0x84005b48050f,0x80005b48050e,0x73005547050c,0x69005846060a,0x5b0051450608,0x4d0047440606,0x3e003b430604]
  | 25 => #[0x6100422c0b1a,0x6c004c2b0c1b,0x7800542b0c1c,0x82005c2b0c1d,0x8d00632b0c1e,0x9200692b0d1e,0x96006d2c0d1e,0xa400762d0d1f,0xa8007a2e0d1f,0xb100832f0e1f,0xb50086300e1f,0xb7008c320f1e,0xbb0090330f1e,0xb3008a330f1d,0xb6008e340f1d,0xb2008c350f1c,0xb9009436101c,0xb1008e36101b,0xb4009237101b,0xac008c37101a,0xb0009038101a,0xa8008a381019,0xac008e391019,0xa40089391018,0xa8008c3a1018,0xa000873a1017,0xa4008a3b1017,0x9f00883b1116,0x9b00863c1115,0x9300803c1114,0x9800853d1114,0x90007f3d1113,0x8d007d3e1112,0x8500773e1111,0x7d00713e1110,0x8400783f1210,0x7c00723f120f,0x75006b3f120e,0x6d00653f120d,0x73006a40120d,0x6b006440120c,0x63005d40120b,0x5c005740120a,0x3e1401,0x3d1404,0x3c1406,0x3b1407,0x3b1408,0x20001c3a150a,0x23001e39150b,0x27002238150c,0x39003338150d,0x3e003637150e,0x42003a36150f,0x47003e351510,0x55004b351511,0x4f0045341611,0x55004a331612,0x620055331613,0x67005a321614,0x6d005e311615,0x730063301616,0x7900672f1617,0x7f006c2e1618]
  | 26 => #[0x8500702d1619,0x8800732d1719,0x8e00782c171a,0x8900732b171a,0x9000782a171b,0x96007d29171c,0x9d008228171d,0x7c006c2e1a17,0x7600672f1a16,0x6f0062301a15,0x69005d311a14,0x630058321a13,0x5f0055331b12,0x590050341b11,0x380033371b0d,0x33002e381b0c,0xc00083b1b07,0x240023401c03,0x570055411c08,0x5f005c411c09,0x670064411c0a,0x880081411d0e,0x85007e401d0e,0x8d0085401d0f,0x95008c401d10,0x9d0093401d11,0xa100963f1d12,0xa9009d3f1d13,0xad00a03e1d14,0xb500a73e1d15,0xba00aa3d1d16,0xc900b43a1d19,0xe300c6341e1e,0xe000c4331e1e,0xdd00bf2f1e1f,0xd900bc2e1e1f,0x10700e94a1d1c,0x10e00ed4a1d1d,0x10c00ec491d1d,0x11400f1491d1e,0x11200ef481d1e,0xf800d93f1c1d,0xf500d63e1c1d,0xea00ce3d1c1c,0xe200c83d1c1b,0xdf00c53c1c1b,0xd600bf3c1c1a,0xd300bc3b1c1a,0xc200af3b1c18,0xbe00ab3a1c18,0xb600a43a1c17,0xad009d3a1c16,0xa00092391c15,0x820078391b12,0x79006f391b11,0x6e0066391b10,0x64005d391b0f,0x590052391b0e,0x4c0047391b0d,0x55004f3a1b0d,0x4800443a1b0c,0x3b00373a1b0b,0x2a00273a1b0a,0x3c1b04]
  | 27 => #[0x3d1a02,0x3f1700,0x401700,0xe000d401701,0x260026411702,0x2d002d411703,0x3d003c421704,0x440042421705,0x50004f431706,0x570055431707,0x630060441708,0x62005f441608,0x6d0069451609,0x74006f45160a,0x77007346160a,0x7e007846160b,0x88008147160c,0x8e008747160d,0x91008a48160d,0x98008f48160e,0xa1009749160f,0xaa009f4a1610,0xb300a64b1611,0xb900ab4b1612,0xb800a94b1512,0xc100b04c1513,0xca00b74d1514,0xd200bd4e1515,0xd900c14e1516,0xdb00c34f1516,0xe100c74f1517,0xe300c9501517,0xea00cc501518,0xec00ce511518,0xf000ce511419,0xf900d352141a,0x10100d753141b,0x10700da53141c,0x10900db54141c,0x10f00de54141d,0x11700e155141e,0x11500dc55131e,0x11c00de55131f,0x11900d855121f,0x11800d754121f,0x11600d753121f,0x11000d553121e,0x10c00ce52111e,0x10500cd52111d,0x10400cc51111d,0xfc00c950111c,0xfa00c84f111c,0xf400c54f111b,0xf200c44e111b,0xec00c24e111a,0xe900bd4e101a,0xe800bc4d101a,0xe100b94d1019,0xdf00b84c1019,0xd900b54c1018,0xd700b34b1018,0xd100b04b1017,0xcf00af4a1017,0xc800ab4a1016]
  | 28 => #[0xc000a6491015,0xbe00a2490f15,0xb5009d480f14,0xaf0099480f13,0xad0097470f13,0xa60093470f12,0xa40091460f12,0x9d008c460f11,0x940085450f10,0x8e0081450f0f,0x830077440e0e,0x7d0072440e0d,0x73006a430e0c,0x6c0065430e0b,0x61005b420e0a,0x5b0055420e09,0x540050420e08,0x4e004a410e08,0x470044410e07,0x40003d410d06,0x30002e400d05,0x280027400d04,0x1f001f400d03,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0c00,0x3f0c01,0x3f0c02,0x3f0c03,0x11000f3f0c04,0x1f001d3f0c05,0x2a00283f0c06,0x3400313f0c07,0x3c00373f0b08,0x44003e3f0b09,0x54004d400b0a,0x5b0053400b0b,0x620058400b0c,0x69005d400b0d,0x740066410b0e,0x7a006a410b0f,0x7f006b410a10,0x82006e420a10,0x890072420a11,0x8f0075420a12,0x920077430a12,0x98007a430a13,0x9e007d430a14,0xa1007f440a14,0xa70081440a15,0xa4007b440915,0xac007e450916,0xb2007f450917,0xb40080460917,0xba0081460918,0xbc0082470918,0xc20082470919,0xc40083480919,0xca008448091a,0xc8007949081a,0xcd007949081b,0xcf00794a081b]
  | 29 => #[0xd400794a081c,0xd600794b081c,0xdb00794b081d,0xdd00794c081d,0xda00744d071d,0xdf00744d071e,0xe000784e071e,0xe2007c4f071e,0xe7007c4f071f,0xe8008150071f,0xe2008150061f,0xe3008451061f,0xe5008852061f,0xdd008852051f,0xdf008c53051f,0xdb008c53051e,0xd8008c53051d,0xcf008c53041d,0xcc008c53041c,0xca008852041c,0xc7008852041b,0xb9008852031a,0xb50084510319,0xb20084510318,0xb00081500318,0xad0081500317,0xaa0081500316,0xa8007c4f0316,0xa5007c4f0315,0x9b007c4f0215,0x9600784e0214,0x9100744d0213,0x8e00744d0212,0x8c006f4c0212,0x89006f4c0211,0x86006a4b0211,0x83006a4b0210,0x77006a4b0110,0x7200654a010f,0x7100654a010e,0x6d006049010e,0x6b006049010d,0x66005b48010c,0x60005547010b,0x5d005547010a,0x4f004f460009,0x480048450008,0x480048450007,0x400040440007,0x400040440006,0x370037430005,0x2d002d420004,0x2d002d420003,0x200020410003,0x200020410002,0x200020410001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3c0005]
  | 30 => #[0x3b0005,0x3b0006,0x3a0007,0x3a0008,0x390009,0x39000a,0x38000b,0x38000c,0x38000d,0x37000e,0x37000f,0x370010,0x360011,0x360012,0x360013,0x5d00103a011d,0x6000103a011e,0x6400103b011e,0x6900113c011e,0x8700213c021f,0x8b00213d021f,0x8e00223e021f,0x9200223f021f,0x95002240021f,0xa6003240031f,0xa8003241031f,0xaa003242031f,0xa9003743031e,0xab004044031e,0xb7004144041e,0xb2004144041d,0xb5004845041d,0xb3004f46041c,0xae004f46041b,0xb8005547051b,0xb4005547051a,0xaf0055470519,0xb2005b480519,0xad005b480518,0xa9005b480517,0xae005e480617,0xa9005e480616,0xa4005e480615,0x9f005e480614,0x9a005e480613,0x95005e480612,0x99006b480712,0x94006a480711,0x8b0069470710,0x86006847070f,0x81006647070e,0x7c006547070d,0x79006346070d,0x74006146070c,0x6f005f46070b,0x71006346080b,0x67005c45080a,0x620059450809,0x580051440808,0x53004e440807,0x490045430806,0x440041430805,0x380036420904,0x330032420903]
  | 31 => #[0x240023410902,0x200020410901,0xc000b400901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a08,0x380b09,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350b0d,0x340b0d,0x340b0e,0x340b0f,0x330b0f,0x330b10,0x320c10,0x320c11,0x310c12,0x2b001c310c13,0x17000b300c13,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x54003e2e0d17,0x4b00362d0d17,0x5900412d0d18,0x51003a2c0d18,0x5f00452c0d19,0x6500492b0d1a,0x6b004d2a0d1b,0x7000522a0e1b,0x7c005b2a0e1c,0x8700632a0e1d,0x91006b2a0e1e,0x9600702a0f1e,0xa000772a0f1f,0xa4007b2b0f1f,0xa8007e2c0f1f,0xac00842c101f,0xb000872d101f,0xb4008a2e101f,0xaf00882f101e,0xb3008b30101e,0xb6009030111e,0xba009331111e,0xb1008d31111d,0xb5009032111d,0xb0008e33111c,0xab008c34111b,0xaf008f35111b]
  | 32 => #[0xa7008935111a,0xab008d36111a,0xad009036121a,0xa5008a361219,0xa9008e371219,0xa00088371218,0xa5008c381218,0x9c0085381217,0xa00089391217,0x980083391216,0x9c00873a1216,0x9400813a1215,0x9200813b1314,0x8a007b3b1313,0x8f007f3c1313,0x8600783c1312,0x8300773d1311,0x7b00703d1310,0x7200693d130f,0x78006e3e130f,0x7000673e130e,0x6800603e130d,0x6700603f140c,0x5f00593f140b,0x5600523f140a,0x4d004a3f1409,0x4d004a401408,0x3d003b401406,0x340033401405,0x2b002a401404,0x220021401403,0x180018401402,0x180018401502,0xd000d401501,0x401500,0x3f1500,0x3f1501,0x3e1502,0x3e1503,0x3e1504,0x3d1505,0x3d1506,0x3d1606,0x3c1607,0x1f001c3c1608,0x20001c3b1609,0x31002e3b160a,0x34002f3a160b,0x37003239160c,0x45003f39160d,0x49004238160e,0x56004d38160f,0x4e004537160f,0x5a0051371610,0x54004b361710,0x600056361711,0x59004f351711,0x65005a351712,0x5e0053341712,0x6a005e341713,0x700062331714,0x7b006c331715,0x750067321715,0x800070321716]
  | 33 => #[0x7b006b311716,0x860074311717,0x81006f301717,0x8700742f1718,0x8f007b2e1819,0x9500802d181a,0x9c00842c181b,0xa200892b181c,0xa8008d2a181d,0xb00094281a1e,0xa5008c281a1d,0xa90090291a1d,0x9e0086291a1c,0xa2008b2a1a1c,0x7200642e1b16,0x6b005e2f1b15,0x640059301b14,0x5e0053311b13,0xc300aa2e1d1d,0xb900a22e1d1c,0xaf00992e1d1b,0xa400912e1d1a,0x9900872e1d19,0x8e007e2e1d18,0x8700782f1d17,0x7c006e2f1d16,0x750069301d15,0x68005d301d14,0x610057311d13,0x53004a311d12,0x4c0044321d11,0x400033321d10,0x45003d331d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026361d0c,0x2e0022361d0b,0x2e0022371d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d03,0x3d1d02,0x3e1d01,0x3f1d00,0x401d00,0x200020411d01,0x270027411d02,0x310030421d02,0x370036421d03,0x3e003d421d04,0x440044431c04,0x4b004a431c05,0x570056441c06,0x620060451c07,0x690066451c08,0x740071461c09]
  | 34 => #[0x7a0077461c0a,0x7e007a471c0a,0x850080471c0b,0x8f0089481c0c,0x95008f481c0d,0x9f0098491c0e,0xa6009e491c0f,0xa800a04a1c0f,0xaf00a64a1c10,0xb600ab4a1c11,0xbf00b34b1c12,0xc600b94b1c13,0xcd00be4b1c14,0xcf00c04c1c14,0xd600c64c1c15,0xdd00cb4c1c16,0xe400d04c1c17,0xec00d54c1c18,0xf500dc4d1c19,0xf300db4c1c19,0xfa00e04c1c1a,0xfc00e14d1c1a,0xf900dd4c1b1a,0x10000e24c1b1b,0x10700e74c1b1c,0x10e00eb4c1b1d,0x10d00ea4b1b1d,0x11400ee4b1b1e,0x11200ed4a1b1e,0x11a00f14a1b1f,0x11800f0491b1f,0x11700ef481b1f,0x11500ed471b1f,0x11300ec461b1f,0x11000e7451a1f,0x10e00e6441a1f,0x10600e1441a1e,0x10500e0431a1e,0x10300de421a1e,0xf900d8411a1d,0xf700d6401a1d,0xf000d1401a1c,0xed00cf3f1a1c,0xe500c93f1a1b,0xe200c63e1a1b,0xda00c13e1a1a,0xcd00b53d1919,0xc500af3d1918,0xc100ac3c1918,0xb900a63c1917,0xb1009f3c1916,0xad009b3b1916,0xa400953b1915,0x9c008d3b1914,0x9300863b1913,0x8a007f3b1912,0x85007a3a1912,0x8100773b1911,0x7200693a1910,0x67005f3a180f,0x5c00553a180e,0x5900533b180d,0x4e00483b180c,0x42003d3b180b]
  | 35 => #[0x3400303b180a,0x2300203b1809,0x3b1808,0x22001f3c1808,0x3c1807,0x3c1806,0x3d1805,0x3d1804,0x3d1803,0x3e1702,0x3e1701,0x200020411701,0x4a0048431705,0x5c005a441707,0x660063451608,0x81007c47160b,0x9b009249160e,0xa4009a4a160f,0xad00a14b1610,0xbc00ad4c1612,0xbb00ab4c1512,0xc300b24d1513,0xcc00b94e1514,0xf200d0521419,0x11600e054141e,0x11400db54131e,0x11a00dd54131f,0x11400d652121f,0x10e00d452121e,0x10c00d351121e,0x10a00cd51111e,0x10200cb50111d,0x10000ca4f111d,0xf800c64e111c,0xf000c34d111b,0xe800bf4c111a,0xe600ba4c101a,0xdd00b64b1019,0xd500b24a1018,0xcc00ad491017,0xc400a7481016,0xbe00a4481015,0xb9009e470f15,0xb3009b470f14,0xaa0095460f13,0xa1008e450f12,0x9b008a450f11,0x910082440f10,0x8b007e440f0f,0x88007b430f0f,0x800074430e0e,0x79006f430e0d,0x6f0066420e0c,0x680061420e0b,0x5d0057410e0a,0x560051410e09,0x41003e400e07,0x380036400d06,0x30002e400c05,0x380035400c06,0x3f003c400c07,0x460041400b08,0x4d0047400b09,0x590052410b0a]
  | 36 => #[0x600057410b0b,0x67005c410b0c,0x6d0061410b0d,0x710065420b0d,0x780069420b0e,0x7e006e420b0f,0x860071430a10,0x8c0074430a11,0x8f0077440a11,0x95007a440a12,0x9e007f450a13,0xa30081450a14,0xac0085460a15,0xa9007e460915,0xaf007f460916,0xb10080470916,0xb70081470917,0xb90082480917,0xbf0083480918,0xc10083490918,0xc60084490919,0xc800844a0919,0xce00844a091a,0xcc00794b081a,0xd100794b081b,0xd300794c081b,0xd800794c081c,0xda00794d081c,0xdf00794d081d,0xe100794e081d,0xdc00784e071d,0xde007c4f071d,0xe4008150071e,0xea008451071f,0xec008852071f,0xe7008c53061f,0xe0009054051f,0xdd009054051e,0xd9009054051d,0xd0009054041d,0xc8008c53041b,0xb70088520319,0x7400654a0110,0x59004f46010a,0x480048450009,0x370037430006,0x3e0002,0x3d0003,0x3b0007,0x3a0009,0x39000b,0x39000c,0x38000e,0x38000f,0x380010,0x380011,0x380012,0x380013,0x6a00113d011d,0x6c00113d011e,0x7000113e011e,0x7300113f011e,0x97002241021f,0x99002d42021f]
  | 37 => #[0xac003743031f,0xae004044031f,0xb0004845031f,0xad004845031e,0xaf004f46031e,0xbb004f46041e,0xb9005547041d,0xbb005b48041d,0xb7005b48041c,0xb3005b48041b,0xbd006049051b,0xb8006049051a,0xb40060490519,0xaf0060490518,0xb200654a0518,0xad00654a0517,0xb200654a0617,0xae00654a0616,0xa900654a0615,0xa60060490615,0xa20060490614,0x9d0060490613,0x980060490612,0x9b006b490712,0x96006b490711,0x8f006a480710,0x8a006948070f,0x85006848070e,0x78006447070c,0x5d0056450808,0x4e004a440806,0x3f003d430904,0x6c004f2c0d1a,0x7100522b0d1b,0x7600582b0e1b,0x8100602b0e1c,0x8c00682b0e1d,0x96006f2b0e1e,0x9f00782c0f1e,0xad00822d0f1f,0xb100852e0f1f,0xb8008d2f101f,0xbc009130101f,0xb7008e31101e,0xbb009132101e,0xbe009632111e,0xc2009933111e,0xb9009433111d,0xbd009734111d,0xb8009535111c,0xbc009836111c,0xb3009236111b,0xb7009637111b,0xaf009037111a,0xb3009438111a,0xb5009738121a,0xad0092381219,0xb10095391219,0xa9008f391218,0xad00933a1218,0xa5008d3a1217,0xa900913b1217,0xa1008b3b1216,0x9d00893c1215]
  | 38 => #[0x9700853c1314,0x9b008a3d1314,0x9300833d1313,0x9000823e1312,0x88007b3e1311,0x8000753e1310,0x85007a3f1310,0x7e00733f130f,0x76006d3f130e,0x6e00663f130d,0x74006c40130d,0x6d006740140c,0x65006040140b,0x5d005940140a,0x550052401409,0x3e1501,0x3d1504,0x3c1606,0x3b1607,0x3b1608,0x22001e3a160a,0x25002139160b,0x2a002538160c,0x3b003538160d,0x40003937160e,0x44003d36160f,0x520049361610,0x4c0043351710,0x510048341711,0x57004c331712,0x640058331713,0x69005c321714,0x6f0061311715,0x750065301716,0x7b006a2f1717,0x81006f2e1718,0x8a00762d1819,0x90007b2c181a,0x78006a2f1b16,0x710064301b15,0x6b005f311b14,0x65005a321b13,0xc000a62d1d1d,0xbc00a32c1d1d,0xb1009a2c1d1c,0xa700922c1d1b,0xab00952d1d1b,0xa0008c2d1d1a,0x9500832d1d19,0x8900792d1d18,0x8200732e1d17,0x7600682e1d16,0x6f00632f1d15,0x5a0050301d13,0x5e005c441c07,0x8b0086471c0c,0x9c0095481c0e,0xad00a3491c10,0xb400a9491c11,0xbd00b14a1c12,0xc400b74a1c13,0xcb00bc4a1c14,0xd400c44b1c15,0xdb00c94b1c16]
  | 39 => #[0xe200ce4b1c17,0xea00d44b1c18,0xf100d94b1c19,0xf800de4b1c1a,0xf700dc4b1b1a,0xfe00e14b1b1b,0x10400e44a1b1c,0x10b00e84a1b1d,0x10900e7491b1d,0x11100eb491b1e,0x10f00ea481b1e,0x11200ea451b1f,0x11000e9441b1f,0x10e00e8431b1f,0x10c00e5431a1f,0x10b00e3421a1f,0x10900e2411a1f,0x10100dd411a1e,0xff00db401a1e,0xfc00d93f1a1e,0xf500d43f1a1d,0xf200d13e1a1d,0xe700c93d1a1c,0xdf00c43d1a1b,0xdb00c13c1a1b,0xd300bb3c1a1a,0xd000b83b1a1a,0xc600af3b1919,0xbe00a93b1918,0xba00a53a1918,0xb1009f3a1917,0xa900983a1916,0x9c008c391915,0x930085391914,0x89007d391913,0x800075391912,0x76006c391911,0x6c0063391910,0x60005839180f,0x55004e39180e,0x48004239180d,0x51004b3a180d,0x4500403a180c,0x3700333a180b,0x2600223a180a,0x3b1807,0x3c1805,0x3c1804,0x3d1702,0x401400,0xd000d401401,0x260025411402,0x2d002c411403,0x3c003b421404,0x430041421405,0x4f004d431406,0x550053431307,0x61005d441308,0x6b0067451309,0x72006d45130a,0x7c007646130b,0x82007b46130c,0x85007e47130c,0x8c008347130d]
  | 40 => #[0x8f008648130d,0x95008b48130e,0x9b009048130f,0x9e009349130f,0xa30096491210,0xa600984a1210,0xac009d4a1211,0xb500a34b1212,0xbb00a84b1213,0xbd00aa4c1213,0xc400ae4c1214,0xc600b04d1214,0xcc00b44d1215,0xd400b94e1216,0xd300b64e1116,0xd900b94e1117,0xdb00bb4f1117,0xe100be4f1118,0xe300bf501118,0xe900c2501119,0xf100c551111a,0xf700c851111b,0xf900c952111b,0xfd00c552101c,0x10500c753101d,0x10b00c953101e,0x10800c2530f1e,0x10e00c2530f1f,0x10b00ba530e1f,0x10900ba520e1f,0x10800b9510e1f,0x10200b9510e1e,0xf700af500d1d,0xf600af4f0d1d,0xee00ad4e0d1c,0xec00ac4d0d1c,0xe600ab4d0d1b,0xde00a94c0d1a,0xdc00a24c0c1a,0xda00a14b0c1a,0xd400a04b0c19,0xd2009f4a0c19,0xcc009d4a0c18,0xca009c490c18,0xc4009a490c17,0xbc0096480c16,0xb60094480c15,0xb1008d470b15,0xab008a470b14,0xa80088460b14,0xa30086460b13,0x9a0081450b12,0x94007d450b11,0x91007b440b11,0x8b0077440b10,0x850074440b0f,0x810071430b0f,0x79006a430a0e,0x730066430a0d,0x700062420a0d,0x69005e420a0c,0x630059420a0b,0x580050410a0a,0x51004b410a09]
  | 41 => #[0x4b0045410a08,0x4a0044410908,0x3c0038400907,0x350032400906,0x2d002b400905,0x260024400904,0x1e001d400903,0x150014400902,0x3f0800,0x3f0801,0x3f0802,0x3f0803,0x900073f0804,0x1a00183f0805,0x1900163f0705,0x2400203f0706,0x2d00283f0707,0x36002f3f0708,0x3e00363f0709,0x4e004440070a,0x54004840070b,0x5b004c40070c,0x61005040070d,0x5f004b40060d,0x69005141060e,0x6f005341060f,0x740055410610,0x780057420610,0x7e0059420611,0x83005a420612,0x86005b430612,0x88004f430513,0x8d0050430514,0x900050440514,0x950050440515,0x9c0050450516,0xa10050450517,0xa40050460517,0xa2004f460418,0xa40055470418,0xa80055470419,0xab005b480419,0xaf005b48041a,0xb1006049041a,0xb5006049041b,0xb700654a041b,0xb000654a031c,0xb2006a4b031c,0xb5006a4b031d,0xb7006f4c031d,0xb900744d031d,0xbb00744d031e,0xbd00784e031e,0xaa00784e021e,0xac00784e021f,0xad007c4f021f,0xae008150021f,0x84008451011f,0x88008852011f,0x88008852011e,0x88008852001e,0x88008852001d,0x88008852001c,0x84008451001c]
  | 42 => #[0x84008451001b,0x84008451001a,0x810081500019,0x810081500018,0x7c007c4f0018,0x7c007c4f0017,0x7c007c4f0016,0x7800784e0016,0x7800784e0015,0x7400744d0014,0x7400744d0013,0x6f006f4c0013,0x6f006f4c0012,0x6a006a4b0012,0x6a006a4b0011,0x6500654a0010,0x60006049000f,0x60006049000e,0x5b005b48000d,0x5b005b48000c,0x55005547000c,0x55005547000b,0x4f004f46000b,0x4f004f46000a,0x2d002d420005,0x400001,0x3c0104,0x3c0105,0x3b0105,0x3b0106,0x3a0106,0x3a0107,0x3a0108,0x390109,0x39010a,0x38020a,0x37020d,0x37020f,0x360210,0x3f0019360316,0x55002a360417,0x5d002d360418,0x650030360419,0x6b0034370419,0x72003637041a,0x79003737041b,0x87004638051b,0x8d004838051c,0x92004939051c,0x98004a39051d,0x9c004c3a051d,0xaa00593a061e,0xad005a3b061e,0xb1005b3c061e,0xb7005c3c061f,0xba005c3d061f,0xc4006a3e071f,0xc7006a3f071f,0xcb006b40071f,0xcd006b41071f,0xcf006b42071f,0xd4007842081f,0xd1007843081e,0xd3007844081e]
  | 43 => #[0xcd007844081d,0xcf007845081d,0xd4008345091d,0xd1008346091c,0xcb008346091b,0xcd008347091b,0xc7008347091a,0xc5008c470a19,0xc0008b470a18,0xc2008c480a18,0xbc008b480a17,0xb70089480a16,0xb10088480a15,0xae008c480b14,0xa8008a480b13,0xa20087480b12,0x9a0082470b11,0x94007f470b10,0x8e007c470b0f,0x890079470b0e,0x810075460c0d,0x7b0071460c0c,0x76006c460c0b,0x720069450c0b,0x6c0065450c0a,0x660060450c09,0x5c0057440c08,0x560053440c07,0x4b0048430c06,0x4c0049430d06,0x460044430d05,0x3a0038420d04,0x340033420d03,0x2b002a410d03,0x250024410d02,0x200020410d01,0x3e0d00,0x3e0e01,0x3d0e02,0x3c0e03,0x3c0e04,0x3b0e04,0x3b0e05,0x3a0e06,0x390e07,0x390e08,0x380e08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x340f0f,0x330f0f,0x13000b330f10,0x321010,0x24001a321011,0x2d0021311012,0x400032311013,0x340027301013,0x460037301014]
  | 44 => #[0x3c002d2f1014,0x4c003c2f1015,0x5300412e1016,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x7d00612a111b,0x88006a2a111c,0x8c006f2a121c,0x87006a29121c,0x92007329121d,0x9d007b29121e,0xaf008a2a131f,0xb3008e2b131f,0xb700912c131f,0xbb00952d131f,0xbe00992d141f,0xc1009c2e141f,0xb800962e141e,0xbc00992f141e,0xbf009c30141e,0xba009931141d,0xbe009c32141d,0xb5009632141c,0xb8009933141c,0xbb009d33151c,0xb6009a34151b,0xb9009d35151b,0xb1009735151a,0xb4009a36151a,0xac0094361519,0xb00097371519,0xa70091371518,0xab0094381518,0xa2008e381517,0xa60092391517,0xa0008d391616,0x9b008b3a1615,0x9700883b1614,0x8f00813b1613,0x9300853c1613,0x8b007e3c1612,0x87007c3d1611,0x7f00753d1610,0x76006d3d160f,0x7c00733e160f,0x73006c3e160e,0x6c00653e170d,0x6a00643f170c,0x61005c3f170b,0x5800543f170a,0x50004c3f1709,0x4f004c401708,0x470045401707,0x3e003c401706,0x350034401705,0x2c002b401704,0x230022401703,0x190018401702,0x190018401802,0xe000e401801]
  | 45 => #[0x401800,0x3f1800,0x3f1801,0x3e1801,0x3e1802,0x3e1803,0x600043d1806,0x2700243a190a,0x2b002739190b,0x30002b38190c,0x40003a38190d,0x35002f37190d,0x45003e37190e,0x4a004336190f,0x4f0047351910,0x6d0061321914,0x730066311915,0x7b006d301a16,0x8200722f1a17,0x8800772e1a18,0x8f007c2d1a19,0x9500812c1a1a,0xb30097281b1e,0xbd00a0281b1f,0xa7008e281b1d,0xac0092291b1d,0xae0095291c1d,0xa3008c291c1c,0xa700902a1c1c,0x9c00872a1c1b,0xa0008b2b1c1b,0x9500812b1c1a,0x8900772b1c19,0x8e007c2c1c19,0x8200722c1c18,0x8700772d1c18,0x7b006c2d1c17,0x7400662e1c16,0x67005a2e1c15,0x6d00612f1c15,0x5f00542f1c14,0x66005b301c14,0x58004e301c13,0x600055311c13,0x510048311c12,0x590050321c12,0x4a0042321c11,0x52004a331c11,0x43003b331c10,0x3b0035341c0f,0x34002f351c0e,0x310028361c0d,0x2d0021361c0c,0x2d0022371c0c,0x28001e371c0b,0x24001a381c0a,0x2a001f381d0a,0x25001b391d09,0x1f00173a1d08,0x11000c3b1d06,0x700053c1d05,0x3d1d04,0x3e1d02,0xe000e401d01]
  | 46 => #[0x1a0019401d02,0x240024401d03,0x360036411d04,0x3f003e411d05,0x470045411d06,0x4f004d411d07,0x570055411d08,0x60005d411d09,0x680064411d0a,0x70006c411d0b,0x780073411d0c,0x80007a411d0d,0xc200b13d1d17,0xd300bc381d1b,0xd400b62d1d1f,0xc600ab2c1d1e,0x9b00882c1d1a,0x90007e2c1d19,0x8000712e1c17,0x3b0031321c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x28001e361c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c03,0x3d1c02,0x370036421b03,0x440043431b04,0x570055441b06,0x92008b471b0d,0x95008e481b0d,0x9b0094481b0e,0xa2009a481b0f,0xa5009d491b0f,0xac00a2491b10,0xb300a8491b11,0xba00ae491b12,0xbb00af4a1a12,0xc200b44a1a13,0xc900b94a1a14,0xd000bf4a1a15,0xd900c64b1a16,0xe000cb4b1a17,0xe700d04b1a18,0xee00d54b1a19,0xf500d94b1a1a,0xf300d84a1a1a,0xfb00dd4a1a1b,0x10200e14a1a1c,0x10000df4a191c,0x10800e34a191d,0x10600e149191d,0x10d00e649191e,0x10c00e448191e,0x10a00e347191e,0x11100e747191f,0x11000e646191f]
  | 47 => #[0x10e00e445191f,0x10a00e044181f,0x10800de43181f,0x10700dd42181f,0x10500db41181f,0xfd00d741181e,0xfb00d540181e,0xf900d33f181e,0xf100ce3f181d,0xee00cc3e181d,0xe600c73e181c,0xe100c13d171c,0xd900bc3d171b,0xd600b93c171b,0xce00b33c171a,0xcb00b03b171a,0xc200aa3b1719,0xba00a43b1718,0xb600a13a1718,0xae009a3a1717,0xa600943a1716,0xa10090391716,0x990088391715,0x970086391615,0x8e007f391614,0x850077391613,0x7b006f391612,0x720067391611,0x68005e391610,0x5d005539160f,0x52004b39160e,0x42003d3a160c,0x41003b3a150c,0x3a1509,0x3b1508,0x3b1507,0x3b1506,0x3c1506,0x3c1505,0x3c1504,0x3d1503,0x3d1402,0xd000d401001,0x250025411002,0x2c002b411003,0x3b003a421004,0x41003f421005,0x4d004b431006,0x540051431007,0x5f005b441008,0x690064451009,0x6f0068450f0a,0x72006c460f0a,0x780071460f0b,0x820079470f0c,0x88007e470f0d,0x8b0081480f0d,0x910085480f0e,0x9a008c490f0f,0xa200924a0f10,0xa900964b0e11,0xaf00994b0e12,0xb7009e4c0e13,0xc000a34d0e14]
  | 48 => #[0xc800a74e0e15,0xcd00aa4e0e16,0xcf00ab4f0e16,0xd500ad4f0e17,0xd500a9500d17,0xdb00aa500d18,0xdd00ab510d18,0xe200ad510d19,0xea00ae520d1a,0xf100b0530d1b,0xf400a7530c1c,0xf600a7540c1c,0xfb00a7540c1d,0x10200a8550c1e,0xff009d550b1e,0x104009d550b1f,0xf2008852091e,0xed008852091d,0xeb008551091d,0xe4008550091c,0xe200854f091c,0xdd00854f091b,0xd700794e081b,0xd200794e081a,0xd000794d081a,0xcb00794d0819,0xc900794c0819,0xc400794c0818,0xc200794b0818,0xbd00794b0817,0xb7006c4a0717,0xb2006c4a0716,0xaa006c490715,0xa3006b480714,0x9e006b480713,0x9b006a470713,0x96006a470712,0x930069460712,0x8e0068460711,0x8b005d460611,0x82005c450610,0x7d005b45060f,0x75005944060e,0x6f005744060d,0x66005243060c,0x61005043060b,0x54004542050a,0x4f0042420509,0x4a003f420508,0x44003a410508,0x3e0036410507,0x380032410506,0x290025400505,0x220020400504,0x21001e400404,0x1a0018400403,0x120011400402,0x3f0401,0x3f0301,0x3f0302,0x3f0303,0x3f0304,0xc00083f0305,0x1900133f0306]
  | 49 => #[0x23001a3f0307,0x2b001f3f0308,0x3200243f0309,0x2d001b3f0209,0x3f002140020a,0x44002140020b,0x49002140020c,0x4d002140020d,0x57002241020e,0x5c002241020f,0x540020410110,0x58002d420110,0x5c002d420111,0x5f002d420112,0x620037430112,0x650037430113,0x680037430114,0x6b0040440114,0x6d0040440115,0x400040440015,0x480048450016,0x480048450017,0x4f004f460017,0x4f004f460018,0x550055470018,0x5b005b480019,0x5b005b48001a,0x6500654a001b,0x6500654a001c,0x6a006a4b001c,0x6a006a4b001d,0x6f006f4c001d,0x7400744d001d,0x7400744d001e,0x7800784e001e,0x7c007c4f001e,0x7c007c4f001f,0x81008150001f,0x84008451001f,0x88008852001f,0x8c008c53001f,0x8c008c53001e,0x8c008c53001d,0x8c008c53001c,0x88008852001b,0x88008852001a,0x840084510019,0x840084510018,0x840081500118,0x840081500117,0x840081500116,0x83007c4f0116,0x83007c4f0115,0x8100784e0114,0x7f00744d0113,0x7d00654a020f,0x7a00654a020e,0x77006049020e,0x79006049030d,0x71005b48030c,0x6a005547030b,0x66005547030a,0x5e004f460309,0x520048450307]
  | 50 => #[0x490040440306,0x3b0606,0x3a0607,0x3a0608,0x390609,0x39060a,0x38060b,0x38060c,0x38070d,0x37070e,0x12000737070f,0x29001a370710,0x2a001a360711,0x390025360712,0x46002e360713,0x56003d360814,0x600044360815,0x690049360816,0x72004f360817,0x7a0053360818,0x8c0063370919,0x94006637091a,0x9b006a37091b,0x9f006d38091b,0xa6007038091c,0xaa007239091c,0xb6007d390a1d,0xba007f3a0a1d,0xc100813a0a1e,0xc400833b0a1e,0xc700853c0a1e,0xd2008f3c0b1f,0xd500913d0b1f,0xd900923e0b1f,0xdc00943f0b1f,0xdf0095400b1f,0xe4009e410c1f,0xe6009f420c1f,0xe2009f430c1e,0xe4009f440c1e,0xde009e440c1d,0xe300a6450d1d,0xdf00a6460d1c,0xd800a4460d1b,0xda00a5470d1b,0xd400a3470d1a,0xd700a9470e1a,0xd100a7470e19,0xd300a8480e19,0xcc00a6480e18,0xc600a3480e17,0xc000a0480e16,0xba009d480e15,0xa90095480f12,0xa30091480f11,0x9a008b470f10,0x940086470f0f,0x8e0082470f0e,0x89007f47100d,0x86007c46100d,0x7f007746100c,0x79007246100b,0x6f006a45100a,0x590056441007]
  | 51 => #[0x4e004c431106,0x480046431105,0x3b003a421104,0x350034421103,0x250025411102,0x200020411101,0x3e1100,0x3e1101,0x3d1102,0x3d1202,0x3c1203,0x3c1204,0x3b1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381208,0x381209,0x37120a,0x37130a,0x36130b,0x36130c,0x35130c,0x35130d,0x34130d,0x34130e,0x22001a34130f,0x33130f,0x2a0021331310,0x16000e321310,0x320028321311,0x39002e311312,0x4d0041311413,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6e005b2e1417,0x6700552d1417,0x7400602d1418,0x6e005a2c1418,0x7a00652c1419,0x8000692b141a,0xa000832a151d,0xab008b2a151e,0xae008f2a161e,0xb800962a161f,0xbc009a2b161f,0xc0009d2c161f,0xc300a02d161f,0xc600a42d171f,0xca00a72e171f,0xc400a42f171e,0xc700a730171e,0xcb00aa31171e,0xc100a331171d,0xc500a632171d,0xc000a333171c,0xc200a633181c,0xbc00a234181b,0xc000a635181b,0xb7009f35181a]
  | 52 => #[0xbb00a236181a,0xb2009c361819,0xb5009f371819,0xad0098371818,0xb1009c381818,0xa80095381817,0xac0099391817,0xa30092391816,0xa700963a1816,0x9e008f3a1815,0x9a008c3b1814,0x97008b3c1913,0x8f00833c1912,0x8b00813d1911,0x8200793d1910,0x7a00723d190f,0x7f00773e190f,0x76006f3e190e,0x6e00683e190d,0x6b00663f190c,0x63005e3f190b,0x5a00563f190a,0x51004e3f1909,0x50004e401908,0x480046401a07,0x3f003e401a06,0x360035401a05,0x2d002c401a04,0x230023401a03,0x190019401a02,0x3f1a01,0x3e1a03,0x3e1a04,0xc000a3d1a06,0x500033c1a07,0x3f003a391b0c,0x51004a381b0e,0x5d0056381b0f,0x55004e371b0f,0x62005a371b10,0x5a0053361b10,0x67005e361b11,0x600057351b11,0x6c0062351b12,0x65005c341b12,0x710066341b13,0x77006b331b14,0x820075331b15,0x7d006f321b15,0x880079321b16,0x830074311b16,0x8e007e311b17,0x890079301b17,0x8f007e2f1b18,0x9100802f1c18,0x9700852e1c19,0x9e008a2d1c1a,0xa5008f2c1c1b,0xab00942b1c1c,0xb200992a1c1d,0xb5009a281c1e,0xc000a3281c1f,0xb7009d281d1e,0xac0094281d1d]
  | 53 => #[0xb00098291d1d,0xa5008f291d1c,0xa900932a1d1c,0x9e00892a1d1b,0xa2008d2b1d1b,0x9700842b1d1a,0x8b007a2b1d19,0x8400742c1d18,0x7d006e2d1d17,0x5b0052321d12,0x54004c331d11,0x4e0046341d10,0x3d0037341d0f,0x470041351d0f,0x3a0031351d0e,0x41003c361d0e,0x36002a361d0d,0x330026371d0c,0x2e0022381d0b,0x2a001f391d0a,0x25001b3a1d09,0x2e002e411d03,0x550053421d07,0x5c005a421d08,0x640061421d09,0x6c0068421d0a,0x74006f421d0b,0x7b0076421d0c,0x83007d421d0d,0xe300c6381c1d,0xe900ca371c1e,0xe600c7361c1e,0xe300c4351c1e,0xec00cb351c1f,0xe900c8341c1f,0xe500c5331c1f,0xe200c2321c1f,0xdf00c0311c1f,0xdc00bd301c1f,0xcf00b22f1c1e,0xc100a72e1c1d,0xb7009f2e1c1c,0xad00972e1c1b,0xab00942e1b1b,0xa0008c2e1b1a,0x9500832e1b19,0x8a00792e1b18,0x8400742f1b17,0x4f0046311b12,0x48003f321b11,0x35002e321b10,0x410039331b10,0x320026331b0f,0x2e0021341b0e,0x2b001f351b0d,0x27001c361b0c,0x1c0014361a0b,0x1c0014371a0b,0x170010371a0a,0x12000c381a09,0xc0008391a08,0x50003391a07,0x3a1a06,0x3b1a05]
  | 54 => #[0x3c1a04,0x3c1a03,0x3d1a03,0x300030421a02,0x360036421903,0x3d003c421904,0x440043431904,0x4a0049431905,0x560054441906,0x61005f451907,0x680065451908,0x72006f461909,0x7c007847190a,0x8d008748190c,0xac00a14a1810,0xb200a64a1811,0xbc00ae4b1812,0xc200b34b1813,0xc900b84b1814,0xcb00ba4c1814,0xd200bf4c1815,0xd900c44c1816,0xdf00c94c1817,0xe600cd4c1818,0xef00d34d1819,0xed00d24c1819,0xf300d44c171a,0xf500d54d171a,0xfa00d84c171b,0x10100dc4c171c,0x10800df4c171d,0x10600de4b171d,0x10d00e24b171e,0x10b00e04a171e,0x10900dd4a161e,0x11000e04a161f,0x10f00df49161f,0x10d00de48161f,0x10b00dc47161f,0x10a00db46161f,0x10800da45161f,0x10600d645151f,0x10400d544151f,0xfd00d144151e,0xfb00cf43151e,0xf900ce42151e,0xf000c841151d,0xee00c740151d,0xe600c340151c,0xe400bf40141c,0xe100bd3f141c,0xda00b83f141b,0xd600b53e141b,0xcf00b13e141a,0xc400a83d1419,0xbc00a33d1418,0xb800a03c1418,0xb1009a3c1417,0xa900943c1416,0xa3008e3b1316,0x9a00883b1315,0x8100743b1312,0x7c006f3a1312,0x79006c3b1311]
  | 55 => #[0x69005f3a1310,0x6000563a130f,0x53004b3a120e,0x5100493b120d,0x4600403b120c,0x3a00343b120b,0x2b00273b120a,0x1700133b1209,0x3b1208,0x1800153c1208,0x3c1207,0x3c1106,0x3d1105,0x3d1104,0x3d1103,0x3e1102,0x200020411001,0x470046431005,0x63005f451008,0x7c0074470f0b,0x940088490f0e,0x9d008e4a0f0f,0xa500954b0f10,0xb2009b4c0e12,0xba00a04d0e13,0xc200a54e0e14,0xd700af500e17,0xe400ad520d19,0x102009d540b1f,0xf60091520a1e,0xf40091510a1e,0xf0008551091e,0xe9008550091d,0xe700854f091d,0xe000854e091c,0xd900854d091b,0xd500794d081b,0xce00794c081a,0xc700794b0819,0xc000794a0818,0xb80078490817,0xb4006c490717,0xad006c480716,0xa8006b480715,0xa5006b470715,0xa0006b470714,0x980069460713,0x900068450712,0x8b0067450711,0x84005c440611,0x7f005b440610,0x7a005a44060f,0x76005843060f,0x71005643060e,0x6b005543060d,0x62004f42060c,0x5c004c42060b,0x4f004041050a,0x49003d410509,0x370030400507,0x30002b400506,0x260020400305,0x2c0024400306,0x320027400307]
  | 56 => #[0x38002a400308,0x3e002c400309,0x390021400209,0x45002241020a,0x4a002241020b,0x4e002241020c,0x53002241020d,0x58002d42020d,0x5c002d42020e,0x60002d42020f,0x5c0037430110,0x5f0037430111,0x630040440111,0x660040440112,0x6b0048450113,0x6e0048450114,0x73004f460115,0x4f004f460015,0x4f004f460016,0x550055470016,0x550055470017,0x5b005b480017,0x5b005b480018,0x600060490018,0x6500654a0019,0x6500654a001a,0x6a006a4b001a,0x6a006a4b001b,0x6f006f4c001b,0x6f006f4c001c,0x7400744d001c,0x7800784e001d,0x7c007c4f001d,0x81008150001e,0x90009054001f,0x90009054001e,0x90009054001d,0x8c008c53001b,0x880088520019,0x840084510118,0x8000654a0210,0x430037430306,0x3e0502,0x3b0607,0x3a0609,0x39060b,0x39060c,0x11000838070e,0x28001a38070f,0x370026380710,0x42002f380711,0x4d0036380712,0x56003d380713,0x640049380814,0x6d004e380815,0x750053380816,0x7d0057380817,0x84005b380818,0x950069390919,0x9c006d39091a,0xa700723a091b,0xae00753a091c,0xb200773b091c,0xc100833c0a1d]
  | 57 => #[0xc400853d0a1d,0xcb00873d0a1e,0xce00883e0a1e,0xd100893f0a1e,0xe10096410b1f,0xe20096420b1f,0xe40097430b1f,0xe800a0430c1f,0xea00a1440c1f,0xec00a1450c1f,0xe600a0450c1e,0xe800a1460c1e,0xe400a1470c1d,0xe700a8470d1d,0xe900a9480d1d,0xe300a8480d1c,0xdc00a6480d1b,0xdb00ac490e1a,0xd500aa490e19,0xcf00a7490e18,0xd100a94a0e18,0xcb00a64a0e17,0xc500a34a0e16,0xbf00a04a0e15,0xbc009f490e15,0xb8009f490f14,0xb2009b490f13,0xac0098490f12,0xa60094490f11,0x9d008d480f10,0x970089480f0f,0x83007a47100c,0x73006d46100a,0x530050441006,0x420041431104,0x86006e2c141a,0xa500872b151d,0xaf008f2b151e,0xb200922b161e,0xb600962c161e,0xc700a42e161f,0xcb00a72f161f,0xcd00aa2f171f,0xd100ad30171f,0xce00ad32171e,0xd200b033171e,0xc900aa33171d,0xcc00ad34171d,0xc700aa35171c,0xcc00b036181c,0xc300a936181b,0xc700ac37181b,0xbe00a637181a,0xc200a938181a,0xb900a3381819,0xbd00a6391819,0xb400a0391818,0xb800a33a1818,0xb0009c3a1817,0xb400a03b1817,0xab00993b1816,0xa700973c1815,0x9e00903c1814,0xa300943d1814]
  | 58 => #[0x9c008f3d1913,0x98008c3e1912,0x9000853e1911,0x87007e3e1910,0x8c00833f1910,0x84007c3f190f,0x7c00753f190e,0x74006d3f190d,0x79007340190d,0x71006c40190c,0x69006440190b,0x61005d40190a,0x590055401909,0x2e002a391b0b,0x43003e381b0d,0x480042371b0e,0x4d0046361b0f,0x53004b351b10,0x6b0060331b13,0x710065321b14,0x77006a311b15,0x7d006f301b16,0x8c007b2e1c18,0x9300812d1c19,0x9900862c1c1a,0xaa0091281c1d,0x6f0063311d14,0x68005e321d13,0x620059331d12,0x5c0053341d11,0x3c0036371d0d,0x360032381d0c,0x1f00173b1d08,0x1800123b1d07,0x11000c3c1d06,0x700053d1d05,0xda00be351c1d,0xdf00c1341c1e,0xdc00bf331c1e,0xd900ba2f1c1f,0xd500b72e1c1f,0xc800ac2d1c1e,0xbe00a42d1c1d,0xba00a02c1c1d,0xaf00982c1c1c,0xa700912d1b1b,0x9c00882d1b1a,0x91007e2d1b19,0x8500742d1b18,0x7e006f2e1b17,0x56004c301b13,0x5d005b441907,0xa9009f491810,0xb000a4491811,0xb900ac4a1812,0xc000b14a1813,0xc700b64a1814,0xd000bd4b1815,0xd700c24b1816,0xdd00c74b1817,0xe400cb4b1818,0xeb00d04b1819,0xf100d24b171a,0xf800d64b171b]
  | 59 => #[0xfd00d94a171c,0x10400dd4a171d,0x10200db49171d,0x10a00df49171e,0x10800de48171e,0x10600da48161e,0x10600d844161f,0x10400d743161f,0x10300d642161f,0x10000d242151f,0xfe00d041151f,0xf700cd41151e,0xf500cb40151e,0xf200c93f151e,0xeb00c53f151d,0xe800c23e151d,0xdd00bb3d151c,0xdb00b73d141c,0xd300b33d141b,0xd000b03c141b,0xc800ab3c141a,0xc500a83b141a,0xbd00a23b1419,0xb5009c3b1418,0xb100993a1418,0xa900933a1417,0xa0008c3a1416,0x9e008a3a1316,0x91007f391315,0x890078391314,0x800071391313,0x760069391312,0x6d0061391311,0x630058391310,0x58004f39130f,0x4b004339120e,0x3e003739120d,0x4800413a120d,0x3c00363a120c,0x2d00283a120b,0x1800143a120a,0x3b1207,0x3c1105,0x3c1104,0xc000c400c01,0x250024410c02,0x2b002a410c03,0x390038420c04,0x3f003d420c05,0x51004d430c07,0x6b0063450b0a,0x6f0067460b0a,0x74006b460b0b,0x7d0072470b0c,0x830075470b0d,0x860078480b0d,0x8c007c480b0e,0x940081490b0f,0x9c00864a0b10,0xa300864b0a11,0xa800884b0a12,0xb0008b4c0a13,0xb8008d4d0a14,0xbf008f4e0a15]
  | 60 => #[0xc4008f4e0a16,0xc900854f0917,0xcb0085500917,0xd00085500918,0xd20085510918,0xd70085510919,0xde008852091a,0xe5008c53091b,0xe7009054081c,0xec009054081d,0xf2009355081e,0xec009355071e,0xf1009355071f,0xea009355061f,0xe8009054061f,0xda008852051e,0xd6008852051d,0xd4008451051d,0xcb008451041d,0xc6008150041c,0xc4007c4f041c,0xc1007c4f041b,0xbf00784e041b,0xbc00784e041a,0xba00744d041a,0xad00744d0319,0xab006f4c0319,0xa7006f4c0318,0xa5006a4b0318,0xa2006a4b0317,0x960060490315,0x8f005b480314,0x800055470213,0x7d0055470212,0x7a004f460212,0x77004f460211,0x700048450210,0x6c004845020f,0x5b004044010e,0x58004044010d,0x50003743010c,0x4d003743010b,0x44002d42010a,0x41002d420109,0x3d002d420108,0x200020410008,0x200020410007,0x200020410006,0x400005,0x400004,0x400003,0x400002,0x3f0001,0x3f0002,0x3f0003,0x3f0004,0x3f0005,0x3f0006,0x3f0007,0x3f0008,0x3f0009,0x40000a,0x40000b,0x40000c]
  | 61 => #[0x40000d,0x20002041000e,0x20002041000f,0x200020410010,0x2d002d420010,0x2d002d420011,0x2d002d420012,0x370037430012,0x370037430013,0x370037430014,0x400040440014,0x8300744d011d,0x8400744d011e,0x8400784e011e,0x84007c4f011e,0x84007c4f011f,0x84008150011f,0xaf008451021f,0xb0008852021f,0xc5008852031f,0xc7008c53031f,0xc5008c53031e,0xc2008c53031d,0xcb008852051a,0xc50084510519,0xc10084510518,0xbf0081500518,0xbb0081500517,0xb70081500516,0xb9007c4f0616,0xb5007c4f0615,0xae00784e0614,0xa700744d0613,0xa300744d0612,0x9c006c4b0711,0x97006c4b0710,0x90006b4a070f,0x8b006b4a070e,0x88006a49070e,0x83006949070d,0x7b006648070c,0x73006247070b,0x6e006047070a,0x66005d460809,0x580053450807,0x370036420804,0x320031420803,0x2a0028410903,0x3c0903,0x3c0a05,0x3b0a06,0x3a0a07,0x3a0a08,0x390a09,0x390a0a,0x390b0a,0x380b0b,0x380b0c,0x180010380b0d,0x1b0012370b0e,0x300024370b0f,0x3e0031370b10,0x410032360b11,0x510041360c12]
  | 62 => #[0x5c004a360c13,0x670052360c14,0x700059360c15,0x790060360c16,0x820066360c17,0x8e0071360d18,0x9b007a370d19,0xa3007f370d1a,0xab0083370d1b,0xaf0087380d1b,0xb7008b380d1c,0xbe0093390e1c,0xc50097390e1d,0xc900993a0e1d,0xd0009d3a0e1e,0xd3009f3b0e1e,0xd700a13c0e1e,0xe100aa3c0f1f,0xe400ac3d0f1f,0xe700ae3e0f1f,0xea00b03f0f1f,0xed00b2400f1f,0xf200b941101f,0xf400ba42101f,0xef00b943101e,0xf000ba44101e,0xea00b744101d,0xee00be45111d,0xe900bc46111c,0xe300b946111b,0xe500bb47111b,0xde00b747111a,0xd700b4471119,0xdb00b9481219,0xd500b6481218,0xce00b2481217,0xc700ae481216,0xc100aa481215,0xba00a5481214,0xaf009f481312,0xa8009a481311,0x9f0092471310,0x98008d47130f,0x92008847130e,0x88008046130d,0x7c007746140b,0x72006d45140a,0x6c0068451409,0x61005e441408,0x5b0058441407,0x490047431405,0x350035421403,0x200020411401,0x3e1500,0x3d1502,0x3c1503,0x3b1504,0x3b1505,0x3a1506,0x391507,0x391608,0x381608,0x381609,0x37160a]
  | 63 => #[0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0x5000334160d,0xa000634160e,0x2d002634160f,0x1b001433160f,0x34002c331610,0x26001e321610,0x3c0032321611,0x46003b311712,0x55004a311713,0x4d0041301713,0x5c004f301714,0x5400472f1714,0x6200542f1715,0x6900592e1716,0x7500652e1717,0x6f005f2d1717,0x7c00692d1718,0x7600642c1718,0x82006e2c1719,0xb300962a181e,0xbe009d2a181f,0xc400a42b191f,0xc700a72c191f,0xcb00ab2d191f,0xce00ae2e191f,0xc800aa2f191e,0xcc00ad30191e,0xce00b0301a1e,0xd200b3311a1e,0xc800ac311a1d,0xcc00af321a1d,0xc600ab331a1c,0xc000a8341a1b,0xc400ab351a1b,0xbb00a4351a1a,0xbe00a7361a1a,0xb500a0361a19,0xb900a4371a19,0xb0009d371a18,0xb400a0381a18,0xab0099381a17,0xaf009d391a17,0xa60096391a16,0xaa009a3a1a16,0xa300943a1b15,0x9e00913b1b14,0x9500893b1b13,0x9a008e3c1b13,0x9100863c1b12,0x8d00833d1b11,0x84007c3d1b10,0x7c00743d1b0f,0x8100793e1b0f,0x7800723e1b0e,0x70006a3e1b0d,0x6d00683f1b0c,0x6400603f1b0b,0x5b00583f1b0a,0x52004f3f1b09,0x51004f401b08]
  | 64 => #[0x490047401b07,0x40003e401b06,0x370036401b05,0x2d002d401b04,0x3f1c01,0x3e1c03,0x3e1c04,0xf000e3d1c06,0x40003b391c0c,0x52004c381c0e,0x5e0057381c0f,0x570050371c0f,0x63005b371c10,0x5c0054361c10,0x68005f361c11,0x610059351c11,0x6d0064351c12,0x67005d341c12,0x730068341c13,0x79006d331c14,0x850079331d15,0x800073321d15,0x8b007d321d16,0x860078311d16,0x910082311d17,0x8d007d301d17,0x9300822f1d18,0xad00972b1d1c,0xb4009c2a1d1d,0xc200a6281d1f,0xdb00c23b1c1b,0xda00c03b1b1b,0xe200c63b1b1c,0xdf00c33a1b1c,0xdc00c0391b1c,0xe400c7391b1d,0xe100c4381b1d,0xe700c7371b1e,0xe400c4361b1e,0xe100c2351b1e,0xea00c8351b1f,0xe700c5341b1f,0xe300c2331b1f,0xe000c0321b1f,0xdd00bd311b1f,0xda00ba301b1f,0xd800b7301a1f,0xcb00ad2f1a1e,0xbd00a22e1a1d,0xb3009a2e1a1c,0xa900922e1a1b,0x9e00892e1a1a,0x9300802e1a19,0x8600742e1918,0x80006f2f1917,0x4b0041311912,0x43003b321911,0x300028321910,0x3c0034331910,0x27002033190f,0x21001734190e,0x1a001234180e,0x16000f35180d,0x12000c36180c]
  | 65 => #[0xd000936180b,0xd000937180b,0x8000637180a,0x30002381809,0x391808,0x391807,0x3a1807,0x3a1806,0x3b1805,0x3c1803,0x3d1802,0x300030421702,0x360035421703,0x430042431704,0x560054441706,0x61005e451707,0x670064451708,0x71006e461709,0x7b007647160a,0x8b008448160c,0xb100a44a1611,0xc000b04b1613,0xbf00ae4b1513,0xc500b34b1514,0xc800b54c1514,0xce00b94c1515,0xd500bd4c1516,0xdb00c24c1517,0xe200c64c1518,0xeb00cb4d1519,0xe900ca4c1519,0xf400ce4c141b,0xfb00d14c141c,0x10200d44c141d,0x10000d34b141d,0x10700d64b141e,0x10300d04a131e,0x10a00d34a131f,0x10800d249131f,0x10600d148131f,0x10400d047131f,0x10300ce46131f,0x10000ca46121f,0xfe00c845121f,0xfd00c744121f,0xf600c444121e,0xf400c343121e,0xf200c242121e,0xef00bd42111e,0xe600b841111d,0xe400b740111d,0xdd00b340111c,0xda00b13f111c,0xd300ad3f111b,0xd000aa3e111b,0xc800a63e111a,0xbb009b3d1019,0xb400963d1018,0xb000933c1018,0xa8008e3c1017,0xa100893c1016,0x9c00853b1016,0x95007f3b1015,0x8c00793b1014]
  | 66 => #[0x7a006a3b0f12,0x7400653a0f12,0x7100633b0f11,0x6200563a0f10,0x58004e3a0f0f,0x4e00453a0f0e,0x4c00433b0f0d,0x4a00413b0e0d,0x3f00373b0e0c,0x32002c3b0e0b,0x22001d3b0e0a,0x3b0e09,0x3b0e08,0xa00073c0e08,0x3c0e07,0x3c0e06,0x3d0d05,0x3d0d04,0x3d0d03,0x3e0d02,0x3e0d01,0x200020410c01,0x460044430c05,0x61005c450c08,0x78006e470b0b,0x8f007e490b0e,0x9700844a0b0f,0x9f00894b0b10,0xab00894c0a12,0xb2008c4d0a13,0xba008e4e0a14,0xc600904f0a16,0xd90088520919,0xf0009054081e,0xeb009054071e,0xef009054071f,0xd8008451051e,0xd2008150051d,0xd1007c4f051d,0xc8007c4f041d,0xc300784e041c,0xbd00744d041b,0xb7006f4c041a,0xa9006a4b0319,0x9d0060490317,0x93005b480315,0x900055470315,0x8d0055470314,0x840055470214,0x7d004f460213,0x770048450212,0x730048450211,0x700040440211,0x6c0040440210,0x68004044020f,0x64003743020f,0x56003743010e,0x53003743010d,0x4b002d42010c,0x48002d42010b,0x3e002041010a,0x3a0020410109,0x360020410108,0x400007]
  | 67 => #[0x400006,0x400008,0x400009,0x20002041000a,0x20002041000b,0x20002041000c,0x20002041000d,0x2d002d42000d,0x2d002d42000e,0x2d002d42000f,0x370037430010,0x370037430011,0x400040440011,0x400040440012,0x480048450013,0x480048450014,0x8400784e011d,0x84007c4f011d,0x84008150011e,0xb1008c53021f,0xc8009054031f,0xc6009054031e,0xc4009054031d,0xc70088520519,0x94006b4a0710,0x6a005d46070a,0x3e0902,0x3d0903,0x3b0a07,0x3a0a09,0x390b0b,0x170010390b0c,0x2d0023380b0e,0x3c0030380b0f,0x48003a380b10,0x530043380b11,0x60004f380c12,0x6a0056380c13,0x73005d380c14,0x7c0063380c15,0x840069380c16,0x8c006f380c17,0x970079380d18,0xa40081390d19,0xab0085390d1a,0xb7008d3a0d1b,0xbe00903a0d1c,0xc200933b0d1c,0xc500983b0e1c,0xcf009e3c0e1d,0xd300a13d0e1d,0xda00a43d0e1e,0xdd00a63e0e1e,0xe000a83f0e1e,0xef00b3410f1f,0xf100b4420f1f,0xf200b5430f1f,0xf500bb43101f,0xf700bd44101f,0xf900be45101f,0xf200bb45101e,0xf400bc46101e,0xef00bb47101d,0xf200c047111d]
  | 68 => #[0xf400c248111d,0xed00bf48111c,0xe600bc48111b,0xe800bd49111b,0xe200ba49111a,0xdb00b7491119,0xdd00bb491219,0xd700b7491218,0xd900b94a1218,0xd200b54a1217,0xcc00b24a1216,0xc500ae4a1215,0xc300ac491215,0xbd00a8491214,0xb800a5491313,0xb100a1491312,0xab009c491311,0xa20095481310,0x76007146140a,0x660062451408,0x540052441406,0x430042431404,0xad00912b181d,0xb700992b181e,0xbb009d2c181e,0xc500a42c181f,0xd200b12f191f,0xd500b430191f,0xcf00b031191e,0xd300b332191e,0xd500b6321a1e,0xd800b9331a1e,0xcf00b2331a1d,0xd200b5341a1d,0xcd00b2351a1c,0xd000b5361a1c,0xc700ae361a1b,0xcb00b2371a1b,0xc200ab371a1a,0xc600ae381a1a,0xbd00a7381a19,0xc000ab391a19,0xb800a4391a18,0xbb00a73a1a18,0xb300a13a1a17,0xb700a43b1a17,0xae009d3b1a16,0xab009c3c1b15,0xa200953c1b14,0xa700993d1b14,0x9e00923d1b13,0x9a008f3e1b12,0x9200883e1b11,0x8900813e1b10,0x8e00853f1b10,0x86007e3f1b0f,0x7e00773f1b0e,0x75006f3f1b0d,0x7b0075401b0d,0x73006e401b0c,0x6b0066401b0b,0x62005f401b0a,0x5a0057401b09,0x30002c391c0b]
  | 69 => #[0x350030381c0c,0x44003f381c0d,0x490043371c0e,0x4f0048361c0f,0x54004d351c10,0x5a0052341c11,0x600057331c12,0x6d0062331c13,0x730067321c14,0x7b006e311d15,0x810073301d16,0xd000b93a1c1a,0xd500bc391c1b,0xd300ba391b1b,0xd900be381b1c,0xd500bb371b1c,0xdb00be361b1d,0xd800bb351b1d,0xde00bf341b1e,0xda00bc331b1e,0xd600b72f1b1f,0xd300b42e1b1f,0xd100b12e1a1f,0xc300a62d1a1e,0xb9009e2d1a1d,0xb5009b2c1a1d,0xab00932c1a1c,0xa0008a2c1a1b,0xa5008e2d1a1b,0x9a00852d1a1a,0x520047301913,0xa7009c491610,0xae00a1491611,0xb700a94a1612,0xbe00ae4a1613,0xbc00ac4a1513,0xc300b04a1514,0xcc00b74b1515,0xd300bb4b1516,0xd900c04b1517,0xe000c44b1518,0xe700c84b1519,0xec00c94b141a,0xf200cc4b141b,0xf700ce4a141c,0xfe00d24a141d,0xfc00d049141d,0x10300d449141e,0x10200d248141e,0xff00ce48131e,0x10100cd45131f,0xff00cc44131f,0xfb00c643121f,0xf900c542121f,0xf700c341121f,0xf000c041121e,0xee00bf40121e,0xeb00bd3f121e,0xe900b83f111e,0xe100b53f111d,0xde00b23e111d,0xd400ac3d111c,0xcc00a83d111b,0xc900a53c111b]
  | 70 => #[0xc200a03c111a,0xbe009d3b111a,0xb400953b1019,0xac00903b1018,0x9800813a1016,0x8b0077391015,0x830070391014,0x80006d390f14,0x780066390f13,0x6e005f390f12,0x650057390f11,0x5b004f390f10,0x500046390f0f,0x45003c390f0e,0x380030390f0d,0x4000383a0e0d,0x33002c3a0e0c,0x23001d3a0e0b,0x3a0e0a,0x3b0e07,0x3c0d05,0x3c0d04,0x3d0d02,0x400800,0xb000b400801,0x240023410802,0x290028410803,0x3d003a420805,0x4d0047430707,0x57004f440708,0x66005945070a,0x80006748070d,0x8a006049060f,0x9e006a4b0612,0xa5006f4c0613,0xac00744d0614,0xa800744d0514,0xae00784e0515,0xb300784e0516,0xb5007c4f0516,0xb9007c4f0517,0xbe0084510419,0xc3008852041a,0xcd009054041c,0xc2009054031c,0xc7009355031e,0xc9009355031f,0xb2009355021f,0x90009054011f,0x8c008c53011f,0x8c008c53011e,0x84008451001d,0x81008150001c,0x7c007c4f001c,0x7c007c4f001b,0x7800784e001b,0x7800784e001a,0x7400744d001a,0x7400744d0019,0x6f006f4c0019,0x6f006f4c0018,0x6a006a4b0018,0x6a006a4b0017,0x6500654a0017]
  | 71 => #[0x6500654a0016,0x600060490015,0x5b005b480014,0x5b005b480013,0x550055470013,0x550055470012,0x4f004f460012,0x4f004f460011,0x480048450010,0x48004845000f,0x40004044000e,0x40004044000d,0x37003743000c,0x37003743000b,0x2d002d42000a,0x2d002d420009,0x2d002d420008,0x3f0105,0x800023f0106,0x1500093f0107,0x1d000c3f0108,0x24000e3f0109,0x37001140010a,0x3b001140010b,0x600022410210,0x64002d420210,0x68002d420211,0x740032420312,0x780037430312,0x7c0037430313,0x810037430314,0x840040440314,0x880040440315,0x8f0048450316,0x930048450317,0x96004f460317,0xc300654a051c,0xc5006a4b051c,0xc9006a4b051d,0xcb006f4c051d,0xcd00744d051d,0xd100744d051e,0xd300784e051e,0xda00784e061e,0xdc007c4f061e,0xe0007c4f061f,0xed008c53071f,0xe9008c53071e,0xee008c53081e,0xea008c53081d,0xe3008852091b,0xc1008f4f0a15,0xb400934d0b13,0xaf00914d0b12,0xad008f4c0b12,0xa7008d4c0b11,0xa5008b4b0b11,0x9200814a0b0e,0x89007b490b0d,0x810075480b0c,0x820077480c0c,0x790070470c0b,0x74006c470c0a,0x6a0064460c09]
  | 72 => #[0x5b0057450c07,0x51004e440c06,0x3c0e05,0x3b0e06,0x3a0e07,0x3a0e08,0x390e09,0x390e0a,0x390f0a,0x380f0b,0x11000b380f0c,0x2a0023380f0d,0x2e0026370f0e,0x3e0034370f0f,0x4b0040370f10,0x4f0042360f11,0x5d004f361012,0x680058361013,0x720061361014,0x7c0068361015,0x850070361016,0x8e0076361017,0x9a0080361118,0xa7008a371119,0xbb009938111b,0xc3009e38111c,0xc600a139111c,0xd100aa39121d,0xd400ac3a121d,0xdc00b13a121e,0xdf00b33b121e,0xe200b63c121e,0xea00ba3c121f,0xed00bc3d121f,0xef00c03d131f,0xf200c23e131f,0xf500c53f131f,0xf800c740131f,0xfa00c841131f,0xfc00c942131f,0xfe00ce42141f,0xf900cc43141e,0xfa00cd44141e,0xf300c944141d,0xf500cb45141d,0xf000c946141c,0xe900c546141b,0xed00ca47151b,0xe600c647151a,0xdf00c1471519,0xe100c3481519,0xda00bf481518,0xd300ba481517,0xc700b3481615,0xc000ae481614,0xb900a9481613,0xb200a4481612,0xab009f481611,0xa20097471610,0x9b009247160f,0x95008c47160e,0x8b008446160d,0x85007f46170c,0x7e007946170b]
  | 73 => #[0x74007045170a,0x6d006a451709,0x3e1800,0x3b1804,0x381808,0x19001236190c,0x19001235190c,0x1d001435190d,0x1d001434190d,0x35002e34190f,0x59004d2f1914,0xad00932a1a1d,0xb8009c2a1a1e,0xba009f2a1b1e,0xc500a72a1b1f,0xc900aa2b1b1f,0xcc00ad2c1b1f,0xd000b12d1b1f,0xcd00b02f1b1e,0xd000b3301b1e,0xd400b6311b1e,0xca00af311b1d,0xce00b2321b1d,0xca00b0331c1c,0xc400ac341c1b,0xc700b0351c1b,0xbe00a9351c1a,0xc200ac361c1a,0xb900a5361c19,0xbc00a8371c19,0xb300a1371c18,0xb700a4381c18,0xae009d381c17,0xb200a1391c17,0xa90099391c16,0xa400963a1c15,0x9b008f3c1c13,0x9200883c1c12,0x8e00853d1c11,0x86007d3d1c10,0x7d00753d1c0f,0x82007a3e1c0f,0x7900733e1c0e,0x70006b3e1c0d,0x6e00693f1c0c,0x6500613f1c0b,0x5c00583f1c0a,0x5300503f1c09,0x520050401d08,0x4a0048401d07,0x41003f401d06,0x370036401d05,0x2e002d401d04,0x3f1d01,0x3e1d03,0x3e1d04,0x11000f3d1d06,0x1800123c1d07,0x2700253c1d08,0x2a00273b1d09,0x3a00363b1d0a,0x3d00393a1d0b,0x41003d391d0c,0x4f0049391d0d]
  | 74 => #[0x53004d381d0e,0x5f0059381d0f,0x580051371d0f,0x64005d371d10,0x5d0056361d10,0x690061361d11,0x63005a351d11,0x6f0065351d12,0x69005f341d12,0x74006a341d13,0x7a006f331d14,0x4c0044341c10,0x46003f351c0f,0x40003a361c0e,0x28001e381c0b,0x24001a391c0a,0x1f0016391c09,0x1f00163a1c09,0x1900123a1c08,0xa00073b1c06,0x7a0075421b0c,0x82007c421b0d,0x890082421b0e,0x910089421b0f,0x990090421b10,0x96008d411b10,0x9e0093411b11,0xa5009a411b12,0xad00a0411b13,0xa9009c401a13,0xb100a3401a14,0xb900a9401a15,0xb500a53f1a15,0xbd00ac3f1a16,0xc500b23f1a17,0xc200af3e1a17,0xca00b53e1a18,0xce00b83d1a19,0xd800be3b1a1b,0xe000c43b1a1c,0xdd00c13a1a1c,0xda00be391a1c,0xe300c4391a1d,0xde00be38191d,0xe300c237191e,0xe000bf36191e,0xdd00bc35191e,0xe500c235191f,0xe200bf34191f,0xdf00bd33191f,0xdc00ba32191f,0xd600b431181f,0xd300b130181f,0xc600a72f181e,0xb9009c2e181d,0xaf00942e181c,0xa200892e171b,0x9700812e171a,0x6f00602f1716,0x69005b301715,0x59004c301614,0x530047311613,0x430038311612,0x37160b]
  | 75 => #[0x37150a,0x381509,0x391508,0x3a1507,0x30002f421402,0x5f005d451407,0x650062451308,0x6f006b461309,0x75007046130a,0x79007447130a,0x7f007947130b,0x89008148130c,0x98008e49130e,0xa100954a130f,0xa7009a4a1310,0xad009f4a1311,0xc100ac4b1214,0xca00b24c1215,0xd000b54c1216,0xd600b94c1217,0xd500b64c1117,0xdb00b94c1118,0xe300bd4d1119,0xe100bc4c1119,0xea00c04d111a,0xee00c24c111b,0xf500c44c111c,0xf200bf4c101c,0xf900c14c101d,0xf700c04b101d,0xfd00c24b101e,0xfb00c14a101e,0x10200c34a101f,0xfd00bb490f1f,0xfb00ba480f1f,0xfa00b9470f1f,0xf800b8460f1f,0xf300b1450e1f,0xf100b0440e1f,0xeb00ae440e1e,0xe900ad430e1e,0xe700ac420e1e,0xde00a8410e1d,0xdb00a2410d1d,0xd900a1400d1d,0xd2009e400d1c,0xcf009c3f0d1c,0xc8009a3f0d1b,0xc500973e0d1b,0xbe00943e0d1a,0xb000883d0c19,0xa900853d0c18,0xa500823c0c18,0x9e007e3c0c17,0x97007a3c0c16,0x9200763b0c16,0x8b00713b0c15,0x83006c3b0c14,0x8000683b0b14,0x7900623b0b13,0x71005d3b0b12,0x6a00573a0b12,0x6800573b0b11,0x59004a3a0b10]
  | 76 => #[0x4f00423a0b0f,0x4400393a0b0e,0x4300393b0b0d,0x4100363b0a0d,0x35002c3b0a0c,0x2700203b0a0b,0x13000e3b0a0a,0x3b0a09,0x3b0a08,0x3c0a08,0x3c0a07,0x3c0906,0x3d0905,0x3d0904,0x200020410801,0xaa00784e0514,0xc00088520419,0xb1009054021f,0x84008451011e,0x84008451001e,0x81008150001d,0x7800784e001c,0x7400744d001b,0x6f006f4c001a,0x6a006a4b0019,0x6500654a0018,0x600060490017,0x5b005b480016,0x5b005b480015,0x550055470015,0x550055470014,0x4f004f460013,0x480048450012,0x480048450011,0x400040440010,0x40004044000f,0x37003743000f,0x37003743000e,0x37003743000d,0x2d002d42000c,0x2d002d42000b,0x200020410009,0x1f0011400105,0x240011400106,0x290011400107,0x2e0011400108,0x330011400109,0x42002041010b,0x680037430210,0x6c0037430211,0x7b0040440312,0x830048450313,0x870048450314,0x8e004f460315,0x92004f460316,0x940055470316,0x980055470317,0xa7005b480418,0xa90060490418,0xad0060490419,0xaf00654a0419,0xb300654a041a,0xb5006a4b041a,0xb9006a4b041b]
  | 77 => #[0xbb006f4c041b,0xc7006f4c051c,0xc900744d051c,0xcf00784e051d,0xd4007c4f051e,0xde008150061e,0x700068460c0a,0x3d0e03,0x3a0e09,0xc0007390f0b,0x280021390f0c,0x3b0032380f0e,0x48003e380f0f,0x530048380f10,0x5e0051380f11,0x6b005c381012,0x740064381013,0x7d006b381014,0x860072381015,0x8f0079381016,0xa20088381118,0xaf0092391119,0xb7009739111a,0xc2009f3a111b,0xca00a43a111c,0xcd00a63b111c,0xdb00b23c121d,0xde00b43d121d,0xe500b83d121e,0xe800ba3e121e,0xf300c03f121f,0xfd00cb43131f,0x10300d245141f,0xfc00ce45141e,0xfe00d046141e,0xf900ce47141d,0xfb00cf48141d,0xf400cc48141c,0xed00c848141b,0xf100cd49151b,0xea00c949151a,0xe300c5491519,0xdc00c0491518,0xde00c24a1518,0xcb00b74a1615,0xc900b5491615,0xc200b0491614,0xbb00ab491613,0xb500a6491612,0xa5009a481610,0x9e009448160f,0x88008247170c,0x78007346170a,0xa7008f2b1a1c,0xb100972b1a1d,0xbc009f2b1a1e,0xc200a62c1b1e,0xd700b9321b1e,0xd100b5331b1d,0xd400b8341b1d,0xd100b7351c1c,0xd400ba361c1c,0xcb00b3361c1b,0xce00b6371c1b]
  | 78 => #[0xc500af371c1a,0xc900b3381c1a,0xc000ac381c19,0xc400af391c19,0xbb00a8391c18,0xba00a83b1c17,0xac009e3c1c15,0xa400973c1c14,0xa8009b3d1c14,0x9f00933d1c13,0x9b00903e1c12,0x9300893e1c11,0x8a00823e1c10,0x8f00873f1c10,0x87007f3f1c0f,0x7f00783f1c0e,0x7600703f1c0d,0x7c0076401c0d,0x73006e401c0c,0x6b0067401c0b,0x63005f401c0a,0x5a0057401c09,0x2d002a3a1d0a,0x31002d391d0b,0x460041381d0d,0x4b0045371d0e,0x50004a361d0f,0x56004e351d10,0x6e0064331d13,0x750069321d14,0x7a006c2f1c16,0x730066301c15,0x6d0061311c14,0x66005c321c13,0x3a0035371c0d,0x760071411b0c,0x7e0078411b0d,0x86007f411b0e,0x83007c401b0e,0x8b0083401b0f,0x93008a401b10,0x9b0091401b11,0x9e00933f1b12,0xa7009a3f1b13,0xa500983f1a13,0xa9009b3e1a14,0xb100a23e1a15,0xb600a53d1a16,0xba00a83c1a17,0xc300ae3c1a18,0xc700b13b1a19,0xc400ae3a1a19,0xcc00b43a1a1a,0xd200b8391a1b,0xd700bb381a1c,0xd400b8371a1c,0xd900bb361a1d,0xd700b936191d,0xd400b635191d,0xd900b934191e,0xd600b633191e,0xd900b731191f,0xd000ae2f181f,0xcc00ab2e181f]
  | 79 => #[0xbf00a02d181e,0xb500992d181d,0xb100952c181d,0xa6008d2c181c,0x9e00852d171b,0x4a003e301613,0xa40098491310,0xb200a14a1212,0xb900a54a1213,0xbf00aa4a1214,0xc800b04b1215,0xce00b44b1216,0xd400b74b1217,0xd300b44b1117,0xd900b74b1118,0xdf00ba4b1119,0xe600bd4b111a,0xec00c04b111b,0xf100c24a111c,0xef00bd4a101c,0xf500bf4a101d,0xf300be49101d,0xfa00c049101e,0xf800bf48101e,0xfd00c047101f,0xf600b7450f1f,0xf400b6440f1f,0xef00af430e1f,0xed00ae420e1f,0xeb00ad410e1f,0xe500ab410e1e,0xe300a9400e1e,0xd900a53f0e1d,0xd6009f3f0d1d,0xd3009d3e0d1d,0xc800983d0d1c,0xc100953d0d1b,0xbe00923c0d1b,0xb7008f3c0d1a,0xb3008c3b0d1a,0xa900823b0c19,0xa1007e3b0c18,0x9d007b3a0c18,0x9600773a0c17,0x8e00723a0c16,0x810068390c15,0x790062390c14,0x76005e390b14,0x6d0058390b13,0x640051390b12,0x5b004a390b11,0x510042390b10,0x460039390b0f,0x3a002f390b0e,0x2c0022390b0d,0x35002b3a0a0d,0x27001f3a0a0c,0x10000a3a0a0b,0x3a0a0a,0x3c0905,0x3c0904,0x260023410303,0x34002e420304,0x38002f420305]
  | 80 => #[0x470037430307,0x62004f46020b,0x65004f46020c,0x69005547020c,0x6d005547020d,0x70005b48020d,0x73005b48020e,0x7a006049020f,0x7d0060490210,0x7600654a0111,0x7a006a4b0112,0x7b006a4b0113,0x7d006f4c0113,0x7e006f4c0114,0x8000744d0114,0x8100744d0115,0x8200784e0116,0x7800784e0017,0x7c0060490117,0x750055470115,0x730055470114,0x71004f460114,0x6e004f460113,0x690048450112,0x60003743020e,0x5c003743020d,0x53002d42020c,0x58003242030c,0x54003242030b,0x49003041030a,0x440030410309,0x3f002e410308,0x1f001b400304,0x3f0501,0x3f0502,0x3f0503,0x3f0504,0x1400113f0505,0x20001b3f0506,0x2900233f0507,0x34002d3f0608,0x3b00333f0609,0x4c004040060a,0x52004440060b,0x58004840060c,0x6c005741070e,0x72005a41070f,0x78005c410710,0x7b005f420710,0x810061420711,0x870063420712,0x8a0064430712,0x8f0066430713,0x950067430714,0x980068440714,0x9d0069440715,0xa10073440815,0xa90075450816,0xae0075450817,0xb10076460817,0xb60077460818,0xb90077470818,0xbe0078470819,0xcc008449091a]
  | 81 => #[0xd1008449091b,0xd300854a091b,0xd900854a091c,0xdb00854b091c,0xe000854b091d,0xe200854c091d,0xe600914c0a1d,0xe800914d0a1d,0xed00914d0a1e,0xef00914e0a1e,0xf400914e0a1f,0xf600914f0a1f,0xfd00a7520c1e,0xf800a7520c1d,0xfb00b0520d1d,0xf500b0520d1c,0xf300af510d1c,0xee00ae510d1b,0xe800ae510d1a,0xe000ac500d19,0xe300b2500e19,0xdd00b1500e18,0xdb00af4f0e18,0xb900a24c0f13,0xb3009e4c0f12,0xb1009c4b0f12,0xab00984b0f11,0x85007c480f0c,0x7d007647100b,0x6d0068461009,0x2c002b411103,0x3c1103,0x3c1205,0x3b1206,0x3a1207,0x3a1208,0x391209,0x39120a,0x38120a,0x38120b,0x27002037130d,0x4c0042361310,0x59004d361311,0x640057361312,0x6f0061361313,0x7b006c361414,0x850074361415,0x8e007c361416,0x980083361417,0xa1008a361418,0xaa0091361419,0xae0094371419,0xb6009b37141a,0xbf00a137141b,0xc400a738151b,0xcd00ad38151c,0xd000b039151c,0xd800b539151d,0xdb00b83a151d,0xe400bd3a151e,0xe700bf3b151e,0xec00c53c161e,0xf400ca3c161f,0xf700cc3d161f]
  | 82 => #[0xf900ce3e161f,0xfc00d13f161f,0xff00d340161f,0x10100d441161f,0x10300d841171f,0x10500d942171f,0xff00d743171e,0x10100d844171e,0xf900d444171d,0xfb00d545171d,0xf600d346171c,0xee00ce46171b,0xf000d146181b,0xf200d347181b,0xeb00ce47181a,0xe300c9471819,0xdc00c4471818,0xde00c6481818,0xd700c1481817,0xd000bc481816,0xc900b7481815,0xc200b2481814,0xbb00ac481813,0xb400a7481812,0xb500a9481912,0xac00a1471911,0xa5009b471910,0x9e009547190f,0x97008f47190e,0x8d008746190d,0x86008146190c,0x7c007745190b,0x6f006b451909,0x640061441908,0x51004f431906,0x360036421a03,0x3e1a00,0x3b1a04,0xc0008381a08,0x180012381b09,0x1e0015371b0a,0x220019361b0b,0x27001c351b0c,0x2b001f341b0d,0x5d00522f1b14,0x7900692d1b17,0x80006f2c1b18,0x8c00792c1b19,0xb9009e291c1e,0xc700aa2a1c1f,0xcb00ad2b1c1f,0xce00b02c1c1f,0xd200b32d1c1f,0xcb00af2e1c1e,0xd400b8301d1e,0xce00b4311d1d,0xd100b7321d1d,0xc800b0321d1c,0xcb00b3331d1c,0xc600af341d1b,0xc900b2351d1b,0xc000ab351d1a,0xc300ae361d1a,0xba00a7361d19]
  | 83 => #[0xbe00aa371d19,0xb500a3371d18,0xb900a6381d18,0xaf009f381d17,0xb300a3391d17,0xaa009b391d16,0xa500983a1d15,0x98008c3b1d13,0x9c00913c1d13,0x9300893c1d12,0x8f00863d1d11,0x86007e3d1d10,0x7e00763d1d0f,0x83007b3e1d0f,0x7a00743e1d0e,0x71006c3e1d0d,0x6e00693f1d0c,0x6600613f1d0b,0x5d00593f1d0a,0x5300513f1d09,0x93007f2b1b1a,0x8700752b1b19,0x6500582e1b15,0x220019371b0b,0x360035411a04,0x3d003c411905,0x450044411906,0x4e004b411907,0x560053411908,0x5d005a411909,0x65006141190a,0x6d006841190b,0x75006f41190c,0x7d007641190d,0x85007d41190e,0x81007a40190e,0x89008140190f,0x910087401910,0x99008e401911,0x98008d401811,0x9b008f3f1812,0xa300953f1813,0xa700983e1814,0xaf009e3e1815,0xb300a13d1816,0xbb00a73d1817,0xb700a43c1817,0xc000aa3c1818,0xc400ad3b1819,0xc100a93a1819,0xc900b03a181a,0xcc00b039171b,0xc900ad38171b,0xd100b338171c,0xce00b037171c,0xd300b336171d,0xd000b035171d,0xd800b635171e,0xd500b334171e,0xd700b332171f,0xd500b032161f,0xd100ad31161f,0xce00aa30161f,0xc1009d2d151f]
  | 84 => #[0xb700962d151e,0xb300922c151e,0xa9008b2c151d,0x9e00832c151c,0x9100772c141b,0x80006a2d1419,0x5700482f1315,0x510043301314,0x410034301313,0x35120d,0x36120c,0x36120b,0x37120b,0x3b1105,0x350034421003,0x420040431004,0xa00090490f10,0xad00974a0e12,0xb3009a4a0e13,0xb9009d4a0e14,0xc700a54b0e16,0xcd00a84b0e17,0xd300aa4b0e18,0xd100a44b0d18,0xd600a64b0d19,0xe600aa4a0d1c,0xe900a34a0c1d,0xe700a2490c1d,0xed00a3490c1e,0xec00a3480c1e,0xea00a2470c1e,0xf000a3470c1f,0xec009a470b1f,0xea0099460b1f,0xe80099450b1f,0xe60098440b1f,0xe0008e430a1f,0xde008d420a1f,0xdc008c410a1f,0xd6008c410a1e,0xd4008b400a1e,0xcd00803f091e,0xc6007f3f091d,0xc3007e3e091d,0xbd007c3e091c,0xb9007b3d091c,0xb300793d091b,0xaf00773c091b,0xa900753c091a,0xa0006a3b081a,0x9900683b0819,0x9300653b0818,0x8e00623a0818,0x87005f3a0817,0x80005b3a0816,0x760050390716,0x6e004c390715,0x660048390714,0x5e0043390713,0x55003d390712,0x4c0037390711,0x41002f390710,0x30002039060f,0x21001339060e]
  | 85 => #[0x39060d,0x800023a060c,0x3a060b,0x3a060a,0x3b0508,0x3c0506,0x3d0504,0x3d0402,0x3e0401,0x370037430007,0x400040440008,0x48004845000a,0x55005547000d,0x5b005b48000e,0x810081500017,0x90009054001c,0x93009355001e,0x93009355011e,0x93009355011f,0xc3008852031e,0xc1008852031d,0xbf008451031d,0xbd00744d0519,0xbb006f4c0519,0xb6006f4c0518,0xb4006a4b0518,0xb0006a4b0517,0xa900654a0516,0xa20060490515,0x97005e470613,0x93005e470612,0x90005e460612,0x80006445070f,0x77006044070e,0x72005d44070d,0x68005843070c,0x63005543070b,0x58004d42070a,0x530049420709,0x4d0045420708,0x480042410808,0x42003d410807,0x3c0038410806,0x2d002a400805,0x250023400804,0x1d001c400803,0x140014400802,0x3f0901,0x3f0902,0x3f0903,0xc000a3f0904,0x1c001a3f0905,0x1d001b3f0a05,0x2800253f0a06,0x32002e3f0a07,0x3a00363f0a08,0x43003d3f0a09,0x53004b400a0a,0x5a0051400a0b,0x81006f410b10,0x840072420b10,0x8b0076420b11,0x910079420b12,0x94007c430b12]
  | 86 => #[0x9c0083430c13,0xa30087430c14,0xa50089440c14,0xac008c440c15,0xb40091450c16,0xbb0094450c17,0xbd0095460c17,0xc30098460c18,0xc50099470c18,0xe800ab4b0d1c,0xee00ac4b0d1d,0x10400b84f0e1f,0x10600b9500e1f,0x10900c1500f1f,0x10b00c1510f1f,0x10c00c2520f1f,0x10f00c952101f,0x11100ca53101f,0x10700ce53111d,0x10100cc53111c,0xff00cb52111c,0xf300c752111a,0xeb00c3511119,0xe500c0511118,0xe500c3501218,0xdf00c0501217,0xd900bc501216,0xd600bb4f1216,0xd000b74f1215,0xc800b24e1214,0xc000ac4d1213,0xba00a84d1212,0xb800a84c1312,0xb200a34c1311,0xb000a14b1311,0xaa009d4b1310,0x9b00914a130e,0x92008949130d,0x70006c461409,0x3a1508,0x391509,0x391609,0x39160a,0xa000638160b,0x5e0054361611,0x6a005e361612,0x76006a361713,0x810073361714,0x8a007b361715,0x940083361716,0x9d008b361717,0xa70092361718,0xb4009d371719,0xbc00a337171a,0xc500aa37171b,0xcb00b038181b,0xd300b638181c,0xd600b939181c,0xdf00be39181d,0xe200c13a181d,0xea00c73a181e,0xed00c93b181e,0xf000cc3c181e,0xf800d13c181f]
  | 87 => #[0xfb00d33d181f,0x10000d93e191f,0x10200db3f191f,0x10500dd40191f,0x10700df41191f,0x10900e042191f,0x10300dd43191e,0x10500de44191e,0xfd00da44191d,0x10100de451a1d,0xfb00db461a1c,0xf300d6461a1b,0xf500d8471a1b,0xee00d3471a1a,0xe600ce471a19,0xe800cf481a19,0xe100ca481a18,0xda00c5481a17,0xd300c0481a16,0xcc00ba481a15,0xc500b7481b14,0xbe00b1481b13,0xb700ab481b12,0xb000a5481b11,0xa7009d471b10,0xa00097471b0f,0x990091471b0e,0x8f0088461b0d,0x880082461b0c,0x200020411c01,0x3e1c00,0x3b1c04,0x190012381c08,0x2d0021351c0c,0x310024341c0d,0xbf00a42a1d1e,0xc900ad2a1d1f,0xcd00b02b1d1f,0xd100b32c1d1f,0xd800bb311d1e,0x840077331c15,0x7f0071321c15,0x8a007b321c16,0x850076311c16,0x900080311c17,0x8b007b301c17,0xa900912b1b1c,0xa5008d2a1b1c,0xb000962a1b1d,0x46003e341910,0x40003935190f,0x2e002835190e,0x3a003436190e,0x26002136190d,0x1c001737180c,0x14001038180b,0x8000638180a,0xb000839180a,0x30002391809,0x300023a1809,0x3a1808,0x3b1806,0x350034411704,0x3d003c411705]
  | 88 => #[0x450043411706,0x4d004a411707,0x520050421707,0x590057421708,0x61005d421709,0x68006442170a,0x70006b42170b,0x6f006a42160b,0x76007042160c,0x7e007742160d,0x85007d42160e,0x8d008342160f,0x940089421610,0x910086411610,0x98008c411611,0xa00092411612,0xa70098411613,0xa50096401613,0xac009c401614,0xab009a401514,0xb2009f401515,0xae009c3f1515,0xb600a13f1516,0xbd00a73f1517,0xba00a43e1517,0xc200a93e1518,0xc600ab3d1519,0xca00ae3c151a,0xcd00ad3b141b,0xd500b23b141c,0xd100af3a141c,0xce00ac39141c,0xd600b139141d,0xd300af38141d,0xd800b137141e,0xd400ae36141e,0xce00a735131e,0xd700ad35131f,0xd300aa34131f,0xd000a733131f,0xcd00a432131f,0xc900a131131f,0xc6009d31121f,0xc3009a30121f,0xb600912f121e,0xa800872e121d,0xa500822e111d,0x9b007c2e111c,0x9100742e111b,0x87006c2e111a,0x7c00642e1119,0x6d00562e1018,0x6700532f1017,0x5b00482f1016,0x550044301015,0x27001b310f12,0x1e0014320f11,0x320f10,0x360e0b,0x370e0b,0x370e0a,0x380e09,0x3c0d03,0x2f002f420d02]
  | 89 => #[0x340033420c03,0x40003f430c04,0xa200894a0b11,0xaa008d4b0b12,0xad00894b0a13,0xb3008b4b0a14,0xb5008c4c0a14,0xba008d4c0a15,0xc0008e4c0a16,0xc5008e4c0a17,0xc200844c0917,0xc700854c0918,0xcf00854d0919,0xcd00854c0919,0xd200854c091a,0xd400854d091a,0xd700854c091b,0xdd00854c091c,0xe000794b081e,0xd9006c4a071e,0xde006c4a071f,0xdc006c49071f,0xda006c48071f,0xd8006c47071f,0xd2005e47061f,0xd0005e46061f,0xce005e45061f,0xcc005e44061f,0xc7005e44061e,0xbe005043051e,0xbb005042051e,0xb4005041051d,0xb2005040051d,0xad005040051c,0xa5004140041c,0xa100413f041c,0x9c00413f041b,0x9900413e041b,0x9400403e041a,0x8a003f3d0419,0x7b00303d0318,0x76002f3c0318,0x71002f3c0317,0x6b002e3c0316,0x65002c3b0316,0x5f002b3b0315,0x59002a3b0314,0x5200283b0313,0x46001a3b0213,0x3f00183b0212,0x3500133a0212,0x3800163b0211,0x1f00093a0210,0xa00013a020f,0x3a020e,0x3b020d,0x3b010d,0x3b010c,0x3b010b,0x3b010a,0x3b0109,0x3b0108,0x3c0108,0x3c0107]
  | 90 => #[0x3c0006,0x3d0005,0x3d0004,0x6500654a000f,0x6a006a4b0010,0x7800784e0014,0x90009054011e,0xc2008451031e,0xbe008150031d,0xbc007c4f031d,0xb8006a4b0519,0xab0060490517,0xa4005b480516,0x9f005b480515,0xa1005e470615,0x9c005e470614,0x95005e460613,0x8d005d450612,0x87005d450611,0x7c006244070f,0x79005f43070f,0x73005d43070e,0x6e005a43070d,0x64005442070c,0x5e005142070b,0x53004941070a,0x4d0044410709,0x470040410708,0x3b0036400807,0x340030400806,0x2e002c400a05,0x360033400a06,0x3d0039400a07,0x450040400a08,0x4c0045400a09,0x5f0055410a0b,0x880075430b10,0x8e0078430b11,0x97007e440b12,0xa20088450c13,0xa8008b450c14,0xb10090460c15,0xb70093460c16,0xb90095470c16,0xbf0097470c17,0xc20098480c17,0xc8009a480c18,0xea00ac4c0d1c,0xf200ad4d0d1d,0x11200ca54101f,0x10c00c954101e,0x10600c854101d,0xfb00ca53111b,0xed00c4521119,0xe700c4511218,0xb700a64c1212,0x3a1609,0x610058381610,0x6c0061381611,0x76006a381612,0x810074381713,0x8b007c381714,0x940084381715,0x9d008c381716]
  | 91 => #[0xa60093381717,0xaf009a381718,0xbb00a4391719,0xc400aa39171a,0xcf00b33a171b,0xd100b63a181b,0xda00bc3a181c,0xdd00be3b181c,0xe800c73c181d,0xeb00c93d181d,0xf300ce3d181e,0xf600d13e181e,0x10000d83f181f,0x10300da40181f,0x10a00e143191f,0x10c00e344191f,0x10600e045191e,0x10800e146191e,0x10200de47191d,0x10400e1471a1d,0x10600e3481a1d,0xfe00de481a1c,0xf700d9481a1b,0xf900db491a1b,0xf200d6491a1a,0xea00d1491a19,0xe300cc491a18,0xe500ce4a1a18,0xde00c94a1a17,0xd700c44a1a16,0xce00bd491a15,0xc800b9491b14,0xc100b3491b13,0xa900a0481b10,0xb8009f2b1d1d,0xc300a82b1d1e,0xdb00be321d1e,0xd500ba331d1d,0xd800bd341d1d,0xd200b9351d1c,0xd600bc361d1c,0xcd00b5361d1b,0xd000b8371d1b,0xc700b1371d1a,0xca00b5381d1a,0xc200ae381d19,0xc500b1391d19,0xbc00aa391d18,0xbb00aa3b1d17,0xad009f3c1d15,0xa500983c1d14,0xa9009c3d1d14,0xa000953d1d13,0x9c00923e1d12,0x94008a3e1d11,0x8b00833e1d10,0x9000883f1d10,0x8800803f1d0f,0x7f00793f1d0e,0x7700713f1d0d,0x7c0077401d0d,0x74006f401d0c,0x6c0068401d0b,0x630060401d0a]
  | 92 => #[0x5b0058401d09,0x79006c311c15,0x7f0071301c16,0x8600762f1c17,0xa00089291b1c,0x2e002938180c,0x540052411708,0x5c0059411709,0x64006041170a,0x6c006741170b,0x6b006641160b,0x73006d41160c,0x7a007341160d,0x82007a41160e,0x7e007640160e,0x86007d40160f,0x8e0083401610,0x95008a401611,0x99008c3f1612,0xa000923f1613,0xa400943e1614,0xa300923e1514,0xaa00983e1515,0xae009a3d1516,0xb2009d3c1517,0xba00a33c1518,0xbf00a53b1519,0xbb00a23a1519,0xc300a73a151a,0xc600a739141b,0xca00a938141c,0xc700a637141c,0xcc00a936141d,0xc800a635141d,0xd100ab35141e,0xce00a834141e,0xca00a533141e,0xc700a233131e,0xc6009e30131f,0xc2009b2f131f,0xbf00972f121f,0xbb00942e121f,0xae008a2d121e,0xa400832d121d,0xa1007f2d111d,0x9c007b2c111d,0x9200732c111c,0x87006b2c111b,0x8c00702d111b,0x8200672d111a,0x76005e2d1119,0x6600502d1018,0x60004c2e1017,0x9a0084490b10,0x9f0087490b11,0xa7008b4a0b12,0xa500864a0a12,0xab00884a0a13,0xb000894a0a14,0xb8008c4b0a15,0xbe008d4b0a16,0xc3008e4b0a17,0xc000844b0917,0xc500844b0918]
  | 93 => #[0xcb00854b0919,0xd000854b091a,0xd500854b091b,0xd900794a081d,0xd7007949081d,0xdd007949081e,0xdb007948081e,0xd5006c48071e,0xd6006c46071f,0xd4006c45071f,0xca005e43061f,0xc8005e42061f,0xc6005e41061f,0xc1005e41061e,0xb9005041051e,0xb7005040051e,0xb400503f051e,0xaf004f3f051d,0xab004f3e051d,0xa2004e3d051c,0x9a00403d041c,0x9500403d041b,0x90003f3c041b,0x8b003f3c041a,0x86003e3b041a,0x81003d3b0419,0x71002e3b0318,0x6b002c3a0318,0x65002b3a0317,0x5f002a3a0316,0x510024390315,0x490022390314,0x41001e390313,0x320011390213,0x27000c390212,0x190006390211,0x390210,0x39020f,0x39020e,0x39020d,0x3a010d,0x3a010c,0x3a010b,0x3a010a,0x3b0107]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (47/100) (1/2) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 5997 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_5632 : ∀ i : Fin 32, validPacked (5632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5664 : ∀ i : Fin 32, validPacked (5664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5696 : ∀ i : Fin 32, validPacked (5696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5728 : ∀ i : Fin 32, validPacked (5728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5760 : ∀ i : Fin 32, validPacked (5760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5792 : ∀ i : Fin 32, validPacked (5792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5824 : ∀ i : Fin 32, validPacked (5824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5856 : ∀ i : Fin 32, validPacked (5856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5888 : ∀ i : Fin 32, validPacked (5888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5920 : ∀ i : Fin 32, validPacked (5920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5952 : ∀ i : Fin 32, validPacked (5952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_5984 : ∀ i : Fin 13, validPacked (5984+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 5997) : validPacked i := by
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
  by_cases h5632 : i < 5664
  · have hh := validCert_5632 ⟨i-5632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5664 : i < 5696
  · have hh := validCert_5664 ⟨i-5664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5696 : i < 5728
  · have hh := validCert_5696 ⟨i-5696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5728 : i < 5760
  · have hh := validCert_5728 ⟨i-5728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5760 : i < 5792
  · have hh := validCert_5760 ⟨i-5760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5792 : i < 5824
  · have hh := validCert_5792 ⟨i-5792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5824 : i < 5856
  · have hh := validCert_5824 ⟨i-5824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5856 : i < 5888
  · have hh := validCert_5856 ⟨i-5856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5888 : i < 5920
  · have hh := validCert_5888 ⟨i-5888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5920 : i < 5952
  · have hh := validCert_5920 ⟨i-5920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h5952 : i < 5984
  · have hh := validCert_5952 ⟨i-5952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_5984 ⟨i-5984,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨219,37,640,24⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x1700170016001600150014001400130013001200110010000f000e000d000c,0x210021002100200020001f001e001e001d001c001b001a0019001900180018,0x27002700270027002700270026002500250025002400240023002200220022,0x29002900290029002900280028002800280028002800280028002800280028,0x31003000300030002f002e002e002d002c002c002c002b002b002b002a0029,0x3d003d003c003c003b003a0039003800370037003600350034003400330032,0x48004800470047004600450045004400430043004200410040003f003e003e,0x54005300530052005100510050004f004f004e004d004c004b004a004a0049,0x5f005e005e005d005c005c005b005a005a0059005800570056005600550055,0x6b006a006a0069006800670066006600650065006400630063006200610060,0x7700770076007500740073007300720071007100700070006f006e006d006c,0x83008300820081008100800080007f007e007d007c007b007b007a00790078,0x89008900890088008700870087008700860086008600860085008500840083,0x8e008e008d008d008d008d008c008b008b008b008b008b008a008900890089,0x980097009600960095009400930093009300920092009100910090008f008f,0xa400a300a200a100a000a0009f009e009d009c009b009b009a009a00990099,0xb000af00ae00ad00ad00ac00ab00aa00a900a800a800a700a600a600a500a5,0xbd00bd00bc00bb00ba00b900b800b700b600b500b400b400b300b300b200b1,0xca00c900c800c700c600c600c500c400c400c300c200c200c100c000bf00be,0xd200d100d100d000d000cf00cf00ce00ce00cd00cd00cc00cc00cb00cb00ca,0xdb00da00da00d900d900d800d800d700d700d600d600d500d400d300d200d2,0xe200e200e100e100e000e000e000df00df00df00de00dd00dd00dc00dc00dc,0xe800e800e800e700e600e600e500e500e500e400e400e400e300e300e300e2,0xf000f000ef00ef00ee00ed00ec00ec00ec00eb00eb00ea00e900e900e900e8,0xf900f800f700f700f600f600f500f500f400f300f300f200f200f100f100f0,0x106010501040104010301020101010000ff00ff00fe00fe00fd00fc00fb00fa,0x110010f00ba00b900b800b8010e010d010c010c010b010a0109010801070107,0x11e011d011c011b011a01190118011701160116011501140113011201110111,0x12b012a0129012801280127012701260125012401230122012201210120011f,0x132013201320131013101310130012f012f012e012e012e012d012d012c012c,0x138013701360136013601360136013501350134013401330133013301330132,0x13f013e013d013d013c013b013b013a013a013a013901390139013901380138,0x14a01490148014701460146014501440143014201410141014101400140013f,0x15501550154015301530152015101500150014f014f014e014d014c014b014a,0x1600160015f015e015e015d015c015c015b015a015a01590159015801570156,0x169016901680058005801670167016701660165016401640163016201620161,0x17501740174017301720172017101710170016f016e016e016d016c016b016a,0x1840183018201810180017f017f017e017d017c017b017a0179017801770176,0x18e018d018c018b018a01890189018801880188018701870186018601850185,0x19201920192019101910191019101900190019001900190018f018f018f018e,0x194019401940193019301920192019201920192019201920192019201920192,0x19d019c019b019b019a01990199019801980197019701960196019601950194,0x1a601a501a501a401a401a301a301a201a201a101a101a001a0019f019e019d,0x1b401b301b201b101b001af01ae01ad01ad01ac01ab01aa01a901a801a701a6,0x1bb00020001000100000000000001ba01b901b901b801b701b601b601b501b5,0x1c601c601c501c401c301c201c201c101c001bf01be01bd01bd01bc00040004,0x1d201d101d001d001cf01ce01cd01cd01cc01cc01cb01ca01c901c801c801c7,0x1dc01db01da01da01d901d801d801d701d701d701d601d601d501d401d301d3,0x1e401e401e301e301e201e101e101e001e001e001df01df01df01de01dd01dc,0x1ea01e901e801e801e801e801e701e701e701e601e601e601e501e501e501e4,0x1ee01ee01ed01ed01ed01ec01ec01ec01eb01eb01eb01eb01eb01ea01ea01ea,0x1f601f501f401f401f301f301f201f201f101f101f101f001f001ef01ef01ef,0x2010201020001ff01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20d020d020c020c020b020b020a020902080207020602060205020402030202,0x21b021a021902180217021702160215021502140213021202110210020f020e,0x226022502240224022302230222022202210220021f021e021d021d021c021c,0x22f022f022d022e022d022b022c022b022a022a022902290228022802270227,0x236023502340234023402330233023302320232023202310230023002300230,0x23c023c023b023b023b023a023a023902380238023802370237023702360236,0x245024402440243024202420241024002400240023f023f023f023e023e023d,0x24f024e024d024d024c024b024a024a02490248024802470247024602460246,0x25a025902580258025702570256025502550254025402530252025102500250,0x1ba01ba01b90262026102610260025f025f025e025d025c025b025a]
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

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨219,37,664,24⟩
def refs1 : Array ℕ := #[0x26e026d026c026c026b026a026a026902680268026702660265026502640263,0x27902790278027802770276027602750275027402730272027102710270026f,0x28402840284028302830282028102810280027f027e027d027c027c027b027a,0x289028902890289028902890288028802880288028702870286028502850285,0x28c028c028c028c028c028b028b028b028b028b028b028b028b028a028a028a,0x2940293029302930292029202920291029002900290028f028f028e028d028c,0x2a102a0029f029f029e029d029c029b029a029a029902980297029702960295,0x2ad02ad02ac02ab02aa02a902a902a802a702a702a602a502a402a302a202a2,0x16501640164016301620162016102b402b402b302b202b102b002af02af02ae,0x2bf02be02be02bd02bc02bc02bb02ba02ba02b902b802b702b602b602b502b5,0x2c902c802c802c702c602c502c402c402c302c302c202c102c102c0015d015d,0x2d502d502d402d302d202d102d102d002cf02cf02ce02ce02cd02cc02cb02ca,0x2e002e002df02de02de02dd02dd02dc02db02db02da02d902d902d802d702d6,0x2e602e602e602e602e502e402e402e402e302e302e302e302e202e202e102e0,0x2eb02eb02ea02ea02ea02ea02e902e902e902e802e802e802e702e602e602e6,0x2f602f502f402f302f202f102f002f002f002ef02ef02ee02ee02ee02ed02ec,0x3020301030002ff02fe02fe02fd02fc02fb02fa02f902f902f802f802f702f7,0x30c0107010601050105030b030a030903080307030703060305030503040303,0x317031703160315031403130312031203110310030f030e030d030d01090108,0x3230322032103210320031f031e031d031d031c031b031b031a031a03190318,0x32b032a032a0329032903280328032703270326032603250325032403240323,0xdb00da00da0331033103300330032f032f032e032e032d032c032c032b032b,0xe200e200e100e100e000e000e000df00df00df00de00dd00dd00dc00dc00dc,0x33703370337033603350335033403340334033303330333033200e300e300e2,0x33f033f033e033e033d033c033b033b033b033a033a03390338033803380337,0x34803480347034603450345034403440343034203420341034103400340033f,0x3550354035303530352035203510350034f034e034d034d034c034b034a0349,0x363036203610360035f035e035d035c035b035b035a03590358035700af0356,0x37203710370036f036e036d036c036b036a0369036803670366036503640364,0x37f037e037d037c037c037b037b037a03790378037703760376037503740373,0x385038503850384038403840383038303830382038203820381038103800380,0x38b038a03890389038903890389038803880387038703870387038603860385,0x3910390038f038f038e038e038e038d038d038d038c038c038c038c038b038b,0x39c039b039a0399039803980397039603950395039403930393039203920391,0x3a803a703a603a503a503a403a303a203a203a103a103a0039f039e039d039c,0x3b203b203b103b003b0006003af03af03ae03ad03ad03ac03ac03ab03aa03a9,0x3b603b603b503b403b403b303b3005600550054005300530052005100510050,0x3c103c003c003bf03be03be03bd03bd03bc03bb03ba03ba03b903b903b803b7,0x3d003cf03ce03cd03cc03cb03cb03ca03c903c803c703c603c503c403c303c2,0x3da03d903d803d803d703d603d603d503d503d503d403d303d203d203d103d1,0x3dc03dc03dc03dc03dc03dc03dc0194019401940194019303db03db03db03da,0x3de03de03de03de03de03dd03dd03dd03dd03dc03dc03dc03dc03dc03dc03dc,0x3e703e603e503e503e403e303e303e203e203e103e103e003e003e003df03de,0x3f003ef03ef03ee03ee03ed03ed03ec03ec03eb03eb03ea03ea03e903e803e7,0x3fe03fd03fc03fb03fa03f903f803f703f703f603f503f403f303f203f103f0,0x407040604050405040404040404040304020402026204010400040003ff03ff,0x1c601c601c501c50410040f040f040e040d040c040b040a040a040904080408,0x41b041a041904190418041704160416041504150414041304120411041101c7,0x1dc01db01da01da01d901d801d8024702470247041f041f041e041d041c041c,0x4240424042304230422042104210420042001e001df01df01df01de01dd01dc,0x1ea01ea04280428042804280427042704270426042604260425042504250424,0x1ee01ee01ed01ed01ed01ec01ec01ec01eb01eb01eb01eb01eb01ea01ea01ea,0x1f601f501f401f401f301f301f201f201f101f101f101f001f001ef01ef01ef,0x2010201020001ff01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20d020d020c020c020b020b020a020902080207020602060205020402030202,0x21b021a021902180217021702160215021502140213021202110210020f020e,0x226022502240224022302230222022202210220021f021e021d021d021c021c,0x22f022f022d022e022d022b022c022b022a022a022902290228022802270227,0x42f042e042d042d042d042c042c042c042b042b042b042a0429042904290230,0x23c023c023b023b023b023a023a023a043104310431043004300430042f042f,0x437043604360435043404340433043204320240023f023f023f023e023e023d,0x24f024f043e043e043d043c043b043b043a0439043901d701d7043804380438,0x44704460445044504440444044304420442044104410440043f025102500250,0x2630263044f044f044e01b804010401044d044c044c044b044a044904480447]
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

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨256,37,640,24⟩
def refs2 : Array ℕ := #[0xc000a04530009045200070007045100050005000400030450000200010000,0x45900170458045800150457001404560013045500110011000f000e0454000c,0x2100210021045c0020001f001f001e001d045b001b001b00190019045a0018,0x45d045d045d045d045d045d0026002500250025002400230023002200220022,0x2a002a002a002a002a045e045e045e045e045e045e045e045e045e045e045e,0x46404640464003104630462046104610460046004600460002c002c045f045f,0x46d046c046b046b046a04690468046804670467046704660466046604650465,0x47804780477047704760475047404730472047104700470046f046f046e046e,0x5400530053005200510051005003b203b2047c004d004d047b047a047a0479,0x480047f047f047e047d047d005b005a005a0059005800570056005600550055,0x48d048c048b048a048a04890488048804870486048504840484048304820481,0x49804970497049604950494049304930492049104900490048f048f048e048d,0x4a304a204a204a104a004a004a00081049f049e049d049c049b049b049a0499,0x8a008a008a04a504a504a50088008800880088008700870087008704a404a3,0x8e008e008d008d04a904a904a804a704a704a704a704a704a604a604a6008a,0x98009700960096009400940093009304ac00920092009104ab04aa008e008e,0xa400a300a200a104ad00a0009f009e009d009d009b009b009a009a00990099,0xb000af00ae00ad00ad04b000ab00ab00a904af00a804ae00a600a600a500a5,0xbd00bd00bb00bb00ba04b200b804b100b600b500b400b400b300b300b200b1,0x4bc04bb04ba04b904b804b800c504b704b704b600c200c204b504b400bf04b3,0x4c404c304c304c204c204c104c104c004c004bf04bf04be04be04bd04bd04bc,0x4cd04cc04cb04ca04ca04c904c904c904c804c704c704c704c604c504c404c4,0x4d000e400e400e400e300e300e200e200e200e100e104cf04ce04ce04ce04cd,0x4d504d504d504d504d404d404d404d404d304d204d204d104d104d104d004d0,0x4df04df04de04dd04dc04db04da04da04da04d904d904d804d704d704d704d6,0x4e904e804e704e704e604e604e504e504e404e304e304e204e104e004e004df,0x4ef0105010404ee0103010204ed010004ec04ec00fe00fe04eb00fb00fb04ea,0x110010f00ba00b900b800b8010e010d010c010c010b010a0109010801070107,0x11e011d011c011b011a01190118011701160116011501140113011201110111,0x12b012a0129012801280127012701260125012401230122012201210120011f,0x4f404f404f404f304f304f304f204f104f1012e04f004f0012d012d012c012c,0x13a04f804f704f704f7013701370137013704f604f604f504f504f504f504f4,0x4fe04fd04fc04fc04fc04fb04fb04fa04fa04fa04fa04f904f904f9013a013a,0x50a05090508050705060506050505040503050205010500050004ff04ff04ff,0x5150514051305120512051105110510050f050e050e050d050d050c050b050a,0x1600160015f015e015e051c02c002c0051b051a051a05190518051705160516,0x16901690168051d005801670167016701660165016401640163016201620161,0x5260525052505240523052305220522017005210520016e051f016c016b051e,0x530052f052f052e052e052d052d052c052b017d052a017b0529017905280527,0x18f0537018d05360535018a018a053405330533053205320531053105300530,0x192019201920191019101910191019001900190019001900538018f018f018f,0x194019401940193019301920192019201920192019201920192019201920192,0x19d0539019b019b019a01990199019801980197019701960196019601950194,0x1a6053f01a5053e01a4053d053d053c053c053b053b053a053a019f019f019d,0x544054301b201b201b001b001ae054201ad054101ab01ab01a901a901a70540,0x1bb00020001000100000000000001ba01b901b901b801b7054601b6054501b5,0x54d054d054c054b054a05490549054801bf01bf01be01bd01bd01bc05470547,0x5570557055605560555055505540554055305530552055205510550054f054e,0x55d055d055c055c055c055b055b055a05590559043a043a043b043b05580558,0x1e601e601e601e6056205620561056101e201e20560055f055f055f055e055e,0x56605650564056405640564056305630563056301e801e801e801e701e701e7,0x56c056c056b056a056a05690569056905680568056705670567056605660566,0x1f6057201f401f40571057105700570056f056f056f056e056e056d056d056d,0x2010201020001ff01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20d020d020c020c020b020b020a020902080207020602060205020402030202,0x21b021902190218021702170573021502150214021302120211020f020f020e,0x225057a0579057905780578022205770576021f021f0575021d021d05740574,0x5810581058005800580057f057f057f057e057e057d057d057c057c057b057b,0x238023805860586058605860585058505840584058305830582058205820582,0x58b058a058a058a05890589023c058805880587058705870239023902390239,0x1d901d9059205910591059105900590058f058f058e058e058d058d058c058c,0x59b059a05990599059805980597059705960596059505940594059301d801d8,0x5a605a505a405a405a305a205a105a005a0059f059f059e059d059d059c059c,0x1ba01ba05aa0262026105a905a8025f025f05a7025c025c025b05a6]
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

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨256,37,664,24⟩
def refs3 : Array ℕ := #[0x26f026d05ae026c05ad026a026a05ac026802680267026605ab026502640263,0x5b4027905b305b3027705b2027605b1027505b0027302730271027105af026f,0x2840284028405b6028302820282028102800280027e027e027c027c05b5027a,0x5b705b705b705b705b705b70288028802880288028702860286028502850285,0x28d028d028d028d028d028c028c028c028c028c028c028c028c002900290029,0x5bd05bd05bd029405bc05bc05bb05bb05ba05ba05ba05ba029005b905b805b8,0x5c605c505c405c405c305c305c205c205c105c105c105c005c005c005bf05be,0x5d205d205d105d005cf05ce05cd05cc05cb05ca05c905c905c805c805c705c7,0x165016401640163016201620161047e047e047f02b202b205d505d405d405d3,0x5d905d805d805d705d605d602bb02ba02ba02b902b802b702b602b602b502b5,0x5e405e305e205e105e105e005df05df05de05dd05dc05db05db05da051c051c,0x5f005ef05ef05ee05ed05ec05eb05ea05e905e805e705e705e605e605e505e4,0x5fa05f905f905f805f705f705f702de05f605f605f505f405f305f305f205f1,0x2e702e702e702e702e705fd05fc05fc05fc05fc02e402e402e402e405fb05fa,0x2eb02eb02ea02ea0601060106000600060005ff05ff05ff05fe05fe05fe02e7,0x2f602f502f402f302f102f102f002f0060402ef02ef02ee06030603060202eb,0x3020301030002ff060602fe02fd02fc02fb060502f902f902f802f802f702f7,0x30c01070106010501050609030a030a03080608030706070305030503040303,0x3170317031503150314060b0312060a03110310030f030e030d030d01090108,0x61406130612061206110610031e060f060f060e031b031b060d060d0319060c,0x61c061b061b061a061a06190619061806180617061706160616061506150614,0x4cd04cc04cb04cb04cb062006200620061f061e061e061e061d061d061c061c,0x4d000e400e400e400e300e300e200e200e200e100e104cf04ce04ce04ce04cd,0x62606260626062506240624062406240623062206220621062104d104d004d0,0x62f062f062e062d062c062c062b062b062b062a062a06290628062806280627,0x63906390638063706360636063506350634063306330632063106300630062f,0x63f03540353063e03520352063d0350063c0607034d034d063b034a034a063a,0x363036203610360035f035e035d035c035b035b035a03590358035700af0356,0x37203710370036f036e036d036c036b036a0369036803670366036503640364,0x37f037e037d037c037c037b037b037a03790378037703760376037503740373,0x643064306430642064206420641064106410382064006400381038103800380,0x38d0648064706470647038a038a038a038a0646064606450645064406440643,0x64d064c064b064b064b03900390064a064a064a064a064906490649038d038d,0x6580657065606550654065406530652065106510650064f064f064e064e064e,0x6630662066106600660065f065f065e065d065c065c065b065b065a06590658,0x3b203b203b103b003b00481066a066a06690668066806670666066506640664,0x3b603b603b5066b03b403b303b3005600550054005300530052005100510050,0x674067306730672067106710670067003bc066f066e03ba066d03b903b8066c,0x67e067d067d067c067c067b067b067a067903c906780677067603c5067503c3,0x3db068503d903d9068403d703d706830682068206810680067f067f067e067e,0x3dc03dc03dc03dc03dc03dc03dc01940194019401940193068603db03db03db,0x3de03de03de03de03de03dd03dd03dd03dd03dc03dc03dc03dc03dc03dc03dc,0x3e703e703e503e503e403e303e303e203e203e103e103e003e003e003df03de,0x3f0068c03ef068b03ee068a068a06890689068806880687068703e903e903e7,0x690044903fc03fc03fa03fa03f8068f03f7068e03f503f503f303f303f1068d,0x40704060405040504040404040404030402040202620401044d0400044c03ff,0x54d054d054c054c0694069306930692040c040c040b040a040a040906910691,0x69d069d069c069c069b069b069a069a0699069906980698069706960695054e,0x55d055d055c055c055c055b055b069f0594059402490249024a024a069e069e,0x42604260426042606a106a106a006a0042201e20560055f055f055f055e055e,0x566056606a306a306a306a306a206a206a206a2042804280428042704270427,0x56c056c056b056a056a05690569056905680568056705670567056605660566,0x1f6057201f401f40571057105700570056f056f056f056e056e056d056d056d,0x2010201020001ff01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20d020d020c020c020b020b020a020902080207020602060205020402030202,0x21b021902190218021702170573021502150214021302120211020f020f020e,0x225057a0579057905780578022205770576021f021f0575021d021d05740574,0x5810581058005800580057f057f057f057e057e057d057d057c057c057b057b,0x431043106a806a806a806a806a706a706a606a606a506a506a406a406a40582,0x58b058a058a058a05890589023c023c023c023b023b023b023a023a023a023a,0x6ad06ad06ac06ab06ab06ab06aa06aa06a9058f058e058e058d058d058c058c,0x59b059b06b406b406b306b306b206b206b106b106b00559055906af06ae06ae,0x6be06bd06bc06bc06bb06ba06b906b806b806b706b706b606b5059d059c059c,0x2630263044f044f06c001b8040106bf0400044c044c069004490449044806be]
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

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨219,37,688,48⟩
def refs4 : Array ℕ := #[0x6cd06cc06cb06ca06c906c806c806c706c606c606c506c406c306c306c206c1,0x6d906d906d806d706d606d506d506d406d406d306d206d106d006d006cf06ce,0x6e306e306e306e206e206e106e006e006df06de06dd06dc06db06db06da06da,0x6e906e906e906e906e906e806e706e706e706e706e606e606e506e406e406e4,0x6ec06ec06ec06ec06ec06eb06eb06ea06ea06ea06ea06ea06ea06ea06ea06ea,0x6f306f206f206f206f106f106f106f006ef06ef06ef06ee06ee06ee06ed06ec,0x701070006ff06ff06fe06fd06fc06fb06fa06fa06f906f806f706f606f506f4,0x70c070c070b070b070a07090709070807070707070607050704070307020702,0x71807170717071607150715071407130713071207110710070f070e070e070d,0x72307220722072107200720071f071e071e071d071c071c071b071a07190719,0x72e072d072d072c072b072a0729072907280728072707260726072507240724,0x73b073b073a073907380737073707360735073507340733073207310730072f,0x7460746074507440744074307430742074107410740073f073f073e073d073c,0x74c074c074c074c074b074b074b074b074a0749074907490748074807470746,0x75207520751075107510750074f074f074f074f074f074f074e074d074d074c,0x75b075a07590759075807570756075607560755075507540754075407530753,0x769076807670766076507640763076207610760075f075f075e075e075d075c,0x775077407730772077207710770076f076e076d076d076c076b076b076a076a,0x78107810780077f077e077d077c077c077b077a077907790778077807770776,0x78c078b078a078a078907890788078707870786078507850784078407830782,0x32b032a032a03290329032803280327032703260326078e078e078d078d078c,0x790078f078f00d900d903300330032f032f032e032e032d032c032c032b032b,0x798079707960796079507950795079407940794079307920792079107910791,0x79f079f079f079e079d079c079b079b079b079a079a079a0799079907990798,0x7a807a707a607a607a507a407a307a307a307a207a207a107a007a007a0079f,0x7b107b107b007b007af07af07ae07ad07ac07ab07ab07aa07aa07a907a907a8,0x7be07bd07bc07bc07bb07bb07ba07b907b807b807b707b607b507b407b307b2,0x7cc07cb07ca07c907c807c707c607c507c407c407c307c207c107c007bf07bf,0x7da07d907d807d707d607d507d407d307d207d207d107d007cf07ce07cd07cd,0x7e707e607e507e407e407e307e307e207e107e007df07de07de07dd07dc07db,0x7ee07ee07ee07ed07ed07ed07ec07eb07eb07ea07ea07ea07e907e907e807e8,0x7f307f307f207f207f207f207f207f107f107f007f007ef07ef07ef07ef07ee,0x7fb07fa07f907f807f707f707f707f607f607f607f507f507f507f507f407f3,0x80608050804080308020801080007ff07fe07fe07fd07fd07fd07fc07fc07fb,0x81108110810080f080f080e080d080c080c080b080b080a0809080808070806,0x81b081b047c081a081a08190818081808170816081608150815081408130812,0x8260826082508240824082308230823082208210820081f081e081d081d081c,0x832083108310830082f082f082e082e082d082c082b082b082a082908280827,0x8410840083f083e083d083c083c083b083a0839083808370836083508340833,0x848019808470847019a08460846084508450845084403d40843084308420842,0x3dd03dd03dd03dd03dd03dd03dd019401940194019401940196019601960848,0x8490849084903de03de03dd03dd03dd03dd03dd03dd03dd03dd03dd03dd03dd,0x3e703e603e503e503e403e303e3084d084d084c084c084b084b084b084a0849,0x3f003ef03ef0851085108500850084f084f084e084e03ea03ea03e903e803e7,0x3fe03fd03fc03fb03fa03f903f803f703f703f603f503f403f303f203f103f0,0x4070406040504050404040404040403040204020262026105a8040003ff03ff,0x1c601c601c501c50410040f040f040e040d040c040b040a040a040904080408,0x41b041a04190419041801ce01cd01cd01cc01cc01cb01ca01c901c801c801c7,0x1dc01db01da01da01d901d801d8024702470247041f041f041e041d041c041c,0x1e401e401e301e301e201e101e101e001e001e001df01df01df01de01dd01dc,0x1e901e901e801e801e801e801e701e701e701e601e601e601e501e501e501e4,0x85508550854085408540853085308530852085208520852085201e901e901e9,0x85d085c085b085b085a085a0859085908580858085808570857085608560856,0x86808680867086608650864086308630862086208610860085f085e085e085d,0x8740874087308730872087208710870086f086e086d086d086c086b086a0869,0x88208810880087f087e087e087d087c087c087b087a08790878087708760875,0x88d088c088b088b088a088a0889088908880887088608850884088408830883,0x89708970896089508940892089308920891089108900890088f088f088e088e,0x89e089d089c089c089c089b089b089b089a089a089a08990898089808980898,0x8a308a308a208a208a208a108a108a108a008a008a0089f089f089f089e089e,0x8ac08ab08ab08aa08a908a908a808a708a708a708a608a608a608a508a508a4,0x8b508b508b408b408b308b208b108b108b008af08af08ae08ae08ad08ad08ad,0x8c008bf08be08be08bd08bd08bc08bb08bb08ba08ba08b908b808b708b608b6,0x6c106c108ca08ca08c908c808c708c708c608c508c508c408c308c208c108c0]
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

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨256,37,688,48⟩
def refs5 : Array ℕ := #[0x6ce06cc08ce06ca08cd06c806c808cc06c606c606c506c408cb06c306c206c1,0x8d506d908d408d306d608d206d508d106d408d006d206d206d006d008cf06ce,0x6e306e306e308d706e206e106e106e006df06df06dd06dd06db06db08d606da,0x8d908d908d908d908d908d806e706e706e706e706e606e506e506e406e406e4,0x6ed06ed06ed06ed06ed06ec06ec08da08da08da08da08da08da08da08da08da,0x8e108e108e106f308e008e008df08df08de08de08de08dd08dc08dc08db08db,0x8ea08e908e808e808e708e708e608e608e508e508e508e408e408e308e208e2,0x8f408f408f308f308f208f108f008ef05e308ee08ed08ed08ec08ec08eb08eb,0x71807170717071607150715071408f908f908f80711071108f708f608f608f5,0x8fd08fc08fc08fb08fa08fa071f071e071e071d071c071c071b071a07190719,0x90909080907090609060905090409040903090209010900090008ff08fe08fe,0x9150914091409130912091109100910090f090e090d090c090b090b090a0909,0x92007470747091f091e091d091d091c091b091b091a09190918091809170916,0x92309230923092309230923074c074c074c0922092109210921092109200920,0x752075207510751092709260925092509250925092509250924092409240923,0x75b075a07590759075707570756075609290755075507540928092807520752,0x769076807670766092a07640763076207610761075f075f075e075e075d075c,0x7750774077307720772092d07700770076e092c076d092b076b076b076a076a,0x7810781077f077f077e092f077c092e077b077a077907790778077807770776,0x937093609350935093409340788093309330932078507850931093107830930,0x61c061b061b061a061a06190619061806180617061709390939093809380937,0x93b093a04ca04ca04ca062006200620061f061e061e061e061d061d061c061c,0x940093f093f093f093e093e07970797079707960796093d093c093c093c093b,0x946094609460946094509440944094409430942094209410941094109400940,0x950094f094e094d094c094c094b094b094b094a094a09490948094809480947,0x95a095a09590959095809580957095609550954095409530952095109510950,0x95f07bd07bc095e07bb07bb095d07b904ae04ae07b707b6095c07b307b3095b,0x7cc07cb07ca07c907c807c707c607c507c407c407c307c207c107c007bf07bf,0x7da07d907d807d707d607d507d407d307d207d207d107d007cf07ce07cd07cd,0x7e707e607e507e407e407e307e307e207e107e007df07de07de07dd07dc07db,0x9640964096409630963096309620961096107ea0960096007e907e907e807e8,0x968096809670967096707f307f307f307f30966096609650965096509650964,0x96f096e096d096c096c096b096b096a096a096a096a09690969096907f60968,0x97b097a09790978097709760975097409730973097209710971097009700970,0x98609850984098309830982098209810980097f097f097e097e097d097c097b,0x81b081b047c081a081a098e098d098d098c098b098b098a0989098809870987,0x82608260825098f0824082308230823082208210820081f081e081d081d081c,0x9980997099709960995099509940994082d09930992082b0991082908280990,0x9a209a109a109a009a0099f099f099e099d083a099c0838099b099a09990834,0x1960197019801980199019a019a019b09a509a509a4068109a309a309a209a2,0x3dd03dd03dd03dd03dd03dd03dd019401940194019401940195019601960196,0x8490849084903de03de03dd03dd03dd03dd03dd03dd03dd03dd03dd03dd03dd,0x3e703e703e503e503e403e303e3084d084d084c084c084b084b084b084a0849,0x3f0068c03ef09a9085109a809a809a709a709a609a60687068703e903e903e7,0x690044903fc03fc03fa03fa03f8068f03f7068e03f503f503f303f303f1068d,0x4070406040504050404040404040403040204020262026102600400044c03ff,0x54d054d054c054c0694069306930692040c040c040b040a040a040906910691,0x69d069d069c069c069b055505540554055305530552055205510550054f054e,0x55d055d055c055c055c055b055b069f0594059402490249024a024a069e069e,0x1e601e601e601e6056205620561056101e201e20560055f055f055f055e055e,0x56505650564056405640564056305630563056301e801e801e801e701e701e7,0x9af09af09ae09ad09ad09ac09ac09ac09ab09ab09aa09aa09aa056505650565,0x85d09b5085b085b09b409b409b309b309b209b209b209b109b109b009b009b0,0x86808680867086608650864086308630862086208610860085f085e085e085d,0x8740874087308730872087208710870086f086e086d086d086c086b086a0869,0x88208800880087f087e087e09b6087c087c087b087a08790878087608760875,0x88c09bd09bc09bc09bb09bb088909ba09b90886088609b80884088409b709b7,0x9c509c509c409c309c309c209c209c209c109c109c009c009bf09bf09be09be,0x8a008a009ca09ca09ca09ca09c909c909c809c809c709c709c609c609c609c6,0x9d009cf09cf09cf09ce09cd09cc09cc09cc09cb09cb09cb08a108a108a108a1,0x9d809d809d709d609d609d609d509d509d409d409d309d309d209d209d109d1,0x9e109e109e009e009df09df09de09de09dd09dd09dc09db09db09da09d909d9,0x9ec09eb09ea09ea09e909e809e709e609e609e509e509e409e309e309e209e2,0x6c106c108ca08ca09f008c808c709ef09ee08c508c509ed08c208c208c109ec]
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

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨219,74,736,48⟩
def refs6 : Array ℕ := #[0x9fb09fa09f909f909f809f709f709f609f509f509f409f309f209f209f103b3,0xa090a080a070a070a060a050a040a030a020a010a0009ff09fe09fd09fc09fb,0xa140a140a140a130a130a120a110a110a100a0f0a0e0a0d0a0c0a0c0a0b0a0a,0xa1a0a190a190a190a190a190a180a180a180a180a170a170a170a160a160a15,0xa1d0a1d0a1d0a1d0a1c0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b0a1b,0xa230a220a220a220a210a210a210a2004a404a304a30a1f0a1f0a1f0a1e0a1d,0xa2f0a2e0a2d0a2d0a2c0a2c0a2b0a2a0a290a280a280a270a260a250a240a24,0xa3c0a3c0a3b0a3a0a390a380a370a360a350a340a330a330a320a320a310a30,0x7c20a470a470a460a450a450a440a430a430a420a410a400a3f0a3e0a3e0a3d,0xa510a500a500a4f0a4e0a4d0a4c0a4b0a4b0a4a0a490a490a480a480a4807c3,0xa5d0a5c0a5c0a5b0a5a0a590a580a580a570a560a550a540a540a530a520a52,0xa690a680a680a670a660a650a650a640a630a630a620a620a610a600a5f0a5e,0xa740a730a730a720a710a710a710a700a6f0a6e0a6e0a6d0a6c0a6c0a6b0a6a,0xa790a790a790a790a790a780a780a780a780a780a770a770a770a760a750a74,0xa7e0a7e0a7d0a7d0a7d0a7d0a7c0a7c0a7c0a7c0a7c0a7b0a7a0a7a0a7a0a79,0xa870a860a850a850a840a830a820a820a820a810a810a800a800a800a7f0a7e,0xa920a910a910a900a8f0a8f0a8e0a8e0a8d0a8c0a8b0a8a0a890a890a880a88,0x775077407730a980772092d07700770076e092c076d0a970a960a950a940a93,0xa9e0a9d0a9c0a9b0a9a077d077c077c077b077a07790779077807780a990776,0xca0aa60aa50aa5031f031f0aa4031d031d031c0aa30aa20aa10aa10aa00a9f,0xaaa0aa90aa90aa80aa80aa70aa700ce00ce00cd00cd00cc00cc00cb00cb00ca,0xab30ab20ab20ab10ab10ab00aaf0aaf0aaf0aae0aae0aad0aac0aac0aab0aab,0xaba0ab90ab90ab90ab80ab80ab80ab70ab70ab70ab60ab50ab50ab40ab40ab3,0xac20ac10ac10ac00abf0abf0abe0abe0abe0abd0abd0abc0abb0abb0abb0aba,0xaca0aca0ac90ac80ac7073a0ac60ac60ac60ac50ac40ac40ac30ac30ac30ac2,0xad20ad20ad10ad10ad00ad00acf0acf0ace0acd0acd0acc0acc0acb0acb0aca,0xadf0ade0add0adc0adb0adb0ada0ad90ad80ad80ad70ad60ad50ad40ad40ad3,0xaea0ae90ae80ae70ae60ae60ae50ae4071a071a071907180ae30ae20ae10ae0,0xaf80af70af60af50af40af30af20af10af00af00aef0aee0aed0aec0aeb0aeb,0xb050b040b030b020b020b010b010b000aff0afe0afd0afc0afc0afb0afa0af9,0xb0d0b0d0b0d0b0c0b0b0b0a0b090b090b090b080b080b080b070b070b060b06,0xb100b100b100b100b0f0b0f0b0f0b0f0b0f0b0e0b0e0b0e0b0e0b0e0b0e0b0d,0xb180b170b170b160b160b160b150b140b140b130b130b120b120b110b110b11,0xb240b230b220b210b200b1f0b1f0b1e0b1d0b1d0b1c0b1b0b1a0b190b190b18,0xb2e0b2e0b2d0b2c0b2c0b2b0b2a0b290b290b280b280b270b270b260b250b24,0xb390b390b380b370b370b360b350b350b340b330b330b320b320b310b300b2f,0xb450b450b440b430b420b410b410b410b400b3f0b3e0b3d0b3c0b3b0b3b0b3a,0xb4c0b4b0b4a0b490b480b480b4709ec08c108c209ed08c408c50b4608c608c7,0xb5206880b51053c0b50053d0b4f053e053f053f054005400b4e0b4e0b4d0b4d,0x84b084c084d084d03e303e303e403e503e50b5503e70b5403e90b5306870b52,0xb570b570b570b570b570b570b570b560b560b560b560849084a084b084b084b,0xb560b560b560b560b560b570b570b570b570b570b570b570b570b570b570b57,0xb610b600b5f0b5f0b5e0b5d0b5d0b5c0b5c0b5b0b5b0b5a0b5a0b590b580b56,0xb6e0b6d0b6c0b6b0b6a0b690b680b670b660b650b650b640b640b630b620b61,0x86b0b7a0b790b790b780b770b760b750b740b730b720b720b710b710b700b6f,0xb800b7f0874087408730873087308720b7e087108700b7d0b7c0b7c0b7b0b7b,0xb8a0b8a0b890b890b880b870b870b860b850b850b840b830b830b820b810b81,0x69d069d069c069c069b069b069a069a06990699069806980697069606950b8b,0x55d055d0b8d055c055c055b055b069f0594059402490249024a0b8c069e069e,0x1e701e601e601e60562056205610561056101e20560055f055f055f055e055e,0x56505650b8e0b8e056405640564056305630563056301e801e801e801e701e7,0xb900b9009ad09ad09ad09ac09ac09ac09ab09ab09ab09ab09ab0b8f05650565,0xb6c0b6a0b690b690b670b670b650b650b920b640b6409b109b109b00b910b91,0xb990b990b980b760b970b740b960b960b950b950b940b700b930b6e0b6e0b6c,0x1000100000404040304030ba002620b9f05a90b9e0b9e0b9d0b9c0b9b0b9a,0xd000c000c000a0453045304520ba3000704510ba200050ba1000300030450,0xbae0bae0bad0bad0bac0bab0baa0baa0ba90ba80ba70ba60ba50ba4000e000e,0xbb60bb60bb50bb40bb40bb30bb30bb30bb20bb20bb10bb10bb00bb00baf0baf,0xbbe0bbe0bbd0bbc0bbc0bbc0bbc0bbb0bba0bba0bba0bb90bb80bb70bb70bb7,0xbc40bc30bc30bc30bc20bc20bc20bc10bc10bc00bc00bc00bbf0bbf0bbf0bbe,0xbcd0bcd0bcc0bcb0bcb0bca0bc90bc90bc80bc80bc70bc60bc60bc60bc50bc5,0xbd80bd80bd70bd60bd50bd40bd30bd30bd20bd20bd10bd00bd00bcf0bcf0bce,0x67003be0be00bdf083108310bde0bdd0bdd0bdc0bdc0bdb0bda0bda0bd90bd9,0x3b303b3066b066b0be90be809900be70be60be50be40be30be20be20be10670]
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

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨219,37,784,48⟩
def refs7 : Array ℕ := #[0xbf30bf20bf10bf10bf00bef0bef0bee0bed0bed0bec0beb0bea016502b502b6,0xbfe0bfe0bfd0bfd0bfc0bfb0bfb0bfa0bfa0bf90bf80bf70bf60bf60bf50bf4,0xc080c080c080c070c070c060c050c050c040c030c020c010c000c000bff0bff,0xc0e0c0d0c0d0c0d0c0d0c0d0c0c0c0c0c0c0c0c0c0b0c0b0c0a0c090c090c09,0x5fe05fe05fe05fe05fe0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f,0xc140c130c130c130c120c120c120c110c100c100c1002e802e802e802e705fe,0xc200c200c1f0c1f0c1e0c1d0c1c0c1b0c1a0c1a0c190c180c170c170c160c15,0xc2c0c2c0c2b0c2b0c2a0c290c290c280c270c260c250c240c230c220c210c21,0x10a0c380c380c370c360c350c340c330c330c320c310c300c2f0c2e0c2e0c2d,0xc410c400c400c3f0c3e0c3e0c3d0c3c0c3c0c3b0c3a0c39030e030e030d030d,0xc4d0c4c0c4c0c4b0c4a0c490c480c480c470c470c460c450c450c440c430c42,0xc590c5900ed0c580c570c560c560c550c540c540c530c520c510c500c4f0c4e,0xc620c620c610c600c600c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5b04d904da0c5a,0xc670c670c670c670c660c660c660c660c650c650c650c650c640c640c630c62,0xc6b0c6b0c6a0c6a0c6a0c6a0c690c690c690c690c690c690c680c670c670c67,0xc730c720c710c710c700c6f0c6e0c6e0c6e0c6d0c6d0c6c0c6c0c6c0a7e0a7e,0xc7a0c790c780c77076407640763076207610760075f0c760c750c750c740c74,0x30c01070106010501050c8001020c7f04ed0c7e0c7e0c7d0c7c0c7c0c7b0c7b,0xc8100bd00bc00bb00ba00b900b800b8010e010d010c030e030d030d01090108,0xc8c0c8b0c8a0c8a0c890c890c880c870c870c860c850c850c840c840c830c82,0xc940c930c930c920c920c910c910c900c900c8f0c8f0c8e0c8e0c8d0c8d0c8c,0xc9c0c9b0c9b0c9a0c9a0c990c990c980c980c970c970c960c950c950c940c94,0xca30ca30ca20ca20ca10ca10ca10ca00ca00ca00c9f0c9e0c9e0c9d0c9d0c9d,0xca90ca90ca90ca80ca70ca70ca60ca60ca60ca50ca50ca50ca40ca40ca40ca3,0xcb20cb20cb10cb10cb00caf0cae0cad0cad0cac0cac0cab0caa0caa0caa0ca9,0xcb80cb80cb70cb70cb60cb60cb50cb50703070207020cb40cb40cb30cb30cb2,0xcc20cc10cc00bef0cbf0cbf0bf10bf20cbe0cbe0cbd0cbd0cbc0cbb0cba0cb9,0xccd0ccc0ccb0cca0cc90cc80cc70cc602b602b602b501650cc50cc40cc30cc3,0xcdc0cdb0cda0cd90cd80cd70cd60cd50cd40cd30cd20cd10cd00ccf0cce0cce,0xce90ce80ce70ce60ce60ce50ce50ce40ce30ce20ce10ce00ce00cdf0cde0cdd,0xced0ced0ced053605360536053505350535053405340cec0ceb0ceb0cea0cea,0xcf20cf20cf10cf10cf10cf10cf10cf00cf00cef0cef0cef0cef0cee0cee0ced,0xcf90cf80cf70cf70cf60cf60cf60cf50cf50cf50cf40cf40cf40cf30cf20cf2,0xd040d030d020d010d000d000cff0cfe0cfd0cfd0cfc0cfb0cfb0cfa0cfa0cf9,0xd0e0d0e0d0d0d0c0d0c0d0b08b60d0a0d0a0d090d090d080d070d060d050d04,0xd190d190d180d170d170d160d150d150d140d130d130d120d120d110d100d0f,0xd1f0d1f044e0d1e0d1e026302630263026402650d1d0d1d0d1c0d1b0d1b0d1a,0xd2406ba06ba0d2306bd06bd044704470448044a044b0d220d210d2105460d20,0xd330d320d310d300d2f0d2e0d2e0d2d0d2c0d2b0d2a0d290d280d270d260d25,0xd3b0b5c0d3a0d3a0b5e0d390d390d380d380d380d370d370d360d350d340d34,0xd3d0d3d0d3d0d3d0d3d0d3d0d3d0d3c0d3c0d3c0d3c0d3c0b5a0b5a0b5a0d3b,0xd3e0d3e0d3e0d3e0d3e0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d,0xb910d460d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xd4a0d490d49085c085c085b085b09b409b409b309b30d480d4809b10d470b91,0x86b0b7a0d540b790d530b780d520d510d510d500d4f0d4e0d4d0d4c0d4b0d4a,0xb800b7f0874087408730873087308720b7e0b7e08700b7d0b7c0b7c0b7b0b7b,0xd5b0d5b0d5a0d5a0d590d580d580d570d560b850b840b830b830b820d550d55,0x41b041a04190419041804170416041604150415041404130412041104110d5c,0x1dc01db01da01da01d901d801d8024702470247041f041f041e041d041c041c,0xd620d620d610d610d600d5f0d5f0d5e0d5e0d5e0d5d01df01df01de01dd01dc,0xd670d670d660d660d660d660d650d650d650d640d640d640d630d630d630d62,0xd6c0d6c0d6b0d6a0d6a0d690d690d690d680d680d680d680d680d670d670d67,0xd7008510850085009a709a709a609a60d6f0d6f0d6f0d6e0d6e0d6d0d6d0d6d,0xd7b0d7b0d7a0d790d780d770d760d760d750d750d740d730d720d710d710d70,0x264026402630263044f044f06c00d820d810d800d7f0d7f0d7e01b40d7d0d7c,0x5af0d8c026f0d8b0d8a0d8a0d890d880d880d870d860d850d840d83026605ab,0xd930d920d910d910d900d900d8f0d8f0d8e05b1027505b0027302730d8d0d8d,0xd9c0d9c0d9a0d9b0d9a0d980d990d980d970d970d960d960d950d950d940d94,0xda40da30da20da10da10da00da00da00d9f0d9f0d9f0d9e0d9d0d9d0d9d0d9d,0xdaa0daa0da90da80da80da70da70da70da60da60da60da50da50da50da40da4,0xdb40db30db30db20db10db00daf0dae0dae0dae0dad0dad0dad0dac0dac0dab,0x80c080c0dbc0dbc0dbb0dba0db90db90db80db70db70db60db60db50db50db5,0xdc60dc50dc40dc40dc30dc30dc20dc10dc10dc00dc00dbf0dbe0dbd080d080d,0x2b602b60cc70cc70dcf0dce0dcd0dcd0dcc0dcb0dcb0dca0dc90dc80dc70dc6]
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

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨256,37,784,48⟩
def refs8 : Array ℕ := #[0xbf40bf20dd20bf10cbf0bef0bef0dd10bed0bed0bec0beb0dd0016502b502b6,0xdd80bfe0dd70dd70bfc0dd60bfb0dd50bfa0dd40bf80bf80bf60bf60dd30bf4,0xc080c080c080ddb0c070c060c060c050c040dda0c020c020c000c000dd90bff,0x4a804a704a704a704a704a70c0c0c0c0c0c0c0c0c0b0c0a0c0a0c090c090c09,0x2e702e702e702e702e70ddc0ddc0ddc0ddc0ddc0ddc0ddc0ddc0ddc0ddc0ddc,0xde20de20de20c140de10de10de00de00ddf0ddf0ddf0dde0ddd0ddd02e602e6,0xdec0deb0dea0dea0de90de80de70de70de60de60de60de50de50de50de40de3,0xdf70df70df60df60df50df40df30df20df10df00def0def0dee0dee0ded0ded,0x10a0c380c380c370c360c350c340dfc0dfc0dfb0c310c310dfa0df90df90df8,0xe000dff0dff0dfe0dfd0dfd0c3d0c3c0c3c0c3b0c3a0c39030e030e030d030d,0xe0d0e0c0e0b0e0a0e0a0e090e080e080e070e060e050e040e040e030e020e01,0xe1804db04db0e170e160e150e140e140e130e120e110e100e0f0e0f0e0e0e0d,0xe210c630c630e200e1f0e1f0e1f0c600e1e0e1e0e1d0e1c0e1b0e1b0e1a0e19,0xc680c680c680c680c680c680c670c670c670c670c660c660c660c660e210e21,0xc6b0c6b0c6a0c6a0e240e240e230e230e230e230e230e230e220e220e220c68,0xc730c720c710c710e270c6f0c6e0c6e0e260c6d0c6d0c6c0e250e250c6b0c6b,0xc7a0c790c780c770e2807640763076207610761075f0c760c750c750c740c74,0x30c01070106010501050e290102010204ed01000c7e04ec0c7c0c7c0c7b0c7b,0xc8100bd00bb00bb00ba04b200b80e2a010e010d010c030e030d030d01090108,0xe320e310e300e300e2f0e2f0c880e2e0e2e0e2d0c850c850e2c0e2c0c830e2b,0xe3a0e390e390e380e380e370e370e360e360e350e350e340e340e330e330e32,0xe410e400e3f0e3f0e3f0e3e0e3e0e3e0e3d0e3c0e3c0e3c0e3b0e3b0e3a0e3a,0xe460e450e450e450e440e440ca30ca30ca30ca20ca20e430e420e420e420e41,0xe4d0e4d0e4d0e4c0e4b0e4b0e4b0e4b0e4a0e490e490e480e480e480e470e46,0xe550e550e540e530e520e520e5102d702d702d802d80e500e4f0e4f0e4f0e4e,0xe5e0e5e0e5d0e5d0e5c0e5c0e5b0e5b0e5a0e590e590e580e570e560e560e55,0xe620cc10cc00e610cbf0cbf0dd20bf20e600e600cbd0cbd0e5f0cba0cba0bf9,0xccd0ccc0ccb0cca0cc90cc80cc70cc602b602b602b501650cc50cc40cc30cc3,0xcdc0cdb0cda0cd90cd80cd70cd60cd50cd40cd30cd20cd10cd00ccf0cce0cce,0xce90ce80ce70ce60ce60ce50ce50ce40ce30ce20ce10ce00ce00cdf0cde0cdd,0xe640e640e64018b018b018b018a018a018a053405330e630ceb0ceb0cea0cea,0xe680e680cf30cf30cf30cf20cf20cf20cf20e670e670e660e660e650e650e64,0xe6e0e6d0e6c0e6c0e6c0cf80cf80e6b0e6b0e6b0e6b0e6a0e6a0e690e680e68,0xe790e780e770e760e750e750e740e730e720e720e710e700e700e6f0e6f0e6f,0xe840e830e820e810e810e800e800e7f0e7e0e7d0e7d0e7c0e7c0e7b0e7a0e79,0xd190d190d180d170d170e8c0e8b0e8b0e8a0e890e890e880e870e860e850e85,0xd1f0d1f044e044f0d1e026302630263026402650d1d0d1d0d1c0d1b0d1b0d1a,0xe8f0e8e0e8e068f0e8d0e8d06be06be0448044906900d2205450d21054601b7,0xd6f0e950e950e940e940e930e930e92068c0d2c068d0d2a0e910d280e900d26,0xb5a0b5b0b5c0b5c0b5d0b5e0b5e0b5f0e980e980e970e970e960d6e0d6f0d6f,0xd3d0d3d0d3d0d3d0d3d0d3d0d3d0d3c0d3c0d3c0d3c0d3c0e990b5a0b5a0b5a,0xd3e0d3e0d3e0d3e0d3e0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d,0xb910b910d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xd4a0e9c0d490e9b085c0e9a0e9a085a085a0859085909b209b209b109b10b91,0xea10ea00d540d540d530d530d520e9f0d510e9e0d4f0d4f0d4d0d4d0d4b0e9d,0xb800b7f0874087408730873087308720b7e0b7e08700b7d0ea30b7c0ea20b7b,0xb8a0b8a0b890b890b880b870b870b860b850b850b840b830b830b820b810b81,0x69d069d069c069c069b069b069a069a06990699069806980697069606950b8b,0x55d055d055c055c055c055b055b069f0594059402490249024a024a069e069e,0xd640d640d640d640ea60ea60ea50ea50d600d600ea4055f055f055f055e055e,0xea90ea90ea80ea80ea80ea80ea70ea70ea70ea70d660d660d660d650d650d65,0xeae0eae0ead0d390d390eac0eac0eac0eab0eab0eaa0eaa0eaa0ea90ea90ea9,0xd700eb208500850084f084f084e084e0eb10eb10eb10eb00eb00eaf0eaf0eaf,0xd7b0d7b0d7a0d790d780d770d760d760d750d750d740d730d720d710d710d70,0x264026402630263044f044f06c00d820d810d800d7f0d7f0d7e01b40d7d0d7c,0x5af026f026f0d8b0d8a0d8a0eb30d880d880d870d860d850d840266026605ab,0xd920eb80eb70eb70eb60eb60d8f0eb50eb40275027502740273027302710271,0xebf0ebf0ebe0ebe0ebe0ebd0ebd0ebd0ebc0ebc0ebb0ebb0eba0eba0eb90eb9,0xda60da60ec50ec40ec40ec40ec30ec30ec20ec20ec10ec10ec00ec00ec00ec0,0xeca0ec90ec90ec80ec70ec70ec60ec60ec60da80da80da80da70da70da70da7,0xed30ed30ed20ed10ed10ed00ecf0ecf0ece0ece0ecd0ecd0ecc0ecc0ecb0ecb,0xedd0edd0edc0edc0edb0eda0ed90ed90ed80ed80ed70ed60ed60ed50ed40ed4,0xee80ee70ee60ee60ee50ee40ee30ee20ee20ee10ee10ee00edf0edf0ede0ede,0x2b602b60cc70cc70cc80dce0dcd0eeb0eea0dcb0dcb0ee90dc80dc80dc70ee8]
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

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 7 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨219,37,832,48⟩
def refs9 : Array ℕ := #[0xef20ad90ada0ada0ef10adc0adc0ef00eef0eef0eee0eed0eec07180719071a,0xefd0efd0efc0efc0efb0efa0efa0ef90ef90ef80ef70ef60ef50ef50ef40ef3,0xf060f060f060f050f050f040f030f030f020f0100980f000eff0eff0efe0efe,0xf0b0f0b0f0b0f0b0f0b0f0a0f090f090f090f090f080f080602060306030f07,0xf0e0f0e0f0e0f0e0f0e0f0d0f0d0f0d0f0d0f0c0f0c0f0c0f0c0f0c0f0c0f0c,0xf140f130f130f130f120f110f110f100f0f0f0f0f0f074f074f074f074e0f0e,0xf1e0f1e06300630062f0f1d0f1c0f1b0f1a0f1a0f190f180f170f170f160f15,0xf280f280f270f270f260f250f250f240f230f230f220f210f2000f400f30f1f,0xa990f330f330f320f310f310f300f2f0f2f0f2e0f2d0f2c0f2b0f2a0f2a0f29,0xf3b0f3a0f3a0f390f380f380f370f360f360f350f340f340779077907780778,0xf460f450f450f440f430f420f410f410f400f400f3f0f3e0f3e0f3d0f3c0f3c,0xc590c5900ed0c580c570c560c560c550c540c540c530c530f4a0f490f480f47,0xf4d0f4d0f4c0f4b0f4b0c5f0c5f0c5e0c5d0c5d0c5c0c5b0c5b04d904da0c5a,0xf530f520f520f520f510f510f510f510a780a780a780f500f4f0f4f0f4e0f4d,0x75207520751075107510f560f550f550f550f550f550f550f540f530f530f53,0xf5d0f5c0f5b0f5b0f5a0f590f580f580f580f570f5707540754075407530753,0xf670f660f650f640f630f630f6202fc02fb0f610f600f600f5f0f5f0f5e0f5e,0xf6f0f6e0f6d07bd07bd095e07bb0f6c095d0f6b0f6b0f6a0f690f690f680f68,0xf720f7207cc0f7107ca0f7007c707c707c607c507c407c407c307c307c107c0,0xf7e0f7d0f7c0f7c0f7b0f7b0f7a0f790f790f780f770f760f750f750f740f73,0xf860f850f850f840f840f830f830f820f820f810f810f800f800f7f0f7f0f7e,0xf8e0f8d0f8d0f8c0f8c0f8b0f8b0f8a0f8a0f890f890f880f870f870f860f86,0xf950f950f940f940f930f930f930f920f920f920f910f900f900f8f0f8f0f8f,0xf9b0f9b0f9b0f9a0f990f990f980f980f980f970f970f970f960f960f960f95,0xfa30fa30fa20fa20fa10fa00f9f0f9f0f9f0f9e0f9e0f9d0f9c0f9c0f9c0f9b,0xfaa0faa0fa90fa90fa80fa80fa70fa702a30fa60fa60fa50fa50fa40fa40fa3,0x9f50fb209f709f70fb10fb10fb00faf0fae0fae0fad09fc09fd0fac09ff0fab,0xfb90fb80be70fb70fb60fb6098f0fb508230823082209f20fb409f30fb30fb3,0xfc70fc60fc50fc40fc30fc20fc10fc00fbf0fbf0fbe0fbd0fbc0fbb0fba0fba,0xfd40fd30fd20fd10fd10fd00fd00fcf0fce0fcd0fcc0fcb0fcb0fca0fc90fc8,0x84808480848019801980198019901990199019b019b06830fd60fd60fd50fd5,0xfda0fda0fd90fd90fd90fd90fd90fd80fd80fd70fd70fd70fd70fd70fd70848,0xfe10fe00fdf0fde0fdd0fdd0fdd0fdc0fdc0fdc0fdb0fdb0fdb0fdb0fda0fda,0xfeb0fea0fe90fe80fe70fe70fe60fe50fe40fe40fe30fe30fe30fe20fe20fe1,0xff60ff60ff50ff40ff40ff30ff20ff10ff10ff00ff00fef0fee0fed0fec0feb,0x1001100110000fff0fff0ffe0ffd0ffd0ffc0ffb0ffb0ffa0ffa0ff90ff80ff7,0x1005100504021004100404040404040404050406040704070691100310031002,0x100905a205a2100805a505a5025a025a025b025d025e025e1007100702601006,0x1018101710161015101410131013101210111010100f100e100d100c100b100a,0x101c0d42101b101b0d4409ad09ad09af09af09af08560856101a101a10191019,0x101d101d101d101d101d101d101d0d3e0d3e0d3e0d3e0d3e0d400d400d40101c,0xd3e0d3e0d3e0d3e0d3e101d101d101d101d101d101d101d101d101d101d101d,0xb910d460d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xd4a0d490d49085c085c085b085b09b409b409b309b30d480d4809b10d470b91,0x86b0b7a0d540b790d530b780d520d510d510d500d4f0d4e0d4d0d4c0d4b0d4a,0xb800b7f0874087408730873087308720b7e0b7e08700b7d0b7c0b7c0b7b0b7b,0x1c601c601c501c50410040f040f040e040d040c040b0b830b830b820d550d55,0x1d201d101d001d001cf01ce01cd01cd01cc01cc01cb01ca01c901c801c801c7,0x10211020101f101e06ad06ae06ae01d701d701d701d601d601d501d401d301d3,0x1029102910281028102710261026102510251025102410241024102310221021,0x102f102f102e102e102e102d102c102c102c102b102b102b102a102a102a1029,0x1033103310321032103210311031103110301030103010301030102f102f102f,0x103701a401a301a3053c053c053b053b10361036103610351035103410341034,0x10431043104210411040103f103e103e103d103c103b103a1039103810381037,0x6c206c206c106c108ca0b43104a08c8104909ef104810481047104610451044,0x8cf105206ce105110501050104f104e104e08cc104d06c6104c104b06c408cb,0x105810571056105506d706d71054105406d508d106d408d006d206d210531053,0x105f105f05c0029805c0105d105e105d105c105c105b105b105a105a10591059,0x1066106510641064106410631063106310621062106210611060106010601060,0x106c106c106b106b106b106a106a106910681068106810671067106710661066,0x10761075107510741073107310721071107110711070106f106f106e106e106d,0x150107f107e107e107d107c107b107b107a1079107910781078107710771077,0x108a108910881088108710861085108410841083108310821081108001510151,0x71a071a1094109410931092109110911090108f108f108e108d108c108b108a]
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

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 7 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

def localPhase10 : Phase := ⟨256,37,832,48⟩
def refs10 : Array ℕ := #[0xef30ad910970ada0adb0adc0adc10960eef0eef0eee0eed109507180719071a,0x109d0efd109c109c0efb109b0efa109a0ef910990ef70ef70ef50ef510980ef3,0xf060f060f0610a00f050f040f040f030f020f020098109f0eff0eff109e0efe,0x10a210a210a210a210a210a10f090f090f090f090f0806020602060306030f07,0x92309230923092309230f0e0f0e0f0e0f0e10a310a310a310a310a310a310a3,0x10a810a810a80f1410a710a610a510a510a410a410a410a40f0f0f0f074d074c,0x10ae10ad0340034010ac10ac062e062e10ab10ab10ab10aa10aa10aa10a910a9,0x10ba10ba10b910b910b810b710b610b510b410b310b210b210b110b110b010af,0xa990f330f330f320f310f310f3010c010c010bf0f2d10be10bd10bc10bc10bb,0x10c110bf10bf10c00f300f300f370f360f360f350f340f340779077907780778,0x10cd10cc10cb10ca10ca10c910c810c810c710c610c510c410c410c310c210c2,0xe1804db04db0e170e160e150e140e140e130e120e110e1110cf10cf10ce10cd,0x10d20f4e0f4e10d110d00e1f0e1f0c600e1e0e1e0e1d0e1c0e1b0e1b0e1a0e19,0xf5410d310d310d310d310d30f520f520f520f520f510a790a790a7910d210d2,0x752075207510751092710d610d510d510d510d510d510d510d410d410d40f54,0xf5d0f5c0f5b0f5b0f590f590f580f5810d70f570f5707540928092807520752,0xf670f660f650f6410d80f630f6202fc02fb02fb0f600f600f5f0f5f0f5e0f5e,0xf6f0f6e0f6d07bd07bd07bc07bb07bb095d07b90f6b10d90f690f690f680f68,0xf720f720f710f7107ca10db07c710da07c607c507c407c407c307c307c107c0,0x10e310e210e110e110e010e00f7a10df10df10de0f770f7610dd10dd0f7410dc,0x10eb10ea10ea10e910e910e810e810e710e710e610e610e510e510e410e410e3,0x10f310f210f110f110f110f010f010ef10ee10ed10ed10ed10ec10ec10eb10eb,0x10f810f710f710f710f610f60f950f950f950f940f9410f510f410f410f410f3,0x10ff10ff10ff10fe10fd10fd10fd10fd10fc10fb10fb10fa10fa10fa10f910f8,0x1109110911081107110611051104110411041103110311021101110111011100,0xa020a021111111111101110110f110f110e110d110d110c110b110a110a1109,0x11150fb209f711140fb10fb111130faf111211120fad09fc09fe09ff09ff0a01,0xfb90fb80be70fb70fb60fb6098f0fb508230823082209f20fb409f30fb30fb3,0xfc70fc60fc50fc40fc30fc20fc10fc00fbf0fbf0fbe0fbd0fbc0fbb0fba0fba,0xfd40fd30fd20fd10fd10fd00fd00fcf0fce0fcd0fcc0fcb0fcb0fca0fc90fc8,0x111611161116084708470847019a019a019a019b09a506820fd60fd60fd50fd5,0xfdc0fdc0fdb0fdb0fdb0fda0fda111911191118111811171117111711171116,0x1120111f111e111d111d111c111c111b111b111b111b111a111a111a0fdc0fdc,0x112b112a11291128112711271126112511241124112311221122112111211121,0x113611351134113311331132113211311130112f112f112e112e112d112c112b,0x1001100110000fff0fff113e113d113d113c113b113b113a1139113811371137,0x1005100504020403100404040404040404050406040704070691100310031002,0x1142114111411140113f113f05a605a6025b025c05a7025e025f100702600261,0x858114a114a11491149114811481147114610111145100f1144100d1143100b,0xd400d410d420d420d430d440d440d450b900b9009b009b00857085708580858,0x101d101d101d101d101d101d101d0d3e0d3e0d3e0d3e0d3e0d3f0d400d400d40,0xd3e0d3e0d3e0d3e0d3e101d101d101d101d101d101d101d101d101d101d101d,0xb910b910d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xd4a0e9c0d490e9b085c0e9a0e9a085a085a0859085909b209b209b109b10b91,0xea10ea00d540d540d530d530d520e9f0d510e9e0d4f0d4f0d4d0d4d0d4b0e9d,0xb800b7f0874087408730873087308720b7e0b7e08700b7d0ea30b7c0ea20b7b,0x54d054d054c054c0694069306930692040c040c040b0b830b830b820b810b81,0x5570557055605560555055505540554055305530552055205510550054f054e,0x114e114e114d114c114c114b114b055a05590559043a043a043b043b05580558,0x102b102b102b102b1153115311521152102710271151115011501150114f114f,0x1157115711561156115611551154115411541154102d102d102d102c102c102c,0x115d115d115c115b115b115a115a115a11591159115811581158115711571157,0x1037115e01a301a301a201a201a101a1053a053a053a019f019f0b540b540b54,0x10431043104210411040103f103e103e103d103c103b103a1039103810381037,0x6c206c206c106c108ca0b43104a08c8104909ef104810481047104610451044,0x8cf06ce06ce10511050105008cd104e104e08cc104d06c6104c06c406c408cb,0x10571164116311621161116110541160115f06d406d406d306d206d206d006d0,0x116b116b116a116a116a11691169116911681168116711671166116611651165,0x106810681171117111711170116f116f116e116e116d116d116c116c116c116c,0x117611751175117511741174106c117311731172117211721069106910691069,0x117f117f117e117d117d117d117c117c117b117b117a11791178117811771177,0x1187118611851185118411840659065906580658118311821182118111801180,0x1192119111901190118f118e118d118c118c118b118b118a1189118911881188,0x71a071a1094109411961092109111951194108f108f1193108c108c108b1192]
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

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 7 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

def localPhase11 : Phase := ⟨219,37,880,48⟩
def refs11 : Array ℕ := #[0x119e04af119d119d119c07bc07bc119b0f6d0f6d119a119911981198119707c4,0x11a211a211a111a102fd0606060611a011a0095b119f07b3095c095c07b610d9,0x11aa11aa11aa11a911a90f590f5a0f5a0f5b11a811a711a611a511a511a411a3,0x11ad11ad11ad11ad11ad11ad10d610d610d610d611ac11ab0752092809280928,0x11b011b011b011b011b011af11af11af11af11af11af11af11af11af11af11ae,0x11b511b411b411b411b311b311b30a7d0a7c0a7c0a7c11b211b211b211b111b0,0x11c111c111c011c011bf11be11bd11bc11bb11bb11ba11b911b811b811b711b6,0x11cc11cc11cb11cb11ca11c911c911c811c711c711c611c511c411c311c211c2,0xa990f330f330f320f310f310f300f2f0f2f0f2e0f2d11d011cf11ce11ce11cd,0x11d411d311d311d211d10f380f370f360f360f350f340f340779077907780778,0x11db11da11da11d911d80c490c480c480c470c470c4611d711d711d611d511d5,0xa690a690a680a670a6611e311e311e211e111e111e011e011df11de11dd11dc,0x11eb11ea11e911e811e811e711e711e611e511e511e40a6d0a6d0a6c0a6b0a6a,0x922092209220922092109210921074b074a074a074a074a11ed11ed11ec11eb,0x2eb060211f111f111f111f111f011f011f011f011f011ef11ee092209220922,0x109f00970096009600950f040f050f050f050f060f0611f211f211f202ec02ec,0x11fa109911f9109a109b109b11f811f711f611f511f4109d109e109e11f311f3,0xae10ae00adf1096109612010adb1200109711ff11ff11fe11fd11fd11fc11fb,0x120312030aea12020ae80ae70ae6119610940ae4071a071a071907190ae30ae2,0x120f120e120d120d120c120c120b120a120a1209120812071206120612051204,0x121712161216121512151214121412131213121212121211121112101210120f,0x121d121c121c121b121b121a121a121912191218121809740975097512171217,0x12251225122412241223122312231222122212211220121f121f121e121e121e,0x122c122c122c122b122a122a1229122912291228122812271226122612261225,0x123412341233123312321231123012301230122f122f122e122d122d122d122c,0x123b123b123a123a123912391238123812371236123612351235046b046b1234,0x6c608cc06c806c808cd08cd06ca124112401240123f123f123e123d06d1123c,0x1048124309ef1049104a104a0b4312420b410b410b4006c308cb06c4104c104c,0x103b1249103c1248124712461245104010421042104312441044104510471047,0x3e903ea068701a101a101a201a2124a01a3115e01a41037103710381039103a,0x124b124b124b084d084d084d03e303e303e303e503e503e503e703e703e803e8,0x12501250124f124f124f124f124f124e124e124d124d124c124c124c124c124b,0x1255125412531253125212521252115511551155125112511251125112501250,0x125f125e125d125c125b125b125a125912581258125712571257125612561255,0x1267126712661265126512640250024f024f1263126306b3126212611260125f,0x12721272127112701270126f126e126e126d126c126c126b126b126a12691268,0x127612760b7e1275127508730873087308740b7f0b800b800b81127412741273,0x1280127f127f127e127d127d127c127c127b127a12791279127812780ea31277,0x10181017101610151014128a128a128912881287128612851284128312821281,0x101c0d42101b101b0d4409ad09ad09af09af09af08560856101a101a10191019,0x101d101d101d101d101d101d101d0d3e0d3e0d3e0d3e0d3e0d400d400d40101c,0xd3e0d3e0d3e0d3e0d3e101d101d101d101d101d101d101d101d101d101d101d,0xb910d460d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xb6f0b6d0b6d0b6b0b6b0b690b690b670b670b650b650d480d4809b10d470b91,0xb9c129212911290128f0b77128e0b750b750b73128d0b72128c0b71128b0b6f,0x1bb0002000104050404040404040403040204020262026105a805a812931293,0x1294129401c401c401c301c201c201c101c001bf01be01bd01bd01bc00040004,0x12a0129f129e129e129d129c129b129b129a129a129912981297129612961295,0x12a812a712a612a609d809d909d912a512a512a512a412a412a312a212a112a1,0x12b012b012af12af12ae12ad12ad12ac12ac12ac12ab12ab12ab12aa12a912a8,0x12b512b512b412b412b412b412b312b312b312b212b212b212b112b112b112b0,0x12b912b912b812b812b812b712b712b712b612b612b612b612b612b512b512b5,0x12be12bd12bc0fce12bb12bb12ba12ba09a209a209a209a309a303d403d403d4,0x12c112c112c012bf0fc00fc10fc30fc30fc50fc50fc70fc80fc90fca0fca12be,0x9f109f103b303b3066b098f0fb60be80fb70be70fb90fb90fba12c30fbb12c2,0x12ca12c912c812c712c6111312c5111411140fb2111509f50fb312c409f30fb4,0xa0a12d00a080a080a070a070a0612cf12ce12cd0a0312cc0a000a0012cb12cb,0x12d912d908e312d808e312d612d712d612d512d512d412d312d212d212d112d1,0x12e112e012df12df12df12de12de12de12dd12dd12dd12dc12db12da12da12da,0x12e612e612e512e512e512e412e412e412e312e312e312e212e212e212e112e1,0x12f012ef12ef12ee12ed12ed12ec12eb12eb12ea12e912e912e912e812e812e7,0x12fa12f912f812f812f712f612f512f512f412f312f312f212f212f112f112f1,0x13061305130413041303130213011300130012ff12ff12fe12fd12fc12fb12fb,0x7c407c407c607c610da10db130d130d130c130b130b130a1309130813071306]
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

theorem checked11 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase11 localHeights11 i := by
  have ok := refChecked11 i hi
  have eq : localGrid.bin 7 1 localPhase11 i = packedBin (refAt refs11 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights11
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass11 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights11 i).1+(localHeights11 i).2) := by decide +kernel

def localPhase12 : Phase := ⟨256,37,880,48⟩
def refs12 : Array ℕ := #[0x10d904af00a9119d00ab07bc07bc07bd0f6d0f6d119a1199130e1198119707c4,0xf6011a202fb02fb02fd02fe060602ff11a00f66119f119f095c095c0f6910d9,0x11aa11aa11aa131011a90f590f590f5a0f5b0f5b11a711a711a511a5130f11a3,0x10d510d510d510d510d510d510d610d610d610d611ac07520752092809280928,0x11b111b111b111b111b1131113111311131113111311131113111311131110d4,0x13151315131511b50e200e201314131413131313131313120a7b0a7b0a7a0a7a,0x131d131c131b131b131a131a1319131913181318131813171317131713161316,0x1327132713261326132513241323132210cc132113201320131f131f131e131e,0xa990f330f330f320f310f310f3010c010c010bf0f2d0f2d132910c310c31328,0x132d132c132c132b132a0f300f370f360f360f350f340f340779077907780778,0x133210b41331133013300e090e080e080e070e060e05132f132f10bc132e132e,0x133c133b133b133a1339033f1338133813371336133513351334133413331332,0x13451344134410a613431343134311e81342134213411340133f133f133e133d,0x11ee11ee11ee11ee11ee11ee0922074c074c074c074b074b074b074b13451345,0x2eb060211f111f10f090f0910a110a110a110a110a110a210a310a310a311ee,0x109f00970096009600940f040f050f0510a00f060f0611f20f070f0702eb02eb,0x11fa109911f9109a0efa109b11f811f711f611f611f4109d109e109e11f311f3,0xae10ae00adf109610960adc0adb0adb10970ad911ff134611fd11fd11fc11fb,0x12031203120212020ae813470ae6109310940ae4071a071a071907190ae30ae2,0x134e134d134c134c134b134b120b134a134a1349120812071348134812051193,0x135513541354039d039d13531353135213521351135113501350134f134f134e,0x135c135b135a135a135a13591359135913581357135713571356135613551355,0x135f12271227122712261226122512251225135e135e1179135d135d135d135c,0x13631363136313631362136213621362136113601360117311731173135f135f,0x3b003b136b136a136913691368136813681367136713661365136513651364,0x13721372137113711160116013701370136f136e136e136d136c003c003c003b,0x104d08cc06c8104e08cd08cd1050124113741374123f123f137306d106d106d3,0x1048124309ef1049104a104a0b4312420b410b410b4006c308cb06c4104c104c,0x103b1249103c1248124712461245104010421042104312441044104510471047,0x3e903ea068701a101a101a201a2124a01a3115e01a41037103710381039103a,0x13761376137613751375137503e403e403e403e50b550b5503e703e703e803e8,0x1155115512511251125112501250125012501378137813771377137713771376,0x137a115313791379137912541254102d102d102d102d11541154115411551155,0x6b1138413831382138113811380137f137e137e137d137c137c137b137b137b,0x138d138c138b138a138a138913891388138713861386043d043d138506b206b1,0x1272127212711270127013951394139413931392139213911390138f138e138e,0x127612760b7e0872127508730873087308740b7f0b800b800b81127412741273,0x1399139813980e9f1397139713961396127b0ea00ea112790ea212780ea30b7d,0x858114a114a11491149139d139d139c0e9c12880e9d1286139b1284139a1282,0xd400d410d420d420d430d440d440d450b900b9009b009b00857085708580858,0x101d101d101d101d101d101d101d0d3e0d3e0d3e0d3e0d3e0d3f0d400d400d40,0xd3e0d3e0d3e0d3e0d3e101d101d101d101d101d101d101d101d101d101d101d,0xb910b910d450d450d440d430d430d420d420d410d410d400d400d400d3f0d3e,0xb6f11460b6d13a10b6b13a013a0139f139f139e139e09b209b209b109b10b91,0x5a7025c12911291128f128f128e11400b7513a2128d128d128c128c128b1145,0x1bb00020001040504040404040404030402040202620261026005a8025f1293,0x13a313a3054b054b054a05490549054801bf01bf01be01bd01bd01bc05470547,0x13ae13ae13ad13ad13ac13ab13aa13aa13a913a913a813a813a713a613a513a4,0x13b613b613b513b513b513b413b413b313b213b213b113b113b013b013af13af,0x12b212b212b212b213bc13bc13bb13bb12ae12ae13ba13b913b913b813b713b7,0x13c013c013bf13bf13bf13bf13be13be13be111a111b111b111b13bd13bd13bd,0x3d503d513c403d603d613c313c313c313c213c213c113c113c113c013c013c0,0x12be13c512bc0fce0fd00fd00fd10fd10fd20fd20fd20fd40fd4068106810681,0x12c112c112c012bf0fc00fc10fc30fc30fc50fc50fc70fc80fc90fca0fca12be,0x9f109f103b303b3066b098f0fb60be80fb70be70fb90fb90fba12c30fbb12c2,0x12ca12c812c812c712c611130fb1111411140fb2111509f50fb309f309f30fb4,0x12d013c913c813c813c713c70a06111013c60a030a030a010a000a0009fe09fe,0x13d113d113d013d013d013cf13cf13cf13ce13ce13cd13cc13cb13cb13ca13ca,0x12e313d813d713d713d713d713d613d613d513d513d413d413d313d213d213d2,0x13dd13dc13dc13dc13db10f813da13da13da13d913d913d912e412e412e412e4,0x13e513e513e413e313e313e313e213e213e113e010f510f513df13df13de13de,0x13ef13ee13ed13ed13ec13ec13eb13eb13ea13ea13e913e813e813e713e613e6,0x13fa13f913f813f813f713f613f513f413f413f313f313f213f113f113f013f0,0x7c407c407c607c607c710db130d13fc13fb130b130b10dc13081308130713fa]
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

theorem checked12 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase12 localHeights12 i := by
  have ok := refChecked12 i hi
  have eq : localGrid.bin 7 1 localPhase12 i = packedBin (refAt refs12 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights12
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass12 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights12 i).1+(localHeights12 i).2) := by decide +kernel

def localPhase13 : Phase := ⟨219,74,928,48⟩
def refs13 : Array ℕ := #[0xff01000101010114000e290e2913ff13fe13fe13fd0108010a010a030d030e,0x140c140b140a140a14090e281408140704e814061405140414031402140100ff,0xa810a810a810a820a820a830a840a840a8514110a871410140f140f140e140d,0xc690c690c690c690c690c690c6a0c6a0c6a0c6a0a7e0a7e0a7e0c6c0c6c0a80,0xc670c670c670c670c680c680c680c680c680c680c680c680c680c680c680c68,0xe1e1315131513150e200e200e2013140e210e210e211313131313130c660c67,0x141300f200f100f11412131a0e1713190e18131813180e1a1317131713161316,0x141b141a0e071419141810b710b610b510b410b310b214171416141614151414,0x10a0c380c380c370c3614200dfd0dfe0dfe0dff141f141f141e141d141d141c,0x142814271427142614251425142414231423142214210c39030e030e030e030d,0x1432143114311430142f142e142d0a580a570a57142c142b142b142a14291429,0x73b143e143e143d143c143b143b143a14391439143814371436143514341433,0x14491448144814471446144514451444144314421442144114401440143f073c,0x2e402e402e402e402e402e302e302e302e302e302e2144b144b144a14491449,0x144f144f144e144d144d144d144c144c144c144c144c144c00890089008902e4,0xc010c020c030c0314561455145414531453145214521451145114511450144f,0xbf80dd40dd40bfa0bfb0bfb145a145a1459145814570dd80bff0bff0c000c00,0x145e0cc30cc20bee0dd10bef0cbf0cbf0dd20bf2145d0e600cbd145c0e5f145b,0xcce14610ccd14600ccb145f0cc80cc80cc70cc602b602b602b502b501650cc4,0x146a146905270527052605261468052405241467146614651464146414631462,0x14721471147114701470146f146f146e146e146d146d146c146c146b146b146a,0x147b147a147a1479147914781477147714771476147614751474147414731473,0x1482148114811481148014801480147f147f147f147e147d147d147c147c147b,0x1489148914891488148714871486148614861485148514851484148314831482,0x1492149214911490148f148f148e148e148e148d148c148b148a148a148a1489,0x149b149b149a149a149914991498149714961495149514941494149314931492,0x26805ac026a14a20eb30eb314a114a0026e026e149f0270149e149d149d149c,0xd7f14a50d800d8106c006c0044f14a4026302630264026505ab0266026714a3,0xd7403f20d7514ab0d7614aa0d7714a914a814a814a714a60d7c0d7d0d7e0d7e,0xeb014ad0eb1084e084e084f084f14ac08500eb208510d700d700d710d720d73,0xb5a0b5a0b5a0b5b0b5c0b5c0b5d0b5d0b5d0b5f0b5f0b5f0b6114af14ae14ae,0x14b214b214b214b214b114b114b114b114b114b014b014b014b014b014b00b5a,0x14b714b614b601e901e90d6714b50ea80ea814b414b414b414b414b314b314b3,0x14c214c114c014bf14be14bd14bd14bc14bb14bb14ba14ba14b914b814b814b7,0x14cb14cb14ca14c914c914c814c7024e024e14c614c614c514c514c414c314c2,0x1272127212711270127014d314d214d214d114d014d014cf14cf14ce14cd14cc,0x127612760b7e0872127508730873087308740b7f0b800b800b81127412741273,0x13990e9e13980e9f1397139713961396127b0ea00ea112790ea212780ea30b7d,0x8580859114a085a11490e9a139d0e9b0e9c0e9c0e9d0e9d139b139b139a139a,0xd400d410d420d420d430d430d440d450d450b900b9109b009b1085709b20858,0xd3d0d3d0d3d0d3d0d3d0d3d0d3d0d3c0d3c0d3c0d3c0d3e0d3f0d400d400d40,0xd3c0d3c0d3c0d3c0d3c0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d0d3d,0x14af14d514d40b5f0b5e0b5d0b5d0b5c0b5c0b5b0b5b0b5a0b5a0b5a0e990d3c,0xd7103ef0d7008510eb2085014ac084f14d6084e084e14ad14ad0eb014ae14af,0x1b401b301b101b101af03f914d703f70d7703f603f403f403f203f20d7303f0,0xd1d026502640264026302630263044f044e06c00d8201b701b601b601b501b5,0x14e014e014df14df14de14dd14dd14dc14db14db14da14d914d914d80d1c0d1c,0x14eb14eb14ea14ea14e914e914e814e814e714e614e514e514e414e314e214e1,0x14f514f514f414f314f314f214f214f114f014f014ef14ef14ee14ed14ec14ec,0x14fd14fc14fc14fb0e6d0e6d14fa14fa14fa14f914f814f714f714f714f614f6,0x1500150014ff0cf30e680e680e680e690e690e690e6914fe14fe14fe14fd14fd,0xe630e6315041504150415031503150315021502150215021502150115001500,0xce015081507150715060ce50ce60ce60ce70ce80ce80ce90ce915050ceb0ceb,0xcd20cd20cd3150c150b150a15090cd80cda0cda0cdc0cdd0cde0cdf0cdf0ce0,0x2b502b502b602b60cc70cc70cc80dce145f0eeb150d0ccd0cce14620ccf0cd0,0xbf50e600e600bf20dd20dd20cbf0e610bef0dd1150f0bed150e0cc40cc40cc5,0x151315131512151215110e5b0e5c0e5c15100bfa0e5e0bf90bf80bf70bf60bf6,0x2d902d905f105f205f21518151815181517151615151515151415140e570e57,0x1520151f151e151d151d151d151d151c151b151b151b151a02da151915191519,0x152615251525152515240e460e46152315231522152215221521152115211520,0x152f152f152e152d152d152c152b152b152a152a152915281528152815271527,0x1539153915381538153715361535153515341534153315321532153115311530,0x154315421541154115401540153f153e153e153d153d153c153b153b153a153a,0x30e030e15481548154704b2154600ba00bb154500bd04b31544154404b41543]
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

theorem checked13 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase13 localHeights13 i := by
  have ok := refChecked13 i hi
  have eq : localGrid.bin 7 1 localPhase13 i = packedBin (refAt refs13 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights13
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass13 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights13 i).1+(localHeights13 i).2) := by decide +kernel

def localPhase14 : Phase := ⟨219,37,976,48⟩
def refs14 : Array ℕ := #[0x154b092c154a154a1549092d092d0a9807730773077507760a990a9907780779,0xa8b0a8b0a8d0a8d0a8e0a8f0a8f0a900a90154d0a92154c0a940a940a960a97,0xc6d0c6d0c6d0c6e0c6e0c6f0a830a83154e0a850a860a870a880a880a890a89,0x1551155115511551155115500e240e240e240e24154f154f0c6b0e250e250e25,0x10d4131113111311131111af11af11af11af11af11af15521552155215521552,0xf140f130f130f130f121555155515541553155315530f550f550f550f5410d4,0x953155c155b155b094f155a155915581557155715560f180f170f170f160f15,0x15631563156215621561156015600c280c270c27155f155e155d07ac07ab07ab,0x7c2156e156e156d156c156c156b156a156a1569156815671566156515651564,0x1577157615761575157415731572157115711570156f156f07c407c407c307c3,0x157e157d157d157c157b072a07290729072807280727157a157a157915781578,0x2d502d502d4158815871586158615851584158415831583158215811580157f,0x83008300820081008100800080158a15891589151902d902d902d802d702d6,0x158f158f158f158f158e158e158e158e158d158d158d158c158b158b04a20083,0x1593159315920a180a180a180a190a190a190a190a190a19159115901590158f,0x159b159a1599159915981597159615961596159515950a160a160a1615941594,0x15a512cc15a412cd15a315a315a215a115a0159f159e159e159d159d159c159c,0x9f40fb309f50fb20fb211140fb112c5111315a615a612c912ca12ca12cb12cb,0xbe40be40fb90be60be70fb70fb60fb6098f0fb5082303b309f109f10fb409f3,0x15ac0835083408340998099809970996099615ab15aa15aa15a915a815a712c3,0x15b415b315b315b215b215b115b115b015b015af15af15ae15ae15ad15ad15ac,0x15bc15bb15bb15ba15ba15b915b915b815b815b715b715b615b515b515b415b4,0x15c315c315c215c215c115c115c115c015c015c015bf15be15be15bd15bd15bd,0x15c915c915c915c815c715c715c615c615c615c515c515c515c415c415c415c3,0x15d115d115d015d015cf15ce15cd15cd15cd15cc15cc15cb15ca15ca15ca15c9,0x15d915d915d815d815d715d715d615d615d515d415d415d315d315d215d215d1,0x5045100070007045204520009000a000b000b000d000d15dc15db0ba415da,0xb9e15df05a90b9f0ba00ba0040315de040404040405040615dd00030ba10ba1,0xb940b710b9515e20b9615e10b740b970b980b980b9915e00b9a0b9b0b9d0b9d,0x9b10d4809b209b309b30b670b670b680b690b6a0b6b0b6c0b6c0b6e0b930b70,0x101c101c101c0d420d420d420d430d430d430d450d450d450b910b910d470d47,0x15e615e615e515e515e515e515e515e415e415e315e315e315e315e315e3101c,0x14b715e714b614b601e901e901e90564056405640b8e0b8e0b8e0b8e15e615e6,0x14c214c114c014bf14be14be14bd14bc14bb14bb14ba14ba14ba14b814b814b7,0x14cb14cb14ca14c914c914c814c7024e024e14c614c6059814c514c414c314c2,0x1272127212711270127014d314d214d214d114d014d014cf14cf14ce14cd14cc,0x127612760b7e1275127508730873087308740b7f0b800b800b81127412741273,0x100905a205a2100805a505a5025a025a025b025d025e1279127812780ea31277,0x15ec15eb15ea15e915e810131013101210111010100f100e100d100c100b100a,0x15f015ef15ee0d3a0b5e0d390d390d380d380d380d370d370d360d3615ed15ed,0xb570b570b570b570b570b570b570b560b560b560b560b560b590b590b5915f0,0x84908490849084908490b570b570b570b570b570b570b570b570b570b570b57,0x3e703e603e503e503e403e303e3084d084d084c084c084b084b084b084a0849,0x1a601a501a501a401a401a301a301a201a201a101a101a001a003e903e803e7,0x104615fc15fb15fa15f915f815f715f615f615f515f415f315f2124915f101a6,0xb3d06c306c206c206c10b410b410b430b440b4408c808c709ee09ee15fd15fd,0x1608160816071606160516041604160316021601160015ff15ff15fe06c506c5,0x161516141613161216111610160f160f160e160e160d160c160b160a160a1609,0x161e161d161c161c0ed3161b161b161a161a161a161916191618161716161616,0x16261626162516251624162316231622162216221621162116211620161f161e,0x162c162c162b162b162b162b162a162916291628162816281627162716271626,0x16311631163016301630162f162f162f162e162e162e162d162d162c162c162c,0x16370afd0aff0aff163616361635163516341634163416331633163216321632,0x163d163d163c163b163a0af20af40af40af60af60af80af91639163816381637,0x7190719071a071a1094109411961092163e0ae80aea0aea0aeb12040aec0aed,0x109811fe134611ff10971097120012011201109616410eef1640163f0ae20ae3,0x16461645164416440efc1643164216420efa109a0ef910990ef70ef711fb11fb,0x16501650164e164f164e164c164d164c164b164b164a16491648164816471647,0x165516541653165316531652165216520742074207420743091a091a091a1651,0x165b165b165a165a165a16591659165916581657165716561656165616551655,0x1665166416641663166216611660165f165f165f165e165e165e165d165d165c,0x166e166e166d166d166c166b166a166a16691668166816671667166616661666,0x167b167a1679167916781677167616751675167416741673167216711670166f,0x7790779077b077b092e092f16821682168116801680167f167e167d167c167b]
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

theorem checked14 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase14 localHeights14 i := by
  have ok := refChecked14 i hi
  have eq : localGrid.bin 7 1 localPhase14 i = packedBin (refAt refs14 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights14
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass14 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights14 i).1+(localHeights14 i).2) := by decide +kernel

def localPhase15 : Phase := ⟨256,37,976,48⟩
def refs15 : Array ℕ := #[0xa97092c076e154a0770092d092d0772077307730775077607770a9907780779,0xa8a0a8b0a8c0a8c0a8e16840a8f16830a900a910a920a920a940a940a950a97,0xc6d0c6d0c6d0e260c6e0c6f0c6f0a83154e154e0a860a860a880a8816850a89,0x168616861686168616860e230e240e240e240e24154f0c6b0c6b0e250e250e25,0xf5410d310d310d310d313111311131113111311131111b011b011b011b011b0,0x10a810a810a80f1410a71689168816881687168716871687155315530f530f53,0x168e168d168c168c168b168b094e094e168a168a168a10aa10aa10aa10a910a9,0x16971697169616961695169416930df20df116921691169116901690168f168f,0x7c2156e156e156d156c156c156b169d169d169c1568169b169a169916991698,0x16a116a016a0169f169e0a441572157115711570156f156f07c407c407c307c3,0x16a60a3516a516a416a409050904090409030902090116a316a30a3e16a216a2,0x5f005ef05ef0a2b16ae16ad16ac16ac16ab16aa16a916a916a816a816a716a6,0x4a304a204a204a104a004a004a016b00a230a2316af05f405f305f305f205f1,0xa1b0a1b0a1b0a1b0a1b0a1b158f158f158f158f158e0a1e0a1e0a1e04a304a3,0x1593159315920a1816b316b316b216b216b216b216b216b216b116b116b10a1b,0x159b159a1599159916b615971596159616b5159515950a1616b416b415931593,0x15a512cc15a412cd12ce15a315a215a115a016b7159e159e159d159d159c159c,0x9f40fb309f50fb20fb209f70fb10fb111130faf15a612c812ca12ca12cb12cb,0xbe40be40be60be60be70be80fb60825098f0fb5082303b309f109f10fb409f3,0x16ba16b90833083308320832099708300830099515aa15aa16b80be115a70be3,0x16c216c116c116c016c016bf16bf16be16be16bd16bd16bc16bc16bb16bb16ba,0x16ca16c916c816c816c816c716c716c716c616c516c516c416c316c316c216c2,0x16ce15c515c515c515c415c415c316cd16cd16cc16cc0bc716cb16cb16cb16ca,0x16d316d316d316d216d116d116d116d116d00bc00bc016cf16cf16cf16ce16ce,0x16dc16dc16db16da16d916d916d816d816d816d716d716d616d516d516d516d4,0xba70ba716e116e10baa0baa0bab0bab16e016df16df16de0baf16dd16dd16dc,0xba2045100070ba3045204520453000a000c000c000d000d000e0ba40ba40ba6,0xb9e15df05a90b9f0ba00ba0040315de040404040405040615dd00030ba10ba1,0xb940b710b9515e20b9615e10b740b970b980b980b9915e00b9a0b9b0b9d0b9d,0x9b10d4809b209b309b30b670b670b680b690b6a0b6b0b6c0b6c0b6e0b930b70,0x16e216e216e2101b101b101b0d440d440d440d450b900b900b910b910d470d47,0x56405640b8e0b8e0b8e15e615e615e615e60b8f0b8f16e316e316e316e316e2,0x16e5056216e416e416e415e715e701e801e801e801e805630563056305640564,0x59616ef16ee16ed16ec16ec16eb16ea16e916e916e816e716e716e616e616e6,0x16f816f716f616f516f516f416f416f316f216f116f1024c024c16f005970596,0x12721272127112701270170016ff16ff16fe16fd16fd16fc16fb16fa16f916f9,0x127612760b7e0872127508730873087308740b7f0b800b800b81127412741273,0x1142114111411140113f113f05a605a6025b025c05a712790ea212780ea30b7d,0x17031702170217011701114811481147114610111145100f1144100d1143100b,0xb59170415ef0b5c0b5d0b5e0b5e0b5f0e980e980e970e970e960e9617031703,0xb570b570b570b570b570b570b570b560b560b560b560b560b580b590b590b59,0x84908490849084908490b570b570b570b570b570b570b570b570b570b570b57,0x3e703e703e503e503e403e303e3084d084d084c084c084b084b084b084a0849,0x1a6053f01a5053e01a4053d053d053c053c053b053b053a053a03e903e903e7,0x9ed08c215fb15fb15f915f915f7170515f60b4b15f415f415f215f215f10540,0xb3d06c306c206c206c10b410b410b430b440b4408c808c708c609ee08c515fd,0x170b170b170a1709170817071707170616011601160015ff15ff15fe0b3c0b3c,0x171617161715171417131713171217121711171117101710170f170e170d170c,0x171e171e171d171d171d171c171c171b171a171a171917191718171817171717,0x16281628162816281725172417231723172217221721172017201720171f171f,0x172a172a17291729172917291728172717271727172617261726162916291629,0x173117311730172f172f172e172e172e172d172d172c172b172b172a172a172a,0x16370afe0aff0aff0b010b010b020b0217341734173417331733173217321732,0x163d163d163c163b163a0af20af40af40af60af60af80af91639163816381637,0x7190719071a071a1094109411961092163e0ae80aea0aea0aeb12040aec0aed,0x10981346134611ff109710970adb12011201109616410eef16400ae20ae20ae3,0x1645173a17391739173817371642173617350ef90ef90ef80ef70ef70ef50ef5,0x17421742174117411741174017401740173f173f173e173d173c173c173b173b,0x1657165717471747174717461745174517441744174317430740074007401442,0x174c174b174b174b174a174a165b165b165b1749174917491748174817481748,0x175617561755175417541753175217521751175117501750174f174f174e174d,0x175f175f175e175e175d175d175c175c175b175b175a17591759175817571757,0x176b176a17691769176817671766176517651764176417631762176217611760,0x7790779077b077b077c092f1682077e077f16801680176c167d167d167c176b]
def localHeights15 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs15 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_0 : ∀ i : Fin 32, refOK localPhase15 refs15 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_32 : ∀ i : Fin 32, refOK localPhase15 refs15 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_64 : ∀ i : Fin 32, refOK localPhase15 refs15 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_96 : ∀ i : Fin 32, refOK localPhase15 refs15 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_128 : ∀ i : Fin 32, refOK localPhase15 refs15 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_160 : ∀ i : Fin 32, refOK localPhase15 refs15 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_192 : ∀ i : Fin 32, refOK localPhase15 refs15 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_224 : ∀ i : Fin 32, refOK localPhase15 refs15 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_256 : ∀ i : Fin 32, refOK localPhase15 refs15 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_288 : ∀ i : Fin 32, refOK localPhase15 refs15 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_320 : ∀ i : Fin 32, refOK localPhase15 refs15 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_352 : ∀ i : Fin 32, refOK localPhase15 refs15 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_384 : ∀ i : Fin 32, refOK localPhase15 refs15 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_416 : ∀ i : Fin 32, refOK localPhase15 refs15 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_448 : ∀ i : Fin 32, refOK localPhase15 refs15 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_480 : ∀ i : Fin 32, refOK localPhase15 refs15 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_512 : ∀ i : Fin 32, refOK localPhase15 refs15 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_544 : ∀ i : Fin 32, refOK localPhase15 refs15 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_576 : ∀ i : Fin 32, refOK localPhase15 refs15 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_608 : ∀ i : Fin 32, refOK localPhase15 refs15 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_640 : ∀ i : Fin 32, refOK localPhase15 refs15 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_672 : ∀ i : Fin 32, refOK localPhase15 refs15 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_704 : ∀ i : Fin 32, refOK localPhase15 refs15 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_736 : ∀ i : Fin 32, refOK localPhase15 refs15 (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_768 : ∀ i : Fin 32, refOK localPhase15 refs15 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_800 : ∀ i : Fin 32, refOK localPhase15 refs15 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_832 : ∀ i : Fin 32, refOK localPhase15 refs15 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_864 : ∀ i : Fin 32, refOK localPhase15 refs15 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_896 : ∀ i : Fin 32, refOK localPhase15 refs15 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_928 : ∀ i : Fin 32, refOK localPhase15 refs15 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_960 : ∀ i : Fin 32, refOK localPhase15 refs15 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked15_992 : ∀ i : Fin 32, refOK localPhase15 refs15 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked15 (i : ℕ) (hi : i < 1024) : refOK localPhase15 refs15 i := by
  by_cases h0 : i < 32
  · have hh := refChecked15_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked15_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked15_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked15_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked15_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked15_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked15_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked15_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked15_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked15_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked15_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked15_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked15_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked15_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked15_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked15_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked15_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked15_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked15_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked15_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked15_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked15_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked15_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := refChecked15_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked15_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked15_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked15_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked15_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked15_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked15_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked15_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked15_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked15 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (47/100) (1/2) localPhase15 localHeights15 i := by
  have ok := refChecked15 i hi
  have eq : localGrid.bin 7 1 localPhase15 i = packedBin (refAt refs15 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights15
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass15 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights15 i).1+(localHeights15 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have hlin : ((47/100:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((1/2:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((832:ℝ)*(Real.pi/1024))
  · have hL0_g : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((736:ℝ)*(Real.pi/1024))
    · have hL1_g : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((736:ℝ)*(Real.pi/1024)) := ⟨hL0_g.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((688:ℝ)*(Real.pi/1024))
      · have hL2_g : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((688:ℝ)*(Real.pi/1024)) := ⟨hL1_g.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          by_cases hcut4 : γ ≤ ((664:ℝ)*(Real.pi/1024))
          · have hL4_g : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((664:ℝ)*(Real.pi/1024)) := ⟨hL2_g.1,hcut4⟩
            have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL3_p hL4_g
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase0 localHeights0
              244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4_g : γ ∈ Icc ((664:ℝ)*(Real.pi/1024)) ((688:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut4).le,hL2_g.2⟩
            have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL3_p hR4_g
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase1 localHeights1
              244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          by_cases hcut4 : γ ≤ ((664:ℝ)*(Real.pi/1024))
          · have hL4_g : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((664:ℝ)*(Real.pi/1024)) := ⟨hL2_g.1,hcut4⟩
            have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3_p hL4_g
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase2 localHeights2
              244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
          · have hR4_g : γ ∈ Icc ((664:ℝ)*(Real.pi/1024)) ((688:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut4).le,hL2_g.2⟩
            have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
              simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR3_p hR4_g
            have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
              6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase3 localHeights3
              244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
              (by simpa using hlow) hb
            simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2_g : γ ∈ Icc ((688:ℝ)*(Real.pi/1024)) ((736:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1_g.2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase4 localHeights4
            244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase5 localHeights5
            244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1_g : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0_g.2⟩
      by_cases hcut2 : γ ≤ ((784:ℝ)*(Real.pi/1024))
      · have hL2_g : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((784:ℝ)*(Real.pi/1024)) := ⟨hR1_g.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2_g : γ ∈ Icc ((784:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1_g.2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase8 localHeights8
            244989 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0_g : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((928:ℝ)*(Real.pi/1024))
    · have hL1_g : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨hR0_g.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((880:ℝ)*(Real.pi/1024))
      · have hL2_g : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((880:ℝ)*(Real.pi/1024)) := ⟨hL1_g.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hL3_p hL2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase9 localHeights9
            244989 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR3_p hL2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase10 localHeights10
            244989 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2_g : γ ∈ Icc ((880:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1_g.2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase11.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase11,localGrid] using And.intro hL3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase11 localHeights11
            244989 checked11 mass11 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase12.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase12,localGrid] using And.intro hR3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase12 localHeights12
            244989 checked12 mass12 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1_g : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0_g.2⟩
      by_cases hcut2 : γ ≤ ((976:ℝ)*(Real.pi/1024))
      · have hL2_g : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((976:ℝ)*(Real.pi/1024)) := ⟨hR1_g.1,hcut2⟩
        have hb : localPhase13.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase13,localGrid] using And.intro hφ hL2_g
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase13 localHeights13
          244989 checked13 mass13 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2_g : γ ∈ Icc ((976:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1_g.2⟩
        by_cases hcut3 : φ ≤ ((256:ℝ)*(Real.pi/1024))
        · have hL3_p : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut3⟩
          have hb : localPhase14.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase14,localGrid] using And.intro hL3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase14 localHeights14
            244989 checked14 mass14 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3_p : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hφ.2⟩
          have hb : localPhase15.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase15,localGrid] using And.intro hR3_p hR2_g
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (47/100) (1/2) (by norm_num) localPhase15 localHeights15
            244989 checked15 mass15 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
