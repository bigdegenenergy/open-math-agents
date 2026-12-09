import OMAStatements.S_mo_373717

open OMA.S_mo_373717
open Filter Function Set
open scoped Topology

namespace OMA.P_mo_373717

lemma shift {F : ℝ → ℝ} (h : ∀ x, F (x+1) = F x+1) (k : ℤ) (x : ℝ) :
    F (x+k) = F x+k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h, ih]
    ring
  | pred k ih =>
    push_cast at ih ⊢
    have hh := h (x + -(k : ℝ) - 1)
    rw [sub_add_cancel, ih] at hh
    rw [← add_sub_assoc]
    linarith

lemma ishift {F : ℝ → ℝ} (h : ∀ x, F (x+1) = F x+1) (n : ℕ) (k : ℤ) (x : ℝ) :
    F^[n] (x+k) = F^[n] x+k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, shift h, iterate_succ_apply']

lemma coverage {G : ℝ → ℝ} {I : Set ℝ} (h : ∀ x, G (x+1)=G x+1)
    {k : ℤ} (hc : ∀ w ∈ I, ∃ v ∈ I, G v = w+k) (n : ℕ) :
    ∀ w ∈ I, ∃ v ∈ I, G^[n] v = w + (n : ℝ)*k := by
  induction n with
  | zero => intro w hw; exact ⟨w,hw,by simp⟩
  | succ n ih =>
    intro w hw
    obtain ⟨u,hu,he⟩ := hc w hw
    obtain ⟨v,hv,hv'⟩ := ih u hu
    refine ⟨v,hv,?_⟩
    rw [iterate_succ_apply',hv']
    have hs := shift h ((n : ℤ)*k) u
    push_cast at hs
    rw [hs,he]
    push_cast
    ring

set_option maxHeartbeats 400000 in
lemma oscillate {G : ℝ → ℝ} (hG : Continuous G)
    (hs : ∀ x, G (x+1)=G x+1) {a b : ℝ} (hab : a ≤ b)
    (k l : ℤ) (hkl : (k:ℝ)+ (b-a) < (l:ℝ)-(b-a))
    (hc : ∀ c : ℤ, c = k ∨ c = l → ∀ w ∈ Icc a b, ∃ v ∈ Icc a b, G v = w+c) :
    ∃ z : ℝ, ¬ ∃ r : ℝ, Tendsto (fun n : ℕ => (G^[n] z-z)/(n:ℝ)) atTop (𝓝 r) := by
  let c (j : ℕ) : ℤ := if j % 2 = 0 then k else l
  let s : ℕ → ℤ := Nat.rec k (fun j p => p + (2:ℤ)^j * c j)
  let T (j : ℕ) : Set ℝ := {z | z ∈ Icc a b ∧ ∀ i : ℕ, i ≤ j → G^[2^i] z - (Int.cast (R := ℝ) (s i)) ∈ Icc a b}
  have hc' (j : ℕ) : c j = k ∨ c j = l := by unfold c; split <;> simp [*]
  have hne (j : ℕ) : ∀ w ∈ Icc a b, ∃ z ∈ T j, G^[2^j] z = w + (Int.cast (R := ℝ) (s j)) := by
    induction j with
    | zero =>
      intro w hw
      obtain ⟨v,hv,hv'⟩ := hc k (Or.inl rfl) w hw
      refine ⟨v,⟨hv,?_⟩,by simpa [s] using hv'⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [s,hv'] using hw
    | succ j ih =>
      intro w hw
      obtain ⟨u,hu,hu'⟩ := coverage hs (hc (c j) (hc' j)) (2^j) w hw
      obtain ⟨v,hv,hv'⟩ := ih u hu
      have hh : G^[2^(j+1)] v = w + (Int.cast (R := ℝ) (s (j+1))) := by
        rw [pow_succ, mul_two, iterate_add_apply,hv',ishift hs,hu']
        have hsum : (Int.cast (R := ℝ) (s (j+1))) = (Int.cast (R := ℝ) (s j)) + 2^j * (Int.cast (R := ℝ) (c j)) := by simp [s]
        rw [hsum]
        push_cast
        ring
      refine ⟨v,⟨hv.1,?_⟩,hh⟩
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hi
      · rw [hh]; simpa using hw
      · exact hv.2 i (by omega)
  have hclosed (j : ℕ) : IsClosed (T j) := by
    have he : T j = Icc a b ∩ ⋂ i : ℕ, ⋂ (_ : i ≤ j), (fun z => G^[2^i] z - (Int.cast (R := ℝ) (s i))) ⁻¹' Icc a b := by
      ext z; simp [T]
    rw [he]
    exact isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_Icc.preimage ((hG.iterate _).sub continuous_const))
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun j v hv => ⟨hv.1,fun i hi => hv.2 i (by omega)⟩)
    (fun j => let ⟨v,hv,_⟩ := hne j a ⟨le_rfl,hab⟩; ⟨v,hv⟩)
    (isCompact_Icc.of_isClosed_subset (hclosed 0) fun v hv => hv.1) hclosed
  have hp (j : ℕ) := (Set.mem_iInter.mp hz j).2 j le_rfl
  refine ⟨z,?_⟩
  rintro ⟨r,hr⟩
  let f (j : ℕ) := (G^[2^j] z-z)/((2^j:ℕ):ℝ)
  have hf : Tendsto f atTop (𝓝 r) := hr.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hd : Tendsto (fun j => 2*f (j+1)-f j) atTop (𝓝 r) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul (hf.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id))).sub hf
    rw [show 2*r-r=r by ring] at hh
    exact hh
  have he (j : ℕ) : (Int.cast (R := ℝ) (c j))-(b-a) ≤ 2*f (j+1)-f j ∧ 2*f (j+1)-f j ≤ (Int.cast (R := ℝ) (c j))+(b-a) := by
    have h1 := hp j
    have h2 := hp (j+1)
    have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num) 
    have hpos : (0:ℝ) < 2^j := by positivity
    change a ≤ G^[2^j] z - (Int.cast (R := ℝ) (s j)) ∧ G^[2^j] z - (Int.cast (R := ℝ) (s j)) ≤ b at h1
    change a ≤ G^[2^(j+1)] z - (Int.cast (R := ℝ) (s (j+1))) ∧ G^[2^(j+1)] z - (Int.cast (R := ℝ) (s (j+1))) ≤ b at h2
    have hsum : (Int.cast (R := ℝ) (s (j+1))) = (Int.cast (R := ℝ) (s j)) + 2^j * (Int.cast (R := ℝ) (c j)) := by simp [s]
    rw [hsum] at h2
    have hx : 2*f (j+1)-f j = (G^[2^(j+1)] z-G^[2^j] z)/(2^j:ℝ) := by
      simp only [f,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      field_simp
      rw [← pow_succ]
      ring
    rw [hx]
    constructor
    · apply (le_div_iff₀ hpos).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hpow),h1.1,h1.2,h2.1,h2.2]
    · apply (div_le_iff₀ hpos).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hpow),h1.1,h1.2,h2.1,h2.2]
  have hlow := le_of_tendsto (hd.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)) (Eventually.of_forall (fun n => by simpa [c] using (he (2*n)).2))
  have hhigh : (l:ℝ)-(b-a) ≤ r := ge_of_tendsto (hd.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n+1 by omega) tendsto_id)) (Eventually.of_forall (fun n => by simpa [c,show (2*n+1)%2 ≠ 0 by omega] using (he (2*n+1)).1))
  linarith

set_option maxHeartbeats 400000 in
lemma general {F : ℝ → ℝ} (hc : Continuous F) (hs : ∀ x, F (x+1)=F x+1)
    (hn : ∃ x y, limsup (fun n : ℕ => (F^[n] x-x)/(n:ℝ)) atTop < limsup (fun n : ℕ => (F^[n] y-y)/(n:ℝ)) atTop) :
    ∃ z : ℝ, ¬ ∃ r : ℝ, Tendsto (fun n : ℕ => (F^[n] z-z)/(n:ℝ)) atTop (𝓝 r) := by
  by_contra! h
  obtain ⟨x,y,hxy⟩ := hn
  obtain ⟨r,hr⟩ := h x
  obtain ⟨q,hq⟩ := h y
  rw [hr.limsup_eq,hq.limsup_eq] at hxy
  let a := min x y
  let b := max x y
  have hab : a ≤ b := min_le_max
  have he : 0 < (q-r)/3 := by linarith
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hr ((q-r)/3) he
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp hq ((q-r)/3) he
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*(b-a)+5+|x-y|)/((q-r)/3))
  let n := max (max M L) (N+1)
  have hn0 : 0 < n := by dsimp [n]; omega
  have hnreal : (0:ℝ) < n := by exact_mod_cast hn0
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by dsimp [n]; omega)
  have h1 := hM n (by dsimp [n]; omega)
  have h2 := hL n (by dsimp [n]; omega)
  rw [Real.dist_eq,abs_lt] at h1 h2
  have hlarge : 4*(b-a)+5+|x-y| < (n:ℝ)*((q-r)/3) := by
    have hh := (div_lt_iff₀ he).1 hN
    exact hh.trans_le (mul_le_mul_of_nonneg_right hnN he.le)
  have hdiff : F^[n] x + 4*(b-a)+5 < F^[n] y := by
    have hh1 := (div_lt_iff₀ hnreal).1 (show (F^[n] x-x)/(n:ℝ) < r+(q-r)/3 by linarith)
    have hh2 := (lt_div_iff₀ hnreal).1 (show q-(q-r)/3 < (F^[n] y-y)/(n:ℝ) by linarith)
    linarith [le_abs_self (x-y)]
  let k : ℤ := ⌈F^[n] x-a⌉
  let l : ℤ := ⌈F^[n] x-a+3*(b-a)+2⌉
  have hk1 := Int.le_ceil (F^[n] x-a)
  have hk2 := Int.ceil_lt_add_one (F^[n] x-a)
  have hl1 := Int.le_ceil (F^[n] x-a+3*(b-a)+2)
  have hl2 := Int.ceil_lt_add_one (F^[n] x-a+3*(b-a)+2)
  change F^[n] x-a ≤ (k:ℝ) at hk1
  change (k:ℝ) < F^[n] x-a+1 at hk2
  change F^[n] x-a+3*(b-a)+2 ≤ (l:ℝ) at hl1
  change (l:ℝ) < F^[n] x-a+3*(b-a)+2+1 at hl2
  have hcover (c : ℤ) (hh : c = k ∨ c = l) (w : ℝ) (hw : w ∈ Icc a b) :
      ∃ v ∈ Icc a b, F^[n] v = w+c := by
    have hm : w+(c:ℝ) ∈ uIcc (F^[n] x) (F^[n] y) := by
      rw [uIcc_of_le (by linarith : F^[n] x ≤ F^[n] y)]
      rcases hh with rfl|rfl
      · constructor <;> linarith [hw.1,hw.2]
      · constructor <;> linarith [hw.1,hw.2]
    obtain ⟨v,hv,hv'⟩ := intermediate_value_uIcc (hc.iterate n).continuousOn hm
    exact ⟨v,hv,hv'⟩
  obtain ⟨z,hz⟩ := oscillate (hc.iterate n) (fun w => by simpa using ishift hs n 1 w)
    hab k l (by linarith) hcover
  obtain ⟨p,hp⟩ := h z
  apply hz
  refine ⟨(n:ℝ)*p,?_⟩
  have ht : Tendsto (fun m : ℕ => n*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hn0) tendsto_id
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (n:ℝ)) atTop (𝓝 (n:ℝ))).mul (hp.comp ht)
  refine hh.congr (fun m => ?_)
  simp only [Function.comp_apply,iterate_mul,Nat.cast_mul]
  by_cases hm : m = 0
  · simp [hm]
  · field_simp
    <;> ring

end OMA.P_mo_373717

open OMA.P_mo_373717

theorem OMA.solution : type_of% @OMA.S_mo_373717.main := by
  dsimp only
  constructor
  · intro F h hn
    exact general h.1 h.2 hn
  · let F : ℝ → ℝ := fun x => x+Real.sin (2*Real.pi*x)
    have hc : Continuous F := by unfold F; fun_prop
    have hs (x : ℝ) : F (x+1)=F x+1 := by
      change x+1+Real.sin (2*Real.pi*(x+1))=x+Real.sin (2*Real.pi*x)+1
      rw [show 2*Real.pi*(x+1)=2*Real.pi*x+2*Real.pi by ring,Real.sin_add_two_pi]
      ring
    have h0 (n : ℕ) : F^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',ih]; simp [F]
    have hq : F (1/4) = 1/4+1 := by
      unfold F
      rw [show 2*Real.pi*(1/4)=Real.pi/2 by ring, Real.sin_pi_div_two]
    have h4 (n : ℕ) : F^[n] (1/4) = 1/4+(n:ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply',ih]
        have hh := shift hs (n:ℤ) (1/4)
        push_cast at hh
        rw [hh,hq]
        push_cast
        ring
    have ht0 : Tendsto (fun n : ℕ => (F^[n] 0-0)/(n:ℝ)) atTop (𝓝 0) := by
      simpa [h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    have ht1 : Tendsto (fun n : ℕ => (F^[n] (1/4)-1/4)/(n:ℝ)) atTop (𝓝 1) := by
      apply Filter.EventuallyEq.tendsto
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [h4,add_sub_cancel_left,div_self (by exact_mod_cast (show n ≠ 0 by omega))]
    have hn : ∃ x y, limsup (fun n : ℕ => (F^[n] x-x)/(n:ℝ)) atTop < limsup (fun n : ℕ => (F^[n] y-y)/(n:ℝ)) atTop :=
      ⟨0,1/4,by rw [ht0.limsup_eq,ht1.limsup_eq]; norm_num⟩
    exact ⟨⟨hc,hs⟩,hn,general hc hs hn⟩
