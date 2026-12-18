import OMAStatements.S_mo_414170

open OMA.S_mo_414170

namespace OMA.P_mo_414170

open Set Topology Real

instance decTog : DecidableRel Together := fun i j => by unfold Together; infer_instance

section alg

variable {G : Type*} [Group G]

lemma tri {f : Vertex → Vertex → G} (hf : Valid f) {x y z : Vertex}
    (h1 : Together x y) (h2 : Together y z) (h3 : Together x z) : f x y * f y z = f x z :=
  hf x y z h1 h2 h3

def v0 : Vertex := (0, true)

lemma direct {f : Vertex → Vertex → G} (hf : Valid f) {i k k' : Vertex} (hk : Together v0 k)
    (hki : Together k i) (hk' : Together v0 k') (hk'i : Together k' i) (hkk : Together k k') :
    f v0 k * f k i = f v0 k' * f k' i := by
  rw [← tri hf hkk hk'i hki, ← mul_assoc, tri hf hk hkk hk']

lemma bridge : ∀ i k k' : Vertex, Together v0 k → Together k i → Together v0 k' →
    Together k' i → ¬ Together k k' →
    ∃ k'', Together v0 k'' ∧ Together k'' i ∧ Together k k'' ∧ Together k'' k' := by
  decide

lemma indep {f : Vertex → Vertex → G} (hf : Valid f) {i k k' : Vertex} (hk : Together v0 k)
    (hki : Together k i) (hk' : Together v0 k') (hk'i : Together k' i) :
    f v0 k * f k i = f v0 k' * f k' i := by
  by_cases h : Together k k'
  · exact direct hf hk hki hk' hk'i h
  · obtain ⟨k'', h1, h2, h3, h4⟩ := bridge i k k' hk hki hk' hk'i h
    rw [direct hf hk hki h1 h2 h3, direct hf h1 h2 hk' hk'i h4]

def m (i : Vertex) : Vertex := if i = (1, false) then (2, true) else (1, true)

lemma m_spec : ∀ i, Together v0 (m i) ∧ Together (m i) i := by decide

lemma common : ∀ i j : Vertex, Together i j →
    ∃ k, Together v0 k ∧ Together k i ∧ Together k j := by decide

lemma coboundary {f : Vertex → Vertex → G} (hf : Valid f) :
    ∃ a : Vertex → G, ∀ i j, Together i j → f i j = (a i)⁻¹ * a j := by
  refine ⟨fun i => f v0 (m i) * f (m i) i, fun i j hij => ?_⟩
  obtain ⟨k, hk0, hki, hkj⟩ := common i j hij
  have ei := indep hf (m_spec i).1 (m_spec i).2 hk0 hki
  have ej := indep hf (m_spec j).1 (m_spec j).2 hk0 hkj
  show f i j = (f v0 (m i) * f (m i) i)⁻¹ * (f v0 (m j) * f (m j) j)
  rw [ei, ej, ← tri hf hki hij hkj]
  group

lemma related_all {f g : Vertex → Vertex → G} (hf : Valid f) (hg : Valid g) : Related f g := by
  obtain ⟨a, ha⟩ := coboundary hf
  obtain ⟨b, hb⟩ := coboundary hg
  refine ⟨fun i => (a i)⁻¹ * b i, fun i j h => ?_⟩
  rw [ha i j h, hb i j h]
  group

end alg

noncomputable section

lemma two_ne {p : Base} (h : |p.1.1| < 1) : p.1.2 ≠ 0 := by
  intro h0
  have := p.2
  rw [h0] at this
  simp at this
  linarith

def phi (p : Base) : Circle :=
  if h : p.1.2 = 0 then 1 else
    ⟨p.1.2 / (‖p.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)])⟩

lemma phi_coe {p : Base} (h : p.1.2 ≠ 0) : (phi p : ℂ) = p.1.2 / (‖p.1.2‖ : ℂ) := by
  simp [phi, h]

lemma phi_cont : ContinuousOn phi {p : Base | p.1.2 ≠ 0} := by
  have hi : Topology.IsInducing ((↑) : Circle → ℂ) := Topology.IsInducing.subtypeVal
  refine hi.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (fun p : Base => p.1.2 / (‖p.1.2‖ : ℂ)) {p : Base | p.1.2 ≠ 0} := by
    have c2 : Continuous (fun p : Base => p.1.2) := continuous_snd.comp continuous_subtype_val
    refine c2.continuousOn.div (Complex.continuous_ofReal.comp (continuous_norm.comp c2)).continuousOn
      (fun x hx => ?_)
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  refine h1.congr (fun x hx => ?_)
  exact phi_coe hx

def psi (i j : Bool) (x : Base) : Circle :=
  if i = j then 1 else if i then phi x else (phi x)⁻¹

lemma psi_comp (i j k : Bool) (x : Base) (v : Circle) :
    psi j k x * (psi i j x * v) = psi i k x * v := by
  cases i <;> cases j <;> cases k <;> simp [psi]

def bs : Bool → Set Base
  | true => {p | -1/2 < p.1.1}
  | false => {p | p.1.1 < 1/2}

lemma c1 : Continuous (fun p : Base => p.1.1) := continuous_fst.comp continuous_subtype_val

lemma psi_cont (i j : Bool) : ContinuousOn (psi i j) (bs i ∩ bs j) := by
  have hsub : bs true ∩ bs false ⊆ {p : Base | p.1.2 ≠ 0} := by
    intro p ⟨h1, h2⟩
    apply two_ne
    simp only [bs, mem_setOf_eq] at h1 h2
    rw [abs_lt]; constructor <;> linarith
  cases i <;> cases j
  · exact continuousOn_const
  · refine (ContinuousOn.inv (phi_cont.mono ?_)).congr (fun x _ => by simp [psi])
    rw [inter_comm]; exact hsub
  · exact (phi_cont.mono hsub).congr (fun x _ => by simp [psi])
  · exact continuousOn_const

def Clut : FiberBundleCore Bool Base Circle where
  baseSet := bs
  isOpen_baseSet := by
    intro i; cases i
    · exact isOpen_lt c1 continuous_const
    · exact isOpen_lt continuous_const c1
  indexAt := fun p => decide (0 < p.1.1)
  mem_baseSet_at := by
    intro p
    by_cases h : 0 < p.1.1
    · simp only [h, decide_true, bs, mem_setOf_eq]; linarith
    · simp only [h, decide_false, bs, mem_setOf_eq]; linarith
  coordChange := fun i j x v => psi i j x * v
  coordChange_self := by intro i x _ v; simp [psi]
  continuousOn_coordChange := by
    intro i j
    exact ((psi_cont i j).comp continuousOn_fst (fun p hp => hp.1)).mul continuousOn_snd
  coordChange_comp := by intro i j k x _ v; exact psi_comp i j k x v

def Triv : FiberBundleCore Unit Base Circle where
  baseSet := fun _ => univ
  isOpen_baseSet := fun _ => isOpen_univ
  indexAt := fun _ => ()
  mem_baseSet_at := fun _ => mem_univ _
  coordChange := fun _ _ _ v => v
  coordChange_self := fun _ _ _ _ => rfl
  continuousOn_coordChange := fun _ _ => continuous_snd.continuousOn
  coordChange_comp := fun _ _ _ _ _ _ => rfl

lemma exp_sum_range (f : ℕ → ℝ) (n : ℕ) :
    Circle.exp (∑ k ∈ Finset.range n, f k) = ∏ k ∈ Finset.range n, Circle.exp (f k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, Circle.exp_add, ih]

lemma lift (g : ℝ × ℝ → Circle) (hg : Continuous g) (hper : ∀ s, g (s, 0) = g (s, 1)) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Icc 0 1) ∧ (∀ t, Circle.exp (H t) = g (1, t) / g (0, t)) ∧
      H 0 = H 1 := by
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, δpos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hu 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0:ℝ) < N := lt_trans (by positivity) hN
  have hN0 : N ≠ 0 := by exact_mod_cast hNpos.ne'
  let F : ℝ → ℕ → Circle := fun t j => g ((j:ℝ) / N, t)
  let r : ℕ → ℝ → Circle := fun k t => F t (k + 1) / F t k
  refine ⟨fun t => ∑ k ∈ Finset.range N, Complex.arg (r k t : ℂ), ?_, ?_, ?_⟩
  · apply continuousOn_finset_sum
    intro k hk t ht
    have hk' : k < N := Finset.mem_range.1 hk
    have hrc : Continuous (fun t => (r k t : ℂ)) := by
      refine continuous_subtype_val.comp ?_
      exact (hg.comp (continuous_const.prodMk continuous_id)).div'
        (hg.comp (continuous_const.prodMk continuous_id))
    refine ContinuousAt.comp_continuousWithinAt (Complex.continuousAt_arg ?_) hrc.continuousWithinAt
    -- slit plane membership
    have hmem1 : (((k + 1 : ℕ) : ℝ) / N, t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
      refine ⟨⟨by positivity, ?_⟩, ht⟩
      rw [div_le_one hNpos]; exact_mod_cast hk'
    have hmem2 : (((k : ℕ) : ℝ) / N, t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
      refine ⟨⟨by positivity, ?_⟩, ht⟩
      rw [div_le_one hNpos]; exact_mod_cast hk'.le
    have hd : dist (((k + 1 : ℕ) : ℝ) / N, t) (((k : ℕ) : ℝ) / N, t) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; field_simp; ring
      rw [this, abs_of_pos (by positivity), max_eq_left (by positivity)]
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ δpos] at hN
      linarith
    have h1 := hδ _ hmem1 _ hmem2 hd
    have hnorm : ‖((r k t : Circle) : ℂ) - 1‖ < 1 := by
      have e : ((r k t : Circle) : ℂ) - 1 =
          ((F t (k+1) : ℂ) - (F t k : ℂ)) / (F t k : ℂ) := by
        simp only [r, Circle.coe_div]
        field_simp [Circle.coe_ne_zero]
      rw [e, norm_div, Circle.norm_coe, div_one]
      have h1' : dist ((F t (k+1) : ℂ)) (F t k : ℂ) < 1 := h1
      rwa [dist_eq_norm] at h1'
    rw [Complex.mem_slitPlane_iff]
    left
    have := (Complex.abs_re_le_norm (((r k t : Circle) : ℂ) - 1))
    rw [Complex.sub_re, Complex.one_re] at this
    have := (abs_lt.1 (lt_of_le_of_lt this hnorm)).1
    linarith
  · intro t
    simp only
    rw [exp_sum_range]
    simp only [Circle.exp_arg]
    rw [Finset.prod_range_div (F t) N]
    simp only [F]
    congr 2
    · rw [div_self hNpos.ne']
    · simp
  · simp only
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [r, F, hper]

def D (θ : ℝ) : ℝ := |Real.cos θ| + |Real.sin θ|

lemma D_ge (θ : ℝ) : 1 ≤ D θ := by
  unfold D
  nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ), abs_nonneg (Real.cos θ),
    abs_nonneg (Real.sin θ), Real.sin_sq_add_cos_sq θ]

lemma D_pos (θ : ℝ) : 0 < D θ := lt_of_lt_of_le one_pos (D_ge θ)

def cc (θ : ℝ) : ℂ := (Circle.exp θ : ℂ) / (D θ : ℂ)

lemma cc_N (θ : ℝ) : |(cc θ).re| + |(cc θ).im| = 1 := by
  simp only [cc, Complex.div_ofReal_re, Complex.div_ofReal_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_div, abs_of_pos (D_pos θ)]
  rw [← add_div]
  exact div_self (D_pos θ).ne'

def sc (s : ℝ) : ℝ := min 1 |s|

lemma sc_nonneg (s : ℝ) : 0 ≤ sc s := le_min zero_le_one (abs_nonneg s)
lemma sc_le (s : ℝ) : sc s ≤ 1 := min_le_left _ _

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

def P (b : Bool) (s t : ℝ) : Base :=
  ⟨(sgn b * (1 - sc s), (sc s : ℂ) * cc (2 * π * t)), by
    simp only
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_mul, abs_sgn,
      abs_of_nonneg (sc_nonneg s), abs_of_nonneg (sub_nonneg.2 (sc_le s))]
    have := cc_N (2 * π * t)
    linear_combination sc s * this⟩

lemma P_cont (b : Bool) : Continuous (fun st : ℝ × ℝ => P b st.1 st.2) := by
  apply Continuous.subtype_mk
  have hsc : Continuous sc := continuous_const.min continuous_abs
  have hD : Continuous D := (Real.continuous_cos.abs).add (Real.continuous_sin.abs)
  have hcc : Continuous cc := by
    refine (continuous_subtype_val.comp Circle.exp.continuous).div
      (Complex.continuous_ofReal.comp hD) (fun x => ?_)
    exact Complex.ofReal_ne_zero.2 (D_pos x).ne'
  refine Continuous.prodMk ?_ ?_
  · exact continuous_const.mul (continuous_const.sub (hsc.comp continuous_fst))
  · exact (Complex.continuous_ofReal.comp (hsc.comp continuous_fst)).mul
      (hcc.comp (continuous_const.mul continuous_snd))

lemma P_per (b : Bool) (s : ℝ) : P b s 0 = P b s 1 := by
  apply Subtype.ext
  simp [P, cc, D]

lemma P_pole (b : Bool) (t : ℝ) : P b 0 t = P b 0 0 := by
  apply Subtype.ext
  simp [P, sc]

lemma P_eq (t : ℝ) : P false 1 t = P true 1 t := by
  apply Subtype.ext
  simp [P, sc]

lemma P_mem (b : Bool) (s t : ℝ) : P b s t ∈ bs b := by
  cases b
  · show sgn false * (1 - sc s) < 1/2
    simp only [sgn]; have := sc_le s; norm_num; linarith
  · show -1/2 < sgn true * (1 - sc s)
    simp only [sgn]; have := sc_le s; norm_num; linarith

lemma phi_eq (t : ℝ) : phi (P true 1 t) = Circle.exp (2 * π * t) := by
  have hsc : sc 1 = 1 := by simp [sc]
  have hne : (P true 1 t).1.2 ≠ 0 := by
    simp only [P, hsc, Complex.ofReal_one, one_mul, cc]
    exact div_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (D_pos _).ne')
  apply Circle.ext
  rw [phi_coe hne]
  simp only [P, hsc, Complex.ofReal_one, one_mul, cc]
  rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (D_pos _).le]
  have := (D_pos (2 * π * t)).ne'
  have h2 : ((D (2 * π * t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 this
  push_cast
  field_simp

lemma not_iso : ¬ Isomorphic ⟨Unit, Triv⟩ ⟨Bool, Clut⟩ := by
  rintro ⟨e, he⟩
  let f0 : Base → Triv.TotalSpace := fun x => ⟨x, (1 : Circle)⟩
  have hf0 : Continuous f0 := Triv.continuous_const_section (1 : Circle) (fun _ _ _ _ => rfl)
  let s : Base → Clut.TotalSpace := fun x => e (f0 x)
  have hs : Continuous s := e.continuous.comp hf0
  have hps : ∀ x, (s x).1 = x := fun x => he (f0 x)
  let σ : Bool → Base → Circle := fun i x => ((Clut.localTriv i) (s x)).2
  have hσ : ∀ i, ContinuousOn (σ i) (bs i) := by
    intro i
    refine continuous_snd.comp_continuousOn
      ((Clut.localTriv i).continuousOn.comp hs.continuousOn (fun x hx => ?_))
    rw [FiberBundleCore.mem_localTriv_source]
    show (s x).1 ∈ bs i
    rw [hps]; exact hx
  have hrel : ∀ x, σ false x = phi x * σ true x := by
    have gen : ∀ (y : Base) (v : Circle),
        psi (Clut.indexAt y) false y * v = phi y * (psi (Clut.indexAt y) true y * v) := by
      intro y v
      rw [← psi_comp (Clut.indexAt y) true false y v, show psi true false y = phi y by simp [psi]]
    intro x
    exact (gen (s x).1 (s x).2).trans (congrArg (· * σ true x) (congrArg phi (hps x)))
  let gT : ℝ × ℝ → Circle := fun st => σ true (P true st.1 st.2)
  let gF : ℝ × ℝ → Circle := fun st => σ false (P false st.1 st.2)
  have hgT : Continuous gT :=
    (hσ true).comp_continuous (P_cont true) (fun st => P_mem true _ _)
  have hgF : Continuous gF :=
    (hσ false).comp_continuous (P_cont false) (fun st => P_mem false _ _)
  obtain ⟨HT, hTc, hTe, hT01⟩ := lift gT hgT (fun s => by simp only [gT, P_per])
  obtain ⟨HF, hFc, hFe, hF01⟩ := lift gF hgF (fun s => by simp only [gF, P_per])
  let K : ℝ → ℝ := fun t => HF t - HT t - 2 * π * t
  have hKc : ContinuousOn K (Icc 0 1) :=
    (hFc.sub hTc).sub (continuous_const.mul continuous_id).continuousOn
  have hKe : ∀ t, Circle.exp (K t) = gT (0, 0) / gF (0, 0) := by
    intro t
    have e1 := hFe t
    have e2 := hTe t
    have p1 : gT (0, t) = gT (0, 0) := by simp only [gT, P_pole]
    have p2 : gF (0, t) = gF (0, 0) := by simp only [gF, P_pole]
    have e3 : gF (1, t) = Circle.exp (2 * π * t) * gT (1, t) := by
      simp only [gF, gT, P_eq, hrel, phi_eq]
    rw [p1] at e2
    rw [p2, e3] at e1
    simp only [K, Circle.exp_sub, e1, e2]
    apply Circle.ext
    simp only [Circle.coe_div, Circle.coe_mul]
    have := Circle.coe_ne_zero (gT (1, t))
    have := Circle.coe_ne_zero (gT (0, 0))
    have := Circle.coe_ne_zero (gF (0, 0))
    have := Circle.coe_ne_zero (Circle.exp (2 * π * t))
    field_simp
  have hK1 : K 1 = K 0 - 2 * π := by
    simp only [K, hT01, hF01]; ring
  have hmem : K 0 - π ∈ Icc (K 1) (K 0) := by
    rw [hK1]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hKc hmem
  have hpi : Circle.exp π = 1 := by
    rw [show π = K 0 - (K 0 - π) by ring, Circle.exp_sub, ← ht, hKe t, hKe 0, div_self']
  exact Circle.exp_pi_ne_one hpi

end

end OMA.P_mo_414170

theorem OMA.solution : type_of% @OMA.S_mo_414170.main := by
  intro G _ ⟨enc, hval, hiso⟩
  exact OMA.P_mo_414170.not_iso
    (hiso ⟨Unit, OMA.P_mo_414170.Triv⟩ ⟨Bool, OMA.P_mo_414170.Clut⟩
      (OMA.P_mo_414170.related_all (hval _) (hval _)))
