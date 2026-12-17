import OMAStatements.S_mo_279339

open OMA.S_mo_279339
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.P_mo_279339

section QuadraticMin

/-- Elementary Hilbert-like convergence for decreasing nonempty convex sets under a coercive
continuous quadratic form. -/
lemma convex_decreasing_min_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : E → ℝ) (hQ_cont : Continuous Q) (c : ℝ) (hc : 0 < c)
    (hQ_coercive : ∀ x, c * ‖x‖ ^ 2 ≤ Q x)
    (hQ_para : ∀ x y, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y)
    (hQ_half : ∀ x, Q ((2 : ℝ)⁻¹ • x) = (4 : ℝ)⁻¹ * Q x)
    (S : ℕ → Set E) (hS_anti : Antitone S)
    (hS_ne : ∀ n, (S n).Nonempty) (hS_conv : ∀ n, Convex ℝ (S n))
    {M : ℝ} (hM : ∀ n, ∃ x ∈ S n, Q x ≤ M) :
    ∃ (x : E) (xs : ℕ → E), (∀ n, xs n ∈ S n) ∧ Tendsto xs atTop (𝓝 x) ∧
      (∀ n, Q (xs n) ≤ sInf (Q '' S n) + ((n : ℝ) + 1)⁻¹) ∧
      Tendsto (fun n => Q (xs n)) atTop (𝓝 (Q x)) := by
  have hQ_nonneg : ∀ x, 0 ≤ Q x := fun x =>
    le_trans (mul_nonneg hc.le (sq_nonneg _)) (hQ_coercive x)
  have hbdd_below : ∀ n, BddBelow (Q '' S n) := fun n =>
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hQ_nonneg y⟩
  let d : ℕ → ℝ := fun n => sInf (Q '' S n)
  have hd_mono : Monotone d := by
    intro m n hmn
    apply csInf_le_csInf (hbdd_below m)
    · exact (hS_ne n).image Q
    · exact image_mono (hS_anti hmn)
  have hd_le_M : ∀ n, d n ≤ M := by
    intro n
    obtain ⟨y, hyS, hyM⟩ := hM n
    exact (csInf_le (hbdd_below n) (mem_image_of_mem Q hyS)).trans hyM
  obtain ⟨L, hL⟩ : ∃ L, Tendsto d atTop (𝓝 L) :=
    ⟨⨆ n, d n, tendsto_atTop_ciSup hd_mono ⟨M, by rintro _ ⟨n, rfl⟩; exact hd_le_M n⟩⟩
  have hxs_ex : ∀ n : ℕ, ∃ y ∈ S n, Q y ≤ d n + ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hlt : d n < d n + ((n : ℝ) + 1)⁻¹ := lt_add_of_pos_right _ hpos
    obtain ⟨_, ⟨y, hyS, rfl⟩, hy⟩ := exists_lt_of_csInf_lt ((hS_ne n).image Q) hlt
    exact ⟨y, hyS, hy.le⟩
  choose xs hxs_mem hxs_le using hxs_ex
  have h_cauchy : CauchySeq xs := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd_cauchy := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hd_cauchy
    obtain ⟨N₁, hN₁⟩ := hd_cauchy (c * ε ^ 2 / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show 0 < c * ε ^ 2 / 8 by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hnm)
    have hmN₁ : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hmN₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have h_mid : (2 : ℝ)⁻¹ • (xs m + xs n) ∈ S n := by
      have hmS : xs m ∈ S n := hS_anti hnm (hxs_mem m)
      have hnS : xs n ∈ S n := hxs_mem n
      have hconv := (hS_conv n) hmS hnS (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      simpa [smul_add] using hconv
    have hdn_le : d n ≤ Q ((2 : ℝ)⁻¹ • (xs m + xs n)) :=
      csInf_le (hbdd_below n) (mem_image_of_mem Q h_mid)
    have h_para := hQ_para (xs m) (xs n)
    have h_half := hQ_half (xs m + xs n)
    have h_diff_bound : Q (xs m - xs n) ≤
        2 * (d m - d n) + 2 * ((m : ℝ) + 1)⁻¹ + 2 * ((n : ℝ) + 1)⁻¹ := by
      have h1 := hxs_le m
      have h2 := hxs_le n
      linarith
    have hdm_dn : d m - d n < c * ε ^ 2 / 4 := by
      have := hN₁ m hmN₁ n hnN₁
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd_mono hnm))] at this
      exact this
    have hm_inv : ((m : ℝ) + 1)⁻¹ < c * ε ^ 2 / 8 := by
      have hm_cast : (N₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmN₂
      exact (inv_anti₀ (by positivity) hm_cast).trans_lt (by simpa [one_div] using hN₂)
    have hn_inv : ((n : ℝ) + 1)⁻¹ < c * ε ^ 2 / 8 := by
      have hn_cast : (N₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnN₂
      exact (inv_anti₀ (by positivity) hn_cast).trans_lt (by simpa [one_div] using hN₂)
    have hQ_lt : Q (xs m - xs n) < c * ε ^ 2 := by linarith
    have hc_sq : c * ‖xs m - xs n‖ ^ 2 < c * ε ^ 2 :=
      (hQ_coercive (xs m - xs n)).trans_lt hQ_lt
    have h_sq : ‖xs m - xs n‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hc_sq hc.le
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (xs m - xs n)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h_cauchy
  exact ⟨x, xs, hxs_mem, hx, hxs_le, hQ_cont.continuousAt.tendsto.comp hx⟩

end QuadraticMin

section EnergyProps

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X}

lemma a_para (a : Bilinear H) (u v : H) :
    a (u + v) (u + v) + a (u - v) (u - v) = 2 * a u u + 2 * a v v := by
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  ring

lemma a_half (a : Bilinear H) (u : H) :
    a ((2 : ℝ)⁻¹ • u) ((2 : ℝ)⁻¹ • u) = (4 : ℝ)⁻¹ * a u u := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma a_smul_sq (a : Bilinear H) (t : ℝ) (u : H) :
    a (t • u) (t • u) = t ^ 2 * a u u := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma a_cont (a : Bilinear H) : Continuous (fun u : H => a u u) :=
  (a.continuous.comp continuous_id).clm_apply continuous_id

lemma a_neg_parts_zero {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hp : PartsOrthogonal j a)
    (u : H) : ∃ up un : H,
    j up = Lp.posPart (j u) ∧
    j un = Lp.negPart (j u) ∧
    up - un = u ∧ a up un = 0 ∧ a un up = 0 ∧ a u u = a up up + a un un := by
  obtain ⟨up, un, hup, hun, ha1⟩ := hp u
  obtain ⟨up', un', hup', hun', ha2⟩ := hp (-u)
  have hjup : j up = Lp.posPart (j u) := by
    ext x
    filter_upwards [hup, Lp.coeFn_posPart (j u)] with x hx1 hx2
    rw [hx1, hx2]
  have hjun : j un = Lp.negPart (j u) := by
    ext x
    filter_upwards [hun, Lp.coeFn_negPart_eq_max (j u)] with x hx1 hx2
    rw [hx1, hx2]
  have hj_sub : j (up - un) = j u := by
    rw [map_sub]
    ext x
    filter_upwards [Lp.coeFn_sub (j up) (j un), hup, hun] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
    exact max_zero_sub_max_neg_zero_eq_self (j u x)
  have hsub : up - un = u := hj hj_sub
  have hj_up' : j up' = j un := by
    ext x
    filter_upwards [hup', hun, Lp.coeFn_neg (j u)] with x hx1 hx2 hx3
    rw [hx1, hx2, map_neg, hx3, Pi.neg_apply]
  have hj_un' : j un' = j up := by
    ext x
    filter_upwards [hun', hup, Lp.coeFn_neg (j u)] with x hx1 hx2 hx3
    rw [hx1, hx2, map_neg, hx3, Pi.neg_apply, neg_neg]
  have hup'_eq : up' = un := hj hj_up'
  have hun'_eq : un' = up := hj hj_un'
  have ha2' : a un up = 0 := by simpa [hup'_eq, hun'_eq] using ha2
  have ha_eq : a u u = a up up + a un un := by
    conv_lhs => rw [← hsub]
    simp only [map_sub, ContinuousLinearMap.sub_apply, ha1, ha2']
    ring
  exact ⟨up, un, hjup, hjun, hsub, ha1, ha2', ha_eq⟩

lemma L2_norm_sq_para (f g : L2 μ) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 = 2 * ‖f‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ f g
  linarith

lemma L2_norm_sq_eq_integral (f : L2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = @inner ℝ (L2 μ) _ f f := (real_inner_self_eq_norm_sq f).symm
  rw [h1, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [sq]

lemma L2_norm_sq_eq_lintegral (f : L2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ := by
  have hint : Integrable (fun x => (f x) ^ 2) μ := by
    have hint_sq : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
      simpa using (Lp.memLp f).integrable_sq
    refine hint_sq.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  rw [L2_norm_sq_eq_integral f,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]

lemma L2_posPart_add_negPart (f : L2 μ) :
    Lp.posPart f + Lp.negPart f = |f| := by
  ext x
  filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.negPart f), Lp.coeFn_posPart f,
    Lp.coeFn_negPart_eq_max f, Lp.coeFn_abs f] with x hx1 hx2 hx3 hx4
  rw [hx1, Pi.add_apply, hx2, hx3, hx4]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring

lemma L2_norm_abs (f : L2 μ) : ‖|f|‖ = ‖f‖ := by
  have hsq : ‖|f|‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with x hx
    rw [hx, sq_abs]
  nlinarith [norm_nonneg |f|, norm_nonneg f]

lemma L2_sup_eq (f g : L2 μ) :
    f ⊔ g = (2 : ℝ)⁻¹ • (f + g + |f - g|) := by
  ext x
  filter_upwards [Lp.coeFn_sup f g, Lp.coeFn_smul (2 : ℝ)⁻¹ (f + g + |f - g|),
    Lp.coeFn_add (f + g) |f - g|, Lp.coeFn_add f g, Lp.coeFn_abs (f - g),
    Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sup_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, Pi.add_apply, h5, h6,
    Pi.sub_apply]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma L2_inf_eq (f g : L2 μ) :
    f ⊓ g = (2 : ℝ)⁻¹ • (f + g - |f - g|) := by
  ext x
  filter_upwards [Lp.coeFn_inf f g, Lp.coeFn_smul (2 : ℝ)⁻¹ (f + g - |f - g|),
    Lp.coeFn_sub (f + g) |f - g|, Lp.coeFn_add f g, Lp.coeFn_abs (f - g),
    Lp.coeFn_sub f g] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.inf_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, Pi.add_apply, h5, h6,
    Pi.sub_apply]
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma L2_norm_sq_sup_add_inf (f g : L2 μ) :
    ‖f ⊔ g‖ ^ 2 + ‖f ⊓ g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have h1 : (f ⊔ g) + (f ⊓ g) = f + g := by
    ext x
    filter_upwards [Lp.coeFn_add (f ⊔ g) (f ⊓ g), Lp.coeFn_sup f g, Lp.coeFn_inf f g,
      Lp.coeFn_add f g] with x ha hb hc hd
    rw [ha, Pi.add_apply, hb, hc, hd, Pi.add_apply]
    exact max_add_min (f x) (g x)
  have h2 : (f ⊔ g) - (f ⊓ g) = |f - g| := by
    rw [L2_sup_eq, L2_inf_eq, ← smul_sub]
    ext x
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ ((f + g + |f - g|) - (f + g - |f - g|)),
      Lp.coeFn_sub (f + g + |f - g|) (f + g - |f - g|),
      Lp.coeFn_add (f + g) |f - g|, Lp.coeFn_sub (f + g) |f - g|] with x h3 h4 h5 h6
    rw [h3, Pi.smul_apply, smul_eq_mul, h4, Pi.sub_apply, h5, h6, Pi.add_apply, Pi.sub_apply]
    ring
  have hpara1 := L2_norm_sq_para (f ⊔ g) (f ⊓ g)
  have hpara2 := L2_norm_sq_para f g
  rw [h1, h2, L2_norm_abs] at hpara1
  linarith

def graphSubmodule (j : Inclusion μ H) : Submodule ℝ (H × L2 μ) :=
  (LinearMap.id.prod j).range

lemma graphRelation_eq_topologicalClosure (j : Inclusion μ H) :
    GraphRelation j = ((graphSubmodule j).topologicalClosure : Set (H × L2 μ)) := by
  simp only [GraphRelation, graphSubmodule, Submodule.topologicalClosure_coe]
  congr 1

lemma graphRelation_zero (j : Inclusion μ H) : (0, 0) ∈ GraphRelation j := by
  rw [graphRelation_eq_topologicalClosure]
  exact (graphSubmodule j).topologicalClosure.zero_mem

lemma graphRelation_add (j : Inclusion μ H) {u v : H} {f g : L2 μ}
    (hu : (u, f) ∈ GraphRelation j) (hv : (v, g) ∈ GraphRelation j) :
    (u + v, f + g) ∈ GraphRelation j := by
  rw [graphRelation_eq_topologicalClosure] at hu hv ⊢
  exact (graphSubmodule j).topologicalClosure.add_mem hu hv

lemma graphRelation_sub (j : Inclusion μ H) {u v : H} {f g : L2 μ}
    (hu : (u, f) ∈ GraphRelation j) (hv : (v, g) ∈ GraphRelation j) :
    (u - v, f - g) ∈ GraphRelation j := by
  rw [graphRelation_eq_topologicalClosure] at hu hv ⊢
  exact (graphSubmodule j).topologicalClosure.sub_mem hu hv

lemma graphRelation_neg (j : Inclusion μ H) {u : H} {f : L2 μ}
    (hu : (u, f) ∈ GraphRelation j) :
    (-u, -f) ∈ GraphRelation j := by
  rw [graphRelation_eq_topologicalClosure] at hu ⊢
  exact (graphSubmodule j).topologicalClosure.neg_mem hu

lemma graphRelation_smul (j : Inclusion μ H) (t : ℝ) {u : H} {f : L2 μ}
    (hu : (u, f) ∈ GraphRelation j) :
    (t • u, t • f) ∈ GraphRelation j := by
  rw [graphRelation_eq_topologicalClosure] at hu ⊢
  exact (graphSubmodule j).topologicalClosure.smul_mem t hu

lemma graphRelation_convex (j : Inclusion μ H) : Convex ℝ (GraphRelation j) := by
  rw [graphRelation_eq_topologicalClosure]
  exact (graphSubmodule j).topologicalClosure.convex

lemma graphRelation_isClosed (j : Inclusion μ H) : IsClosed (GraphRelation j) :=
  isClosed_closure

lemma graphRelation_mem_of_tendsto (j : Inclusion μ H) {u : H} {f : L2 μ}
    {us : ℕ → H} (hu : Tendsto us atTop (𝓝 u))
    (hju : Tendsto (fun n => j (us n)) atTop (𝓝 f)) :
    (u, f) ∈ GraphRelation j := by
  rw [GraphRelation, mem_closure_iff_seq_limit]
  exact ⟨fun n => (us n, j (us n)), fun n => ⟨us n, rfl⟩, hu.prodMk_nhds hju⟩

lemma pos_neg_split [CompleteSpace H] {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    {u : H} {f : L2 μ} (huf : (u, f) ∈ GraphRelation j) :
    ∃ uabs : H, (uabs, |f|) ∈ GraphRelation j ∧ a uabs uabs ≤ a u u := by
  obtain ⟨c, hc, hco_le⟩ := hco
  rw [GraphRelation, mem_closure_iff_seq_limit] at huf
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := huf
  choose us hus_eq using hseq_mem
  have hu_lim : Tendsto us atTop (𝓝 u) :=
    (continuous_fst.continuousAt.tendsto.comp hseq_lim).congr fun n => by simp [← hus_eq n]
  have hju_lim : Tendsto (fun n => j (us n)) atTop (𝓝 f) :=
    (continuous_snd.continuousAt.tendsto.comp hseq_lim).congr fun n => by simp [← hus_eq n]
  have hparts : ∀ n, ∃ up un : H,
      j up = Lp.posPart (j (us n)) ∧ j un = Lp.negPart (j (us n)) ∧
      up - un = us n ∧ a (us n) (us n) = a up up + a un un := by
    intro n
    obtain ⟨up, un, h1, h2, h3, _, _, h6⟩ := a_neg_parts_zero hj hp (us n)
    exact ⟨up, un, h1, h2, h3, h6⟩
  choose up_n un_n hup_j hun_j hup_sub ha_split using hparts
  let Q : H × H → ℝ := fun p => a p.1 p.1 + a p.2 p.2
  have hQ_cont : Continuous Q :=
    ((a_cont a).comp continuous_fst).add ((a_cont a).comp continuous_snd)
  have hQ_coercive : ∀ p : H × H, c * ‖p‖ ^ 2 ≤ Q p := by
    intro p
    have hnorm : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; linarith [sq_nonneg ‖p.2‖]
      · rw [hmax]; linarith [sq_nonneg ‖p.1‖]
    calc c * ‖p‖ ^ 2 ≤ c * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm hc.le
      _ = c * ‖p.1‖ ^ 2 + c * ‖p.2‖ ^ 2 := by ring
      _ ≤ a p.1 p.1 + a p.2 p.2 := add_le_add (hco_le p.1) (hco_le p.2)
  have hQ_para : ∀ p q : H × H, Q (p + q) + Q (p - q) = 2 * Q p + 2 * Q q := by
    intro p q
    simp only [Q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    linarith [a_para a p.1 q.1, a_para a p.2 q.2]
  have hQ_half : ∀ p : H × H, Q ((2 : ℝ)⁻¹ • p) = (4 : ℝ)⁻¹ * Q p := by
    intro p
    simp only [Q, Prod.smul_fst, Prod.smul_snd, a_half]
    ring
  let pts : ℕ → H × H := fun n => (up_n n, un_n n)
  let S : ℕ → Set (H × H) := fun N => convexHull ℝ (pts '' Ici N)
  have hS_anti : Antitone S := fun m n hmn =>
    convexHull_mono (image_mono (Ici_subset_Ici.mpr hmn))
  have hS_ne : ∀ N, (S N).Nonempty := fun N =>
    ⟨pts N, subset_convexHull ℝ _ ⟨N, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hS_conv : ∀ N, Convex ℝ (S N) := fun N => convex_convexHull ℝ _
  have ha_tend : Tendsto (fun n => a (us n) (us n)) atTop (𝓝 (a u u)) :=
    (a_cont a).continuousAt.tendsto.comp hu_lim
  obtain ⟨M, hM_bound⟩ : ∃ M : ℝ, ∀ n, a (us n) (us n) ≤ M := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) 1 zero_lt_one
    let supN : ℝ := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k => a (us k) (us k)
    refine ⟨max (a u u + 1) supN, fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k => a (us k) (us k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have h1 := hN n (le_of_not_ge hn)
      rw [Real.dist_eq, abs_lt] at h1
      linarith [le_max_left (a u u + 1) supN]
  have hM : ∀ N, ∃ p ∈ S N, Q p ≤ M := by
    intro N
    refine ⟨pts N, subset_convexHull ℝ _ ⟨N, mem_Ici.mpr le_rfl, rfl⟩, ?_⟩
    simp only [Q, pts, ← ha_split N]
    exact hM_bound N
  obtain ⟨⟨up, un⟩, xs, hxs_mem, hxs_lim, hxs_inf, hQ_lim⟩ :=
    convex_decreasing_min_seq Q hQ_cont c hc hQ_coercive hQ_para hQ_half
      S hS_anti hS_ne hS_conv hM
  have hQ_le_auu : Q (up, un) ≤ a u u := by
    have hsInf_le : ∀ N, sInf (Q '' S N) ≤ a u u := by
      intro N
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨N', hN'⟩ := (Metric.tendsto_atTop.mp ha_tend) ε hε
      let k := max N N'
      have hk_mem : pts k ∈ S N := subset_convexHull ℝ _ ⟨k, mem_Ici.mpr (le_max_left _ _), rfl⟩
      have hk_lt : Q (pts k) < a u u + ε := by
        have hk' := hN' k (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at hk'
        simp only [Q, pts, ← ha_split k]
        linarith
      have hbdd : BddBelow (Q '' S N) :=
        ⟨0, by rintro _ ⟨y, _, rfl⟩; exact le_trans (mul_nonneg hc.le (sq_nonneg _)) (hQ_coercive y)⟩
      exact (csInf_le hbdd (mem_image_of_mem Q hk_mem)).trans_lt hk_lt
    have h_le : ∀ N, Q (xs N) ≤ a u u + ((N : ℝ) + 1)⁻¹ :=
      fun N => (hxs_inf N).trans (add_le_add_left (hsInf_le N) _)
    have h_rhs : Tendsto (fun N : ℕ => a u u + ((N : ℝ) + 1)⁻¹) atTop (𝓝 (a u u)) := by
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hQ_lim h_rhs (Eventually.of_forall h_le)
  have h_sub_lim : Tendsto (fun N => (xs N).1 - (xs N).2) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop] at hu_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    let L : H × H →ₗ[ℝ] H := LinearMap.fst ℝ H H - LinearMap.snd ℝ H H
    have hball : pts '' Ici n ⊆ L ⁻¹' Metric.ball u ε := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [mem_preimage, Metric.mem_ball, L, LinearMap.sub_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, pts, hup_sub k]
      exact hN k (hn.trans hk)
    have hconv_pre : Convex ℝ (L ⁻¹' Metric.ball u ε) :=
      (convex_ball u ε).linear_preimage L
    have hsub_ball := (hconv_pre.convexHull_subset_iff.mpr hball) (hxs_mem n)
    simpa [L] using hsub_ball
  have h_sub_eq : up - un = u := by
    have h1 := (continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hxs_lim
    exact tendsto_nhds_unique h1 h_sub_lim
  have hj_pos_lim : Tendsto (fun N => j (xs N).1) atTop (𝓝 (Lp.posPart f)) := by
    have h_pos_tend : Tendsto (fun n => Lp.posPart (j (us n))) atTop (𝓝 (Lp.posPart f)) :=
      Lp.continuous_posPart.continuousAt.tendsto.comp hju_lim
    rw [Metric.tendsto_atTop] at h_pos_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_pos_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    let L : H × H →ₗ[ℝ] L2 μ := j.comp (LinearMap.fst ℝ H H)
    have hball : pts '' Ici n ⊆ L ⁻¹' Metric.ball (Lp.posPart f) ε := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [mem_preimage, Metric.mem_ball, L, LinearMap.comp_apply, LinearMap.fst_apply,
        pts, hup_j k]
      exact hN k (hn.trans hk)
    have hconv_pre : Convex ℝ (L ⁻¹' Metric.ball (Lp.posPart f) ε) :=
      (convex_ball (Lp.posPart f) ε).linear_preimage L
    have hsub_ball := (hconv_pre.convexHull_subset_iff.mpr hball) (hxs_mem n)
    simpa [L] using hsub_ball
  have hj_neg_lim : Tendsto (fun N => j (xs N).2) atTop (𝓝 (Lp.negPart f)) := by
    have h_neg_tend : Tendsto (fun n => Lp.negPart (j (us n))) atTop (𝓝 (Lp.negPart f)) :=
      Lp.continuous_negPart.continuousAt.tendsto.comp hju_lim
    rw [Metric.tendsto_atTop] at h_neg_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_neg_tend ε hε
    refine ⟨N, fun n hn => ?_⟩
    let L : H × H →ₗ[ℝ] L2 μ := j.comp (LinearMap.snd ℝ H H)
    have hball : pts '' Ici n ⊆ L ⁻¹' Metric.ball (Lp.negPart f) ε := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [mem_preimage, Metric.mem_ball, L, LinearMap.comp_apply, LinearMap.snd_apply,
        pts, hun_j k]
      exact hN k (hn.trans hk)
    have hconv_pre : Convex ℝ (L ⁻¹' Metric.ball (Lp.negPart f) ε) :=
      (convex_ball (Lp.negPart f) ε).linear_preimage L
    have hsub_ball := (hconv_pre.convexHull_subset_iff.mpr hball) (hxs_mem n)
    simpa [L] using hsub_ball
  have hup_mem : (up, Lp.posPart f) ∈ GraphRelation j :=
    graphRelation_mem_of_tendsto j (continuous_fst.continuousAt.tendsto.comp hxs_lim) hj_pos_lim
  have hun_mem : (un, Lp.negPart f) ∈ GraphRelation j :=
    graphRelation_mem_of_tendsto j (continuous_snd.continuousAt.tendsto.comp hxs_lim) hj_neg_lim
  refine ⟨up + un, ?_, ?_⟩
  · rw [← L2_posPart_add_negPart f]
    exact graphRelation_add j hup_mem hun_mem
  · have hpara := a_para a up un
    rw [h_sub_eq] at hpara
    have hQ_eq : a up up + a un un ≤ a u u := hQ_le_auu
    linarith

lemma RelaxedEnergy_le_of_mem {j : Inclusion μ H} {a : Bilinear H} {u : H} {f : L2 μ}
    (h : (u, f) ∈ GraphRelation j) :
    RelaxedEnergy j a f ≤ ENNReal.ofReal (a u u + ‖f‖ ^ 2) :=
  iInf_le (fun h0 : {v : H // (v, f) ∈ GraphRelation j} => ENNReal.ofReal (a h0.1 h0.1 + ‖f‖ ^ 2))
    ⟨u, h⟩

lemma RelaxedEnergy_abs_le [CompleteSpace H] {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    (f : L2 μ) :
    RelaxedEnergy j a |f| ≤ RelaxedEnergy j a f := by
  refine le_iInf fun ⟨u, hu⟩ => ?_
  obtain ⟨uabs, huabs_mem, huabs_le⟩ := pos_neg_split hj hco hp hu
  refine (RelaxedEnergy_le_of_mem huabs_mem).trans ?_
  rw [L2_norm_abs]
  refine ENNReal.ofReal_le_ofReal (by linarith)

lemma RelaxedEnergy_sup_inf_le [CompleteSpace H] {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    (f g : L2 μ) :
    RelaxedEnergy j a (f ⊔ g) + RelaxedEnergy j a (f ⊓ g) ≤
      RelaxedEnergy j a f + RelaxedEnergy j a g := by
  refine ENNReal.le_iInf_add_iInf fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  obtain ⟨uabs, huabs_mem, huabs_le⟩ :=
    pos_neg_split hj hco hp (graphRelation_sub j hu hv)
  let usup := (2 : ℝ)⁻¹ • (u + v + uabs)
  let uinf := (2 : ℝ)⁻¹ • (u + v - uabs)
  have hsup_mem : (usup, f ⊔ g) ∈ GraphRelation j := by
    rw [L2_sup_eq]
    exact graphRelation_smul j _ (graphRelation_add j (graphRelation_add j hu hv) huabs_mem)
  have hinf_mem : (uinf, f ⊓ g) ∈ GraphRelation j := by
    rw [L2_inf_eq]
    exact graphRelation_smul j _ (graphRelation_sub j (graphRelation_add j hu hv) huabs_mem)
  have ha_sum : a usup usup + a uinf uinf ≤ a u u + a v v := by
    have h1 := a_para a (u + v) uabs
    have h2 := a_para a u v
    have h3 : a usup usup = (4 : ℝ)⁻¹ * a (u + v + uabs) (u + v + uabs) := a_half a _
    have h4 : a uinf uinf = (4 : ℝ)⁻¹ * a (u + v - uabs) (u + v - uabs) := a_half a _
    linarith
  obtain ⟨c, hc, hco_le⟩ := hco
  have h_nonneg1 : 0 ≤ a usup usup + ‖f ⊔ g‖ ^ 2 :=
    add_nonneg (le_trans (mul_nonneg hc.le (sq_nonneg _)) (hco_le usup)) (sq_nonneg _)
  have h_nonneg2 : 0 ≤ a uinf uinf + ‖f ⊓ g‖ ^ 2 :=
    add_nonneg (le_trans (mul_nonneg hc.le (sq_nonneg _)) (hco_le uinf)) (sq_nonneg _)
  have h1 := RelaxedEnergy_le_of_mem (a := a) hsup_mem
  have h2 := RelaxedEnergy_le_of_mem (a := a) hinf_mem
  calc RelaxedEnergy j a (f ⊔ g) + RelaxedEnergy j a (f ⊓ g)
      ≤ ENNReal.ofReal (a usup usup + ‖f ⊔ g‖ ^ 2) +
          ENNReal.ofReal (a uinf uinf + ‖f ⊓ g‖ ^ 2) := add_le_add h1 h2
    _ = ENNReal.ofReal ((a usup usup + a uinf uinf) + (‖f ⊔ g‖ ^ 2 + ‖f ⊓ g‖ ^ 2)) := by
        rw [← ENNReal.ofReal_add h_nonneg1 h_nonneg2]; congr 1; ring
    _ ≤ ENNReal.ofReal ((a u u + a v v) + (‖f‖ ^ 2 + ‖g‖ ^ 2)) := by
        rw [L2_norm_sq_sup_add_inf]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (a u u + ‖f‖ ^ 2) + ENNReal.ofReal (a v v + ‖g‖ ^ 2) := by
        have ha_u : 0 ≤ a u u + ‖f‖ ^ 2 :=
          add_nonneg (le_trans (mul_nonneg hc.le (sq_nonneg _)) (hco_le u)) (sq_nonneg _)
        have ha_v : 0 ≤ a v v + ‖g‖ ^ 2 :=
          add_nonneg (le_trans (mul_nonneg hc.le (sq_nonneg _)) (hco_le v)) (sq_nonneg _)
        rw [← ENNReal.ofReal_add ha_u ha_v]; congr 1; ring

lemma RelaxedEnergy_add_le {j : Inclusion μ H} {a : Bilinear H}
    (hco : Coercive a) (f g : L2 μ) :
    RelaxedEnergy j a (f + g) ≤ 2 * RelaxedEnergy j a f + 2 * RelaxedEnergy j a g := by
  obtain ⟨c, hc, hco_le⟩ := hco
  have hpos : ∀ w : H, 0 ≤ a w w := fun w =>
    le_trans (mul_nonneg hc.le (sq_nonneg _)) (hco_le w)
  simp_rw [RelaxedEnergy]
  rw [ENNReal.mul_iInf_of_ne (by simp) (by simp), ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  refine ENNReal.le_iInf_add_iInf fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
  refine (RelaxedEnergy_le_of_mem (graphRelation_add j hu hv)).trans ?_
  have ha_le : a (u + v) (u + v) ≤ 2 * a u u + 2 * a v v := by
    have := a_para a u v
    linarith [hpos (u - v)]
  have hnorm_le : ‖f + g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
    have := L2_norm_sq_para f g
    linarith [sq_nonneg ‖f - g‖]
  have h1 : 0 ≤ 2 * (a u u + ‖f‖ ^ 2) := mul_nonneg (by norm_num) (add_nonneg (hpos u) (sq_nonneg _))
  have h2 : 0 ≤ 2 * (a v v + ‖g‖ ^ 2) := mul_nonneg (by norm_num) (add_nonneg (hpos v) (sq_nonneg _))
  have h_mul1 : 2 * ENNReal.ofReal (a u u + ‖f‖ ^ 2) = ENNReal.ofReal (2 * (a u u + ‖f‖ ^ 2)) := by
    conv_lhs => lhs; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num)]
  have h_mul2 : 2 * ENNReal.ofReal (a v v + ‖g‖ ^ 2) = ENNReal.ofReal (2 * (a v v + ‖g‖ ^ 2)) := by
    conv_lhs => lhs; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num)]
  rw [h_mul1, h_mul2, ← ENNReal.ofReal_add h1 h2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma RelaxedEnergy_neg {j : Inclusion μ H} {a : Bilinear H} (f : L2 μ) :
    RelaxedEnergy j a (-f) = RelaxedEnergy j a f := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨u, hu⟩ => ?_
    refine (RelaxedEnergy_le_of_mem (graphRelation_neg j hu)).trans_eq ?_
    simp [map_neg, norm_neg]
  · refine le_iInf fun ⟨u, hu⟩ => ?_
    have hu' : (-u, f) ∈ GraphRelation j := by simpa using graphRelation_neg j hu
    refine (RelaxedEnergy_le_of_mem hu').trans_eq ?_
    simp [map_neg, norm_neg]

lemma RelaxedEnergy_smul {j : Inclusion μ H} {a : Bilinear H}
    (t : ℝ) (f : L2 μ) :
    RelaxedEnergy j a (t • f) ≤ ENNReal.ofReal (t ^ 2) * RelaxedEnergy j a f := by
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero]
    refine le_antisymm ?_ bot_le
    refine (RelaxedEnergy_le_of_mem (graphRelation_zero j)).trans_eq ?_
    simp
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hpos : ENNReal.ofReal (t ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr ht2).ne'
    have htop : ENNReal.ofReal (t ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.div_le_iff hpos htop]
    refine le_iInf fun ⟨u, hu⟩ => ?_
    rw [ENNReal.div_le_iff hpos htop, mul_comm]
    refine (RelaxedEnergy_le_of_mem (graphRelation_smul j t hu)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg t)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [a_smul_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

lemma RelaxedEnergy_norm_sq_le {j : Inclusion μ H} {a : Bilinear H}
    (hco : Coercive a) (f : L2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) ≤ RelaxedEnergy j a f := by
  obtain ⟨c, hc, hco_le⟩ := hco
  refine le_iInf fun ⟨u, _⟩ => ENNReal.ofReal_le_ofReal ?_
  linarith [mul_nonneg hc.le (sq_nonneg ‖u‖), hco_le u]

end EnergyProps

section CapacityPart

variable {X H : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {μ : Measure X}

lemma capacity_empty (j : Inclusion μ H) (a : Bilinear H) : Capacity j a ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le (fun U : {U : Set X // IsOpen U ∧ ∅ ⊆ U} => OpenCapacity j a U.1)
    ⟨∅, isOpen_empty, Subset.rfl⟩).trans ?_
  have h0 : ∀ᵐ x ∂μ.restrict ∅, (1 : ℝ) ≤ (0 : L2 μ) x := by
    rw [Measure.restrict_empty]
    simp
  refine (iInf_le (fun f : {f : L2 μ // ∀ᵐ x ∂μ.restrict ∅, 1 ≤ f x} => RelaxedEnergy j a f.1)
    ⟨0, h0⟩).trans ?_
  refine (RelaxedEnergy_le_of_mem (graphRelation_zero j)).trans ?_
  simp

lemma capacity_monotone (j : Inclusion μ H) (a : Bilinear H) : Monotone (Capacity j a) := by
  intro A B hAB
  refine le_iInf fun U => ?_
  exact iInf_le (fun V : {V : Set X // IsOpen V ∧ A ⊆ V} => OpenCapacity j a V.1)
    ⟨U.1, U.2.1, hAB.trans U.2.2⟩

lemma capacity_open (j : Inclusion μ H) (a : Bilinear H) (U : Set X) (hU : IsOpen U) :
    Capacity j a U = OpenCapacity j a U := by
  refine le_antisymm ?_ ?_
  · exact iInf_le (fun V : {V : Set X // IsOpen V ∧ U ⊆ V} => OpenCapacity j a V.1) ⟨U, hU, Subset.rfl⟩
  · refine le_iInf fun ⟨V, _, hUV⟩ => le_iInf fun ⟨f, hf⟩ => ?_
    have hfU : ∀ᵐ x ∂μ.restrict U, 1 ≤ f x := ae_mono (Measure.restrict_mono hUV le_rfl) hf
    exact iInf_le (fun g : {g : L2 μ // ∀ᵐ x ∂μ.restrict U, 1 ≤ g x} => RelaxedEnergy j a g.1)
      ⟨f, hfU⟩

lemma openCapacity_mono (j : Inclusion μ H) (a : Bilinear H) {U V : Set X} (hUV : U ⊆ V) :
    OpenCapacity j a U ≤ OpenCapacity j a V := by
  refine le_iInf fun ⟨f, hf⟩ => ?_
  exact iInf_le (fun g : {g : L2 μ // ∀ᵐ x ∂μ.restrict U, 1 ≤ g x} => RelaxedEnergy j a g.1)
    ⟨f, ae_mono (Measure.restrict_mono hUV le_rfl) hf⟩

lemma measure_le_openCapacity {a : Bilinear H} (hco : Coercive a) (j : Inclusion μ H) (U : Set X) :
    μ U ≤ OpenCapacity j a U := by
  refine le_iInf fun ⟨f, hf⟩ => ?_
  refine le_trans ?_ (RelaxedEnergy_norm_sq_le hco f)
  have h_one : μ U = ∫⁻ _ in U, (1 : ℝ≥0∞) ∂μ := by simp
  rw [h_one]
  have h_le_int : ∫⁻ _ in U, (1 : ℝ≥0∞) ∂μ ≤ ∫⁻ x in U, ENNReal.ofReal ((f x) ^ 2) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hf] with x hx
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine h_le_int.trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  rw [L2_norm_sq_eq_lintegral]

lemma measure_le_capacity {a : Bilinear H} (hco : Coercive a) (j : Inclusion μ H) (A : Set X) :
    μ A ≤ Capacity j a A := by
  refine le_iInf fun ⟨U, _, hAU⟩ => ?_
  exact (measure_mono hAU).trans (measure_le_openCapacity hco j U)

lemma openCapacity_strong_subadd {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a)
    (hp : PartsOrthogonal j a) (U V : Set X) :
    OpenCapacity j a (U ∪ V) + OpenCapacity j a (U ∩ V) ≤
      OpenCapacity j a U + OpenCapacity j a V := by
  refine ENNReal.le_iInf_add_iInf fun ⟨f, hf⟩ ⟨g, hg⟩ => ?_
  have hsup : ∀ᵐ x ∂μ.restrict (U ∪ V), 1 ≤ (f ⊔ g) x := by
    rw [ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae (Lp.coeFn_sup f g), hf] with x hx1 hx2
      rw [hx1]
      exact hx2.trans (le_max_left _ _)
    · filter_upwards [ae_restrict_of_ae (Lp.coeFn_sup f g), hg] with x hx1 hx2
      rw [hx1]
      exact hx2.trans (le_max_right _ _)
  have hinf : ∀ᵐ x ∂μ.restrict (U ∩ V), 1 ≤ (f ⊓ g) x := by
    have hf' : ∀ᵐ x ∂μ.restrict (U ∩ V), 1 ≤ f x :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hf
    have hg' : ∀ᵐ x ∂μ.restrict (U ∩ V), 1 ≤ g x :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hg
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_inf f g), hf', hg'] with x h1 h2 h3
    rw [h1]
    exact le_min h2 h3
  have h1 : OpenCapacity j a (U ∪ V) ≤ RelaxedEnergy j a (f ⊔ g) :=
    iInf_le (fun h : {h : L2 μ // ∀ᵐ x ∂μ.restrict (U ∪ V), 1 ≤ h x} => RelaxedEnergy j a h.1)
      ⟨f ⊔ g, hsup⟩
  have h2 : OpenCapacity j a (U ∩ V) ≤ RelaxedEnergy j a (f ⊓ g) :=
    iInf_le (fun h : {h : L2 μ // ∀ᵐ x ∂μ.restrict (U ∩ V), 1 ≤ h x} => RelaxedEnergy j a h.1)
      ⟨f ⊓ g, hinf⟩
  exact (add_le_add h1 h2).trans (RelaxedEnergy_sup_inf_le hj hco hp f g)

lemma capacity_strong_subadd {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a)
    (hp : PartsOrthogonal j a) (A B : Set X) :
    Capacity j a (A ∪ B) + Capacity j a (A ∩ B) ≤ Capacity j a A + Capacity j a B := by
  refine ENNReal.le_iInf_add_iInf fun ⟨U, hUo, hAU⟩ ⟨V, hVo, hBV⟩ => ?_
  have h1 : Capacity j a (A ∪ B) ≤ OpenCapacity j a (U ∪ V) := by
    rw [← capacity_open j a (U ∪ V) (hUo.union hVo)]
    exact capacity_monotone j a (union_subset_union hAU hBV)
  have h2 : Capacity j a (A ∩ B) ≤ OpenCapacity j a (U ∩ V) := by
    rw [← capacity_open j a (U ∩ V) (hUo.inter hVo)]
    exact capacity_monotone j a (inter_subset_inter hAU hBV)
  exact (add_le_add h1 h2).trans (openCapacity_strong_subadd hj hco hp U V)

lemma capacity_compact_lt_top {j : Inclusion μ H} (a : Bilinear H)
    (huc : UniformCore j) {K : Set X} (hK : IsCompact K) :
    Capacity j a K < ⊤ := by
  obtain ⟨f₀, hf₀_one, _, hf₀_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let f : X → ℝ := fun x => 2 * f₀ x
  have hf_cont : Continuous f := continuous_const.mul f₀.continuous
  have hf_supp : HasCompactSupport f := hf₀_supp.comp_left (mul_zero 2)
  obtain ⟨u, g, hg_cont, _, hjug, hfg_lt⟩ := huc f hf_cont hf_supp (1 / 2) (by norm_num)
  let U : Set X := {x | 1 < g x}
  have hUo : IsOpen U := isOpen_lt continuous_const hg_cont
  have hKU : K ⊆ U := by
    intro x hx
    have hx1 : f x = 2 := by simp [f, hf₀_one hx]
    have hlt := hfg_lt x
    rw [hx1, abs_lt] at hlt
    change 1 < g x
    linarith
  have hu_ge : ∀ᵐ x ∂μ.restrict U, 1 ≤ (j u : X → ℝ) x := by
    filter_upwards [ae_restrict_of_ae hjug, ae_restrict_mem hUo.measurableSet] with x hx1 hx2
    rw [hx1]
    exact hx2.le
  have hcap_le : Capacity j a K ≤ RelaxedEnergy j a (j u) := by
    refine (iInf_le (fun V : {V : Set X // IsOpen V ∧ K ⊆ V} => OpenCapacity j a V.1)
      ⟨U, hUo, hKU⟩).trans ?_
    exact iInf_le (fun h : {h : L2 μ // ∀ᵐ x ∂μ.restrict U, 1 ≤ h x} => RelaxedEnergy j a h.1)
      ⟨j u, hu_ge⟩
  have h_mem : (u, j u) ∈ GraphRelation j := subset_closure ⟨u, rfl⟩
  exact hcap_le.trans_lt ((RelaxedEnergy_le_of_mem h_mem).trans_lt ENNReal.ofReal_lt_top)

lemma openCapacity_iUnion_monotone {j : Inclusion μ H} {a : Bilinear H}
    (hco : Coercive a) {U : ℕ → Set X} (hU_mono : Monotone U) (hU_open : ∀ n, IsOpen (U n)) :
    OpenCapacity j a (⋃ n, U n) = ⨆ n, OpenCapacity j a (U n) := by
  refine le_antisymm ?_ (iSup_le fun n => openCapacity_mono j a (subset_iUnion U n))
  by_cases htop : ⨆ n, OpenCapacity j a (U n) = ⊤
  · rw [htop]; exact le_top
  let B : ℝ := (⨆ n, OpenCapacity j a (U n)).toReal
  have hB_eq : ENNReal.ofReal B = ⨆ n, OpenCapacity j a (U n) :=
    ENNReal.ofReal_toReal htop
  let E := H × L2 μ
  obtain ⟨c, hc, hco_le⟩ := hco
  let c' : ℝ := min c 1
  have hc' : 0 < c' := lt_min hc zero_lt_one
  let Q : E → ℝ := fun p => a p.1 p.1 + ‖p.2‖ ^ 2
  have hQ_cont : Continuous Q :=
    ((a_cont a).comp continuous_fst).add ((continuous_norm.pow 2).comp continuous_snd)
  have hQ_coercive : ∀ p : E, c' * ‖p‖ ^ 2 ≤ Q p := by
    intro p
    have hnorm : ‖p‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; linarith [sq_nonneg ‖p.2‖]
      · rw [hmax]; linarith [sq_nonneg ‖p.1‖]
    have h1 : c' * ‖p.1‖ ^ 2 ≤ a p.1 p.1 :=
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg _)).trans (hco_le p.1)
    have h2 : c' * ‖p.2‖ ^ 2 ≤ ‖p.2‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖p.2‖)
    linarith [mul_le_mul_of_nonneg_left hnorm hc'.le]
  have hQ_para : ∀ p q : E, Q (p + q) + Q (p - q) = 2 * Q p + 2 * Q q := by
    intro p q
    have h1 := a_para a p.1 q.1
    have h2 := L2_norm_sq_para p.2 q.2
    change (a (p.1 + q.1) (p.1 + q.1) + ‖p.2 + q.2‖ ^ 2) +
        (a (p.1 - q.1) (p.1 - q.1) + ‖p.2 - q.2‖ ^ 2) =
      2 * (a p.1 p.1 + ‖p.2‖ ^ 2) + 2 * (a q.1 q.1 + ‖q.2‖ ^ 2)
    linarith
  have hQ_half : ∀ p : E, Q ((2 : ℝ)⁻¹ • p) = (4 : ℝ)⁻¹ * Q p := by
    intro p
    change a ((2 : ℝ)⁻¹ • p.1) ((2 : ℝ)⁻¹ • p.1) + ‖(2 : ℝ)⁻¹ • p.2‖ ^ 2 =
      (4 : ℝ)⁻¹ * (a p.1 p.1 + ‖p.2‖ ^ 2)
    rw [a_half, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    ring
  let S : ℕ → Set E := fun n =>
    {p : E | p ∈ GraphRelation j ∧ ∀ᵐ x ∂μ.restrict (U n), 1 ≤ p.2 x}
  have hS_anti : Antitone S := fun m n hmn p ⟨hp1, hp2⟩ =>
    ⟨hp1, ae_mono (Measure.restrict_mono (hU_mono hmn) le_rfl) hp2⟩
  have hS_conv : ∀ n, Convex ℝ (S n) := by
    intro n p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ s t hs ht hst
    refine ⟨graphRelation_convex j hp1 hq1 hs ht hst, ?_⟩
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (s • p.2) (t • q.2)),
      ae_restrict_of_ae (Lp.coeFn_smul s p.2),
      ae_restrict_of_ae (Lp.coeFn_smul t q.2), hp2, hq2] with x h1 h2 h3 h4 h5
    change (1 : ℝ) ≤ (s • p.2 + t • q.2) x
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hS_closed : ∀ n, IsClosed (S n) := by
    intro n
    refine (graphRelation_isClosed j).inter ?_
    change IsClosed {p : E | ∀ᵐ x ∂μ.restrict (U n), 1 ≤ p.2 x}
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq hlim
    have h_l2_lim : Tendsto (fun k => (seq k).2) atTop (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_l2_lim).exists_seq_tendsto_ae
    have hφ_res : ∀ᵐ x ∂μ.restrict (U n),
        Tendsto (fun k => (seq (φ k)).2 x) atTop (𝓝 (p.2 x)) :=
      ae_restrict_of_ae hφ
    have h_all : ∀ᵐ x ∂μ.restrict (U n), ∀ k, 1 ≤ (seq (φ k)).2 x :=
      ae_all_iff.mpr fun k => hseq (φ k)
    filter_upwards [hφ_res, h_all] with x hx_lim hx_ge
    exact ge_of_tendsto hx_lim (Eventually.of_forall hx_ge)
  have hM : ∀ n, ∃ p ∈ S n, Q p ≤ B + 1 := by
    intro n
    have hlt : OpenCapacity j a (U n) < ENNReal.ofReal (B + 1) := by
      refine (le_iSup (fun m => OpenCapacity j a (U m)) n).trans_lt ?_
      rw [← hB_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith
    obtain ⟨⟨f, hf⟩, hf_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨u, hu⟩, hu_lt⟩ := iInf_lt_iff.mp hf_lt
    refine ⟨(u, f), ⟨hu, hf⟩, ?_⟩
    have hnn : 0 ≤ Q (u, f) := le_trans (mul_nonneg hc'.le (sq_nonneg _)) (hQ_coercive (u, f))
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mp hu_lt).le
  have hS_ne : ∀ n, (S n).Nonempty := fun n => let ⟨p, hp, _⟩ := hM n; ⟨p, hp⟩
  obtain ⟨p, xs, hxs_mem, hxs_lim, hxs_inf, hQ_lim⟩ :=
    convex_decreasing_min_seq Q hQ_cont c' hc' hQ_coercive hQ_para hQ_half
      S hS_anti hS_ne hS_conv hM
  have hp_mem : ∀ n, p ∈ S n := fun n =>
    (hS_closed n).mem_of_tendsto hxs_lim
      (eventually_atTop.mpr ⟨n, fun m hm => hS_anti hm (hxs_mem m)⟩)
  have hp_graph : p ∈ GraphRelation j := (hp_mem 0).1
  have hp_ge : ∀ᵐ x ∂μ.restrict (⋃ n, U n), 1 ≤ p.2 x := by
    rw [ae_restrict_iff' (isOpen_iUnion hU_open).measurableSet]
    have h_zero : ∀ n, μ (U n ∩ {x | ¬ (1 ≤ p.2 x)}) = 0 := by
      intro n
      have hn := (hp_mem n).2
      rw [ae_restrict_iff' (hU_open n).measurableSet, ae_iff] at hn
      simpa [Set.inter_def] using hn
    have h_union_zero : μ ((⋃ n, U n) ∩ {x | ¬ (1 ≤ p.2 x)}) = 0 := by
      rw [iUnion_inter]
      exact measure_iUnion_null h_zero
    rw [ae_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h_union_zero] with x hx hxU
    by_contra hnot
    exact hx ⟨hxU, hnot⟩
  have hsInf_le_B : ∀ n, sInf (Q '' S n) ≤ B := by
    intro n
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hlt : OpenCapacity j a (U n) < ENNReal.ofReal (B + ε) := by
      refine (le_iSup (fun m => OpenCapacity j a (U m)) n).trans_lt ?_
      rw [← hB_eq, ENNReal.ofReal_lt_ofReal_iff (by
        have hBnn : 0 ≤ B := ENNReal.toReal_nonneg
        linarith)]
      linarith
    obtain ⟨⟨f, hf⟩, hf_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨u, hu⟩, hu_lt⟩ := iInf_lt_iff.mp hf_lt
    have hnn : 0 ≤ Q (u, f) := le_trans (mul_nonneg hc'.le (sq_nonneg _)) (hQ_coercive (u, f))
    have hQlt : Q (u, f) < B + ε := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mp hu_lt
    have hbdd : BddBelow (Q '' S n) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact le_trans (mul_nonneg hc'.le (sq_nonneg _)) (hQ_coercive y)⟩
    exact (csInf_le hbdd (mem_image_of_mem Q ⟨hu, hf⟩)).trans_lt hQlt
  have hQ_le_B : Q p ≤ B := by
    have h_le : ∀ n, Q (xs n) ≤ B + ((n : ℝ) + 1)⁻¹ :=
      fun n => (hxs_inf n).trans (add_le_add_left (hsInf_le_B n) _)
    have h_rhs : Tendsto (fun n : ℕ => B + ((n : ℝ) + 1)⁻¹) atTop (𝓝 B) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hQ_lim h_rhs (Eventually.of_forall h_le)
  calc OpenCapacity j a (⋃ n, U n)
      ≤ RelaxedEnergy j a p.2 :=
        iInf_le (fun h : {h : L2 μ // ∀ᵐ x ∂μ.restrict (⋃ n, U n), 1 ≤ h x} =>
          RelaxedEnergy j a h.1) ⟨p.2, hp_ge⟩
    _ ≤ ENNReal.ofReal (Q p) := RelaxedEnergy_le_of_mem hp_graph
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hQ_le_B
    _ = ⨆ n, OpenCapacity j a (U n) := hB_eq

lemma capacity_iUnion_monotone {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    {A : ℕ → Set X} (hA : Monotone A) :
    Capacity j a (⋃ i, A i) = ⨆ i, Capacity j a (A i) := by
  refine le_antisymm ?_ (iSup_le fun i => capacity_monotone j a (subset_iUnion A i))
  by_cases htop : ⨆ i, Capacity j a (A i) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hfin : ∀ i, Capacity j a (A i) < ⊤ := fun i =>
    (le_iSup (fun k => Capacity j a (A k)) i).trans_lt (lt_top_iff_ne_top.mpr htop)
  let δ : ℕ → ℝ≥0∞ := fun i => (ε : ℝ≥0∞) / 2 ^ (i + 1)
  have hδ_pos : ∀ i, 0 < δ i := fun i =>
    ENNReal.div_pos (by simp [hε.ne']) (ENNReal.pow_ne_top (by simp))
  have hV_ex : ∀ i, ∃ V : Set X, IsOpen V ∧ A i ⊆ V ∧
      OpenCapacity j a V ≤ Capacity j a (A i) + δ i := by
    intro i
    have hlt : Capacity j a (A i) < Capacity j a (A i) + δ i :=
      ENNReal.lt_add_right (hfin i).ne (hδ_pos i).ne'
    obtain ⟨⟨V, hVo, hAV⟩, hVlt⟩ := iInf_lt_iff.mp hlt
    exact ⟨V, hVo, hAV, hVlt.le⟩
  choose V hVo hAV hV_le using hV_ex
  let U : ℕ → Set X := fun i => ⋃ k ∈ Finset.range (i + 1), V k
  have hU_open : ∀ i, IsOpen (U i) := fun i =>
    isOpen_biUnion fun k _ => hVo k
  have hU_mono : Monotone U := by
    intro m n hmn
    exact biUnion_subset_biUnion_left (Finset.range_mono (Nat.succ_le_succ hmn))
  have hAU : ∀ i, A i ⊆ U i := fun i =>
    (hAV i).trans (subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self i)))
  have hU_le : ∀ i, OpenCapacity j a (U i) ≤
      Capacity j a (A i) + ∑ k ∈ Finset.range (i + 1), δ k := by
    intro i
    induction i with
    | zero =>
      simpa [U] using hV_le 0
    | succ i ih =>
      have hU_succ : U (i + 1) = U i ∪ V (i + 1) := by
        ext x
        simp only [U, mem_iUnion, mem_union, Finset.mem_range]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hlt | rfl
          · exact Or.inl ⟨k, hlt, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hk, hxk⟩ | hx)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨i + 1, Nat.lt_succ_self (i + 1), hx⟩
      have hAi_sub : A i ⊆ U i ∩ V (i + 1) :=
        subset_inter (hAU i) ((hA (Nat.le_succ i)).trans (hAV (i + 1)))
      have h_inter_ge : Capacity j a (A i) ≤ OpenCapacity j a (U i ∩ V (i + 1)) := by
        rw [← capacity_open j a (U i ∩ V (i + 1)) ((hU_open i).inter (hVo (i + 1)))]
        exact capacity_monotone j a hAi_sub
      have h_subadd := openCapacity_strong_subadd hj hco hp (U i) (V (i + 1))
      have h_step : OpenCapacity j a (U (i + 1)) + Capacity j a (A i) ≤
          (Capacity j a (A (i + 1)) + ∑ k ∈ Finset.range (i + 2), δ k) + Capacity j a (A i) := by
        calc OpenCapacity j a (U (i + 1)) + Capacity j a (A i)
            ≤ OpenCapacity j a (U i ∪ V (i + 1)) + OpenCapacity j a (U i ∩ V (i + 1)) := by
              rw [hU_succ]; exact add_le_add le_rfl h_inter_ge
          _ ≤ OpenCapacity j a (U i) + OpenCapacity j a (V (i + 1)) := h_subadd
          _ ≤ (Capacity j a (A i) + ∑ k ∈ Finset.range (i + 1), δ k) +
                (Capacity j a (A (i + 1)) + δ (i + 1)) := add_le_add ih (hV_le (i + 1))
          _ = (Capacity j a (A (i + 1)) + ∑ k ∈ Finset.range (i + 2), δ k) + Capacity j a (A i) := by
              have hsum : ∑ k ∈ Finset.range (i + 2), δ k =
                  ∑ k ∈ Finset.range (i + 1), δ k + δ (i + 1) := Finset.sum_range_succ _ _
              rw [hsum]
              ac_rfl
      exact (ENNReal.add_le_add_iff_right (hfin i).ne).mp h_step
  have hδ_sum : ∀ i, ∑ k ∈ Finset.range (i + 1), δ k ≤ (ε : ℝ≥0∞) := by
    intro i
    calc ∑ k ∈ Finset.range (i + 1), δ k
        = (ε : ℝ≥0∞) * ∑ k ∈ Finset.range (i + 1), ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
          simp only [δ, div_eq_mul_inv, ENNReal.inv_pow, Finset.mul_sum]
      _ ≤ (ε : ℝ≥0∞) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
          gcongr
          exact ENNReal.sum_le_tsum _
      _ = (ε : ℝ≥0∞) * 1 := by
          congr 1
          have hgeom : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k = 2 := by
            rw [ENNReal.tsum_geometric]; norm_num
          have hsplit : ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) =
              ((2 : ℝ≥0∞)⁻¹) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := by
            simp_rw [pow_succ', ENNReal.tsum_mul_left]
          rw [hsplit, hgeom, ENNReal.inv_mul_cancel (by simp) (by simp)]
      _ = (ε : ℝ≥0∞) := mul_one _
  calc Capacity j a (⋃ i, A i)
      ≤ Capacity j a (⋃ i, U i) := capacity_monotone j a (iUnion_mono hAU)
    _ = OpenCapacity j a (⋃ i, U i) := capacity_open j a _ (isOpen_iUnion hU_open)
    _ = ⨆ i, OpenCapacity j a (U i) := openCapacity_iUnion_monotone hco hU_mono hU_open
    _ ≤ ⨆ i, (Capacity j a (A i) + (ε : ℝ≥0∞)) :=
        iSup_mono fun i => (hU_le i).trans (add_le_add le_rfl (hδ_sum i))
    _ ≤ (⨆ i, Capacity j a (A i)) + (ε : ℝ≥0∞) :=
        iSup_le fun i => add_le_add (le_iSup (fun k => Capacity j a (A k)) i) le_rfl

lemma capacity_union_le {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    (A B : Set X) :
    Capacity j a (A ∪ B) ≤ Capacity j a A + Capacity j a B :=
  le_trans le_self_add (capacity_strong_subadd hj hco hp A B)

lemma capacity_iUnion_le_tsum {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    (A : ℕ → Set X) :
    Capacity j a (⋃ i, A i) ≤ ∑' i, Capacity j a (A i) := by
  let B : ℕ → Set X := fun n => ⋃ i ∈ Finset.range n, A i
  have hB_mono : Monotone B := fun m n hmn =>
    biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hB_union : ⋃ n, B n = ⋃ i, A i := by
    ext x
    simp only [B, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨n, i, _, hxi⟩ => ⟨i, hxi⟩, fun ⟨i, hxi⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩⟩
  have hB_le : ∀ n, Capacity j a (B n) ≤ ∑ i ∈ Finset.range n, Capacity j a (A i) := by
    intro n
    induction n with
    | zero => simp [B, capacity_empty]
    | succ n ih =>
      have hB_succ : B (n + 1) = B n ∪ A n := by
        ext x
        simp only [B, mem_iUnion, mem_union, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, hxi⟩
          rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hlt | rfl
          · exact Or.inl ⟨i, hlt, hxi⟩
          · exact Or.inr hxi
        · rintro (⟨i, hi, hxi⟩ | hx)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
          · exact ⟨n, Nat.lt_succ_self n, hx⟩
      rw [hB_succ, Finset.sum_range_succ]
      exact (capacity_union_le hj hco hp _ _).trans (add_le_add ih le_rfl)
  rw [← hB_union, capacity_iUnion_monotone hj hco hp hB_mono]
  refine iSup_le fun n => (hB_le n).trans (ENNReal.sum_le_tsum _)

lemma capacity_iInter_compact (j : Inclusion μ H) (a : Bilinear H)
    {K : ℕ → Set X} (hK_anti : Antitone K) (hK_comp : ∀ i, IsCompact (K i)) :
    Capacity j a (⋂ i, K i) = ⨅ i, Capacity j a (K i) := by
  refine le_antisymm (le_iInf fun i => capacity_monotone j a (iInter_subset K i)) ?_
  refine le_iInf fun ⟨U, hUo, hKU⟩ => ?_
  let F : ℕ → Set X := fun i => K i \ U
  have hF_closed : ∀ i, IsClosed (F i) := fun i => (hK_comp i).isClosed.sdiff hUo
  have hF_empty : ⋂ i, F i = ∅ := by
    ext x
    simp only [F, mem_iInter, mem_diff, mem_empty_iff_false, iff_false]
    intro hx
    exact (hx 0).2 (hKU (mem_iInter.mpr fun i => (hx i).1))
  have hF_sub : ∃ i, F i = ∅ := by
    by_contra hne
    push_neg at hne
    have hfin : ∀ t : Finset ℕ, (K 0 ∩ ⋂ i ∈ t, F i).Nonempty := by
      intro t
      by_cases ht : t.Nonempty
      · obtain ⟨m, hm, hm_max⟩ := t.exists_max_image id ht
        obtain ⟨x, hx⟩ := hne m
        refine ⟨x, hK_anti (Nat.zero_le m) hx.1, mem_iInter₂.mpr fun i hi => ?_⟩
        exact ⟨hK_anti (hm_max i hi) hx.1, hx.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        obtain ⟨x, hx⟩ := hne 0
        exact ⟨x, hx.1, by simp⟩
    have h_inter := (hK_comp 0).inter_iInter_nonempty F hF_closed hfin
    rw [hF_empty, inter_empty] at h_inter
    exact h_inter.ne_empty rfl
  obtain ⟨i, hi⟩ := hF_sub
  have hKiU : K i ⊆ U := diff_eq_empty.mp hi
  have h_le : Capacity j a (K i) ≤ OpenCapacity j a U := by
    rw [← capacity_open j a U hUo]
    exact capacity_monotone j a hKiU
  exact (iInf_le (fun n => Capacity j a (K n)) i).trans h_le

lemma quasiContinuous_of_isCoreLimit {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    {f : L2 μ} (hf : IsCoreLimit j a f) :
    ∃ v : X → ℝ, (f : X → ℝ) =ᵐ[μ] v ∧ QuasiContinuous (Capacity j a) v := by
  have hex : ∀ k : ℕ, ∃ u ∈ CompactCore j, RelaxedEnergy j a (f - j u) < (8 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    refine hf ((8 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (by simp) k)
  choose us hus_core hus_lt using hex
  have hg_ex : ∀ k : ℕ, ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (j (us k) : X → ℝ) =ᵐ[μ] g := fun k => hus_core k
  choose gs hgs_cont _ hgs_ae using hg_ex
  let E : ℕ → Set X := fun k => {x : X | (2 : ℝ)⁻¹ ^ k < |gs (k + 1) x - gs k x|}
  have hE_open : ∀ k, IsOpen (E k) := fun k =>
    isOpen_lt continuous_const (((hgs_cont (k + 1)).sub (hgs_cont k)).abs)
  have hE_cap : ∀ k, Capacity j a (E k) ≤ 4 * (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    let w : L2 μ := (2 : ℝ) ^ k • |j (us (k + 1)) - j (us k)|
    have hw_ge : ∀ᵐ x ∂μ.restrict (E k), 1 ≤ w x := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul ((2 : ℝ) ^ k) |j (us (k + 1)) - j (us k)|),
        ae_restrict_of_ae (Lp.coeFn_abs (j (us (k + 1)) - j (us k))),
        ae_restrict_of_ae (Lp.coeFn_sub (j (us (k + 1))) (j (us k))),
        ae_restrict_of_ae (hgs_ae (k + 1)), ae_restrict_of_ae (hgs_ae k),
        ae_restrict_mem (hE_open k).measurableSet] with x h1 h2 h3 h4 h5 hxE
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.sub_apply, h4, h5]
      change (2 : ℝ)⁻¹ ^ k < |gs (k + 1) x - gs k x| at hxE
      have hpow : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    have hcap_le : Capacity j a (E k) ≤ RelaxedEnergy j a w := by
      rw [capacity_open j a (E k) (hE_open k)]
      exact iInf_le (fun h : {h : L2 μ // ∀ᵐ x ∂μ.restrict (E k), 1 ≤ h x} => RelaxedEnergy j a h.1)
        ⟨w, hw_ge⟩
    have hdiff_eq : j (us (k + 1)) - j (us k) = (f - j (us k)) + -(f - j (us (k + 1))) := by
      abel
    have h_en : RelaxedEnergy j a w ≤
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ 2) *
          (2 * RelaxedEnergy j a (f - j (us k)) + 2 * RelaxedEnergy j a (f - j (us (k + 1)))) := by
      refine (RelaxedEnergy_smul ((2 : ℝ) ^ k) _).trans ?_
      gcongr
      refine (RelaxedEnergy_abs_le hj hco hp _).trans ?_
      rw [hdiff_eq]
      refine (RelaxedEnergy_add_le hco _ _).trans ?_
      rw [RelaxedEnergy_neg]
    have h_ofReal_pow : ENNReal.ofReal (((2 : ℝ) ^ k) ^ 2) = (4 : ℝ≥0∞) ^ k := by
      have hpow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hpow, ENNReal.ofReal_pow (by norm_num)]
      norm_num
    refine hcap_le.trans (h_en.trans ?_)
    rw [h_ofReal_pow]
    have h1 := (hus_lt k).le
    have h2 := (hus_lt (k + 1)).le
    have h_sum : 2 * RelaxedEnergy j a (f - j (us k)) + 2 * RelaxedEnergy j a (f - j (us (k + 1))) ≤
        4 * (8 : ℝ≥0∞)⁻¹ ^ k := by
      have h8_le : (8 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ (8 : ℝ≥0∞)⁻¹ ^ k := by
        rw [pow_succ']
        exact mul_le_of_le_one_left' (by norm_num)
      calc 2 * RelaxedEnergy j a (f - j (us k)) + 2 * RelaxedEnergy j a (f - j (us (k + 1)))
          ≤ 2 * (8 : ℝ≥0∞)⁻¹ ^ k + 2 * (8 : ℝ≥0∞)⁻¹ ^ (k + 1) := by gcongr
        _ ≤ 2 * (8 : ℝ≥0∞)⁻¹ ^ k + 2 * (8 : ℝ≥0∞)⁻¹ ^ k := by gcongr
        _ = 4 * (8 : ℝ≥0∞)⁻¹ ^ k := by ring
    calc (4 : ℝ≥0∞) ^ k * (2 * RelaxedEnergy j a (f - j (us k)) +
            2 * RelaxedEnergy j a (f - j (us (k + 1))))
        ≤ (4 : ℝ≥0∞) ^ k * (4 * (8 : ℝ≥0∞)⁻¹ ^ k) := by gcongr
      _ = 4 * (2 : ℝ≥0∞)⁻¹ ^ k := by
          calc (4 : ℝ≥0∞) ^ k * (4 * (8 : ℝ≥0∞)⁻¹ ^ k)
              = 4 * ((4 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹) ^ k := by rw [mul_pow]; ring
            _ = 4 * (2 : ℝ≥0∞)⁻¹ ^ k := by
                congr 2
                rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
                  ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  let U : ℕ → Set X := fun n => ⋃ k, E (n + k)
  have hU_open : ∀ n, IsOpen (U n) := fun n => isOpen_iUnion fun k => hE_open (n + k)
  have hU_cap : ∀ n, Capacity j a (U n) ≤ 8 * (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    refine (capacity_iUnion_le_tsum hj hco hp fun k => E (n + k)).trans ?_
    calc ∑' k : ℕ, Capacity j a (E (n + k))
        ≤ ∑' k : ℕ, 4 * (2 : ℝ≥0∞)⁻¹ ^ (n + k) := ENNReal.tsum_le_tsum fun k => hE_cap (n + k)
      _ = 4 * (2 : ℝ≥0∞)⁻¹ ^ n * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
          simp_rw [pow_add, ← mul_assoc, ENNReal.tsum_mul_left]
      _ = 8 * (2 : ℝ≥0∞)⁻¹ ^ n := by
          have hgeom : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k = 2 := by
            rw [ENNReal.tsum_geometric]; norm_num
          rw [hgeom]; ring
  let N : Set X := ⋂ n, U n
  have hN_cap : Capacity j a N = 0 := by
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun n : ℕ => 8 * (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (by simp)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      fun n => (capacity_monotone j a (iInter_subset U n)).trans (hU_cap n)
  have hN_null : μ N = 0 := by
    have := measure_le_capacity hco j N
    rw [hN_cap] at this
    exact le_antisymm this bot_le
  let A : ℕ → Set X := fun k => {x : X | (2 : ℝ)⁻¹ ^ k ≤ |f x - gs k x|}
  have hA_sum : (∑' k : ℕ, μ (A k)) ≠ ⊤ := by
    have hA_le : ∀ k, μ (A k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
      intro k
      let B : Set X := {x : X | (2 : ℝ)⁻¹ ^ k ≤ |f x - j (us k) x|}
      have hAB : μ (A k) = μ B := by
        apply measure_congr
        filter_upwards [hgs_ae k] with x hx
        change ((2 : ℝ)⁻¹ ^ k ≤ |f x - gs k x|) = ((2 : ℝ)⁻¹ ^ k ≤ |f x - j (us k) x|)
        rw [hx]
      rw [hAB]
      let ε : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2
      have hε_pos : ε ≠ 0 := pow_ne_zero 2 (ENNReal.pow_pos (by simp) k).ne'
      have hε_top : ε ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.pow_ne_top (by simp))
      have h_mul : ε * μ B ≤ ∫⁻ x, ENNReal.ofReal ((f x - j (us k) x) ^ 2) ∂μ := by
        have hB_sub : B ⊆ {x : X | ε ≤ ENNReal.ofReal ((f x - j (us k) x) ^ 2)} := by
          intro x hx
          change (2 : ℝ)⁻¹ ^ k ≤ |f x - j (us k) x| at hx
          have h_sq : ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤ (f x - j (us k) x) ^ 2 := by
            have := sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k]) hx
            simpa [sq_abs] using this
          calc ε = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ 2) := by
                dsimp only [ε]
                rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
                  ENNReal.ofReal_inv_of_pos (by norm_num)]
                norm_num
            _ ≤ ENNReal.ofReal ((f x - j (us k) x) ^ 2) := ENNReal.ofReal_le_ofReal h_sq
        have hmono : ε * μ B ≤ ε * μ {x : X | ε ≤ ENNReal.ofReal ((f x - j (us k) x) ^ 2)} := by
          gcongr
        refine hmono.trans ?_
        refine mul_meas_ge_le_lintegral₀ ?_ ε
        have hm1 := (Lp.aestronglyMeasurable (f - j (us k))).aemeasurable
        have hm : AEMeasurable (fun x => (f x - j (us k) x) ^ 2) μ := by
          have : (fun x => (f x - j (us k) x) ^ 2) =ᵐ[μ] fun x => ((f - j (us k)) x) ^ 2 := by
            filter_upwards [Lp.coeFn_sub f (j (us k))] with x hx
            rw [hx, Pi.sub_apply]
          exact (AEMeasurable.pow_const hm1 2).congr this.symm
        exact hm.ennreal_ofReal
      have h_lint : ∫⁻ x, ENNReal.ofReal ((f x - j (us k) x) ^ 2) ∂μ ≤ (8 : ℝ≥0∞)⁻¹ ^ k := by
        have h_ae : (fun x => ENNReal.ofReal ((f x - j (us k) x) ^ 2)) =ᵐ[μ]
            fun x => ENNReal.ofReal (((f - j (us k)) x) ^ 2) := by
          filter_upwards [Lp.coeFn_sub f (j (us k))] with x hx
          rw [hx, Pi.sub_apply]
        rw [lintegral_congr_ae h_ae, ← L2_norm_sq_eq_lintegral]
        exact (RelaxedEnergy_norm_sq_le hco _).trans (hus_lt k).le
      have h_all : ε * μ B ≤ ε * (2 : ℝ≥0∞)⁻¹ ^ k := by
        refine h_mul.trans (h_lint.trans_eq ?_)
        have h_eq : (4 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞)⁻¹ ^ k = (8 : ℝ≥0∞)⁻¹ ^ k := by
          rw [← mul_pow, show (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (8 : ℝ≥0∞)⁻¹ by
            rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num]
        have hε_eq : ε = (4 : ℝ≥0∞)⁻¹ ^ k := by
          simp only [ε, ← pow_mul, mul_comm k 2]
          rw [pow_mul, show ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ by
            rw [← ENNReal.inv_pow]; norm_num]
        rw [hε_eq, h_eq]
      exact (ENNReal.mul_le_mul_iff_right hε_pos hε_top).mp h_all
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA_le)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun k => gs k x) atTop (𝓝 (f x)) := by
    have hae_ev := ae_eventually_notMem hA_sum
    filter_upwards [hae_ev] with x hx
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
    rw [eventually_atTop] at hx
    obtain ⟨K', hK'⟩ := hx
    refine ⟨max K K', fun k hk => ?_⟩
    have hnot : x ∉ A k := hK' k (le_trans (le_max_right _ _) hk)
    simp only [A, mem_setOf_eq, not_le] at hnot
    rw [Real.dist_eq, abs_sub_comm]
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    exact hnot.trans (hpow_le.trans_lt hK)
  have h_unif : ∀ n, ∃ u : X → ℝ, TendstoUniformlyOn gs u atTop (U n)ᶜ := by
    intro n
    have h_cauchy : UniformCauchySeqOn gs atTop (U n)ᶜ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨max n K, fun p hp q hq x hx => ?_⟩
      wlog hpq : p ≤ q generalizing p q
      · rw [dist_comm]
        exact this q hq p hp (le_of_not_ge hpq)
      have hx_not : ∀ k ≥ n, |gs (k + 1) x - gs k x| ≤ (2 : ℝ)⁻¹ ^ k := by
        intro k hk
        by_contra hlt
        push_neg at hlt
        apply hx
        refine mem_iUnion.mpr ⟨k - n, ?_⟩
        rw [Nat.add_sub_of_le hk]
        exact hlt
      have h_telesc : ∀ d : ℕ, |gs (p + d) x - gs p x| ≤
          2 * (2 : ℝ)⁻¹ ^ p - 2 * (2 : ℝ)⁻¹ ^ (p + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have htri : |gs (p + (d + 1)) x - gs p x| ≤
              |gs (p + d + 1) x - gs (p + d) x| + |gs (p + d) x - gs p x| := by
            rw [Nat.add_assoc]
            exact abs_sub_le _ _ _
          have hstep := hx_not (p + d) (le_trans (le_trans (le_max_left n K) hp) (Nat.le_add_right p d))
          have hpow : (2 : ℝ)⁻¹ ^ (p + (d + 1)) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (p + d) := by
            rw [← Nat.add_assoc, pow_succ']
          linarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      rw [Real.dist_eq, abs_sub_comm]
      have hpow_le : (2 : ℝ)⁻¹ ^ p ≤ (2 : ℝ)⁻¹ ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right n K) hp)
      have hpos_d : 0 < (2 : ℝ)⁻¹ ^ (p + d) := pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (p + d)
      linarith [h_telesc d]
    let u : X → ℝ := fun x => limUnder atTop (fun k => gs k x)
    refine ⟨u, h_cauchy.tendstoUniformlyOn_of_tendsto fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (h_cauchy.cauchySeq hx)
    simpa only [u, hy.limUnder_eq] using hy
  classical
  let v : X → ℝ := fun x => if x ∈ N then 0 else limUnder atTop (fun k => gs k x)
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hae_lim, measure_eq_zero_iff_ae_notMem.mp hN_null] with x hx_lim hxN
    simp only [v, hxN, ↓reduceIte]
    exact hx_lim.limUnder_eq.symm
  · intro ε hε
    have ht : Tendsto (fun n : ℕ => 8 * (2 : ℝ≥0∞)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (by simp)
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
    refine ⟨U n, hU_open n, (hU_cap n).trans_lt hn, ?_⟩
    obtain ⟨u, hu⟩ := h_unif n
    have h_eq : EqOn v u (U n)ᶜ := by
      intro x hx
      have hxN : x ∉ N := fun hxN => hx (mem_iInter.mp hxN n)
      simp only [v, hxN, ↓reduceIte]
      exact (hu.tendsto_at hx).limUnder_eq
    have hu_cont : ContinuousOn u (U n)ᶜ :=
      hu.continuousOn (Eventually.of_forall fun k => (hgs_cont k).continuousOn).frequently
    exact hu_cont.congr h_eq

lemma relaxedEnergy_of_continuous {j : Inclusion μ H} {a : Bilinear H}
    (hj : Function.Injective j) (hcj : Continuous j) (u : H) :
    RelaxedEnergy j a (j u) = ENNReal.ofReal (a u u + ‖j u‖ ^ 2) := by
  have hclosed : IsClosed (range fun v : H => (v, j v)) := by
    have h_eq : (range fun v : H => (v, j v)) =
        (fun p : H × L2 μ => (j p.1, p.2)) ⁻¹' Set.diagonal (L2 μ) := by
      ext ⟨v, f⟩
      simp [Set.mem_diagonal, eq_comm]
    rw [h_eq]
    exact isClosed_diagonal.preimage ((hcj.comp continuous_fst).prodMk continuous_snd)
  refine le_antisymm (RelaxedEnergy_le_of_mem (subset_closure ⟨u, rfl⟩)) (le_iInf fun ⟨v, hv⟩ => ?_)
  rw [GraphRelation, hclosed.closure_eq] at hv
  obtain ⟨w, hw⟩ := hv
  obtain ⟨rfl, hw2⟩ := Prod.ext_iff.mp hw
  have hvw : w = u := hj hw2
  subst hvw
  exact le_rfl

lemma capacityProperties_of_hypotheses
    (μ : Measure X) (j : Inclusion μ H) (a : Bilinear H)
    (hj : Function.Injective j) (hco : Coercive a) (hp : PartsOrthogonal j a)
    (huc : UniformCore j) :
    CapacityProperties j a :=
  ⟨capacity_empty j a,
   capacity_monotone j a,
   capacity_open j a,
   measure_le_capacity hco j,
   capacity_iUnion_le_tsum hj hco hp,
   capacity_strong_subadd hj hco hp,
   fun _ hK => capacity_compact_lt_top a huc hK,
   fun _ hA => capacity_iUnion_monotone hj hco hp hA,
   fun _ hK1 hK2 => capacity_iInter_compact j a hK1 hK2,
   fun _ hf => quasiContinuous_of_isCoreLimit hj hco hp hf,
   fun hcj u => relaxedEnergy_of_continuous hj hcj u⟩

end CapacityPart

section ObstructionPart

lemma leftMeasure_univ : LeftMeasure univ = 1 := by
  simp [LeftMeasure, Real.volume_Icc]

lemma rightMeasure_univ : RightMeasure univ = 1 := by
  simp [RightMeasure, Real.volume_Icc]

lemma intervalMeasure_univ : IntervalMeasure univ = 2 := by
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  rw [IntervalMeasure, hm.comap_apply, image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

instance : IsFiniteMeasure LeftMeasure := ⟨by rw [leftMeasure_univ]; simp⟩
instance : IsFiniteMeasure RightMeasure := ⟨by rw [rightMeasure_univ]; simp⟩
instance : IsFiniteMeasure IntervalMeasure := ⟨by rw [intervalMeasure_univ]; simp⟩

lemma left_intervalIntegrable (g : L2 LeftMeasure) : IntervalIntegrable g volume (-1) 0 := by
  have hint : Integrable g LeftMeasure := (Lp.memLp g).integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  exact hint

lemma right_intervalIntegrable (g : L2 RightMeasure) : IntervalIntegrable g volume 0 1 := by
  have hint : Integrable g RightMeasure := (Lp.memLp g).integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  exact hint

lemma integral_abs_le_norm {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν univ = 1) (g : L2 ν) :
    ∫ z, |g z| ∂ν ≤ ‖g‖ := by
  let one : L2 ν := (memLp_const (1 : ℝ)).toLp _
  have hone_ae : (one : ℝ → ℝ) =ᵐ[ν] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hone_norm : ‖one‖ = 1 := by
    have hsq : ‖one‖ ^ 2 = 1 := by
      rw [L2_norm_sq_eq_integral]
      calc ∫ x, (one x) ^ 2 ∂ν = ∫ x, (1 : ℝ) ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [hone_ae] with x hx
            rw [hx]; norm_num
        _ = (ν univ).toReal := by simp [Measure.real]
        _ = 1 := by rw [hν]; simp
    nlinarith [norm_nonneg one]
  have heq : ∫ z, |g z| ∂ν = @inner ℝ (L2 ν) _ |g| one := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs g, hone_ae] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, conj_trivial, one_mul]
  rw [heq]
  calc @inner ℝ (L2 ν) _ |g| one
      ≤ |@inner ℝ (L2 ν) _ |g| one| := le_abs_self _
    _ ≤ ‖|g|‖ * ‖one‖ := abs_real_inner_le_norm _ _
    _ = ‖g‖ := by rw [L2_norm_abs, hone_norm, mul_one]

lemma ae_uIoc_of_ae_left {p : ℝ → Prop} (hp : ∀ᵐ z ∂ LeftMeasure, p z)
    (a b : ℝ) (ha : a ∈ Icc (-1 : ℝ) 0) (hb : b ∈ Icc (-1 : ℝ) 0) :
    ∀ᵐ z ∂volume, z ∈ uIoc a b → p z := by
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl) hp

lemma ae_uIoc_of_ae_right {p : ℝ → Prop} (hp : ∀ᵐ z ∂ RightMeasure, p z)
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂volume, z ∈ uIoc a b → p z := by
  rw [← ae_restrict_iff' measurableSet_uIoc]
  exact ae_mono (Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl) hp

lemma left_integral_abs_le (g : L2 LeftMeasure) :
    ∫ z in (-1 : ℝ)..0, |g z| ≤ ‖g‖ := by
  rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact integral_abs_le_norm leftMeasure_univ g

lemma right_integral_abs_le (g : L2 RightMeasure) :
    ∫ z in (0 : ℝ)..1, |g z| ≤ ‖g‖ := by
  rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact integral_abs_le_norm rightMeasure_univ g

lemma leftValue_add (u v : IntervalData) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    leftValue (u + v) x = leftValue u x + leftValue v x := by
  simp only [leftValue, Prod.fst_add, Prod.snd_add]
  have h1 : IntervalIntegrable (u.1.2 : ℝ → ℝ) volume (-1) x :=
    (left_intervalIntegrable u.1.2).mono_set (uIcc_subset_uIcc_left (by simpa using hx))
  have h2 : IntervalIntegrable (v.1.2 : ℝ → ℝ) volume (-1) x :=
    (left_intervalIntegrable v.1.2).mono_set (uIcc_subset_uIcc_left (by simpa using hx))
  have hcongr : ∫ z in (-1 : ℝ)..x, ((u.1.2 + v.1.2 : L2 LeftMeasure) : ℝ → ℝ) z =
      ∫ z in (-1 : ℝ)..x, (u.1.2 z + v.1.2 z) :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_left (Lp.coeFn_add u.1.2 v.1.2) (-1) x (by norm_num) hx)
  rw [hcongr, intervalIntegral.integral_add h1 h2]
  ring

lemma leftValue_smul (t : ℝ) (u : IntervalData) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
    leftValue (t • u) x = t * leftValue u x := by
  simp only [leftValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hcongr : ∫ z in (-1 : ℝ)..x, ((t • u.1.2 : L2 LeftMeasure) : ℝ → ℝ) z =
      ∫ z in (-1 : ℝ)..x, t * u.1.2 z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_smul t u.1.2) (-1) x (by norm_num) hx] with z hz hmem
    simpa [smul_eq_mul] using hz hmem
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

lemma rightValue_add (u v : IntervalData) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    rightValue (u + v) x = rightValue u x + rightValue v x := by
  simp only [rightValue, Prod.fst_add, Prod.snd_add]
  have h1 : IntervalIntegrable (u.2.2 : ℝ → ℝ) volume 0 x :=
    (right_intervalIntegrable u.2.2).mono_set (uIcc_subset_uIcc_left (by simpa using hx))
  have h2 : IntervalIntegrable (v.2.2 : ℝ → ℝ) volume 0 x :=
    (right_intervalIntegrable v.2.2).mono_set (uIcc_subset_uIcc_left (by simpa using hx))
  have hcongr : ∫ z in (0 : ℝ)..x, ((u.2.2 + v.2.2 : L2 RightMeasure) : ℝ → ℝ) z =
      ∫ z in (0 : ℝ)..x, (u.2.2 z + v.2.2 z) :=
    intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_right (Lp.coeFn_add u.2.2 v.2.2) 0 x (by norm_num) hx)
  rw [hcongr, intervalIntegral.integral_add h1 h2]
  ring

lemma rightValue_smul (t : ℝ) (u : IntervalData) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    rightValue (t • u) x = t * rightValue u x := by
  simp only [rightValue, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hcongr : ∫ z in (0 : ℝ)..x, ((t • u.2.2 : L2 RightMeasure) : ℝ → ℝ) z =
      ∫ z in (0 : ℝ)..x, t * u.2.2 z := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_smul t u.2.2) 0 x (by norm_num) hx] with z hz hmem
    simpa [smul_eq_mul] using hz hmem
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

lemma leftValue_ac (u : IntervalData) :
    AbsolutelyContinuousOnInterval (leftValue u) (-1) 0 := by
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u.1.1) (-1) 0 := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  have h2 := (left_intervalIntegrable u.1.2).absolutelyContinuousOnInterval_intervalIntegral
    (c := (-1 : ℝ)) (by norm_num)
  exact h1.add h2

lemma rightValue_ac (u : IntervalData) :
    AbsolutelyContinuousOnInterval (rightValue u) 0 1 := by
  have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => u.2.1) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  have h2 := (right_intervalIntegrable u.2.2).absolutelyContinuousOnInterval_intervalIntegral
    (c := (0 : ℝ)) (by norm_num)
  exact h1.add h2

lemma leftValue_continuousOn (u : IntervalData) :
    ContinuousOn (leftValue u) (Icc (-1 : ℝ) 0) := by
  simpa using (leftValue_ac u).continuousOn

lemma rightValue_continuousOn (u : IntervalData) :
    ContinuousOn (rightValue u) (Icc (0 : ℝ) 1) := by
  simpa using (rightValue_ac u).continuousOn

lemma leftValue_bound (u : IntervalData) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    |leftValue u x| ≤ |u.1.1| + ‖u.1.2‖ := by
  have h1 : |∫ z in (-1 : ℝ)..x, u.1.2 z| ≤ ∫ z in (-1 : ℝ)..0, |u.1.2 z| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun _ => abs_nonneg _) (left_intervalIntegrable u.1.2).abs
  have h2 : |leftValue u x| ≤ |u.1.1| + |∫ z in (-1 : ℝ)..x, u.1.2 z| :=
    abs_add_le _ _
  linarith [left_integral_abs_le u.1.2]

lemma rightValue_bound (u : IntervalData) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |rightValue u x| ≤ |u.2.1| + ‖u.2.2‖ := by
  have h1 : |∫ z in (0 : ℝ)..x, u.2.2 z| ≤ ∫ z in (0 : ℝ)..1, |u.2.2 z| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun _ => abs_nonneg _) (right_intervalIntegrable u.2.2).abs
  have h2 : |rightValue u x| ≤ |u.2.1| + |∫ z in (0 : ℝ)..x, u.2.2 z| :=
    abs_add_le _ _
  linarith [right_integral_abs_le u.2.2]

lemma leftValue_memLp (u : IntervalData) : MemLp (leftValue u) 2 LeftMeasure := by
  let fL : ℝ → ℝ := (Icc (-1 : ℝ) 0).piecewise (leftValue u) 0
  have hm : Measurable fL :=
    (leftValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  have hae : (leftValue u) =ᵐ[LeftMeasure] fL := by
    change ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 0), leftValue u x = fL x
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun x hx => ?_
    simp [fL, piecewise, hx]
  refine MemLp.of_bound (hm.aestronglyMeasurable.congr hae.symm) (|u.1.1| + ‖u.1.2‖) ?_
  change ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 0), ‖leftValue u x‖ ≤ |u.1.1| + ‖u.1.2‖
  rw [ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact leftValue_bound u hx

lemma rightValue_memLp (u : IntervalData) : MemLp (rightValue u) 2 RightMeasure := by
  let fR : ℝ → ℝ := (Icc (0 : ℝ) 1).piecewise (rightValue u) 0
  have hm : Measurable fR :=
    (rightValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  have hae : (rightValue u) =ᵐ[RightMeasure] fR := by
    change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), rightValue u x = fR x
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun x hx => ?_
    simp [fR, piecewise, hx]
  refine MemLp.of_bound (hm.aestronglyMeasurable.congr hae.symm) (|u.2.1| + ‖u.2.2‖) ?_
  change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖rightValue u x‖ ≤ |u.2.1| + ‖u.2.2‖
  rw [ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact rightValue_bound u hx

lemma glueValue_measurable (u : IntervalData) : Measurable (GlueValue u) := by
  let fL : ℝ → ℝ := (Icc (-1 : ℝ) 0).piecewise (leftValue u) 0
  let fR : ℝ → ℝ := (Icc (0 : ℝ) 1).piecewise (rightValue u) 0
  have hm_left : Measurable fL :=
    (leftValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  have hm_right : Measurable fR :=
    (rightValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  have heq : GlueValue u = fun x : Interval =>
      if x.1 < 0 then fL x.1 else fR x.1 := by
    ext x
    by_cases hx : x.1 < 0
    · have hmem : x.1 ∈ Icc (-1 : ℝ) 0 := ⟨x.2.1, hx.le⟩
      simp [GlueValue, hx, fL, piecewise, hmem]
    · have hmem : x.1 ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt hx, x.2.2⟩
      simp [GlueValue, hx, fR, piecewise, hmem]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    (hm_left.comp measurable_subtype_coe) (hm_right.comp measurable_subtype_coe)

lemma glueValue_bound (u : IntervalData) (x : Interval) :
    ‖GlueValue u x‖ ≤ 4 * ‖u‖ := by
  have hu11 : |u.1.1| ≤ ‖u‖ := (norm_fst_le u.1).trans (norm_fst_le u)
  have hu12 : ‖u.1.2‖ ≤ ‖u‖ := (norm_snd_le u.1).trans (norm_fst_le u)
  have hu21 : |u.2.1| ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  have hu22 : ‖u.2.2‖ ≤ ‖u‖ := (norm_snd_le u.2).trans (norm_snd_le u)
  rw [Real.norm_eq_abs]
  by_cases hx : x.1 < 0
  · simp only [GlueValue, hx, ↓reduceIte]
    have h := leftValue_bound u ⟨x.2.1, hx.le⟩
    linarith [norm_nonneg u]
  · simp only [GlueValue, hx, ↓reduceIte]
    have h := rightValue_bound u ⟨le_of_not_gt hx, x.2.2⟩
    linarith [norm_nonneg u]

lemma glueValue_memLp (u : IntervalData) : MemLp (GlueValue u) 2 IntervalMeasure :=
  MemLp.of_bound (glueValue_measurable u).aestronglyMeasurable (4 * ‖u‖)
    (ae_of_all _ fun x => glueValue_bound u x)

noncomputable def glueInclusion : Inclusion IntervalMeasure IntervalData where
  toFun u := (glueValue_memLp u).toLp (GlueValue u)
  map_add' u v := by
    ext x
    filter_upwards [(glueValue_memLp (u + v)).coeFn_toLp,
      Lp.coeFn_add ((glueValue_memLp u).toLp (GlueValue u)) ((glueValue_memLp v).toLp (GlueValue v)),
      (glueValue_memLp u).coeFn_toLp, (glueValue_memLp v).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x.1 < 0
    · simp only [GlueValue, hx, ↓reduceIte]
      exact leftValue_add u v x.1 ⟨x.2.1, hx.le⟩
    · simp only [GlueValue, hx, ↓reduceIte]
      exact rightValue_add u v x.1 ⟨le_of_not_gt hx, x.2.2⟩
  map_smul' t u := by
    ext x
    filter_upwards [(glueValue_memLp (t • u)).coeFn_toLp,
      Lp.coeFn_smul t ((glueValue_memLp u).toLp (GlueValue u)),
      (glueValue_memLp u).coeFn_toLp] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hx : x.1 < 0
    · simp only [GlueValue, hx, ↓reduceIte]
      exact leftValue_smul t u x.1 ⟨x.2.1, hx.le⟩
    · simp only [GlueValue, hx, ↓reduceIte]
      exact rightValue_smul t u x.1 ⟨le_of_not_gt hx, x.2.2⟩

lemma glueInclusion_ae (u : IntervalData) :
    (glueInclusion u : Interval → ℝ) =ᵐ[IntervalMeasure] GlueValue u :=
  (glueValue_memLp u).coeFn_toLp

lemma glueInclusion_continuous : Continuous glueInclusion := by
  have hbound : ∀ u : IntervalData, ‖glueInclusion u‖ ≤ 8 * ‖u‖ := by
    intro u
    have hsq : ‖glueInclusion u‖ ^ 2 ≤ (8 * ‖u‖) ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      have h_le : ∫ x, (glueInclusion u x) ^ 2 ∂IntervalMeasure ≤
          ∫ _ : Interval, (4 * ‖u‖) ^ 2 ∂IntervalMeasure := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · have hint_sq : Integrable (fun x : Interval => ‖glueInclusion u x‖ ^ (2 : ℝ)) IntervalMeasure := by
            simpa using (Lp.memLp (glueInclusion u)).integrable_sq
          refine hint_sq.congr (ae_of_all _ fun x => ?_)
          simp [Real.norm_eq_abs]
        · filter_upwards [glueInclusion_ae u] with x hx
          rw [hx]
          have hb := glueValue_bound u x
          rw [Real.norm_eq_abs] at hb
          nlinarith [sq_abs (GlueValue u x), abs_nonneg (GlueValue u x), norm_nonneg u]
      refine h_le.trans ?_
      simp only [integral_const, Measure.real, intervalMeasure_univ, ENNReal.toReal_ofNat,
        smul_eq_mul]
      nlinarith [sq_nonneg ‖u‖]
    nlinarith [norm_nonneg (glueInclusion u), norm_nonneg u]
  exact AddMonoidHomClass.continuous_of_bound glueInclusion 8 hbound

lemma intervalMeasure_pos_of_nonempty_open {U : Set Interval} (hUo : IsOpen U) (hUne : U.Nonempty) :
    0 < IntervalMeasure U := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  let a : ℝ := max (-1) (x₀.1 - r / 2)
  let b : ℝ := min 1 (x₀.1 + r / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [x₀.2.1, x₀.2.2, hr]
  have hsub : Ioo a b ⊆ Subtype.val '' U := by
    intro y hy
    have hyI : y ∈ Icc (-1 : ℝ) 1 := ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
    refine ⟨⟨y, hyI⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : x₀.1 - r / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have h2 : y < x₀.1 + r / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    constructor <;> linarith
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  have hpos : 0 < volume (Ioo a b) := by simp [Real.volume_Ioo, hab]
  refine hpos.trans_le ((measure_mono hsub).trans ?_)
  rw [IntervalMeasure, hm.comap_apply]

lemma glueInclusion_injective : Function.Injective glueInclusion := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hae : GlueValue u =ᵐ[IntervalMeasure] 0 := by
    filter_upwards [glueInclusion_ae u, Lp.coeFn_zero ℝ 2 IntervalMeasure] with x hx1 hx2
    rw [← hx1, hu, hx2]
  have h_left_zero : ∀ x ∈ Icc (-1 : ℝ) 0, leftValue u x = 0 := by
    intro x hx
    by_contra hne
    have hcont : ContinuousWithinAt (leftValue u) (Icc (-1 : ℝ) 0) x :=
      (leftValue_continuousOn u) x hx
    obtain ⟨r, hr, hr_ball⟩ := Metric.continuousWithinAt_iff.mp hcont |leftValue u x| (abs_pos.mpr hne)
    let U : Set Interval := {y : Interval | y.1 < 0 ∧ dist y.1 x < r}
    have hUo : IsOpen U :=
      (isOpen_lt continuous_subtype_val continuous_const).inter
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    have hUne : U.Nonempty := by
      by_cases hx0 : x = 0
      · have hmax_neg : max (-1 / 2 : ℝ) (-r / 2) < 0 := max_lt (by norm_num) (by linarith)
        have hy_mem : max (-1 / 2 : ℝ) (-r / 2) ∈ Icc (-1 : ℝ) 1 :=
          ⟨le_trans (by norm_num) (le_max_left _ _), hmax_neg.le.trans (by norm_num)⟩
        refine ⟨⟨max (-1 / 2 : ℝ) (-r / 2), hy_mem⟩, ?_⟩
        simp only [U, mem_setOf_eq, hx0, dist_zero_right]
        refine ⟨hmax_neg, ?_⟩
        rw [Real.norm_eq_abs, abs_of_nonpos hmax_neg.le]
        linarith [le_max_right (-1 / 2 : ℝ) (-r / 2)]
      · have hx_lt : x < 0 := lt_of_le_of_ne hx.2 hx0
        refine ⟨⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩⟩, ?_⟩
        simp [U, hx_lt, hr]
    have hpos : 0 < IntervalMeasure U := intervalMeasure_pos_of_nonempty_open hUo hUne
    have h_ae_U : ∀ᵐ y ∂IntervalMeasure.restrict U, GlueValue u y = 0 := ae_restrict_of_ae hae
    have h_all_ne : ∀ y ∈ U, GlueValue u y ≠ 0 := by
      intro y hy
      simp only [U, mem_setOf_eq] at hy
      simp only [GlueValue, hy.1, ↓reduceIte]
      have hy_mem : y.1 ∈ Icc (-1 : ℝ) 0 := ⟨y.2.1, hy.1.le⟩
      have hdist := hr_ball hy_mem hy.2
      rw [Real.dist_eq] at hdist
      intro heq
      rw [heq, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict U, False := by
      filter_upwards [h_ae_U, ae_restrict_mem hUo.measurableSet] with y hy1 hy2
      exact h_all_ne y hy2 hy1
    rw [ae_iff] at h_bad
    simp [Measure.restrict_apply_univ] at h_bad
    exact hpos.ne' h_bad
  have h_right_zero : ∀ x ∈ Icc (0 : ℝ) 1, rightValue u x = 0 := by
    intro x hx
    by_contra hne
    have hcont : ContinuousWithinAt (rightValue u) (Icc (0 : ℝ) 1) x :=
      (rightValue_continuousOn u) x hx
    obtain ⟨r, hr, hr_ball⟩ := Metric.continuousWithinAt_iff.mp hcont |rightValue u x| (abs_pos.mpr hne)
    let U : Set Interval := {y : Interval | 0 < y.1 ∧ dist y.1 x < r}
    have hUo : IsOpen U :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    have hUne : U.Nonempty := by
      by_cases hx0 : x = 0
      · have hmin_pos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
        have hy_mem : min (1 / 2 : ℝ) (r / 2) ∈ Icc (-1 : ℝ) 1 :=
          ⟨hmin_pos.le.trans' (by norm_num), (min_le_left _ _).trans (by norm_num)⟩
        refine ⟨⟨min (1 / 2 : ℝ) (r / 2), hy_mem⟩, ?_⟩
        simp only [U, mem_setOf_eq, hx0, dist_zero_right]
        refine ⟨hmin_pos, ?_⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hmin_pos.le]
        linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
      · have hx_gt : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        refine ⟨⟨x, ⟨hx.1.trans' (by norm_num), hx.2⟩⟩, ?_⟩
        simp [U, hx_gt, hr]
    have hpos : 0 < IntervalMeasure U := intervalMeasure_pos_of_nonempty_open hUo hUne
    have h_ae_U : ∀ᵐ y ∂IntervalMeasure.restrict U, GlueValue u y = 0 := ae_restrict_of_ae hae
    have h_all_ne : ∀ y ∈ U, GlueValue u y ≠ 0 := by
      intro y hy
      simp only [U, mem_setOf_eq] at hy
      have hnot : ¬ y.1 < 0 := not_lt.mpr hy.1.le
      simp only [GlueValue, hnot, ↓reduceIte]
      have hy_mem : y.1 ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, y.2.2⟩
      have hdist := hr_ball hy_mem hy.2
      rw [Real.dist_eq] at hdist
      intro heq
      rw [heq, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict U, False := by
      filter_upwards [h_ae_U, ae_restrict_mem hUo.measurableSet] with y hy1 hy2
      exact h_all_ne y hy2 hy1
    rw [ae_iff] at h_bad
    simp [Measure.restrict_apply_univ] at h_bad
    exact hpos.ne' h_bad
  have hu11 : u.1.1 = 0 := by
    have := h_left_zero (-1) (by norm_num)
    simpa [leftValue] using this
  have hu21 : u.2.1 = 0 := by
    have := h_right_zero 0 (by norm_num)
    simpa [rightValue] using this
  have hu12 : u.1.2 = 0 := by
    ext x
    have h_deriv : ∀ᵐ x ∂volume, x ∈ uIcc (-1 : ℝ) 0 → HasDerivAt (leftValue u) (u.1.2 x) x :=
      (left_intervalIntegrable u.1.2).ae_hasDerivAt_integral.mono fun x hx hxmem =>
        (hx hxmem (-1) (by simp [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)])).const_add u.1.1
    have h_zero_deriv : ∀ x ∈ Ioo (-1 : ℝ) 0, HasDerivAt (leftValue u) 0 x := by
      intro x hx
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact h_left_zero y ⟨hy.1.le, hy.2.le⟩
    have hae_vol : ∀ᵐ x ∂volume, x ∈ Ioo (-1 : ℝ) 0 → u.1.2 x = 0 := by
      filter_upwards [h_deriv] with x hx hmem
      have h1 := hx (uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0) ▸ ⟨hmem.1.le, hmem.2.le⟩)
      have h2 := h_zero_deriv x hmem
      exact h1.unique h2
    have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 0), u.1.2 x = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr hae_vol
    have hcongr : volume.restrict (Ioo (-1 : ℝ) 0) = LeftMeasure :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    filter_upwards [hcongr ▸ hae_Ioo, Lp.coeFn_zero ℝ 2 LeftMeasure] with x h1 h2
    rw [h1, h2]; rfl
  have hu22 : u.2.2 = 0 := by
    ext x
    have h_deriv : ∀ᵐ x ∂volume, x ∈ uIcc (0 : ℝ) 1 → HasDerivAt (rightValue u) (u.2.2 x) x :=
      (right_intervalIntegrable u.2.2).ae_hasDerivAt_integral.mono fun x hx hxmem =>
        (hx hxmem 0 (by simp [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).const_add u.2.1
    have h_zero_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (rightValue u) 0 x := by
      intro x hx
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact h_right_zero y ⟨hy.1.le, hy.2.le⟩
    have hae_vol : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → u.2.2 x = 0 := by
      filter_upwards [h_deriv] with x hx hmem
      have h1 := hx (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ⟨hmem.1.le, hmem.2.le⟩)
      have h2 := h_zero_deriv x hmem
      exact h1.unique h2
    have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), u.2.2 x = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).mpr hae_vol
    have hcongr : volume.restrict (Ioo (0 : ℝ) 1) = RightMeasure :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    filter_upwards [hcongr ▸ hae_Ioo, Lp.coeFn_zero ℝ 2 RightMeasure] with x h1 h2
    rw [h1, h2]; rfl
  ext <;> simp [hu11, hu12, hu21, hu22]

lemma left_integrable_mul_self (u v : IntervalData) :
    IntervalIntegrable (fun x => leftValue u x * leftValue v x + u.1.2 x * v.1.2 x) volume (-1) 0 := by
  have h1 : IntervalIntegrable (fun x => leftValue u x * leftValue v x) volume (-1) 0 :=
    ((leftValue_continuousOn u).mul (leftValue_continuousOn v)).intervalIntegrable_of_Icc
      (by norm_num)
  have h2 : IntervalIntegrable (fun x => u.1.2 x * v.1.2 x) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (Lp.memLp u.1.2).integrable_mul (Lp.memLp v.1.2)
  exact h1.add h2

lemma right_integrable_mul_self (u v : IntervalData) :
    IntervalIntegrable (fun x => rightValue u x * rightValue v x + u.2.2 x * v.2.2 x) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x => rightValue u x * rightValue v x) volume 0 1 :=
    ((rightValue_continuousOn u).mul (rightValue_continuousOn v)).intervalIntegrable_of_Icc
      (by norm_num)
  have h2 : IntervalIntegrable (fun x => u.2.2 x * v.2.2 x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (Lp.memLp u.2.2).integrable_mul (Lp.memLp v.2.2)
  exact h1.add h2

lemma left_integral_mul_eq_inner (g h : L2 LeftMeasure) :
    ∫ x in (-1 : ℝ)..0, g x * h x = @inner ℝ (L2 LeftMeasure) _ g h := by
  rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc,
    L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

lemma right_integral_mul_eq_inner (g h : L2 RightMeasure) :
    ∫ x in (0 : ℝ)..1, g x * h x = @inner ℝ (L2 RightMeasure) _ g h := by
  rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc,
    L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

noncomputable def intervalBilinear : Bilinear IntervalData := by
  refine LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => IntervalForm u v
          map_add' := fun v w => by
            simp only [IntervalForm]
            have hL1 : IntervalIntegrable (fun x => leftValue u x * leftValue v x + u.1.2 x * v.1.2 x) volume (-1) 0 :=
              left_integrable_mul_self u v
            have hL2 : IntervalIntegrable (fun x => leftValue u x * leftValue w x + u.1.2 x * w.1.2 x) volume (-1) 0 :=
              left_integrable_mul_self u w
            have hR1 : IntervalIntegrable (fun x => rightValue u x * rightValue v x + u.2.2 x * v.2.2 x) volume 0 1 :=
              right_integrable_mul_self u v
            have hR2 : IntervalIntegrable (fun x => rightValue u x * rightValue w x + u.2.2 x * w.2.2 x) volume 0 1 :=
              right_integrable_mul_self u w
            have hL_congr : ∫ x in (-1 : ℝ)..0, (leftValue u x * leftValue (v + w) x + u.1.2 x * (v + w).1.2 x) =
                ∫ x in (-1 : ℝ)..0, ((leftValue u x * leftValue v x + u.1.2 x * v.1.2 x) +
                  (leftValue u x * leftValue w x + u.1.2 x * w.1.2 x)) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_add v.1.2 w.1.2) (-1) 0 (by norm_num) (by norm_num)] with
                x hx hxmem
              rw [uIoc_of_le (by norm_num)] at hxmem
              have hxI : x ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hxmem
              have hxmem' : x ∈ uIoc (-1 : ℝ) 0 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
              simp only [Prod.fst_add, Prod.snd_add] at hx ⊢
              rw [leftValue_add v w x hxI, hx hxmem', Pi.add_apply]
              ring
            have hR_congr : ∫ x in (0 : ℝ)..1, (rightValue u x * rightValue (v + w) x + u.2.2 x * (v + w).2.2 x) =
                ∫ x in (0 : ℝ)..1, ((rightValue u x * rightValue v x + u.2.2 x * v.2.2 x) +
                  (rightValue u x * rightValue w x + u.2.2 x * w.2.2 x)) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_add v.2.2 w.2.2) 0 1 (by norm_num) (by norm_num)] with
                x hx hxmem
              rw [uIoc_of_le (by norm_num)] at hxmem
              have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxmem
              have hxmem' : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
              simp only [Prod.fst_add, Prod.snd_add] at hx ⊢
              rw [rightValue_add v w x hxI, hx hxmem', Pi.add_apply]
              ring
            rw [hL_congr, hR_congr, intervalIntegral.integral_add hL1 hL2,
              intervalIntegral.integral_add hR1 hR2]
            ring
          map_smul' := fun t v => by
            simp only [IntervalForm, RingHom.id_apply, smul_eq_mul]
            have hL_congr : ∫ x in (-1 : ℝ)..0, (leftValue u x * leftValue (t • v) x + u.1.2 x * (t • v).1.2 x) =
                ∫ x in (-1 : ℝ)..0, t * (leftValue u x * leftValue v x + u.1.2 x * v.1.2 x) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_smul t v.1.2) (-1) 0 (by norm_num) (by norm_num)] with
                x hx hxmem
              rw [uIoc_of_le (by norm_num)] at hxmem
              have hxI : x ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hxmem
              have hxmem' : x ∈ uIoc (-1 : ℝ) 0 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
              rw [leftValue_smul t v x hxI, hx hxmem', Pi.smul_apply, smul_eq_mul]
              ring
            have hR_congr : ∫ x in (0 : ℝ)..1, (rightValue u x * rightValue (t • v) x + u.2.2 x * (t • v).2.2 x) =
                ∫ x in (0 : ℝ)..1, t * (rightValue u x * rightValue v x + u.2.2 x * v.2.2 x) := by
              refine intervalIntegral.integral_congr_ae ?_
              filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_smul t v.2.2) 0 1 (by norm_num) (by norm_num)] with
                x hx hxmem
              rw [uIoc_of_le (by norm_num)] at hxmem
              have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxmem
              have hxmem' : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
              rw [rightValue_smul t v x hxI, hx hxmem', Pi.smul_apply, smul_eq_mul]
              ring
            rw [hL_congr, hR_congr, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
            ring }
      map_add' := fun u v => by
        refine LinearMap.ext fun w => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, IntervalForm]
        have hL1 : IntervalIntegrable (fun x => leftValue u x * leftValue w x + u.1.2 x * w.1.2 x) volume (-1) 0 :=
          left_integrable_mul_self u w
        have hL2 : IntervalIntegrable (fun x => leftValue v x * leftValue w x + v.1.2 x * w.1.2 x) volume (-1) 0 :=
          left_integrable_mul_self v w
        have hR1 : IntervalIntegrable (fun x => rightValue u x * rightValue w x + u.2.2 x * w.2.2 x) volume 0 1 :=
          right_integrable_mul_self u w
        have hR2 : IntervalIntegrable (fun x => rightValue v x * rightValue w x + v.2.2 x * w.2.2 x) volume 0 1 :=
          right_integrable_mul_self v w
        have hL_congr : ∫ x in (-1 : ℝ)..0, (leftValue (u + v) x * leftValue w x + (u + v).1.2 x * w.1.2 x) =
            ∫ x in (-1 : ℝ)..0, ((leftValue u x * leftValue w x + u.1.2 x * w.1.2 x) +
              (leftValue v x * leftValue w x + v.1.2 x * w.1.2 x)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_add u.1.2 v.1.2) (-1) 0 (by norm_num) (by norm_num)] with
            x hx hxmem
          rw [uIoc_of_le (by norm_num)] at hxmem
          have hxI : x ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hxmem
          have hxmem' : x ∈ uIoc (-1 : ℝ) 0 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
          simp only [Prod.fst_add, Prod.snd_add] at hx ⊢
          rw [leftValue_add u v x hxI, hx hxmem', Pi.add_apply]
          ring
        have hR_congr : ∫ x in (0 : ℝ)..1, (rightValue (u + v) x * rightValue w x + (u + v).2.2 x * w.2.2 x) =
            ∫ x in (0 : ℝ)..1, ((rightValue u x * rightValue w x + u.2.2 x * w.2.2 x) +
              (rightValue v x * rightValue w x + v.2.2 x * w.2.2 x)) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_add u.2.2 v.2.2) 0 1 (by norm_num) (by norm_num)] with
            x hx hxmem
          rw [uIoc_of_le (by norm_num)] at hxmem
          have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxmem
          have hxmem' : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
          simp only [Prod.fst_add, Prod.snd_add] at hx ⊢
          rw [rightValue_add u v x hxI, hx hxmem', Pi.add_apply]
          ring
        rw [hL_congr, hR_congr, intervalIntegral.integral_add hL1 hL2,
          intervalIntegral.integral_add hR1 hR2]
        ring
      map_smul' := fun t u => by
        refine LinearMap.ext fun w => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, IntervalForm]
        have hL_congr : ∫ x in (-1 : ℝ)..0, (leftValue (t • u) x * leftValue w x + (t • u).1.2 x * w.1.2 x) =
            ∫ x in (-1 : ℝ)..0, t * (leftValue u x * leftValue w x + u.1.2 x * w.1.2 x) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_smul t u.1.2) (-1) 0 (by norm_num) (by norm_num)] with
            x hx hxmem
          rw [uIoc_of_le (by norm_num)] at hxmem
          have hxI : x ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hxmem
          have hxmem' : x ∈ uIoc (-1 : ℝ) 0 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
          rw [leftValue_smul t u x hxI, hx hxmem', Pi.smul_apply, smul_eq_mul]
          ring
        have hR_congr : ∫ x in (0 : ℝ)..1, (rightValue (t • u) x * rightValue w x + (t • u).2.2 x * w.2.2 x) =
            ∫ x in (0 : ℝ)..1, t * (rightValue u x * rightValue w x + u.2.2 x * w.2.2 x) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_smul t u.2.2) 0 1 (by norm_num) (by norm_num)] with
            x hx hxmem
          rw [uIoc_of_le (by norm_num)] at hxmem
          have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxmem
          have hxmem' : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
          rw [rightValue_smul t u x hxI, hx hxmem', Pi.smul_apply, smul_eq_mul]
          ring
        rw [hL_congr, hR_congr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        ring }
    10 ?_
  intro u v
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, IntervalForm]
  have hu11 : |u.1.1| ≤ ‖u‖ := (norm_fst_le u.1).trans (norm_fst_le u)
  have hu12 : ‖u.1.2‖ ≤ ‖u‖ := (norm_snd_le u.1).trans (norm_fst_le u)
  have hu21 : |u.2.1| ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
  have hu22 : ‖u.2.2‖ ≤ ‖u‖ := (norm_snd_le u.2).trans (norm_snd_le u)
  have hv11 : |v.1.1| ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hv12 : ‖v.1.2‖ ≤ ‖v‖ := (norm_snd_le v.1).trans (norm_fst_le v)
  have hv21 : |v.2.1| ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hv22 : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hL_val : |∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x| ≤ 4 * ‖u‖ * ‖v‖ := by
    have hint : IntervalIntegrable (fun x => leftValue u x * leftValue v x) volume (-1) 0 :=
      ((leftValue_continuousOn u).mul (leftValue_continuousOn v)).intervalIntegrable_of_Icc (by norm_num)
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc ∫ x in (-1 : ℝ)..0, |leftValue u x * leftValue v x|
        ≤ ∫ _ in (-1 : ℝ)..0, (4 * ‖u‖ * ‖v‖) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint.abs intervalIntegrable_const fun x hx => ?_
          rw [abs_mul]
          have hux := leftValue_bound u hx
          have hvx := leftValue_bound v hx
          have h1 : |leftValue u x| ≤ 2 * ‖u‖ := by linarith
          have h2 : |leftValue v x| ≤ 2 * ‖v‖ := by linarith
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = 4 * ‖u‖ * ‖v‖ := by simp
  have hR_val : |∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x| ≤ 4 * ‖u‖ * ‖v‖ := by
    have hint : IntervalIntegrable (fun x => rightValue u x * rightValue v x) volume 0 1 :=
      ((rightValue_continuousOn u).mul (rightValue_continuousOn v)).intervalIntegrable_of_Icc (by norm_num)
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    calc ∫ x in (0 : ℝ)..1, |rightValue u x * rightValue v x|
        ≤ ∫ _ in (0 : ℝ)..1, (4 * ‖u‖ * ‖v‖) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint.abs intervalIntegrable_const fun x hx => ?_
          rw [abs_mul]
          have hux := rightValue_bound u hx
          have hvx := rightValue_bound v hx
          have h1 : |rightValue u x| ≤ 2 * ‖u‖ := by linarith
          have h2 : |rightValue v x| ≤ 2 * ‖v‖ := by linarith
          exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = 4 * ‖u‖ * ‖v‖ := by simp
  have hL_der : |∫ x in (-1 : ℝ)..0, u.1.2 x * v.1.2 x| ≤ ‖u‖ * ‖v‖ := by
    rw [left_integral_mul_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu12 hv12 (norm_nonneg _) (norm_nonneg _))
  have hR_der : |∫ x in (0 : ℝ)..1, u.2.2 x * v.2.2 x| ≤ ‖u‖ * ‖v‖ := by
    rw [right_integral_mul_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu22 hv22 (norm_nonneg _) (norm_nonneg _))
  have hL_add : ∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x + u.1.2 x * v.1.2 x =
      (∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x) + (∫ x in (-1 : ℝ)..0, u.1.2 x * v.1.2 x) :=
    intervalIntegral.integral_add
      (((leftValue_continuousOn u).mul (leftValue_continuousOn v)).intervalIntegrable_of_Icc (by norm_num))
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
          exact (Lp.memLp u.1.2).integrable_mul (Lp.memLp v.1.2))
  have hR_add : ∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x + u.2.2 x * v.2.2 x =
      (∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x) + (∫ x in (0 : ℝ)..1, u.2.2 x * v.2.2 x) :=
    intervalIntegral.integral_add
      (((rightValue_continuousOn u).mul (rightValue_continuousOn v)).intervalIntegrable_of_Icc (by norm_num))
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
          exact (Lp.memLp u.2.2).integrable_mul (Lp.memLp v.2.2))
  rw [hL_add, hR_add]
  have htri := abs_add_le
    ((∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x) + (∫ x in (-1 : ℝ)..0, u.1.2 x * v.1.2 x))
    ((∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x) + (∫ x in (0 : ℝ)..1, u.2.2 x * v.2.2 x))
  have htriL := abs_add_le (∫ x in (-1 : ℝ)..0, leftValue u x * leftValue v x) (∫ x in (-1 : ℝ)..0, u.1.2 x * v.1.2 x)
  have htriR := abs_add_le (∫ x in (0 : ℝ)..1, rightValue u x * rightValue v x) (∫ x in (0 : ℝ)..1, u.2.2 x * v.2.2 x)
  linarith

lemma left_energy_ge (u : IntervalData) :
    (u.1.1 ^ 2 ≤ 2 * ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2) ∧
    (‖u.1.2‖ ^ 2 ≤ ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2) := by
  have hint1 : IntervalIntegrable (fun x => leftValue u x ^ 2) volume (-1) 0 :=
    ((leftValue_continuousOn u).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable (fun x => u.1.2 x ^ 2) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h := (Lp.memLp u.1.2).integrable_sq
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have hsplit : ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2 =
      (∫ x in (-1 : ℝ)..0, leftValue u x ^ 2) + (∫ x in (-1 : ℝ)..0, u.1.2 x ^ 2) :=
    intervalIntegral.integral_add hint1 hint2
  have hnorm : ∫ x in (-1 : ℝ)..0, u.1.2 x ^ 2 = ‖u.1.2‖ ^ 2 := by
    have := left_integral_mul_eq_inner u.1.2 u.1.2
    rw [real_inner_self_eq_norm_sq] at this
    simpa [sq] using this
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hu11 : u.1.1 ^ 2 ≤ 2 * ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2 := by
    have hpt : ∀ x ∈ Icc (-1 : ℝ) 0, u.1.1 ^ 2 ≤ 2 * leftValue u x ^ 2 + 2 * ‖u.1.2‖ ^ 2 := by
      intro x hx
      have hsub : |u.1.1| ≤ |leftValue u x| + ‖u.1.2‖ := by
        have heq : u.1.1 = leftValue u x - ∫ z in (-1 : ℝ)..x, u.1.2 z := by
          simp [leftValue]
        have hle : |∫ z in (-1 : ℝ)..x, u.1.2 z| ≤ ‖u.1.2‖ := by
          refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
          refine (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
            (ae_of_all _ fun _ => abs_nonneg _) (left_intervalIntegrable u.1.2).abs).trans ?_
          exact left_integral_abs_le u.1.2
        calc |u.1.1| = |leftValue u x - ∫ z in (-1 : ℝ)..x, u.1.2 z| := by rw [heq]
          _ ≤ |leftValue u x| + |∫ z in (-1 : ℝ)..x, u.1.2 z| := abs_sub _ _
          _ ≤ |leftValue u x| + ‖u.1.2‖ := add_le_add_right hle _
      have hsq : u.1.1 ^ 2 ≤ (|leftValue u x| + ‖u.1.2‖) ^ 2 := by
        nlinarith [sq_abs u.1.1, abs_nonneg u.1.1, abs_nonneg (leftValue u x), norm_nonneg u.1.2]
      nlinarith [sq_nonneg (|leftValue u x| - ‖u.1.2‖), sq_abs (leftValue u x)]
    have hint_pt : ∫ _ in (-1 : ℝ)..0, u.1.1 ^ 2 ≤
        ∫ x in (-1 : ℝ)..0, (2 * leftValue u x ^ 2 + 2 * ‖u.1.2‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((hint1.const_mul 2).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (hint1.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at hint_pt
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul] at hint_pt
    linarith
  exact ⟨hu11, by linarith⟩

lemma right_energy_ge (u : IntervalData) :
    (u.2.1 ^ 2 ≤ 2 * ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2) ∧
    (‖u.2.2‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2) := by
  have hint1 : IntervalIntegrable (fun x => rightValue u x ^ 2) volume 0 1 :=
    ((rightValue_continuousOn u).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable (fun x => u.2.2 x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h := (Lp.memLp u.2.2).integrable_sq
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have hsplit : ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2 =
      (∫ x in (0 : ℝ)..1, rightValue u x ^ 2) + (∫ x in (0 : ℝ)..1, u.2.2 x ^ 2) :=
    intervalIntegral.integral_add hint1 hint2
  have hnorm : ∫ x in (0 : ℝ)..1, u.2.2 x ^ 2 = ‖u.2.2‖ ^ 2 := by
    have := right_integral_mul_eq_inner u.2.2 u.2.2
    rw [real_inner_self_eq_norm_sq] at this
    simpa [sq] using this
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hu21 : u.2.1 ^ 2 ≤ 2 * ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2 := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, u.2.1 ^ 2 ≤ 2 * rightValue u x ^ 2 + 2 * ‖u.2.2‖ ^ 2 := by
      intro x hx
      have hsub : |u.2.1| ≤ |rightValue u x| + ‖u.2.2‖ := by
        have heq : u.2.1 = rightValue u x - ∫ z in (0 : ℝ)..x, u.2.2 z := by
          simp [rightValue]
        have hle : |∫ z in (0 : ℝ)..x, u.2.2 z| ≤ ‖u.2.2‖ := by
          refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
          refine (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
            (ae_of_all _ fun _ => abs_nonneg _) (right_intervalIntegrable u.2.2).abs).trans ?_
          exact right_integral_abs_le u.2.2
        calc |u.2.1| = |rightValue u x - ∫ z in (0 : ℝ)..x, u.2.2 z| := by rw [heq]
          _ ≤ |rightValue u x| + |∫ z in (0 : ℝ)..x, u.2.2 z| := abs_sub _ _
          _ ≤ |rightValue u x| + ‖u.2.2‖ := add_le_add_right hle _
      have hsq : u.2.1 ^ 2 ≤ (|rightValue u x| + ‖u.2.2‖) ^ 2 := by
        nlinarith [sq_abs u.2.1, abs_nonneg u.2.1, abs_nonneg (rightValue u x), norm_nonneg u.2.2]
      nlinarith [sq_nonneg (|rightValue u x| - ‖u.2.2‖), sq_abs (rightValue u x)]
    have hint_pt : ∫ _ in (0 : ℝ)..1, u.2.1 ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (2 * rightValue u x ^ 2 + 2 * ‖u.2.2‖ ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((hint1.const_mul 2).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (hint1.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at hint_pt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_pt
    linarith
  exact ⟨hu21, by linarith⟩

lemma intervalBilinear_coercive : Coercive intervalBilinear := by
  refine ⟨1 / 4, by norm_num, fun u => ?_⟩
  have hL := left_energy_ge u
  have hR := right_energy_ge u
  have hLnn : 0 ≤ ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x _ => by positivity
  have hRnn : 0 ≤ ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x _ => by positivity
  have h1 : ‖u.1‖ ^ 2 ≤ 2 * ∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases max_cases |u.1.1| ‖u.1.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax, sq_abs]; exact hL.1
    · rw [hmax]; linarith [hL.2]
  have h2 : ‖u.2‖ ^ 2 ≤ 2 * ∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    rcases max_cases |u.2.1| ‖u.2.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax, sq_abs]; exact hR.1
    · rw [hmax]; linarith [hR.2]
  have hnorm : ‖u‖ ^ 2 ≤ 2 * IntervalForm u u := by
    have hform : IntervalForm u u =
        (∫ x in (-1 : ℝ)..0, leftValue u x ^ 2 + u.1.2 x ^ 2) +
        (∫ x in (0 : ℝ)..1, rightValue u x ^ 2 + u.2.2 x ^ 2) := by
      simp only [IntervalForm, sq]
    rw [hform, Prod.norm_def]
    rcases max_cases ‖u.1‖ ‖u.2‖ with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]; linarith
    · rw [hmax]; linarith
  change (1 / 4 : ℝ) * ‖u‖ ^ 2 ≤ IntervalForm u u
  linarith [sq_nonneg ‖u‖]

lemma stampacchia_interval {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a₀ b₀) (c : ℝ) :
    let F : ℝ → ℝ := fun x => c + ∫ z in a₀..x, g z
    ∀ x ∈ Icc a₀ b₀,
      max (F x) 0 = max c 0 + ∫ z in a₀..x, (if 0 < F z then g z else 0) := by
  intro F x hx
  let G : ℝ → ℝ := fun t => max (F t) 0
  have hF_ac : AbsolutelyContinuousOnInterval F a₀ b₀ := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a₀ b₀ := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
    exact h1.add (hg.absolutelyContinuousOnInterval_intervalIntegral (c := a₀)
      (by simp [uIcc_of_le hab, hab]))
  have hG_ac : AbsolutelyContinuousOnInterval G a₀ b₀ := by
    rw [absolutelyContinuousOnInterval_iff] at hF_ac ⊢
    intro ε hε
    obtain ⟨δ, hδ, hF⟩ := hF_ac ε hε
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    refine (Finset.sum_le_sum fun i _ => ?_).trans_lt (hF E hE hlen)
    simp only [Real.dist_eq, G]
    have h1 : F (E.2 i).1 - F (E.2 i).2 ≤ |F (E.2 i).1 - F (E.2 i).2| := le_abs_self _
    have h2 : F (E.2 i).2 - F (E.2 i).1 ≤ |F (E.2 i).1 - F (E.2 i).2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    rw [abs_le]
    constructor
    · simp only [neg_le_sub_iff_le_add, max_le_iff]
      exact ⟨by linarith [le_max_left (F (E.2 i).1) 0], by linarith [le_max_right (F (E.2 i).1) 0, abs_nonneg (F (E.2 i).1 - F (E.2 i).2)]⟩
    · simp only [sub_le_iff_le_add, max_le_iff]
      exact ⟨by linarith [le_max_left (F (E.2 i).2) 0], by linarith [le_max_right (F (E.2 i).2) 0, abs_nonneg (F (E.2 i).1 - F (E.2 i).2)]⟩
  have hG_ax : AbsolutelyContinuousOnInterval G a₀ x :=
    hG_ac.mono (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  have h_deriv_ae : ∀ᵐ z, z ∈ uIoc a₀ x → deriv G z = if 0 < F z then g z else 0 := by
    have hF_deriv := hg.ae_hasDerivAt_integral
    have hG_diff := hG_ac.ae_differentiableAt
    filter_upwards [hF_deriv, hG_diff] with z hzF hzG hzmem
    have hz_icc : z ∈ uIcc a₀ b₀ := by
      rw [uIcc_of_le hab]
      rw [uIoc_of_le hx.1] at hzmem
      exact ⟨hzmem.1.le, hzmem.2.trans hx.2⟩
    have hFz : HasDerivAt F (g z) z :=
      (hzF hz_icc a₀ (by simp [uIcc_of_le hab, hab])).const_add c
    have hGz : DifferentiableAt ℝ G z := hzG hz_icc
    rcases lt_trichotomy (F z) 0 with hneg | hzero | hpos
    · have hev : G =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hFz.continuousAt.eventually (Iio_mem_nhds hneg)] with t ht
        simp [G, ht.le]
      rw [if_neg hneg.not_gt, hev.deriv_eq, deriv_const]
    · have hmin : IsLocalMin G z :=
        Eventually.of_forall fun t => by simp [G, hzero]
      rw [if_neg (by simp [hzero]), hmin.deriv_eq_zero]
    · have hev : G =ᶠ[𝓝 z] F := by
        filter_upwards [hFz.continuousAt.eventually (Ioi_mem_nhds hpos)] with t ht
        simp [G, ht.le]
      rw [if_pos hpos, hev.deriv_eq, hFz.deriv]
  have hG_eq := hG_ax.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae h_deriv_ae] at hG_eq
  have hGa₀ : G a₀ = max c 0 := by simp [G, F]
  change G x = max c 0 + ∫ z in a₀..x, (if 0 < F z then g z else 0)
  linarith

lemma interval_partsOrthogonal : PartsOrthogonal glueInclusion intervalBilinear := by
  intro u
  let fL : ℝ → ℝ := (Icc (-1 : ℝ) 0).piecewise (leftValue u) 0
  let fR : ℝ → ℝ := (Icc (0 : ℝ) 1).piecewise (rightValue u) 0
  have hfL_meas : Measurable fL :=
    (leftValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  have hfR_meas : Measurable fR :=
    (rightValue_continuousOn u).measurable_piecewise continuousOn_const measurableSet_Icc
  let sLp : Set ℝ := fL ⁻¹' Ioi 0
  let sLn : Set ℝ := fL ⁻¹' Iio 0
  let sRp : Set ℝ := fR ⁻¹' Ioi 0
  let sRn : Set ℝ := fR ⁻¹' Iio 0
  have hsLp : MeasurableSet sLp := hfL_meas measurableSet_Ioi
  have hsLn : MeasurableSet sLn := hfL_meas measurableSet_Iio
  have hsRp : MeasurableSet sRp := hfR_meas measurableSet_Ioi
  have hsRn : MeasurableSet sRn := hfR_meas measurableSet_Iio
  let lp : L2 LeftMeasure := ((Lp.memLp u.1.2).indicator hsLp).toLp (sLp.indicator u.1.2)
  let ln : L2 LeftMeasure := ((Lp.memLp u.1.2).neg.indicator hsLn).toLp (sLn.indicator (-u.1.2))
  let rp : L2 RightMeasure := ((Lp.memLp u.2.2).indicator hsRp).toLp (sRp.indicator u.2.2)
  let rn : L2 RightMeasure := ((Lp.memLp u.2.2).neg.indicator hsRn).toLp (sRn.indicator (-u.2.2))
  let up : IntervalData := ((max u.1.1 0, lp), (max u.2.1 0, rp))
  let un : IntervalData := ((max (-u.1.1) 0, ln), (max (-u.2.1) 0, rn))
  have h_up_left : ∀ x ∈ Icc (-1 : ℝ) 0, leftValue up x = max (leftValue u x) 0 := by
    intro x hx
    have hcongr : ∫ z in (-1 : ℝ)..x, (lp : ℝ → ℝ) z =
        ∫ z in (-1 : ℝ)..x, (if 0 < leftValue u z then u.1.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : (lp : ℝ → ℝ) =ᵐ[LeftMeasure] sLp.indicator u.1.2 := MemLp.coeFn_toLp _
      filter_upwards [ae_uIoc_of_ae_left hae (-1) x (by norm_num) hx] with z hz hzmem
      have hzI : z ∈ Icc (-1 : ℝ) 0 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx)) hzmem
      rw [hz hzmem]
      simp [sLp, fL, piecewise, hzI, indicator, mem_preimage, mem_Ioi]
    change max u.1.1 0 + ∫ z in (-1 : ℝ)..x, (lp : ℝ → ℝ) z = max (leftValue u x) 0
    rw [hcongr]
    exact (stampacchia_interval (by norm_num) (left_intervalIntegrable u.1.2) u.1.1 x hx).symm
  have h_un_left : ∀ x ∈ Icc (-1 : ℝ) 0, leftValue un x = max (-leftValue u x) 0 := by
    intro x hx
    have hcongr : ∫ z in (-1 : ℝ)..x, (ln : ℝ → ℝ) z =
        ∫ z in (-1 : ℝ)..x, (if 0 < -leftValue u z then -u.1.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : (ln : ℝ → ℝ) =ᵐ[LeftMeasure] sLn.indicator (-u.1.2) := MemLp.coeFn_toLp _
      filter_upwards [ae_uIoc_of_ae_left hae (-1) x (by norm_num) hx] with z hz hzmem
      have hzI : z ∈ Icc (-1 : ℝ) 0 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx)) hzmem
      rw [hz hzmem]
      simp only [sLn, fL, piecewise, hzI, ↓reduceIte, indicator, mem_preimage, mem_Iio, Pi.neg_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    have hF_neg : ∀ z, -leftValue u z = -u.1.1 + ∫ w in (-1 : ℝ)..z, (-u.1.2 w) := by
      intro z
      simp only [leftValue, intervalIntegral.integral_neg]
      ring
    have hcongr2 : ∫ z in (-1 : ℝ)..x, (if 0 < -leftValue u z then -u.1.2 z else 0) =
        ∫ z in (-1 : ℝ)..x, (if 0 < -u.1.1 + ∫ w in (-1 : ℝ)..z, -u.1.2 w then -u.1.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z _ => ?_)
      rw [hF_neg z]
    change max (-u.1.1) 0 + ∫ z in (-1 : ℝ)..x, (ln : ℝ → ℝ) z = max (-leftValue u x) 0
    rw [hcongr, hcongr2, hF_neg x]
    exact (stampacchia_interval (a₀ := -1) (b₀ := 0) (by norm_num)
      (left_intervalIntegrable u.1.2).neg (-u.1.1) x hx).symm
  have h_up_right : ∀ x ∈ Icc (0 : ℝ) 1, rightValue up x = max (rightValue u x) 0 := by
    intro x hx
    have hcongr : ∫ z in (0 : ℝ)..x, (rp : ℝ → ℝ) z =
        ∫ z in (0 : ℝ)..x, (if 0 < rightValue u z then u.2.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : (rp : ℝ → ℝ) =ᵐ[RightMeasure] sRp.indicator u.2.2 := MemLp.coeFn_toLp _
      filter_upwards [ae_uIoc_of_ae_right hae 0 x (by norm_num) hx] with z hz hzmem
      have hzI : z ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx)) hzmem
      rw [hz hzmem]
      simp [sRp, fR, piecewise, hzI, indicator, mem_preimage, mem_Ioi]
    change max u.2.1 0 + ∫ z in (0 : ℝ)..x, (rp : ℝ → ℝ) z = max (rightValue u x) 0
    rw [hcongr]
    exact (stampacchia_interval (by norm_num) (right_intervalIntegrable u.2.2) u.2.1 x hx).symm
  have h_un_right : ∀ x ∈ Icc (0 : ℝ) 1, rightValue un x = max (-rightValue u x) 0 := by
    intro x hx
    have hcongr : ∫ z in (0 : ℝ)..x, (rn : ℝ → ℝ) z =
        ∫ z in (0 : ℝ)..x, (if 0 < -rightValue u z then -u.2.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : (rn : ℝ → ℝ) =ᵐ[RightMeasure] sRn.indicator (-u.2.2) := MemLp.coeFn_toLp _
      filter_upwards [ae_uIoc_of_ae_right hae 0 x (by norm_num) hx] with z hz hzmem
      have hzI : z ∈ Icc (0 : ℝ) 1 := (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx)) hzmem
      rw [hz hzmem]
      simp only [sRn, fR, piecewise, hzI, ↓reduceIte, indicator, mem_preimage, mem_Iio, Pi.neg_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    have hF_neg : ∀ z, -rightValue u z = -u.2.1 + ∫ w in (0 : ℝ)..z, (-u.2.2 w) := by
      intro z
      simp only [rightValue, intervalIntegral.integral_neg]
      ring
    have hcongr2 : ∫ z in (0 : ℝ)..x, (if 0 < -rightValue u z then -u.2.2 z else 0) =
        ∫ z in (0 : ℝ)..x, (if 0 < -u.2.1 + ∫ w in (0 : ℝ)..z, -u.2.2 w then -u.2.2 z else 0) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z _ => ?_)
      rw [hF_neg z]
    change max (-u.2.1) 0 + ∫ z in (0 : ℝ)..x, (rn : ℝ → ℝ) z = max (-rightValue u x) 0
    rw [hcongr, hcongr2, hF_neg x]
    exact (stampacchia_interval (a₀ := 0) (b₀ := 1) (by norm_num)
      (right_intervalIntegrable u.2.2).neg (-u.2.1) x hx).symm
  refine ⟨up, un, ?_, ?_, ?_⟩
  · filter_upwards [glueInclusion_ae up, glueInclusion_ae u] with x h1 h2
    rw [h1, h2]
    by_cases hx : x.1 < 0
    · simp only [GlueValue, hx, ↓reduceIte]
      exact h_up_left x.1 ⟨x.2.1, hx.le⟩
    · simp only [GlueValue, hx, ↓reduceIte]
      exact h_up_right x.1 ⟨le_of_not_gt hx, x.2.2⟩
  · filter_upwards [glueInclusion_ae un, glueInclusion_ae u] with x h1 h2
    rw [h1, h2]
    by_cases hx : x.1 < 0
    · simp only [GlueValue, hx, ↓reduceIte]
      exact h_un_left x.1 ⟨x.2.1, hx.le⟩
    · simp only [GlueValue, hx, ↓reduceIte]
      exact h_un_right x.1 ⟨le_of_not_gt hx, x.2.2⟩
  · change IntervalForm up un = 0
    simp only [IntervalForm]
    have hL_zero : ∫ x in (-1 : ℝ)..0, leftValue up x * leftValue un x + lp x * ln x = 0 := by
      trans ∫ _ in (-1 : ℝ)..0, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae ?_
        have hae1 : (lp : ℝ → ℝ) =ᵐ[LeftMeasure] sLp.indicator u.1.2 := MemLp.coeFn_toLp _
        have hae2 : (ln : ℝ → ℝ) =ᵐ[LeftMeasure] sLn.indicator (-u.1.2) := MemLp.coeFn_toLp _
        filter_upwards [ae_uIoc_of_ae_left hae1 (-1) 0 (by norm_num) (by norm_num),
          ae_uIoc_of_ae_left hae2 (-1) 0 (by norm_num) (by norm_num)] with x hx1 hx2 hxmem
        rw [uIoc_of_le (by norm_num)] at hxmem
        have hxI : x ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hxmem
        have hxmem' : x ∈ uIoc (-1 : ℝ) 0 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
        rw [h_up_left x hxI, h_un_left x hxI, hx1 hxmem', hx2 hxmem']
        have hval0 : max (leftValue u x) 0 * max (-leftValue u x) 0 = 0 := by
          rcases le_total (leftValue u x) 0 with h | h
          · simp [max_eq_right h]
          · simp [max_eq_right (neg_nonpos.mpr h)]
        have hder0 : sLp.indicator u.1.2 x * sLn.indicator (-↑↑u.1.2) x = 0 := by
          by_cases h1 : x ∈ sLp
          · have h2 : x ∉ sLn := by
              simp only [sLp, sLn, mem_preimage, mem_Ioi, mem_Iio] at h1 ⊢
              linarith
            simp [h1, h2]
          · simp [h1]
        rw [hval0, hder0, add_zero]
      · exact intervalIntegral.integral_zero
    have hR_zero : ∫ x in (0 : ℝ)..1, rightValue up x * rightValue un x + rp x * rn x = 0 := by
      trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
      · refine intervalIntegral.integral_congr_ae ?_
        have hae1 : (rp : ℝ → ℝ) =ᵐ[RightMeasure] sRp.indicator u.2.2 := MemLp.coeFn_toLp _
        have hae2 : (rn : ℝ → ℝ) =ᵐ[RightMeasure] sRn.indicator (-u.2.2) := MemLp.coeFn_toLp _
        filter_upwards [ae_uIoc_of_ae_right hae1 0 1 (by norm_num) (by norm_num),
          ae_uIoc_of_ae_right hae2 0 1 (by norm_num) (by norm_num)] with x hx1 hx2 hxmem
        rw [uIoc_of_le (by norm_num)] at hxmem
        have hxI : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxmem
        have hxmem' : x ∈ uIoc (0 : ℝ) 1 := by rw [uIoc_of_le (by norm_num)]; exact hxmem
        rw [h_up_right x hxI, h_un_right x hxI, hx1 hxmem', hx2 hxmem']
        have hval0 : max (rightValue u x) 0 * max (-rightValue u x) 0 = 0 := by
          rcases le_total (rightValue u x) 0 with h | h
          · simp [max_eq_right h]
          · simp [max_eq_right (neg_nonpos.mpr h)]
        have hder0 : sRp.indicator u.2.2 x * sRn.indicator (-↑↑u.2.2) x = 0 := by
          by_cases h1 : x ∈ sRp
          · have h2 : x ∉ sRn := by
              simp only [sRp, sRn, mem_preimage, mem_Ioi, mem_Iio] at h1 ⊢
              linarith
            simp [h1, h2]
          · simp [h1]
        rw [hval0, hder0, add_zero]
      · exact intervalIntegral.integral_zero
    rw [hL_zero, hR_zero, add_zero]

lemma interval_uniformCore : UniformCore glueInclusion := by
  intro f hf _ ε hε
  let f_ext : ℝ → ℝ := fun x => if hx : x ∈ Icc (-1 : ℝ) 1 then f ⟨x, hx⟩ else 0
  have hf_contOn : ContinuousOn f_ext (Icc (-1 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    convert hf
    ext ⟨x, hx⟩
    change f_ext x = f ⟨x, hx⟩
    exact dif_pos hx
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f_ext hf_contOn ε hε
  let p'_eval : ℝ → ℝ := fun x => p.derivative.eval x
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
  have hp_memL : MemLp p'_eval 2 LeftMeasure := by
    refine MemLp.of_bound p.derivative.continuous.aestronglyMeasurable M ?_
    change ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 0), ‖p'_eval x‖ ≤ M
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx => hM x (Icc_subset_Icc_right (by norm_num) hx)
  have hp_memR : MemLp p'_eval 2 RightMeasure := by
    refine MemLp.of_bound p.derivative.continuous.aestronglyMeasurable M ?_
    change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), ‖p'_eval x‖ ≤ M
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun x hx => hM x (Icc_subset_Icc_left (by norm_num) hx)
  let u : IntervalData := ((p.eval (-1), hp_memL.toLp p'_eval), (p.eval 0, hp_memR.toLp p'_eval))
  let g : Interval → ℝ := fun x => p.eval x.1
  have hg_cont : Continuous g := p.continuous.comp continuous_subtype_val
  have hg_supp : HasCompactSupport g := HasCompactSupport.of_compactSpace g
  have h_left : ∀ x ∈ Icc (-1 : ℝ) 0, leftValue u x = p.eval x := by
    intro x hx
    have hcongr : ∫ z in (-1 : ℝ)..x, (hp_memL.toLp p'_eval : ℝ → ℝ) z =
        ∫ z in (-1 : ℝ)..x, p.derivative.eval z :=
      intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_left hp_memL.coeFn_toLp (-1) x (by norm_num) hx)
    change p.eval (-1) + ∫ z in (-1 : ℝ)..x, (hp_memL.toLp p'_eval : ℝ → ℝ) z = p.eval x
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => p.hasDerivAt z) (p.derivative.continuous.intervalIntegrable (-1) x)]
    ring
  have h_right : ∀ x ∈ Icc (0 : ℝ) 1, rightValue u x = p.eval x := by
    intro x hx
    have hcongr : ∫ z in (0 : ℝ)..x, (hp_memR.toLp p'_eval : ℝ → ℝ) z =
        ∫ z in (0 : ℝ)..x, p.derivative.eval z :=
      intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_right hp_memR.coeFn_toLp 0 x (by norm_num) hx)
    change p.eval 0 + ∫ z in (0 : ℝ)..x, (hp_memR.toLp p'_eval : ℝ → ℝ) z = p.eval x
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => p.hasDerivAt z) (p.derivative.continuous.intervalIntegrable 0 x)]
    ring
  refine ⟨u, g, hg_cont, hg_supp, ?_, fun x => ?_⟩
  · filter_upwards [glueInclusion_ae u] with x hx
    rw [hx]
    by_cases hlt : x.1 < 0
    · simp only [GlueValue, hlt, ↓reduceIte, g]
      exact h_left x.1 ⟨x.2.1, hlt.le⟩
    · simp only [GlueValue, hlt, ↓reduceIte, g]
      exact h_right x.1 ⟨le_of_not_gt hlt, x.2.2⟩
  · have hx := hp x.1 x.2
    simp only [f_ext, dif_pos x.2] at hx
    rw [abs_sub_comm]
    exact hx

lemma interval_not_dense_compactCore : ¬ Dense (CompactCore glueInclusion) := by
  let φ : IntervalData → ℝ := fun u => leftValue u 0 - rightValue u 0
  have hφ_cont : Continuous φ := by
    have hL : Continuous (fun u : IntervalData => leftValue u 0) := by
      have h1 : Continuous (fun u : IntervalData => u.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun u : IntervalData => ∫ z in (-1 : ℝ)..0, u.1.2 z) := by
        have hlip : ∀ u v : IntervalData,
            dist (∫ z in (-1 : ℝ)..0, u.1.2 z) (∫ z in (-1 : ℝ)..0, v.1.2 z) ≤ 1 * dist u v := by
          intro u v
          rw [Real.dist_eq, one_mul]
          have hsub : (∫ z in (-1 : ℝ)..0, u.1.2 z) - (∫ z in (-1 : ℝ)..0, v.1.2 z) =
              ∫ z in (-1 : ℝ)..0, (u.1.2 - v.1.2) z := by
            rw [← intervalIntegral.integral_sub (left_intervalIntegrable u.1.2) (left_intervalIntegrable v.1.2)]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_sub u.1.2 v.1.2) (-1) 0 (by norm_num) (by norm_num)] with
              z hz hmem
            exact (hz hmem).symm
          rw [hsub]
          refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
          refine (left_integral_abs_le (u.1.2 - v.1.2)).trans ?_
          rw [dist_eq_norm]
          exact (norm_snd_le (u.1 - v.1)).trans (norm_fst_le (u - v))
        have hlip' : LipschitzWith 1 (fun u : IntervalData => ∫ z in (-1 : ℝ)..0, u.1.2 z) :=
          LipschitzWith.of_dist_le_mul fun u v => by simpa using hlip u v
        exact hlip'.continuous
      exact h1.add h2
    have hR : Continuous (fun u : IntervalData => rightValue u 0) := by
      simp only [rightValue, intervalIntegral.integral_same, add_zero]
      exact continuous_fst.comp continuous_snd
    exact hL.sub hR
  have hker : CompactCore glueInclusion ⊆ φ ⁻¹' {0} := by
    rintro u ⟨f, hf_cont, _, hjug⟩
    have hae : GlueValue u =ᵐ[IntervalMeasure] f := by
      filter_upwards [glueInclusion_ae u, hjug] with x h1 h2
      rw [← h1, h2]
    let z0 : Interval := ⟨0, by norm_num⟩
    have hleft_lim : leftValue u 0 = f z0 := by
      by_contra hne
      let δ : ℝ := |leftValue u 0 - f z0| / 2
      have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp
        ((leftValue_continuousOn u) 0 (by norm_num)) δ hδ
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt δ hδ
      let r : ℝ := min r₁ (min r₂ 1)
      have hr : 0 < r := lt_min hr₁ (lt_min hr₂ zero_lt_one)
      let U : Set Interval := {y : Interval | -r < y.1 ∧ y.1 < 0}
      have hUo : IsOpen U :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hUne : U.Nonempty := by
        refine ⟨⟨-r / 2, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;>
          dsimp only [r] <;> linarith [hr, hr₁, hr₂, min_le_right r₂ (1 : ℝ), min_le_right r₁ (min r₂ 1)]
      have hpos : 0 < IntervalMeasure U := intervalMeasure_pos_of_nonempty_open hUo hUne
      have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict U, False := by
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hUo.measurableSet] with y hy1 hy2
        have hy_neg : y.1 < 0 := hy2.2
        have hy_gt : -r < y.1 := hy2.1
        have hyI : y.1 ∈ Icc (-1 : ℝ) 0 := ⟨y.2.1, hy_neg.le⟩
        have hd1 : dist y.1 0 < r₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg hy_neg]
          dsimp only [r] at hy_gt
          linarith [hy_gt, min_le_left r₁ (min r₂ 1)]
        have hd2 : dist y z0 < r₂ := by
          rw [Subtype.dist_eq, Real.dist_eq, show z0.1 = 0 from rfl, sub_zero, abs_of_neg hy_neg]
          dsimp only [r] at hy_gt
          linarith [hy_gt, min_le_right r₁ (min r₂ 1), min_le_left r₂ (1 : ℝ)]
        have hL1 := hball₁ hyI hd1
        have hL2 := hball₂ hd2
        rw [Real.dist_eq] at hL1 hL2
        have hglue : GlueValue u y = leftValue u y.1 := by simp [GlueValue, hy_neg]
        rw [hglue] at hy1
        have htri : |leftValue u 0 - f z0| ≤ |leftValue u y.1 - leftValue u 0| + |f y - f z0| := by
          calc |leftValue u 0 - f z0|
              ≤ |leftValue u 0 - f y| + |f y - f z0| := abs_sub_le _ _ _
            _ = |leftValue u y.1 - leftValue u 0| + |f y - f z0| := by
              rw [← hy1, abs_sub_comm (leftValue u 0)]
        dsimp only [δ] at hL1 hL2
        linarith
      rw [ae_iff] at h_bad
      simp [Measure.restrict_apply_univ] at h_bad
      exact hpos.ne' h_bad
    have hright_lim : rightValue u 0 = f z0 := by
      by_contra hne
      let δ : ℝ := |rightValue u 0 - f z0| / 2
      have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp
        ((rightValue_continuousOn u) 0 (by norm_num)) δ hδ
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt δ hδ
      let r : ℝ := min r₁ (min r₂ 1)
      have hr : 0 < r := lt_min hr₁ (lt_min hr₂ zero_lt_one)
      let U : Set Interval := {y : Interval | 0 < y.1 ∧ y.1 < r}
      have hUo : IsOpen U :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hUne : U.Nonempty := by
        refine ⟨⟨r / 2, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;>
          dsimp only [r] <;> linarith [hr, hr₁, hr₂, min_le_right r₂ (1 : ℝ), min_le_right r₁ (min r₂ 1)]
      have hpos : 0 < IntervalMeasure U := intervalMeasure_pos_of_nonempty_open hUo hUne
      have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict U, False := by
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hUo.measurableSet] with y hy1 hy2
        have hy_pos : 0 < y.1 := hy2.1
        have hy_lt : y.1 < r := hy2.2
        have hyI : y.1 ∈ Icc (0 : ℝ) 1 := ⟨hy_pos.le, y.2.2⟩
        have hd1 : dist y.1 0 < r₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
          dsimp only [r] at hy_lt
          linarith [hy_lt, min_le_left r₁ (min r₂ 1)]
        have hd2 : dist y z0 < r₂ := by
          rw [Subtype.dist_eq, Real.dist_eq, show z0.1 = 0 from rfl, sub_zero, abs_of_pos hy_pos]
          dsimp only [r] at hy_lt
          linarith [hy_lt, min_le_right r₁ (min r₂ 1), min_le_left r₂ (1 : ℝ)]
        have hL1 := hball₁ hyI hd1
        have hL2 := hball₂ hd2
        rw [Real.dist_eq] at hL1 hL2
        have hglue : GlueValue u y = rightValue u y.1 := by simp [GlueValue, hy_pos.not_gt]
        rw [hglue] at hy1
        have htri : |rightValue u 0 - f z0| ≤ |rightValue u y.1 - rightValue u 0| + |f y - f z0| := by
          calc |rightValue u 0 - f z0|
              ≤ |rightValue u 0 - f y| + |f y - f z0| := abs_sub_le _ _ _
            _ = |rightValue u y.1 - rightValue u 0| + |f y - f z0| := by
              rw [← hy1, abs_sub_comm (rightValue u 0)]
        dsimp only [δ] at hL1 hL2
        linarith
      rw [ae_iff] at h_bad
      simp [Measure.restrict_apply_univ] at h_bad
      exact hpos.ne' h_bad
    change leftValue u 0 - rightValue u 0 = 0
    linarith
  intro h_dense
  have hclosed : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage hφ_cont
  have h_univ : (univ : Set IntervalData) ⊆ φ ⁻¹' {0} := by
    rw [← h_dense.closure_eq]
    exact closure_minimal hker hclosed
  let u₀ : IntervalData := ((0, 0), (1, 0))
  have h0 := h_univ (mem_univ u₀)
  simp only [mem_preimage, mem_singleton_iff, φ, leftValue, rightValue, u₀] at h0
  have hL0 : ∫ z in (-1 : ℝ)..0, ((0 : L2 LeftMeasure) : ℝ → ℝ) z = 0 := by
    trans ∫ _ in (-1 : ℝ)..0, (0 : ℝ)
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_zero ℝ 2 LeftMeasure) (-1) 0 (by norm_num) (by norm_num)] with
        z hz hmem
      exact hz hmem
    · exact intervalIntegral.integral_zero
  have hR0 : ∫ z in (0 : ℝ)..0, ((0 : L2 RightMeasure) : ℝ → ℝ) z = 0 := by simp
  rw [hL0, hR0] at h0
  norm_num at h0

lemma sq_sub_sq_ac_interval {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a₀ b₀) (c : ℝ) :
    let F : ℝ → ℝ := fun x => c + ∫ z in a₀..x, g z
    ∀ x y : ℝ, x ∈ Icc a₀ b₀ → y ∈ Icc a₀ b₀ →
      F x ^ 2 - F y ^ 2 = 2 * ∫ t in y..x, F t * g t := by
  intro F x y hx hy
  have hF_ac : AbsolutelyContinuousOnInterval F a₀ b₀ := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a₀ b₀ := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
    exact h1.add (hg.absolutelyContinuousOnInterval_intervalIntegral (c := a₀)
      (by simp [uIcc_of_le hab, hab]))
  have hF_yx : AbsolutelyContinuousOnInterval F y x :=
    hF_ac.mono (by
      rw [uIcc_of_le hab]
      exact uIcc_subset_Icc hy hx)
  have h_ibp := hF_yx.integral_deriv_mul_eq_sub hF_yx
  have h_deriv : ∀ᵐ t, t ∈ uIoc y x → deriv F t * F t + F t * deriv F t = 2 * (F t * g t) := by
    have hF_deriv := hg.ae_hasDerivAt_integral
    filter_upwards [hF_deriv] with t ht htmem
    have ht_icc : t ∈ uIcc a₀ b₀ := by
      rw [uIcc_of_le hab]
      exact (uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)) htmem
    have hFt : HasDerivAt F (g t) t :=
      (ht ht_icc a₀ (by simp [uIcc_of_le hab, hab])).const_add c
    rw [hFt.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae h_deriv, intervalIntegral.integral_const_mul] at h_ibp
  linarith [sq (F x), sq (F y)]

lemma interval_point_bound_left (u : IntervalData) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 0) :
    leftValue u x₀ ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..0, leftValue u t ^ 2 + u.1.2 t ^ 2 := by
  have hint1 : IntervalIntegrable (fun t => leftValue u t ^ 2) volume (-1) 0 :=
    ((leftValue_continuousOn u).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable (fun t => u.1.2 t ^ 2) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h := (Lp.memLp u.1.2).integrable_sq
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have hpt : ∀ y ∈ Icc (-1 : ℝ) 0,
      leftValue u x₀ ^ 2 - leftValue u y ^ 2 ≤
        ∫ t in (-1 : ℝ)..0, leftValue u t ^ 2 + u.1.2 t ^ 2 := by
    intro y hy
    have hsq := sq_sub_sq_ac_interval (by norm_num) (left_intervalIntegrable u.1.2) u.1.1 x₀ y hx₀ hy
    change leftValue u x₀ ^ 2 - leftValue u y ^ 2 = 2 * ∫ t in y..x₀, leftValue u t * u.1.2 t at hsq
    rw [hsq]
    have hint_fg : IntervalIntegrable (fun t => 2 * (leftValue u t * u.1.2 t)) volume (-1) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have hmul : Integrable (fun t => leftValue u t * u.1.2 t) LeftMeasure :=
        (leftValue_memLp u).integrable_mul (Lp.memLp u.1.2)
      exact hmul.const_mul 2
    have hle_abs : 2 * ∫ t in y..x₀, leftValue u t * u.1.2 t ≤
        ∫ t in (-1 : ℝ)..0, |2 * (leftValue u t * u.1.2 t)| := by
      rw [← intervalIntegral.integral_const_mul]
      rcases le_total y x₀ with hyx | hxy
      · refine (le_abs_self _).trans ?_
        refine (intervalIntegral.abs_integral_le_integral_abs hyx).trans ?_
        exact intervalIntegral.integral_mono_interval hy.1 hyx hx₀.2
          (ae_of_all _ fun _ => abs_nonneg _) hint_fg.abs
      · rw [intervalIntegral.integral_symm x₀ y]
        refine (le_abs_self _).trans ?_
        rw [abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
        exact intervalIntegral.integral_mono_interval hx₀.1 hxy hy.2
          (ae_of_all _ fun _ => abs_nonneg _) hint_fg.abs
    refine hle_abs.trans (intervalIntegral.integral_mono_on (by norm_num) hint_fg.abs (hint1.add hint2) fun t _ => ?_)
    rw [abs_mul, abs_of_pos (by norm_num), abs_mul]
    nlinarith [sq_nonneg (|leftValue u t| - |u.1.2 t|), sq_abs (leftValue u t), sq_abs (u.1.2 t)]
  have hint_y : ∫ y in (-1 : ℝ)..0, (leftValue u x₀ ^ 2 - leftValue u y ^ 2) ≤
      ∫ y in (-1 : ℝ)..0, (∫ t in (-1 : ℝ)..0, leftValue u t ^ 2 + u.1.2 t ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const.sub hint1)
      intervalIntegrable_const hpt
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint1] at hint_y
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul, one_mul] at hint_y
  rw [intervalIntegral.integral_add hint1 hint2] at hint_y ⊢
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..0, u.1.2 t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  linarith

lemma interval_point_bound_right (u : IntervalData) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    rightValue u x₀ ^ 2 ≤ 2 * ∫ t in (0 : ℝ)..1, rightValue u t ^ 2 + u.2.2 t ^ 2 := by
  have hint1 : IntervalIntegrable (fun t => rightValue u t ^ 2) volume 0 1 :=
    ((rightValue_continuousOn u).pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hint2 : IntervalIntegrable (fun t => u.2.2 t ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    have h := (Lp.memLp u.2.2).integrable_sq
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1,
      rightValue u x₀ ^ 2 - rightValue u y ^ 2 ≤
        ∫ t in (0 : ℝ)..1, rightValue u t ^ 2 + u.2.2 t ^ 2 := by
    intro y hy
    have hsq := sq_sub_sq_ac_interval (by norm_num) (right_intervalIntegrable u.2.2) u.2.1 x₀ y hx₀ hy
    change rightValue u x₀ ^ 2 - rightValue u y ^ 2 = 2 * ∫ t in y..x₀, rightValue u t * u.2.2 t at hsq
    rw [hsq]
    have hint_fg : IntervalIntegrable (fun t => 2 * (rightValue u t * u.2.2 t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have hmul : Integrable (fun t => rightValue u t * u.2.2 t) RightMeasure :=
        (rightValue_memLp u).integrable_mul (Lp.memLp u.2.2)
      exact hmul.const_mul 2
    have hle_abs : 2 * ∫ t in y..x₀, rightValue u t * u.2.2 t ≤
        ∫ t in (0 : ℝ)..1, |2 * (rightValue u t * u.2.2 t)| := by
      rw [← intervalIntegral.integral_const_mul]
      rcases le_total y x₀ with hyx | hxy
      · refine (le_abs_self _).trans ?_
        refine (intervalIntegral.abs_integral_le_integral_abs hyx).trans ?_
        exact intervalIntegral.integral_mono_interval hy.1 hyx hx₀.2
          (ae_of_all _ fun _ => abs_nonneg _) hint_fg.abs
      · rw [intervalIntegral.integral_symm x₀ y]
        refine (le_abs_self _).trans ?_
        rw [abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
        exact intervalIntegral.integral_mono_interval hx₀.1 hxy hy.2
          (ae_of_all _ fun _ => abs_nonneg _) hint_fg.abs
    refine hle_abs.trans (intervalIntegral.integral_mono_on (by norm_num) hint_fg.abs (hint1.add hint2) fun t _ => ?_)
    rw [abs_mul, abs_of_pos (by norm_num), abs_mul]
    nlinarith [sq_nonneg (|rightValue u t| - |u.2.2 t|), sq_abs (rightValue u t), sq_abs (u.2.2 t)]
  have hint_y : ∫ y in (0 : ℝ)..1, (rightValue u x₀ ^ 2 - rightValue u y ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, rightValue u t ^ 2 + u.2.2 t ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const.sub hint1)
      intervalIntegrable_const hpt
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint1] at hint_y
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_y
  rw [intervalIntegral.integral_add hint1 hint2] at hint_y ⊢
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, u.2.2 t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  linarith

lemma interval_capacity_ge_half :
    ∀ U : Set Interval, IsOpen U → U.Nonempty →
      (1 / 2 : ℝ≥0∞) ≤ Capacity glueInclusion intervalBilinear U := by
  intro U hUo hUne
  rw [capacity_open glueInclusion intervalBilinear U hUo]
  refine le_iInf fun ⟨f, hf⟩ => ?_
  refine le_iInf fun ⟨u, hu⟩ => ?_
  have hclosed : IsClosed (range fun v : IntervalData => (v, glueInclusion v)) := by
    have h_eq : (range fun v : IntervalData => (v, glueInclusion v)) =
        (fun p : IntervalData × L2 IntervalMeasure => (glueInclusion p.1, p.2)) ⁻¹'
          Set.diagonal (L2 IntervalMeasure) := by
      ext ⟨v, g⟩
      simp [Set.mem_diagonal, eq_comm]
    rw [h_eq]
    exact isClosed_diagonal.preimage ((glueInclusion_continuous.comp continuous_fst).prodMk continuous_snd)
  rw [GraphRelation, hclosed.closure_eq] at hu
  obtain ⟨w, hw⟩ := hu
  obtain ⟨rfl, hw2⟩ := Prod.ext_iff.mp hw
  subst hw2
  have hpos : 0 < IntervalMeasure U := intervalMeasure_pos_of_nonempty_open hUo hUne
  have h_ae_U : ∀ᵐ x ∂IntervalMeasure.restrict U, 1 ≤ GlueValue w x := by
    filter_upwards [hf, ae_restrict_of_ae (glueInclusion_ae w)] with x h1 h2
    rw [← h2]
    exact h1
  have h_ex : ∃ x₀ ∈ U, 1 ≤ GlueValue w x₀ := by
    by_contra hnone
    push_neg at hnone
    have h_bad : ∀ᵐ x ∂IntervalMeasure.restrict U, False := by
      filter_upwards [h_ae_U, ae_restrict_mem hUo.measurableSet] with x hx1 hx2
      exact (hnone x hx2).not_ge hx1
    rw [ae_iff] at h_bad
    simp [Measure.restrict_apply_univ] at h_bad
    exact hpos.ne' h_bad
  obtain ⟨x₀, _, hx₀_ge⟩ := h_ex
  have hform_ge : (1 / 2 : ℝ) ≤ IntervalForm w w := by
    have hLnn : 0 ≤ ∫ t in (-1 : ℝ)..0, leftValue w t ^ 2 + w.1.2 t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
    have hRnn : 0 ≤ ∫ t in (0 : ℝ)..1, rightValue w t ^ 2 + w.2.2 t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
    have hform : IntervalForm w w =
        (∫ t in (-1 : ℝ)..0, leftValue w t ^ 2 + w.1.2 t ^ 2) +
        (∫ t in (0 : ℝ)..1, rightValue w t ^ 2 + w.2.2 t ^ 2) := by
      simp only [IntervalForm, sq]
    by_cases hx_neg : x₀.1 < 0
    · simp only [GlueValue, hx_neg, ↓reduceIte] at hx₀_ge
      have hsq : 1 ≤ leftValue w x₀.1 ^ 2 := by nlinarith
      have hpt := interval_point_bound_left w ⟨x₀.2.1, hx_neg.le⟩
      linarith
    · simp only [GlueValue, hx_neg, ↓reduceIte] at hx₀_ge
      have hsq : 1 ≤ rightValue w x₀.1 ^ 2 := by nlinarith
      have hpt := interval_point_bound_right w ⟨le_of_not_gt hx_neg, x₀.2.2⟩
      linarith
  have h_half_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [h_half_eq]
  apply ENNReal.ofReal_le_ofReal
  change (1 / 2 : ℝ) ≤ IntervalForm w w + ‖glueInclusion w‖ ^ 2
  linarith [sq_nonneg ‖glueInclusion w‖]

lemma interval_not_quasicontinuous :
    ¬ ∃ v : Interval → ℝ, (glueInclusion ((0, 0), (1, 0)) : Interval → ℝ) =ᵐ[IntervalMeasure] v ∧
      QuasiContinuous (Capacity glueInclusion intervalBilinear) v := by
  rintro ⟨v, hv_ae, hv_qc⟩
  obtain ⟨U, hUo, hU_cap, hv_cont⟩ := hv_qc (1 / 2 : ℝ≥0∞) (by norm_num)
  have hU_empty : U = ∅ := by
    by_contra hne
    have hne' : U.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hge := interval_capacity_ge_half U hUo hne'
    exact hge.not_gt hU_cap
  subst hU_empty
  rw [compl_empty, continuousOn_univ] at hv_cont
  have hae : GlueValue ((0, 0), (1, 0)) =ᵐ[IntervalMeasure] v := by
    filter_upwards [glueInclusion_ae ((0, 0), (1, 0)), hv_ae] with x h1 h2
    rw [← h1, h2]
  let z0 : Interval := ⟨0, by norm_num⟩
  have h_v0_zero : v z0 = 0 := by
    by_contra hne
    let δ : ℝ := |v z0| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hne)
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt δ hδ
    let r' : ℝ := min r 1
    let V : Set Interval := {y : Interval | -r' < y.1 ∧ y.1 < 0}
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hVne : V.Nonempty := ⟨⟨-r' / 2, ⟨by dsimp only [r']; linarith [hr, min_le_right r 1], by dsimp only [r']; linarith [lt_min hr zero_lt_one]⟩⟩,
      ⟨by dsimp only [r']; linarith [lt_min hr zero_lt_one], by dsimp only [r']; linarith [lt_min hr zero_lt_one]⟩⟩
    have hpos : 0 < IntervalMeasure V := intervalMeasure_pos_of_nonempty_open hVo hVne
    have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict V, False := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hVo.measurableSet] with y hy1 hy2
      have hglue : GlueValue ((0, 0), (1, 0)) y = 0 := by
        simp only [GlueValue, hy2.2, ↓reduceIte, leftValue, zero_add]
        trans ∫ _ in (-1 : ℝ)..y.1, (0 : ℝ)
        · refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_left (Lp.coeFn_zero ℝ 2 LeftMeasure) (-1) y.1 (by norm_num) ⟨y.2.1, hy2.2.le⟩] with
            z hz hmem
          exact hz hmem
        · exact intervalIntegral.integral_zero
      rw [hglue] at hy1
      have hd : dist y z0 < r := by
        rw [Subtype.dist_eq, Real.dist_eq, show z0.1 = 0 from rfl, sub_zero, abs_of_neg hy2.2]
        have hy1' := hy2.1
        dsimp only [r'] at hy1'
        linarith [hy1', min_le_left r (1 : ℝ)]
      have hdist := hball hd
      rw [Real.dist_eq, ← hy1, zero_sub, abs_neg] at hdist
      dsimp only [δ] at hdist
      linarith [abs_nonneg (v z0)]
    rw [ae_iff] at h_bad
    simp [Measure.restrict_apply_univ] at h_bad
    exact hpos.ne' h_bad
  have h_v0_one : v z0 = 1 := by
    by_contra hne
    let δ : ℝ := |1 - v z0| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hv_cont.continuousAt δ hδ
    let r' : ℝ := min r 1
    let V : Set Interval := {y : Interval | 0 < y.1 ∧ y.1 < r'}
    have hVo : IsOpen V :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hVne : V.Nonempty := ⟨⟨r' / 2, ⟨by dsimp only [r']; linarith [lt_min hr zero_lt_one], by dsimp only [r']; linarith [hr, min_le_right r 1]⟩⟩,
      ⟨by dsimp only [r']; linarith [lt_min hr zero_lt_one], by dsimp only [r']; linarith [lt_min hr zero_lt_one]⟩⟩
    have hpos : 0 < IntervalMeasure V := intervalMeasure_pos_of_nonempty_open hVo hVne
    have h_bad : ∀ᵐ y ∂IntervalMeasure.restrict V, False := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hVo.measurableSet] with y hy1 hy2
      have hglue : GlueValue ((0, 0), (1, 0)) y = 1 := by
        simp only [GlueValue, hy2.1.not_gt, ↓reduceIte, rightValue]
        trans 1 + ∫ _ in (0 : ℝ)..y.1, (0 : ℝ)
        · congr 1
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_right (Lp.coeFn_zero ℝ 2 RightMeasure) 0 y.1 (by norm_num) ⟨hy2.1.le, y.2.2⟩] with
            z hz hmem
          exact hz hmem
        · simp [intervalIntegral.integral_zero]
      rw [hglue] at hy1
      have hd : dist y z0 < r := by
        rw [Subtype.dist_eq, Real.dist_eq, show z0.1 = 0 from rfl, sub_zero, abs_of_pos hy2.1]
        have hy2' := hy2.2
        dsimp only [r'] at hy2'
        linarith [hy2', min_le_left r (1 : ℝ)]
      have hdist := hball hd
      rw [Real.dist_eq, ← hy1] at hdist
      dsimp only [δ] at hdist
      linarith [abs_nonneg (1 - v z0)]
    rw [ae_iff] at h_bad
    simp [Measure.restrict_apply_univ] at h_bad
    exact hpos.ne' h_bad
  linarith

lemma splitIntervalObstruction_holds : SplitIntervalObstruction :=
  ⟨glueInclusion, intervalBilinear, glueInclusion_injective, glueInclusion_continuous,
   intervalBilinear_coercive, interval_partsOrthogonal, interval_uniformCore,
   interval_not_dense_compactCore, glueInclusion_ae, fun _ _ => rfl,
   interval_capacity_ge_half, interval_not_quasicontinuous⟩

end ObstructionPart

end OMA.P_mo_279339

theorem OMA.solution : type_of% @OMA.S_mo_279339.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ μ j a hj hco hp huc =>
    OMA.P_mo_279339.capacityProperties_of_hypotheses μ j a hj hco hp huc,
   OMA.P_mo_279339.splitIntervalObstruction_holds⟩
