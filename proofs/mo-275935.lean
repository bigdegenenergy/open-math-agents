import OMAStatements.S_mo_275935

open OMA.S_mo_275935 MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace OMA.P_mo_275935

def edges {α : Type*} [DecidableEq α] (s : Finset α) : Finset (Sym2 α) :=
  s.sym2.filter fun e => ¬ e.IsDiag

lemma edges_card {α : Type*} [DecidableEq α] (s : Finset α) :
    (edges s).card = s.card.choose 2 := by
  classical
  have h : s.sym2.filter Sym2.IsDiag = s.image Sym2.diag := by
    ext e
    induction e using Sym2.ind with
    | h a b => simp [Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Sym2.diag, Sym2.eq_iff]; aesop
  have hc := Finset.card_filter_add_card_filter_not (s := s.sym2) Sym2.IsDiag
  rw [h, Finset.card_image_of_injective _ Sym2.diag_injective, Finset.card_sym2,
    Nat.choose_succ_succ, Nat.choose_one_right] at hc
  change s.card + (s.sym2.filter fun e => ¬ e.IsDiag).card = s.card + s.card.choose 2 at hc
  unfold edges
  omega

lemma edges_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : Disjoint (edges s) (edges t) := by
  rw [Finset.disjoint_left] at h ⊢
  intro e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edges, Finset.mem_filter, Finset.mk_mem_sym2_iff]
    exact fun hs ht => h hs.1.1 ht.1.1

def indic {α : Type*} [DecidableEq α] (E : Finset α) (ω : α → Bool) : ℝ :=
  if ∀ e ∈ E, ω e = true then 1 else 0

lemma prob_bern (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsProbabilityMeasure (bern p) := by
  constructor
  simp [bern, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]
  
lemma mean_ind (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ)
    (E : Finset (Sym2 (Fin n))) :
    ∫ ω, indic E ω ∂(gnp n p) = p ^ E.card := by
  letI := prob_bern p hp hp'
  classical
  let A : Set (Sym2 (Fin n) → Bool) := (E : Set (Sym2 (Fin n))).pi fun _ => {true}
  have ha : MeasurableSet A := MeasurableSet.of_discrete
  have h : indic E = A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp [indic, A, Set.indicator, Set.mem_pi]
  rw [h, integral_indicator ha, setIntegral_const]
  have hm : gnp n p A = (ENNReal.ofReal p) ^ E.card := by
    unfold gnp A
    rw [Measure.pi_pi_finset]
    simp [bern, Measure.add_apply, Measure.smul_apply]
  simp [Measure.real, hm, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp]

lemma indic_union {α : Type*} [DecidableEq α] (E F : Finset α) (ω : α → Bool) :
    indic E ω * indic F ω = indic (E ∪ F) ω := by
  unfold indic
  have h : (∀ e ∈ E ∪ F, ω e = true) ↔
      (∀ e ∈ E, ω e = true) ∧ (∀ e ∈ F, ω e = true) := by simp; aesop
  by_cases he : ∀ e ∈ E, ω e = true
  · rw [if_pos he]
    by_cases hf : ∀ e ∈ F, ω e = true
    · rw [if_pos hf, if_pos (h.mpr ⟨he,hf⟩)]
      norm_num
    · rw [if_neg hf, if_neg (fun H => hf (h.mp H).2)]
      norm_num
  · rw [if_neg he, if_neg (fun H => he (h.mp H).1), zero_mul]

lemma density_eq (n r : ℕ) (ω : Sym2 (Fin n) → Bool) :
    cliqueDensity n r ω =
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, indic (edges s) ω) / n.choose r := by
  classical
  unfold cliqueDensity cliqueCount
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have h : (∀ e ∈ edges s, ω e = true) ↔
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ω s(a,b) = true := by
    constructor
    · intro hh a ha b hb hab
      exact hh _ (by simp [edges, Finset.mk_mem_sym2_iff, ha, hb, Sym2.mk_isDiag_iff, hab])
    · intro hh e
      induction e using Sym2.ind with
      | h a b =>
        simp only [edges, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
        exact fun he => hh a he.1.1 b he.1.2 he.2
  simp [indic, h]

lemma bad_card (n r : ℕ) (hr : 1 ≤ r) (s : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun t => ¬ Disjoint s t)).card ≤ s.card * (n-1).choose (r-1) := by
  classical
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  have hh : U.filter (fun t => ¬ Disjoint s t) ⊆
      s.biUnion (fun a => U.filter (fun t => {a} ⊆ t)) := by
    intro t
    simp [Finset.disjoint_left]
    aesop
  refine (Finset.card_le_card hh).trans (Finset.card_biUnion_le.trans ?_)
  have hc (a : Fin n) : (U.filter (fun t => {a} ⊆ t)).card = (n-1).choose (r-1) := by
    unfold U
    rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simpa using hr)]
    simp
  simp only [hc, Finset.sum_const, smul_eq_mul]
  rfl

lemma centered_bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (n r : ℕ)
    (s t : Finset (Fin n)) (hs : s.card = r) (ht : t.card = r) :
    (∫ ω, (indic (edges s) ω - p ^ r.choose 2) *
      (indic (edges t) ω - p ^ r.choose 2) ∂(gnp n p)) ≤
      if Disjoint s t then 0 else 1 := by
  letI := prob_bern p hp hp'
  letI : IsProbabilityMeasure (gnp n p) := by unfold gnp; infer_instance
  classical
  let q := p ^ r.choose 2
  have hq : 0 ≤ q := pow_nonneg hp _
  have hq' : q ≤ 1 := pow_le_one₀ hp hp'
  have hs' := mean_ind p hp hp' n (edges s)
  have ht' := mean_ind p hp hp' n (edges t)
  rw [edges_card, hs] at hs'
  rw [edges_card, ht] at ht'
  change (∫ ω, (indic (edges s) ω - q) * (indic (edges t) ω - q) ∂gnp n p) ≤ _
  by_cases hd : Disjoint s t
  · rw [if_pos hd]
    have h : ∀ ω, (indic (edges s) ω - q) * (indic (edges t) ω - q) =
        indic (edges s ∪ edges t) ω - q * indic (edges s) ω -
          q * indic (edges t) ω + q*q := by
      intro ω
      rw [← indic_union]
      ring
    simp_rw [h]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul, hs', ht', mean_ind p hp hp',
      Finset.card_union_of_disjoint (edges_disjoint hd), edges_card, edges_card, hs, ht, pow_add]
    simp [q] <;> ring_nf
  · rw [if_neg hd]
    calc
      _ ≤ ∫ ω : Sym2 (Fin n) → Bool, (1 : ℝ) ∂gnp n p := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro ω
        change (indic (edges s) ω - q) * (indic (edges t) ω - q) ≤ 1
        unfold indic
        split <;> split <;> nlinarith
      _ = 1 := by simp

end OMA.P_mo_275935

open OMA.P_mo_275935

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  intro p hp hp' r hr
  letI := prob_bern p hp hp'
  let q := p ^ r.choose 2
  classical
  have hmean : ∀ n : ℕ, r ≤ n → ∫ ω, cliqueDensity n r ω ∂gnp n p = q := by
    intro n hn
    letI : IsProbabilityMeasure (gnp n p) := by unfold gnp; infer_instance
    simp_rw [density_eq]
    rw [integral_div, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have h : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        ∫ ω, indic (edges s) ω ∂gnp n p = q := by
      intro s hs
      rw [mean_ind p hp hp', edges_card, (Finset.mem_powersetCard.mp hs).2]
    rw [Finset.sum_congr rfl h]
    simp [Finset.card_powersetCard, Nat.ne_of_gt (Nat.choose_pos hn)]
  refine ⟨hmean, ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((r*r : ℝ) / ε^2 / n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((r*r : ℝ) / ε^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [eventually_ge_atTop r] with n hn
  letI : IsProbabilityMeasure (gnp n p) := by unfold gnp; infer_instance
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  let C : ℝ := n.choose r
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.choose_pos hn
  have hU : (U.card : ℝ) = C := by simp [U, C, Finset.card_powersetCard]
  let f := fun (s : Finset (Fin n)) (ω : Sym2 (Fin n) → Bool) => indic (edges s) ω - q
  have hd : ∀ ω, cliqueDensity n r ω - q = (∑ s ∈ U, f s ω) / C := by
    intro ω
    rw [density_eq]
    change (∑ s ∈ U, indic (edges s) ω) / C - q = _
    simp [f, Finset.sum_sub_distrib, hU]
    field_simp <;> ring
  have hvar : (∫ ω, (cliqueDensity n r ω - q)^2 ∂gnp n p) ≤
      (r*r : ℝ) / n := by
    simp_rw [hd, div_pow, integral_div, pow_two, Finset.sum_mul, Finset.mul_sum,
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have hsum : (∑ s ∈ U, ∑ t ∈ U, ∫ ω, f s ω * f t ω ∂gnp n p) ≤
        C * (r : ℝ) * ((n-1).choose (r-1) : ℝ) := by
      calc
        _ ≤ ∑ s ∈ U, ∑ t ∈ U, if Disjoint s t then (0 : ℝ) else 1 := by
          apply Finset.sum_le_sum
          intro s hs
          apply Finset.sum_le_sum
          intro t ht
          exact centered_bound p hp hp' n r s t (Finset.mem_powersetCard.mp hs).2
            (Finset.mem_powersetCard.mp ht).2
        _ ≤ ∑ s ∈ U, (r : ℝ) * ((n-1).choose (r-1) : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          have hb := bad_card n r (by omega) s
          rw [(Finset.mem_powersetCard.mp hs).2] at hb
          calc
            _ = ∑ t ∈ U, if ¬Disjoint s t then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro t ht
              by_cases h : Disjoint s t <;> simp [h]
            _ = ((U.filter (fun t => ¬Disjoint s t)).card : ℝ) := by
              rw [← Finset.sum_filter]
              simp
            _ ≤ _ := by exact_mod_cast hb
        _ = _ := by simp [hU]; ring
    apply (div_le_iff₀ (mul_pos hC hC)).2
    have hident : (n : ℝ) * ((n-1).choose (r-1) : ℝ) = C * r := by
      have h := Nat.add_one_mul_choose_eq (n-1) (r-1)
      rw [show n-1+1 = n by omega, show r-1+1 = r by omega] at h
      dsimp [C]
      exact_mod_cast h
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply hsum.trans
    apply le_of_eq
    calc
      C * (r : ℝ) * ((n-1).choose (r-1) : ℝ) =
          C * r * ((n : ℝ) * ((n-1).choose (r-1) : ℝ)) / n := by
        field_simp
      _ = _ := by rw [hident]; ring
  have hm := Integrable.measure_le_integral
    (μ := gnp n p) (f := fun ω => (cliqueDensity n r ω - q)^2 / ε^2)
    Integrable.of_finite (Eventually.of_forall fun _ => by positivity)
    (s := {ω | ε ≤ |cliqueDensity n r ω - q|}) (by
      intro ω hω
      apply (le_div_iff₀ (sq_pos_of_pos hε)).2
      simp only [one_mul]
      rw [← sq_abs (cliqueDensity n r ω - q)]
      exact pow_le_pow_left₀ hε.le hω 2)
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_div]
  have hh := div_le_div_of_nonneg_right hvar (sq_nonneg ε)
  exact hh.trans_eq (by ring)
