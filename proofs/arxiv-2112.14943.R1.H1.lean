import OMAReductions.R_arxiv_2112_14943_R1

/-! Credit: @bigdegenenergy. -/

open OMA.S_arxiv_2112_14943 (Family FamilyFree exEdges turanDensity)
open Filter
open scoped Classical

private lemma extend_pair {n : ℕ} {p e : Finset (Fin n)}
    (hp : p.card = 2) (he : e.card = 3) (h : p ⊆ e) :
    ∃ c ∉ p, insert c p = e := by
  have hn : ¬e ⊆ p := by
    intro hes
    have := Finset.card_le_card hes
    omega
  obtain ⟨c, hc, hcp⟩ := Finset.not_subset.mp hn
  refine ⟨c, hcp, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · exact h hx
  · simp [Finset.card_insert_of_notMem hcp, hp, he]

private lemma unique_pair {F : Family}
    (hF : ⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ ∈ F) {n : ℕ}
    {G : Finset (Finset (Fin n))} (hG : FamilyFree F n G)
    {p e e' : Finset (Fin n)} (hp : p.card = 2) (he : e.card = 3)
    (he' : e'.card = 3) (hpe : p ⊆ e) (hpe' : p ⊆ e')
    (hm : e ∈ G) (hm' : e' ∈ G) : e = e' := by
  by_contra hne
  obtain ⟨c, hc, rfl⟩ := extend_pair hp he hpe
  obtain ⟨d, hd, rfl⟩ := extend_pair hp he' hpe'
  have hcd : c ≠ d := fun h => hne (by rw [h])
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  have hca : c ≠ a := fun h => hc (by simp [h])
  have hcb : c ≠ b := fun h => hc (by simp [h])
  have hda : d ≠ a := fun h => hd (by simp [h])
  have hdb : d ≠ b := fun h => hd (by simp [h])
  let f : Fin 4 ↪ Fin n := ⟨![a, b, c, d], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]⟩
  obtain ⟨s, hs, hsg⟩ := hG _ hF f
  change s ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) at hs
  rcases Finset.mem_insert.mp hs with rfl | hs
  · apply hsg
    simp only [Finset.map_insert, Finset.map_singleton]
    change ({a, b, c} : Finset (Fin n)) ∈ G
    rwa [Finset.pair_comm b c, Finset.insert_comm a c]
  · rw [Finset.mem_singleton] at hs
    subst s
    apply hsg
    simp only [Finset.map_insert, Finset.map_singleton]
    change ({a, b, d} : Finset (Fin n)) ∈ G
    rwa [Finset.pair_comm b d, Finset.insert_comm a d]

private lemma extremal_bound {F : Family}
    (hF : ⟨4, {{0, 1, 2}, {0, 1, 3}}⟩ ∈ F) (n : ℕ) :
    exEdges 3 F n ≤ n.choose 2 := by
  unfold exEdges
  apply Finset.sup_le_iff.mpr
  intro G hG
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hG
  have hcard (e : Finset (Fin n)) (he : e ∈ G) : e.card = 3 :=
    (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hsub he)).2
  have hex (e : Finset (Fin n)) (he : e ∈ G) : ∃ p ⊆ e, p.card = 2 :=
    Finset.exists_subset_card_eq (by rw [hcard e he]; decide)
  let pick (e : Finset (Fin n)) : Finset (Fin n) :=
    if he : e ∈ G then (hex e he).choose else ∅
  have hpick (e : Finset (Fin n)) (he : e ∈ G) :
      pick e ⊆ e ∧ (pick e).card = 2 := by
    simpa only [pick, dif_pos he] using (hex e he).choose_spec
  have hcount : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcount]
  apply Finset.card_le_card_of_injOn pick
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hpick e he).2⟩
  · intro e he e' he' hh
    exact unique_pair hF hfree (hpick e he).2 (hcard e he) (hcard e' he')
      (hpick e he).1 (hh ▸ (hpick e' he').1 : pick e ⊆ e') he he'

theorem OMA.solution : OMA.R_arxiv_2112_14943_R1.H1 := by
  intro F hF
  unfold turanDensity
  apply Filter.Tendsto.limsup_eq
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ))
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have he : (exEdges 3 F n : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast extremal_bound hF n
  have hrec : (n.choose 3 : ℝ) * 3 = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq n 2)
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h
    exact h
  calc
    (exEdges 3 F n : ℝ) / (n.choose 3 : ℝ) ≤
        (n.choose 2 : ℝ) / (n.choose 3 : ℝ) := div_le_div_of_nonneg_right he hpos.le
    _ ≤ 6 / (n : ℝ) := by
      apply (div_le_div_iff₀ hpos (by positivity)).2
      nlinarith [mul_nonneg (show 0 ≤ (n.choose 2 : ℝ) by positivity)
        (show 0 ≤ (n : ℝ) - 4 by linarith)]
