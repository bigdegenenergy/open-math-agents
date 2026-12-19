import OMAStatements.S_mo_428833

-- Credit: @bigdegenenergy

namespace OMAProofMo428833

open OMA.S_mo_428833 Set Topology

universe u v w

section Part1
variable {G : Type*} [Group G] {S : Type*} [MulAction G S]

lemma pres_inv_mul {F : Finset S} {g h : G} (hg : Preserve F g) (hh : Preserve F h) :
    Preserve F (g⁻¹ * h) := by
  intro a
  rw [← hh a, ← hg ((g⁻¹ * h) • a), mul_smul, smul_inv_smul]

lemma mem_three {F : Finset S} (hF : F.card ≤ 3) {a b c y : S} (ha : a ∈ F) (hb : b ∈ F)
    (hc : c ∈ F) (hy : y ∈ F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    y = a ∨ y = b ∨ y = c := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hsub : ({y, a, b, c} : Finset S) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at this
  omega

lemma dichotomy (hT : CyclicOrderTest G S) {F : Finset S} (hne : F.Nonempty) (hF : F.card ≤ 3)
    (H : Subgroup G) (h1 : ∀ g, Fix F g → g ∈ H) (h2 : ∀ g ∈ H, Preserve F g) :
    (∀ g, g ∈ H ↔ Fix F g) ∨ (∀ g, g ∈ H ↔ Preserve F g) := by
  obtain ⟨a, ha⟩ := hne
  by_cases hall : ∀ g ∈ H, Fix F g
  · left; intro g; exact ⟨hall g, h1 g⟩
  · right
    push_neg at hall
    obtain ⟨g, gH, gnf⟩ := hall
    have gP := h2 g gH
    have gpa : g • a ≠ a := fun h => gnf (hT F hF g gP a ha h)
    have gaF : g • a ∈ F := (gP a).2 ha
    intro h
    refine ⟨h2 h, fun hP => ?_⟩
    have haF : h • a ∈ F := (hP a).2 ha
    have key : ∀ k ∈ H, k • a = h • a → h ∈ H := by
      intro k kH hk
      have hP' := pres_inv_mul (h2 k kH) hP
      have fx : (k⁻¹ * h) • a = a := by rw [mul_smul, ← hk, inv_smul_smul]
      have h3 := h1 _ (hT F hF _ hP' a ha fx)
      have h4 := H.mul_mem kH h3
      simpa using h4
    by_cases e1 : h • a = a
    · exact key 1 H.one_mem (by simp [e1])
    by_cases e2 : g • a = h • a
    · exact key g gH e2
    have hg2F : g • g • a ∈ F := (gP _).2 gaF
    rcases mem_three hF ha gaF haF hg2F (Ne.symm gpa) (Ne.symm e1) e2 with h3 | h3 | h3
    · exfalso
      have ghF : g • h • a ∈ F := (gP _).2 haF
      rcases mem_three hF ha gaF haF ghF (Ne.symm gpa) (Ne.symm e1) e2 with h4 | h4 | h4
      · exact e2 (MulAction.injective g (h4.trans h3.symm)).symm
      · exact e1 (MulAction.injective g h4)
      · exact gnf (hT F hF g gP _ haF h4)
    · exact absurd (MulAction.injective g h3) gpa
    · exact key (g * g) (H.mul_mem gH gH) (by rw [mul_smul, h3])

lemma pres_fix_one {F : Finset S} (h1 : F.card = 1) {g : G}
    (hP : Preserve F g) : Fix F g := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
  intro b hb
  have := (hP b).2 hb
  simp only [Finset.mem_singleton] at hb this
  rw [this, hb]

lemma conj_fix {F E : Finset S} {t : G} (ht : ∀ a : S, t • a ∈ E ↔ a ∈ F) (g : G) :
    Fix E (t * g * t⁻¹) ↔ Fix F g := by
  constructor
  · intro h a ha
    have := h (t • a) ((ht a).2 ha)
    rw [mul_smul, mul_smul, inv_smul_smul] at this
    exact MulAction.injective t this
  · intro h b hb
    have hb' : t⁻¹ • b ∈ F := (ht _).1 (by simpa using hb)
    rw [mul_smul, mul_smul, h _ hb', smul_inv_smul]

lemma conj_pres {F E : Finset S} {t : G} (ht : ∀ a : S, t • a ∈ E ↔ a ∈ F) (g : G) :
    Preserve E (t * g * t⁻¹) ↔ Preserve F g := by
  constructor
  · intro h a
    have := h (t • a)
    rw [mul_smul, mul_smul, inv_smul_smul, ht, ht] at this
    exact this
  · intro h b
    obtain ⟨a, rfl⟩ : ∃ a, b = t • a := ⟨t⁻¹ • b, by simp⟩
    rw [mul_smul, mul_smul, inv_smul_smul, ht, ht]
    exact h a

end Part1

theorem part1 (G : Type u) [Group G] (S : Type v) [MulAction G S] (X : Type w) [MulAction G X]
    (hT : CyclicOrderTest G S) (hS : SmallTransitive G S) (hSup : Supported G S X) :
    ∃ A : Fin 5 → Set G, ∀ x : X, ∃ (i : Fin 5) (t : G),
        ∀ g : G, g • x = x ↔ t*g*t⁻¹ ∈ A i := by
  obtain ⟨std, hstd⟩ := hS
  refine ⟨![{g | Fix (std 1) g}, {g | Fix (std 2) g}, {g | Preserve (std 2) g},
    {g | Fix (std 3) g}, {g | Preserve (std 3) g}], fun x => ?_⟩
  obtain ⟨F, hne, hF, h1, h2⟩ := hSup x
  obtain ⟨t, ht⟩ := hstd F hne hF
  have hpos : 0 < F.card := hne.card_pos
  have hc : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases dichotomy hT hne hF (MulAction.stabilizer G x) (fun g hg => h1 g hg)
    (fun g hg => h2 g hg) with hH | hH
  · have key : ∀ g, g • x = x ↔ t * g * t⁻¹ ∈ {g | Fix (std F.card) g} := fun g => by
      rw [Set.mem_setOf_eq, conj_fix ht]; exact hH g
    rcases hc with hc | hc | hc <;> rw [hc] at key
    · exact ⟨0, t, key⟩
    · exact ⟨1, t, key⟩
    · exact ⟨3, t, key⟩
  · have key : ∀ g, g • x = x ↔ t * g * t⁻¹ ∈ {g | Preserve (std F.card) g} := fun g => by
      rw [Set.mem_setOf_eq, conj_pres ht]; exact hH g
    rcases hc with hc | hc | hc
    · have key1 : ∀ g, g • x = x ↔ t * g * t⁻¹ ∈ {g | Fix (std F.card) g} := fun g => by
        rw [Set.mem_setOf_eq, conj_fix ht]
        constructor
        · intro hg; exact pres_fix_one hc ((hH g).1 hg)
        · intro hg; exact h1 g hg
      rw [hc] at key1
      exact ⟨0, t, key1⟩
    · rw [hc] at key; exact ⟨2, t, key⟩
    · rw [hc] at key; exact ⟨4, t, key⟩

noncomputable def pth (θ : ℝ) : Torus := (1, Circle.exp θ, 1)

lemma pth_cont : Continuous pth := by
  unfold pth
  fun_prop

lemma notLF {B : Type*} (f : Torus → B)
    (hf : ∀ θ θ', θ ∈ Icc 0 Real.pi → θ' ∈ Icc 0 Real.pi → f (pth θ) = f (pth θ') → θ = θ') :
    ¬ LocallyFew f := by
  intro hL
  obtain ⟨U, hU, hpU, hfin⟩ := hL (pth (Real.pi / 2))
  have hV : IsOpen (pth ⁻¹' U) := hU.preimage pth_cont
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hV (Real.pi / 2) hpU
  have hpi := Real.pi_pos
  have hδ : 0 < min ε (Real.pi / 2) := lt_min εpos (by positivity)
  have hm1 := min_le_left ε (Real.pi / 2)
  have hm2 := min_le_right ε (Real.pi / 2)
  have hsub : Ioo (Real.pi / 2 - min ε (Real.pi / 2)) (Real.pi / 2 + min ε (Real.pi / 2))
      ⊆ Icc 0 Real.pi := by
    intro θ hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hI : (Ioo (Real.pi / 2 - min ε (Real.pi / 2))
      (Real.pi / 2 + min ε (Real.pi / 2))).Infinite := Set.Ioo_infinite (by linarith)
  have hinj : InjOn (f ∘ pth) (Ioo (Real.pi / 2 - min ε (Real.pi / 2))
      (Real.pi / 2 + min ε (Real.pi / 2))) :=
    fun a ha b hb h => hf a b (hsub ha) (hsub hb) h
  apply Set.Infinite.image hinj hI
  refine hfin.subset ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine ⟨pth θ, hε ?_, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hθ.1, hθ.2]

lemma mem_stab_p (g : Cylinder) (θ : ℝ) :
    g ∈ stabilizer (pth θ) ↔ g.1 * Circle.exp (g.2 * Real.cos θ) = 1 := by
  simp [stabilizer, turn, pth, Prod.ext_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem solution_aux : type_of% @OMA.S_mo_428833.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ act
    apply notLF
    intro θ θ' hθ hθ' h
    obtain ⟨a0⟩ := ‹Nonempty A›
    have h' : (range fun g => (act g (pth θ).1, (pth θ).2))
        = range fun g => (act g (pth θ').1, (pth θ').2) := h
    have hm : (act a0 (pth θ).1, (pth θ).2) ∈ range fun g => (act g (pth θ').1, (pth θ').2) := by
      rw [← h']; exact ⟨a0, rfl⟩
    obtain ⟨g, hg⟩ := hm
    simp only [pth, Prod.mk.injEq] at hg
    obtain ⟨_, h2, _⟩ := hg
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hθ hθ' h2.symm
  · unfold turn
    fun_prop
  · intro x
    simp [turn, Circle.exp_zero]
  · intro a b x
    simp only [turn, Circle.exp_add, add_mul]
    refine Prod.ext ?_ rfl
    simp only
    ac_rfl
  · intro a ha
    have hs : ∀ θ, a ∈ stabilizer (pth θ) := fun θ => ha (pth θ)
    have e1 := (mem_stab_p a (Real.pi / 2)).1 (hs _)
    rw [Real.cos_pi_div_two, mul_zero, Circle.exp_zero, mul_one] at e1
    set c := a.2 with hcdef
    have hpos : 0 < 1 + |c| := by positivity
    have hr1 : -1 ≤ 1 / (1 + |c|) := by
      have : 0 < 1 / (1 + |c|) := by positivity
      linarith
    have hr2 : 1 / (1 + |c|) ≤ 1 := by
      rw [div_le_one hpos]; linarith [abs_nonneg c]
    have e2 := (mem_stab_p a (Real.arccos (1 / (1 + |c|)))).1 (hs _)
    rw [Real.cos_arccos hr1 hr2, e1, one_mul, mul_one_div] at e2
    have hmem : c / (1 + |c|) ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hpos]; linarith [neg_abs_le c]
      · rw [div_le_iff₀ hpos]; linarith [le_abs_self c]
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) hmem h0
      (by rw [e2, Circle.exp_zero])
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact Prod.ext e1 h
    · linarith
  · intro x
    refine ⟨(Circle.exp Real.pi, 0), fun h => Circle.exp_pi_ne_one ?_⟩
    simpa [turn, Prod.ext_iff, Circle.exp_zero] using h
  · intro x y
    constructor
    · rintro ⟨g, rfl⟩; rfl
    · intro h
      refine ⟨(y.1 * x.1⁻¹, 0), Prod.ext ?_ h.symm⟩
      simp [turn, Circle.exp_zero]
  · intro x s
    exact ⟨(Circle.exp (s * (x.2.1 : ℂ).re))⁻¹, by simp [stabilizer, turn]⟩
  · apply notLF
    intro θ θ' hθ hθ' h
    have hc : ∀ φ, Real.cos φ ∈ Icc (-1 : ℝ) 1 :=
      fun φ => ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    have hg : ((Circle.exp (Real.cos θ))⁻¹, (1 : ℝ)) ∈ stabilizer (pth θ) := by
      rw [mem_stab_p]; simp
    rw [h, mem_stab_p] at hg
    simp only [one_mul] at hg
    have e : Circle.exp (Real.cos θ') = Circle.exp (Real.cos θ) := by
      rw [inv_mul_eq_one] at hg; exact hg.symm
    have := Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) (hc θ') (hc θ) e
    exact (Real.injOn_cos hθ' hθ this).symm

end OMAProofMo428833

theorem OMA.solution : type_of% @OMA.S_mo_428833.main := OMAProofMo428833.solution_aux
