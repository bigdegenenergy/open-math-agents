import OMAStatements.S_mo_335719

open OMA.S_mo_335719

namespace OMA.P_mo_335719

theorem cs_transport {H : FiniteLengthHeart} {M M' : H.Obj} {l : List H.Obj}
    (hc : CompSeries H M l) (hi : H.Iso M M') : CompSeries H M' l := by
  cases hc with
  | nil h => exact CompSeries.nil (H.isZero_iso hi h)
  | cons hS hses hA =>
    exact CompSeries.cons hS (H.ses_iso (H.iso_refl _) hi (H.iso_refl _) hses) hA

theorem simple_iso {H : FiniteLengthHeart} {S S' : H.Obj}
    (hS : IsSimple H S) (hi : H.Iso S S') : IsSimple H S' := by
  refine ⟨fun h => hS.1 (H.isZero_iso (H.iso_symm hi) h), fun A C h => ?_⟩
  exact hS.2 A C (H.ses_iso (H.iso_refl _) (H.iso_symm hi) (H.iso_refl _) h)

theorem cs_simple {H : FiniteLengthHeart} {M : H.Obj} {l : List H.Obj}
    (hc : CompSeries H M l) : ∀ S, S ∈ l → IsSimple H S := by
  induction hc with
  | nil h => intro S hS; cases hS
  | cons hS hses hA ih =>
    intro S' hm
    rcases List.mem_cons.1 hm with h | h
    · subst h; exact hS
    · exact ih S' h

theorem subquot_simple {D : PerverseDerived} {K : D.DObj} {S : D.heart.Obj}
    (h : IsPervSubquot D K S) : IsSimple D.heart S := by
  obtain ⟨k, l, hc, S', hm, hi⟩ := h
  exact simple_iso (cs_simple hc S' hm) hi

theorem cs_map {H1 H2 : FiniteLengthHeart} (G : H1.Obj → H2.Obj)
    (hzero : ∀ M, H1.IsZero M → H2.IsZero (G M))
    (hex : ∀ {A B C}, H1.SES A B C → H2.SES (G A) (G B) (G C))
    (hsimp : ∀ S, IsSimple H1 S → ¬ H2.IsZero (G S) → IsSimple H2 (G S))
    {M : H1.Obj} {l : List H1.Obj} (hc : CompSeries H1 M l) :
    ∃ l', CompSeries H2 (G M) l' ∧
      ∀ T, HasFactor H2 l' T ↔ ∃ S, S ∈ l ∧ ¬ H2.IsZero (G S) ∧ H2.Iso (G S) T := by
  induction hc with
  | nil h =>
    refine ⟨[], CompSeries.nil (hzero _ h), fun T => ?_⟩
    constructor
    · rintro ⟨S', hm, _⟩; cases hm
    · rintro ⟨S, hm, _⟩; cases hm
  | @cons A M S l hS hses hA ih =>
    obtain ⟨l', hc', hf'⟩ := ih
    by_cases hz : H2.IsZero (G S)
    · have hi : H2.Iso (G A) (G M) := H2.ses_zero_right (hex hses) hz
      refine ⟨l', cs_transport hc' hi, fun T => ?_⟩
      rw [hf' T]
      constructor
      · rintro ⟨S0, hm, h1, h2⟩
        exact ⟨S0, List.mem_cons_of_mem _ hm, h1, h2⟩
      · rintro ⟨S0, hm, h1, h2⟩
        rcases List.mem_cons.1 hm with h | h
        · subst h; exact absurd hz h1
        · exact ⟨S0, h, h1, h2⟩
    · refine ⟨G S :: l', CompSeries.cons (hsimp S hS hz) (hex hses) hc', fun T => ?_⟩
      constructor
      · rintro ⟨T', hm, hi⟩
        rcases List.mem_cons.1 hm with h | h
        · subst h; exact ⟨S, List.mem_cons_self, hz, hi⟩
        · obtain ⟨S0, hm0, h1, h2⟩ := (hf' T).1 ⟨T', h, hi⟩
          exact ⟨S0, List.mem_cons_of_mem _ hm0, h1, h2⟩
      · rintro ⟨S0, hm, h1, h2⟩
        rcases List.mem_cons.1 hm with h | h
        · subst h; exact ⟨G S0, List.mem_cons_self, h2⟩
        · obtain ⟨T', hm', hi⟩ := (hf' T).2 ⟨S0, h, h1, h2⟩
          exact ⟨T', List.mem_cons_of_mem _ hm', hi⟩

theorem transfer {DX DY : PerverseDerived} (G : DX.heart.Obj → DY.heart.Obj)
    (GD : DX.DObj → DY.DObj)
    (ht : ∀ k K, DY.heart.Iso (G (DX.pH k K)) (DY.pH k (GD K)))
    (hiso : ∀ {A B}, DX.heart.Iso A B → DY.heart.Iso (G A) (G B))
    (hzero : ∀ M, DX.heart.IsZero M → DY.heart.IsZero (G M))
    (hex : ∀ {A B C}, DX.heart.SES A B C → DY.heart.SES (G A) (G B) (G C))
    (hsimp : ∀ S, IsSimple DX.heart S → ¬ DY.heart.IsZero (G S) → IsSimple DY.heart (G S))
    (K : DX.DObj) :
    (∀ S, IsPervSubquot DX K S → ¬ DY.heart.IsZero (G S) → IsPervSubquot DY (GD K) (G S)) ∧
    (∀ T, IsPervSubquot DY (GD K) T →
      ∃ S, IsPervSubquot DX K S ∧ ¬ DY.heart.IsZero (G S) ∧ DY.heart.Iso (G S) T) := by
  constructor
  · rintro S ⟨k, l, hc, S', hm, hi⟩ hz
    obtain ⟨l', hc', hf'⟩ := cs_map G hzero hex hsimp hc
    refine ⟨k, l', cs_transport hc' (ht k K), ?_⟩
    have hGi : DY.heart.Iso (G S') (G S) := hiso hi
    have hz' : ¬ DY.heart.IsZero (G S') :=
      fun h => hz (DY.heart.isZero_iso hGi h)
    exact (hf' (G S)).2 ⟨S', hm, hz', hGi⟩
  · rintro T ⟨k, l, hc, hf⟩
    obtain ⟨l0, hc0⟩ := DX.finiteLength.1 (DX.pH k K)
    obtain ⟨l', hc', hf'⟩ := cs_map G hzero hex hsimp hc0
    have hc'' := cs_transport hc' (ht k K)
    have h1 := (DY.finiteLength.2 _ _ _ hc hc'' T).1 hf
    obtain ⟨S, hm, hz, hi⟩ := (hf' T).1 h1
    exact ⟨S, ⟨k, l0, hc0, S, hm, DX.heart.iso_refl S⟩, hz, hi⟩

end OMA.P_mo_335719

open OMA.P_mo_335719 in
theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  constructor
  · intro DX DU R K
    have hzero : ∀ M, DX.heart.IsZero M → DU.heart.IsZero (R.jStar M) :=
      fun M h => (R.zero_iff_supp M).2 (R.supp_of_zero M h)
    have hsimp : ∀ S, IsSimple DX.heart S → ¬ DU.heart.IsZero (R.jStar S) →
        IsSimple DU.heart (R.jStar S) := by
      intro S hS hz
      refine ⟨hz, fun A' C' h => ?_⟩
      obtain ⟨A, C, hs, hA, hC⟩ := R.lift_ses S A' C' h
      rcases hS.2 A C hs with h0 | h0
      · exact Or.inl (DU.heart.isZero_iso hA (hzero A h0))
      · exact Or.inr (DU.heart.isZero_iso hC (hzero C h0))
    obtain ⟨t1, t2⟩ := transfer R.jStar R.jStarD R.t_exact R.map_iso hzero R.exact hsimp K
    refine ⟨fun S _ => R.zero_iff_supp S, ?_, ?_, ?_⟩
    · intro S hS hns
      exact t1 S hS (fun h => hns ((R.zero_iff_supp S).1 h))
    · intro T hT
      obtain ⟨S, hS, hz, hi⟩ := t2 T hT
      exact ⟨S, hS, fun h => hz ((R.zero_iff_supp S).2 h), hi⟩
    · intro S₁ S₂ h1 h2 n1 n2
      exact ⟨fun h => R.ic_unique _ _ (subquot_simple h1) (subquot_simple h2) n1 n2 h,
        fun h => R.map_iso h⟩
  · intro DE DEd FT K
    have hsimp : ∀ S, IsSimple DE.heart S → ¬ DEd.heart.IsZero (FT.F S) →
        IsSimple DEd.heart (FT.F S) := by
      intro S hS hz
      refine ⟨hz, fun A' C' h => ?_⟩
      have h3 : DE.heart.SES (FT.Finv A') S (FT.Finv C') :=
        DE.heart.ses_iso (DE.heart.iso_refl _) (FT.Finv_F S) (DE.heart.iso_refl _)
          (FT.Finv_exact h)
      rcases hS.2 _ _ h3 with h0 | h0
      · exact Or.inl (DEd.heart.isZero_iso (FT.F_Finv A') (FT.F_zero _ h0))
      · exact Or.inr (DEd.heart.isZero_iso (FT.F_Finv C') (FT.F_zero _ h0))
    obtain ⟨t1, t2⟩ := transfer FT.F FT.F_D FT.t_exact FT.F_iso FT.F_zero FT.F_exact hsimp K
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      refine t1 S hS (fun h => (subquot_simple hS).1 ?_)
      exact DE.heart.isZero_iso (FT.Finv_F S) (FT.Finv_zero _ h)
    · intro T hT
      obtain ⟨S, hS, _, hi⟩ := t2 T hT
      exact ⟨S, hS, hi⟩
    · intro S₁ S₂ _ _
      exact ⟨fun h => DE.heart.iso_trans (DE.heart.iso_symm (FT.Finv_F S₁))
          (DE.heart.iso_trans (FT.Finv_iso h) (FT.Finv_F S₂)),
        fun h => FT.F_iso h⟩
