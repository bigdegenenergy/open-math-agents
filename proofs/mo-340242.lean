import OMAStatements.S_mo_340242

open OMA.S_mo_340242

namespace OMA.P_mo_340242

variable {E : EtSiteData} {G : AbelianSchemeData E}

theorem sections_injective (T : EtaleGTorsor G) {V : E.Obj} (x y : T.Sect V)
    (h : T.toGen x = T.toGen y) : x = y := by
  obtain ⟨a, ha⟩ := T.act_surj x y
  have hact : T.genAct (T.toGen x) (G.toGen a) =
      T.genAct (T.toGen x) (G.toGen (G.one (V := V))) := by
    rw [← T.toGen_act, ha, G.toGen_one, T.genAct_one, h]
  have haone : a = G.one := G.toGen_inj (T.genAct_inj (T.toGen x) hact)
  rw [haone, T.act_one] at ha
  exact ha

theorem generic_cover_injective (T : EtaleGTorsor G) {U V : E.Obj}
    (u : E.Hom U V) (hu : E.isEtaleCover u) (x y : T.GenSect V)
    (h : T.genRes u x = T.genRes u y) : x = y := by
  obtain ⟨g, hg⟩ := T.genAct_surj x y
  have hact : T.genAct (T.genRes u x) (G.genRes u g) =
      T.genAct (T.genRes u x) G.genOne := by
    rw [← T.genAct_nat, hg, T.genAct_one, h]
  have hres := T.genAct_inj (T.genRes u x) hact
  obtain ⟨a, ha⟩ := G.weil_ext g
  have hlocal : G.res u a = G.res u G.one := by
    apply G.toGen_inj
    rw [G.res_one, G.toGen_one, ← G.toGen_nat, ha]
    exact hres
  have haone := G.res_etale_inj u hu hlocal
  rw [← ha, haone, G.toGen_one, T.genAct_one] at hg
  exact hg

theorem extend (T : EtaleGTorsor G) (V : E.Obj) (x : T.GenSect V) :
    ∃ s : T.Sect V, T.toGen s = x ∧ ∀ s' : T.Sect V, T.toGen s' = x → s' = s := by
  obtain ⟨U, u, hu, ⟨t⟩⟩ := T.etale_nonempty
  obtain ⟨P, p, q, _, hq⟩ := E.etale_pullback u (E.toBase V) hu
  obtain ⟨g, hg⟩ := T.genAct_surj (T.toGen (T.res p t)) (T.genRes q x)
  obtain ⟨a, ha⟩ := G.weil_ext g
  let s := T.act (T.res p t) a
  have hs : T.toGen s = T.genRes q x := by
    dsimp [s]
    rw [T.toGen_act, ha, hg]
  obtain ⟨z, hz⟩ := T.sheaf_glue q s hq (by
    intro W p₁ p₂ hp
    apply sections_injective T
    simp only [← T.toGen_nat, hs, T.genRes_comp, hp])
  have he : T.toGen z = x := by
    apply generic_cover_injective T q hq
    rw [T.toGen_nat, hz, hs]
  exact ⟨z, he, fun z' hz' => sections_injective T z' z (hz'.trans he.symm)⟩

end OMA.P_mo_340242

open OMA.P_mo_340242

theorem OMA.solution : type_of% @OMA.S_mo_340242.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G T
    refine ⟨fun V => sections_injective T, extend T, ?_⟩
    constructor
    · rintro ⟨s⟩
      exact ⟨T.toGen s⟩
    · rintro ⟨x⟩
      obtain ⟨s, _, _⟩ := extend T E.base x
      exact ⟨s⟩
  · intro E G T₁ T₂ φ
    refine ⟨fun V x => extend T₂ V (φ.map (T₁.toGen x)), ?_, ?_, ?_⟩
    · intro V y
      obtain ⟨U, u, hu, ⟨t⟩⟩ := T₁.etale_nonempty
      obtain ⟨P, p, q, _, hq⟩ := E.etale_pullback u (E.toBase V) hu
      let x₀ := T₁.toGen (T₁.res p t)
      have hinj (W : E.Obj) (a b : T₁.GenSect W) (h : φ.map a = φ.map b) : a = b := by
        obtain ⟨g, hg⟩ := T₁.genAct_surj a b
        have hact : T₂.genAct (φ.map a) g = T₂.genAct (φ.map a) G.genOne := by
          rw [← φ.map_act, hg, T₂.genAct_one, h]
        rw [T₂.genAct_inj (φ.map a) hact, T₁.genAct_one] at hg
        exact hg
      obtain ⟨g, hg⟩ := T₂.genAct_surj (φ.map x₀) (T₂.genRes q (T₂.toGen y))
      obtain ⟨s, hs, _⟩ := extend T₁ P (T₁.genAct x₀ g)
      have he : φ.map (T₁.toGen s) = T₂.genRes q (T₂.toGen y) := by
        rw [hs, φ.map_act, hg]
      obtain ⟨x, hx⟩ := T₁.sheaf_glue q s hq (by
        intro W p₁ p₂ hp
        apply sections_injective T₁
        apply hinj
        simp only [← T₁.toGen_nat, φ.map_nat, he, T₂.genRes_comp, hp])
      have hxy : T₂.toGen y = φ.map (T₁.toGen x) := by
        apply generic_cover_injective T₂ q hq
        rw [← φ.map_nat, T₁.toGen_nat, hx, he]
      exact ⟨x, hxy, fun x' h' => sections_injective T₁ x' x (hinj V _ _ (h'.symm.trans hxy))⟩
    · intro U V f x y h
      rw [← T₂.toGen_nat, ← T₁.toGen_nat, h, φ.map_nat]
    · intro V x y a h
      rw [T₂.toGen_act, T₁.toGen_act, φ.map_act, h]
  · intro A a ha
    refine ⟨⟨fun _ => A.one⟩, ?_⟩
    rintro ⟨f, hf, hg⟩
    apply ha
    have h := congrArg (A.mul (A.inv (f false))) ((hf false true).trans hg)
    rw [← A.mul_assoc, A.inv_mul, A.one_mul] at h
    exact h.symm
