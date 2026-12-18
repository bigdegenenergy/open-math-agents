import OMAStatements.S_mo_481851

open OMA.S_mo_481851

namespace OMA.P_mo_481851

universe u

lemma pulls_id {d : ℕ} {X : TopCat.{u}} (P : Principal d X) :
    Pulls P P (ContinuousMap.id X) := by
  refine ⟨ContinuousMap.id P.total, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · exact fun _ _ _ hp => hp
  · intro T a b hb
    exact ⟨b, hb, fun _ => rfl⟩

lemma pulls_comp {d : ℕ} {X Y Z : TopCat.{u}}
    {P : Principal d X} {Q : Principal d Y} {R : Principal d Z}
    {f : C(X, Y)} {g : C(Y, Z)} (hf : Pulls P Q f) (hg : Pulls Q R g) :
    Pulls P R (g.comp f) := by
  obtain ⟨F, FF, Fa, Fi, Fl⟩ := hf
  obtain ⟨G, GG, Ga, Gi, Gl⟩ := hg
  refine ⟨G.comp F, ?_, ?_, ?_, ?_⟩
  · intro p
    change R.proj (G (F p)) = g (f (P.proj p))
    rw [GG, FF]
  · intro p a
    change G (F (P.act p a)) = R.act (G (F p)) a
    rw [Fa, Ga]
  · intro p q hp hG
    exact Fi p q hp (Gi (F p) (F q) (by rw [FF, FF, hp]) hG)
  · intro T a b hab
    obtain ⟨c, hc, hGc⟩ := Gl T (f.comp a) b hab
    obtain ⟨e, he, hFe⟩ := Fl T a c hc
    refine ⟨e, he, fun t => ?_⟩
    change G (F (e t)) = b t
    rw [hFe, hGc]

lemma pulls_cancel {d : ℕ} {X Y Z : TopCat.{u}}
    {P : Principal d X} {Q : Principal d Y} {R : Principal d Z}
    {f : C(X, Y)} {g : C(Y, Z)} (hg : Pulls Q R g)
    (hfg : Pulls P R (g.comp f)) : Pulls P Q f := by
  obtain ⟨G, GG, Ga, Gi, Gl⟩ := hg
  obtain ⟨H, HH, Ha, Hi, Hl⟩ := hfg
  obtain ⟨F, FF, GF⟩ := Gl P.total (f.comp P.proj) H HH
  change (∀ p, Q.proj (F p) = f (P.proj p)) at FF
  refine ⟨F, FF, ?_, ?_, ?_⟩
  · intro p a
    apply Gi
    · rw [FF, Q.proj_act, FF, P.proj_act]
    · rw [GF, Ga, GF, Ha]
  · intro p q hproj hF
    exact Hi p q hproj (by rw [← GF p, ← GF q, hF])
  · intro T a b hab
    obtain ⟨c, hc, hH⟩ := Hl T a (G.comp b) (by
      intro t
      change R.proj (G (b t)) = g (f (a t))
      rw [GG, hab])
    refine ⟨c, hc, fun t => Gi _ _ ?_ ?_⟩
    · rw [FF, hc, hab]
    · exact (GF (c t)).trans (hH t)

end OMA.P_mo_481851

open OMA.P_mo_481851

theorem OMA.solution : type_of% @OMA.S_mo_481851.main := by
  intro d B Gr E V hB hB₂ hGr hGr₂ classE classV
  have classVG := classV Gr hGr hGr₂
  obtain ⟨h, hh⟩ := (classV B hB hB₂ E).1
  obtain ⟨k, hk⟩ := (classE Gr V).1
  have hl := ((classE B E).2 _ _ (pulls_comp hh hk)).mp (pulls_id E)
  have hr := ((classVG V).2 _ _ (pulls_comp hk hh)).mp (pulls_id V)
  have lift_left {X : TopCat} (f : C(X, B)) : (k.comp (h.comp f)).Homotopic f := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hl.comp (ContinuousMap.Homotopic.refl f)
  have lift_right {X : TopCat} (g : C(X, Gr)) : (h.comp (k.comp g)).Homotopic g := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      hr.comp (ContinuousMap.Homotopic.refl g)
  refine ⟨⟨h, k, hl, hr⟩, hh, hk, ?_, ?_⟩
  · intro X P
    obtain ⟨f, hf⟩ := (classE X P).1
    refine ⟨⟨h.comp f, pulls_comp hf hh⟩, ?_⟩
    intro g₀ g₁ hg₀
    have hg₀' := pulls_comp hg₀ hk
    constructor
    · intro hg₁
      have H := ((classE X P).2 _ _ hg₀').mp (pulls_comp hg₁ hk)
      exact (lift_right g₀).symm.trans
        (((ContinuousMap.Homotopic.refl h).comp H).trans (lift_right g₁))
    · intro H
      exact pulls_cancel hk (((classE X P).2 _ _ hg₀').mpr
        ((ContinuousMap.Homotopic.refl k).comp H))
  · intro X P f
    constructor
    · exact fun hf => pulls_comp hf hh
    · intro hf
      exact ((classE X P).2 _ _ (pulls_comp hf hk)).mpr (lift_left f)
