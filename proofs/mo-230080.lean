import OMAStatements.S_mo_230080

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_230080

namespace OMA.P_mo_230080

universe u

noncomputable section

variable {Z Y X : Scheme.{u}} {i : Z ⟶ Y} {p : X ⟶ Y}

def toAnchor (U : Neighborhood (inverseImage i p)) :
    U ⟶ (baseChange p).obj (Neighborhood.trivial i) where
  hom := pullback.lift (U.map ≫ p) U.map (by simp [Neighborhood.trivial])
  commBase := pullback.lift_snd _ _ _
  commCenter := by
    apply pullback.hom_ext
    · simp only [baseChange, baseChangedNeighborhood, Category.assoc, pullback.lift_fst]
      change U.sectionMap ≫ (U.map ≫ p) = pullback.fst i p ≫ i
      have h : U.sectionMap ≫ U.map = pullback.snd i p := U.square.w.trans (Category.id_comp _)
      rw [← Category.assoc, h, ← pullback.condition]
    · simp only [baseChange, baseChangedNeighborhood, Category.assoc, pullback.lift_snd]
      exact U.square.w.trans (Category.id_comp _)

lemma anchor_unique (U : Neighborhood (inverseImage i p))
    (f g : U ⟶ (baseChange p).obj (Neighborhood.trivial i)) : f = g := by
  apply Neighborhood.Hom.ext
  apply pullback.hom_ext
  · let V := Neighborhood.trivial i
    have first (h : U ⟶ (baseChange p).obj V) :
        h.hom ≫ pullback.fst V.map p = U.map ≫ p := by
      have hh : h.hom ≫ pullback.snd V.map p = U.map := h.commBase
      have hid : pullback.fst V.map p ≫ V.map = pullback.fst V.map p := Category.comp_id _
      have he := congrArg (fun k : ((baseChange p).obj V).obj ⟶ Y => h.hom ≫ k)
        (pullback.condition (f := V.map) (g := p))
      rw [hid, ← Category.assoc, hh] at he
      exact he
    exact (first f).trans (first g).symm
  · exact f.commBase.trans g.commBase.symm

abbrev atSource (U : Neighborhood (inverseImage i p)) : Stages i p :=
  ⟨U, Neighborhood.trivial i, toAnchor U⟩

abbrev atTarget (V : Neighborhood i) : Stages i p :=
  ⟨(baseChange p).obj V, V, 𝟙 _⟩

def sourceArrow {U W : Neighborhood (inverseImage i p)} (f : U ⟶ W) :
    atSource U ⟶ atSource W where
  left := f
  right := 𝟙 _
  w := anchor_unique _ _ _

def toSource (j : Stages i p) : j ⟶ atSource j.left where
  left := 𝟙 _
  right := Neighborhood.toTrivial j.right
  w := anchor_unique _ _ _

def toCommon (j : Stages i p) : j ⟶ atTarget (Neighborhood.trivial i) where
  left := j.hom ≫ (baseChange p).map (Neighborhood.toTrivial j.right)
  right := Neighborhood.toTrivial j.right
  w := by
    change (j.hom ≫ (baseChange p).map (Neighborhood.toTrivial j.right)) ≫ 𝟙 _ = _
    exact Category.comp_id _

abbrev recoverSourceCone (s : Cone (sourceStages i p)) :
    Cone (Neighborhood.forget (inverseImage i p)) where
  pt := s.pt
  π :=
    { app U := s.π.app (atSource U)
      naturality := by
        intro U W f
        have h := s.w (sourceArrow f)
        change s.π.app (atSource U) ≫ f.hom = s.π.app (atSource W) at h
        change 𝟙 s.pt ≫ s.π.app (atSource W) =
          s.π.app (atSource U) ≫ f.hom
        rw [Category.id_comp]
        exact h.symm }

lemma source_leg (s : Cone (sourceStages i p)) (j : Stages i p) :
    (recoverSourceCone s).π.app j.left = s.π.app j := by
  have h := s.w (toSource j)
  change s.π.app j ≫ 𝟙 _ = s.π.app (atSource j.left) at h
  exact h.symm.trans (Category.comp_id _)

lemma stage_first {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}}
    {t : T ⟶ yH.pt} {j k : Stages i p} (f : j ⟶ k) :
    (fiberStages yH t).map f ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (sourceStages i p).map f := by
  exact pullback.lift_fst _ _ _

lemma stage_second {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}}
    {t : T ⟶ yH.pt} {j k : Stages i p} (f : j ⟶ k) :
    (fiberStages yH t).map f ≫ pullback.snd _ _ = pullback.snd _ _ := by
  exact pullback.lift_snd _ _ _

abbrev componentSource {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}}
    {t : T ⟶ yH.pt} (s : Cone (fiberStages (p := p) yH t)) :
    Cone (sourceStages i p) where
  pt := s.pt
  π :=
    { app j := s.π.app j ≫ pullback.fst _ _
      naturality := by
        intro j k f
        change 𝟙 s.pt ≫ (s.π.app k ≫ pullback.fst _ _) =
          (s.π.app j ≫ pullback.fst _ _) ≫ (sourceStages i p).map f
        rw [Category.id_comp, ← s.w f, Category.assoc, stage_first]
        exact (Category.assoc _ _ _).symm }

def componentPoint {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}}
    {t : T ⟶ yH.pt} (s : Cone (fiberStages (p := p) yH t)) : s.pt ⟶ T :=
  s.π.app (atTarget (Neighborhood.trivial i)) ≫ pullback.snd _ _

lemma componentPoint_eq {yH : Cone (Neighborhood.forget i)} {T : Scheme.{u}}
    {t : T ⟶ yH.pt} (s : Cone (fiberStages (p := p) yH t)) (j : Stages i p) :
    componentPoint s = s.π.app j ≫ pullback.snd _ _ := by
  unfold componentPoint
  rw [← s.w (toCommon j), Category.assoc, stage_second]

lemma henselMap_leg (xH : Cone (Neighborhood.forget (inverseImage i p)))
    {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH) (V : Neighborhood i) :
    henselMap xH hy ≫ yH.π.app V =
      xH.π.app ((baseChange p).obj V) ≫ pullback.fst V.map p := by
  exact hy.fac (henselImageCone xH) V

lemma fiberCone_first (xH : Cone (Neighborhood.forget (inverseImage i p)))
    {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH)
    {T : Scheme.{u}} (t : T ⟶ yH.pt) (j : Stages i p) :
    (fiberCone xH hy t).π.app j ≫ pullback.fst _ _ =
      pullback.fst (henselMap xH hy) t ≫ xH.π.app j.left := by
  exact pullback.lift_fst _ _ _

lemma fiberCone_second (xH : Cone (Neighborhood.forget (inverseImage i p)))
    {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH)
    {T : Scheme.{u}} (t : T ⟶ yH.pt) (j : Stages i p) :
    (fiberCone xH hy t).π.app j ≫ pullback.snd _ _ =
      pullback.snd (henselMap xH hy) t := by
  exact pullback.lift_snd _ _ _

lemma fiberLiftCondition (xH : Cone (Neighborhood.forget (inverseImage i p)))
    (hx : IsLimit xH) {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH)
    {T : Scheme.{u}} (t : T ⟶ yH.pt) (s : Cone (fiberStages (p := p) yH t)) :
    hx.lift (recoverSourceCone (componentSource s)) ≫ henselMap xH hy =
      componentPoint s ≫ t := by
  apply hy.hom_ext
  intro V
  let j : Stages i p := atTarget V
  erw [Category.assoc, henselMap_leg, ← Category.assoc, hx.fac]
  change (recoverSourceCone (componentSource s)).π.app j.left ≫ pullback.fst V.map p =
    (componentPoint s ≫ t) ≫ yH.π.app V
  rw [source_leg (componentSource s) j, componentPoint_eq s j, Category.assoc]
  change (s.π.app j ≫ pullback.fst _ _) ≫ pullback.fst V.map p =
    (s.π.app j ≫ pullback.snd _ _) ≫ (t ≫ yH.π.app V)
  have h : (stageMap i p).app j = pullback.fst V.map p := by
    change 𝟙 _ ≫ pullback.fst V.map p = _
    simp
  let fst := pullback.fst ((stageMap i p).app j) (t ≫ yH.π.app j.right)
  let snd := pullback.snd ((stageMap i p).app j) (t ≫ yH.π.app j.right)
  have he : fst ≫ pullback.fst V.map p = snd ≫ (t ≫ yH.π.app V) :=
    (congrArg (fun g => fst ≫ g) h).symm.trans pullback.condition
  simpa only [Category.assoc] using congrArg (fun g => s.π.app j ≫ g) he

def fiberConeIsLimit (xH : Cone (Neighborhood.forget (inverseImage i p)))
    (hx : IsLimit xH) {yH : Cone (Neighborhood.forget i)} (hy : IsLimit yH)
    {T : Scheme.{u}} (t : T ⟶ yH.pt) : IsLimit (fiberCone xH hy t) where
  lift s := pullback.lift (hx.lift (recoverSourceCone (componentSource s)))
    (componentPoint s) (fiberLiftCondition xH hx hy t s)
  fac s j := by
    apply pullback.hom_ext
    · erw [Category.assoc, fiberCone_first, ← Category.assoc, pullback.lift_fst, hx.fac]
      exact source_leg (componentSource s) j
    · erw [Category.assoc, fiberCone_second, pullback.lift_snd]
      exact componentPoint_eq s j
  uniq s f hf := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
      apply hx.hom_ext
      intro U
      let j : Stages i p := atSource U
      erw [Category.assoc, hx.fac]
      change f ≫ pullback.fst _ _ ≫ xH.π.app j.left =
        s.π.app j ≫ pullback.fst _ _
      erw [← fiberCone_first xH hy t j, ← Category.assoc, hf j]
    · erw [pullback.lift_snd]
      let j : Stages i p := atTarget (Neighborhood.trivial i)
      change f ≫ pullback.snd _ _ = s.π.app j ≫ pullback.snd _ _
      erw [← fiberCone_second xH hy t j, ← Category.assoc, hf j]

end

end OMA.P_mo_230080

theorem OMA.solution : type_of% @OMA.S_mo_230080.main := by
  intro Z Y i _ xH yH hx hy y
  exact ⟨OMA.P_mo_230080.fiberConeIsLimit xH hx hy (yH.pt.fromSpecResidueField y)⟩
