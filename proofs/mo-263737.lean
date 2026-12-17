import OMAStatements.S_mo_263737

open OMA.S_mo_263737

namespace OMA.P_mo_263737

variable {S : SpaceCat} {C : InftyCat S} {i : FullSubCat C}
  {PC : PShCat S C} {PD : PShCat S i.D} {K : KanTriple i PC PD}
  {τ : GrothendieckTopology C} {τD : GrothendieckTopology i.D}

theorem sieve_eq {c : C.Obj} {R T : Sieve C c}
    (h : ∀ {x} (f : C.hHom x c), R.mem f ↔ T.mem f) : R = T := by
  cases R with
  | mk rm rc =>
    cases T with
    | mk tm tc =>
      have he : @rm = @tm := by
        funext x f
        exact propext (h f)
      cases he
      rfl

theorem cover_mono {c : C.Obj} {R T : Sieve C c}
    (hR : τ.IsCovering c R) (h : ∀ {x} (f : C.hHom x c), R.mem f → T.mem f) :
    τ.IsCovering c T := by
  apply τ.covering_trans R T hR
  intro x f hf
  have he : pullbackSieve f T = maximalSieve C x := by
    apply sieve_eq
    intro y g
    exact ⟨fun _ => trivial, fun _ => T.closed g (h f hf)⟩
  rw [he]
  exact τ.covering_max x

theorem gen_map {d e : i.D.Obj} (R : Sieve i.D d) (f : i.D.hHom e d) :
    (generatedSieve i R).mem (i.mapH f) ↔ R.mem f := by
  constructor
  · rintro ⟨a, g, r, hr, hh⟩
    have hm : i.mapH f = i.mapH (i.D.hcomp r (i.preimageH g)) := by
      rwa [i.mapH_comp, i.mapH_preimageH]
    have he : f = i.D.hcomp r (i.preimageH g) := by
      simpa only [i.preimageH_mapH] using congrArg i.preimageH hm
    rw [he]
    exact R.closed _ hr
  · intro hf
    exact ⟨e, C.hid _, f, hf, (C.hid_right _).symm⟩

theorem cover_lift (hd : IsCoveringDense i τ) {c : C.Obj} {R T : Sieve C c}
    (hR : τ.IsCovering c R)
    (h : ∀ (d : i.D.Obj) (f : C.hHom (i.obj d) c), R.mem f → T.mem f) :
    τ.IsCovering c T := by
  apply τ.covering_trans R T hR
  intro x f hf
  apply cover_mono (hd x)
  rintro y g ⟨d, k, j, rfl⟩
  exact Eq.mpr (congrArg T.mem (C.hassoc f j k)) (T.closed k (h d _ (R.closed j hf)))

theorem cover_restrict (hd : IsCoveringDense i τ) {d : i.D.Obj}
    (R : Sieve C (i.obj d)) (hR : τ.IsCovering (i.obj d) R) :
    InducedCovering i τ d (restrictedSieve i R) := by
  apply cover_lift hd hR
  intro e f hf
  have he : i.mapH (i.preimageH (d1 := e) (d2 := d) f) = f := i.mapH_preimageH f
  refine ⟨e, C.hid _, i.preimageH f, ?_, by rw [C.hid_right, he]⟩
  change R.mem (i.mapH (i.preimageH f))
  rwa [he]

def induced (hd : IsCoveringDense i τ) : GrothendieckTopology i.D where
  IsCovering := InducedCovering i τ
  covering_max d := by
    apply cover_mono (τ.covering_max (i.obj d))
    intro x f _
    exact ⟨d, f, i.D.hid d, trivial, by rw [i.mapH_id, C.hid_left]⟩
  covering_pullback f R hR := by
    refine cover_lift hd (τ.covering_pullback (i.mapH f) _ hR) ?_
    intro e g hg
    have he : i.mapH (i.preimageH (d1 := e) g) = g := i.mapH_preimageH g
    refine ⟨e, C.hid _, i.preimageH g, ?_, by rw [C.hid_right, he]⟩
    apply (gen_map R _).mp
    rwa [i.mapH_comp, he]
  covering_trans R T hR h := by
    apply τ.covering_trans _ _ hR
    rintro x f ⟨e, g, r, hr, rfl⟩
    apply cover_mono (τ.covering_pullback g _ (h e r hr))
    rintro y j ⟨a, k, t, ht, he⟩
    exact ⟨a, k, i.D.hcomp r t, ht, by rw [← C.hassoc, he, C.hassoc, i.mapH_comp]⟩

theorem transfer {X Y Z W : S.Space} {f : S.Hom X Y} {g : S.Hom Y W}
    {h : S.Hom X Z} {k : S.Hom Z W} (e : S.comp g f = S.comp k h)
    (hf : S.IsEquiv f) (hg : S.IsEquiv g) (hk : S.IsEquiv k) : S.IsEquiv h :=
  S.equiv_of_comp_left (e ▸ S.equiv_comp hf hg) hk

theorem local_of_star (hd : IsLocallyKanDense K τ) {X Y : PC.Obj}
    (f : PC.Hom X Y) (hf : PShEquiv PD (K.iStarMap f)) : IsLocalEquiv PC τ f := by
  intro F hF
  have hX := K.epsBang_local_of_yoneda τ hd X F hF
  have hY := K.epsBang_local_of_yoneda τ hd Y F hF
  have hb := transfer (K.adjBang_nat_left (K.iStarMap f) F)
    (K.adjBang_equiv _ _) (hf _).1 (K.adjBang_equiv _ _)
  have he := congrArg (fun p => PC.precomp p F) (K.epsBang_nat f)
  rw [PC.precomp_comp, PC.precomp_comp] at he
  exact transfer he.symm hY hb hX

theorem comparison (hτ : ∀ d R, τD.IsCovering d R ↔ InducedCovering i τ d R)
    (hc : IsCoveringDense i τ) (hd : IsLocallyKanDense K τ) : SheafEquivalence K τ τD := by
  have hu (F : PC.Obj) (hF : IsSheaf PC τ F) (X : PC.Obj) :
      S.IsEquiv (PC.postcomp (K.etaLower F) X) :=
    transfer (K.mate_identity X F) (K.epsBang_local_of_yoneda τ hd X F hF)
      (K.adjBang_equiv _ _) (K.adjLower_equiv _ _)
  refine ⟨?_, ?_, ?_, fun G _ => K.epsLower_equiv G, ?_, ?_⟩
  · intro F hF d R hR
    have hg := hF _ _ ((hτ _ _).mp hR)
    have hf := local_of_star hd (K.sieveFactor R) (K.sieveFactor_iStar_equiv R) F hF
    have he := congrArg (fun p => PC.precomp p F) (K.sieveFactor_comm R)
    rw [PC.precomp_comp, PC.precomp_comp] at he
    have hb := S.equiv_of_comp_right (he ▸ S.equiv_comp hg hf) (K.yonedaComp_equiv d F).1
    exact S.equiv_of_comp_right
      ((K.adjBang_nat_left (PD.sieveIncl R) F).symm ▸ S.equiv_comp hb (K.adjBang_equiv _ _))
      (K.adjBang_equiv _ _)
  · intro G hG c R hR
    refine transfer (K.adjLower_nat_left (PC.sieveIncl R) G)
      (K.adjLower_equiv _ _) (K.sieve_pullback_descent c R G ?_) (K.adjLower_equiv _ _)
    intro d f
    exact hG _ _ ((hτ _ _).mpr (cover_restrict hc _ (τ.covering_pullback f R hR)))
  · intro F hF
    exact PC.yoneda_detects_equiv _ (fun c => hu F hF (PC.yoneda c))
  · intro F G _ hG
    rw [← K.iStarMapSpace_eq]
    exact S.equiv_comp (hu G hG F) (K.adjLower_equiv _ _)
  · intro F G _ _
    exact S.equiv_of_comp_left (K.iLowerMapSpace_eq F G ▸ (K.epsLower_equiv F G).1)
      (K.adjLower_equiv _ _)

theorem necessary (h : SheafEquivalence K τ τD) : IsLocallyKanDense K τ := by
  intro c F hF
  exact transfer (K.mate_identity _ _).symm ((h.unit_equiv F hF _).2)
    (K.adjLower_equiv _ _) (K.adjBang_equiv _ _)

theorem automatic (h : IsHypercompleteDescent K τ) : IsLocallyKanDense K τ := by
  intro c
  apply h
  intro Z
  have hp := congrArg (fun f => PD.precomp f Z) (K.triangle_bang (PC.yoneda c))
  have hq := congrArg (fun f => PD.postcomp f Z) (K.triangle_bang (PC.yoneda c))
  rw [PD.precomp_comp, PD.precomp_id] at hp
  rw [PD.postcomp_comp, PD.postcomp_id] at hq
  exact ⟨S.equiv_of_comp_left (hp.symm ▸ S.equiv_id _) (K.etaBang_equiv _ Z).1,
    S.equiv_of_comp_right (hq.symm ▸ S.equiv_id _) (K.etaBang_equiv _ Z).2⟩

def oneSpace : SpaceCat where
  Space := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  IsEquiv _ := True
  equiv_id _ := trivial
  equiv_comp _ _ := trivial
  equiv_of_comp_right _ _ := trivial
  equiv_of_comp_left _ _ := trivial

def unitCat (α : Type) : InftyCat oneSpace where
  Obj := α
  hHom _ _ := PUnit
  hid _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  hid_left _ := Subsingleton.elim _ _
  hid_right _ := Subsingleton.elim _ _
  hassoc _ _ _ := rfl
  Map _ _ := PUnit.unit

def sub : FullSubCat (unitCat Bool) where
  D := unitCat PUnit
  obj _ := false
  mapH f := f
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  preimageH f := f
  mapH_preimageH _ := rfl
  preimageH_mapH _ := rfl
  mapSpace _ _ := PUnit.unit
  mapSpace_equiv _ _ := trivial

def allCover (C : InftyCat S) : GrothendieckTopology C where
  IsCovering _ _ := True
  covering_max _ := trivial
  covering_pullback _ _ _ := trivial
  covering_trans _ _ _ _ := trivial

def unitPSh (C : InftyCat oneSpace) : PShCat oneSpace C where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  Map _ _ := PUnit.unit
  precomp _ _ := PUnit.unit
  postcomp _ _ := PUnit.unit
  precomp_id _ _ := rfl
  precomp_comp _ _ _ := rfl
  postcomp_id _ _ := rfl
  postcomp_comp _ _ _ := rfl
  yoneda _ := PUnit.unit
  sieveObj _ := PUnit.unit
  sieveIncl _ := PUnit.unit
  yoneda_detects_equiv _ _ _ := ⟨trivial, trivial⟩

def unitKan : KanTriple sub (unitPSh _) (unitPSh _) where
  iBang _ := PUnit.unit
  iStar _ := PUnit.unit
  iLower _ := PUnit.unit
  iBangMap _ := PUnit.unit
  iStarMap _ := PUnit.unit
  iLowerMap _ := PUnit.unit
  iStarMapSpace _ _ := PUnit.unit
  iLowerMapSpace _ _ := PUnit.unit
  adjBang _ _ := PUnit.unit
  adjBang_equiv _ _ := trivial
  adjBang_nat_left _ _ := rfl
  etaBang _ := PUnit.unit
  epsBang _ := PUnit.unit
  epsBang_nat _ := rfl
  triangle_bang _ := rfl
  adjLower _ _ := PUnit.unit
  adjLower_equiv _ _ := trivial
  adjLower_nat_left _ _ := rfl
  etaLower _ := PUnit.unit
  epsLower _ := PUnit.unit
  etaBang_equiv _ _ := ⟨trivial, trivial⟩
  epsLower_equiv _ _ := ⟨trivial, trivial⟩
  iStarMapSpace_eq _ _ := rfl
  iLowerMapSpace_eq _ _ := rfl
  mate_identity _ _ := rfl
  sieve_pullback_descent _ _ _ _ := trivial
  yonedaComp _ := PUnit.unit
  yonedaComp_equiv _ _ := ⟨trivial, trivial⟩
  sieveFactor _ := PUnit.unit
  sieveFactor_comm _ := rfl
  sieveFactor_iStar_equiv _ _ := ⟨trivial, trivial⟩
  epsBang_local_of_yoneda _ _ _ _ _ := trivial

end OMA.P_mo_263737

open OMA.P_mo_263737

theorem OMA.solution : type_of% @OMA.S_mo_263737.main := by
  refine ⟨fun S C i τ h => ⟨induced h, fun _ _ => Iff.rfl⟩,
    fun S C i τ PC PD K τD => comparison,
    fun S C i τ PC PD K τD => necessary,
    fun S C i τ PC PD K τD ht hc hh => ⟨automatic hh, comparison ht hc (automatic hh)⟩,
    oneSpace, unitCat Bool, sub, allCover _, unitPSh _, unitPSh _, unitKan, ?_⟩
  exact ⟨⟨true, fun _ h => Bool.noConfusion h⟩, fun _ => trivial, fun _ _ _ => trivial⟩
