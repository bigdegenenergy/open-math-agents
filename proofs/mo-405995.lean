import OMAStatements.S_mo_405995

open OMA.S_mo_405995
open Set CategoryTheory Opposite Limits

namespace OMA.P_mo_405995

lemma denseD : Dense dyadicTimes := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ)<2)
  let b : ℝ := 2^k
  have hb : 0 < b := by positivity
  have hbr : 1 < b*r := (div_lt_iff₀ hr).mp hk
  let m := ⌊(x:ℝ)*b⌋₊
  have hm : (m:ℝ) ≤ (x:ℝ)*b := Nat.floor_le (mul_nonneg x.2.1 hb.le)
  have hm' : (x:ℝ)*b < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hle : (m:ℝ)/b ≤ (x:ℝ) := (div_le_iff₀ hb).mpr hm
  let y : unitInterval := ⟨(m:ℝ)/b, div_nonneg (Nat.cast_nonneg _) hb.le, hle.trans x.2.2⟩
  refine ⟨y, ?_, ⟨k,m,rfl⟩⟩
  change |(m:ℝ)/b - (x:ℝ)| < r
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have hh : (x:ℝ)-r < (m:ℝ)/b := (lt_div_iff₀ hb).mpr (by nlinarith)
  linarith

noncomputable def pack {n : ℕ} {S : CompHaus.{0}} (u : Samples n S) :
    (sampleSheaf n).obj.obj (op S) :=
  ⟨fun s => ⟨fun t => u t s⟩, continuous_uliftUp.comp (continuous_pi fun t => (u t).continuous)⟩

lemma pack_get {n : ℕ} {S : CompHaus.{0}} (a : (sampleSheaf n).obj.obj (op S)) :
    pack (getSamples a) = a := by
  apply ContinuousMap.ext
  intro s
  rfl

lemma get_pack {n : ℕ} {S : CompHaus.{0}} (u : Samples n S) :
    getSamples (pack u) = u := by
  funext t
  ext s i
  rfl

lemma grid_bij (n : ℕ) (S : CompHaus.{0}) :
    Function.Bijective (restrictToGrids n S ∘ getSamples (n := n) (S := S)) := by
  classical
  let lev (t : dyadicTimes) : ℕ := t.2.choose
  let inc (t : dyadicTimes) : Grid (lev t) := ⟨t,t.2.choose_spec⟩
  constructor
  · intro a b hab
    rw [← pack_get a, ← pack_get b]
    congr 1
    funext t
    exact congrArg (fun g : GridSystem n S => g.1 (lev t) (inc t)) hab
  · intro g
    refine ⟨pack (fun t => g.1 (lev t) (inc t)), ?_⟩
    change restrictToGrids n S (getSamples (pack _)) = g
    rw [get_pack]
    apply Subtype.ext
    funext d t
    change g.1 (lev t.1) (inc t.1) = g.1 d t
    let e := max (lev t.1) d
    have h₁ := g.2 _ e (le_max_left (lev t.1) d) (inc t.1)
    have h₂ := g.2 _ e (le_max_right (lev t.1) d) t
    exact h₁.symm.trans h₂

lemma relationGeneric {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (n : ℕ) (u v : dyadicTimes → C(X, Values n)) :
    (∃ H : C(X, C(unitInterval, Values n)), ∀ s (t : dyadicTimes),
      H s t = u t s - v t s) ↔ UniformContinuous (fun t => u t - v t) := by
  constructor
  · rintro ⟨H,hH⟩
    let F : C(unitInterval × X, Values n) :=
      ⟨fun p => H p.2 p.1, H.uncurry.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    have hF := CompactSpace.uniformContinuous_of_continuous F.curry.continuous
    have hc := hF.comp (uniformContinuous_subtype_val (p := dyadicTimes))
    have he : (fun t => u t-v t) = F.curry ∘ Subtype.val := by
      funext t
      ext s i
      exact congrFun (hH s t).symm i
    rw [he]
    exact hc
  · intro h
    let f : dyadicTimes → C(X, Values n) := fun t => u t-v t
    letI : WeaklyLocallyCompactSpace X := by infer_instance
    letI : CompactlyCoherentSpace X := CompactlyCoherentSpace.of_weaklyLocallyCompactSpace
    letI : CompleteSpace C(X, Values n) := ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace
    letI : LocallyCompactSpace X := WeaklyLocallyCompactSpace.locallyCompactSpace
    let F : C(unitInterval, C(X, Values n)) :=
      ⟨denseD.extend f, (denseD.uniformContinuous_extend h).continuous⟩
    let G : C(X × unitInterval, Values n) :=
      ⟨fun p => F p.2 p.1, F.uncurry.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    refine ⟨G.curry, fun s t => ?_⟩
    change F t.1 s = (u t - v t) s
    exact congrArg (fun a : C(X, Values n) => a s) (denseD.extend_of_ind h t)

lemma relation (n : ℕ) (S : CompHaus.{0}) (u v : Samples n S) :
    PathRelation n S u v ↔ ModulusRelation n S u v := by
  letI : CompactSpace S := S.is_compact
  letI : T2Space S := S.is_hausdorff
  exact relationGeneric n u v

lemma surjQ (n : ℕ) (S : CompHaus.{0}ᵒᵖ) :
    Function.Surjective ((modulusQuotientMap n).app S) := by
  rintro ⟨x⟩
  induction x using Quotient.inductionOn with
  | h u =>
    refine ⟨pack u, ?_⟩
    change (ULift.up (Quotient.mk _ (getSamples (pack u)))) = _
    rw [get_pack]

lemma coeq (n : ℕ) : (projection n).hom ≫ modulusQuotientMap n =
    (translation n).hom ≫ modulusQuotientMap n := by
  ext S a
  change ULift.up (Quotient.mk (modulusSetoid n S.unop) _) = ULift.up (Quotient.mk _ _)
  congr 1
  apply Quotient.sound
  apply (relation n S.unop _ _).mp
  change C(S.unop, ULift.{1} (SampleValues n × Paths n)) at a
  refine ⟨⟨fun s => -(a s).down.2, (continuous_snd.comp (continuous_uliftDown.comp a.continuous)).neg⟩, ?_⟩
  intro s t
  change -(a s).down.2 t = (a s).down.1 t - ((a s).down.1 t + (a s).down.2 t)
  abel

noncomputable def descFun (n : ℕ) (c : Cofork (projection n) (translation n))
    (S : CompHaus.{0}ᵒᵖ) (x : (modulusPresheaf n).obj S) : c.pt.obj.obj S :=
  Quotient.lift (fun u => c.π.hom.app S (pack u)) (by
    intro u v huv
    obtain ⟨H,hH⟩ := (relation n S.unop u v).mpr huv
    let a : (actionSheaf n).obj.obj S :=
      ⟨fun s => ⟨(fun t => v t s, H s)⟩,
        continuous_uliftUp.comp ((continuous_pi fun t => (v t).continuous).prodMk H.continuous)⟩
    have hp : (projection n).hom.app S a = pack v := rfl
    have ht : (translation n).hom.app S a = pack u := by
      apply ContinuousMap.ext
      intro s
      apply ULift.ext
      funext t
      change v t s + H s t = u t s
      have hh := hH (show S.unop from s) t
      calc
        _ = v t s + (u t s - v t s) := congrArg (fun z => v t s + z) hh
        _ = _ := by abel
    have he := congrArg (fun f : actionSheaf n ⟶ c.pt => f.hom.app S a) c.condition
    change c.π.hom.app S ((projection n).hom.app S a) =
      c.π.hom.app S ((translation n).hom.app S a) at he
    rw [hp,ht] at he
    exact he.symm) x.down

noncomputable def descP (n : ℕ) (c : Cofork (projection n) (translation n)) :
    modulusPresheaf n ⟶ c.pt.obj where
  app S := ↾descFun n c S
  naturality S T f := by
    ext x
    rcases surjQ n S x with ⟨a,rfl⟩
    have h := NatTrans.naturality (modulusQuotientMap n) f
    have ha := congrArg (fun g => g a) h
    change (modulusQuotientMap n).app T ((sampleSheaf n).obj.map f a) =
      (modulusPresheaf n).map f ((modulusQuotientMap n).app S a) at ha
    change descFun n c T ((modulusPresheaf n).map f ((modulusQuotientMap n).app S a)) =
      c.pt.obj.map f (descFun n c S ((modulusQuotientMap n).app S a))
    rw [← ha]
    change c.π.hom.app T (pack (getSamples ((sampleSheaf n).obj.map f a))) =
      c.pt.obj.map f (c.π.hom.app S (pack (getSamples a)))
    rw [pack_get,pack_get]
    exact congrArg (fun g => g a) (c.π.hom.naturality f)

lemma facP (n : ℕ) (c : Cofork (projection n) (translation n)) :
    modulusQuotientMap n ≫ descP n c = c.π.hom := by
  ext S a
  change c.π.hom.app S (pack (getSamples a)) = _
  rw [pack_get]
  rfl

end OMA.P_mo_405995

open OMA.P_mo_405995

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_405995.main := by
  intro n
  refine ⟨grid_bij n, relation n, ?_⟩
  have h : projection n ≫ quotientMap n = translation n ≫ quotientMap n := by
    apply Sheaf.hom_ext
    change (projection n).hom ≫ (modulusQuotientMap n ≫ _) =
      (translation n).hom ≫ (modulusQuotientMap n ≫ _)
    rw [← Category.assoc, ← Category.assoc, coeq]
  refine ⟨h, ⟨Cofork.IsColimit.mk _ (fun c => ⟨sheafifyLift _ (descP n c) c.pt.property⟩) ?_ ?_⟩⟩
  · intro c
    apply Sheaf.hom_ext
    change (modulusQuotientMap n ≫ toSheafify _ _) ≫ sheafifyLift _ _ _ = _
    rw [Category.assoc, toSheafify_sheafifyLift, facP]
  · intro c m hm
    apply Sheaf.hom_ext
    apply sheafifyLift_unique
    ext S x
    rcases surjQ n S x with ⟨a,rfl⟩
    have ha := congrArg (fun f : sampleSheaf n ⟶ c.pt => f.hom.app S a) hm
    change m.hom.app S ((toSheafify (coherentTopology CompHaus) (modulusPresheaf n)).app S ((modulusQuotientMap n).app S a)) =
      c.π.hom.app S a at ha
    change _ = c.π.hom.app S (pack (getSamples a))
    rw [pack_get]
    exact ha
