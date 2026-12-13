import OMAStatements.S_mo_224687
import Mathlib

open OMA.S_mo_224687

namespace OMA.P_mo_224687

variable {C : AbCat}

lemma eval_lift {M N : C.Obj} {d : Nat} (φ : Fin d → C.Hom M N)
    (c : Fin d → C.Hom M M) :
    ∃ a, C.comp (evalMor C φ) a = homSum C (fun i => C.comp (φ i) (c i)) := by
  induction d with
  | zero => exact ⟨C.zero _ _, C.zero_comp _⟩
  | succ d ih =>
    obtain ⟨b, hb⟩ := ih (fun i => φ i.succ) (fun i => c i.succ)
    let X := finPow C M d
    let x : C.Hom M (C.biproduct M X) := C.add (C.comp (C.inl M X) (c 0)) (C.comp (C.inr M X) b)
    have h₁ : C.comp (C.fst M X) x = c 0 := by
      dsimp [x]
      rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, C.fst_inl, C.fst_inr,
        C.id_comp, C.zero_comp, C.add_comm, C.zero_add]
    have h₂ : C.comp (C.snd M X) x = b := by
      dsimp [x]
      rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, C.snd_inl, C.snd_inr,
        C.id_comp, C.zero_comp, C.zero_add]
    let v : C.Hom X N := evalMor C (fun i => φ i.succ)
    refine ⟨x, ?_⟩
    change C.comp (C.add (C.comp (φ 0) (C.fst M X)) (C.comp v (C.snd M X))) x =
      C.add (C.comp (φ 0) (c 0)) (homSum C (fun i : Fin d => C.comp (φ i.succ) (c i.succ)))
    rw [C.add_comp, C.comp_assoc, C.comp_assoc, h₁, h₂]
    exact congrArg (C.add (C.comp (φ 0) (c 0))) hb

lemma pow_lift {M D N : C.Obj} {f : C.Hom D N}
    (h : ∀ a : C.Hom M N, ∃ b, C.comp f b = a)
    {d : Nat} (g : C.Hom (finPow C M d) N) : ∃ b, C.comp f b = g := by
  induction d with
  | zero => exact ⟨C.zero _ _, (C.comp_zero f).trans (C.from_zeroObj_unique g).symm⟩
  | succ d ih =>
    change C.Hom (C.biproduct M (finPow C M d)) N at g
    obtain ⟨a, ha⟩ := h (C.comp g (C.inl M _))
    obtain ⟨b, hb⟩ := ih (C.comp g (C.inr M _))
    refine ⟨C.add (C.comp a (C.fst M _)) (C.comp b (C.snd M _)), ?_⟩
    change C.comp f (C.add (C.comp a (C.fst M (finPow C M d)))
      (C.comp b (C.snd M (finPow C M d)))) = g
    rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, ha, hb,
      C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biproduct_id, C.comp_id]

lemma add_lift {M D N : C.Obj} {f : C.Hom D N}
    (h : ∀ a : C.Hom M N, ∃ b, C.comp f b = a)
    {W : C.Obj} (g : C.Hom W N) (hw : InAdd C M W) : ∃ b, C.comp f b = g := by
  obtain ⟨d, s, r, hr⟩ := hw
  obtain ⟨b, hb⟩ := pow_lift h (C.comp g r)
  exact ⟨C.comp b s, by rw [← C.comp_assoc, hb, C.comp_assoc, hr, C.comp_id]⟩

lemma ext_retract {X Y Z : C.Obj} (s : C.Hom Y Z) (r : C.Hom Z Y)
    (hrs : C.comp r s = C.id Y) (h : Ext1Vanishes C X Z) : Ext1Vanishes C X Y := by
  intro E u v huv
  obtain ⟨P, j, q, a, hj, ha, _, _⟩ := C.pushout_ses s huv
  obtain ⟨b, hb⟩ := h hj
  refine ⟨C.comp r (C.comp b a), ?_⟩
  rw [C.comp_assoc, C.comp_assoc, ha, ← C.comp_assoc b, hb, C.id_comp, hrs]

lemma ext_pow {M : C.Obj} (h : Ext1Vanishes C M M) (d : Nat) :
    Ext1Vanishes C M (finPow C M d) := by
  induction d with
  | zero =>
    change Ext1Vanishes C M C.zeroObj
    exact fun _ => ⟨C.zero _ _, (C.zero_comp _).trans (C.to_zeroObj_unique _).symm⟩
  | succ d ih =>
    change Ext1Vanishes C M (C.biproduct M (finPow C M d))
    intro E u v huv
    obtain ⟨P, j, q, a, hj, ha, _, _⟩ := C.pushout_ses (C.fst M _) huv
    obtain ⟨Q, k, t, b, hk, hb, _, _⟩ := C.pushout_ses (C.snd M _) huv
    obtain ⟨r, hr⟩ := h hj
    obtain ⟨s, hs⟩ := ih hk
    refine ⟨C.add (C.comp (C.inl M _) (C.comp r a))
      (C.comp (C.inr M _) (C.comp s b)), ?_⟩
    rw [C.add_comp]
    simp only [C.comp_assoc, ha, hb, ← C.comp_assoc r j, ← C.comp_assoc s k,
      hr, hs, C.id_comp, C.biproduct_id]

lemma ext_add {M Y : C.Obj} (h : Ext1Vanishes C M M) (hy : InAdd C M Y) :
    Ext1Vanishes C M Y := by
  obtain ⟨d, s, r, hr⟩ := hy
  exact ext_retract s r hr (ext_pow h d)

lemma retract_original {K B N E P : C.Obj} {i : C.Hom K B} {f : C.Hom B N}
    (hf : C.IsSES i f) {u : C.Hom K E} {j : C.Hom B P} {a : C.Hom E P}
    {p : C.Hom P N} (ha : C.comp a u = C.comp j i) (hp : C.comp p a = C.zero E N)
    (b : C.Hom P B) (hb : C.comp f b = p) (hj : C.comp b j = C.id B) :
    ∃ r, C.comp r u = C.id K := by
  obtain ⟨r, hr⟩ := C.ses_ker_univ hf (C.comp b a) (by rw [← C.comp_assoc, hb, hp])
  refine ⟨r, C.ses_mono hf _ _ ?_⟩
  rw [← C.comp_assoc, hr, C.comp_assoc, ha, ← C.comp_assoc, hj, C.id_comp, C.comp_id]

lemma rigid_kernel {M K B N : C.Obj} {i : C.Hom K B} {f : C.Hom B N}
    (h : Ext1Vanishes C M M) (hf : C.IsSES i f) (app : IsRightApprox C (InAdd C M) f) :
    Ext1Vanishes C M K := by
  intro E u v huv
  obtain ⟨P, j, q, a, hj, ha, _, univ⟩ := C.pushout_ses i huv
  obtain ⟨p, hpj, hpa⟩ := univ f (C.ses_comp_zero hf)
  obtain ⟨r, hr⟩ := ext_add h app.1 hj
  obtain ⟨s, _, hs⟩ := C.ses_retract_to_split hj r hr
  have hm : InAdd C M M := ⟨1, C.inl M _, C.fst M _, C.fst_inl _ _⟩
  obtain ⟨t, ht⟩ := app.2 (C.comp p s) hm
  refine retract_original hf ha hpa (C.add r (C.comp t q)) ?_ ?_
  · rw [C.comp_add, ← C.comp_assoc, ht, C.comp_assoc p s, ← hpj, C.comp_assoc,
      ← C.comp_add, hs, C.comp_id]
  · rw [C.add_comp, hr, C.comp_assoc, C.ses_comp_zero hj, C.comp_zero, C.add_comm, C.zero_add]

lemma minimal_kernel {X : C.Obj → Prop} {K B N : C.Obj} {i : C.Hom K B} {f : C.Hom B N}
    (hx : ExtClosed C X) (hf : C.IsSES i f) (app : IsRightApprox C X f)
    (minimal : IsRightMinimal f) {W : C.Obj} (hw : X W) : Ext1Vanishes C W K := by
  intro E u v huv
  obtain ⟨P, j, q, a, hj, ha, _, univ⟩ := C.pushout_ses i huv
  obtain ⟨p, hpj, hpa⟩ := univ f (C.ses_comp_zero hf)
  obtain ⟨b, hb⟩ := app.2 p (hx hj app.1 hw)
  have hbj : C.comp f (C.comp b j) = f := by rw [← C.comp_assoc, hb, hpj]
  obtain ⟨c, hc, hc'⟩ := minimal _ hbj
  have hfc : C.comp f c = f := by
    nth_rw 1 [← hbj]
    rw [C.comp_assoc, hc', C.comp_id]
  exact retract_original hf ha hpa (C.comp c b)
    (by rw [← C.comp_assoc, hfc, hb]) (by rw [C.comp_assoc, hc])

lemma kernel_summand {M B D N : C.Obj} {f : C.Hom (C.biproduct B D) N}
    (app : IsRightApprox C (InAdd C M) f) (h : C.comp f (C.inr B D) = C.zero D N) :
    IsRightApprox C (InAdd C M) (C.comp f (C.inl B D)) ∧
    (IsRightMinimal f → IsIso (C.zero D C.zeroObj)) := by
  have hf : C.comp f (C.comp (C.inl B D) (C.fst B D)) = f := by
    have e := congrArg (C.comp f) (C.biproduct_id B D)
    rwa [C.comp_add, ← C.comp_assoc f (C.inr B D), h, C.zero_comp,
      C.add_comm, C.zero_add, C.comp_id] at e
  constructor
  · refine ⟨?_, ?_⟩
    · obtain ⟨d, s, r, hr⟩ := app.1
      exact ⟨d, C.comp s (C.inl B D), C.comp (C.fst B D) r, by
        rw [C.comp_assoc, ← C.comp_assoc r, hr, C.id_comp, C.fst_inl]⟩
    · intro W g hw
      obtain ⟨b, hb⟩ := app.2 g hw
      exact ⟨C.comp (C.fst B D) b, by rw [← C.comp_assoc, C.comp_assoc f, hf, hb]⟩
  · intro hm
    obtain ⟨c, hc, _⟩ := hm _ hf
    have hz : C.inr B D = C.zero D (C.biproduct B D) := by
      have e := congrArg (fun g => C.comp g (C.inr B D)) hc
      rwa [C.id_comp, C.comp_assoc, C.comp_assoc, C.fst_inr, C.comp_zero, C.comp_zero, eq_comm] at e
    exact ⟨C.zero _ _, by rw [C.comp_zero, ← C.snd_inr B D, hz, C.comp_zero],
      by rw [C.comp_zero, C.to_zeroObj_unique (C.id C.zeroObj)]⟩

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable abbrev wrap (D : Type 1) [Category.{0} D] [Abelian D] : AbCat where
  Obj := D
  Hom := fun X Y => X ⟶ Y
  id := fun X => 𝟙 X
  comp := fun g f => f ≫ g
  zero := fun _ _ => 0
  add := (· + ·)
  neg := Neg.neg
  id_comp := Category.comp_id
  comp_id := Category.id_comp
  comp_assoc := fun _ _ _ => (Category.assoc _ _ _).symm
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  comp_zero := fun _ => zero_comp
  zero_comp := fun _ => comp_zero
  comp_add := by intros; simp only [Preadditive.add_comp]
  add_comp := by intros; simp only [Preadditive.comp_add]
  zeroObj := 0
  to_zeroObj_unique := fun _ => (isZero_zero D).eq_of_tgt _ _
  from_zeroObj_unique := fun _ => (isZero_zero D).eq_of_src _ _
  biproduct := fun X Y => X ⊞ Y
  inl := fun _ _ => biprod.inl
  inr := fun _ _ => biprod.inr
  fst := fun _ _ => biprod.fst
  snd := fun _ _ => biprod.snd
  fst_inl := fun _ _ => biprod.inl_fst
  snd_inr := fun _ _ => biprod.inr_snd
  fst_inr := fun _ _ => biprod.inr_fst
  snd_inl := fun _ _ => biprod.inl_snd
  biproduct_id := fun _ _ => biprod.total
  IsSES := fun u v => ∃ h : u ≫ v = 0, (ShortComplex.mk u v h).ShortExact
  ses_mono := by
    rintro K E N u v ⟨w, h⟩ W a b e
    have : Mono u := h.mono_f
    exact (cancel_mono u).1 e
  ses_epi := by
    rintro K E N u v ⟨w, h⟩ W a b e
    have : Epi v := h.epi_g
    exact (cancel_epi v).1 e
  ses_comp_zero := fun h => h.choose
  ses_ker_univ := by
    rintro K E N u v ⟨w, h⟩ W b hb
    have : Mono u := h.mono_f
    exact ⟨h.exact.lift b hb, h.exact.lift_f b hb⟩
  pushout_ses := by
    rintro K E X L u v g ⟨w, h⟩
    let I := IsPushout.of_hasPushout u g
    let a := pushout.inl u g
    let j := pushout.inr u g
    let q := I.desc v 0 (by simpa using w)
    have hq : j ≫ q = 0 := I.inr_desc _ _ _
    have ha : a ≫ q = v := I.inl_desc _ _ _
    have : Epi v := h.epi_g
    have : Mono u := h.mono_f
    have : Epi q := by
      have : Epi (a ≫ q) := ha.symm ▸ inferInstanceAs (Epi v)
      exact epi_of_epi a q
    have : Mono j := Abelian.mono_pushout_of_mono_f u g
    have cq : IsColimit (CokernelCofork.ofπ q hq) := by
      apply CokernelCofork.IsColimit.ofπ'
      intro T k hk
      have hw : u ≫ a ≫ k = 0 := by rw [← Category.assoc, I.w, Category.assoc, hk, comp_zero]
      let l := h.exact.desc (a ≫ k) hw
      refine ⟨l, I.hom_ext ?_ ?_⟩
      · change a ≫ (q ≫ l) = a ≫ k
        rw [← Category.assoc, ha]
        exact h.exact.g_desc _ _
      · change j ≫ (q ≫ l) = j ≫ k
        rw [← Category.assoc, hq, zero_comp, hk]
    have hjq : (ShortComplex.mk j q hq).ShortExact :=
      { exact := (ShortComplex.mk j q hq).exact_of_g_is_cokernel cq
        mono_f := inferInstanceAs (Mono j)
        epi_g := inferInstanceAs (Epi q) }
    refine ⟨_, j, q, a, ⟨hq, hjq⟩, I.w, ha, ?_⟩
    intro T f hf
    refine ⟨I.desc 0 f (by simpa using hf.symm), I.inr_desc _ _ _, I.inl_desc _ _ _⟩
  ses_retract_to_split := by
    rintro A P B j q ⟨w, h⟩ r hr
    let s := ShortComplex.Splitting.ofExactOfRetraction _ h.exact r hr h.epi_g
    exact ⟨s.s, s.s_g, s.id⟩

abbrev G := ModuleCat.{0} ℤ
noncomputable abbrev C₀ := wrap G
abbrev A : G := ModuleCat.of ℤ ℤ
abbrev S : G := ModuleCat.of ℤ (ZMod 2)
abbrev T : G := ModuleCat.of ℤ (ZMod 4)

def e : A ⟶ S := ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
def v : T ⟶ S := ModuleCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
def u : S ⟶ T := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
  { toFun := fun x : ZMod 2 => (2 * x.val : ℕ)
    map_zero' := by decide
    map_add' := by decide })

lemma rigid_A (Y : C₀.Obj) : Ext1Vanishes C₀ (by exact A) Y := by
  rintro E i f ⟨w, h⟩
  have : Projective A := ModuleCat.projective_of_free (M := A) (Module.Basis.singleton Unit ℤ)
  let s := h.splittingOfProjective
  exact ⟨s.r, s.f_r⟩

lemma nonrigid_S : ¬ Ext1Vanishes C₀ (by exact S) (by exact S) := by
  intro h
  have w : u ≫ v = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ x : ZMod 2, v (u x) = 0
    decide
  have hx : Function.Exact u v := by
    change ∀ x : ZMod 4, v x = 0 ↔ ∃ y : ZMod 2, u y = x
    decide
  have hi : Function.Injective u := by
    change ∀ x y : ZMod 2, u x = u y → x = y
    decide
  have hv : Function.Surjective v := by
    change ∀ x : ZMod 2, ∃ y : ZMod 4, v y = x
    decide
  obtain ⟨r, hr⟩ := h ⟨w, ModuleCat.shortComplex_shortExact _ hx hi hv⟩
  change u ≫ r = 𝟙 S at hr
  have hr' : r (u 1) = 1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hr) (1 : ZMod 2)
  have h₂ : u 1 = (1 : ZMod 4) + 1 := by decide
  rw [h₂, map_add] at hr'
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  exact (by decide : (0 : ZMod 2) ≠ 1) ((hz _).symm.trans hr')

lemma witness :
    ∃ (D : AbCat) (a s k : D.Obj) (i : D.Hom k (D.biproduct a a))
       (f : D.Hom (D.biproduct a a) s)
       (k' : D.Obj) (i' : D.Hom k' s) (f' : D.Hom s D.zeroObj),
       Ext1Vanishes D a a ∧ D.IsSES i f ∧ IsRightApprox D (InAdd D a) f ∧
       ¬ IsRightMinimal f ∧ IsEpi f ∧ Ext1Vanishes D a k ∧
       ¬ Ext1Vanishes D s s ∧ D.IsSES i' f' ∧
       IsRightApprox D (InAdd D s) f' ∧ ¬ Ext1Vanishes D s k' := by
  let f : A ⊞ A ⟶ S := biprod.fst ≫ e
  have he : Function.Surjective e := by
    change Function.Surjective (fun x : ℤ => (x : ZMod 2))
    exact ZMod.intCast_surjective
  have : Epi e := (ModuleCat.epi_iff_surjective e).2 he
  have : Epi f := inferInstanceAs (Epi (biprod.fst ≫ e))
  let F := f.hom.shortComplexKer
  have hF : F.ShortExact :=
    LinearMap.shortExact_shortComplexKer ((ModuleCat.epi_iff_surjective f).1 inferInstance)
  let a : C₀.Obj := by exact A
  let s : C₀.Obj := by exact S
  have hS : InAdd C₀ s s := ⟨1, C₀.inl s _, C₀.fst s _, C₀.fst_inl _ _⟩
  have hAA : InAdd C₀ a (C₀.biproduct a a) := by
    exact ⟨2, by exact biprod.map (𝟙 A) biprod.inl, by exact biprod.map (𝟙 A) biprod.fst,
      by change (biprod.map (𝟙 A) biprod.inl ≫ biprod.map (𝟙 A) biprod.fst) = 𝟙 (A ⊞ A)
         apply biprod.hom_ext <;> simp⟩
  have app : IsRightApprox C₀ (InAdd C₀ a) (by exact f) := by
    refine ⟨hAA, fun g hg => add_lift (C := C₀) ?_ g hg⟩
    intro g
    have : Projective A := ModuleCat.projective_of_free (M := A) (Module.Basis.singleton Unit ℤ)
    exact ⟨Projective.factorThru g f, Projective.factorThru_comp g f⟩
  refine ⟨C₀, A, S, F.X₁, F.f, f, S, 𝟙 S, 0, rigid_A A, ⟨F.zero, hF⟩, app, ?_,
    ?_, rigid_A _, nonrigid_S, ?_, ⟨hS, ?_⟩, nonrigid_S⟩
  · intro hm
    have hz : C₀.comp f (C₀.inr A A) = C₀.zero A S := by change biprod.inr ≫ f = 0; simp [f]
    obtain ⟨b, hb, _⟩ := (kernel_summand app hz).2 hm
    change (0 : A ⟶ (0 : G)) ≫ b = 𝟙 A at hb
    have hb' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hb) (1 : ℤ)
    simp at hb'
  · exact fun a b h => (cancel_epi f).1 h
  · let H := ShortComplex.mk (𝟙 S) (0 : S ⟶ (0 : G)) (by simp)
    exact ⟨H.zero, (⟨𝟙 S, 0, by simp [H], (isZero_zero G).eq_of_src _ _, by simp [H]⟩ :
      H.Splitting).shortExact⟩
  · intro W g hg
    exact ⟨0, (isZero_zero G).eq_of_tgt _ _⟩

end OMA.P_mo_224687

open OMA.P_mo_224687

theorem OMA.solution : type_of% @OMA.S_mo_224687.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, witness⟩
  · intro C M N d φ h
    refine ⟨⟨d, C.id _, C.id _, C.id_comp _⟩, fun g hg => add_lift ?_ g hg⟩
    intro a
    obtain ⟨c, rfl⟩ := h a
    exact eval_lift φ c
  · intro C M B N f gen app W a b h
    obtain ⟨D, e, he, epi⟩ := gen N
    obtain ⟨s, hs⟩ := app.2 e he
    exact epi a b (by rw [← hs, ← C.comp_assoc, ← C.comp_assoc, h])
  · exact fun _ _ _ => ext_add
  · exact fun _ _ _ _ _ _ _ => rigid_kernel
  · exact fun _ _ _ _ _ _ _ hc hf ha hm _ hw => minimal_kernel hc hf ha hm hw
  · exact fun _ _ _ _ _ _ => kernel_summand
