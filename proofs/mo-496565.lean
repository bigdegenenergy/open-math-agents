import OMAStatements.S_mo_496565
import Mathlib.GroupTheory.PushoutI
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

open OMA.S_mo_496565

namespace OMA.P_mo_496565

open Monoid Monoid.PushoutI Monoid.CoprodI

abbrev Factors (G H : Type) : Bool → Type := Bool.rec G H

instance {G H : Type} [Group G] [Group H] (i : Bool) : Group (Factors G H i) := by
  cases i
  · exact ‹Group G›
  · exact ‹Group H›

def maps {G H C : Type} [Group G] [Group H] [Group C]
    (l : C →* G) (r : C →* H) (i : Bool) : C →* Factors G H i := by
  cases i
  · exact l
  · exact r

theorem agree {G H C : Type} [Group G] [Group H] [Group C]
    (l : C →* G) (r : C →* H) (c : C) :
    amalgamInl l r (l c) = amalgamInr l r (r c) := by
  apply mul_inv_eq_one.mp
  rw [amalgamInl, amalgamInr, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨c, rfl⟩)

theorem bridge {G H C : Type} [Group G] [Group H] [Group C]
    (l : C →* G) (r : C →* H) :
    ∃ e : AmalgamProd l r ≃* PushoutI (maps l r),
      (∀ g : G, e (amalgamInl l r g) = of false g) ∧
      (∀ h : H, e (amalgamInr l r h) = of true h) := by
  let f : Coprod G H →* PushoutI (maps l r) := Coprod.lift (of (φ := maps l r) false) (of (φ := maps l r) true)
  have hk : amalgamRel l r ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c, rfl⟩
    change f _ = 1
    simp only [map_mul, map_inv, f, Coprod.lift_apply_inl, Coprod.lift_apply_inr]
    rw [show l c = maps l r false c from rfl, show r c = maps l r true c from rfl,
      of_apply_eq_base, of_apply_eq_base, mul_inv_cancel]
  let F : AmalgamProd l r →* PushoutI (maps l r) := QuotientGroup.lift _ f hk
  have hf : (∀ g : G, F (amalgamInl l r g) = of false g) ∧
      (∀ h : H, F (amalgamInr l r h) = of true h) := by
    constructor
    · intro g
      simp only [F, amalgamInl, MonoidHom.comp_apply, QuotientGroup.lift_mk']
      exact Coprod.lift_apply_inl (of (φ := maps l r) false : G →* _)
        (of (φ := maps l r) true : H →* _) g
    · intro h
      simp only [F, amalgamInr, MonoidHom.comp_apply, QuotientGroup.lift_mk']
      exact Coprod.lift_apply_inr (of (φ := maps l r) false : G →* _)
        (of (φ := maps l r) true : H →* _) h
  let legs (i : Bool) : Factors G H i →* AmalgamProd l r := by
    cases i
    · exact amalgamInl l r
    · exact amalgamInr l r
  let J := PushoutI.lift (φ := maps l r) legs ((amalgamInl l r).comp l) (by
    intro i
    cases i
    · rfl
    · exact MonoidHom.ext fun c => (agree l r c).symm)
  have hjl (g : G) : J (of (φ := maps l r) false g) = amalgamInl l r g :=
    PushoutI.lift_of legs _ _ (i := false) g
  have hjr (h : H) : J (of (φ := maps l r) true h) = amalgamInr l r h :=
    PushoutI.lift_of legs _ _ (i := true) h
  have hJF : J.comp F = MonoidHom.id _ := by
    apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective (N := amalgamRel l r))).mp
    apply Coprod.hom_ext
    · exact MonoidHom.ext fun g => by
        change J (F (amalgamInl l r g)) = amalgamInl l r g
        exact (congrArg J (hf.1 g)).trans (hjl g)
    · exact MonoidHom.ext fun h => by
        change J (F (amalgamInr l r h)) = amalgamInr l r h
        exact (congrArg J (hf.2 h)).trans (hjr h)
  have hFJ : F.comp J = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    intro i
    cases i
    · exact MonoidHom.ext fun g => (congrArg F (hjl g)).trans (hf.1 g)
    · exact MonoidHom.ext fun h => (congrArg F (hjr h)).trans (hf.2 h)
  exact ⟨{ toFun := F, invFun := J, map_mul' := F.map_mul,
           left_inv := DFunLike.congr_fun hJF, right_inv := DFunLike.congr_fun hFJ }, hf⟩

theorem sandwich {G H C : Type} [Group G] [Group H] [Group C]
    {φ : ∀ i, C →* Factors G H i} (hi : ∀ i, Function.Injective (φ i))
    {i : Bool} {t : Factors G H i} {w : Word (Factors G H)}
    (hw : Reduced φ w) (hd : w.fstIdx ≠ some i)
    (h : (ofCoprodI w.prod : PushoutI φ)⁻¹ * of i t * ofCoprodI w.prod ∈ (base φ).range) :
    t ∈ (φ i).range := by
  classical
  by_contra ht
  let s : NeWord (Factors G H) i i := .singleton t (fun he => ht (he.symm ▸ one_mem _))
  have hs : Reduced φ s.toWord := by simpa [Reduced, s, NeWord.toWord] using ht
  have hn {j k} (v : NeWord (Factors G H) j k) (hv : Reduced φ v.toWord) :
      Reduced φ v.inv.toWord := by
    induction v with
    | singleton x hx =>
      rintro a ha
      have he : a = ⟨_, x⁻¹⟩ := List.mem_singleton.mp ha
      subst a
      exact fun h => hv _ List.mem_cons_self (inv_mem_iff.mp h)
    | append u h v ihu ihv =>
      simp only [Reduced, NeWord.toWord, NeWord.inv, NeWord.toList, List.mem_append] at *
      exact fun a ha => ha.elim (ihv (fun b hb => hv b (Or.inr hb)) a) (ihu (fun b hb => hv b (Or.inl hb)) a)
  obtain ⟨j, k, v, rfl⟩ | he := (em (w = .empty)).symm.imp (NeWord.of_word w) id
  · have hj : j ≠ i := by simpa [Word.fstIdx, NeWord.toWord] using hd
    let u := (v.inv.append hj s).append hj.symm v
    have hu : Reduced φ u.toWord := by
      intro a ha
      change a ∈ (v.inv.toList ++ s.toList) ++ v.toList at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact (List.mem_append.mp ha).elim (hn v hw a) (hs a)
      · exact hw a ha
    have he := hu.eq_empty_of_mem_range hi (by
      change ofCoprodI u.prod ∈ _
      change (ofCoprodI v.prod : PushoutI φ)⁻¹ * of i t * ofCoprodI v.prod ∈ _ at h
      simpa [u, s] using h)
    exact u.toList_ne_nil (congrArg Word.toList he)
  · subst w
    have he := hs.eq_empty_of_mem_range hi (by
      change ofCoprodI s.prod ∈ _
      simpa [s] using h)
    exact s.toList_ne_nil (congrArg Word.toList he)

theorem reduced_conj {G H C : Type} [Group G] [Group H] [Group C]
    {φ : ∀ i, C →* Factors G H i} (hi : ∀ i, Function.Injective (φ i))
    (hm : IsMalnormal (φ false).range) (w : Word (Factors G H)) (hw : Reduced φ w)
    (y : C) (hy : y ≠ 1)
    (h : (ofCoprodI w.prod : PushoutI φ)⁻¹ * base φ y * ofCoprodI w.prod ∈ (base φ).range) :
    ofCoprodI w.prod ∈ (of (φ := φ) true).range := by
  induction w using Word.consRecOn generalizing y with
  | empty => simp
  | cons i g w hd hg ih =>
    have hgr : g ∉ (φ i).range := hw ⟨i, g⟩ List.mem_cons_self
    have hw' : Reduced φ w := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    let t := g⁻¹ * φ i y * g
    have ht : of (φ := φ) i t = (of i g)⁻¹ * base φ y * of i g := by
      simp [t, of_apply_eq_base]
    simp only [Word.prod_cons, map_mul, ofCoprodI_of] at h ⊢
    have hr : (ofCoprodI w.prod : PushoutI φ)⁻¹ * of i t * ofCoprodI w.prod ∈ (base φ).range := by
      rw [ht]
      convert h using 1
      group
    obtain ⟨z, hz⟩ := sandwich hi hw' hd hr
    have hr' : (ofCoprodI w.prod : PushoutI φ)⁻¹ * base φ z * ofCoprodI w.prod ∈ (base φ).range := by
      rwa [← of_apply_eq_base φ i, hz]
    have hz' : z ≠ 1 := by
      intro he
      have eq : φ i y = 1 := by
        calc
          φ i y = g * t * g⁻¹ := by dsimp [t]; group
          _ = 1 := by rw [← hz, he, map_one, mul_one, mul_inv_cancel]
      exact hy ((hi i) (eq.trans (map_one _).symm))
    cases i
    · exact False.elim (hy ((hi false) ((hm g⁻¹ (by simpa using hgr) _ ⟨y, rfl⟩
        (by simpa [t] using (show t ∈ (φ false).range from ⟨z, hz⟩))).trans (map_one _).symm)))
    · exact mul_mem ⟨g, rfl⟩ (ih hw' z hz' hr')

theorem push_conj {G H C : Type} [Group G] [Group H] [Group C]
    {φ : ∀ i, C →* Factors G H i} (hi : ∀ i, Function.Injective (φ i))
    (hm : IsMalnormal (φ false).range) {a : PushoutI φ} {y : C}
    (hy : y ≠ 1) (h : a⁻¹ * base φ y * a ∈ (base φ).range) :
    a ∈ (of (φ := φ) true).range := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hi
  let w : NormalWord d := NormalWord.equiv a
  have ha : w.prod = a := NormalWord.equiv.symm_apply_apply a
  have hw : Reduced φ w.toWord := by
    rintro ⟨i,g⟩ hg hm'
    have hs := w.normalized i g hg
    have he := (Subgroup.IsComplement.equiv_snd_eq_self_iff_mem (d.compl i) (by exact one_mem (φ i).range)).2 hs
    have ho := (Subgroup.IsComplement.coe_equiv_snd_eq_one_iff_mem (d.compl i) (d.one_mem i)).2 hm'
    exact w.toWord.ne_one ⟨i,g⟩ hg (he.symm.trans ho)
  rw [← ha, NormalWord.prod] at h ⊢
  have hy' : w.head⁻¹ * y * w.head ≠ 1 := by
    intro he
    apply hy
    calc
      y = w.head * (w.head⁻¹ * y * w.head) * w.head⁻¹ := by group
      _ = 1 := by simp [he]
  refine mul_mem ⟨φ true w.head, of_apply_eq_base φ true _⟩ (reduced_conj hi hm _ hw _ hy' ?_)
  simp only [map_mul, map_inv]
  convert h using 1
  group


theorem height_transfer {A H : Type} [Group A] [Group H]
    (f : H →* A) (hf : Function.Injective f) (K : Subgroup H) {m : ℕ}
    (hm : HasHeightLe K m)
    (hc : ∀ a x : A, x ∈ K.map f → x ≠ 1 → a * x * a⁻¹ ∈ K.map f → a ∈ f.range) :
    HasHeightLe (K.map f) m := by
  classical
  intro g hg
  let S : Set A := {x | ∀ i, (g i)⁻¹ * x * g i ∈ K.map f}
  change S.Finite
  by_cases he : ∃ x ∈ S, x ≠ 1
  · obtain ⟨x, hx, hx1⟩ := he
    let b := g 0
    have hrel (i : Fin (m+1)) : b⁻¹ * g i ∈ f.range := by
      apply hc _ ((g i)⁻¹ * x * g i) (hx i)
      · intro he
        apply hx1
        calc
          x = g i * ((g i)⁻¹ * x * g i) * (g i)⁻¹ := by group
          _ = 1 := by simp [he]
      · convert hx 0 using 1
        dsimp [b]
        group
    choose p hp using hrel
    have hg' (i j : Fin (m+1)) (hne : i ≠ j) : (p i)⁻¹ * p j ∉ K := by
      intro he
      apply hg i j hne
      refine ⟨_, he, ?_⟩
      rw [map_mul, map_inv, hp, hp]
      group
    refine ((hm p hg').image (fun z => b * f z * b⁻¹)).subset ?_
    intro v hv
    obtain ⟨z, hz, hz'⟩ := hv 0
    have hb (i : Fin (m+1)) : b * f (p i) = g i := by rw [hp]; group
    have hv' : b * f z * b⁻¹ = v := by rw [hz']; dsimp [b]; group
    refine ⟨z, ?_, hv'⟩
    intro i
    have ht := hv i
    rw [← hb i, ← hv'] at ht
    have eq : (b * f (p i))⁻¹ * (b * f z * b⁻¹) * (b * f (p i)) =
        f ((p i)⁻¹ * z * p i) := by simp only [map_mul, map_inv]; group
    rw [eq] at ht
    obtain ⟨z', hz'K, hz'e⟩ := ht
    exact hf hz'e ▸ hz'K
  · refine (Set.finite_singleton 1).subset ?_
    intro x hx
    exact Set.mem_singleton_iff.mpr (by_contra fun h => he ⟨x, hx, h⟩)

theorem elementary (Γ : Type) [Group Γ] (K : Subgroup Γ) :
    ((K : Set Γ).Finite → HasHeightLe K 0) ∧
      (IsMalnormal K → HasHeightLe K 1) ∧
      (HasHeightLe K 1 → ∀ g : Γ, g ∉ K →
        ({x : Γ | x ∈ K ∧ g⁻¹ * x * g ∈ K}).Finite) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk g _
    refine (hk.image (fun z => g 0 * z * (g 0)⁻¹)).subset ?_
    exact fun x hx => ⟨_, hx 0, by group⟩
  · intro hm g hg
    refine (Set.finite_singleton 1).subset ?_
    intro x hx
    have he := hm ((g 0)⁻¹ * g 1) (hg 0 1 (by decide))
      ((g 1)⁻¹ * x * g 1) (hx 1) (by convert hx 0 using 1 <;> group)
    apply Set.mem_singleton_iff.mpr
    calc
      x = g 1 * ((g 1)⁻¹ * x * g 1) * (g 1)⁻¹ := by group
      _ = 1 := by simp [he]
  · intro hm g hg
    let a : Fin 2 → Γ := fun i => if i = 0 then 1 else g
    have ha : ∀ i j : Fin 2, i ≠ j → (a i)⁻¹ * a j ∉ K := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [a, inv_mem_iff]
    exact (hm a ha).subset fun x hx i => by
      fin_cases i
      · simpa [a] using hx.1
      · simpa [a] using hx.2

theorem core (G H C : Type) [Group G] [Group H] [Group C]
    (l : C →* G) (r : C →* H) (hl : Function.Injective l) (hr : Function.Injective r) :
    Function.Injective (amalgamInl l r) ∧ Function.Injective (amalgamInr l r) ∧
    (amalgamInl l r).range ⊓ (amalgamInr l r).range = amalgamSubgroup l r ∧
    (IsMalnormal l.range → ∀ a x : AmalgamProd l r, x ∈ amalgamSubgroup l r →
      x ≠ 1 → a * x * a⁻¹ ∈ amalgamSubgroup l r → a ∈ (amalgamInr l r).range) := by
  obtain ⟨e, el, er⟩ := bridge l r
  have hi (i : Bool) : Function.Injective (maps l r i) := by cases i <;> assumption
  have eb (c : C) : e (amalgamInl l r (l c)) = base (maps l r) c :=
    (el _).trans (of_apply_eq_base (maps l r) false c)
  refine ⟨fun x y h => of_injective hi false ((el x).symm.trans ((congrArg e h).trans (el y))),
    fun x y h => of_injective hi true ((er x).symm.trans ((congrArg e h).trans (er y))), ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
      have he : e a ∈ (of (φ := maps l r) false).range ⊓ (of (φ := maps l r) true).range :=
        ⟨⟨g, (el g).symm.trans (congrArg e hg)⟩, ⟨h, (er h).symm.trans (congrArg e hh)⟩⟩
      rw [inf_of_range_eq_base_range hi (by decide : false ≠ true)] at he
      obtain ⟨c, hc⟩ := he
      exact ⟨c, e.injective ((eb c).trans hc)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨l c, rfl⟩, ⟨r c, (agree l r c).symm⟩⟩
  · rintro hm a _ ⟨x, rfl⟩ hx ⟨y, hy⟩
    change amalgamInl l r (l y) = a * amalgamInl l r (l x) * a⁻¹ at hy
    have ey := congrArg e hy
    simp only [map_mul, map_inv, eb] at ey
    have hx' : x ≠ 1 := by intro h; apply hx; simp [h]
    have hp : (e a)⁻¹ * base (maps l r) y * e a ∈ (base (maps l r)).range := by
      refine ⟨x, ?_⟩
      rw [ey]
      group
    have hy' : y ≠ 1 := by
      intro h
      apply hx'
      apply base_injective hi
      rw [map_one]
      calc
        base (maps l r) x = (e a)⁻¹ * base (maps l r) y * e a := by rw [ey]; group
        _ = 1 := by simp [h]
    obtain ⟨v, hv⟩ := push_conj hi hm hy' hp
    exact ⟨v, e.injective ((er v).trans hv)⟩

end OMA.P_mo_496565

open OMA.P_mo_496565

theorem OMA.solution : type_of% @OMA.S_mo_496565.main := by
  refine ⟨?_, ?_, ?_, elementary⟩
  · intro G H C _ _ _ l r hl hr
    obtain ⟨hl', hr', he, _⟩ := core G H C l r hl hr
    exact ⟨hl', hr', agree l r, he⟩
  · rintro G H C _ _ _ l r hl hr hm w ⟨x, hx, hx1, hx'⟩
    exact (core G H C l r hl hr).2.2.2 hm w x hx hx1 hx'
  · intro G H C _ _ _ l r m hl hr hn hm
    have he : r.range.map (amalgamInr l r) = amalgamSubgroup l r := by
      ext x
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, agree l r c⟩
      · rintro ⟨c, rfl⟩
        exact ⟨r c, ⟨c, rfl⟩, (agree l r c).symm⟩
    rw [← he]
    refine height_transfer _ (core G H C l r hl hr).2.1 _ hm ?_
    rw [he]
    exact (core G H C l r hl hr).2.2.2 hn
