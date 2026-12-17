import OMAStatements.S_mo_163397
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding

open OMA.S_mo_163397 CategoryTheory

namespace OMA.P_mo_163397

def unitHomCat (α : Type) : Category.{0, 0} α where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

lemma pseudo_mk_eq_full {T C : Type*} [Bicategory T] [Bicategory C]
    (obj : T → C) (map : ∀ {a b : T}, (a ⟶ b) → (obj a ⟶ obj b))
    {m2_1 m2_2 : ∀ {a b : T} {f g : a ⟶ b}, (f ⟶ g) → (map f ⟶ map g)}
    (hm2 : @m2_1 = @m2_2) :
    ∀ m2id1 m2id2 m2c1 m2c2
      (mi1 mi2 : ∀ a, map (𝟙 a) ≅ 𝟙 (obj a))
      (mc1 mc2 : ∀ {a b c : T} (f : a ⟶ b) (g : b ⟶ c), map (f ≫ g) ≅ map f ≫ map g),
      mi1 = mi2 → @mc1 = @mc2 →
      ∀ wl1 wl2 wr1 wr2 a1 a2 lu1 lu2 ru1 ru2,
        (⟨⟨⟨⟨obj, map⟩, m2_1⟩, m2id1, m2c1⟩, mi1, mc1, wl1, wr1, a1, lu1, ru1⟩ : Pseudofunctor T C) =
        ⟨⟨⟨⟨obj, map⟩, m2_2⟩, m2id2, m2c2⟩, mi2, mc2, wl2, wr2, a2, lu2, ru2⟩ := by
  subst hm2
  intro m2id1 m2id2 m2c1 m2c2 mi1 mi2 mc1 mc2 hmi hmc
  subst hmi
  subst hmc
  intros
  rfl

lemma twoVar_eq_of_eq {A B C : Type} [Bicategory.{0, 0} A] [Bicategory.{0, 0} B] [Bicategory.{0, 0} C]
    (hsub : ∀ (x y : C) (f g : x ⟶ y), Subsingleton (f ⟶ g))
    {obj : A → B → C}
    {hor₁ hor₂ : A → Pseudofunctor B C}
    {ver₁ ver₂ : B → Pseudofunctor A C}
    (ho1 : ∀ a b, (hor₁ a).obj b = obj a b) (ho2 : ∀ a b, (hor₂ a).obj b = obj a b)
    (vo1 : ∀ a b, (ver₁ b).obj a = obj a b) (vo2 : ∀ a b, (ver₂ b).obj a = obj a b)
    {sw1 sw2 snl1 snl2 snr1 snr2 scl1 scl2 scr1 scr2}
    (hhor : hor₁ = hor₂) (hver : ver₁ = ver₂) :
    (⟨obj, hor₁, ver₁, ho1, vo1, sw1, snl1, snr1, scl1, scr1⟩ : TwoVarPseudofunctor A B C) =
    ⟨obj, hor₂, ver₂, ho2, vo2, sw2, snl2, snr2, scl2, scr2⟩ := by
  subst hhor
  subst hver
  have h_ho : ho1 = ho2 := Subsingleton.elim _ _
  subst h_ho
  have h_vo : vo1 = vo2 := Subsingleton.elim _ _
  subst h_vo
  congr 1
  funext a a' b b' α β
  exact Iso.ext (@Subsingleton.elim _ (hsub (obj a b) (obj a' b') _ _) _ _)

lemma tr_triple_heq {C : Type} [Bicategory.{0, 0} C] {x0 y0 x1 y1 : C}
    (h0 : x0 = y0) (h1 : x1 = y1)
    (m00 : x0 ⟶ x0) (m01 : x0 ⟶ x1) (m11 : x1 ⟶ x1) :
    HEq (trHom h0 h0 m00, trHom h0 h1 m01, trHom h1 h1 m11) (m00, m01, m11) := by
  subst h0
  subst h1
  rfl

lemma trHom_heq {C : Type*} [Bicategory C] {x x' y y' : C}
    (hx : x = x') (hy : y = y') (f : x ⟶ y) :
    HEq (trHom hx hy f) f := by
  subst hx
  subst hy
  rfl

section GenericEquiv

variable {T C : Type} [Bicategory.{0, 0} T] [Bicategory.{0, 0} C]
variable (hsub : ∀ (a b : C) (f g : a ⟶ b), Subsingleton (f ⟶ g))
variable (hinh : ∀ (a b : C) (f g : a ⟶ b), f ⟶ g)

def pseudoEquiv :
    Pseudofunctor T C ≃ Σ (obj : T → C), (∀ {a b : T}, (a ⟶ b) → (obj a ⟶ obj b)) where
  toFun F := ⟨F.obj, @F.map⟩
  invFun p :=
    { obj := p.1
      map := p.2
      map₂ := fun {a b f g} _ => hinh (p.1 a) (p.1 b) (p.2 f) (p.2 g)
      map₂_id := fun {a b f} => @Subsingleton.elim _ (hsub (p.1 a) (p.1 b) _ _) _ _
      map₂_comp := fun {a b f g h} _ _ => @Subsingleton.elim _ (hsub (p.1 a) (p.1 b) _ _) _ _
      mapId := fun a => ⟨hinh _ _ _ _, hinh _ _ _ _,
        @Subsingleton.elim _ (hsub (p.1 a) (p.1 a) _ _) _ _,
        @Subsingleton.elim _ (hsub (p.1 a) (p.1 a) _ _) _ _⟩
      mapComp := fun {a b c} f g => ⟨hinh _ _ _ _, hinh _ _ _ _,
        @Subsingleton.elim _ (hsub (p.1 a) (p.1 c) _ _) _ _,
        @Subsingleton.elim _ (hsub (p.1 a) (p.1 c) _ _) _ _⟩
      map₂_whisker_left := fun {a b c} f {g h} _ => @Subsingleton.elim _ (hsub (p.1 a) (p.1 c) _ _) _ _
      map₂_whisker_right := fun {a b c f g} _ h => @Subsingleton.elim _ (hsub (p.1 a) (p.1 c) _ _) _ _
      map₂_associator := fun {a b c d} f g h => @Subsingleton.elim _ (hsub (p.1 a) (p.1 d) _ _) _ _
      map₂_left_unitor := fun {a b} f => @Subsingleton.elim _ (hsub (p.1 a) (p.1 b) _ _) _ _
      map₂_right_unitor := fun {a b} f => @Subsingleton.elim _ (hsub (p.1 a) (p.1 b) _ _) _ _ }
  left_inv F := by
    rcases F with ⟨⟨⟨⟨obj, map⟩, m2⟩, m2id, m2c⟩, mi, mc, wl, wr, a, lu, ru⟩
    refine pseudo_mk_eq_full obj map ?_ _ m2id _ m2c _ mi _ mc ?_ ?_ _ wl _ wr _ a _ lu _ ru
    · funext a b f g η; exact @Subsingleton.elim _ (hsub (obj a) (obj b) _ _) _ _
    · funext a; exact Iso.ext (@Subsingleton.elim _ (hsub (obj a) (obj a) _ _) _ _)
    · funext a b c f g; exact Iso.ext (@Subsingleton.elim _ (hsub (obj a) (obj c) _ _) _ _)
  right_inv _ := rfl

abbrev ArrowMaps (C : Type) [Bicategory.{0, 0} C] (o : Bool → C) : Type :=
  (o false ⟶ o false) × (o false ⟶ o true) × (o true ⟶ o true)

def pseudoArrowEquiv :
    Pseudofunctor ArrowBicat C ≃ Σ (o : Bool → C), ArrowMaps C o :=
  (pseudoEquiv hsub hinh).trans
    { toFun := fun ⟨o, m⟩ =>
        ⟨fun b => o b,
          (m (PUnit.unit : ArrowHom false false),
           m (PUnit.unit : ArrowHom false true),
           m (PUnit.unit : ArrowHom true true))⟩
      invFun := fun ⟨o, m00, m01, m11⟩ =>
        ⟨fun b => o b, fun {a b} f =>
          match a, b, f with
          | false, false, _ => m00
          | false, true,  _ => m01
          | true,  true,  _ => m11⟩
      left_inv := fun ⟨o, m⟩ => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext a b f
        match a, b, f with
        | false, false, PUnit.unit => rfl
        | false, true,  PUnit.unit => rfl
        | true,  true,  PUnit.unit => rfl
      right_inv := fun ⟨o, m00, m01, m11⟩ => rfl }

def twoVarArrowEquiv :
    TwoVarPseudofunctor ArrowBicat ArrowBicat C ≃
      Σ (obj : Bool → Bool → C),
        (∀ a : Bool, ArrowMaps C (obj a)) × (∀ b : Bool, ArrowMaps C (fun a => obj a b)) where
  toFun F :=
    ⟨fun a b => F.obj a b,
      fun a =>
        (trHom (F.hor_obj a false) (F.hor_obj a false) ((F.hor a).map (PUnit.unit : ArrowHom false false)),
         trHom (F.hor_obj a false) (F.hor_obj a true)  ((F.hor a).map (PUnit.unit : ArrowHom false true)),
         trHom (F.hor_obj a true)  (F.hor_obj a true)  ((F.hor a).map (PUnit.unit : ArrowHom true true))),
      fun b =>
        (trHom (F.ver_obj false b) (F.ver_obj false b) ((F.ver b).map (PUnit.unit : ArrowHom false false)),
         trHom (F.ver_obj false b) (F.ver_obj true b)  ((F.ver b).map (PUnit.unit : ArrowHom false true)),
         trHom (F.ver_obj true b)  (F.ver_obj true b)  ((F.ver b).map (PUnit.unit : ArrowHom true true)))⟩
  invFun p :=
    { obj := fun a b => p.1 a b
      hor := fun a => (@pseudoArrowEquiv C _ hsub hinh).symm ⟨p.1 a, p.2.1 a⟩
      ver := fun b => (@pseudoArrowEquiv C _ hsub hinh).symm ⟨fun a => p.1 a b, p.2.2 b⟩
      hor_obj := fun _ _ => rfl
      ver_obj := fun _ _ => rfl
      swap := fun {a a' b b'} α β =>
        ⟨hinh (p.1 a b) (p.1 a' b') _ _, hinh (p.1 a b) (p.1 a' b') _ _,
          @Subsingleton.elim _ (hsub (p.1 a b) (p.1 a' b') _ _) _ _,
          @Subsingleton.elim _ (hsub (p.1 a b) (p.1 a' b') _ _) _ _⟩
      swap_natural_left := fun {a a' b b' α₁ α₂} _ _ =>
        @Subsingleton.elim _ (hsub (p.1 a b) (p.1 a' b') _ _) _ _
      swap_natural_right := fun {a a' b b'} _ {β₁ β₂} _ =>
        @Subsingleton.elim _ (hsub (p.1 a b) (p.1 a' b') _ _) _ _
      swap_comp_left := fun {a₀ a₁ a₂ b b'} _ _ _ =>
        @Subsingleton.elim _ (hsub (p.1 a₀ b) (p.1 a₂ b') _ _) _ _
      swap_comp_right := fun {a a' b₀ b₁ b₂} _ _ _ =>
        @Subsingleton.elim _ (hsub (p.1 a b₀) (p.1 a' b₂) _ _) _ _ }
  left_inv F := by
    rcases F with ⟨obj, hor, ver, hor_obj, ver_obj, swap, snl, snr, scl, scr⟩
    have h_obj : obj = fun (a b : ArrowBicat) => (hor a).obj b :=
      funext fun a => funext fun b => (hor_obj a b).symm
    subst h_obj
    have h_hor : ∀ a : ArrowBicat,
        (@pseudoArrowEquiv C _ hsub hinh).symm
          ⟨fun b => (hor a).obj b,
            (trHom (hor_obj a false) (hor_obj a false) ((hor a).map (PUnit.unit : ArrowHom false false)),
             trHom (hor_obj a false) (hor_obj a true)  ((hor a).map (PUnit.unit : ArrowHom false true)),
             trHom (hor_obj a true)  (hor_obj a true)  ((hor a).map (PUnit.unit : ArrowHom true true)))⟩ = hor a := by
      intro a
      exact (@pseudoArrowEquiv C _ hsub hinh).symm_apply_eq.mpr rfl
    have h_ver : ∀ b : ArrowBicat,
        (@pseudoArrowEquiv C _ hsub hinh).symm
          ⟨fun a => (hor a).obj b,
            (trHom (ver_obj false b) (ver_obj false b) ((ver b).map (PUnit.unit : ArrowHom false false)),
             trHom (ver_obj false b) (ver_obj true b)  ((ver b).map (PUnit.unit : ArrowHom false true)),
             trHom (ver_obj true b)  (ver_obj true b)  ((ver b).map (PUnit.unit : ArrowHom true true)))⟩ = ver b := by
      intro b
      apply (@pseudoArrowEquiv C _ hsub hinh).symm_apply_eq.mpr
      have ho : (fun a : Bool => (hor a).obj b) = (fun a : Bool => (ver b).obj a) :=
        funext fun a => (ver_obj a b).symm
      apply Sigma.ext ho
      let f00 : @Quiver.Hom ArrowBicat instBicategoryArrowBicat.toCategoryStruct.toQuiver false false := PUnit.unit
      let f01 : @Quiver.Hom ArrowBicat instBicategoryArrowBicat.toCategoryStruct.toQuiver false true  := PUnit.unit
      let f11 : @Quiver.Hom ArrowBicat instBicategoryArrowBicat.toCategoryStruct.toQuiver true true   := PUnit.unit
      exact tr_triple_heq (ver_obj false b) (ver_obj true b)
        ((ver b).map f00) ((ver b).map f01) ((ver b).map f11)
    exact twoVar_eq_of_eq hsub _ _ _ _ (funext h_hor) (funext h_ver)
  right_inv _ := rfl

end GenericEquiv

section TestBicategories

structure Hom5 : Type where
  val : Fin 5
  deriving DecidableEq

instance : Fintype Hom5 :=
  Fintype.ofEquiv (Fin 5) ⟨Hom5.mk, Hom5.val, fun _ => rfl, fun _ => rfl⟩

lemma hom5_card : Fintype.card Hom5 = 5 := by
  rw [Fintype.card_congr ⟨Hom5.val, Hom5.mk, fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]

abbrev Ind5 : Type := PUnit

instance : Category.{0, 0} Hom5 := unitHomCat Hom5

instance : Bicategory.{0, 0} Ind5 where
  Hom _ _ := Hom5
  id _ := ⟨0⟩
  comp f _ := f
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

abbrev Poset3 : Type := Fin 3

def Poset3Hom (a b : Poset3) : Type := PLift (a ≤ b)

instance (a b : Poset3) : Category.{0, 0} (Poset3Hom a b) := unitHomCat _

instance : Bicategory.{0, 0} Poset3 where
  Hom := Poset3Hom
  id a := ⟨le_refl a⟩
  comp f g := ⟨le_trans f.down g.down⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

def Split5 (_ : Bool) : Type := Bool

def Split5Hom (side : Bool) : Split5 side → Split5 side → Type
  | false, false => if side then PUnit else Hom5
  | false, true  => PUnit
  | true,  true  => if side then Hom5 else PUnit
  | true,  false => PEmpty

instance (side : Bool) (a b : Split5 side) : Category.{0, 0} (Split5Hom side a b) := unitHomCat _

instance (side : Bool) : Bicategory.{0, 0} (Split5 side) where
  Hom := Split5Hom side
  id {a} := match side, a with
    | false, false => (⟨0⟩ : Hom5)
    | false, true  => PUnit.unit
    | true,  false => PUnit.unit
    | true,  true  => (⟨0⟩ : Hom5)
  comp {a b c} f g :=
    match side, a, b, c, f, g with
    | false, false, false, false, _, _ => (⟨0⟩ : Hom5)
    | true,  true,  true,  true,  _, _ => (⟨0⟩ : Hom5)
    | true,  false, false, false, _, _ => PUnit.unit
    | _,     false, false, true,  _, _ => PUnit.unit
    | _,     false, true,  true,  _, _ => PUnit.unit
    | false, true,  true,  true,  _, _ => PUnit.unit
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

instance (side : Bool) : Fintype (Split5 side) := inferInstanceAs (Fintype Bool)
instance (side : Bool) : DecidableEq (Split5 side) := inferInstanceAs (DecidableEq Bool)
instance (side : Bool) : LE (Split5 side) := inferInstanceAs (LE Bool)

instance (side : Bool) (a b : Split5 side) : Fintype (a ⟶ b) := by
  change Fintype (Split5Hom side a b)
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases side with _ | _ <;>
    dsimp [Split5Hom] <;> infer_instance

end TestBicategories

section CountingHelpers

lemma arrowHom_nonempty_iff (a b : Bool) : Nonempty (ArrowHom a b) ↔ (a ≤ b) := by
  cases a <;> cases b <;> simp [ArrowHom] <;> exact ⟨PUnit.unit⟩

lemma split5Hom_nonempty_iff (side a b : Bool) :
    Nonempty (Split5Hom side a b) ↔ (a ≤ b) := by
  cases side <;> cases a <;> cases b <;> simp [Split5Hom] <;>
    first | exact ⟨PUnit.unit⟩ | exact ⟨(⟨0⟩ : Hom5)⟩

def split5HomEquiv (side a b : Bool) (hab : a ≤ b) :
    Split5Hom side a b ≃ (if a = side ∧ b = side then Hom5 else PUnit) := by
  cases side <;> cases a <;> cases b <;>
    first | exact absurd hab (by decide) | (dsimp [Split5Hom]; exact Equiv.refl _)

lemma split5Hom_subsingleton (side a b : Bool) (h : ¬(a = side ∧ b = side)) :
    Subsingleton (Split5Hom side a b) := by
  cases side <;> cases a <;> cases b <;>
    first | exact absurd ⟨rfl, rfl⟩ h | (dsimp [Split5Hom]; infer_instance)

lemma ind5_card_fin (M : Type) (e : (M → Hom5) ≃ (Fin 12 → Hom5)) :
    Finite M := by
  classical
  by_contra hinf
  haveI : Infinite M := not_finite_iff_infinite.mp hinf
  obtain ⟨f, hf⟩ := Infinite.natEmbedding M
  let inj : (Fin 13 → Hom5) ↪ (M → Hom5) :=
    { toFun := fun g m =>
        if h : ∃ i : Fin 13, f (i : Nat) = m then g (Classical.choose h) else ⟨0⟩
      inj' := by
        intro g₁ g₂ h
        funext i
        have hi : ∃ j : Fin 13, f (j : Nat) = f (i : Nat) := ⟨i, rfl⟩
        have h' := congr_fun h (f (i : Nat))
        dsimp only at h'
        rw [dif_pos hi, dif_pos hi] at h'
        have hch : Classical.choose hi = i := Fin.ext (hf (Classical.choose_spec hi))
        rw [hch] at h'
        exact h' }
  have hle := Fintype.card_le_of_embedding (inj.trans e.toEmbedding)
  simp only [Fintype.card_fun, Fintype.card_fin, hom5_card] at hle
  omega

lemma base5_step {a b r q : Nat} (h : a + 5 * b = r + 5 * q) (ha : a ≤ 4) (hr : r ≤ 4) :
    a = r ∧ b = q := by
  omega

lemma base5_four_terms {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.card = 4)
    (g : α → Nat) (hg1 : ∀ x ∈ s, 1 ≤ g x)
    (hsum : ∑ x ∈ s, 5 ^ g x = 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2) :
    (s.filter (fun x => g x = 8)).card = 1 ∧
    (s.filter (fun x => g x = 5)).card = 2 ∧
    (s.filter (fun x => g x = 2)).card = 1 ∧
    (∀ x ∈ s, g x = 8 ∨ g x = 5 ∨ g x = 2) := by
  let c : Nat → Nat := fun k => (s.filter (fun x => g x = k)).card
  have hc_le : ∀ k, c k ≤ 4 := fun k => by
    calc c k ≤ s.card := Finset.card_filter_le s _
      _ = 4 := hs
  have hbound : ∀ x ∈ s, g x < 9 := by
    intro x hx
    by_contra hge
    have h9 : 9 ≤ g x := Nat.not_lt.mp hge
    have hpow : 5 ^ 9 ≤ 5 ^ g x := Nat.pow_le_pow_right (by omega) h9
    have hmem : 5 ^ g x ≤ ∑ y ∈ s, 5 ^ g y :=
      Finset.single_le_sum (f := fun y => 5 ^ g y) (fun _ _ => Nat.zero_le _) hx
    omega
  have hfib : ∑ x ∈ s, 5 ^ g x = ∑ k ∈ Finset.range 9, c k * 5 ^ k := by
    have hpart : s = (Finset.range 9).biUnion (fun k => s.filter (fun x => g x = k)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hx => ⟨g x, hbound x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range 9) (fun k => s.filter (fun x => g x = k)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_filter] at hxi hxj
      exact hij (hxi.2.symm.trans hxj.2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    trans ∑ x ∈ s.filter (fun x => g x = k), 5 ^ k
    · exact Finset.sum_congr rfl fun x hx => by
        simp only [Finset.mem_filter] at hx
        rw [hx.2]
    · simp [c, Nat.mul_comm]
  rw [hfib] at hsum
  have hc0 : c 0 = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => ?_)
    have := hg1 x hx
    omega
  have h9 : ∑ k ∈ Finset.range 9, c k * 5 ^ k =
      c 0 + 5 * (c 1 + 5 * (c 2 + 5 * (c 3 + 5 * (c 4 + 5 * (c 5 + 5 * (c 6 + 5 * (c 7 + 5 * c 8))))))) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hrhs : 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 =
      0 + 5 * (0 + 5 * (1 + 5 * (0 + 5 * (0 + 5 * (2 + 5 * (0 + 5 * (0 + 5 * 1))))))) := by
    norm_num
  rw [h9, hc0, hrhs] at hsum
  obtain ⟨_, hsum1⟩ := base5_step hsum (by norm_num) (by norm_num)
  obtain ⟨hc1, hsum2⟩ := base5_step hsum1 (hc_le 1) (by norm_num)
  obtain ⟨hc2, hsum3⟩ := base5_step hsum2 (hc_le 2) (by norm_num)
  obtain ⟨hc3, hsum4⟩ := base5_step hsum3 (hc_le 3) (by norm_num)
  obtain ⟨hc4, hsum5⟩ := base5_step hsum4 (hc_le 4) (by norm_num)
  obtain ⟨hc5, hsum6⟩ := base5_step hsum5 (hc_le 5) (by norm_num)
  obtain ⟨hc6, hsum7⟩ := base5_step hsum6 (hc_le 6) (by norm_num)
  obtain ⟨hc7, hc8⟩ := base5_step hsum7 (hc_le 7) (by norm_num)
  refine ⟨hc8, hc5, hc2, fun x hx => ?_⟩
  have hlt := hbound x hx
  have hge := hg1 x hx
  have hne : ∀ k, c k = 0 → g x ≠ k := by
    intro k hck hgx
    have hmem : x ∈ s.filter (fun y => g y = k) := Finset.mem_filter.mpr ⟨hx, hgx⟩
    have hpos : 0 < (s.filter (fun y => g y = k)).card := Finset.card_pos.mpr ⟨x, hmem⟩
    change 0 < c k at hpos
    omega
  have h0 := hne 0 hc0
  have h1 := hne 1 hc1
  have h3 := hne 3 hc3
  have h4 := hne 4 hc4
  have h6 := hne 6 hc6
  have h7 := hne 7 hc7
  omega

lemma split5_twoVar_card (side : Bool) :
    Fintype.card
      (Σ (obj : Bool → Bool → Split5 side),
        (∀ a : Bool, ArrowMaps (Split5 side) (obj a)) ×
        (∀ b : Bool, ArrowMaps (Split5 side) (fun a => obj a b))) =
      5 ^ 12 + 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 + 1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_pi, ArrowMaps]
  cases side <;> decide

abbrev ArrBox : Type := { obj : Bool → Bool → Bool //
  (obj false false ≤ obj false true) ∧ (obj true false ≤ obj true true) ∧
  (obj false false ≤ obj true false) ∧ (obj false true ≤ obj true true) }

lemma arrBox_card : Fintype.card ArrBox = 6 := by decide

abbrev P3Box : Type := { obj : Bool → Bool → Fin 3 //
  (obj false false ≤ obj false true) ∧ (obj true false ≤ obj true true) ∧
  (obj false false ≤ obj true false) ∧ (obj false true ≤ obj true true) }

lemma p3Box_card : Fintype.card P3Box = 20 := by decide

lemma bool_eqV_inv (x1 y1 x2 y2 : Bool)
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    (if x1 then (2 : Fin 3) else if x2 then 1 else 0) ≤
    (if y1 then (2 : Fin 3) else if y2 then 1 else 0) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> revert h1 h2 hx hy <;> decide

lemma bool_eqV_right1 (b1 b2 : Bool) (ht : b1 ≤ b2) :
    decide (2 ≤ if b1 then (2 : Fin 3) else if b2 then 1 else 0) = b1 := by
  cases b1 <;> cases b2 <;> revert ht <;> decide

lemma bool_eqV_right2 (b1 b2 : Bool) (ht : b1 ≤ b2) :
    decide (1 ≤ if b1 then (2 : Fin 3) else if b2 then 1 else 0) = b2 := by
  cases b1 <;> cases b2 <;> revert ht <;> decide

lemma bool_and_le (x1 y1 x2 y2 : Bool) (hf : x1 ≤ y1) (hg : x2 ≤ y2) :
    (x1 && x2) ≤ (y1 && y2) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> revert hf hg <;> decide

lemma bool_or_le (x1 y1 x2 y2 : Bool) (hf : x1 ≤ y1) (hg : x2 ≤ y2) :
    (x1 || x2) ≤ (y1 || y2) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> revert hf hg <;> decide

lemma bool_bot_of_le (x a b : Bool) (h1 : x ≤ a) (h2 : x ≤ b) (hc : a = false ∨ b = false) :
    x ≤ false := by
  cases x <;> cases a <;> cases b <;> revert h1 h2 hc <;> decide

lemma bool_top_of_le (x a b : Bool) (h1 : a ≤ x) (h2 : b ≤ x) (hd : a = true ∨ b = true) :
    true ≤ x := by
  cases x <;> cases a <;> cases b <;> revert h1 h2 hd <;> decide

lemma bool_part_true (ax ay bx by' : Bool)
    (hax : ax ≤ ay) (hbx : bx ≤ by') (hcx : ax = false ∨ bx = false) (hcy : ay = false ∨ by' = false) :
    ((ax || bx) = true ∧ (ay || by') = true) ↔ ((ax = true ∧ ay = true) ∨ (bx = true ∧ by' = true)) := by
  cases ax <;> cases ay <;> cases bx <;> cases by' <;> revert hax hbx hcx hcy <;> decide

lemma bool_part_false (ax ay bx by' : Bool)
    (hax : ax ≤ ay) (hbx : bx ≤ by') (hdx : ax = true ∨ bx = true) (hdy : ay = true ∨ by' = true) :
    ((ax && bx) = false ∧ (ay && by') = false) ↔ ((ax = false ∧ ay = false) ∨ (bx = false ∧ by' = false)) := by
  cases ax <;> cases ay <;> cases bx <;> cases by' <;> revert hax hbx hdx hdy <;> decide

lemma bool_eq_of_le_not (f g : Bool) (hle : f ≤ g) (hne : ¬(f = false ∧ g = true)) : f = g := by
  cases f <;> cases g <;> revert hle hne <;> decide

lemma bool_le_false_of (f1 f2 g1 g2 : Bool) (hx : f1 ≤ g1) (hy : f2 ≤ g2)
    (h1 : g1 = false) (h2 : g2 = false) : f1 = false ∧ f2 = false := by
  cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> revert hx hy h1 h2 <;> decide

lemma bool_le_true_of (f1 f2 g1 g2 : Bool) (hx : f1 ≤ g1) (hy : f2 ≤ g2)
    (h1 : f1 = true) (h2 : f2 = true) : g1 = true ∧ g2 = true := by
  cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> revert hx hy h1 h2 <;> decide

lemma bool_cross_cases (cx cy : Bool) (hle : cx ≤ cy) :
    ((cx = false ∧ cy = false) ∨ (cx = true ∧ cy = true)) ∨ (cx = false ∧ cy = true) := by
  cases cx <;> cases cy <;> revert hle <;> decide

lemma bool_x1_of_not (a b : Bool) (ht : ¬(a = false ∧ b = true)) : b ≤ a := by
  cases a <;> cases b <;> revert ht <;> decide

lemma bool_x2_of_not (a b : Bool) (ht : ¬(a = true ∧ b = false)) : a ≤ b := by
  cases a <;> cases b <;> revert ht <;> decide

set_option maxHeartbeats 600000 in
lemma combo_contradiction
    (T M : Type) [Fintype T] [Fintype M] [DecidableEq T] [DecidableEq M]
    (hnonemptyT : Nonempty T) (hcardM : Fintype.card M = 12)
    (hom_ne : T → T → Prop)
    (hom_id : ∀ t : T, hom_ne t t)
    (hom_comp : ∀ {x y z : T}, hom_ne x y → hom_ne y z → hom_ne x z)
    (src dst : M → T)
    (hm_hom : ∀ m : M, hom_ne (src m) (dst m))
    (hm_of_hom : ∀ {x y : T}, hom_ne x y → ∃ m : M, src m = x ∧ dst m = y)
    (m_id : T → M)
    (hm_src : ∀ t : T, src (m_id t) = t)
    (hm_dst : ∀ t : T, dst (m_id t) = t)
    [Fintype { f : T → Bool // ∀ {x y : T}, hom_ne x y → f x ≤ f y }]
    [Fintype { g : T → Fin 3 // ∀ {x y : T}, hom_ne x y → g x ≤ g y }]
    (hcardU : Fintype.card { f : T → Bool // ∀ {x y : T}, hom_ne x y → f x ≤ f y } = 6)
    (hcardV : Fintype.card { g : T → Fin 3 // ∀ {x y : T}, hom_ne x y → g x ≤ g y } = 20)
    (hw_sum : ∀ side : Bool,
      ∑ f : { f : T → Bool // ∀ {x y : T}, hom_ne x y → f x ≤ f y },
        5 ^ (Finset.univ.filter (fun m : M => f.1 (src m) = side ∧ f.1 (dst m) = side)).card =
      5 ^ 12 + 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 + 1) : False := by
  classical
  let U := { f : T → Bool // ∀ {x y : T}, hom_ne x y → f x ≤ f y }
  let V := { g : T → Fin 3 // ∀ {x y : T}, hom_ne x y → g x ≤ g y }
  let w : Bool → U → Nat := fun side f =>
    (Finset.univ.filter (fun m : M => f.1 (src m) = side ∧ f.1 (dst m) = side)).card
  let f_bot : U := ⟨fun _ => false, fun _ => le_rfl⟩
  let f_top : U := ⟨fun _ => true, fun _ => le_rfl⟩
  have hbt_ne : f_bot ≠ f_top := by
    intro h
    obtain ⟨t0⟩ := hnonemptyT
    have ht := congr_fun (congr_arg Subtype.val h) t0
    simp [f_bot, f_top] at ht
  let U' : Finset U := (Finset.univ.erase f_top).erase f_bot
  have hU'_card : U'.card = 4 := by
    have h1 : f_bot ∈ Finset.univ.erase f_top := Finset.mem_erase.mpr ⟨hbt_ne, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hU6 : Fintype.card U = 6 := by convert hcardU using 1
    omega
  have hw_bot_f : w false f_bot = 12 := by
    have : Finset.univ.filter (fun m : M => f_bot.1 (src m) = false ∧ f_bot.1 (dst m) = false) = Finset.univ := by
      ext m; simp [f_bot]
    simp only [w, this, Finset.card_univ, hcardM]
  have hw_bot_t : w true f_bot = 0 := by
    have : Finset.univ.filter (fun m : M => f_bot.1 (src m) = true ∧ f_bot.1 (dst m) = true) = ∅ := by
      ext m; simp [f_bot]
    simp only [w, this, Finset.card_empty]
  have hw_top_f : w false f_top = 0 := by
    have : Finset.univ.filter (fun m : M => f_top.1 (src m) = false ∧ f_top.1 (dst m) = false) = ∅ := by
      ext m; simp [f_top]
    simp only [w, this, Finset.card_empty]
  have hw_top_t : w true f_top = 12 := by
    have : Finset.univ.filter (fun m : M => f_top.1 (src m) = true ∧ f_top.1 (dst m) = true) = Finset.univ := by
      ext m; simp [f_top]
    simp only [w, this, Finset.card_univ, hcardM]
  have hU'_sum : ∀ side : Bool, ∑ f ∈ U', 5 ^ w side f = 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 := by
    intro side
    have h1 : ∑ f : U, 5 ^ w side f =
        5 ^ w side f_bot + 5 ^ w side f_top + ∑ f ∈ U', 5 ^ w side f := by
      have hmem1 : f_top ∈ (Finset.univ : Finset U) := Finset.mem_univ _
      have hmem2 : f_bot ∈ (Finset.univ : Finset U).erase f_top :=
        Finset.mem_erase.mpr ⟨hbt_ne, Finset.mem_univ _⟩
      have ha := Finset.add_sum_erase (Finset.univ : Finset U) (fun f => 5 ^ w side f) hmem1
      have hb := Finset.add_sum_erase ((Finset.univ : Finset U).erase f_top) (fun f => 5 ^ w side f) hmem2
      change ∑ f : U, 5 ^ w side f = _
      rw [← ha, ← hb]
      ring
    have h2 : ∑ f : U, 5 ^ w side f = 5 ^ 12 + 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 + 1 := by
      convert hw_sum side using 1
    cases side
    · rw [hw_bot_f, hw_top_f] at h1; omega
    · rw [hw_bot_t, hw_top_t] at h1; omega
  have hU'_nonconst : ∀ f ∈ U', (∃ t, f.1 t = false) ∧ (∃ t, f.1 t = true) := by
    intro f hf
    have hne_bot : f ≠ f_bot := (Finset.mem_erase.mp hf).1
    have hne_top : f ≠ f_top := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
    constructor
    · by_contra hno
      apply hne_top
      ext t
      cases hft : f.1 t
      · exfalso; exact hno ⟨t, hft⟩
      · rfl
    · by_contra hno
      apply hne_bot
      ext t
      cases hft : f.1 t
      · rfl
      · exfalso; exact hno ⟨t, hft⟩
  have hw_pos : ∀ side : Bool, ∀ f ∈ U', 1 ≤ w side f := by
    intro side f hf
    obtain ⟨⟨t0, ht0⟩, ⟨t1, ht1⟩⟩ := hU'_nonconst f hf
    cases side
    · exact Finset.card_pos.mpr ⟨m_id t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_src, hm_dst]; exact ⟨ht0, ht0⟩⟩⟩
    · exact Finset.card_pos.mpr ⟨m_id t1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_src, hm_dst]; exact ⟨ht1, ht1⟩⟩⟩
  have hdist_f := base5_four_terms U' hU'_card (w false) (hw_pos false) (hU'_sum false)
  have hdist_t := base5_four_terms U' hU'_card (w true)  (hw_pos true)  (hU'_sum true)
  -- Step B: Relate V to comparable pairs in U
  let P_comp := { p : U × U // p.1 ≤ p.2 }
  let eqV : V ≃ P_comp :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨(⟨fun t => decide (2 ≤ g t), fun {x y} hxy => by
            have hle := hg hxy
            by_cases hx : 2 ≤ g x
            · have hy : 2 ≤ g y := le_trans hx hle
              simp [hx, hy]
            · simp [hx]⟩,
          ⟨fun t => decide (1 ≤ g t), fun {x y} hxy => by
            have hle := hg hxy
            by_cases hx : 1 ≤ g x
            · have hy : 1 ≤ g y := le_trans hx hle
              simp [hx, hy]
            · simp [hx]⟩),
          fun t => by
            by_cases h2 : 2 ≤ g t
            · have h1 : 1 ≤ g t := le_trans (by decide : (1 : Fin 3) ≤ 2) h2
              simp [h1, h2]
            · simp [h2]⟩
      invFun := fun ⟨⟨f₁, f₂⟩, hle⟩ =>
        ⟨fun t => if f₁.1 t then 2 else if f₂.1 t then 1 else 0,
          fun {x y} hxy => bool_eqV_inv (f₁.1 x) (f₁.1 y) (f₂.1 x) (f₂.1 y)
            (f₁.2 hxy) (f₂.2 hxy) (hle x) (hle y)⟩
      left_inv := fun ⟨g, hg⟩ => by
        ext t
        match hgt : g t with
        | 0 => simp [hgt]
        | 1 => simp [hgt]
        | 2 => simp [hgt]
      right_inv := fun ⟨⟨f₁, f₂⟩, hle⟩ => by
        ext t
        · exact bool_eqV_right1 (f₁.1 t) (f₂.1 t) (hle t)
        · exact bool_eqV_right2 (f₁.1 t) (f₂.1 t) (hle t) }
  have hcardP : Fintype.card P_comp = 20 := by
    rw [← Fintype.card_congr eqV]
    convert hcardV using 1
  have hcardP' : (Finset.univ.filter (fun p : U × U => p.1 ≤ p.2)).card = 20 := by
    rw [← Fintype.card_subtype]
    convert hcardP using 1
  let S_comp := (U' ×ˢ U').filter (fun p => p.1 ≤ p.2)
  have hU'_mem_iff : ∀ f : U, f ∈ U' ↔ f ≠ f_bot ∧ f ≠ f_top := by
    intro f
    simp [U', Finset.mem_erase, and_comm]
  have hS_comp : S_comp.card = 9 := by
    have hsplit : Finset.univ.filter (fun p : U × U => p.1 ≤ p.2) =
        S_comp ∪
        ((Finset.univ : Finset U).image (fun y => (f_bot, y))) ∪
        (U'.image (fun x => (x, f_top))) ∪
        {(f_top, f_top)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_comp,
        Finset.mem_product, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq, hU'_mem_iff]
      constructor
      · intro hxy
        by_cases hx0 : x = f_bot
        · left; left; right; exact ⟨y, hx0.symm, rfl⟩
        · by_cases hx1 : x = f_top
          · subst hx1
            have hy1 : y = f_top := by
              ext t
              have ht := hxy t
              simp only [f_top] at ht ⊢
              exact Bool.eq_true_of_true_le ht
            right; exact ⟨rfl, hy1⟩
          · by_cases hy1 : y = f_top
            · left; right; exact ⟨x, ⟨hx0, hx1⟩, rfl, hy1.symm⟩
            · by_cases hy0 : y = f_bot
              · subst hy0
                exfalso; apply hx0
                ext t
                have ht := hxy t
                simp only [f_bot] at ht ⊢
                exact Bool.eq_false_of_le_false ht
              · left; left; left; exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      · rintro (((⟨_, hxy⟩ | ⟨y', rfl, rfl⟩) | ⟨x', _, rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · exact hxy
        · intro t; simp [f_bot]
        · intro t; simp [f_top]
        · exact le_rfl
    have hcard_union :
        (S_comp ∪ ((Finset.univ : Finset U).image (fun y => (f_bot, y))) ∪
          (U'.image (fun x => (x, f_top))) ∪ {(f_top, f_top)}).card =
        S_comp.card + 6 + 4 + 1 := by
      have hd1 : Disjoint S_comp ((Finset.univ : Finset U).image (fun y => (f_bot, y))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h2
        rcases h2 with ⟨y', rfl, rfl⟩
        simp [S_comp, hU'_mem_iff] at h1
      have hd2 : Disjoint (S_comp ∪ ((Finset.univ : Finset U).image (fun y => (f_bot, y))))
          (U'.image (fun x => (x, f_top))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h2
        rcases h2 with ⟨x', hx', rfl, rfl⟩
        simp only [Finset.mem_union, S_comp, Finset.mem_filter, Finset.mem_product,
          hU'_mem_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨_, hne⟩, _⟩ | ⟨y', hbot, _⟩
        · exact hne.2 rfl
        · rw [hU'_mem_iff] at hx'; exact hx'.1 hbot.symm
      have hd3 : (f_top, f_top) ∉ S_comp ∪ ((Finset.univ : Finset U).image (fun y => (f_bot, y))) ∪
          (U'.image (fun x => (x, f_top))) := by
        simp [S_comp, hU'_mem_iff, hbt_ne, hbt_ne.symm]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hd3)]
      rw [Finset.card_union_of_disjoint hd2]
      rw [Finset.card_union_of_disjoint hd1]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      rw [Finset.card_univ, hU'_card, Finset.card_singleton]
      have hU6 : Fintype.card U = 6 := by convert hcardU using 1
      omega
    rw [hsplit, hcard_union] at hcardP'
    omega
  -- Split S_comp into diagonal (4) and strict (<, 5)
  let S_lt := (U' ×ˢ U').filter (fun p => p.1 < p.2)
  have hS_lt : S_lt.card = 5 := by
    have hsplit : S_comp = S_lt ∪ U'.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [S_comp, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨⟨hx, hy⟩, hle⟩
        by_cases heq : x = y
        · right; exact ⟨x, hx, rfl, heq⟩
        · left; exact ⟨⟨hx, hy⟩, lt_of_le_of_ne hle heq⟩
      · rintro (⟨hxy, hlt⟩ | ⟨x', hx', rfl, rfl⟩)
        · exact ⟨hxy, le_of_lt hlt⟩
        · exact ⟨⟨hx', hx'⟩, le_rfl⟩
    have hdisj : Disjoint S_lt (U'.image (fun x => (x, x))) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      rcases h2 with ⟨x', _, rfl, rfl⟩
      simp only [S_lt, Finset.mem_filter] at h1
      exact lt_irrefl x' h1.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hU'_card] at hS_comp
    omega
  -- Count incomparable pairs in U'
  let S_gt := (U' ×ˢ U').filter (fun p => p.2 < p.1)
  have hS_gt : S_gt.card = 5 := by
    have hbij : S_lt.card = S_gt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ h
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; cases h; rfl
      · intro ⟨x, y⟩ h
        simp only [S_gt, Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(y, x), by simp only [S_lt, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    omega
  let S_incomp := (U' ×ˢ U').filter (fun p => ¬(p.1 ≤ p.2) ∧ ¬(p.2 ≤ p.1))
  have hS_incomp : S_incomp.card = 2 := by
    have hne : ((U' ×ˢ U').filter (fun p => p.1 ≠ p.2)).card = 12 := by
      have hsplit : U' ×ˢ U' =
          (U' ×ˢ U').filter (fun p => p.1 ≠ p.2) ∪ U'.image (fun x => (x, x)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro ⟨hx, hy⟩
          by_cases h : x = y
          · right; exact ⟨x, hx, rfl, h⟩
          · left; exact ⟨⟨hx, hy⟩, h⟩
        · rintro (⟨hxy, _⟩ | ⟨x', hx', rfl, rfl⟩)
          · exact hxy
          · exact ⟨hx', hx'⟩
      have hdisj : Disjoint ((U' ×ˢ U').filter (fun p => p.1 ≠ p.2)) (U'.image (fun x => (x, x))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h2
        rcases h2 with ⟨x', _, rfl, rfl⟩
        simp at h1
      have hprod : (U' ×ˢ U').card = 16 := by rw [Finset.card_product, hU'_card]
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hU'_card] at hprod
      omega
    have hsplit2 : (U' ×ˢ U').filter (fun p => p.1 ≠ p.2) = S_lt ∪ S_gt ∪ S_incomp := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, S_lt, S_gt, S_incomp]
      constructor
      · intro ⟨hxy, hne⟩
        by_cases h1 : x ≤ y
        · left; left; exact ⟨hxy, lt_of_le_of_ne h1 hne⟩
        · by_cases h2 : y ≤ x
          · left; right; exact ⟨hxy, lt_of_le_of_ne h2 (Ne.symm hne)⟩
          · right; exact ⟨hxy, h1, h2⟩
      · rintro ((⟨hxy, hlt⟩ | ⟨hxy, hgt⟩) | ⟨hxy, h1, _⟩)
        · exact ⟨hxy, ne_of_lt hlt⟩
        · exact ⟨hxy, ne_of_gt hgt⟩
        · exact ⟨hxy, fun heq => h1 (heq ▸ le_rfl)⟩
    have hd1 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      exact absurd (lt_trans h1.2 h2.2) (lt_irrefl x)
    have hd2 : Disjoint (S_lt ∪ S_gt) S_incomp := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_union, S_lt, S_gt, S_incomp, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · exact h2.2.1 (le_of_lt hlt)
      · exact h2.2.2 (le_of_lt hgt)
    rw [hsplit2, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hS_lt, hS_gt] at hne
    omega
  obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.mp (by omega : 0 < S_incomp.card)
  simp only [S_incomp, Finset.mem_filter, Finset.mem_product] at hab_mem
  rcases hab_mem with ⟨⟨haU', hbU'⟩, hnab, hnba⟩
  have hab_ne : a ≠ b := fun h => hnab (h ▸ le_rfl)
  have hS_incomp_eq : S_incomp = {(a, b), (b, a)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [S_incomp, haU', hbU', hnab, hnba]
      · simp [S_incomp, haU', hbU', hnab, hnba]
    · have hpair : ({(a, b), (b, a)} : Finset (U × U)).card = 2 := by
        rw [Finset.card_pair]
        intro h; exact hab_ne (Prod.mk.inj h).1
      omega
  have hcomp_other : ∀ x ∈ U', x ≠ a → x ≠ b → (x ≤ a ∨ a ≤ x) ∧ (x ≤ b ∨ b ≤ x) := by
    intro x hx hxa hxb
    have hx_a : (x, a) ∉ S_incomp := by
      rw [hS_incomp_eq]
      simp [hxa, hxb, hab_ne]
    have hx_b : (x, b) ∉ S_incomp := by
      rw [hS_incomp_eq]
      simp [hxa, hxb, hab_ne.symm]
    simp only [S_incomp, Finset.mem_filter, Finset.mem_product, not_and, not_not] at hx_a hx_b
    constructor
    · by_cases h1 : x ≤ a
      · exact Or.inl h1
      · exact Or.inr (hx_a ⟨hx, haU'⟩ h1)
    · by_cases h1 : x ≤ b
      · exact Or.inl h1
      · exact Or.inr (hx_b ⟨hx, hbU'⟩ h1)
  -- Step C: Meet and Join of a and b in U
  let infU : U → U → U := fun f g =>
    ⟨fun t => f.1 t && g.1 t, fun {x y} hxy =>
      bool_and_le (f.1 x) (f.1 y) (g.1 x) (g.1 y) (f.2 hxy) (g.2 hxy)⟩
  let supU : U → U → U := fun f g =>
    ⟨fun t => f.1 t || g.1 t, fun {x y} hxy =>
      bool_or_le (f.1 x) (f.1 y) (g.1 x) (g.1 y) (f.2 hxy) (g.2 hxy)⟩
  let c : U := infU a b
  let d : U := supU a b
  have hca_le : c ≤ a := fun t => by cases ha : a.1 t <;> cases hb : b.1 t <;> simp [c, infU, ha, hb]
  have hcb_le : c ≤ b := fun t => by cases ha : a.1 t <;> cases hb : b.1 t <;> simp [c, infU, ha, hb]
  have had_le : a ≤ d := fun t => by cases ha : a.1 t <;> cases hb : b.1 t <;> simp [d, supU, ha, hb]
  have hbd_le : b ≤ d := fun t => by cases ha : a.1 t <;> cases hb : b.1 t <;> simp [d, supU, ha, hb]
  have hca : c < a := lt_of_le_of_ne hca_le fun h => hnab (h ▸ hcb_le)
  have hcb : c < b := lt_of_le_of_ne hcb_le fun h => hnba (h ▸ hca_le)
  have had : a < d := lt_of_le_of_ne had_le fun h => hnba (h.symm ▸ hbd_le)
  have hbd : b < d := lt_of_le_of_ne hbd_le fun h => hnab (h.symm ▸ had_le)
  have hnot_both : ¬(c = f_bot ∧ d = f_top) := by
    rintro ⟨hc0, hd1⟩
    have hrem : ((U'.erase a).erase b).card = 2 := by
      have ha1 : a ∈ U' := haU'
      have hb1 : b ∈ U'.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbU'⟩
      rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha1, hU'_card]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((U'.erase a).erase b).card)
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hxU' : x ∈ U' := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    obtain ⟨hca_x, hcb_x⟩ := hcomp_other x hxU' hxa hxb
    rcases hca_x with hxa_le | hax_le <;> rcases hcb_x with hxb_le | hbx_le
    · have : x ≤ f_bot := fun t => by
        have hc0t : c.1 t = false := congr_fun (congr_arg Subtype.val hc0) t
        simp only [c, infU, Bool.and_eq_false_iff] at hc0t
        exact bool_bot_of_le (x.1 t) (a.1 t) (b.1 t) (hxa_le t) (hxb_le t) hc0t
      have : x = f_bot := le_antisymm this (fun t => by simp [f_bot])
      exact (hU'_mem_iff x).mp hxU' |>.1 this
    · exact hnba (le_trans hbx_le hxa_le)
    · exact hnab (le_trans hax_le hxb_le)
    · have : f_top ≤ x := fun t => by
        have hd1t : d.1 t = true := congr_fun (congr_arg Subtype.val hd1) t
        simp only [d, supU, Bool.or_eq_true] at hd1t
        exact bool_top_of_le (x.1 t) (a.1 t) (b.1 t) (hax_le t) (hbx_le t) hd1t
      have : x = f_top := le_antisymm (fun t => by simp [f_top]) this
      exact (hU'_mem_iff x).mp hxU' |>.2 this
  have hc_ne_top : c ≠ f_top := fun h => by
    have : f_top ≤ a := h ▸ hca_le
    have ha1 : a = f_top := le_antisymm (fun t => by simp [f_top]) this
    exact (hU'_mem_iff a).mp haU' |>.2 ha1
  have hd_ne_bot : d ≠ f_bot := fun h => by
    have : a ≤ f_bot := h ▸ had_le
    have ha0 : a = f_bot := le_antisymm this (fun t => by simp [f_bot])
    exact (hU'_mem_iff a).mp haU' |>.1 ha0
  -- Case 1: c = f_bot
  by_cases hc0 : c = f_bot
  · have hd1 : d ≠ f_top := fun h => hnot_both ⟨hc0, h⟩
    have hdU' : d ∈ U' := (hU'_mem_iff d).mpr ⟨hd_ne_bot, hd1⟩
    have hw_add : w true d = w true a + w true b := by
      have hpart :
          Finset.univ.filter (fun m : M => d.1 (src m) = true ∧ d.1 (dst m) = true) =
          Finset.univ.filter (fun m : M => a.1 (src m) = true ∧ a.1 (dst m) = true) ∪
          Finset.univ.filter (fun m : M => b.1 (src m) = true ∧ b.1 (dst m) = true) := by
        ext m
        have hax := a.2 (hm_hom m)
        have hbx := b.2 (hm_hom m)
        have hcx : c.1 (src m) = false := congr_fun (congr_arg Subtype.val hc0) (src m)
        have hcy : c.1 (dst m) = false := congr_fun (congr_arg Subtype.val hc0) (dst m)
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [c, infU, Bool.and_eq_false_iff] at hcx hcy
        exact bool_part_true (a.1 (src m)) (a.1 (dst m)) (b.1 (src m)) (b.1 (dst m)) hax hbx hcx hcy
      have hdisj : Disjoint
          (Finset.univ.filter (fun m : M => a.1 (src m) = true ∧ a.1 (dst m) = true))
          (Finset.univ.filter (fun m : M => b.1 (src m) = true ∧ b.1 (dst m) = true)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_filter] at h1 h2
        have hcx : c.1 (src m) = false := congr_fun (congr_arg Subtype.val hc0) (src m)
        simp [c, infU, h1.2.1, h2.2.1] at hcx
      simp only [w, hpart, Finset.card_union_of_disjoint hdisj]
    have ha_val := hdist_t.2.2.2 a haU'
    have hb_val := hdist_t.2.2.2 b hbU'
    have hd_val := hdist_t.2.2.2 d hdU'
    omega
  -- Case 2: d = f_top
  · by_cases hd1 : d = f_top
    · have hcU' : c ∈ U' := (hU'_mem_iff c).mpr ⟨hc0, hc_ne_top⟩
      have hw_add : w false c = w false a + w false b := by
        have hpart :
            Finset.univ.filter (fun m : M => c.1 (src m) = false ∧ c.1 (dst m) = false) =
            Finset.univ.filter (fun m : M => a.1 (src m) = false ∧ a.1 (dst m) = false) ∪
            Finset.univ.filter (fun m : M => b.1 (src m) = false ∧ b.1 (dst m) = false) := by
          ext m
          have hax := a.2 (hm_hom m)
          have hbx := b.2 (hm_hom m)
          have hdx : d.1 (src m) = true := congr_fun (congr_arg Subtype.val hd1) (src m)
          have hdy : d.1 (dst m) = true := congr_fun (congr_arg Subtype.val hd1) (dst m)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [d, supU, Bool.or_eq_true] at hdx hdy
          exact bool_part_false (a.1 (src m)) (a.1 (dst m)) (b.1 (src m)) (b.1 (dst m)) hax hbx hdx hdy
        have hdisj : Disjoint
            (Finset.univ.filter (fun m : M => a.1 (src m) = false ∧ a.1 (dst m) = false))
            (Finset.univ.filter (fun m : M => b.1 (src m) = false ∧ b.1 (dst m) = false)) := by
          rw [Finset.disjoint_left]
          intro m h1 h2
          simp only [Finset.mem_filter] at h1 h2
          have hdx : d.1 (src m) = true := congr_fun (congr_arg Subtype.val hd1) (src m)
          simp [d, supU, h1.2.1, h2.2.1] at hdx
        simp only [w, hpart, Finset.card_union_of_disjoint hdisj]
      have ha_val := hdist_f.2.2.2 a haU'
      have hb_val := hdist_f.2.2.2 b hbU'
      have hc_val := hdist_f.2.2.2 c hcU'
      omega
    -- Case 3: c ∈ U' and d ∈ U'
    · have hcU' : c ∈ U' := (hU'_mem_iff c).mpr ⟨hc0, hc_ne_top⟩
      have hdU' : d ∈ U' := (hU'_mem_iff d).mpr ⟨hd_ne_bot, hd1⟩
      have hcd : c < d := lt_trans hca had
      have hU'_eq : U' = {c, a, b, d} := by
        have hsub : ({c, a, b, d} : Finset U) ⊆ U' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({c, a, b, d} : Finset U).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
          · exact ne_of_lt hbd
          · simp [hab_ne, ne_of_lt had]
          · simp [ne_of_lt hca, ne_of_lt hcb, ne_of_lt hcd]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hw_lt_f : ∀ f g : U, f < g → w false g < w false f := by
        intro f g hfg
        have hle : f ≤ g := le_of_lt hfg
        have hne : f ≠ g := ne_of_lt hfg
        have hsub : Finset.univ.filter (fun m : M => g.1 (src m) = false ∧ g.1 (dst m) = false) ⊂
            Finset.univ.filter (fun m : M => f.1 (src m) = false ∧ f.1 (dst m) = false) := by
          rw [Finset.ssubset_iff_of_subset]
          · have hdiff : ∃ t : T, f.1 t = false ∧ g.1 t = true := by
              by_contra hno
              apply hne
              ext t
              exact bool_eq_of_le_not (f.1 t) (g.1 t) (hle t) (fun h => hno ⟨t, h⟩)
            obtain ⟨t, hft, hgt⟩ := hdiff
            refine ⟨m_id t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_src, hm_dst]; exact ⟨hft, hft⟩⟩, ?_⟩
            simp [hm_src, hgt]
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact bool_le_false_of (f.1 (src m)) (f.1 (dst m)) (g.1 (src m)) (g.1 (dst m))
              (hle (src m)) (hle (dst m)) hm.1 hm.2
        exact Finset.card_lt_card hsub
      have hw_lt_t : ∀ f g : U, f < g → w true f < w true g := by
        intro f g hfg
        have hle : f ≤ g := le_of_lt hfg
        have hne : f ≠ g := ne_of_lt hfg
        have hsub : Finset.univ.filter (fun m : M => f.1 (src m) = true ∧ f.1 (dst m) = true) ⊂
            Finset.univ.filter (fun m : M => g.1 (src m) = true ∧ g.1 (dst m) = true) := by
          rw [Finset.ssubset_iff_of_subset]
          · have hdiff : ∃ t : T, f.1 t = false ∧ g.1 t = true := by
              by_contra hno
              apply hne
              ext t
              exact bool_eq_of_le_not (f.1 t) (g.1 t) (hle t) (fun h => hno ⟨t, h⟩)
            obtain ⟨t, hft, hgt⟩ := hdiff
            refine ⟨m_id t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_src, hm_dst]; exact ⟨hgt, hgt⟩⟩, ?_⟩
            simp [hm_src, hft]
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            exact bool_le_true_of (f.1 (src m)) (f.1 (dst m)) (g.1 (src m)) (g.1 (dst m))
              (hle (src m)) (hle (dst m)) hm.1 hm.2
        exact Finset.card_lt_card hsub
      have hwcf : w false c = 8 := by
        have h1 := hw_lt_f c a hca
        have h2 := hw_lt_f c b hcb
        have h3 := hw_lt_f a d had
        have hc8 : w false c = 8 ∨ w false c = 5 ∨ w false c = 2 := hdist_f.2.2.2 c hcU'
        have ha8 : w false a = 8 ∨ w false a = 5 ∨ w false a = 2 := hdist_f.2.2.2 a haU'
        have hd8 : w false d = 8 ∨ w false d = 5 ∨ w false d = 2 := hdist_f.2.2.2 d hdU'
        omega
      have hwct : w true c = 2 := by
        have h1 := hw_lt_t c a hca
        have h2 := hw_lt_t c b hcb
        have h3 := hw_lt_t a d had
        have hc8 : w true c = 8 ∨ w true c = 5 ∨ w true c = 2 := hdist_t.2.2.2 c hcU'
        have ha8 : w true a = 8 ∨ w true a = 5 ∨ w true a = 2 := hdist_t.2.2.2 a haU'
        have hd8 : w true d = 8 ∨ w true d = 5 ∨ w true d = 2 := hdist_t.2.2.2 d hdU'
        omega
      -- Crossing morphisms for c must have cardinality 2
      let Cross := Finset.univ.filter (fun m : M => c.1 (src m) = false ∧ c.1 (dst m) = true)
      have hCross : Cross.card = 2 := by
        have hpart : (Finset.univ : Finset M) =
            Finset.univ.filter (fun m : M => c.1 (src m) = false ∧ c.1 (dst m) = false) ∪
            Finset.univ.filter (fun m : M => c.1 (src m) = true  ∧ c.1 (dst m) = true) ∪
            Cross := by
          ext m
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Cross]
          exact ⟨fun _ => bool_cross_cases (c.1 (src m)) (c.1 (dst m)) (c.2 (hm_hom m)), fun _ => trivial⟩
        have hd1' : Disjoint
            (Finset.univ.filter (fun m : M => c.1 (src m) = false ∧ c.1 (dst m) = false))
            (Finset.univ.filter (fun m : M => c.1 (src m) = true  ∧ c.1 (dst m) = true)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; rw [h1.1] at h2; cases h2.1
        have hd2' : Disjoint
            (Finset.univ.filter (fun m : M => c.1 (src m) = false ∧ c.1 (dst m) = false) ∪
             Finset.univ.filter (fun m : M => c.1 (src m) = true  ∧ c.1 (dst m) = true))
            Cross := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_union, Finset.mem_filter, Cross] at h1 h2
          rcases h1 with ⟨_, h1a, h1b⟩ | ⟨_, h1a, h1b⟩
          · rw [h1b] at h2; cases h2.2.2
          · rw [h1a] at h2; cases h2.2.1
        have hsumM := congr_arg Finset.card hpart
        rw [Finset.card_univ, hcardM, Finset.card_union_of_disjoint hd2',
          Finset.card_union_of_disjoint hd1'] at hsumM
        change 12 = w false c + w true c + Cross.card at hsumM
        omega
      -- Reachability monotone function
      let reach : (T → Prop) → U := fun S =>
        ⟨fun t => decide (∃ s, S s ∧ hom_ne s t), fun {x y} hxy => by
          by_cases hx : ∃ s, S s ∧ hom_ne s x
          · rcases hx with ⟨s, hs, hβ⟩
            have hy : ∃ s, S s ∧ hom_ne s y := ⟨s, hs, hom_comp hβ hxy⟩
            have hx' : decide (∃ s, S s ∧ hom_ne s x) = true := decide_eq_true ⟨s, hs, hβ⟩
            have hy' : decide (∃ s, S s ∧ hom_ne s y) = true := decide_eq_true hy
            dsimp only
            rw [hx', hy']
          · have hx' : decide (∃ s, S s ∧ hom_ne s x) = false := decide_eq_false hx
            dsimp only
            rw [hx']
            exact Bool.false_le _⟩
      let X0 : T → Prop := fun t => d.1 t = false
      let X1 : T → Prop := fun t => a.1 t = false ∧ b.1 t = true
      let X2 : T → Prop := fun t => a.1 t = true  ∧ b.1 t = false
      let Y  : T → Prop := fun t => c.1 t = true
      have hX0_ne : ∃ t, X0 t := (hU'_nonconst d hdU').1
      have hY_ne  : ∃ t, Y t  := (hU'_nonconst c hcU').2
      have hX1_ne : ∃ t, X1 t := by
        by_contra hno
        apply hnba
        intro t
        exact bool_x1_of_not (a.1 t) (b.1 t) (fun h => hno ⟨t, h⟩)
      have hX2_ne : ∃ t, X2 t := by
        by_contra hno
        apply hnab
        intro t
        exact bool_x2_of_not (a.1 t) (b.1 t) (fun h => hno ⟨t, h⟩)
      have hU_cases : ∀ f : U, f = f_bot ∨ f = f_top ∨ f = c ∨ f = a ∨ f = b ∨ f = d := by
        intro f
        by_cases h0 : f = f_bot
        · exact Or.inl h0
        · by_cases h1 : f = f_top
          · exact Or.inr (Or.inl h1)
          · have hfU' : f ∈ U' := (hU'_mem_iff f).mpr ⟨h0, h1⟩
            rw [hU'_eq] at hfU'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hfU'
            rcases hfU' with h | h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hm0 : ∃ m : M, X0 (src m) ∧ Y (dst m) := by
        by_contra hno
        obtain ⟨x0, hx0⟩ := hX0_ne
        obtain ⟨y0, hy0⟩ := hY_ne
        have hrx : (reach X0).1 x0 = true := by
          simp only [reach, decide_eq_true_eq]
          exact ⟨x0, hx0, hom_id x0⟩
        have hry : (reach X0).1 y0 = false := by
          simp only [reach, decide_eq_false_iff_not]
          rintro ⟨s, hs, hα⟩
          obtain ⟨m, rfl, rfl⟩ := hm_of_hom hα
          exact hno ⟨m, hs, hy0⟩
        have hdx0 : a.1 x0 = false ∧ b.1 x0 = false := by
          simpa [X0, d, supU, Bool.or_eq_false_iff] using hx0
        have ha_x0 : a.1 x0 = false := hdx0.1
        have hb_x0 : b.1 x0 = false := hdx0.2
        have hc_x0 : c.1 x0 = false := by simp [c, infU, ha_x0]
        rcases hU_cases (reach X0) with h | h | h | h | h | h
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx] at ht; change true = false at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry] at ht; change false = true at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx, hc_x0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx, ha_x0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx, hb_x0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx, hx0] at ht; cases ht
      have hm1 : ∃ m : M, X1 (src m) ∧ Y (dst m) := by
        by_contra hno
        obtain ⟨x0, hx0⟩ := hX0_ne
        obtain ⟨x1, hx1⟩ := hX1_ne
        obtain ⟨y0, hy0⟩ := hY_ne
        have hrx1 : (reach X1).1 x1 = true := by
          simp only [reach, decide_eq_true_eq]
          exact ⟨x1, hx1, hom_id x1⟩
        have hrx0 : (reach X1).1 x0 = false := by
          simp only [reach, decide_eq_false_iff_not]
          rintro ⟨s, hs, hα⟩
          have hd_s : d.1 s = true := by simp [d, supU, hs.2]
          have hd_x0 : d.1 x0 = true := by
            have hle := d.2 hα
            rw [hd_s] at hle
            exact Bool.eq_true_of_true_le hle
          exact Bool.false_ne_true (hx0.symm.trans hd_x0)
        have hry0 : (reach X1).1 y0 = false := by
          simp only [reach, decide_eq_false_iff_not]
          rintro ⟨s, hs, hα⟩
          obtain ⟨m, rfl, rfl⟩ := hm_of_hom hα
          exact hno ⟨m, hs, hy0⟩
        have hcy0 : a.1 y0 = true ∧ b.1 y0 = true := by
          simpa [Y, c, infU, Bool.and_eq_true] using hy0
        have ha_y0 : a.1 y0 = true := hcy0.1
        have hb_y0 : b.1 y0 = true := hcy0.2
        have hd_y0 : d.1 y0 = true := by simp [d, supU, ha_y0]
        rcases hU_cases (reach X1) with h | h | h | h | h | h
        · have ht := congr_fun (congr_arg Subtype.val h) x1
          rw [hrx1] at ht; change true = false at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx0] at ht; change false = true at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hy0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, ha_y0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hb_y0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hd_y0] at ht; cases ht
      have hm2 : ∃ m : M, X2 (src m) ∧ Y (dst m) := by
        by_contra hno
        obtain ⟨x0, hx0⟩ := hX0_ne
        obtain ⟨x2, hx2⟩ := hX2_ne
        obtain ⟨y0, hy0⟩ := hY_ne
        have hrx2 : (reach X2).1 x2 = true := by
          simp only [reach, decide_eq_true_eq]
          exact ⟨x2, hx2, hom_id x2⟩
        have hrx0 : (reach X2).1 x0 = false := by
          simp only [reach, decide_eq_false_iff_not]
          rintro ⟨s, hs, hα⟩
          have hd_s : d.1 s = true := by simp [d, supU, hs.1]
          have hd_x0 : d.1 x0 = true := by
            have hle := d.2 hα
            rw [hd_s] at hle
            exact Bool.eq_true_of_true_le hle
          exact Bool.false_ne_true (hx0.symm.trans hd_x0)
        have hry0 : (reach X2).1 y0 = false := by
          simp only [reach, decide_eq_false_iff_not]
          rintro ⟨s, hs, hα⟩
          obtain ⟨m, rfl, rfl⟩ := hm_of_hom hα
          exact hno ⟨m, hs, hy0⟩
        have hcy0 : a.1 y0 = true ∧ b.1 y0 = true := by
          simpa [Y, c, infU, Bool.and_eq_true] using hy0
        have ha_y0 : a.1 y0 = true := hcy0.1
        have hb_y0 : b.1 y0 = true := hcy0.2
        have hd_y0 : d.1 y0 = true := by simp [d, supU, ha_y0]
        rcases hU_cases (reach X2) with h | h | h | h | h | h
        · have ht := congr_fun (congr_arg Subtype.val h) x2
          rw [hrx2] at ht; change true = false at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) x0
          rw [hrx0] at ht; change false = true at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hy0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, ha_y0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hb_y0] at ht; cases ht
        · have ht := congr_fun (congr_arg Subtype.val h) y0
          rw [hry0, hd_y0] at ht; cases ht
      obtain ⟨m0, hm0x, hm0y⟩ := hm0
      obtain ⟨m1, hm1x, hm1y⟩ := hm1
      obtain ⟨m2, hm2x, hm2y⟩ := hm2
      have hm0C : m0 ∈ Cross := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hm0y⟩
        have ha0 : a.1 (src m0) = false :=
          (by simpa [X0, d, supU, Bool.or_eq_false_iff] using hm0x : a.1 (src m0) = false ∧ b.1 (src m0) = false).1
        simp [c, infU, ha0]
      have hm1C : m1 ∈ Cross :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, infU, hm1x.1], hm1y⟩
      have hm2C : m2 ∈ Cross :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, infU, hm2x.2], hm2y⟩
      have h01 : m0 ≠ m1 := fun h => by
        have h1 : d.1 (src m0) = false := hm0x
        have h2 : d.1 (src m1) = true := by simp [d, supU, hm1x.2]
        rw [h] at h1
        exact Bool.false_ne_true (h1.symm.trans h2)
      have h02 : m0 ≠ m2 := fun h => by
        have h1 : d.1 (src m0) = false := hm0x
        have h2 : d.1 (src m2) = true := by simp [d, supU, hm2x.1]
        rw [h] at h1
        exact Bool.false_ne_true (h1.symm.trans h2)
      have h12 : m1 ≠ m2 := fun h => by
        have h1 : a.1 (src m1) = false := hm1x.1
        have h2 : a.1 (src m2) = true := hm2x.1
        rw [h] at h1
        exact Bool.false_ne_true (h1.symm.trans h2)
      have hsub3 : ({m0, m1, m2} : Finset M) ⊆ Cross := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      have hcard3 : ({m0, m1, m2} : Finset M).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
        simp [h01, h02]
      have hle3 := Finset.card_le_card hsub3
      omega

end CountingHelpers

end OMA.P_mo_163397

open OMA.P_mo_163397

theorem OMA.solution : type_of% @OMA.S_mo_163397.main := by
  classical
  rintro ⟨T, instT, hRep⟩
  letI := instT
  have hsubInd : ∀ (a b : Ind5) (f g : a ⟶ b), Subsingleton (f ⟶ g) :=
    fun _ _ _ _ => ⟨fun x y => by cases x; cases y; rfl⟩
  have hinhInd : ∀ (a b : Ind5) (f g : a ⟶ b), f ⟶ g := fun _ _ _ _ => PUnit.unit
  obtain ⟨eInd⟩ := hRep Ind5
  let M := Σ (x y : T), (x ⟶ y)
  let eqPseudInd : Pseudofunctor T Ind5 ≃ (M → Hom5) :=
    (@pseudoEquiv T Ind5 _ _ hsubInd hinhInd).trans
      { toFun := fun ⟨_, m⟩ ⟨x, y, f⟩ => m f
        invFun := fun g => ⟨fun _ => PUnit.unit, fun {x y} f => g ⟨x, y, f⟩⟩
        left_inv := fun ⟨o, m⟩ => by
          have ho : o = fun _ => PUnit.unit := funext fun _ => Subsingleton.elim _ _
          subst ho
          rfl
        right_inv := fun _ => rfl }
  let eqTwoInd : TwoVarPseudofunctor ArrowBicat ArrowBicat Ind5 ≃ (Fin 12 → Hom5) :=
    (@twoVarArrowEquiv Ind5 _ hsubInd hinhInd).trans
      { toFun := fun ⟨_, hm, vm⟩ =>
          ![(hm false).1, (hm false).2.1, (hm false).2.2,
            (hm true).1,  (hm true).2.1,  (hm true).2.2,
            (vm false).1, (vm false).2.1, (vm false).2.2,
            (vm true).1,  (vm true).2.1,  (vm true).2.2]
        invFun := fun v =>
          ⟨fun _ _ => PUnit.unit,
            fun a => if a then (v 3, v 4, v 5) else (v 0, v 1, v 2),
            fun b => if b then (v 9, v 10, v 11) else (v 6, v 7, v 8)⟩
        left_inv := fun ⟨o, hm, vm⟩ => by
          have ho : o = fun _ _ => PUnit.unit := funext fun _ => funext fun _ => Subsingleton.elim _ _
          subst ho
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · funext a; cases a <;> rfl
          · funext b; cases b <;> rfl
        right_inv := fun v => by
          funext i
          fin_cases i <;> rfl }
  let eqM : (M → Hom5) ≃ (Fin 12 → Hom5) := eqPseudInd.symm.trans (eInd.trans eqTwoInd)
  letI : Finite M := ind5_card_fin M eqM
  letI : Fintype M := Fintype.ofFinite M
  have hcardM_pow : Fintype.card (M → Hom5) = Fintype.card (Fin 12 → Hom5) :=
    Fintype.card_congr eqM
  simp only [Fintype.card_fun, Fintype.card_fin, hom5_card] at hcardM_pow
  have hcardM : Fintype.card M = 12 := by
    by_contra hne
    have hlt_or_gt : Fintype.card M < 12 ∨ 12 < Fintype.card M := Nat.lt_or_gt_of_ne hne
    rcases hlt_or_gt with hlt | hgt
    · have : 5 ^ Fintype.card M < 5 ^ 12 := Nat.pow_lt_pow_right (by omega) hlt
      omega
    · have : 5 ^ 12 < 5 ^ Fintype.card M := Nat.pow_lt_pow_right (by omega) hgt
      omega
  let injT : T ↪ M :=
    { toFun := fun t => ⟨t, t, 𝟙 t⟩
      inj' := fun t₁ t₂ h => by
        cases h
        rfl }
  letI : Finite T := Finite.of_injective injT injT.injective
  letI : Fintype T := Fintype.ofFinite T
  have hnonemptyT : Nonempty T := by
    by_contra hne
    haveI : IsEmpty T := not_nonempty_iff.mp hne
    haveI : IsEmpty M := ⟨fun ⟨x, _, _⟩ => isEmptyElim x⟩
    have := Fintype.card_eq_zero (α := M)
    omega
  -- Monotone maps T -> Bool
  let U := { f : T → Bool // ∀ {x y : T}, Nonempty (x ⟶ y) → f x ≤ f y }
  let hsubArr : ∀ (a b : ArrowBicat) (f g : a ⟶ b), Subsingleton (f ⟶ g) :=
    fun _ _ _ _ => ⟨fun x y => by cases x; cases y; rfl⟩
  let hinhArr : ∀ (a b : ArrowBicat) (f g : a ⟶ b), f ⟶ g := fun _ _ _ _ => PUnit.unit
  obtain ⟨eArr⟩ := hRep ArrowBicat
  let eqPseudArr : Pseudofunctor T ArrowBicat ≃ U :=
    (@pseudoEquiv T ArrowBicat _ _ hsubArr hinhArr).trans
      { toFun := fun ⟨o, m⟩ =>
          ⟨fun t => o t, fun {x y} ⟨α⟩ => (arrowHom_nonempty_iff (o x) (o y)).mp ⟨m α⟩⟩
        invFun := fun ⟨f, hf⟩ =>
          ⟨fun t => f t, fun {x y} α => Classical.choice ((arrowHom_nonempty_iff (f x) (f y)).mpr (hf ⟨α⟩))⟩
        left_inv := fun ⟨o, m⟩ => by
          have hsubB : ∀ x y : Bool, Subsingleton (ArrowHom x y) :=
            fun x y => by cases x <;> cases y <;> dsimp [ArrowHom] <;> infer_instance
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext x y α
          exact @Subsingleton.elim _ (hsubB _ _) _ _
        right_inv := fun ⟨f, hf⟩ => rfl }
  let eqTwoArr : TwoVarPseudofunctor ArrowBicat ArrowBicat ArrowBicat ≃ ArrBox :=
    (@twoVarArrowEquiv ArrowBicat _ hsubArr hinhArr).trans
      { toFun := fun ⟨o, hm, vm⟩ =>
          ⟨fun a b => o a b,
            (arrowHom_nonempty_iff (o false false) (o false true)).mp ⟨(hm false).2.1⟩,
            (arrowHom_nonempty_iff (o true false)  (o true true)).mp  ⟨(hm true).2.1⟩,
            (arrowHom_nonempty_iff (o false false) (o true false)).mp ⟨(vm false).2.1⟩,
            (arrowHom_nonempty_iff (o false true)  (o true true)).mp  ⟨(vm true).2.1⟩⟩
        invFun := fun ⟨o, h0, h1, v0, v1⟩ =>
          ⟨fun a b => o a b,
            fun a =>
              (Classical.choice ((arrowHom_nonempty_iff (o a false) (o a false)).mpr le_rfl),
               Classical.choice ((arrowHom_nonempty_iff (o a false) (o a true)).mpr (by cases a <;> assumption)),
               Classical.choice ((arrowHom_nonempty_iff (o a true)  (o a true)).mpr le_rfl)),
            fun b =>
              (Classical.choice ((arrowHom_nonempty_iff (o false b) (o false b)).mpr le_rfl),
               Classical.choice ((arrowHom_nonempty_iff (o false b) (o true b)).mpr (by cases b <;> assumption)),
               Classical.choice ((arrowHom_nonempty_iff (o true b)  (o true b)).mpr le_rfl))⟩
        left_inv := fun ⟨o, hm, vm⟩ => by
          have hsubB : ∀ x y : Bool, Subsingleton (ArrowHom x y) := by
            intro x y; cases x <;> cases y <;> dsimp [ArrowHom] <;> infer_instance
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
          · funext a
            exact Prod.ext (@Subsingleton.elim _ (hsubB _ _) _ _)
              (Prod.ext (@Subsingleton.elim _ (hsubB _ _) _ _) (@Subsingleton.elim _ (hsubB _ _) _ _))
          · funext b
            exact Prod.ext (@Subsingleton.elim _ (hsubB _ _) _ _)
              (Prod.ext (@Subsingleton.elim _ (hsubB _ _) _ _) (@Subsingleton.elim _ (hsubB _ _) _ _))
        right_inv := fun ⟨o, h0, h1, v0, v1⟩ => rfl }
  have hcardU : Fintype.card U = 6 := by
    have h1 : Fintype.card U = Fintype.card ArrBox :=
      Fintype.card_congr (eqPseudArr.symm.trans (eArr.trans eqTwoArr))
    exact h1.trans arrBox_card
  -- Monotone maps T -> Fin 3
  let V := { g : T → Fin 3 // ∀ {x y : T}, Nonempty (x ⟶ y) → g x ≤ g y }
  let hsubP3 : ∀ (a b : Poset3) (f g : a ⟶ b), Subsingleton (f ⟶ g) :=
    fun _ _ _ _ => ⟨fun x y => by cases x; cases y; rfl⟩
  let hinhP3 : ∀ (a b : Poset3) (f g : a ⟶ b), f ⟶ g := fun _ _ _ _ => PUnit.unit
  obtain ⟨eP3⟩ := hRep Poset3
  let eqPseudP3 : Pseudofunctor T Poset3 ≃ V :=
    (@pseudoEquiv T Poset3 _ _ hsubP3 hinhP3).trans
      { toFun := fun ⟨o, m⟩ => ⟨o, fun {x y} ⟨α⟩ => (m α).down⟩
        invFun := fun ⟨g, hg⟩ => ⟨g, fun {x y} α => ⟨hg ⟨α⟩⟩⟩
        left_inv := fun ⟨o, m⟩ => rfl
        right_inv := fun ⟨g, hg⟩ => rfl }
  let eqTwoP3 : TwoVarPseudofunctor ArrowBicat ArrowBicat Poset3 ≃ P3Box :=
    (@twoVarArrowEquiv Poset3 _ hsubP3 hinhP3).trans
      { toFun := fun ⟨o, hm, vm⟩ =>
          ⟨o, (hm false).2.1.down, (hm true).2.1.down, (vm false).2.1.down, (vm true).2.1.down⟩
        invFun := fun ⟨o, h0, h1, v0, v1⟩ =>
          ⟨o,
            fun a => (⟨le_rfl⟩, ⟨by cases a <;> assumption⟩, ⟨le_rfl⟩),
            fun b => (⟨le_rfl⟩, ⟨by cases b <;> assumption⟩, ⟨le_rfl⟩)⟩
        left_inv := fun ⟨o, hm, vm⟩ => rfl
        right_inv := fun ⟨o, h0, h1, v0, v1⟩ => rfl }
  have hcardV : Fintype.card V = 20 := by
    have h1 : Fintype.card V = Fintype.card P3Box :=
      Fintype.card_congr (eqPseudP3.symm.trans (eP3.trans eqTwoP3))
    exact h1.trans p3Box_card
  -- Split5 weight counts
  have hw_sum : ∀ side : Bool,
      ∑ f : U, 5 ^ (Finset.univ.filter (fun m : M => f.1 m.1 = side ∧ f.1 m.2.1 = side)).card =
      5 ^ 12 + 5 ^ 8 + 2 * 5 ^ 5 + 5 ^ 2 + 1 := by
    intro side
    let hsubS : ∀ (a b : Split5 side) (f g : a ⟶ b), Subsingleton (f ⟶ g) :=
      fun _ _ _ _ => ⟨fun x y => by cases x; cases y; rfl⟩
    let hinhS : ∀ (a b : Split5 side) (f g : a ⟶ b), f ⟶ g := fun _ _ _ _ => PUnit.unit
    obtain ⟨eS⟩ := hRep (Split5 side)
    let eqPseudS :
        Pseudofunctor T (Split5 side) ≃
          Σ (f : U), ({ m : M // f.1 m.1 = side ∧ f.1 m.2.1 = side } → Hom5) :=
      (@pseudoEquiv T (Split5 side) _ _ hsubS hinhS).trans
        { toFun := fun ⟨o, m⟩ =>
            let hf : ∀ {x y : T}, Nonempty (x ⟶ y) → o x ≤ o y :=
              fun {x y} ⟨α⟩ => (split5Hom_nonempty_iff side (o x) (o y)).mp ⟨m α⟩
            ⟨⟨o, hf⟩, fun ⟨⟨x, y, α⟩, hxy⟩ =>
              let v := (split5HomEquiv side (o x) (o y) (hf ⟨α⟩)) (m α)
              by rw [if_pos hxy] at v; exact v⟩
          invFun := fun ⟨⟨f, hf⟩, g⟩ =>
            ⟨f, fun {x y} α =>
              (split5HomEquiv side (f x) (f y) (hf ⟨α⟩)).symm
                (if h : f x = side ∧ f y = side then by rw [if_pos h]; exact g ⟨⟨x, y, α⟩, h⟩
                 else by rw [if_neg h]; exact PUnit.unit)⟩
          left_inv := fun ⟨o, m⟩ => by
            refine Sigma.ext rfl (heq_of_eq ?_)
            funext x y α
            dsimp only
            split_ifs with h
            · simp only [eq_mp_eq_cast, eq_mpr_eq_cast, cast_cast, cast_eq,
                Equiv.symm_apply_apply]
            · exact @Subsingleton.elim _ (split5Hom_subsingleton side (o x) (o y) h) _ _
          right_inv := fun ⟨⟨f, hf⟩, g⟩ => by
            refine Sigma.ext rfl (heq_of_eq ?_)
            funext ⟨⟨x, y, α⟩, hxy⟩
            dsimp only
            rw [Equiv.apply_symm_apply]
            simp only [dif_pos hxy, eq_mp_eq_cast, eq_mpr_eq_cast, cast_cast, cast_eq] }
    have hcardL :
        Fintype.card (Σ (f : U), ({ m : M // f.1 m.1 = side ∧ f.1 m.2.1 = side } → Hom5)) =
          ∑ f : U, 5 ^ (Finset.univ.filter (fun m : M => f.1 m.1 = side ∧ f.1 m.2.1 = side)).card := by
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.card_fun, hom5_card, Fintype.card_subtype]
    have hcardEq :
        Fintype.card (Σ (f : U), ({ m : M // f.1 m.1 = side ∧ f.1 m.2.1 = side } → Hom5)) =
          Fintype.card
            (Σ (obj : Bool → Bool → Split5 side),
              (∀ a : Bool, ArrowMaps (Split5 side) (obj a)) ×
              (∀ b : Bool, ArrowMaps (Split5 side) (fun a => obj a b))) :=
      Fintype.card_congr (eqPseudS.symm.trans (eS.trans (@twoVarArrowEquiv (Split5 side) _ hsubS hinhS)))
    rw [← hcardL, hcardEq]
    exact split5_twoVar_card side
  exact combo_contradiction T M hnonemptyT hcardM
    (fun x y => Nonempty (x ⟶ y)) (fun t => ⟨𝟙 t⟩)
    (fun ⟨α⟩ ⟨β⟩ => ⟨α ≫ β⟩)
    (fun m => m.1) (fun m => m.2.1) (fun m => ⟨m.2.2⟩)
    (fun ⟨α⟩ => ⟨⟨_, _, α⟩, rfl, rfl⟩)
    (fun t => ⟨t, t, 𝟙 t⟩) (fun _ => rfl) (fun _ => rfl)
    hcardU hcardV hw_sum
