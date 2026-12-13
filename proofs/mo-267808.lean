import OMAStatements.S_mo_267808
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_267808

namespace OMA.P_mo_267808

universe u v w w₁ w₂ w₃

lemma uliftExt {α : Type u} {a b : ULift.{v} α} (h : a.down = b.down) : a = b := by
  cases a; cases b; exact congrArg ULift.up h

-- ============================================================================
-- 0. General Helpers for Categories, Casts, Isos, and Directed Posets
-- ============================================================================

def castHom {Obj : Type v} {C : Cat.{v, w} Obj} {X₁ X₂ Y₁ Y₂ : Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hY ▸ hX ▸ f

@[simp] lemma castHom_rfl {Obj : Type v} {C : Cat.{v, w} Obj} {X Y : Obj}
    (f : C.Hom X Y) : castHom (C := C) rfl rfl f = f := rfl

lemma castHom_trans {Obj : Type v} {C : Cat.{v, w} Obj}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (hX₁ : X₁ = X₂) (hY₁ : Y₁ = Y₂) (hX₂ : X₂ = X₃) (hY₂ : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    castHom (C := C) hX₂ hY₂ (castHom (C := C) hX₁ hY₁ f) =
      castHom (C := C) (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hY₁; cases hX₂; cases hY₂; rfl

lemma castHom_comp {Obj : Type v} {C : Cat.{v, w} Obj}
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (castHom (C := C) hY hZ g) (castHom (C := C) hX hY f) =
      castHom (C := C) hX hZ (C.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

lemma castHom_id {Obj : Type v} {C : Cat.{v, w} Obj} {X₁ X₂ : Obj}
    (hX : X₁ = X₂) :
    castHom (C := C) hX hX (C.id X₁) = C.id X₂ := by
  cases hX; rfl

lemma map_castHom {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂}
    (F : Functor C D) {X₁ X₂ Y₁ Y₂ : Obj₁}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) :
    F.map (castHom (C := C) hX hY f) =
      castHom (C := D) (congrArg F.obj hX) (congrArg F.obj hY) (F.map f) := by
  cases hX; cases hY; rfl

lemma functor_eq_map {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂}
    {F₁ F₂ : Functor C D} (h : F₁ = F₂) {X Y : Obj₁} (f : C.Hom X Y) :
    castHom (C := D) (congrFun (congrArg Functor.obj h) X)
      (congrFun (congrArg Functor.obj h) Y) (F₁.map f) = F₂.map f := by
  cases h; rfl

lemma functorComp_eq_obj {Obj₁ : Type w₁} {Obj₂ : Type w₂} {Obj₃ : Type w₃}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂} {E : Cat.{w₃, w} Obj₃}
    {G : Functor D E} {F : Functor C D} {H : Functor C E}
    (h : functorComp G F = H) (X : Obj₁) :
    G.obj (F.obj X) = H.obj X :=
  congrFun (congrArg Functor.obj h) X

lemma functorComp_eq_map {Obj₁ : Type w₁} {Obj₂ : Type w₂} {Obj₃ : Type w₃}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂} {E : Cat.{w₃, w} Obj₃}
    {G : Functor D E} {F : Functor C D} {H : Functor C E}
    (h : functorComp G F = H) {X Y : Obj₁} (f : C.Hom X Y) :
    castHom (C := E) (functorComp_eq_obj h X) (functorComp_eq_obj h Y)
      (G.map (F.map f)) = H.map f :=
  functor_eq_map h f

lemma functor_ext {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂}
    {F₁ F₂ : Functor C D}
    (hobj : ∀ X, F₁.obj X = F₂.obj X)
    (hmap : ∀ {X Y} (f : C.Hom X Y),
      castHom (C := D) (hobj X) (hobj Y) (F₁.map f) = F₂.map f) :
    F₁ = F₂ := by
  cases F₁ with
  | mk o₁ m₁ _ _ =>
    cases F₂ with
    | mk o₂ m₂ _ _ =>
      have ho : o₁ = o₂ := funext hobj
      subst ho
      have hm : @m₁ = @m₂ := by
        funext X Y f
        exact hmap f
      subst hm
      rfl

def isoSymm {Obj : Type v} {C : Cat.{v, u} Obj} {X Y : Obj}
    (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def isoTrans {Obj : Type v} {C : Cat.{v, u} Obj} {X Y Z : Obj}
    (e₁ : Iso C X Y) (e₂ : Iso C Y Z) : Iso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

def isoCast {Obj : Type v} {C : Cat.{v, u} Obj} {X₁ X₂ Y₁ Y₂ : Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (e : Iso C X₁ Y₁) : Iso C X₂ Y₂ where
  hom := castHom (C := C) hX hY e.hom
  inv := castHom (C := C) hY hX e.inv
  hom_inv := by cases hX; cases hY; exact e.hom_inv
  inv_hom := by cases hX; cases hY; exact e.inv_hom

lemma exists_upper_fin (I : DirPoset.{u}) :
    ∀ (n : Nat) (f : Fin n → I.Idx), ∃ k : I.Idx, ∀ a : Fin n, I.le (f a) k
  | 0, _ =>
    let ⟨k⟩ := I.nonempty
    ⟨k, fun a => Fin.elim0 a⟩
  | n + 1, f => by
    obtain ⟨k₁, hk₁⟩ := exists_upper_fin I n (fun a => f a.castSucc)
    obtain ⟨k, hk1, hk2⟩ := I.directed k₁ (f (Fin.last n))
    refine ⟨k, fun a => ?_⟩
    refine Fin.lastCases ?_ ?_ a
    · exact hk2
    · intro b
      exact I.trans (hk₁ b) hk1

lemma colim_unique_iso {Obj : Type v} {C : Cat.{v, u} Obj} {I : DirPoset.{u}}
    {D : DirDiag C I} {c₁ c₂ : DirCocone C D}
    (h₁ : IsDirColim C c₁) (h₂ : IsDirColim C c₂) :
    ∃ (e : Iso C c₁.pt c₂.pt),
      (∀ i, C.comp e.hom (c₁.ι i) = c₂.ι i) ∧
      (∀ i, C.comp e.inv (c₂.ι i) = c₁.ι i) := by
  obtain ⟨u, hu, hu_uniq⟩ := h₁ c₂
  obtain ⟨v, hv, hv_uniq⟩ := h₂ c₁
  have hvu : C.comp v u = C.id c₁.pt := by
    have h1 : ∀ i, C.comp (C.comp v u) (c₁.ι i) = c₁.ι i := by
      intro i
      rw [C.comp_assoc, hu i, hv i]
    have h2 : ∀ i, C.comp (C.id c₁.pt) (c₁.ι i) = c₁.ι i := fun i => C.id_comp _
    obtain ⟨w, _, hw⟩ := h₁ c₁
    exact (hw (C.comp v u) h1).trans (hw (C.id c₁.pt) h2).symm
  have huv : C.comp u v = C.id c₂.pt := by
    have h1 : ∀ i, C.comp (C.comp u v) (c₂.ι i) = c₂.ι i := by
      intro i
      rw [C.comp_assoc, hv i, hu i]
    have h2 : ∀ i, C.comp (C.id c₂.pt) (c₂.ι i) = c₂.ι i := fun i => C.id_comp _
    obtain ⟨w, _, hw⟩ := h₂ c₂
    exact (hw (C.comp u v) h1).trans (hw (C.id c₂.pt) h2).symm
  exact ⟨⟨u, v, huv, hvu⟩, hu, hv⟩

-- ============================================================================
-- 1. Directed Colimits in SetCat (needed for both Part 1 and Part 2)
-- ============================================================================

def setColimRel {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I)
    (p q : Σ i : I.Idx, D.obj i) : Prop :=
  ∃ (k : I.Idx) (hi : I.le p.1 k) (hj : I.le q.1 k), D.map hi p.2 = D.map hj q.2

lemma setColimRel_equiv {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    Equivalence (setColimRel D) where
  refl p := ⟨p.1, I.refl p.1, I.refl p.1, rfl⟩
  symm := fun ⟨k, hi, hj, h⟩ => ⟨k, hj, hi, h.symm⟩
  trans := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k₁, hi₁, hj₁, h₁⟩ ⟨k₂, hj₂, hl₂, h₂⟩
    obtain ⟨k, hk₁, hk₂⟩ := I.directed k₁ k₂
    refine ⟨k, I.trans hi₁ hk₁, I.trans hl₂ hk₂, ?_⟩
    have e1 : D.map (I.trans hi₁ hk₁) x = D.map hk₁ (D.map hi₁ x) :=
      congrFun (D.map_trans hi₁ hk₁) x
    have e2 : D.map (I.trans hj₁ hk₁) y = D.map hk₁ (D.map hj₁ y) :=
      congrFun (D.map_trans hj₁ hk₁) y
    have e3 : D.map (I.trans hj₂ hk₂) y = D.map hk₂ (D.map hj₂ y) :=
      congrFun (D.map_trans hj₂ hk₂) y
    have e4 : D.map (I.trans hl₂ hk₂) z = D.map hk₂ (D.map hl₂ z) :=
      congrFun (D.map_trans hl₂ hk₂) z
    rw [e1, h₁, ← e2, e3, h₂, ← e4]

def setColimSetoid {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    Setoid (Σ i : I.Idx, D.obj i) where
  r := setColimRel D
  iseqv := setColimRel_equiv D

def setColimObj {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) : Type u :=
  Quotient (setColimSetoid D)

def setColimCocone {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    DirCocone SetCat.{u} D where
  pt := setColimObj D
  ι i x := Quotient.mk (setColimSetoid D) ⟨i, x⟩
  comm {i j} h := by
    funext x
    apply Quotient.sound
    exact ⟨j, I.refl j, h, congrFun (D.map_refl j) (D.map h x)⟩

lemma setColim_isDirColim {I : DirPoset.{u}} (D : DirDiag SetCat.{u} I) :
    IsDirColim SetCat.{u} (setColimCocone D) := by
  intro c'
  let u : setColimObj D → c'.pt :=
    Quotient.lift (fun p => c'.ι p.1 p.2) (by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, h⟩
      have h1 : c'.ι k (D.map hi x) = c'.ι i x := congrFun (c'.comm hi) x
      have h2 : c'.ι k (D.map hj y) = c'.ι j y := congrFun (c'.comm hj) y
      rw [← h1, h, h2])
  refine ⟨u, fun i => rfl, fun u' hu' => ?_⟩
  funext q
  refine Quotient.inductionOn q (fun ⟨i, x⟩ => ?_)
  exact congrFun (hu' i) x

lemma hasDirColims_setCat : HasDirColims SetCat.{u} :=
  fun _ D => ⟨setColimCocone D, setColim_isDirColim D⟩

lemma setColim_surj {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c) (x : c.pt) :
    ∃ (i : I.Idx) (a : D.obj i), c.ι i a = x := by
  obtain ⟨e, he1, _⟩ := colim_unique_iso (setColim_isDirColim D) hc
  have hx : e.hom (e.inv x) = x := congrFun e.hom_inv x
  obtain ⟨⟨i, a⟩, hq⟩ := Quotient.exists_rep (e.inv x)
  refine ⟨i, a, ?_⟩
  have h1 : e.hom (Quotient.mk (setColimSetoid D) ⟨i, a⟩) = c.ι i a :=
    congrFun (he1 i) a
  rw [← h1, hq, hx]

lemma setColim_eq_iff {I : DirPoset.{u}} {D : DirDiag SetCat.{u} I}
    {c : DirCocone SetCat.{u} D} (hc : IsDirColim SetCat.{u} c)
    {i j : I.Idx} {a : D.obj i} {b : D.obj j} (h : c.ι i a = c.ι j b) :
    ∃ (k : I.Idx) (hi : I.le i k) (hj : I.le j k), D.map hi a = D.map hj b := by
  obtain ⟨e, _, he2⟩ := colim_unique_iso (setColim_isDirColim D) hc
  have h1 : e.inv (c.ι i a) = Quotient.mk (setColimSetoid D) ⟨i, a⟩ :=
    congrFun (he2 i) a
  have h2 : e.inv (c.ι j b) = Quotient.mk (setColimSetoid D) ⟨j, b⟩ :=
    congrFun (he2 j) b
  have hq : Quotient.mk (setColimSetoid D) ⟨i, a⟩ = Quotient.mk (setColimSetoid D) ⟨j, b⟩ := by
    rw [← h1, h, h2]
  exact Quotient.exact hq

-- ============================================================================
-- 2. Part 1: Directed Colimits in FinSetLe n and Their Absoluteness
-- ============================================================================

lemma exists_surj_stage_finSetLe (n : Nat) {I : DirPoset.{u}}
    (D : DirDiag (FinSetLe.{u} n) I) :
    ∃ k : I.Idx, Function.Surjective ((setColimCocone (mapDirDiag (finSetLeToSet n) D)).ι k) := by
  let DS := mapDirDiag (finSetLeToSet n) D
  let cS := setColimCocone DS
  by_contra hnot
  have hstep : ∀ (m : Nat),
      ∃ (xs : Fin m → setColimObj DS), Function.Injective xs := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun a => Fin.elim0 a⟩
    | succ m ih =>
      obtain ⟨xs, hxs⟩ := ih
      have hrep : ∀ r : Fin m, ∃ (i : I.Idx) (a : DS.obj i), cS.ι i a = xs r :=
        fun r => setColim_surj (setColim_isDirColim DS) (xs r)
      choose idx elem helem using hrep
      obtain ⟨k, hk⟩ := exists_upper_fin I m idx
      have hnotk : ¬ Function.Surjective (cS.ι k) := fun hs => hnot ⟨k, hs⟩
      have hex : ∃ y : setColimObj DS, ∀ a : DS.obj k, cS.ι k a ≠ y := by
        by_contra h1
        apply hnotk
        intro y
        by_contra h2
        exact h1 ⟨y, fun a ha => h2 ⟨a, ha⟩⟩
      obtain ⟨y, hy⟩ := hex
      refine ⟨Fin.snoc xs y, ?_⟩
      intro r₁ r₂
      refine Fin.lastCases ?_ ?_ r₁
      · refine Fin.lastCases ?_ ?_ r₂
        · intro _; rfl
        · intro b heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          have hb : cS.ι k (DS.map (hk b) (elem b)) = y :=
            (congrFun (cS.comm (hk b)) (elem b)).trans ((helem b).trans heq.symm)
          exact False.elim (hy _ hb)
      · intro a
        refine Fin.lastCases ?_ ?_ r₂
        · intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          have ha : cS.ι k (DS.map (hk a) (elem a)) = y :=
            (congrFun (cS.comm (hk a)) (elem a)).trans ((helem a).trans heq)
          exact False.elim (hy _ ha)
        · intro b heq
          simp only [Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hxs heq)
  obtain ⟨xs, hxs⟩ := hstep (n + 1)
  have hrep : ∀ r : Fin (n + 1), ∃ (i : I.Idx) (a : DS.obj i), cS.ι i a = xs r :=
    fun r => setColim_surj (setColim_isDirColim DS) (xs r)
  choose idx elem helem using hrep
  obtain ⟨k, hk⟩ := exists_upper_fin I (n + 1) idx
  let g : Fin (n + 1) → Fin (D.obj k).down.val :=
    fun r => (DS.map (hk r) (elem r)).down
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ hEq
    apply hxs
    exact (helem r₁).symm.trans
      ((congrFun (cS.comm (hk r₁)) (elem r₁)).symm.trans
        ((congrArg (cS.ι k) (uliftExt hEq)).trans
          ((congrFun (cS.comm (hk r₂)) (elem r₂)).trans (helem r₂))))
  have hcard := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin] at hcard
  have hle : (D.obj k).down.val ≤ n := (D.obj k).down.property
  omega

lemma exists_fin_equiv_of_surj {Q : Type u} :
    ∀ (d : Nat) (f : Fin d → Q), Function.Surjective f →
      ∃ (m : Nat) (_ : m ≤ d), Nonempty (Fin m ≃ Q)
  | 0, f, hf =>
    ⟨0, Nat.le_refl 0, ⟨{
      toFun := Fin.elim0
      invFun := fun q => (hf q).choose
      left_inv := fun a => Fin.elim0 a
      right_inv := fun q => Fin.elim0 (hf q).choose
    }⟩⟩
  | d + 1, f, hf => by
    by_cases hmem : ∃ a : Fin d, f a.castSucc = f (Fin.last d)
    · obtain ⟨a₀, ha₀⟩ := hmem
      have hf' : Function.Surjective (fun a : Fin d => f a.castSucc) := by
        intro q
        obtain ⟨b, hb⟩ := hf q
        revert hb
        refine Fin.lastCases ?_ ?_ b
        · intro hb; exact ⟨a₀, ha₀.trans hb⟩
        · intro a hb; exact ⟨a, hb⟩
      obtain ⟨m, hm, he⟩ := exists_fin_equiv_of_surj d (fun a => f a.castSucc) hf'
      exact ⟨m, Nat.le_trans hm (Nat.le_succ d), he⟩
    · let Q' := { q : Q // q ≠ f (Fin.last d) }
      have hne : ∀ a : Fin d, f a.castSucc ≠ f (Fin.last d) :=
        fun a ha => hmem ⟨a, ha⟩
      let f' : Fin d → Q' := fun a => ⟨f a.castSucc, hne a⟩
      have hf' : Function.Surjective f' := by
        intro ⟨q, hq⟩
        obtain ⟨b, hb⟩ := hf q
        revert hb
        refine Fin.lastCases ?_ ?_ b
        · intro hb; exact False.elim (hq hb.symm)
        · intro a hb; exact ⟨a, Subtype.ext hb⟩
      obtain ⟨m, hm, ⟨e⟩⟩ := exists_fin_equiv_of_surj d f' hf'
      classical
      refine ⟨m + 1, Nat.succ_le_succ hm, ⟨{
        toFun := Fin.lastCases (f (Fin.last d)) (fun a => (e a).1)
        invFun := fun q =>
          if hq : q = f (Fin.last d) then Fin.last m
          else (e.symm ⟨q, hq⟩).castSucc
        left_inv := fun a => by
          refine Fin.lastCases ?_ ?_ a
          · simp
          · intro b
            have hb : (e b).1 ≠ f (Fin.last d) := (e b).2
            simp [hb]
        right_inv := fun q => by
          by_cases hq : q = f (Fin.last d)
          · simp [hq]
          · simp [hq]
      }⟩⟩

lemma hasDirColims_finSetLe (n : Nat) : HasDirColims (FinSetLe.{u} n) := by
  intro I D
  let DS := mapDirDiag (finSetLeToSet n) D
  let cS := setColimCocone DS
  obtain ⟨k, hk⟩ := exists_surj_stage_finSetLe n D
  have hsurj : Function.Surjective (fun a : Fin (D.obj k).down.val => cS.ι k (ULift.up a)) := by
    intro q
    obtain ⟨⟨a⟩, ha⟩ := hk q
    exact ⟨a, ha⟩
  obtain ⟨m, hm_le_k, ⟨e⟩⟩ := exists_fin_equiv_of_surj (D.obj k).down.val _ hsurj
  have hm : m ≤ n := Nat.le_trans hm_le_k (D.obj k).down.property
  let pt : FinObj.{u} n := ULift.up ⟨m, hm⟩
  let c : DirCocone (FinSetLe.{u} n) D := {
    pt := pt
    ι := fun i => ULift.up (fun a => e.symm (cS.ι i (ULift.up a)))
    comm := fun {i j} h => by
      apply uliftExt
      funext a
      exact congrArg e.symm (congrFun (cS.comm h) (ULift.up a))
  }
  refine ⟨c, ?_⟩
  intro c'
  let c'S : DirCocone SetCat.{u} DS := mapDirCocone (finSetLeToSet n) c'
  obtain ⟨uS, huS, huS_uniq⟩ := setColim_isDirColim DS c'S
  let u : (FinSetLe.{u} n).Hom pt c'.pt := ULift.up (fun a => (uS (e a)).down)
  refine ⟨u, ?_, ?_⟩
  · intro i
    apply uliftExt
    funext a
    change (uS (e (e.symm (cS.ι i (ULift.up a))))).down = (c'.ι i).down a
    rw [e.apply_symm_apply]
    exact congrArg ULift.down (congrFun (huS i) (ULift.up a))
  · intro u' hu'
    let u'S : setColimObj DS → c'S.pt := fun q => ULift.up (u'.down (e.symm q))
    have hu'S : ∀ i, SetCat.comp u'S (cS.ι i) = c'S.ι i := by
      intro i
      funext ⟨a⟩
      change ULift.up (u'.down (e.symm (cS.ι i (ULift.up a)))) = ULift.up ((c'.ι i).down a)
      exact congrArg ULift.up (congrFun (congrArg ULift.down (hu' i)) a)
    have hEq := huS_uniq u'S hu'S
    apply uliftExt
    funext a
    have h1 := congrArg ULift.down (congrFun hEq (e a))
    simpa [u'S, u] using h1

lemma finSetLe_colim_is_setColim (n : Nat) {I : DirPoset.{u}}
    {D : DirDiag (FinSetLe.{u} n) I} {c : DirCocone (FinSetLe.{u} n) D}
    (hc : IsDirColim (FinSetLe.{u} n) c) :
    IsDirColim SetCat.{u} (mapDirCocone (finSetLeToSet n) c) := by
  let DS := mapDirDiag (finSetLeToSet n) D
  let cS := setColimCocone DS
  obtain ⟨k, hk⟩ := exists_surj_stage_finSetLe n D
  have hsurj : Function.Surjective (fun a : Fin (D.obj k).down.val => cS.ι k (ULift.up a)) := by
    intro q
    obtain ⟨⟨a⟩, ha⟩ := hk q
    exact ⟨a, ha⟩
  obtain ⟨m, hm_le_k, ⟨e⟩⟩ := exists_fin_equiv_of_surj (D.obj k).down.val _ hsurj
  have hm : m ≤ n := Nat.le_trans hm_le_k (D.obj k).down.property
  let pt : FinObj.{u} n := ULift.up ⟨m, hm⟩
  let c₀ : DirCocone (FinSetLe.{u} n) D := {
    pt := pt
    ι := fun i => ULift.up (fun a => e.symm (cS.ι i (ULift.up a)))
    comm := fun {i j} h => by
      apply uliftExt
      funext a
      exact congrArg e.symm (congrFun (cS.comm h) (ULift.up a))
  }
  have hc₀ : IsDirColim (FinSetLe.{u} n) c₀ := by
    intro c'
    let c'S : DirCocone SetCat.{u} DS := mapDirCocone (finSetLeToSet n) c'
    obtain ⟨uS, huS, huS_uniq⟩ := setColim_isDirColim DS c'S
    refine ⟨ULift.up (fun a => (uS (e a)).down), ?_, ?_⟩
    · intro i
      apply uliftExt
      funext a
      change (uS (e (e.symm (cS.ι i (ULift.up a))))).down = (c'.ι i).down a
      rw [e.apply_symm_apply]
      exact congrArg ULift.down (congrFun (huS i) (ULift.up a))
    · intro u' hu'
      let u'S : setColimObj DS → c'S.pt := fun q => ULift.up (u'.down (e.symm q))
      have hu'S : ∀ i, SetCat.comp u'S (cS.ι i) = c'S.ι i := by
        intro i
        funext ⟨a⟩
        exact congrArg ULift.up (congrFun (congrArg ULift.down (hu' i)) a)
      have hEq := huS_uniq u'S hu'S
      apply uliftExt
      funext a
      have h1 := congrArg ULift.down (congrFun hEq (e a))
      simpa [u'S] using h1
  obtain ⟨iso, hiso1, hiso2⟩ := colim_unique_iso hc₀ hc
  intro c'
  obtain ⟨uS, huS, huS_uniq⟩ := setColim_isDirColim DS c'
  let u : ULift.{u} (Fin c.pt.down.val) → c'.pt := fun x => uS (e (iso.inv.down x.down))
  refine ⟨u, ?_, ?_⟩
  · intro i
    funext ⟨a⟩
    change uS (e (iso.inv.down ((c.ι i).down a))) = c'.ι i (ULift.up a)
    have h1 : iso.inv.down ((c.ι i).down a) = (c₀.ι i).down a :=
      congrFun (congrArg ULift.down (hiso2 i)) a
    rw [h1]
    change uS (e (e.symm (cS.ι i (ULift.up a)))) = c'.ι i (ULift.up a)
    rw [e.apply_symm_apply]
    exact congrFun (huS i) (ULift.up a)
  · intro u' hu'
    let u'S : setColimObj DS → c'.pt := fun q => u' (ULift.up (iso.hom.down (e.symm q)))
    have hu'S : ∀ i, SetCat.comp u'S (cS.ι i) = c'.ι i := by
      intro i
      funext ⟨a⟩
      have h1 : iso.hom.down ((c₀.ι i).down a) = (c.ι i).down a :=
        congrFun (congrArg ULift.down (hiso1 i)) a
      change u' (ULift.up (iso.hom.down ((c₀.ι i).down a))) = c'.ι i (ULift.up a)
      rw [h1]
      exact congrFun (hu' i) (ULift.up a)
    have hEq := huS_uniq u'S hu'S
    funext ⟨a⟩
    have h1 := congrFun hEq (e (iso.inv.down a))
    have h2 : iso.hom.down (iso.inv.down a) = a :=
      congrFun (congrArg ULift.down iso.hom_inv) a
    simpa [u'S, u, h2] using h1

lemma preservesDirColims_any_finSetLe {ObjE : Type v} (E : Cat.{v, u} ObjE)
    (n : Nat) (F : Functor (FinSetLe.{u} n) E) : PreservesDirColims F := by
  intro I D c hc
  have hcS := finSetLe_colim_is_setColim n hc
  let DS := mapDirDiag (finSetLeToSet n) D
  let cS := mapDirCocone (finSetLeToSet n) c
  have hrep : ∀ y : Fin c.pt.down.val,
      ∃ (i : I.Idx) (a : Fin (D.obj i).down.val), (c.ι i).down a = y := by
    intro y
    obtain ⟨i, ⟨a⟩, ha⟩ := setColim_surj hcS (ULift.up y)
    exact ⟨i, a, congrArg ULift.down ha⟩
  choose idx elem helem using hrep
  obtain ⟨k, hk⟩ := exists_upper_fin I c.pt.down.val idx
  let s : (FinSetLe.{u} n).Hom c.pt (D.obj k) :=
    ULift.up (fun y => (D.map (hk y)).down (elem y))
  have hsec : (FinSetLe.{u} n).comp (c.ι k) s = (FinSetLe.{u} n).id c.pt := by
    apply uliftExt
    funext y
    change (c.ι k).down ((D.map (hk y)).down (elem y)) = y
    have h1 := congrFun (congrArg ULift.down (c.comm (hk y))) (elem y)
    exact h1.trans (helem y)
  have hfac : ∀ i : I.Idx, ∃ (j : I.Idx) (hij : I.le i j) (hkj : I.le k j),
      D.map hij = (FinSetLe.{u} n).comp (D.map hkj) ((FinSetLe.{u} n).comp s (c.ι i)) := by
    intro i
    obtain ⟨r, hir, hkr⟩ := I.directed i k
    have heq_at : ∀ a : Fin (D.obj i).down.val,
        ∃ (j : I.Idx) (hj : I.le r j),
          (D.map (I.trans hir hj)).down a =
            (D.map (I.trans hkr hj)).down (s.down ((c.ι i).down a)) := by
      intro a
      have hsame : cS.ι r (DS.map hir (ULift.up a)) =
          cS.ι r (DS.map hkr (ULift.up (s.down ((c.ι i).down a)))) :=
        (congrFun (cS.comm hir) (ULift.up a)).trans
          ((congrArg ULift.up (congrFun (congrArg ULift.down hsec) ((c.ι i).down a)).symm).trans
            (congrFun (cS.comm hkr) (ULift.up (s.down ((c.ι i).down a)))).symm)
      obtain ⟨j, hj1, hj2, hEq⟩ := setColim_eq_iff hcS hsame
      refine ⟨j, hj1, ?_⟩
      have h1 : (D.map (I.trans hir hj1)).down a =
          (D.map hj1).down ((D.map hir).down a) :=
        congrFun (congrArg ULift.down (D.map_trans hir hj1)) a
      have h2 : (D.map (I.trans hkr hj1)).down (s.down ((c.ι i).down a)) =
          (D.map hj1).down ((D.map hkr).down (s.down ((c.ι i).down a))) :=
        congrFun (congrArg ULift.down (D.map_trans hkr hj1)) _
      have h3 : (D.map hj1).down ((D.map hir).down a) =
          (D.map hj2).down ((D.map hkr).down (s.down ((c.ι i).down a))) :=
        congrArg ULift.down hEq
      have h4 : hj1 = hj2 := Subsingleton.elim hj1 hj2
      rw [h1, h2, h3, h4]
    choose j_a hj_a hEq_a using heq_at
    obtain ⟨j, hj⟩ := exists_upper_fin I (D.obj i).down.val j_a
    obtain ⟨j', hjj', hrj'⟩ := I.directed j r
    refine ⟨j', I.trans hir hrj', I.trans hkr hrj', ?_⟩
    apply uliftExt
    funext a
    have h_a_j' : I.le (j_a a) j' := I.trans (hj a) hjj'
    have h1 : D.map (I.trans hir hrj') =
        (FinSetLe.{u} n).comp (D.map h_a_j') (D.map (I.trans hir (hj_a a))) := by
      rw [← D.map_trans (I.trans hir (hj_a a)) h_a_j']
    have h2 : D.map (I.trans hkr hrj') =
        (FinSetLe.{u} n).comp (D.map h_a_j') (D.map (I.trans hkr (hj_a a))) := by
      rw [← D.map_trans (I.trans hkr (hj_a a)) h_a_j']
    rw [h1, h2]
    exact congrArg (D.map h_a_j').down (hEq_a a)
  intro c'
  let u : E.Hom (F.obj c.pt) c'.pt := E.comp (c'.ι k) (F.map s)
  refine ⟨u, ?_, ?_⟩
  · intro i
    obtain ⟨j, hij, hkj, hEq⟩ := hfac i
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (c'.ι k)) (F.map_comp s (c.ι i)).symm).trans ?_
    refine (congrArg (fun x => E.comp x (F.map ((FinSetLe.{u} n).comp s (c.ι i)))) (c'.comm hkj).symm).trans ?_
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (c'.ι j)) ((F.map_comp _ _).symm.trans (congrArg F.map hEq.symm))).trans ?_
    exact c'.comm hij
  · intro u' hu'
    refine (E.comp_id u').symm.trans ?_
    refine (congrArg (E.comp u') ((F.map_id c.pt).symm.trans (congrArg F.map hsec.symm))).trans ?_
    refine (congrArg (E.comp u') (F.map_comp (c.ι k) s)).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (F.map s)) (hu' k)

-- ============================================================================
-- 3. Part 2: Universal Property of SetCat as Colimit of FinSetLe n
-- ============================================================================

abbrev FinCat : Cat.{u, u} (ULift.{u} Nat) where
  Hom := fun a b => ULift.{u} (Fin a.down → Fin b.down)
  id := fun _ => ULift.up (fun x => x)
  comp := fun g f => ULift.up (fun x => g.down (f.down x))
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl

def finCatToSet : Functor FinCat.{u} SetCat.{u} where
  obj := fun a => ULift.{u} (Fin a.down)
  map := fun f x => ULift.up (f.down x.down)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def glueObj {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E) (k : Nat) : ObjE :=
  (F k).obj (ULift.up ⟨k, Nat.le_refl k⟩)

lemma glueObj_eq {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (n : Nat) (a : FinObj.{u} n) :
    (F n).obj a = glueObj E F a.down.val := by
  have h := congrFun (congrArg Functor.obj (hFcompat a.down.val n a.down.property))
    (ULift.up ⟨a.down.val, Nat.le_refl a.down.val⟩)
  exact h

def glueMap {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {a b : ULift.{u} Nat} (f : FinCat.{u}.Hom a b) :
    E.Hom (glueObj E F a.down) (glueObj E F b.down) :=
  let m := Nat.max a.down b.down
  let ha : a.down ≤ m := Nat.le_max_left a.down b.down
  let hb : b.down ≤ m := Nat.le_max_right a.down b.down
  castHom (C := E) (glueObj_eq E F hFcompat m (ULift.up ⟨a.down, ha⟩))
    (glueObj_eq E F hFcompat m (ULift.up ⟨b.down, hb⟩))
    ((F m).map (X := ULift.up ⟨a.down, ha⟩) (Y := ULift.up ⟨b.down, hb⟩) f)

lemma glueMap_eq {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    {a b : ULift.{u} Nat} (f : FinCat.{u}.Hom a b)
    (M : Nat) (ha : a.down ≤ M) (hb : b.down ≤ M) :
    glueMap E F hFcompat f =
      castHom (C := E) (glueObj_eq E F hFcompat M (ULift.up ⟨a.down, ha⟩))
        (glueObj_eq E F hFcompat M (ULift.up ⟨b.down, hb⟩))
        ((F M).map (X := ULift.up ⟨a.down, ha⟩) (Y := ULift.up ⟨b.down, hb⟩) f) := by
  let m := Nat.max a.down b.down
  let K := Nat.max m M
  have hmK : m ≤ K := Nat.le_max_left m M
  have hMK : M ≤ K := Nat.le_max_right m M
  have h1 := functor_eq_map (hFcompat m K hmK)
    (X := ULift.up ⟨a.down, Nat.le_max_left a.down b.down⟩)
    (Y := ULift.up ⟨b.down, Nat.le_max_right a.down b.down⟩) f
  have h2 := functor_eq_map (hFcompat M K hMK)
    (X := ULift.up ⟨a.down, ha⟩) (Y := ULift.up ⟨b.down, hb⟩) f
  dsimp only [glueMap]
  rw [← h1, ← h2, castHom_trans, castHom_trans]
  rfl

def glueFunctor {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n) :
    Functor FinCat.{u} E where
  obj := fun a => glueObj E F a.down
  map := fun f => glueMap E F hFcompat f
  map_id := fun a => by
    rw [glueMap_eq E F hFcompat (FinCat.{u}.id a) a.down (Nat.le_refl _) (Nat.le_refl _)]
    rw [(F a.down).map_id, castHom_id]
  map_comp := fun {a b c} g f => by
    let M := Nat.max a.down (Nat.max b.down c.down)
    have ha : a.down ≤ M := Nat.le_max_left _ _
    have hb : b.down ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hc : c.down ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    rw [glueMap_eq E F hFcompat (FinCat.{u}.comp g f) M ha hc,
        glueMap_eq E F hFcompat g M hb hc,
        glueMap_eq E F hFcompat f M ha hb]
    rw [castHom_comp, ← (F M).map_comp]

-- Directed poset of finite subsets of X : Type u
noncomputable def finSubPoset (X : Type u) : DirPoset.{u} where
  Idx := Finset X
  le := fun S T => S ⊆ T
  nonempty := ⟨∅⟩
  refl := fun _ => Finset.Subset.refl _
  trans := fun h₁ h₂ => Finset.Subset.trans h₁ h₂
  directed := fun S T => by
    classical
    exact ⟨S ∪ T, Finset.subset_union_left, Finset.subset_union_right⟩

noncomputable def finSubEquiv {X : Type u} (S : Finset X) : Fin S.card ≃ S :=
  (S.equivFin).symm

noncomputable def finSubDiag (X : Type u) : DirDiag FinCat.{u} (finSubPoset X) where
  obj := fun S => ULift.up S.card
  map := fun {S T} h =>
    ULift.up (fun i => (finSubEquiv T).symm ⟨(finSubEquiv S i).1, h (finSubEquiv S i).2⟩)
  map_refl := fun S => by
    apply uliftExt; funext i
    simp
  map_trans := fun {S T U} h₁ h₂ => by
    apply uliftExt; funext i
    simp

noncomputable def finSubIncl {X : Type u} (S : Finset X) :
    ULift.{u} (Fin S.card) → X :=
  fun i => (finSubEquiv S i.down).1

noncomputable def finSubSetCocone (X : Type u) :
    DirCocone SetCat.{u} (mapDirDiag finCatToSet (finSubDiag X)) where
  pt := X
  ι := fun S => finSubIncl S
  comm := fun {S T} h => by
    funext ⟨i⟩
    simp [finSubIncl, mapDirDiag, finCatToSet, finSubDiag]

lemma finSubSetCocone_isDirColim (X : Type u) :
    IsDirColim SetCat.{u} (finSubSetCocone X) := by
  classical
  intro c'
  let u : X → c'.pt := fun x =>
    c'.ι ({x} : Finset X)
      (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩))
  refine ⟨u, ?_, ?_⟩
  · intro S
    let S' : Finset X := S
    funext ⟨i⟩
    let x := (finSubEquiv S' i).1
    have hx : x ∈ S' := (finSubEquiv S' i).2
    have hsub : (finSubPoset X).le ({x} : Finset X) S' := Finset.singleton_subset_iff.mpr hx
    have hcomm : c'.ι S' ((mapDirDiag finCatToSet (finSubDiag X)).map hsub
        (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩))) =
        c'.ι ({x} : Finset X)
          (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩)) :=
      congrFun (c'.comm hsub)
        (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩))
    have heq : (mapDirDiag finCatToSet (finSubDiag X)).map hsub
        (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩)) =
        ULift.up i := by
      apply uliftExt
      simp [mapDirDiag, finCatToSet, finSubDiag, x]
      exact (finSubEquiv S').symm_apply_apply i
    exact hcomm.symm.trans (congrArg (c'.ι S') heq)
  · intro u' hu'
    funext x
    have h1 := congrFun (hu' ({x} : Finset X))
      (ULift.up ((finSubEquiv ({x} : Finset X)).symm ⟨x, Finset.mem_singleton_self x⟩))
    simpa [u, finSubSetCocone, finSubIncl] using h1

noncomputable def finMapOfFun {X Y : Type u} (g : X → Y) (S : Finset X) :
    FinCat.{u}.Hom (ULift.up S.card) (ULift.up (by classical exact (S.image g).card)) := by
  classical
  exact ULift.up (fun i =>
    (finSubEquiv (S.image g)).symm ⟨g (finSubEquiv S i).1,
      Finset.mem_image_of_mem g (finSubEquiv S i).2⟩)

section ExtendG
variable {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE) (hE : HasDirColims E)
variable (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
variable (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)

noncomputable def extCocone (X : Type u) :
    DirCocone E (mapDirDiag (glueFunctor E F hFcompat) (finSubDiag X)) :=
  (hE (finSubPoset X) (mapDirDiag (glueFunctor E F hFcompat) (finSubDiag X))).choose

lemma extCocone_isDirColim (X : Type u) :
    IsDirColim E (extCocone E hE F hFcompat X) :=
  (hE (finSubPoset X) (mapDirDiag (glueFunctor E F hFcompat) (finSubDiag X))).choose_spec

noncomputable def extMapCocone {X Y : Type u} (g : X → Y) :
    DirCocone E (mapDirDiag (glueFunctor E F hFcompat) (finSubDiag X)) := by
  classical
  let Fall := glueFunctor E F hFcompat
  exact {
    pt := (extCocone E hE F hFcompat Y).pt
    ι := fun S => E.comp ((extCocone E hE F hFcompat Y).ι (S.image g))
      (Fall.map (finMapOfFun g S))
    comm := fun {S T} h => by
      let S' : Finset X := S
      let T' : Finset X := T
      have himg : (finSubPoset Y).le (S'.image g) (T'.image g) := Finset.image_subset_image h
      let dX : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag X).map h
      let dY : FinCat.{u}.Hom (ULift.up (S'.image g).card) (ULift.up (T'.image g).card) :=
        (finSubDiag Y).map himg
      have hcomm : FinCat.{u}.comp (finMapOfFun g T') dX =
          FinCat.{u}.comp dY (finMapOfFun g S') := by
        apply uliftExt; funext i
        simp [finMapOfFun, dX, dY, finSubDiag, S', T']
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp ((extCocone E hE F hFcompat Y).ι (T'.image g)))
        ((Fall.map_comp _ _).symm.trans (congrArg Fall.map hcomm))).trans ?_
      refine (congrArg (E.comp ((extCocone E hE F hFcompat Y).ι (T'.image g)))
        (Fall.map_comp dY (finMapOfFun g S'))).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      exact congrArg (fun x => E.comp x (Fall.map (finMapOfFun g S')))
        ((extCocone E hE F hFcompat Y).comm himg)
  }

noncomputable def extMap {X Y : Type u} (g : X → Y) :
    E.Hom (extCocone E hE F hFcompat X).pt (extCocone E hE F hFcompat Y).pt :=
  (extCocone_isDirColim E hE F hFcompat X (extMapCocone E hE F hFcompat g)).choose

lemma extMap_spec {X Y : Type u} (g : X → Y) (S : Finset X) :
    E.comp (extMap E hE F hFcompat g) ((extCocone E hE F hFcompat X).ι S) =
      E.comp ((extCocone E hE F hFcompat Y).ι (by classical exact S.image g))
        ((glueFunctor E F hFcompat).map (finMapOfFun g S)) :=
  (extCocone_isDirColim E hE F hFcompat X (extMapCocone E hE F hFcompat g)).choose_spec.1 S

lemma extMap_uniq {X Y : Type u} (g : X → Y)
    (u : E.Hom (extCocone E hE F hFcompat X).pt (extCocone E hE F hFcompat Y).pt)
    (hu : ∀ S : Finset X,
      E.comp u ((extCocone E hE F hFcompat X).ι S) =
        E.comp ((extCocone E hE F hFcompat Y).ι (by classical exact S.image g))
          ((glueFunctor E F hFcompat).map (finMapOfFun g S))) :
    u = extMap E hE F hFcompat g :=
  (extCocone_isDirColim E hE F hFcompat X (extMapCocone E hE F hFcompat g)).choose_spec.2 u hu

noncomputable def extFunctor : Functor SetCat.{u} E where
  obj := fun X => (extCocone E hE F hFcompat X).pt
  map := fun g => extMap E hE F hFcompat g
  map_id := fun X => by
    classical
    symm
    apply extMap_uniq E hE F hFcompat (SetCat.{u}.id X) (E.id _)
    intro S
    have himg : S.image (SetCat.{u}.id X) = S := Finset.image_id
    have hfinish : ∀ (T : Finset X) (hT : T = S)
        (f : FinCat.{u}.Hom (ULift.up S.card) (ULift.up T.card)),
        (∀ a : Fin S.card, (finSubEquiv T (f.down a)).1 = (finSubEquiv S a).1) →
        E.comp (E.id _) ((extCocone E hE F hFcompat X).ι S) =
          E.comp ((extCocone E hE F hFcompat X).ι T) ((glueFunctor E F hFcompat).map f) := by
      intro T hT f hf
      cases hT
      have hfid : f = FinCat.{u}.id (ULift.up S.card) := by
        apply uliftExt; funext a
        apply (finSubEquiv S).injective
        exact Subtype.ext (hf a)
      refine (E.id_comp _).trans ?_
      symm
      exact (congrArg (E.comp ((extCocone E hE F hFcompat X).ι S))
        ((congrArg (glueFunctor E F hFcompat).map hfid).trans
          ((glueFunctor E F hFcompat).map_id (ULift.up S.card)))).trans (E.comp_id _)
    exact hfinish (S.image (SetCat.{u}.id X)) himg (finMapOfFun (SetCat.{u}.id X) S)
      (fun a => by simp [finMapOfFun])
  map_comp := fun {X Y Z} g₂ g₁ => by
    classical
    symm
    apply extMap_uniq E hE F hFcompat (SetCat.{u}.comp g₂ g₁)
      (E.comp (extMap E hE F hFcompat g₂) (extMap E hE F hFcompat g₁))
    intro S
    have hL : E.comp (E.comp (extMap E hE F hFcompat g₂) (extMap E hE F hFcompat g₁))
        ((extCocone E hE F hFcompat X).ι S) =
        E.comp ((extCocone E hE F hFcompat Z).ι ((S.image g₁).image g₂))
          ((glueFunctor E F hFcompat).map
            (FinCat.{u}.comp (finMapOfFun g₂ (S.image g₁)) (finMapOfFun g₁ S))) := by
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp (extMap E hE F hFcompat g₂))
        (extMap_spec E hE F hFcompat g₁ S)).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x ((glueFunctor E F hFcompat).map (finMapOfFun g₁ S)))
        (extMap_spec E hE F hFcompat g₂ (S.image g₁))).trans ?_
      refine (E.comp_assoc _ _ _).trans ?_
      exact congrArg (E.comp ((extCocone E hE F hFcompat Z).ι ((S.image g₁).image g₂)))
        ((glueFunctor E F hFcompat).map_comp _ _).symm
    refine hL.trans ?_
    have himg : (S.image g₁).image g₂ = S.image (SetCat.{u}.comp g₂ g₁) :=
      Finset.image_image
    have hfinish : ∀ (T₁ T₂ : Finset Z) (hT : T₁ = T₂)
        (f₁ : FinCat.{u}.Hom (ULift.up S.card) (ULift.up T₁.card))
        (f₂ : FinCat.{u}.Hom (ULift.up S.card) (ULift.up T₂.card)),
        (∀ a : Fin S.card, (finSubEquiv T₁ (f₁.down a)).1 = (finSubEquiv T₂ (f₂.down a)).1) →
        E.comp ((extCocone E hE F hFcompat Z).ι T₁) ((glueFunctor E F hFcompat).map f₁) =
          E.comp ((extCocone E hE F hFcompat Z).ι T₂) ((glueFunctor E F hFcompat).map f₂) := by
      intro T₁ T₂ hT f₁ f₂ hf
      cases hT
      have hfeq : f₁ = f₂ := by
        apply uliftExt; funext a
        apply (finSubEquiv T₁).injective
        exact Subtype.ext (hf a)
      rw [hfeq]
    exact hfinish ((S.image g₁).image g₂) (S.image (SetCat.{u}.comp g₂ g₁)) himg
      (FinCat.{u}.comp (finMapOfFun g₂ (S.image g₁)) (finMapOfFun g₁ S))
      (finMapOfFun (SetCat.{u}.comp g₂ g₁) S)
      (fun a => by simp [finMapOfFun])

-- Canonical Iso between G.obj (ULift (Fin k)) and Fall.obj (ULift.up k)
noncomputable def finEvalMap (k : Nat) (S : Finset (ULift.{u} (Fin k))) :
    FinCat.{u}.Hom (ULift.up S.card) (ULift.up k) :=
  ULift.up (fun i => (finSubEquiv S i).1.down)

noncomputable def finEvalCocone (k : Nat) :
    DirCocone E (mapDirDiag (glueFunctor E F hFcompat) (finSubDiag (ULift.{u} (Fin k)))) where
  pt := (glueFunctor E F hFcompat).obj (ULift.up k)
  ι := fun S => (glueFunctor E F hFcompat).map (finEvalMap k S)
  comm := fun {S T} h => by
    let S' : Finset (ULift.{u} (Fin k)) := S
    let T' : Finset (ULift.{u} (Fin k)) := T
    let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag _).map h
    refine ((glueFunctor E F hFcompat).map_comp (finEvalMap k T') d).symm.trans ?_
    apply congrArg (glueFunctor E F hFcompat).map
    apply uliftExt; funext i
    simp [finEvalMap, d, finSubDiag, S', T']

lemma finEvalCocone_isDirColim (k : Nat) :
    IsDirColim E (finEvalCocone E F hFcompat k) := by
  let Fall := glueFunctor E F hFcompat
  let U : Finset (ULift.{u} (Fin k)) := Finset.univ
  let eU : Fin U.card → Fin k := fun i => (finSubEquiv U i).1.down
  let eU_inv : Fin k → Fin U.card := fun a =>
    (finSubEquiv U).symm ⟨ULift.up a, Finset.mem_univ _⟩
  have h1 : FinCat.{u}.comp (ULift.up eU) (ULift.up eU_inv) = FinCat.{u}.id (ULift.up k) := by
    apply uliftExt; funext a
    simp [eU, eU_inv]
  intro c'
  let u : E.Hom (Fall.obj (ULift.up k)) c'.pt :=
    E.comp (c'.ι U) (Fall.map (ULift.up eU_inv))
  refine ⟨u, ?_, ?_⟩
  · intro S
    let S' : Finset (ULift.{u} (Fin k)) := S
    have hsub : (finSubPoset (ULift.{u} (Fin k))).le S' U := Finset.subset_univ S'
    have hEq : FinCat.{u}.comp (ULift.up eU_inv) (finEvalMap k S') = (finSubDiag _).map hsub := by
      apply uliftExt; funext i
      simp [eU_inv, finEvalMap, finSubDiag]
      rfl
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (c'.ι U))
      ((Fall.map_comp (ULift.up eU_inv) (finEvalMap k S')).symm.trans
        (congrArg Fall.map hEq))).trans ?_
    exact c'.comm hsub
  · intro u' hu'
    have hU := hu' U
    refine (E.comp_id u').symm.trans ?_
    refine (congrArg (E.comp u')
      ((Fall.map_id (ULift.up k)).symm.trans (congrArg Fall.map h1.symm))).trans ?_
    refine (congrArg (E.comp u') (Fall.map_comp (finEvalMap k U) (ULift.up eU_inv))).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (Fall.map (ULift.up eU_inv))) hU

noncomputable def extFinIso (k : Nat) :
    Iso E ((extFunctor E hE F hFcompat).obj (ULift.{u} (Fin k)))
      ((glueFunctor E F hFcompat).obj (ULift.up k)) :=
  (colim_unique_iso (extCocone_isDirColim E hE F hFcompat (ULift.{u} (Fin k)))
    (finEvalCocone_isDirColim E F hFcompat k)).choose

lemma extFinIso_hom_comp (k : Nat) (S : Finset (ULift.{u} (Fin k))) :
    E.comp (extFinIso E hE F hFcompat k).hom
      ((extCocone E hE F hFcompat (ULift.{u} (Fin k))).ι S) =
      (glueFunctor E F hFcompat).map (finEvalMap k S) :=
  (colim_unique_iso (extCocone_isDirColim E hE F hFcompat (ULift.{u} (Fin k)))
    (finEvalCocone_isDirColim E F hFcompat k)).choose_spec.1 S

lemma extFinIso_inv_comp (k : Nat) (S : Finset (ULift.{u} (Fin k))) :
    E.comp (extFinIso E hE F hFcompat k).inv
      ((glueFunctor E F hFcompat).map (finEvalMap k S)) =
      (extCocone E hE F hFcompat (ULift.{u} (Fin k))).ι S :=
  (colim_unique_iso (extCocone_isDirColim E hE F hFcompat (ULift.{u} (Fin k)))
    (finEvalCocone_isDirColim E F hFcompat k)).choose_spec.2 S

lemma extFinIso_natural {k₁ k₂ : Nat} (f : FinCat.{u}.Hom (ULift.up k₁) (ULift.up k₂)) :
    E.comp (extFinIso E hE F hFcompat k₂).hom
      ((extFunctor E hE F hFcompat).map (finCatToSet.map f)) =
      E.comp ((glueFunctor E F hFcompat).map f) (extFinIso E hE F hFcompat k₁).hom := by
  classical
  let Fall := glueFunctor E F hFcompat
  let c₁ := extCocone E hE F hFcompat (ULift.{u} (Fin k₁))
  let hc₁ := extCocone_isDirColim E hE F hFcompat (ULift.{u} (Fin k₁))
  let target : DirCocone E (mapDirDiag Fall (finSubDiag (ULift.{u} (Fin k₁)))) := {
    pt := Fall.obj (ULift.up k₂)
    ι := fun S => Fall.map (FinCat.{u}.comp f (finEvalMap k₁ S))
    comm := fun {S T} h => by
      let S' : Finset (ULift.{u} (Fin k₁)) := S
      let T' : Finset (ULift.{u} (Fin k₁)) := T
      let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag _).map h
      refine (Fall.map_comp (FinCat.{u}.comp f (finEvalMap k₁ T')) d).symm.trans ?_
      apply congrArg Fall.map
      apply uliftExt; funext i
      simp [finEvalMap, d, finSubDiag, S', T']
  }
  obtain ⟨u, _, hu_uniq⟩ := hc₁ target
  have hL : ∀ S, E.comp (E.comp (extFinIso E hE F hFcompat k₂).hom
      ((extFunctor E hE F hFcompat).map (finCatToSet.map f))) (c₁.ι S) = target.ι S := by
    intro S
    let S' : Finset (ULift.{u} (Fin k₁)) := S
    let imgS : Finset (finCatToSet.obj (ULift.up k₂)) :=
      by classical exact S'.image (finCatToSet.map f)
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (extFinIso E hE F hFcompat k₂).hom)
      (extMap_spec E hE F hFcompat (finCatToSet.map f) S')).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => E.comp x (Fall.map (finMapOfFun (finCatToSet.map f) S')))
      (extFinIso_hom_comp E hE F hFcompat k₂ imgS)).trans ?_
    refine (Fall.map_comp (finEvalMap k₂ imgS)
      (finMapOfFun (finCatToSet.map f) S')).symm.trans ?_
    apply congrArg Fall.map
    apply uliftExt; funext i
    simp only [finEvalMap, finMapOfFun, finCatToSet, imgS, S', FinCat]
    exact congrArg (fun x : imgS => x.1.down) ((finSubEquiv imgS).apply_symm_apply _)
  have hR : ∀ S, E.comp (E.comp (Fall.map f) (extFinIso E hE F hFcompat k₁).hom) (c₁.ι S) =
      target.ι S := by
    intro S
    let S' : Finset (ULift.{u} (Fin k₁)) := S
    exact (E.comp_assoc _ _ _).trans
      ((congrArg (E.comp (Fall.map f)) (extFinIso_hom_comp E hE F hFcompat k₁ S')).trans
        (Fall.map_comp f (finEvalMap k₁ S')).symm)
  exact (hu_uniq _ hL).trans (hu_uniq _ hR).symm

lemma extFinIso_inv_natural {k₁ k₂ : Nat} (f : FinCat.{u}.Hom (ULift.up k₁) (ULift.up k₂)) :
    E.comp ((extFunctor E hE F hFcompat).map (finCatToSet.map f))
      (extFinIso E hE F hFcompat k₁).inv =
      E.comp (extFinIso E hE F hFcompat k₂).inv ((glueFunctor E F hFcompat).map f) := by
  have h := extFinIso_natural E hE F hFcompat f
  refine (E.id_comp _).symm.trans ?_
  refine (congrArg (fun x => E.comp x (E.comp ((extFunctor E hE F hFcompat).map (finCatToSet.map f))
    (extFinIso E hE F hFcompat k₁).inv)) (extFinIso E hE F hFcompat k₂).inv_hom.symm).trans ?_
  refine (E.comp_assoc _ _ _).trans ?_
  refine (congrArg (E.comp (extFinIso E hE F hFcompat k₂).inv) (E.comp_assoc _ _ _).symm).trans ?_
  refine (congrArg (E.comp (extFinIso E hE F hFcompat k₂).inv)
    (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat k₁).inv) h)).trans ?_
  refine (congrArg (E.comp (extFinIso E hE F hFcompat k₂).inv) (E.comp_assoc _ _ _)).trans ?_
  refine (congrArg (E.comp (extFinIso E hE F hFcompat k₂).inv)
    (congrArg (E.comp ((glueFunctor E F hFcompat).map f)) (extFinIso E hE F hFcompat k₁).hom_inv)).trans ?_
  exact congrArg (E.comp (extFinIso E hE F hFcompat k₂).inv) (E.comp_id _)

lemma extCocone_eq_map_incl {X : Type u} (S : Finset X) :
    E.comp ((extFunctor E hE F hFcompat).map (finSubIncl S))
      (extFinIso E hE F hFcompat S.card).inv =
      (extCocone E hE F hFcompat X).ι S := by
  classical
  let Fall := glueFunctor E F hFcompat
  let U : Finset (ULift.{u} (Fin S.card)) := Finset.univ
  let eU_inv : FinCat.{u}.Hom (ULift.up S.card) (ULift.up U.card) :=
    ULift.up (fun a => (finSubEquiv U).symm ⟨ULift.up a, Finset.mem_univ _⟩)
  have h1 : FinCat.{u}.comp (finEvalMap S.card U) eU_inv = FinCat.{u}.id (ULift.up S.card) := by
    exact congrArg ULift.up (funext fun a => by simp [finEvalMap, eU_inv])
  have hinv : (extFinIso E hE F hFcompat S.card).inv =
      E.comp ((extCocone E hE F hFcompat (ULift.{u} (Fin S.card))).ι U) (Fall.map eU_inv) := by
    refine (E.comp_id _).symm.trans ?_
    refine (congrArg (E.comp (extFinIso E hE F hFcompat S.card).inv)
      ((Fall.map_id (ULift.up S.card)).symm.trans (congrArg Fall.map h1.symm))).trans ?_
    refine (congrArg (E.comp (extFinIso E hE F hFcompat S.card).inv)
      (Fall.map_comp (finEvalMap S.card U) eU_inv)).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (Fall.map eU_inv)) (extFinIso_inv_comp E hE F hFcompat S.card U)
  have hstep1 : E.comp ((extFunctor E hE F hFcompat).map (finSubIncl S))
      (extFinIso E hE F hFcompat S.card).inv =
      E.comp ((extCocone E hE F hFcompat X).ι (U.image (finSubIncl S)))
        (Fall.map (FinCat.{u}.comp (finMapOfFun (finSubIncl S) U) eU_inv)) := by
    refine (congrArg (E.comp ((extFunctor E hE F hFcompat).map (finSubIncl S))) hinv).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => E.comp x (Fall.map eU_inv))
      (extMap_spec E hE F hFcompat (finSubIncl S) U)).trans ?_
    refine (E.comp_assoc _ _ _).trans ?_
    exact congrArg (E.comp ((extCocone E hE F hFcompat X).ι (U.image (finSubIncl S))))
      (Fall.map_comp _ _).symm
  rw [hstep1]
  have himg : U.image (finSubIncl S) = S := by
    ext x
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, finSubIncl]
    constructor
    · rintro ⟨⟨a⟩, rfl⟩
      exact (finSubEquiv S a).2
    · intro hx
      exact ⟨ULift.up ((finSubEquiv S).symm ⟨x, hx⟩), by simp⟩
  have hfinish : ∀ (T : Finset X) (hT : T = S)
      (f : FinCat.{u}.Hom (ULift.up S.card) (ULift.up T.card)),
      (∀ a : Fin S.card, (finSubEquiv T (f.down a)).1 = (finSubEquiv S a).1) →
      E.comp ((extCocone E hE F hFcompat X).ι T) (Fall.map f) =
        (extCocone E hE F hFcompat X).ι S := by
    intro T hT f hf
    cases hT
    have hfid : f = FinCat.{u}.id (ULift.up S.card) := by
      apply uliftExt; funext a
      apply (finSubEquiv S).injective
      exact Subtype.ext (hf a)
    exact (congrArg (E.comp ((extCocone E hE F hFcompat X).ι S))
      ((congrArg Fall.map hfid).trans (Fall.map_id (ULift.up S.card)))).trans (E.comp_id _)
  exact hfinish (U.image (finSubIncl S)) himg _ (fun a => by simp [finMapOfFun, eU_inv, finSubIncl])

lemma extFunctor_coconeNatIso :
    CoconeNatIso E F hFcompat (extFunctor E hE F hFcompat) := by
  let α : ∀ n : Nat, NatIso (functorComp (extFunctor E hE F hFcompat) (finSetLeToSet.{u} n)) (F n) :=
    fun n => {
      app := fun a =>
        isoCast rfl (glueObj_eq E F hFcompat n a).symm (extFinIso E hE F hFcompat a.down.val)
      naturality := fun {a b} f => by
        let f' : FinCat.{u}.Hom (ULift.up a.down.val) (ULift.up b.down.val) := f
        have hnat := extFinIso_natural E hE F hFcompat f'
        have hgl := glueMap_eq E F hFcompat f' n a.down.property b.down.property
        have hEq1 : E.comp (castHom (C := E) rfl (glueObj_eq E F hFcompat n b).symm
            (extFinIso E hE F hFcompat b.down.val).hom)
            ((extFunctor E hE F hFcompat).map (finCatToSet.map f')) =
            castHom (C := E) rfl (glueObj_eq E F hFcompat n b).symm
              (E.comp (extFinIso E hE F hFcompat b.down.val).hom
                ((extFunctor E hE F hFcompat).map (finCatToSet.map f'))) := by
          exact castHom_comp (C := E) rfl rfl (glueObj_eq E F hFcompat n b).symm _ _
        have hEq2 : E.comp ((F n).map f)
            (castHom (C := E) rfl (glueObj_eq E F hFcompat n a).symm
              (extFinIso E hE F hFcompat a.down.val).hom) =
            castHom (C := E) rfl (glueObj_eq E F hFcompat n b).symm
              (E.comp ((glueFunctor E F hFcompat).map f')
                (extFinIso E hE F hFcompat a.down.val).hom) := by
          have ha := glueObj_eq E F hFcompat n a
          have hb := glueObj_eq E F hFcompat n b
          have h1 : E.comp (glueMap E F hFcompat f') (extFinIso E hE F hFcompat a.down.val).hom =
              castHom (C := E) rfl hb
                (E.comp ((F n).map f)
                  (castHom (C := E) rfl ha.symm (extFinIso E hE F hFcompat a.down.val).hom)) :=
            (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat a.down.val).hom) hgl).trans
              ((congrArg (E.comp (castHom (C := E) ha hb ((F n).map f)))
                (castHom_trans (C := E) rfl ha.symm rfl ha
                  (extFinIso E hE F hFcompat a.down.val).hom).symm).trans
                (castHom_comp (C := E) rfl ha hb ((F n).map f)
                  (castHom (C := E) rfl ha.symm (extFinIso E hE F hFcompat a.down.val).hom)))
          symm
          exact (congrArg (castHom (C := E) rfl hb.symm) h1).trans
            (castHom_trans (C := E) rfl hb rfl hb.symm _)
        exact hEq1.trans ((congrArg (castHom (C := E) rfl (glueObj_eq E F hFcompat n b).symm) hnat).trans hEq2.symm)
    }
  refine ⟨α, ?_⟩
  intro n m h X
  exact castHom_trans (C := E) rfl (glueObj_eq E F hFcompat m ((finSetLeIncl h).obj X)).symm
    rfl (congrFun (congrArg Functor.obj (hFcompat n m h)) X)
    (extFinIso E hE F hFcompat X.down.val).hom

lemma extFunctor_preservesDirColims :
    PreservesDirColims (extFunctor E hE F hFcompat) := by
  classical
  let G := extFunctor E hE F hFcompat
  let Fall := glueFunctor E F hFcompat
  intro I D c hc c'
  let X := c.pt
  -- Helper: any finite map into X lifts to some stage i
  have hlift : ∀ (k : Nat) (φ : ULift.{u} (Fin k) → X),
      ∃ (i : I.Idx) (s : ULift.{u} (Fin k) → D.obj i), SetCat.comp (c.ι i) s = φ := by
    intro k φ
    have hrep : ∀ a : Fin k, ∃ (i : I.Idx) (x : D.obj i), c.ι i x = φ (ULift.up a) :=
      fun a => setColim_surj hc (φ (ULift.up a))
    choose idx elem helem using hrep
    obtain ⟨i, hi⟩ := exists_upper_fin I k idx
    refine ⟨i, fun a => D.map (hi a.down) (elem a.down), ?_⟩
    funext ⟨a⟩
    exact (congrFun (c.comm (hi a)) (elem a)).trans (helem a)
  -- Helper: two lifts of the same finite map agree after composing with c'.ι
  have hindep : ∀ {k : Nat} {i₁ i₂ : I.Idx}
      {s₁ : ULift.{u} (Fin k) → D.obj i₁} {s₂ : ULift.{u} (Fin k) → D.obj i₂},
      SetCat.comp (c.ι i₁) s₁ = SetCat.comp (c.ι i₂) s₂ →
      E.comp (c'.ι i₁) (G.map s₁) = E.comp (c'.ι i₂) (G.map s₂) := by
    intro k i₁ i₂ s₁ s₂ hEq
    have hpt : ∀ a : Fin k, ∃ (j : I.Idx) (h₁ : I.le i₁ j) (h₂ : I.le i₂ j),
        D.map h₁ (s₁ (ULift.up a)) = D.map h₂ (s₂ (ULift.up a)) := by
      intro a
      exact setColim_eq_iff hc (congrFun hEq (ULift.up a))
    choose j_a h1_a h2_a heq_a using hpt
    obtain ⟨j₀, hj₀⟩ := exists_upper_fin I k j_a
    obtain ⟨j₁, hi₁j₁, hi₂j₁⟩ := I.directed i₁ i₂
    obtain ⟨j, hj₀j, hj₁j⟩ := I.directed j₀ j₁
    have hi₁j : I.le i₁ j := I.trans hi₁j₁ hj₁j
    have hi₂j : I.le i₂ j := I.trans hi₂j₁ hj₁j
    have hD : SetCat.comp (D.map hi₁j) s₁ = SetCat.comp (D.map hi₂j) s₂ := by
      funext ⟨a⟩
      have h_aj : I.le (j_a a) j := I.trans (hj₀ a) hj₀j
      have e1 : D.map hi₁j (s₁ (ULift.up a)) = D.map h_aj (D.map (h1_a a) (s₁ (ULift.up a))) :=
        congrFun (D.map_trans (h1_a a) h_aj) (s₁ (ULift.up a))
      have e2 : D.map hi₂j (s₂ (ULift.up a)) = D.map h_aj (D.map (h2_a a) (s₂ (ULift.up a))) :=
        congrFun (D.map_trans (h2_a a) h_aj) (s₂ (ULift.up a))
      exact e1.trans ((congrArg (D.map h_aj) (heq_a a)).trans e2.symm)
    refine (congrArg (fun x => E.comp x (G.map s₁)) (c'.comm hi₁j).symm).trans ?_
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (c'.ι j)) ((G.map_comp _ _).symm.trans (congrArg G.map hD))).trans ?_
    refine (congrArg (E.comp (c'.ι j)) (G.map_comp _ _)).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (G.map s₂)) (c'.comm hi₂j)
  -- Build cocone on finSubDiag X with vertex c'.pt
  let v : ∀ S : Finset X, E.Hom (Fall.obj (ULift.up S.card)) c'.pt := fun S =>
    let h := hlift S.card (finSubIncl S)
    E.comp (E.comp (c'.ι h.choose) (G.map h.choose_spec.choose))
      (extFinIso E hE F hFcompat S.card).inv
  have hv_eq : ∀ (S : Finset X) (i : I.Idx) (s : ULift.{u} (Fin S.card) → D.obj i),
      SetCat.comp (c.ι i) s = finSubIncl S →
      v S = E.comp (E.comp (c'.ι i) (G.map s)) (extFinIso E hE F hFcompat S.card).inv := by
    intro S i s hs
    dsimp only [v]
    congr 1
    exact hindep ((hlift S.card (finSubIncl S)).choose_spec.choose_spec.trans hs.symm)
  let cX : DirCocone E (mapDirDiag Fall (finSubDiag X)) := {
    pt := c'.pt
    ι := v
    comm := fun {S T} h => by
      let S' : Finset X := S
      let T' : Finset X := T
      let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag X).map h
      obtain ⟨i, sT, hsT⟩ := hlift T'.card (finSubIncl T')
      have hsS : SetCat.comp (c.ι i) (SetCat.comp sT (finCatToSet.map d)) =
          finSubIncl S' := by
        funext ⟨a⟩
        have h1 := congrFun hsT (finCatToSet.map d (ULift.up a))
        simpa [finSubIncl, finCatToSet, d, finSubDiag, S', T'] using h1
      refine (congrArg (fun x => E.comp x (Fall.map d)) (hv_eq T' i sT hsT)).trans ?_
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp (E.comp (c'.ι i) (G.map sT)))
        (extFinIso_inv_natural E hE F hFcompat d).symm).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat S'.card).inv)
        ((E.comp_assoc _ _ _).trans
          (congrArg (E.comp (c'.ι i)) (G.map_comp sT (finCatToSet.map d)).symm))).trans ?_
      exact (hv_eq S' i _ hsS).symm
  }
  obtain ⟨u, hu, hu_uniq⟩ := extCocone_isDirColim E hE F hFcompat X cX
  refine ⟨u, ?_, ?_⟩
  · intro i
    -- Prove E.comp u (G.map (c.ι i)) = c'.ι i by checking on finSubDiag (D.obj i)
    let cDi := extCocone E hE F hFcompat (D.obj i)
    let hcDi := extCocone_isDirColim E hE F hFcompat (D.obj i)
    let target : DirCocone E (mapDirDiag Fall (finSubDiag (D.obj i))) := {
      pt := c'.pt
      ι := fun T => E.comp (c'.ι i) (cDi.ι T)
      comm := fun {T₁ T₂} h => (E.comp_assoc _ _ _).trans (congrArg (E.comp (c'.ι i)) (cDi.comm h))
    }
    obtain ⟨w, _, hw_uniq⟩ := hcDi target
    have hL : ∀ T : (finSubPoset (D.obj i)).Idx,
        E.comp (E.comp u (G.map (c.ι i))) (cDi.ι T) = target.ι T := by
      intro T
      let T' : Finset (D.obj i) := T
      let S : Finset X := T'.image (c.ι i)
      let q : FinCat.{u}.Hom (ULift.up T'.card) (ULift.up S.card) :=
        ULift.up (fun a =>
          (finSubEquiv S).symm ⟨c.ι i (finSubEquiv T' a).1,
            Finset.mem_image_of_mem (c.ι i) (finSubEquiv T' a).2⟩)
      have hcomm : SetCat.comp (c.ι i) (finSubIncl T') =
          SetCat.comp (finSubIncl S) (finCatToSet.map q) := by
        funext ⟨a⟩
        simp [finSubIncl, finCatToSet, q]
      obtain ⟨j, sS, hsS⟩ := hlift S.card (finSubIncl S)
      have hEqLift : SetCat.comp (c.ι j) (SetCat.comp sS (finCatToSet.map q)) =
          SetCat.comp (c.ι i) (finSubIncl T') := by
        rw [hcomm, ← hsS]
      refine (congrArg (E.comp (E.comp u (G.map (c.ι i))))
        (extCocone_eq_map_incl E hE F hFcompat T').symm).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat T'.card).inv)
        ((E.comp_assoc _ _ _).trans
          (congrArg (E.comp u) ((G.map_comp _ _).symm.trans (congrArg G.map hcomm))))).trans ?_
      refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat T'.card).inv)
        ((congrArg (E.comp u) (G.map_comp (finSubIncl S) (finCatToSet.map q))).trans
          (E.comp_assoc _ _ _).symm)).trans ?_
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp (E.comp u (G.map (finSubIncl S))))
        (extFinIso_inv_natural E hE F hFcompat q)).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x (Fall.map q))
        ((E.comp_assoc _ _ _).trans
          (congrArg (E.comp u) (extCocone_eq_map_incl E hE F hFcompat S)))).trans ?_
      refine (congrArg (fun x => E.comp x (Fall.map q)) (hu S)).trans ?_
      refine (congrArg (fun x => E.comp x (Fall.map q)) (hv_eq S j sS hsS)).trans ?_
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp (E.comp (c'.ι j) (G.map sS)))
        (extFinIso_inv_natural E hE F hFcompat q).symm).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat T'.card).inv)
        ((E.comp_assoc _ _ _).trans
          (congrArg (E.comp (c'.ι j)) (G.map_comp sS (finCatToSet.map q)).symm))).trans ?_
      refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat T'.card).inv)
        (hindep hEqLift)).trans ?_
      refine (E.comp_assoc _ _ _).trans ?_
      exact congrArg (E.comp (c'.ι i)) (extCocone_eq_map_incl E hE F hFcompat T')
    have hR : ∀ T : (finSubPoset (D.obj i)).Idx, E.comp (c'.ι i) (cDi.ι T) = target.ι T :=
      fun _ => rfl
    exact (hw_uniq _ hL).trans (hw_uniq _ hR).symm
  · intro u' hu'
    apply hu_uniq
    intro S
    let S' : Finset X := S
    obtain ⟨i, s, hs⟩ := hlift S'.card (finSubIncl S')
    refine (congrArg (E.comp u') (extCocone_eq_map_incl E hE F hFcompat S').symm).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => E.comp x (extFinIso E hE F hFcompat S'.card).inv) ?_).trans
      (hv_eq S' i s hs).symm
    refine (congrArg (E.comp u') (congrArg G.map hs.symm)).trans ?_
    refine (congrArg (E.comp u') (G.map_comp (c.ι i) s)).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (G.map s)) (hu' i)

-- Uniqueness of G up to NatIso
lemma extFunctor_unique {G₁ G₂ : Functor SetCat.{u} E}
    (hG₁ : PreservesDirColims G₁) (hG₂ : PreservesDirColims G₂)
    (hC₁ : CoconeNatIso E F hFcompat G₁) (hC₂ : CoconeNatIso E F hFcompat G₂) :
    Nonempty (NatIso G₁ G₂) := by
  classical
  obtain ⟨α₁, hα₁⟩ := hC₁
  obtain ⟨α₂, hα₂⟩ := hC₂
  -- For each k : Nat, build Iso E (G₁.obj (ULift (Fin k))) (G₂.obj (ULift (Fin k)))
  let θ_fin : ∀ k : Nat, Iso E (G₁.obj (ULift.{u} (Fin k))) (G₂.obj (ULift.{u} (Fin k))) :=
    fun k =>
      isoTrans ((α₁ k).app (ULift.up ⟨k, Nat.le_refl k⟩))
        (isoSymm ((α₂ k).app (ULift.up ⟨k, Nat.le_refl k⟩)))
  -- θ_fin agrees with α₁ m and α₂ m for any m ≥ k
  have hθ_eq : ∀ (k m : Nat) (h : k ≤ m),
      (θ_fin k).hom =
        E.comp ((α₂ m).app (ULift.up ⟨k, h⟩)).inv ((α₁ m).app (ULift.up ⟨k, h⟩)).hom := by
    intro k m h
    let hc : (F m).obj (ULift.up ⟨k, h⟩) = (F k).obj (ULift.up ⟨k, Nat.le_refl k⟩) :=
      congrFun (congrArg Functor.obj (hFcompat k m h)) (ULift.up ⟨k, Nat.le_refl k⟩)
    have h1 : castHom (C := E) rfl hc ((α₁ m).app (ULift.up ⟨k, h⟩)).hom =
        ((α₁ k).app (ULift.up ⟨k, Nat.le_refl k⟩)).hom :=
      hα₁ k m h (ULift.up ⟨k, Nat.le_refl k⟩)
    have h2 : castHom (C := E) rfl hc ((α₂ m).app (ULift.up ⟨k, h⟩)).hom =
        ((α₂ k).app (ULift.up ⟨k, Nat.le_refl k⟩)).hom :=
      hα₂ k m h (ULift.up ⟨k, Nat.le_refl k⟩)
    dsimp only [θ_fin, isoTrans, isoSymm]
    have h2inv : castHom (C := E) hc rfl ((α₂ m).app (ULift.up ⟨k, h⟩)).inv =
        ((α₂ k).app (ULift.up ⟨k, Nat.le_refl k⟩)).inv := by
      let eL : Iso E (G₂.obj (ULift.{u} (Fin k))) ((F k).obj (ULift.up ⟨k, Nat.le_refl k⟩)) :=
        isoCast rfl hc ((α₂ m).app (ULift.up ⟨k, h⟩))
      let eR : Iso E (G₂.obj (ULift.{u} (Fin k))) ((F k).obj (ULift.up ⟨k, Nat.le_refl k⟩)) :=
        (α₂ k).app (ULift.up ⟨k, Nat.le_refl k⟩)
      have hhom : eL.hom = eR.hom := h2
      calc eL.inv = E.comp eL.inv (E.id _) := (E.comp_id _).symm
        _ = E.comp eL.inv (E.comp eR.hom eR.inv) := by rw [eR.hom_inv]
        _ = E.comp (E.comp eL.inv eL.hom) eR.inv := by rw [← hhom, E.comp_assoc]
        _ = E.comp (E.id _) eR.inv := by rw [eL.inv_hom]
        _ = eR.inv := E.id_comp _
    exact (congrArg₂ E.comp h2inv.symm h1.symm).trans
      (castHom_comp (C := E) rfl hc rfl ((α₂ m).app (ULift.up ⟨k, h⟩)).inv
        ((α₁ m).app (ULift.up ⟨k, h⟩)).hom)
  have iso_inv_nat : ∀ {A₁ B₁ A₂ B₂ : ObjE} (e₁ : Iso E A₁ B₁) (e₂ : Iso E A₂ B₂)
      (g : E.Hom A₁ A₂) (h : E.Hom B₁ B₂),
      E.comp e₂.hom g = E.comp h e₁.hom → E.comp e₂.inv h = E.comp g e₁.inv := by
    intro A₁ B₁ A₂ B₂ e₁ e₂ g h heq
    calc E.comp e₂.inv h
        = E.comp e₂.inv (E.comp h (E.id _)) := by rw [E.comp_id]
      _ = E.comp e₂.inv (E.comp h (E.comp e₁.hom e₁.inv)) := by rw [e₁.hom_inv]
      _ = E.comp e₂.inv (E.comp (E.comp h e₁.hom) e₁.inv) := by rw [E.comp_assoc]
      _ = E.comp e₂.inv (E.comp (E.comp e₂.hom g) e₁.inv) := by rw [← heq]
      _ = E.comp (E.comp e₂.inv e₂.hom) (E.comp g e₁.inv) := by rw [E.comp_assoc, E.comp_assoc]
      _ = E.comp g e₁.inv := by rw [e₂.inv_hom, E.id_comp]
  -- Naturality of θ_fin for any f : Fin k₁ → Fin k₂
  have hθ_nat : ∀ {k₁ k₂ : Nat} (f : FinCat.{u}.Hom (ULift.up k₁) (ULift.up k₂)),
      E.comp (θ_fin k₂).hom (G₁.map (finCatToSet.map f)) =
        E.comp (G₂.map (finCatToSet.map f)) (θ_fin k₁).hom := by
    intro k₁ k₂ f
    let m := Nat.max k₁ k₂
    have h₁ : k₁ ≤ m := Nat.le_max_left _ _
    have h₂ : k₂ ≤ m := Nat.le_max_right _ _
    rw [hθ_eq k₁ m h₁, hθ_eq k₂ m h₂]
    have nat1 := (α₁ m).naturality (X := ULift.up ⟨k₁, h₁⟩) (Y := ULift.up ⟨k₂, h₂⟩) f
    have nat2 := (α₂ m).naturality (X := ULift.up ⟨k₁, h₁⟩) (Y := ULift.up ⟨k₂, h₂⟩) f
    dsimp only [functorComp, finSetLeToSet] at nat1 nat2
    have nat2_inv :
        E.comp ((α₂ m).app (ULift.up ⟨k₂, h₂⟩)).inv ((F m).map f) =
          E.comp (G₂.map (finCatToSet.map f)) ((α₂ m).app (ULift.up ⟨k₁, h₁⟩)).inv :=
      iso_inv_nat ((α₂ m).app (ULift.up ⟨k₁, h₁⟩)) ((α₂ m).app (ULift.up ⟨k₂, h₂⟩))
        (G₂.map (finCatToSet.map f)) ((F m).map f) nat2
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp ((α₂ m).app (ULift.up ⟨k₂, h₂⟩)).inv) nat1).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => E.comp x ((α₁ m).app (ULift.up ⟨k₁, h₁⟩)).hom) nat2_inv).trans ?_
    exact E.comp_assoc _ _ _
  -- Similarly for θ_fin.inv
  have hθ_inv_nat : ∀ {k₁ k₂ : Nat} (f : FinCat.{u}.Hom (ULift.up k₁) (ULift.up k₂)),
      E.comp (θ_fin k₂).inv (G₂.map (finCatToSet.map f)) =
        E.comp (G₁.map (finCatToSet.map f)) (θ_fin k₁).inv :=
    fun f => iso_inv_nat (θ_fin _) (θ_fin _) (G₁.map (finCatToSet.map f))
      (G₂.map (finCatToSet.map f)) (hθ_nat f)
  -- Now for each X : Type u, G₁.obj X and G₂.obj X are colimits of G₁ ∘ D_X and G₂ ∘ D_X
  have hApp : ∀ X : Type u, ∃ (e : Iso E (G₁.obj X) (G₂.obj X)),
      ∀ S : Finset X,
        E.comp e.hom (G₁.map (finSubIncl S)) = E.comp (G₂.map (finSubIncl S)) (θ_fin S.card).hom := by
    intro X
    let c₁ := mapDirCocone G₁ (finSubSetCocone X)
    let c₂ := mapDirCocone G₂ (finSubSetCocone X)
    have hc₁ : IsDirColim E c₁ := hG₁ _ _ _ (finSubSetCocone_isDirColim X)
    have hc₂ : IsDirColim E c₂ := hG₂ _ _ _ (finSubSetCocone_isDirColim X)
    let c₁₂ : DirCocone E (mapDirDiag G₁ (mapDirDiag finCatToSet (finSubDiag X))) := {
      pt := G₂.obj X
      ι := fun S => E.comp (G₂.map (finSubIncl S)) (θ_fin S.card).hom
      comm := fun {S T} h => by
        let S' : Finset X := S
        let T' : Finset X := T
        let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag X).map h
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp (G₂.map (finSubIncl T'))) (hθ_nat d)).trans ?_
        refine (E.comp_assoc _ _ _).symm.trans ?_
        refine (congrArg (fun x => E.comp x (θ_fin S'.card).hom) (G₂.map_comp _ _).symm).trans ?_
        exact congrArg (fun f => E.comp (G₂.map f) (θ_fin S'.card).hom)
          ((finSubSetCocone X).comm h)
    }
    let c₂₁ : DirCocone E (mapDirDiag G₂ (mapDirDiag finCatToSet (finSubDiag X))) := {
      pt := G₁.obj X
      ι := fun S => E.comp (G₁.map (finSubIncl S)) (θ_fin S.card).inv
      comm := fun {S T} h => by
        let S' : Finset X := S
        let T' : Finset X := T
        let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag X).map h
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp (G₁.map (finSubIncl T'))) (hθ_inv_nat d)).trans ?_
        refine (E.comp_assoc _ _ _).symm.trans ?_
        refine (congrArg (fun x => E.comp x (θ_fin S'.card).inv) (G₁.map_comp _ _).symm).trans ?_
        exact congrArg (fun f => E.comp (G₁.map f) (θ_fin S'.card).inv)
          ((finSubSetCocone X).comm h)
    }
    obtain ⟨u, hu, _⟩ := hc₁ c₁₂
    obtain ⟨v, hv, _⟩ := hc₂ c₂₁
    have hvu : E.comp v u = E.id (G₁.obj X) := by
      obtain ⟨w, _, hw⟩ := hc₁ c₁
      have h1 : ∀ S, E.comp (E.comp v u) (c₁.ι S) = c₁.ι S := by
        intro S
        let S' : Finset X := S
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp v) (hu S)).trans ?_
        refine (E.comp_assoc _ _ _).symm.trans ?_
        refine (congrArg (fun x => E.comp x (θ_fin S'.card).hom) (hv S)).trans ?_
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp (G₁.map (finSubIncl S'))) (θ_fin S'.card).inv_hom).trans ?_
        exact E.comp_id _
      have h2 : ∀ S, E.comp (E.id (G₁.obj X)) (c₁.ι S) = c₁.ι S := fun S => E.id_comp _
      exact (hw _ h1).trans (hw _ h2).symm
    have huv : E.comp u v = E.id (G₂.obj X) := by
      obtain ⟨w, _, hw⟩ := hc₂ c₂
      have h1 : ∀ S, E.comp (E.comp u v) (c₂.ι S) = c₂.ι S := by
        intro S
        let S' : Finset X := S
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp u) (hv S)).trans ?_
        refine (E.comp_assoc _ _ _).symm.trans ?_
        refine (congrArg (fun x => E.comp x (θ_fin S'.card).inv) (hu S)).trans ?_
        refine (E.comp_assoc _ _ _).trans ?_
        refine (congrArg (E.comp (G₂.map (finSubIncl S'))) (θ_fin S'.card).hom_inv).trans ?_
        exact E.comp_id _
      have h2 : ∀ S, E.comp (E.id (G₂.obj X)) (c₂.ι S) = c₂.ι S := fun S => E.id_comp _
      exact (hw _ h1).trans (hw _ h2).symm
    exact ⟨⟨u, v, huv, hvu⟩, hu⟩
  choose app happ using hApp
  refine ⟨⟨app, ?_⟩⟩
  intro X Y g
  let c₁ := mapDirCocone G₁ (finSubSetCocone X)
  have hc₁ : IsDirColim E c₁ := hG₁ _ _ _ (finSubSetCocone_isDirColim X)
  let target : DirCocone E (mapDirDiag G₁ (mapDirDiag finCatToSet (finSubDiag X))) := {
    pt := G₂.obj Y
    ι := fun S => E.comp (G₂.map (SetCat.comp g (finSubIncl S))) (θ_fin S.card).hom
    comm := fun {S T} h => by
      let S' : Finset X := S
      let T' : Finset X := T
      let d : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T'.card) := (finSubDiag X).map h
      have hcomm : SetCat.comp (SetCat.comp g (finSubIncl T')) (finCatToSet.map d) =
          SetCat.comp g (finSubIncl S') := by
        funext ⟨a⟩
        simp [finSubIncl, finCatToSet, d, finSubDiag, S', T']
      refine (E.comp_assoc _ _ _).trans ?_
      refine (congrArg (E.comp (G₂.map (SetCat.comp g (finSubIncl T')))) (hθ_nat d)).trans ?_
      refine (E.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun x => E.comp x (θ_fin S'.card).hom) (G₂.map_comp _ _).symm).trans ?_
      exact congrArg (fun f => E.comp (G₂.map f) (θ_fin S'.card).hom) hcomm
  }
  obtain ⟨w, _, hw⟩ := hc₁ target
  have hL : ∀ S : (finSubPoset X).Idx,
      E.comp (E.comp (app Y).hom (G₁.map g)) (c₁.ι S) = target.ι S := by
    intro S
    let S' : Finset X := S
    let T : Finset Y := S'.image g
    let q : FinCat.{u}.Hom (ULift.up S'.card) (ULift.up T.card) :=
      ULift.up (fun i =>
        (finSubEquiv T).symm ⟨g (finSubEquiv S' i).1,
          Finset.mem_image_of_mem g (finSubEquiv S' i).2⟩)
    have hcomm : SetCat.comp g (finSubIncl S') = SetCat.comp (finSubIncl T) (finCatToSet.map q) := by
      funext ⟨a⟩
      simp [finSubIncl, finCatToSet, q]
    have h1 : G₁.map (SetCat.comp g (finSubIncl S')) =
        E.comp (G₁.map (finSubIncl T)) (G₁.map (finCatToSet.map q)) := by
      rw [hcomm]; exact G₁.map_comp (finSubIncl T) (finCatToSet.map q)
    have h2 : G₂.map (SetCat.comp g (finSubIncl S')) =
        E.comp (G₂.map (finSubIncl T)) (G₂.map (finCatToSet.map q)) := by
      rw [hcomm]; exact G₂.map_comp (finSubIncl T) (finCatToSet.map q)
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (app Y).hom) (G₁.map_comp g (finSubIncl S')).symm).trans ?_
    refine (congrArg (E.comp (app Y).hom) h1).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => E.comp x (G₁.map (finCatToSet.map q))) (happ Y T)).trans ?_
    refine (E.comp_assoc _ _ _).trans ?_
    refine (congrArg (E.comp (G₂.map (finSubIncl T))) (hθ_nat q)).trans ?_
    refine (E.comp_assoc _ _ _).symm.trans ?_
    exact congrArg (fun x => E.comp x (θ_fin S'.card).hom) h2.symm
  have hR : ∀ S : (finSubPoset X).Idx,
      E.comp (E.comp (G₂.map g) (app X).hom) (c₁.ι S) = target.ι S := by
    intro S
    let S' : Finset X := S
    change E.comp (E.comp (G₂.map g) (app X).hom) (G₁.map (finSubIncl S')) =
      E.comp (G₂.map (SetCat.comp g (finSubIncl S'))) (θ_fin S'.card).hom
    rw [E.comp_assoc, happ X S', ← E.comp_assoc, ← G₂.map_comp]
  exact (hw _ hL).trans (hw _ hR).symm

end ExtendG

-- ============================================================================
-- 4. Part 3: SetCat Is Not Essentially u-Small (Cantor Diagonalization)
-- ============================================================================

lemma not_isEssSmall_setCat : ¬ IsEssSmall SetCat.{u} := by
  rintro ⟨A, f, hf⟩
  let Y : Type u := Σ a : A, f a
  let X : Type u := Y → Prop
  obtain ⟨a₀, ⟨e⟩⟩ := hf X
  let S : X := fun p => ∀ (h : p.1 = a₀), ¬ e.hom (h ▸ p.2) p
  let x₀ : f a₀ := e.inv S
  let p₀ : Y := ⟨a₀, x₀⟩
  have hEq : e.hom x₀ = S := congrFun e.hom_inv S
  have hiff : S p₀ ↔ ¬ S p₀ := by
    constructor
    · intro hS
      have h1 : ¬ e.hom x₀ p₀ := hS rfl
      rw [hEq] at h1
      exact h1
    · intro hnS h
      cases h
      rw [hEq]
      exact hnS
  exact (fun h => hiff.mp h h) (hiff.mpr (fun h => hiff.mp h h))

-- ============================================================================
-- 5. Part 4: Directed Colimit of Small Categories in Cat^{small} / Cat^{big}
-- ============================================================================

section SmallCatColim
variable {I : DirPoset.{u}} (D : SmallCatDirSys.{u} I)

def objRel (p q : Σ i : I.Idx, D.Obj i) : Prop :=
  ∃ (k : I.Idx) (hi : I.le p.1 k) (hj : I.le q.1 k),
    (D.map hi).obj p.2 = (D.map hj).obj q.2

lemma objRel_equiv : Equivalence (objRel D) where
  refl p := ⟨p.1, I.refl p.1, I.refl p.1, rfl⟩
  symm := fun ⟨k, hi, hj, h⟩ => ⟨k, hj, hi, h.symm⟩
  trans := by
    rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨l, Z⟩ ⟨k₁, hi₁, hj₁, h₁⟩ ⟨k₂, hj₂, hl₂, h₂⟩
    obtain ⟨k, hk₁, hk₂⟩ := I.directed k₁ k₂
    refine ⟨k, I.trans hi₁ hk₁, I.trans hl₂ hk₂, ?_⟩
    rw [D.map_trans_obj hi₁ hk₁ X, h₁, ← D.map_trans_obj hj₁ hk₁ Y,
        D.map_trans_obj hj₂ hk₂ Y, h₂, ← D.map_trans_obj hl₂ hk₂ Z]

def objSetoid : Setoid (Σ i : I.Idx, D.Obj i) where
  r := objRel D
  iseqv := objRel_equiv D

def ColimObj : Type u := Quotient (objSetoid D)

def mkObj (i : I.Idx) (X : D.Obj i) : ColimObj D :=
  Quotient.mk (objSetoid D) ⟨i, X⟩

structure HomRep (A B : ColimObj D) : Type u where
  idx : I.Idx
  dom : D.Obj idx
  cod : D.Obj idx
  mor : (D.cat idx).Hom dom cod
  hdom : mkObj D idx dom = A
  hcod : mkObj D idx cod = B

def homRel {A B : ColimObj D} (r₁ r₂ : HomRep D A B) : Prop :=
  ∃ (m : I.Idx) (h₁ : I.le r₁.idx m) (h₂ : I.le r₂.idx m)
    (pX : (D.map h₁).obj r₁.dom = (D.map h₂).obj r₂.dom)
    (pY : (D.map h₁).obj r₁.cod = (D.map h₂).obj r₂.cod),
    castHom (C := D.cat m) pX pY ((D.map h₁).map r₁.mor) = (D.map h₂).map r₂.mor

lemma homRel_push {A B : ColimObj D} {r₁ r₂ : HomRep D A B}
    {m₁ m : I.Idx} {h₁ : I.le r₁.idx m₁} {h₂ : I.le r₂.idx m₁}
    {pX : (D.map h₁).obj r₁.dom = (D.map h₂).obj r₂.dom}
    {pY : (D.map h₁).obj r₁.cod = (D.map h₂).obj r₂.cod}
    (hmor : castHom (C := D.cat m₁) pX pY ((D.map h₁).map r₁.mor) = (D.map h₂).map r₂.mor)
    (hm : I.le m₁ m) (h₁' : I.le r₁.idx m) (h₂' : I.le r₂.idx m) :
    ∃ (pX' : (D.map h₁').obj r₁.dom = (D.map h₂').obj r₂.dom)
      (pY' : (D.map h₁').obj r₁.cod = (D.map h₂').obj r₂.cod),
      castHom (C := D.cat m) pX' pY' ((D.map h₁').map r₁.mor) =
        (D.map h₂').map r₂.mor := by
  have hh1 : h₁' = I.trans h₁ hm := Subsingleton.elim _ _
  have hh2 : h₂' = I.trans h₂ hm := Subsingleton.elim _ _
  subst hh1; subst hh2
  have pX' : (D.map (I.trans h₁ hm)).obj r₁.dom = (D.map (I.trans h₂ hm)).obj r₂.dom := by
    rw [D.map_trans_obj h₁ hm, pX, ← D.map_trans_obj h₂ hm]
  have pY' : (D.map (I.trans h₁ hm)).obj r₁.cod = (D.map (I.trans h₂ hm)).obj r₂.cod := by
    rw [D.map_trans_obj h₁ hm, pY, ← D.map_trans_obj h₂ hm]
  refine ⟨pX', pY', ?_⟩
  have e1 : castHom (C := D.cat m) (D.map_trans_obj h₁ hm r₁.dom) (D.map_trans_obj h₁ hm r₁.cod)
      ((D.map (I.trans h₁ hm)).map r₁.mor) = (D.map hm).map ((D.map h₁).map r₁.mor) :=
    D.map_trans_map h₁ hm r₁.mor
  have e2 : castHom (C := D.cat m) (D.map_trans_obj h₂ hm r₂.dom) (D.map_trans_obj h₂ hm r₂.cod)
      ((D.map (I.trans h₂ hm)).map r₂.mor) = (D.map hm).map ((D.map h₂).map r₂.mor) :=
    D.map_trans_map h₂ hm r₂.mor
  have hm' : castHom (C := D.cat m) (congrArg (D.map hm).obj pX) (congrArg (D.map hm).obj pY)
      ((D.map hm).map ((D.map h₁).map r₁.mor)) = (D.map hm).map ((D.map h₂).map r₂.mor) := by
    rw [← map_castHom (D.map hm) pX pY, hmor]
  have h1 : castHom (C := D.cat m)
      ((D.map_trans_obj h₁ hm r₁.dom).trans (congrArg (D.map hm).obj pX))
      ((D.map_trans_obj h₁ hm r₁.cod).trans (congrArg (D.map hm).obj pY))
      ((D.map (I.trans h₁ hm)).map r₁.mor) =
      castHom (C := D.cat m) (D.map_trans_obj h₂ hm r₂.dom) (D.map_trans_obj h₂ hm r₂.cod)
        ((D.map (I.trans h₂ hm)).map r₂.mor) := by
    rw [← castHom_trans (D.map_trans_obj h₁ hm r₁.dom) (D.map_trans_obj h₁ hm r₁.cod)
        (congrArg (D.map hm).obj pX) (congrArg (D.map hm).obj pY), e1, hm', ← e2]
  have h2 := congrArg (castHom (C := D.cat m) (D.map_trans_obj h₂ hm r₂.dom).symm
    (D.map_trans_obj h₂ hm r₂.cod).symm) h1
  rw [castHom_trans, castHom_trans] at h2
  exact h2

lemma homRel_equiv (A B : ColimObj D) : Equivalence (homRel D (A := A) (B := B)) where
  refl r := ⟨r.idx, I.refl r.idx, I.refl r.idx, rfl, rfl, rfl⟩
  symm := by
    rintro r₁ r₂ ⟨m, h₁, h₂, pX, pY, hm⟩
    refine ⟨m, h₂, h₁, pX.symm, pY.symm, ?_⟩
    rw [← hm, castHom_trans]
    rfl
  trans := by
    rintro r₁ r₂ r₃ ⟨m₁, h₁₁, h₂₁, pX₁, pY₁, hm₁⟩ ⟨m₂, h₂₂, h₃₂, pX₂, pY₂, hm₂⟩
    obtain ⟨m, hm₁m, hm₂m⟩ := I.directed m₁ m₂
    let h1m : I.le r₁.idx m := I.trans h₁₁ hm₁m
    let h2m : I.le r₂.idx m := I.trans h₂₁ hm₁m
    let h3m : I.le r₃.idx m := I.trans h₃₂ hm₂m
    obtain ⟨pX₁', pY₁', e1⟩ := homRel_push D hm₁ hm₁m h1m h2m
    obtain ⟨pX₂', pY₂', e2⟩ := homRel_push D hm₂ hm₂m h2m h3m
    refine ⟨m, h1m, h3m, pX₁'.trans pX₂', pY₁'.trans pY₂', ?_⟩
    rw [← castHom_trans pX₁' pY₁' pX₂' pY₂', e1, e2]

def homSetoid (A B : ColimObj D) : Setoid (HomRep D A B) where
  r := homRel D
  iseqv := homRel_equiv D A B

def ColimHom (A B : ColimObj D) : Type u := Quotient (homSetoid D A B)

def mkHom {A B : ColimObj D} (r : HomRep D A B) : ColimHom D A B :=
  Quotient.mk (homSetoid D A B) r

lemma mkObj_map {i j : I.Idx} (h : I.le i j) (X : D.Obj i) :
    mkObj D j ((D.map h).obj X) = mkObj D i X :=
  Quotient.sound ⟨j, I.refl j, h, D.map_refl_obj j ((D.map h).obj X)⟩

lemma mkHom_map {A B : ColimObj D} (r : HomRep D A B) {k : I.Idx} (h : I.le r.idx k) :
    mkHom D ⟨k, (D.map h).obj r.dom, (D.map h).obj r.cod, (D.map h).map r.mor,
      (mkObj_map D h r.dom).trans r.hdom, (mkObj_map D h r.cod).trans r.hcod⟩ =
    mkHom D r := by
  apply Quotient.sound
  refine ⟨k, I.refl k, h, D.map_refl_obj k _, D.map_refl_obj k _, ?_⟩
  exact D.map_refl_map k ((D.map h).map r.mor)

noncomputable def colimId (A : ColimObj D) : ColimHom D A A :=
  let p := (Quotient.exists_rep A).choose
  let hp : mkObj D p.1 p.2 = A := (Quotient.exists_rep A).choose_spec
  mkHom D ⟨p.1, p.2, p.2, (D.cat p.1).id p.2, hp, hp⟩

lemma colimId_eq {A : ColimObj D} (i : I.Idx) (X : D.Obj i) (hA : mkObj D i X = A) :
    colimId D A = mkHom D ⟨i, X, X, (D.cat i).id X, hA, hA⟩ := by
  let p := (Quotient.exists_rep A).choose
  have hp : mkObj D p.1 p.2 = A := (Quotient.exists_rep A).choose_spec
  have hrel : objRel D p ⟨i, X⟩ := Quotient.exact (hp.trans hA.symm)
  obtain ⟨k, h₁, h₂, pXY⟩ := hrel
  apply Quotient.sound
  refine ⟨k, h₁, h₂, pXY, pXY, ?_⟩
  rw [(D.map h₁).map_id, (D.map h₂).map_id, castHom_id]

lemma comp_rep_equiv {A B C : ColimObj D}
    {r₁ r₁' : HomRep D A B} {r₂ r₂' : HomRep D B C}
    (hr₁ : homRel D r₁ r₁') (hr₂ : homRel D r₂ r₂')
    {m : I.Idx} (h₁ : I.le r₁.idx m) (h₂ : I.le r₂.idx m)
    (pY : (D.map h₁).obj r₁.cod = (D.map h₂).obj r₂.dom)
    {m' : I.Idx} (h₁' : I.le r₁'.idx m') (h₂' : I.le r₂'.idx m')
    (pY' : (D.map h₁').obj r₁'.cod = (D.map h₂').obj r₂'.dom) :
    homRel D
      ⟨m, (D.map h₁).obj r₁.dom, (D.map h₂).obj r₂.cod,
        (D.cat m).comp ((D.map h₂).map r₂.mor)
          (castHom (C := D.cat m) rfl pY ((D.map h₁).map r₁.mor)),
        (mkObj_map D h₁ r₁.dom).trans r₁.hdom,
        (mkObj_map D h₂ r₂.cod).trans r₂.hcod⟩
      ⟨m', (D.map h₁').obj r₁'.dom, (D.map h₂').obj r₂'.cod,
        (D.cat m').comp ((D.map h₂').map r₂'.mor)
          (castHom (C := D.cat m') rfl pY' ((D.map h₁').map r₁'.mor)),
        (mkObj_map D h₁' r₁'.dom).trans r₁'.hdom,
        (mkObj_map D h₂' r₂'.cod).trans r₂'.hcod⟩ := by
  obtain ⟨k₁, hk₁₁, hk₁₂, pX₁, pY₁, hmor₁⟩ := hr₁
  obtain ⟨k₂, hk₂₁, hk₂₂, pX₂, pY₂, hmor₂⟩ := hr₂
  obtain ⟨n₁, hm_n₁, hm'_n₁⟩ := I.directed m m'
  obtain ⟨n₂, hk₁_n₂, hk₂_n₂⟩ := I.directed k₁ k₂
  obtain ⟨n, hn₁_n, hn₂_n⟩ := I.directed n₁ n₂
  have hmn : I.le m n := I.trans hm_n₁ hn₁_n
  have hm'n : I.le m' n := I.trans hm'_n₁ hn₁_n
  have hk₁n : I.le k₁ n := I.trans hk₁_n₂ hn₂_n
  have hk₂n : I.le k₂ n := I.trans hk₂_n₂ hn₂_n
  obtain ⟨qX₁, qY₁, e1⟩ := homRel_push D hmor₁ hk₁n (I.trans h₁ hmn) (I.trans h₁' hm'n)
  obtain ⟨qX₂, qY₂, e2⟩ := homRel_push D hmor₂ hk₂n (I.trans h₂ hmn) (I.trans h₂' hm'n)
  have pX : (D.map hmn).obj ((D.map h₁).obj r₁.dom) =
      (D.map hm'n).obj ((D.map h₁').obj r₁'.dom) := by
    rw [← D.map_trans_obj h₁ hmn, qX₁, D.map_trans_obj h₁' hm'n]
  have pZ : (D.map hmn).obj ((D.map h₂).obj r₂.cod) =
      (D.map hm'n).obj ((D.map h₂').obj r₂'.cod) := by
    rw [← D.map_trans_obj h₂ hmn, qY₂, D.map_trans_obj h₂' hm'n]
  have pM : (D.map hmn).obj ((D.map h₂).obj r₂.dom) =
      (D.map hm'n).obj ((D.map h₂').obj r₂'.dom) := by
    rw [← D.map_trans_obj h₂ hmn, qX₂, D.map_trans_obj h₂' hm'n]
  refine ⟨n, hmn, hm'n, pX, pZ, ?_⟩
  rw [(D.map hmn).map_comp, (D.map hm'n).map_comp, ← castHom_comp (C := D.cat n) pX pM pZ]
  congr 1
  · have tL : castHom (C := D.cat n) (D.map_trans_obj h₂ hmn r₂.dom) (D.map_trans_obj h₂ hmn r₂.cod)
        ((D.map (I.trans h₂ hmn)).map r₂.mor) = (D.map hmn).map ((D.map h₂).map r₂.mor) :=
      D.map_trans_map h₂ hmn r₂.mor
    have tR : castHom (C := D.cat n) (D.map_trans_obj h₂' hm'n r₂'.dom) (D.map_trans_obj h₂' hm'n r₂'.cod)
        ((D.map (I.trans h₂' hm'n)).map r₂'.mor) = (D.map hm'n).map ((D.map h₂').map r₂'.mor) :=
      D.map_trans_map h₂' hm'n r₂'.mor
    rw [← tL, ← tR, ← e2, castHom_trans, castHom_trans]
  · rw [map_castHom (D.map hmn) rfl pY, map_castHom (D.map hm'n) rfl pY', castHom_trans]
    have tL : castHom (C := D.cat n) (D.map_trans_obj h₁ hmn r₁.dom) (D.map_trans_obj h₁ hmn r₁.cod)
        ((D.map (I.trans h₁ hmn)).map r₁.mor) = (D.map hmn).map ((D.map h₁).map r₁.mor) :=
      D.map_trans_map h₁ hmn r₁.mor
    have tR : castHom (C := D.cat n) (D.map_trans_obj h₁' hm'n r₁'.dom) (D.map_trans_obj h₁' hm'n r₁'.cod)
        ((D.map (I.trans h₁' hm'n)).map r₁'.mor) = (D.map hm'n).map ((D.map h₁').map r₁'.mor) :=
      D.map_trans_map h₁' hm'n r₁'.mor
    rw [← tL, ← tR, ← e1, castHom_trans, castHom_trans, castHom_trans]

noncomputable def colimCompRep {A B C : ColimObj D}
    (r₂ : HomRep D B C) (r₁ : HomRep D A B) : HomRep D A C :=
  let hrel : objRel D ⟨r₁.idx, r₁.cod⟩ ⟨r₂.idx, r₂.dom⟩ :=
    Quotient.exact (r₁.hcod.trans r₂.hdom.symm)
  let m := hrel.choose
  let h₁ : I.le r₁.idx m := hrel.choose_spec.choose
  let h₂ : I.le r₂.idx m := hrel.choose_spec.choose_spec.choose
  let pY : (D.map h₁).obj r₁.cod = (D.map h₂).obj r₂.dom :=
    hrel.choose_spec.choose_spec.choose_spec
  ⟨m, (D.map h₁).obj r₁.dom, (D.map h₂).obj r₂.cod,
    (D.cat m).comp ((D.map h₂).map r₂.mor)
      (castHom (C := D.cat m) rfl pY ((D.map h₁).map r₁.mor)),
    (mkObj_map D h₁ r₁.dom).trans r₁.hdom,
    (mkObj_map D h₂ r₂.cod).trans r₂.hcod⟩

noncomputable def colimComp {A B C : ColimObj D}
    (g : ColimHom D B C) (f : ColimHom D A B) : ColimHom D A C :=
  Quotient.lift₂ (fun r₂ r₁ => mkHom D (colimCompRep D r₂ r₁))
    (fun r₂ r₁ r₂' r₁' hr₂ hr₁ => Quotient.sound (comp_rep_equiv D hr₁ hr₂ _ _ _ _ _ _))
    g f

lemma colimComp_eq {A B C : ColimObj D}
    (r₂ : HomRep D B C) (r₁ : HomRep D A B)
    {m : I.Idx} (h₁ : I.le r₁.idx m) (h₂ : I.le r₂.idx m)
    (pY : (D.map h₁).obj r₁.cod = (D.map h₂).obj r₂.dom) :
    colimComp D (mkHom D r₂) (mkHom D r₁) =
      mkHom D ⟨m, (D.map h₁).obj r₁.dom, (D.map h₂).obj r₂.cod,
        (D.cat m).comp ((D.map h₂).map r₂.mor)
          (castHom (C := D.cat m) rfl pY ((D.map h₁).map r₁.mor)),
        (mkObj_map D h₁ r₁.dom).trans r₁.hdom,
        (mkObj_map D h₂ r₂.cod).trans r₂.hcod⟩ := by
  change mkHom D (colimCompRep D r₂ r₁) = _
  exact Quotient.sound (comp_rep_equiv D ((homRel_equiv D A B).refl r₁)
    ((homRel_equiv D B C).refl r₂) _ _ _ h₁ h₂ pY)

lemma colimComp_same_idx {A B C : ColimObj D} {k : I.Idx}
    {X Y Z : D.Obj k} (g : (D.cat k).Hom Y Z) (f : (D.cat k).Hom X Y)
    (hA : mkObj D k X = A) (hB : mkObj D k Y = B) (hC : mkObj D k Z = C) :
    colimComp D (mkHom D ⟨k, Y, Z, g, hB, hC⟩) (mkHom D ⟨k, X, Y, f, hA, hB⟩) =
      mkHom D ⟨k, X, Z, (D.cat k).comp g f, hA, hC⟩ := by
  rw [colimComp_eq D _ _ (I.refl k) (I.refl k) rfl]
  simp only [castHom_rfl, ← (D.map (I.refl k)).map_comp]
  exact mkHom_map D ⟨k, X, Z, (D.cat k).comp g f, hA, hC⟩ (I.refl k)

noncomputable def colimCat : Cat.{u, u} (ColimObj D) where
  Hom := ColimHom D
  id := colimId D
  comp := colimComp D
  comp_assoc := by
    intro W X Y Z h g f
    refine Quotient.inductionOn₃ h g f (fun r₃ r₂ r₁ => ?_)
    have hrel₁ : objRel D ⟨r₁.idx, r₁.cod⟩ ⟨r₂.idx, r₂.dom⟩ :=
      Quotient.exact (r₁.hcod.trans r₂.hdom.symm)
    have hrel₂ : objRel D ⟨r₂.idx, r₂.cod⟩ ⟨r₃.idx, r₃.dom⟩ :=
      Quotient.exact (r₂.hcod.trans r₃.hdom.symm)
    obtain ⟨m₁, h₁₁, h₂₁, pX⟩ := hrel₁
    obtain ⟨m₂, h₂₂, h₃₂, pY⟩ := hrel₂
    obtain ⟨m, hm₁, hm₂⟩ := I.directed m₁ m₂
    have h1 : I.le r₁.idx m := I.trans h₁₁ hm₁
    have h2 : I.le r₂.idx m := I.trans h₂₁ hm₁
    have h2' : I.le r₂.idx m := I.trans h₂₂ hm₂
    have h3 : I.le r₃.idx m := I.trans h₃₂ hm₂
    have h2eq : h2 = h2' := Subsingleton.elim _ _
    have qX : (D.map h1).obj r₁.cod = (D.map h2).obj r₂.dom := by
      rw [D.map_trans_obj h₁₁ hm₁, pX, ← D.map_trans_obj h₂₁ hm₁]
    have qY : (D.map h2).obj r₂.cod = (D.map h3).obj r₃.dom := by
      rw [h2eq, D.map_trans_obj h₂₂ hm₂, pY, ← D.map_trans_obj h₃₂ hm₂]
    -- Push r₁, r₂, r₃ all to index m
    have hr1 : mkHom D r₁ = mkHom D ⟨m, (D.map h1).obj r₁.dom, (D.map h2).obj r₂.dom,
        castHom (C := D.cat m) rfl qX ((D.map h1).map r₁.mor),
        (mkObj_map D h1 r₁.dom).trans r₁.hdom,
        (mkObj_map D h2 r₂.dom).trans r₂.hdom⟩ := by
      rw [← mkHom_map D r₁ h1]
      apply Quotient.sound
      refine ⟨m, I.refl m, I.refl m, rfl, congrArg (D.map (I.refl m)).obj qX, ?_⟩
      rw [map_castHom (D.map (I.refl m)) rfl qX]
    have hr2 : mkHom D r₂ = mkHom D ⟨m, (D.map h2).obj r₂.dom, (D.map h2).obj r₂.cod,
        (D.map h2).map r₂.mor,
        (mkObj_map D h2 r₂.dom).trans r₂.hdom,
        (mkObj_map D h2 r₂.cod).trans r₂.hcod⟩ := (mkHom_map D r₂ h2).symm
    have hr3 : mkHom D r₃ = mkHom D ⟨m, (D.map h2).obj r₂.cod, (D.map h3).obj r₃.cod,
        castHom (C := D.cat m) qY.symm rfl ((D.map h3).map r₃.mor),
        (mkObj_map D h2 r₂.cod).trans r₂.hcod,
        (mkObj_map D h3 r₃.cod).trans r₃.hcod⟩ := by
      rw [← mkHom_map D r₃ h3]
      apply Quotient.sound
      refine ⟨m, I.refl m, I.refl m, congrArg (D.map (I.refl m)).obj qY.symm, rfl, ?_⟩
      rw [map_castHom (D.map (I.refl m)) qY.symm rfl]
    change colimComp D (colimComp D (mkHom D r₃) (mkHom D r₂)) (mkHom D r₁) =
      colimComp D (mkHom D r₃) (colimComp D (mkHom D r₂) (mkHom D r₁))
    rw [hr1, hr2, hr3]
    rw [colimComp_same_idx, colimComp_same_idx, colimComp_same_idx, colimComp_same_idx]
    rw [(D.cat m).comp_assoc]
  id_comp := by
    intro X Y f
    refine Quotient.inductionOn f (fun r => ?_)
    change colimComp D (colimId D Y) (mkHom D r) = mkHom D r
    rw [colimId_eq D r.idx r.cod r.hcod, colimComp_same_idx, (D.cat r.idx).id_comp]
  comp_id := by
    intro X Y f
    refine Quotient.inductionOn f (fun r => ?_)
    change colimComp D (mkHom D r) (colimId D X) = mkHom D r
    rw [colimId_eq D r.idx r.dom r.hdom, colimComp_same_idx, (D.cat r.idx).comp_id]

noncomputable def colimIncl (i : I.Idx) : Functor (D.cat i) (colimCat D) where
  obj := fun X => mkObj D i X
  map := fun {X Y} f => mkHom D ⟨i, X, Y, f, rfl, rfl⟩
  map_id := fun X => (colimId_eq D i X rfl).symm
  map_comp := fun g f => (colimComp_same_idx D g f rfl rfl rfl).symm

lemma colimIncl_comm {i j : I.Idx} (h : I.le i j) :
    functorComp (colimIncl D j) (D.map h) = colimIncl D i := by
  apply functor_ext (fun X => mkObj_map D h X)
  intro X Y f
  change castHom (C := colimCat D) (mkObj_map D h X) (mkObj_map D h Y)
      (mkHom D ⟨j, (D.map h).obj X, (D.map h).obj Y, (D.map h).map f, rfl, rfl⟩) =
    mkHom D ⟨i, X, Y, f, rfl, rfl⟩
  have hcast : ∀ {A₁ A₂ B₁ B₂ : ColimObj D} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (r : HomRep D A₁ B₁),
      castHom (C := colimCat D) hA hB (mkHom D r) =
        mkHom D ⟨r.idx, r.dom, r.cod, r.mor, r.hdom.trans hA, r.hcod.trans hB⟩ := by
    intro A₁ A₂ B₁ B₂ hA hB r
    cases hA; cases hB; rfl
  rw [hcast]
  exact mkHom_map D ⟨i, X, Y, f, rfl, rfl⟩ h

lemma colim_universal {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ i : I.Idx, Functor (D.cat i) E)
    (hF : ∀ {i j} (h : I.le i j), functorComp (F j) (D.map h) = F i) :
    ∃ (G : Functor (colimCat D) E),
      (∀ i, functorComp G (colimIncl D i) = F i) ∧
      (∀ (G' : Functor (colimCat D) E), (∀ i, functorComp G' (colimIncl D i) = F i) → G' = G) := by
  let Gobj : ColimObj D → ObjE :=
    Quotient.lift (fun p => (F p.1).obj p.2) (by
      rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨k, hi, hj, hXY⟩
      have h1 : (F k).obj ((D.map hi).obj X) = (F i).obj X :=
        congrFun (congrArg Functor.obj (hF hi)) X
      have h2 : (F k).obj ((D.map hj).obj Y) = (F j).obj Y :=
        congrFun (congrArg Functor.obj (hF hj)) Y
      rw [← h1, hXY, h2])
  have hGobj : ∀ (i : I.Idx) (X : D.Obj i), Gobj (mkObj D i X) = (F i).obj X :=
    fun _ _ => rfl
  let Gmap : ∀ {A B : ColimObj D}, ColimHom D A B → E.Hom (Gobj A) (Gobj B) :=
    fun {A B} =>
      Quotient.lift
        (fun r => castHom (C := E)
          ((hGobj r.idx r.dom).symm.trans (congrArg Gobj r.hdom))
          ((hGobj r.idx r.cod).symm.trans (congrArg Gobj r.hcod))
          ((F r.idx).map r.mor))
        (by
          rintro r₁ r₂ ⟨m, h₁, h₂, pX, pY, hmor⟩
          have hf1 := functorComp_eq_map (hF h₁) r₁.mor
          have hf2 := functorComp_eq_map (hF h₂) r₂.mor
          have hmE := map_castHom (F m) pX pY ((D.map h₁).map r₁.mor)
          rw [hmor] at hmE
          rw [← hf1, ← hf2, castHom_trans, castHom_trans, hmE, castHom_trans])
  let G : Functor (colimCat D) E := {
    obj := Gobj
    map := Gmap
    map_id := fun A => by
      obtain ⟨⟨i, X⟩, hA⟩ := Quotient.exists_rep A
      change Gmap (colimId D A) = E.id (Gobj A)
      rw [colimId_eq D i X hA]
      change castHom (C := E) ((hGobj i X).symm.trans (congrArg Gobj hA))
        ((hGobj i X).symm.trans (congrArg Gobj hA)) ((F i).map ((D.cat i).id X)) = _
      rw [(F i).map_id, castHom_id]
    map_comp := fun {A B C} g f => by
      refine Quotient.inductionOn₂ g f (fun r₂ r₁ => ?_)
      have hrel : objRel D ⟨r₁.idx, r₁.cod⟩ ⟨r₂.idx, r₂.dom⟩ :=
        Quotient.exact (r₁.hcod.trans r₂.hdom.symm)
      obtain ⟨m, h₁, h₂, pY⟩ := hrel
      change Gmap (colimComp D (mkHom D r₂) (mkHom D r₁)) =
        E.comp (Gmap (mkHom D r₂)) (Gmap (mkHom D r₁))
      rw [colimComp_eq D r₂ r₁ h₁ h₂ pY]
      change castHom (C := E)
          ((hGobj m ((D.map h₁).obj r₁.dom)).symm.trans
            (congrArg Gobj ((mkObj_map D h₁ r₁.dom).trans r₁.hdom)))
          ((hGobj m ((D.map h₂).obj r₂.cod)).symm.trans
            (congrArg Gobj ((mkObj_map D h₂ r₂.cod).trans r₂.hcod)))
          ((F m).map ((D.cat m).comp ((D.map h₂).map r₂.mor)
            (castHom (C := D.cat m) rfl pY ((D.map h₁).map r₁.mor)))) =
        E.comp
          (castHom (C := E) ((hGobj r₂.idx r₂.dom).symm.trans (congrArg Gobj r₂.hdom))
            ((hGobj r₂.idx r₂.cod).symm.trans (congrArg Gobj r₂.hcod)) ((F r₂.idx).map r₂.mor))
          (castHom (C := E) ((hGobj r₁.idx r₁.dom).symm.trans (congrArg Gobj r₁.hdom))
            ((hGobj r₁.idx r₁.cod).symm.trans (congrArg Gobj r₁.hcod)) ((F r₁.idx).map r₁.mor))
      rw [(F m).map_comp, map_castHom (F m) rfl pY]
      have hf1 := functorComp_eq_map (hF h₁) r₁.mor
      have hf2 := functorComp_eq_map (hF h₂) r₂.mor
      rw [← hf1, ← hf2, castHom_trans, castHom_trans]
      have hcast1 : castHom (C := E)
          ((functorComp_eq_obj (hF h₁) r₁.dom).trans
            ((hGobj r₁.idx r₁.dom).symm.trans (congrArg Gobj r₁.hdom)))
          ((functorComp_eq_obj (hF h₁) r₁.cod).trans
            ((hGobj r₁.idx r₁.cod).symm.trans (congrArg Gobj r₁.hcod)))
          ((F m).map ((D.map h₁).map r₁.mor)) =
          castHom (C := E)
            ((functorComp_eq_obj (hF h₁) r₁.dom).trans
              ((hGobj r₁.idx r₁.dom).symm.trans (congrArg Gobj r₁.hdom)))
            ((functorComp_eq_obj (hF h₂) r₂.dom).trans
              ((hGobj r₂.idx r₂.dom).symm.trans (congrArg Gobj r₂.hdom)))
            (castHom (C := E) rfl (congrArg (F m).obj pY) ((F m).map ((D.map h₁).map r₁.mor))) := by
        rw [castHom_trans]
      rw [hcast1, castHom_comp]
  }
  refine ⟨G, ?_, ?_⟩
  · intro i
    apply functor_ext (fun _ => rfl)
    intro X Y f
    rfl
  · intro G' hG'
    have hobj : ∀ A : ColimObj D, G'.obj A = G.obj A := by
      intro A
      refine Quotient.inductionOn A (fun ⟨i, X⟩ => ?_)
      exact congrFun (congrArg Functor.obj (hG' i)) X
    apply functor_ext hobj
    intro A B f
    refine Quotient.inductionOn f (fun r => ?_)
    cases r with
    | mk idx dom cod mor hdom hcod =>
      cases hdom; cases hcod
      exact functorComp_eq_map (hG' idx) mor

end SmallCatColim

end OMA.P_mo_267808

theorem OMA.solution : type_of% @OMA.S_mo_267808.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun n => OMA.P_mo_267808.hasDirColims_finSetLe n
  · exact fun n m h => OMA.P_mo_267808.preservesDirColims_any_finSetLe (FinSetLe m) n (finSetLeIncl h)
  · exact fun n => OMA.P_mo_267808.preservesDirColims_any_finSetLe SetCat n (finSetLeToSet n)
  · exact fun _ E n F => OMA.P_mo_267808.preservesDirColims_any_finSetLe E n F
  · exact OMA.P_mo_267808.hasDirColims_setCat
  · intro _ E hE F hFcompat
    refine ⟨⟨OMA.P_mo_267808.extFunctor E hE F hFcompat,
      OMA.P_mo_267808.extFunctor_preservesDirColims E hE F hFcompat,
      OMA.P_mo_267808.extFunctor_coconeNatIso E hE F hFcompat⟩, ?_⟩
    intro G₁ G₂ hG₁ hG₂ hC₁ hC₂
    exact OMA.P_mo_267808.extFunctor_unique E F hFcompat hG₁ hG₂ hC₁ hC₂
  · exact OMA.P_mo_267808.not_isEssSmall_setCat
  · intro I D
    refine ⟨OMA.P_mo_267808.ColimObj D, OMA.P_mo_267808.colimCat D,
      OMA.P_mo_267808.colimIncl D, fun h => OMA.P_mo_267808.colimIncl_comm D h, ?_⟩
    intro _ E F hF
    exact OMA.P_mo_267808.colim_universal D E F hF
