import OMAStatements.S_mo_179065
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic

open OMA.S_mo_179065

namespace OMA.P_mo_179065

theorem down {S : MemStruct} {T : S.U → Prop} (h : IsTransitive S T)
    {x y : S.U} (p : InTCRefl S x y) (hy : T y) : T x := by
  rcases p with rfl | p
  · exact hy
  · induction p with
    | base hxy => exact h _ _ hy hxy
    | step hx _ ih => exact h _ _ (ih hy) hx

theorem appendMem {S : MemStruct} {x y z : S.U} (p : InTCRefl S x y)
    (h : S.mem y z) : InTC S x z := by
  rcases p with rfl | p
  · exact .base h
  · induction p with
    | base hx => exact .step hx (.base h)
    | step hx _ ih => exact .step hx (ih h)

theorem htrans (S : MemStruct) (C : S.U → Prop) : IsTransitive S (Hereditary S C) :=
  fun _ _ hy hxy z hz => hy z (Or.inr (appendMem hz hxy))

theorem hin {S : MemStruct} {C T : S.U → Prop} (h : IsTransitive S T)
    (hC : ∀ x, T x → C x) {y} (hy : T y) : Hereditary S C y :=
  fun x p => hC x (down h p hy)

theorem defStep {S : MemStruct} {M : S.U → Prop} (h : IsTransitive S M) :
    (∀ x, M x → Def1 S M x) ∧ IsTransitive S (Def1 S M) := by
  have inc : ∀ x, M x → Def1 S M x := fun x hx =>
    ⟨fun z hz => h z x hx hz, 1, fun _ => x, .mem 0 1, fun _ => hx, fun _ _ => Iff.rfl⟩
  exact ⟨inc, fun x y hy hxy => inc x (hy.1 x hxy)⟩

theorem stageTrans (S : MemStruct) (n : Nat) : IsTransitive S (LStage S n) := by
  induction n with
  | zero => exact fun _ _ h _ => h
  | succ n ih => exact (defStep ih).2

theorem stageMono (S : MemStruct) {m n : Nat} (h : m ≤ n) {x : S.U} :
    LStage S m x → LStage S n x := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hx => (defStep (stageTrans S _)).1 x (ih hx)

theorem satMap {S : MemStruct} (σ : MemAut S) {M : S.U → Prop}
    (hM : ∀ x, M (σ.toFun x) ↔ M x) {n} (φ : FOFormula n) (e : Fin n → S.U) :
    Satisfies S M (fun i => σ.toFun (e i)) φ ↔ Satisfies S M e φ := by
  induction φ with
  | eq i j =>
    simp only [Satisfies]
    exact ⟨fun h => by simpa only [σ.left_inv] using congrArg σ.invFun h, congrArg σ.toFun⟩
  | mem i j => exact σ.map_mem _ _
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ e) (ih₂ e)
  | all φ ih =>
    have env (a : S.U) : envCons (σ.toFun a) (fun i => σ.toFun (e i)) =
        fun i => σ.toFun (envCons a e i) := by
      funext i
      obtain ⟨_ | k, hk⟩ := i <;> rfl
    constructor
    · intro hh a ha
      have hv := hh (σ.toFun a) ((hM a).2 ha)
      rw [env] at hv
      exact (ih _).1 hv
    · intro hh a ha
      obtain ⟨b, rfl⟩ : ∃ b, σ.toFun b = a := ⟨σ.invFun a, σ.right_inv a⟩
      change Satisfies S M (envCons (σ.toFun b) _) φ
      rw [env]
      exact (ih _).2 (hh b ((hM b).1 ha))

theorem fixedStage {S : MemStruct} (σ : MemAut S) {n : Nat} {x : S.U}
    (hx : LStage S n x) : σ.toFun x = x := by
  induction n generalizing x with
  | zero => exact False.elim hx
  | succ n ih =>
    apply S.ext
    intro z
    obtain ⟨w, rfl⟩ : ∃ w, σ.toFun w = z := ⟨σ.invFun z, σ.right_inv z⟩
    rw [σ.map_mem]
    constructor
    · intro h
      rwa [ih (hx.1 w h)]
    · intro h
      have he : σ.toFun w = w := by
        simpa only [σ.left_inv] using congrArg σ.invFun (ih (hx.1 _ h))
      rwa [he] at h

def either {n : Nat} (p q : FOFormula n) : FOFormula n := .imp (.imp p .bot) q
def anyForm {n : Nat} (l : List (FOFormula n)) : FOFormula n := l.foldr either .bot

theorem satAny {S : MemStruct} (M : S.U → Prop) {n} (e : Fin n → S.U)
    (l : List (FOFormula n)) : Satisfies S M e (anyForm l) ↔
      ∃ p ∈ l, Satisfies S M e p := by
  classical
  induction l with
  | nil => simp [anyForm, Satisfies]
  | cons p l ih =>
    change ((Satisfies S M e p → False) → Satisfies S M e (anyForm l)) ↔ _
    simp only [List.mem_cons, exists_eq_or_imp, ← ih]
    tauto

@[simp] theorem envZero {α : Type} {n : Nat} (z : α) (e : Fin n → α) :
    envCons z e 0 = z := rfl

@[simp] theorem envSucc {α : Type} {n : Nat} (z : α) (e : Fin n → α) (i : Fin n) :
    envCons z e i.succ = e i := by cases i; rfl

theorem listedDef {S : MemStruct} {M : S.U → Prop} {x : S.U} (l : List S.U)
    (hl : ∀ z, S.mem z x ↔ z ∈ l) (hM : ∀ z, S.mem z x → M z) : Def1 S M x := by
  refine ⟨hM, l.length, l.get,
    anyForm (List.ofFn fun i : Fin l.length => FOFormula.eq 0 i.succ),
    fun i => hM _ ((hl _).2 (List.get_mem l i)), fun z _ => ?_⟩
  rw [satAny, hl, List.mem_iff_get]
  simp [List.mem_ofFn, Satisfies, eq_comm]

theorem stageFinite (S : MemStruct) (n : Nat) : Set.Finite (LStage S n) := by
  induction n with
  | zero => exact Set.finite_empty
  | succ n ih =>
    apply Set.Finite.of_injOn (f := fun x => {z | S.mem z x}) (t := Set.powerset (LStage S n))
    · exact fun x hx z hz => hx.1 z hz
    · exact fun x _ y _ h => S.ext x y (fun z => by
        change z ∈ {a | S.mem a x} ↔ z ∈ {a | S.mem a y}
        change {a | S.mem a x} = {a | S.mem a y} at h
        rw [h])
    · exact ih.powerset

theorem loFinite {S : MemStruct} {x : S.U} (hx : LOmega S x) : Set.Finite {z | S.mem z x} := by
  obtain ⟨_ | n, h⟩ := hx
  · exact False.elim h
  · exact (stageFinite S n).subset (fun z hz => h.1 z hz)

theorem finiteList {α : Type} {p : α → Prop} (h : Set.Finite p) :
    ∃ l : List α, ∀ z, p z ↔ z ∈ l := by
  classical
  exact ⟨h.toFinset.toList, fun z => h.mem_toFinset.symm.trans Finset.mem_toList.symm⟩

theorem loOfList {S : MemStruct} {x : S.U} (l : List S.U)
    (hl : ∀ z, S.mem z x ↔ z ∈ l) (h : ∀ z, S.mem z x → LOmega S z) : LOmega S x := by
  have bounded (l : List S.U) (h : ∀ z ∈ l, LOmega S z) :
      ∃ n, ∀ z ∈ l, LStage S n z := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨m, hm⟩ := h a (by simp)
      obtain ⟨n, hn⟩ := ih (fun z hz => h z (by simp [hz]))
      refine ⟨max m n, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact stageMono S (le_max_left _ _) hm
      · exact stageMono S (le_max_right _ _) (hn _ hz)
  obtain ⟨n, hn⟩ := bounded l (fun z hz => h z ((hl z).2 hz))
  exact ⟨n + 1, listedDef l hl (fun z hz => hn z ((hl z).1 hz))⟩

theorem ackLt {a b : Nat} (h : ackMem a b) : a < b := by
  have hp := Nat.lt_two_pow_self (n := a)
  unfold ackMem at h
  by_contra! hh
  rw [Nat.div_eq_of_lt (show b < 2 ^ a from hh.trans_lt hp)] at h
  omega

def bitList (b : Nat) : List Nat :=
  (List.range b).filter (fun a => decide ((b / 2 ^ a) % 2 = 1))

theorem memBitList (a b : Nat) : ackMem a b ↔ a ∈ bitList b := by
  classical
  change ackMem a b ↔ _
  simp only [bitList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨ackLt h, h⟩, And.right⟩

theorem inlList (b : Nat) : ∃ l : List omegaModel.U,
    ∀ z, omegaModel.mem z (Sum.inl b) ↔ z ∈ l := by
  refine ⟨(bitList b).map Sum.inl, ?_⟩
  change ∀ z : Nat ⊕ Bool, omegaMem z (Sum.inl b) ↔ z ∈ (bitList b).map Sum.inl
  intro z
  cases z with
  | inl a =>
    rw [List.mem_map]
    change ackMem a b ↔ ∃ k, k ∈ bitList b ∧ Sum.inl k = (Sum.inl a : Nat ⊕ Bool)
    simp only [Sum.inl.injEq, exists_eq_right]
    exact memBitList a b
  | inr a => cases a <;> simp [omegaMem]

theorem hfLo (b : Nat) : LOmega hfModel b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    exact loOfList (bitList b) (fun z => memBitList z b) (fun z hz => ih z (ackLt hz))

theorem inlLo (b : Nat) : LOmega omegaModel (Sum.inl b) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    obtain ⟨l, hl⟩ := inlList b
    apply loOfList l hl
    intro z hz
    cases z with
    | inl a => exact ih a (ackLt hz)
    | inr a => cases a <;> exact False.elim hz

theorem vnStep (n : Nat) : ackMem (vnOrd n) (vnOrd (n + 1)) := by
  change ((vnOrd n + 2 ^ vnOrd n) / 2 ^ vnOrd n) % 2 = 1
  rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.lt_two_pow_self)]

theorem vnStrict : StrictMono vnOrd := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact ackLt (vnStep n)

theorem notFinOmega : ¬ FinDef omegaModel (Sum.inr false) := by
  rintro ⟨l, h⟩
  have hm : ∀ n, Sum.inl (vnOrd n) ∈ l := fun n => h.1 _ ⟨n, rfl⟩
  let f : Nat → {x // x ∈ l} := fun n => ⟨Sum.inl (vnOrd n), hm n⟩
  have hi : Function.Injective f := fun a b hab =>
    vnStrict.injective (Sum.inl.inj (congrArg Subtype.val hab))
  letI : Finite {x // x ∈ l} := l.finite_toSet.to_subtype
  letI : Finite Nat := Finite.of_injective f hi
  exact not_finite Nat

theorem loFin {S : MemStruct} {x : S.U} (h : LOmega S x) : FinDef S x := by
  obtain ⟨l, hl⟩ := finiteList (loFinite h)
  exact ⟨l, listedDef l hl (fun z hz => (hl z).1 hz)⟩

theorem loTrans (S : MemStruct) : IsTransitive S (LOmega S) :=
  fun x y ⟨n, hn⟩ h => ⟨n, stageTrans S n x y hn h⟩

theorem noTop : ¬ LOmega omegaModel (Sum.inr false) ∧ ¬ LOmega omegaModel (Sum.inr true) :=
  ⟨fun h => notFinOmega (loFin h), fun h => notFinOmega (loFin (loTrans _ _ _ h True.intro))⟩

def both {n : Nat} (p q : FOFormula n) : FOFormula n := .imp (.imp p (.imp q .bot)) .bot
def someForm {n : Nat} (p : FOFormula (n+1)) : FOFormula n := .imp (.all (.imp p .bot)) .bot
def same {n : Nat} (p q : FOFormula n) : FOFormula n := both (.imp p q) (.imp q p)

@[simp] theorem satBoth {S : MemStruct} {M : S.U → Prop} {n} {e : Fin n → S.U} (p q) :
    Satisfies S M e (both p q) ↔ Satisfies S M e p ∧ Satisfies S M e q := by
  classical
  simp only [both, Satisfies]
  tauto

@[simp] theorem satSome {S : MemStruct} {M : S.U → Prop} {n} {e : Fin n → S.U} (p) :
    Satisfies S M e (someForm p) ↔ ∃ a, M a ∧ Satisfies S M (envCons a e) p := by
  classical
  simp [someForm, Satisfies]

@[simp] theorem satSame {S : MemStruct} {M : S.U → Prop} {n} {e : Fin n → S.U} (p q) :
    Satisfies S M e (same p q) ↔ (Satisfies S M e p ↔ Satisfies S M e q) := by
  rw [same, satBoth]
  exact iff_def.symm

theorem names {S : MemStruct} {x : S.U} (hx : Acc S.mem x)
    (hf : ∀ y, InTCRefl S y x → Set.Finite {z | S.mem z y}) :
    ∀ n (i : Fin n), ∃ p : FOFormula n, ∀ e, Satisfies S (fun _ => True) e p ↔ e i = x := by
  classical
  induction hx with
  | intro x h ih =>
    intro n i
    obtain ⟨l, hl⟩ := finiteList (hf x (Or.inl rfl))
    have sub (a : {y // y ∈ l}) := ih a.val ((hl _).2 a.property)
      (fun y hy => hf y (Or.inr (appendMem hy ((hl _).2 a.property)))) (n+1) 0
    choose p hp using sub
    refine ⟨.all (same (.mem 0 i.succ) (anyForm (l.attach.map p))), fun e => ?_⟩
    have aux (z : S.U) :
        Satisfies S (fun _ => True) (envCons z e) (anyForm (l.attach.map p)) ↔ S.mem z x := by
      simp only [satAny, List.mem_map, List.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, ha⟩
        have he := (hp a _).1 ha
        change z = a.val at he
        exact (hl z).2 (he ▸ a.property)
      · intro hz
        exact ⟨p ⟨z, (hl z).1 hz⟩, ⟨⟨z, (hl z).1 hz⟩, rfl⟩, (hp _ _).2 rfl⟩
    change (∀ z, True → Satisfies S _ (envCons z e) (same _ _)) ↔ _
    simp only [true_implies, satSame, Satisfies, aux]
    change (∀ z, S.mem z (e i) ↔ S.mem z x) ↔ _
    exact ⟨S.ext _ _, fun h z => by rw [h]⟩

theorem inlAcc (b : Nat) : Acc omegaModel.mem (Sum.inl b) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    constructor
    intro z hz
    cases z with
    | inl a => exact ih a (ackLt hz)
    | inr a => cases a <;> exact False.elim hz

theorem allAcc (x : omegaModel.U) : Acc omegaModel.mem x := by
  have hω : Acc omegaModel.mem (Sum.inr false) := by
    constructor
    intro z hz
    cases z with
    | inl a => exact inlAcc a
    | inr a => cases a <;> exact False.elim hz
  cases x with
  | inl a => exact inlAcc a
  | inr a =>
    cases a
    · exact hω
    · constructor
      intro z hz
      cases z with
      | inl a => exact False.elim hz
      | inr a => cases a
                 · exact hω
                 · exact False.elim hz

theorem odInl (b : Nat) : GlobalOD omegaModel (Sum.inl b) := by
  obtain ⟨p, hp⟩ := names (inlAcc b) (fun y hy =>
    loFinite (down (loTrans _) hy (inlLo b))) 1 0
  exact ⟨p, (hp _).2 rfl, fun y hy => (hp _).1 hy⟩

theorem omegaUnique (x : omegaModel.U) :
    ((∃ a, omegaModel.mem a x) ∧
      ∀ a, omegaModel.mem a x → ∃ b, omegaModel.mem b x ∧ omegaModel.mem a b) ↔
    x = Sum.inr false := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    cases x with
    | inl n =>
      exfalso
      have loop (k : Nat) : ∀ m, n - m = k → ¬ omegaModel.mem (Sum.inl m) (Sum.inl n) := by
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro m hk hm
          obtain ⟨b, hb, hab⟩ := h (Sum.inl m) hm
          cases b with
          | inl b =>
            have h₁ := ackLt hb
            have h₂ := ackLt hab
            exact ih (n-b) (by omega) b rfl hb
          | inr b => cases b <;> exact False.elim hb
      cases a with
      | inl a => exact loop _ a rfl ha
      | inr a => cases a <;> exact ha
    | inr flag =>
      cases flag
      · rfl
      · obtain ⟨b, hb, hab⟩ := h (Sum.inr false) True.intro
        cases b with
        | inl b => exact False.elim hb
        | inr b => cases b <;> contradiction
  · rintro rfl
    refine ⟨⟨Sum.inl (vnOrd 0), ⟨0, rfl⟩⟩, fun a ha => ?_⟩
    cases a with
    | inl a =>
      obtain ⟨n, rfl⟩ := ha
      exact ⟨Sum.inl (vnOrd (n+1)), ⟨n+1, rfl⟩, vnStep n⟩
    | inr a => cases a <;> exact False.elim ha

def omegaForm (n : Nat) : FOFormula (n + 1) :=
  both (someForm (.mem 0 (Fin.succ 0)))
    (.all (.imp (.mem 0 (Fin.succ 0))
      (someForm (both (.mem 0 (Fin.succ (Fin.succ 0))) (.mem (Fin.succ 0) 0)))))

theorem satOmega {n : Nat} (e : Fin (n+1) → omegaModel.U) :
    Satisfies omegaModel (fun _ => True) e (omegaForm n) ↔ e 0 = Sum.inr false := by
  simpa only [omegaForm, satBoth, satSome, Satisfies, envSucc, envZero, true_and, true_implies]
    using omegaUnique (e 0)

theorem odOmega : GlobalOD omegaModel (Sum.inr false) :=
  ⟨omegaForm 0, (satOmega _).2 rfl, fun y => (satOmega _).1⟩

theorem odTop : GlobalOD omegaModel (Sum.inr true) := by
  let p : FOFormula 1 := someForm (both (omegaForm 1) (.mem 0 1))
  have hp (y : omegaModel.U) : Satisfies omegaModel (fun _ => True) (fun _ => y) p ↔
      omegaModel.mem (Sum.inr false) y := by
    dsimp only [p]
    simp only [satSome, satBoth, satOmega, Satisfies, true_and]
    change (∃ a : omegaModel.U, a = Sum.inr false ∧ omegaModel.mem a y) ↔ _
    exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
  refine ⟨p, (hp _).2 True.intro, fun y hy => ?_⟩
  have h := (hp _).1 hy
  cases y with
  | inl a => exact False.elim h
  | inr a => cases a
             · exact False.elim h
             · rfl

theorem hfAcc (x : Nat) : Acc hfModel.mem x := by
  induction x using Nat.strongRecOn with
  | ind x ih => exact ⟨x, fun y hy => ih y (ackLt hy)⟩

theorem smallZero : LStage hfModel 1 (0 : Nat) :=
  listedDef ([] : List Nat) (fun z => by
    change ackMem z 0 ↔ z ∈ ([] : List Nat)
    simp only [ackMem, Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one]
    exact ⟨False.elim, List.not_mem_nil⟩) (fun z hz => by
    change ackMem z 0 at hz
    simp [ackMem] at hz)

theorem smallOne : ∀ z : Nat, hfModel.mem z (1 : Nat) ↔ z ∈ ([0] : List Nat) := by
  intro z
  cases z with
  | zero => simp [hfModel, ackMem]
  | succ z =>
    have h : ¬ hfModel.mem (z+1) (1 : Nat) := fun hm => by have := ackLt hm; omega
    exact ⟨fun hz => (h hz).elim, fun hz => (Nat.succ_ne_zero z (List.mem_singleton.1 hz)).elim⟩

theorem smallTwo : ∀ z : Nat, hfModel.mem z (2 : Nat) ↔ z ∈ ([1] : List Nat) := by
  intro z
  cases z with
  | zero => simp [hfModel, ackMem]
  | succ z =>
    cases z with
    | zero => simp [hfModel, ackMem]
    | succ z =>
      change hfModel.mem (z+2) (2 : Nat) ↔ z+2 ∈ ([1] : List Nat)
      have h : ¬ hfModel.mem (z+2) (2 : Nat) := fun hm => by have := ackLt hm; omega
      simp [h, show z+2 ≠ 1 by omega]

end OMA.P_mo_179065

open OMA.P_mo_179065

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_179065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S C
    have out (x) (h : Hereditary S C x) := h x (Or.inl rfl)
    refine ⟨out, htrans S C, ?_, ?_, fun _ h x hx z hz => h z (hx z hz), ?_⟩
    · exact fun T h => ⟨fun hC _ hx => hin h hC hx, fun hH x hx => out x (hH x hx)⟩
    · exact fun x => ⟨fun h => h x (Or.inl rfl), hin (htrans S C) (fun _ h => h)⟩
    · intro T h
      exact ⟨fun e => ⟨fun x hx => out x ((e x).2 hx),
        fun R hr hc x hx => (e x).1 (hin hr hc hx)⟩,
        fun ⟨hc, hmax⟩ x => ⟨hmax _ (htrans S C) out x, hin h hc⟩⟩
  · intro S
    refine ⟨fun _ => defStep, stageTrans S, fun _ _ h _ => stageMono S h, loTrans S,
      fun x => ⟨fun h => h x (Or.inl rfl), hin (loTrans S) (fun _ h => h)⟩, ?_, ?_⟩
    · intro T h x hx
      obtain ⟨n, hn⟩ := hx
      induction n generalizing x with
      | zero => exact False.elim hn
      | succ n ih => exact h _ ih _ hn
    · intro σ
      exact ⟨fun _ ⟨_, h⟩ => fixedStage σ h,
        fun x ⟨p, hp, hu⟩ => hu _ ((satMap σ (fun _ => Iff.rfl) p _).2 hp)⟩
  · have h₁ : LStage hfModel 2 (1 : Nat) :=
      listedDef ([0] : List Nat) smallOne (fun z hz => by
        have he : z = (0 : Nat) := List.mem_singleton.1 ((smallOne _).1 hz)
        rw [he]
        exact smallZero)
    have h₂ : LStage hfModel 3 (2 : Nat) :=
      listedDef ([1] : List Nat) smallTwo (fun z hz => by
        have he : z = (1 : Nat) := List.mem_singleton.1 ((smallTwo _).1 hz)
        rw [he]
        exact h₁)
    exact ⟨hfAcc, ⟨id, smallZero⟩, ⟨fun h => h.1 (0 : Nat) (by rfl), h₁⟩,
      ⟨fun h => (h.1 (1 : Nat) (by rfl)).1 (0 : Nat) (by rfl), h₂⟩, hfLo⟩
  · have od (x : omegaModel.U) : GlobalOD omegaModel x := by
      cases x with
      | inl a => exact odInl a
      | inr a => cases a
                 · exact odOmega
                 · exact odTop
    refine ⟨allAcc, ?_, fun x _ => od x, fun x _ => od x, noTop.1, noTop.2, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        cases x with
        | inl a => exact ⟨a, rfl⟩
        | inr a => cases a
                   · exact False.elim (noTop.1 h)
                   · exact False.elim (noTop.2 h)
      · rintro ⟨n, rfl⟩
        exact inlLo n
    · have hm (z : Nat ⊕ Bool) : omegaMem z (Sum.inr true) ↔
          z ∈ ([Sum.inr false] : List (Nat ⊕ Bool)) := by
        cases z with
        | inl a => simp [omegaMem]
        | inr a => cases a <;> simp [omegaMem]
      exact ⟨[Sum.inr false], listedDef [Sum.inr false] hm (fun z => (hm z).1)⟩
    · intro x
      refine ⟨fun h => ?_, hin (loTrans _) (fun _ => loFin)⟩
      cases x with
      | inl a => exact inlLo a
      | inr a =>
        cases a
        · exact False.elim (notFinOmega (h _ (Or.inl rfl)))
        · exact False.elim (notFinOmega (h _ (Or.inr (.base True.intro))))
