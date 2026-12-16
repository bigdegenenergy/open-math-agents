import OMAStatements.S_mo_331068
import Mathlib

open OMA.S_mo_331068

namespace OMA.P_mo_331068

section Gen
variable {L : Lang}

def sc {m : Nat} (i : Fin m) : Fin (m + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem envCons_sc {α : Type} {n : Nat} (x : α) (e : Fin n → α) (i : Fin n) :
    envCons x e (sc i) = e i := rfl

theorem funext_envCons {α : Type} {n : Nat} {g : Fin (n + 1) → α} {x : α} {e : Fin n → α}
    (h0 : g ⟨0, Nat.succ_pos n⟩ = x)
    (hs : ∀ (j : Nat) (hj : j < n), g ⟨j + 1, Nat.succ_lt_succ hj⟩ = e ⟨j, hj⟩) :
    g = envCons x e := by
  funext i
  rcases i with ⟨_ | j, hj⟩
  · exact h0
  · exact hs j (Nat.lt_of_succ_lt_succ hj)

theorem envCons_eta {α : Type} {n : Nat} (w : Fin (n + 1) → α) :
    w = envCons (w ⟨0, Nat.succ_pos n⟩) (fun j => w (sc j)) := by
  apply funext_envCons
  · rfl
  · intro j hj; rfl

theorem map_envCons {α β : Type} {n : Nat} (σ : α → β) (x : α) (e : Fin n → α) :
    (fun i => σ (envCons x e i)) = envCons (σ x) (fun i => σ (e i)) := by
  apply funext_envCons
  · rfl
  · intro j hj; rfl

def liftF {n m : Nat} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  envCons ⟨0, Nat.succ_pos m⟩ (fun j => sc (f j))

theorem comp_liftF {α : Type} {n m : Nat} (f : Fin n → Fin m) (x : α) (e : Fin m → α) :
    (fun i => envCons x e (liftF f i)) = envCons x (fun i => e (f i)) := by
  apply funext_envCons
  · rfl
  · intro j hj; rfl

def rnT {n m : Nat} (f : Fin n → Fin m) : Term L n → Term L m
  | .var i => .var (f i)
  | .const c => .const c

def rn : {n m : Nat} → (Fin n → Fin m) → Formula L n → Formula L m
  | _, _, f, .eq t1 t2 => .eq (rnT f t1) (rnT f t2)
  | _, _, f, .rel r ts => .rel r (fun i => rnT f (ts i))
  | _, _, f, .not φ => .not (rn f φ)
  | _, _, f, .and φ ψ => .and (rn f φ) (rn f ψ)
  | _, _, f, .ex φ => .ex (rn (liftF f) φ)

theorem evalT_rn (M : Struct L) {n m : Nat} (f : Fin n → Fin m) (e : Fin m → M.Dom)
    (t : Term L n) : evalTerm M e (rnT f t) = evalTerm M (fun i => e (f i)) t := by
  cases t <;> rfl

theorem sat_rn (M : Struct L) : ∀ {n m : Nat} (f : Fin n → Fin m) (φ : Formula L n)
    (e : Fin m → M.Dom), Sat M (rn f φ) e ↔ Sat M φ (fun i => e (f i))
  | _, _, f, .eq t1 t2, e => by simp only [rn, Sat, evalT_rn]
  | _, _, f, .rel r ts, e => by simp only [rn, Sat, evalT_rn]
  | _, _, f, .not φ, e => by simp only [rn, Sat, sat_rn M f φ e]
  | _, _, f, .and φ ψ, e => by simp only [rn, Sat, sat_rn M f φ e, sat_rn M f ψ e]
  | _, _, f, .ex φ, e => by
      simp only [rn, Sat]
      exact exists_congr fun x => by rw [sat_rn M (liftF f) φ, comp_liftF]

def top (n : Nat) : Formula L n :=
  .not (.ex (.not (.eq (.var ⟨0, Nat.succ_pos n⟩) (.var ⟨0, Nat.succ_pos n⟩))))

theorem sat_top (M : Struct L) {n : Nat} (e : Fin n → M.Dom) : Sat M (top n) e := by
  simp [top, Sat, evalTerm]

def bAnd {n : Nat} : List (Formula L n) → Formula L n
  | [] => top n
  | φ :: l => .and φ (bAnd l)

theorem sat_bAnd (M : Struct L) {n : Nat} (e : Fin n → M.Dom) :
    ∀ l : List (Formula L n), Sat M (bAnd l) e ↔ ∀ φ ∈ l, Sat M φ e
  | [] => by simp [bAnd, sat_top]
  | φ :: l => by simp [bAnd, Sat, sat_bAnd M e l]

def allF {n : Nat} (k : Nat) (F : Fin k → Formula L n) : Formula L n :=
  bAnd ((List.finRange k).map F)

theorem sat_allF (M : Struct L) {n : Nat} (e : Fin n → M.Dom) (k : Nat)
    (F : Fin k → Formula L n) : Sat M (allF k F) e ↔ ∀ i, Sat M (F i) e := by
  simp [allF, sat_bAnd]

def app {α : Type} {n k : Nat} (v : Fin k → α) (e : Fin n → α) : Fin (n + k) → α :=
  fun l => if h : l.val < k then v ⟨l.val, h⟩ else e ⟨l.val - k, by have := l.isLt; omega⟩

theorem app_lt {α : Type} {n k : Nat} (v : Fin k → α) (e : Fin n → α) (i : Nat)
    (h : i < n + k) (hi : i < k) : app v e ⟨i, h⟩ = v ⟨i, hi⟩ := by
  simp [app, hi]

theorem app_ge {α : Type} {n k : Nat} (v : Fin k → α) (e : Fin n → α) (i : Nat)
    (h : i < n + k) (hi : ¬ i < k) : app v e ⟨i, h⟩ = e ⟨i - k, by omega⟩ := by
  simp [app, hi]

theorem app_add {α : Type} {n k : Nat} (v : Fin k → α) (e : Fin n → α) (j : Nat)
    (h : j + k < n + k) : app v e ⟨j + k, h⟩ = e ⟨j, by omega⟩ := by
  rw [app_ge v e (j + k) h (by omega)]
  exact congrArg e (Fin.ext (by simp))

theorem app_zero {α : Type} {n : Nat} (v : Fin 0 → α) (e : Fin n → α) : app v e = e := by
  funext l; simp [app]

theorem app_cons {α : Type} {n k : Nat} (x : α) (v : Fin k → α) (e : Fin n → α) :
    app (envCons x v) e = envCons x (app v e) := by
  apply funext_envCons
  · exact app_lt (envCons x v) e 0 (by omega) (by omega)
  · intro j hj
    by_cases hjk : j < k
    · exact (app_lt (envCons x v) e (j + 1) (Nat.succ_lt_succ hj) (by omega)).trans
        (app_lt v e j hj hjk).symm
    · rw [app_ge (envCons x v) e (j + 1) (Nat.succ_lt_succ hj) (by omega), app_ge v e j hj hjk]
      exact congrArg e (Fin.ext (by simp))

def exs {n : Nat} : (k : Nat) → Formula L (n + k) → Formula L n
  | 0, φ => φ
  | k + 1, φ => exs k (Formula.ex (n := n + k) φ)

theorem sat_exs (M : Struct L) {n : Nat} : ∀ (k : Nat) (φ : Formula L (n + k))
    (e : Fin n → M.Dom), Sat M (exs k φ) e ↔ ∃ v : Fin k → M.Dom, Sat M φ (app v e)
  | 0, φ, e => by
      constructor
      · intro h
        exact ⟨Fin.elim0, by rw [app_zero]; exact h⟩
      · rintro ⟨v, h⟩
        rw [app_zero] at h
        exact h
  | k + 1, φ, e => by
      show Sat M (exs k (Formula.ex (n := n + k) φ)) e ↔ _
      rw [sat_exs M k]
      constructor
      · rintro ⟨v, x, h⟩
        exact ⟨envCons x v, by rw [app_cons]; exact h⟩
      · rintro ⟨v, h⟩
        rw [envCons_eta v, app_cons] at h
        exact ⟨fun j => v (sc j), show ∃ x, Sat M φ (envCons x _) from ⟨_, h⟩⟩

def vI {n N : Nat} (i : Fin N) : Fin (n + N) := ⟨i.val, by have := i.isLt; omega⟩

def vSh (n N : Nat) (l : Fin n) : Fin (n + N) := ⟨l.val + N, by have := l.isLt; omega⟩

def atLeast {n : Nat} (N : Nat) (ψ : Formula L (n + 1)) : Formula L n :=
  exs N (.and
    (allF N fun i => allF N fun j =>
      if i = j then top (n + N) else .not (.eq (.var (vI i)) (.var (vI j))))
    (allF N fun i => rn (envCons (vI i) (vSh n N)) ψ))

theorem app_vI {α : Type} {n N : Nat} (v : Fin N → α) (e : Fin n → α) (i : Fin N) :
    app v e (vI i) = v i := app_lt v e i.val _ i.isLt

theorem comp_atL {α : Type} {n N : Nat} (v : Fin N → α) (e : Fin n → α) (i : Fin N) :
    (fun l => app v e (envCons (vI i) (vSh n N) l)) = envCons (v i) e := by
  apply funext_envCons
  · exact app_vI v e i
  · intro j hj
    exact app_add v e j _

theorem sat_atLeast (M : Struct L) {n : Nat} (N : Nat) (ψ : Formula L (n + 1))
    (e : Fin n → M.Dom) :
    Sat M (atLeast N ψ) e ↔ ∃ v : Fin N → M.Dom, (∀ i j, i ≠ j → v i ≠ v j) ∧
      ∀ i, Sat M ψ (envCons (v i) e) := by
  unfold atLeast
  rw [sat_exs]
  refine exists_congr fun v => ?_
  show (Sat M (allF N _) (app v e) ∧ Sat M (allF N _) (app v e)) ↔ _
  rw [sat_allF, sat_allF]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · rw [sat_allF]
    refine forall_congr' fun j => ?_
    by_cases hij : i = j
    · rw [if_pos hij]
      exact iff_of_true (sat_top M _) (fun h => absurd hij h)
    · rw [if_neg hij]
      show ¬ (app v e (vI i) = app v e (vI j)) ↔ _
      rw [app_vI, app_vI]
      exact ⟨fun h _ => h, fun h => h hij⟩
  · rw [sat_rn, comp_atL]

theorem evalT_aut {M : Struct L} (σ : Aut M) {n : Nat} (e : Fin n → M.Dom) (t : Term L n) :
    evalTerm M (fun i => σ.toFun (e i)) t = σ.toFun (evalTerm M e t) := by
  cases t with
  | var i => rfl
  | const c => exact (σ.map_const c).symm

theorem sat_aut {M : Struct L} (σ : Aut M) : ∀ {n : Nat} (φ : Formula L n) (e : Fin n → M.Dom),
    Sat M φ (fun i => σ.toFun (e i)) ↔ Sat M φ e
  | _, .eq t1 t2, e => by
      simp only [Sat, evalT_aut σ]
      exact ⟨fun h => by simpa [σ.left_inv] using congrArg σ.invFun h, fun h => by rw [h]⟩
  | _, .rel r ts, e => by
      simp only [Sat, evalT_aut σ]
      exact σ.map_rel r _
  | _, .not φ, e => by simp only [Sat, sat_aut σ φ e]
  | _, .and φ ψ, e => by simp only [Sat, sat_aut σ φ e, sat_aut σ ψ e]
  | _, .ex φ, e => by
      simp only [Sat]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨σ.invFun x, ?_⟩
        rw [← sat_aut σ φ, map_envCons σ.toFun, σ.right_inv]
        exact hx
      · rintro ⟨x, hx⟩
        refine ⟨σ.toFun x, ?_⟩
        rw [← map_envCons σ.toFun, sat_aut σ φ]
        exact hx

theorem sat_aut_cons {M : Struct L} (σ : Aut M) {k : Nat} (φ : Formula L (k + 1))
    (a : Fin k → M.Dom) (ha : ∀ i, σ.toFun (a i) = a i) (x : M.Dom) :
    Sat M φ (envCons (σ.toFun x) a) ↔ Sat M φ (envCons x a) := by
  have h : envCons (σ.toFun x) a = fun i => σ.toFun (envCons x a i) := by
    rw [map_envCons]
    congr 1
    funext i
    exact (ha i).symm
  rw [h, sat_aut]

theorem sat_val {M : Struct L} {α : Type} (σ : α → M.Dom) {n : Nat} (φ : Formula L (n + 1))
    (y : α) (e : Fin n → α) :
    Sat M φ (fun i => σ (envCons y e i)) ↔ Sat M φ (envCons (σ y) (fun i => σ (e i))) := by
  rw [map_envCons]

theorem val_envCons {M : Struct L} {S : M.Dom → Prop} {n : Nat} (x : {x // S x})
    (e : Fin n → {x // S x}) :
    (fun i => (envCons x e i).val) = envCons x.val (fun i => (e i).val) :=
  map_envCons Subtype.val x e

theorem evalT_sub {M : Struct L} {S : M.Dom → Prop} (hC : ∀ c, S (M.constInterp c)) {n : Nat}
    (e : Fin n → {x // S x}) (t : Term L n) :
    (evalTerm (subStruct M S hC) e t).val = evalTerm M (fun i => (e i).val) t := by
  cases t <;> rfl

theorem tv_sat {M : Struct L} {S : M.Dom → Prop} (hC : ∀ c, S (M.constInterp c))
    (hT : TVTest M S) :
    ∀ {n : Nat} (φ : Formula L n) (e : Fin n → {x // S x}),
      Sat (subStruct M S hC) φ e ↔ Sat M φ (fun i => (e i).val)
  | _, .eq t1 t2, e => by
      show _ ↔ evalTerm M (fun i => (e i).val) t1 = evalTerm M (fun i => (e i).val) t2
      rw [← evalT_sub hC e t1, ← evalT_sub hC e t2]
      exact Subtype.ext_iff
  | _, .rel r ts, e => by
      show M.relInterp r (fun i => (evalTerm (subStruct M S hC) e (ts i)).val) ↔ _
      simp only [evalT_sub]
      rfl
  | _, .not φ, e => by simp only [Sat, tv_sat hC hT φ e]
  | _, .and φ ψ, e => by simp only [Sat, tv_sat hC hT φ e, tv_sat hC hT ψ e]
  | _, .ex φ, e => by
      show (∃ x, Sat (subStruct M S hC) φ (envCons x e)) ↔
        ∃ x, Sat M φ (envCons x (fun i => (e i).val))
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x.val, (sat_val (fun z : {x // S x} => z.val) φ x e).1 ((tv_sat hC hT φ _).1 hx)⟩
      · intro hx
        obtain ⟨y, hy, h⟩ := hT.2 φ _ (fun i => (e i).2) hx
        refine ⟨⟨y, hy⟩, ?_⟩
        exact (tv_sat hC hT φ _).2 ((sat_val (fun z : {x // S x} => z.val) φ ⟨y, hy⟩ e).2 h)

theorem elem_iff_tv (M : Struct L) (S : M.Dom → Prop) : ElemSub M S ↔ TVTest M S := by
  constructor
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun φ env hS hx => ?_⟩
    have h1 := (h (.ex φ) (fun i => ⟨env i, hS i⟩)).2 hx
    obtain ⟨y, hy⟩ := h1
    have h2 := (h φ (envCons y (fun i => ⟨env i, hS i⟩))).1 hy
    exact ⟨y.val, y.2, (sat_val (fun z : {x // S x} => z.val) φ y _).1 h2⟩
  · intro hT
    exact ⟨hT.1, fun φ e => tv_sat hT.1 hT φ e⟩

theorem tv_nonempty {M : Struct L} {S : M.Dom → Prop} (hT : TVTest M S) (x0 : M.Dom) :
    ∃ x, S x := by
  obtain ⟨x, hx, -⟩ := hT.2 (n := 0) (.eq (.var ⟨0, Nat.succ_pos _⟩) (.var ⟨0, Nat.succ_pos _⟩))
    (fun i => i.elim0) (fun i => i.elim0) ⟨x0, rfl⟩
  exact ⟨x, hx⟩

theorem dcl_self (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) (hx : A x) : InDcl M A x :=
  ⟨1, .eq (.var ⟨0, Nat.succ_pos _⟩) (.var ⟨1, Nat.one_lt_two⟩), fun _ => x, fun _ => hx, rfl,
    fun _ hy => hy⟩

theorem acl_of_dcl {M : Struct L} {A : M.Dom → Prop} {x : M.Dom} :
    InDcl M A x → InAcl M A x := by
  rintro ⟨k, φ, a, ha, hx, hu⟩
  exact ⟨k, φ, a, [x], ha, hx, fun y hy => List.mem_singleton.2 (hu y hy)⟩

theorem dcl_mono {M : Struct L} {A B : M.Dom → Prop} (hAB : ∀ y, A y → B y) {x : M.Dom} :
    InDcl M A x → InDcl M B x := by
  rintro ⟨k, φ, a, ha, hx, hu⟩
  exact ⟨k, φ, a, fun i => hAB _ (ha i), hx, hu⟩

theorem acl_mono {M : Struct L} {A B : M.Dom → Prop} (hAB : ∀ y, A y → B y) {x : M.Dom} :
    InAcl M A x → InAcl M B x := by
  rintro ⟨k, φ, a, C, ha, hx, hu⟩
  exact ⟨k, φ, a, C, fun i => hAB _ (ha i), hx, hu⟩

theorem common_params {D : Type} {A : D → Prop} {k : Nat} (ks : Fin k → Nat)
    (as : ∀ i, Fin (ks i) → D) (has : ∀ i l, A (as i l)) :
    ∃ (Mp : Nat) (P : Fin Mp → D) (pos : ∀ i, Fin (ks i) → Fin Mp),
      (∀ j, A (P j)) ∧ ∀ i l, P (pos i l) = as i l :=
  ⟨_, fun j => as (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2,
    fun i l => finSigmaFinEquiv ⟨i, l⟩, fun _ => has _ _,
    fun i l => by dsimp only; rw [Equiv.symm_apply_apply]⟩

def gPsi {k Mp m : Nat} (i : Fin k) (pos : Fin m → Fin Mp) : Fin (m + 1) → Fin ((Mp + 1) + k) :=
  envCons ⟨i.val, by have := i.isLt; omega⟩
    (fun l => ⟨(pos l).val + 1 + k, by have := (pos l).isLt; omega⟩)

def fK {k Mp : Nat} (i : Fin k) : Fin ((Mp + 1) + k) := ⟨i.val, by have := i.isLt; omega⟩

def fPhi {k Mp : Nat} : Fin (k + 1) → Fin ((Mp + 1) + k) :=
  envCons ⟨0 + k, by omega⟩ (fK (Mp := Mp))

theorem comp_gPsi {α : Type} {k Mp m : Nat} (i : Fin k) (pos : Fin m → Fin Mp) (y : Fin k → α)
    (x : α) (P : Fin Mp → α) :
    (fun l => app y (envCons x P) (gPsi i pos l)) = envCons (y i) (fun l => P (pos l)) := by
  apply funext_envCons
  · exact app_lt y (envCons x P) i.val _ i.isLt
  · intro j hj
    exact app_add y (envCons x P) ((pos ⟨j, hj⟩).val + 1) _

theorem comp_fK {α : Type} {k Mp : Nat} (y : Fin k → α) (x : α) (P : Fin Mp → α) :
    (fun i => app y (envCons x P) (fK i)) = y :=
  funext fun i => app_lt y (envCons x P) i.val _ i.isLt

theorem comp_fPhi {α : Type} {k Mp : Nat} (y : Fin k → α) (x : α) (P : Fin Mp → α) :
    (fun l => app y (envCons x P) (fPhi l)) = envCons x y := by
  apply funext_envCons
  · exact app_add y (envCons x P) 0 _
  · intro j hj
    exact app_lt y (envCons x P) j _ hj

theorem comp_fPhi2 {α : Type} {k Mp : Nat} (y : Fin k → α) (x x' : α) (P : Fin Mp → α) :
    (fun l => envCons x' (app y (envCons x P)) (liftF fK l)) = envCons x' y := by
  rw [comp_liftF, comp_fK]

theorem dcl_idem (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) (h : InDcl M (InDcl M A) x) :
    InDcl M A x := by
  obtain ⟨k, φ, b, hb, hx, hu⟩ := h
  have hb' : ∀ i, ∃ (m : Nat) (ψ : Formula L (m + 1)) (a : Fin m → M.Dom), (∀ j, A (a j)) ∧
      Sat M ψ (envCons (b i) a) ∧ ∀ y, Sat M ψ (envCons y a) → y = b i := hb
  choose ks ψs as has hsat huniq using hb'
  obtain ⟨Mp, P, pos, hPA, hP⟩ := common_params ks as has
  have key : ∀ x' : M.Dom,
      Sat M (exs (n := Mp + 1) k (.and (allF k fun i => rn (gPsi i (pos i)) (ψs i))
        (rn fPhi φ))) (envCons x' P) ↔
      ∃ y : Fin k → M.Dom, (∀ i, Sat M (ψs i) (envCons (y i) (as i))) ∧
        Sat M φ (envCons x' y) := by
    intro x'
    rw [sat_exs]
    refine exists_congr fun y => ?_
    show (Sat M (allF k _) _ ∧ Sat M (rn fPhi φ) _) ↔ _
    rw [sat_allF, sat_rn, comp_fPhi]
    refine and_congr (forall_congr' fun i => ?_) Iff.rfl
    rw [sat_rn, comp_gPsi]
    have e1 : (fun l => P (pos i l)) = as i := funext (hP i)
    rw [e1]
  refine ⟨Mp, _, P, hPA, (key x).2 ⟨b, hsat, hx⟩, fun x' hx' => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := (key x').1 hx'
  have hyb : y = b := funext fun i => huniq i (y i) (hy1 i)
  subst hyb
  exact hu x' hy2

theorem finite_of_noinj {D : Type} (N : Nat) (p : D → Prop)
    (h : ¬ ∃ v : Fin N → D, (∀ i j, i ≠ j → v i ≠ v j) ∧ ∀ i, p (v i)) :
    {x | p x}.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  apply h
  exact ⟨fun i => (f i.val).val,
    fun i j hij heq => hij (Fin.ext (f.injective (Subtype.ext heq))), fun i => (f i.val).2⟩

theorem pigeon {D : Type} (B : List D) (v : Fin (B.length + 1) → D)
    (hv : ∀ i j, i ≠ j → v i ≠ v j) (hB : ∀ i, v i ∈ B) : False := by
  classical
  have hinj : Function.Injective v := fun i j h => by
    by_contra hne
    exact hv i j hne h
  have h1 : (Finset.univ.image v).card = B.length + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have h2 : Finset.univ.image v ⊆ B.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact List.mem_toFinset.2 (hB i)
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le B
  omega

theorem acl_idem (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) (h : InAcl M (InAcl M A) x) :
    InAcl M A x := by
  classical
  obtain ⟨k, φ, b, B, hb, hx, hB⟩ := h
  have hb' : ∀ i, ∃ (m : Nat) (ψ : Formula L (m + 1)) (a : Fin m → M.Dom) (C : List M.Dom),
      (∀ j, A (a j)) ∧ Sat M ψ (envCons (b i) a) ∧ ∀ y, Sat M ψ (envCons y a) → y ∈ C := hb
  choose ks ψs as Cs has hsat hfin using hb'
  obtain ⟨Mp, P, pos, hPA, hP⟩ := common_params ks as has
  have key : ∀ x' : M.Dom,
      Sat M (exs (n := Mp + 1) k (.and (allF k fun i => rn (gPsi i (pos i)) (ψs i))
        (.and (rn fPhi φ) (.not (atLeast (B.length + 1) (rn (liftF fK) φ))))))
        (envCons x' P) ↔
      ∃ y : Fin k → M.Dom, (∀ i, Sat M (ψs i) (envCons (y i) (as i))) ∧
        Sat M φ (envCons x' y) ∧
        ¬ ∃ v : Fin (B.length + 1) → M.Dom, (∀ i j, i ≠ j → v i ≠ v j) ∧
          ∀ i, Sat M φ (envCons (v i) y) := by
    intro x'
    rw [sat_exs]
    refine exists_congr fun y => ?_
    show (Sat M (allF k _) _ ∧ (Sat M (rn fPhi φ) _ ∧ ¬ Sat M (atLeast (B.length + 1) _) _)) ↔ _
    rw [sat_allF, sat_rn, comp_fPhi, sat_atLeast]
    refine and_congr (forall_congr' fun i => ?_) (and_congr Iff.rfl (not_congr
      (exists_congr fun v => and_congr Iff.rfl (forall_congr' fun i => ?_))))
    · rw [sat_rn, comp_gPsi]
      have e1 : (fun l => P (pos i l)) = as i := funext (hP i)
      rw [e1]
    · rw [sat_rn, comp_fPhi2]
  have hY : (Set.pi Set.univ (fun i => {z | z ∈ Cs i})).Finite :=
    Set.Finite.pi (fun i => List.finite_toSet (Cs i))
  have hF : ∀ y : Fin k → M.Dom, {x' | Sat M φ (envCons x' y) ∧
      ¬ ∃ v : Fin (B.length + 1) → M.Dom, (∀ i j, i ≠ j → v i ≠ v j) ∧
        ∀ i, Sat M φ (envCons (v i) y)}.Finite := by
    intro y
    by_cases hG : ∃ v : Fin (B.length + 1) → M.Dom, (∀ i j, i ≠ j → v i ≠ v j) ∧
        ∀ i, Sat M φ (envCons (v i) y)
    · exact Set.Finite.subset Set.finite_empty (fun z hz => (hz.2 hG).elim)
    · exact Set.Finite.subset (finite_of_noinj (B.length + 1) (fun z => Sat M φ (envCons z y)) hG)
        (fun z hz => hz.1)
  have hT : {x' | ∃ y : Fin k → M.Dom, (∀ i, y i ∈ Cs i) ∧ Sat M φ (envCons x' y) ∧
      ¬ ∃ v : Fin (B.length + 1) → M.Dom, (∀ i j, i ≠ j → v i ≠ v j) ∧
        ∀ i, Sat M φ (envCons (v i) y)}.Finite := by
    apply Set.Finite.subset (Set.Finite.biUnion hY (fun y _ => hF y))
    rintro z ⟨y, hy, h1, h2⟩
    exact Set.mem_biUnion (show y ∈ Set.pi Set.univ _ from fun i _ => hy i) ⟨h1, h2⟩
  refine ⟨Mp, _, P, hT.toFinset.toList, hPA, (key x).2 ⟨b, hsat, hx, ?_⟩, fun x' hx' => ?_⟩
  · rintro ⟨v, hv, hvφ⟩
    exact pigeon B v hv (fun i => hB _ (hvφ i))
  · obtain ⟨y, hy1, hy2, hy3⟩ := (key x').1 hx'
    rw [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨y, fun i => hfin i (y i) (hy1 i), hy2, hy3⟩

theorem elem_acl (M : Struct L) (S : M.Dom → Prop) (hE : ElemSub M S) (x : M.Dom) :
    InAcl M S x ↔ S x := by
  classical
  constructor
  · rintro ⟨k, φ, a, B, ha, hx, hB⟩
    obtain ⟨hC, h⟩ := hE
    have hFfin : {y | Sat M φ (envCons y a)}.Finite :=
      Set.Finite.subset (List.finite_toSet B) (fun y hy => hB y hy)
    obtain ⟨t, ht⟩ : ∃ t : Finset M.Dom, ∀ y, y ∈ t ↔ Sat M φ (envCons y a) :=
      ⟨hFfin.toFinset, fun y => hFfin.mem_toFinset⟩
    have h1 : Sat M (atLeast t.card φ) a := by
      rw [sat_atLeast]
      exact ⟨fun i => (t.equivFin.symm i).val,
        fun i j hij heq => hij (t.equivFin.symm.injective (Subtype.ext heq)),
        fun i => (ht _).1 (t.equivFin.symm i).2⟩
    have h2 := (h (atLeast t.card φ) (fun i => ⟨a i, ha i⟩)).2 h1
    obtain ⟨v, hv, hvφ⟩ := (sat_atLeast _ t.card φ _).1 h2
    have hvφ' : ∀ i, Sat M φ (envCons (v i).val a) := by
      intro i
      have h3 := (h φ (envCons (v i) (fun i => ⟨a i, ha i⟩))).1 (hvφ i)
      exact (sat_val (fun z : {x // S x} => z.val) φ (v i) _).1 h3
    have hinj : Function.Injective (fun i => (v i).val) := fun i j hij => by
      by_contra hne
      exact hv i j hne (Subtype.ext hij)
    have hsub : Finset.univ.image (fun i => (v i).val) ⊆ t := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      exact (ht _).2 (hvφ' i)
    have heq : Finset.univ.image (fun i => (v i).val) = t :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hinj]; simp)
    have hxt : x ∈ t := (ht x).2 hx
    rw [← heq, Finset.mem_image] at hxt
    obtain ⟨i, _, rfl⟩ := hxt
    exact (v i).2
  · intro hx
    exact acl_of_dcl (dcl_self M S x hx)

theorem aut_dcl (M : Struct L) (A : M.Dom → Prop) (σ : Aut M) (hσ : ∀ a, A a → σ.toFun a = a)
    (b : M.Dom) (hb : InDcl M A b) : σ.toFun b = b := by
  obtain ⟨k, φ, a, ha, hb, hu⟩ := hb
  exact hu _ ((sat_aut_cons σ φ a (fun i => hσ _ (ha i)) b).2 hb)

theorem skolem_alg (M : Struct L) (h : HasSkolem M) :
    HasAlgSkolem M ∧ ∀ A x, InDcl M A x ↔ InAcl M A x := by
  have heq : ∀ A x, InDcl M A x ↔ InAcl M A x := fun A x =>
    ⟨acl_of_dcl, fun hx => (elem_acl M _ (h A) x).1 (acl_mono (fun y hy => dcl_self M A y hy) hx)⟩
  refine ⟨fun A => ?_, heq⟩
  have e1 : InAcl M A = InDcl M A := funext fun x => propext (heq A x).symm
  rw [e1]
  exact h A

theorem alg_iff (M : Struct L) : HasAlgSkolem M ↔
    ∀ A : M.Dom → Prop, ElemSub M (InAcl M A) ∧
      ∀ N : M.Dom → Prop, ElemSub M N → (∀ a, A a → N a) → ∀ x, InAcl M A x → N x := by
  constructor
  · intro h A
    exact ⟨h A, fun N hN hAN x hx => (elem_acl M N hN x).1 (acl_mono hAN hx)⟩
  · intro h A
    exact (h A).1

theorem sm_alg (M : Struct L) (hSM : IsStronglyMinimal M)
    (hInf : IsInfinite (InAcl M (fun _ => False))) : HasAlgSkolem M := by
  intro A
  refine (elem_iff_tv M _).2 ⟨fun c => ⟨0, .eq (.var ⟨0, Nat.succ_pos _⟩) (.const c), fun i => i.elim0,
    [M.constInterp c], fun i => i.elim0, rfl, fun y hy => List.mem_singleton.2 hy⟩,
    fun φ env henv hx => ?_⟩
  obtain ⟨x, hx⟩ := hx
  rcases hSM.2 φ env with ⟨B, hB⟩ | ⟨B, hB⟩
  · exact ⟨x, acl_idem M A x ⟨_, φ, env, B, henv, hx, hB⟩, hx⟩
  · obtain ⟨y, hy, hyB⟩ := hInf B
    refine ⟨y, acl_mono (fun _ h => False.elim h) hy, ?_⟩
    by_contra hn
    exact hyB (hB y hn)

def cbT {n : Nat} : Term (expandLang L) n → Nat
  | .var _ => 0
  | .const c => match c with
    | Sum.inl _ => 0
    | Sum.inr j => j + 1

def cb : {n : Nat} → Formula (expandLang L) n → Nat
  | _, .eq t1 t2 => max (cbT t1) (cbT t2)
  | _, .rel _ ts => Finset.univ.sup (fun i => cbT (ts i))
  | _, .not φ => cb φ
  | _, .and φ ψ => max (cb φ) (cb ψ)
  | _, .ex φ => cb φ

def trT {n m : Nat} (f : Fin n → Fin m) (g : Nat → Fin m) : Term (expandLang L) n → Term L m
  | .var i => .var (f i)
  | .const c => match c with
    | Sum.inl c0 => .const c0
    | Sum.inr j => .var (g j)

def tr : {n m : Nat} → (Fin n → Fin m) → (Nat → Fin m) → Formula (expandLang L) n → Formula L m
  | _, _, f, g, .eq t1 t2 => .eq (trT f g t1) (trT f g t2)
  | _, _, f, g, .rel r ts => .rel r (fun i => trT f g (ts i))
  | _, _, f, g, .not φ => .not (tr f g φ)
  | _, _, f, g, .and φ ψ => .and (tr f g φ) (tr f g ψ)
  | _, _, f, g, .ex φ => .ex (tr (liftF f) (fun j => sc (g j)) φ)

theorem evalT_tr (M : Struct L) (c : Nat → M.Dom) {n m : Nat} (f : Fin n → Fin m)
    (g : Nat → Fin m) (e : Fin m → M.Dom) (t : Term (expandLang L) n)
    (hg : ∀ j < cbT t, e (g j) = c j) :
    evalTerm M e (trT f g t) = evalTerm (expandStruct M c) (fun i => e (f i)) t := by
  cases t with
  | var i => rfl
  | const c0 =>
    cases c0 with
    | inl c1 => rfl
    | inr j => exact hg j (Nat.lt_succ_self j)

theorem sat_tr (M : Struct L) (c : Nat → M.Dom) : ∀ {n m : Nat} (f : Fin n → Fin m)
    (g : Nat → Fin m) (φ : Formula (expandLang L) n) (e : Fin m → M.Dom),
    (∀ j < cb φ, e (g j) = c j) →
    (Sat M (tr f g φ) e ↔ Sat (expandStruct M c) φ (fun i => e (f i)))
  | _, _, f, g, .eq t1 t2, e, hg => by
      show evalTerm M e (trT f g t1) = evalTerm M e (trT f g t2) ↔ _
      rw [evalT_tr M c f g e t1 (fun j hj => hg j (lt_of_lt_of_le hj (le_max_left _ _))),
        evalT_tr M c f g e t2 (fun j hj => hg j (lt_of_lt_of_le hj (le_max_right _ _)))]
      rfl
  | _, _, f, g, .rel r ts, e, hg => by
      show M.relInterp r (fun i => evalTerm M e (trT f g (ts i))) ↔
        M.relInterp r (fun i => evalTerm (expandStruct M c) (fun i => e (f i)) (ts i))
      have e1 : (fun i => evalTerm M e (trT f g (ts i))) =
          (fun i => evalTerm (expandStruct M c) (fun i => e (f i)) (ts i)) :=
        funext fun i => evalT_tr M c f g e (ts i) (fun j hj => hg j (lt_of_lt_of_le hj
          (Finset.le_sup (f := fun i => cbT (ts i)) (Finset.mem_univ i))))
      rw [e1]
  | _, _, f, g, .not φ, e, hg => by
      show ¬ _ ↔ ¬ _
      rw [sat_tr M c f g φ e hg]
  | _, _, f, g, .and φ ψ, e, hg => by
      show _ ∧ _ ↔ _ ∧ _
      rw [sat_tr M c f g φ e (fun j hj => hg j (lt_of_lt_of_le hj (le_max_left _ _))),
        sat_tr M c f g ψ e (fun j hj => hg j (lt_of_lt_of_le hj (le_max_right _ _)))]
  | _, _, f, g, .ex φ, e, hg => by
      show (∃ x, _) ↔ (∃ x, _)
      refine exists_congr fun x => ?_
      rw [sat_tr M c (liftF f) (fun j => sc (g j)) φ (envCons x e) (fun j hj => hg j hj),
        comp_liftF]
      exact Iff.rfl

def castL {k N : Nat} (i : Fin k) : Fin (k + N) := ⟨i.val, by have := i.isLt; omega⟩

def gE (k N : Nat) (j : Nat) : Fin (k + N + 1) :=
  if h : j < N then sc ⟨k + j, by omega⟩ else ⟨0, by omega⟩

def aE {α : Type} {k : Nat} (N : Nat) (a : Fin k → α) (c : Nat → α) : Fin (k + N) → α :=
  fun l => if h : l.val < k then a ⟨l.val, h⟩ else c (l.val - k)

theorem aE_castL {α : Type} {k N : Nat} (a : Fin k → α) (c : Nat → α) (i : Fin k) :
    aE N a c (castL i) = a i := by
  simp [aE, castL]

theorem aE_gE {α : Type} {k N : Nat} (x : α) (a : Fin k → α) (c : Nat → α) (j : Nat)
    (hj : j < N) : envCons x (aE N a c) (gE k N j) = c j := by
  simp only [gE, dif_pos hj, envCons_sc]
  simp [aE]

theorem sm_expand (M : Struct L) (c : Nat → M.Dom) (hSM : IsStronglyMinimal M) :
    IsStronglyMinimal (expandStruct M c) := by
  refine ⟨hSM.1, fun {k} φ a => ?_⟩
  have key : ∀ x : M.Dom, Sat M (tr (liftF (castL (k := k) (N := cb φ))) (gE k (cb φ)) φ)
      (envCons x (aE (cb φ) a c)) ↔ Sat (expandStruct M c) φ (envCons x a) := by
    intro x
    rw [sat_tr M c (liftF (castL (k := k) (N := cb φ))) (gE k (cb φ)) φ
      (envCons x (aE (cb φ) a c)) (fun j hj => aE_gE x a c j hj), comp_liftF]
    have e1 : (fun i => aE (cb φ) a c (castL i)) = a := funext fun i => aE_castL a c i
    exact Iff.of_eq (congrArg (fun z => Sat (expandStruct M c) φ (envCons x z)) e1)
  rcases hSM.2 (tr (liftF (castL (k := k) (N := cb φ))) (gE k (cb φ)) φ) (aE (cb φ) a c) with
    ⟨B, hB⟩ | ⟨B, hB⟩
  · exact Or.inl ⟨B, fun x hx => hB x ((key x).2 hx)⟩
  · exact Or.inr ⟨B, fun x hx => hB x (fun h => hx ((key x).1 h))⟩

theorem inf_expand (M : Struct L) (c : Nat → M.Dom) (hinj : ∀ i j, c i = c j → i = j) :
    IsInfinite (InAcl (expandStruct M c) (fun _ => False)) := by
  intro B
  obtain ⟨n, hn⟩ : ∃ n, c n ∉ B := by
    by_contra hcon
    push_neg at hcon
    have hI : (Set.range c).Infinite := Set.infinite_range_of_injective (fun i j h => hinj i j h)
    exact hI ((List.finite_toSet B).subset (by rintro _ ⟨n, rfl⟩; exact hcon n))
  refine ⟨c n, ⟨0, .eq (.var ⟨0, Nat.succ_pos _⟩) (.const (Sum.inr n)), fun i => i.elim0, [c n],
    fun i => i.elim0, rfl, fun y hy => List.mem_singleton.2 hy⟩, hn⟩

theorem expand_both (M : Struct L) (c : Nat → M.Dom) (hSM : IsStronglyMinimal M)
    (hinj : ∀ i j, c i = c j → i = j) :
    IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c) :=
  ⟨sm_expand M c hSM, sm_alg _ (sm_expand M c hSM) (inf_expand M c hinj)⟩

end Gen

def L0 : Lang := ⟨fun _ => Empty, Empty⟩

abbrev pureS (α : Type) : Struct L0 := ⟨α, fun r _ => Empty.elim r, fun c => Empty.elim c⟩

def autOf {α : Type} (e : α ≃ α) : Aut (pureS α) where
  toFun := fun x => e x
  invFun := fun x => e.symm x
  left_inv := fun x => e.symm_apply_apply x
  right_inv := fun x => e.apply_symm_apply x
  map_const := fun c => Empty.elim c
  map_rel := fun r _ => Empty.elim r

theorem pure_all {α : Type} [DecidableEq α] {k : Nat} (ψ : Formula L0 (k + 1)) (a : Fin k → α)
    (ha : ∀ i : Fin k, False) (x y : α) (hx : Sat (pureS α) ψ (envCons x a)) :
    Sat (pureS α) ψ (envCons y a) := by
  have h := (sat_aut_cons (autOf (Equiv.swap x y)) ψ a (fun i => (ha i).elim) x).2 hx
  have e1 : (autOf (Equiv.swap x y)).toFun x = y := Equiv.swap_apply_left x y
  rw [e1] at h
  exact h

theorem sm_nat : IsStronglyMinimal (pureS Nat) := by
  refine ⟨fun B => ?_, fun {k} φ a => ?_⟩
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset B.toFinset
    exact ⟨x, trivial, fun h => hx (List.mem_toFinset.2 h)⟩
  · have hR : ∀ i, a i ∈ (List.finRange k).map a := fun i =>
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hswap : ∀ x y : Nat, x ∉ (List.finRange k).map a → y ∉ (List.finRange k).map a →
        Sat (pureS Nat) φ (envCons x a) → Sat (pureS Nat) φ (envCons y a) := by
      intro x y hx hy h
      have hfix : ∀ i, (autOf (Equiv.swap x y)).toFun (a i) = a i := fun i =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hR i)) (fun h => hy (h ▸ hR i))
      have h2 := (sat_aut_cons (autOf (Equiv.swap x y)) φ a hfix x).2 h
      have e1 : (autOf (Equiv.swap x y)).toFun x = y := Equiv.swap_apply_left x y
      rw [e1] at h2
      exact h2
    by_cases hex : ∃ x, x ∉ (List.finRange k).map a ∧ Sat (pureS Nat) φ (envCons x a)
    · obtain ⟨x0, hx0, hφ⟩ := hex
      right
      exact ⟨(List.finRange k).map a, fun y hy => by
        by_contra hyR
        exact hy (hswap x0 y hx0 hyR hφ)⟩
    · left
      exact ⟨(List.finRange k).map a, fun y hy => by
        by_contra hyR
        exact hex ⟨y, hyR, hy⟩⟩

theorem nat_not_alg : ¬ HasAlgSkolem (pureS Nat) := by
  intro h
  have hT := (elem_iff_tv _ _).1 (h (fun _ => False))
  obtain ⟨x, hx⟩ := tv_nonempty hT (0 : Nat)
  obtain ⟨k, ψ, a, B, ha, hψ, hB⟩ := hx
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset B.toFinset
  exact hy (List.mem_toFinset.2 (hB y (pure_all ψ a ha x y hψ)))

theorem bool_alg : HasAlgSkolem (pureS Bool) := by
  intro A
  refine (elem_iff_tv _ _).2 ⟨fun c => Empty.elim c, fun φ env _ hx => ?_⟩
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ⟨0, .eq (.var ⟨0, Nat.succ_pos _⟩) (.var ⟨0, Nat.succ_pos _⟩), fun i => i.elim0, [true, false],
    fun i => i.elim0, rfl, fun y _ => by cases y <;> simp⟩, hx⟩

theorem bool_not_skolem : ¬ HasSkolem (pureS Bool) := by
  intro h
  have hT := (elem_iff_tv _ _).1 (h (fun _ => False))
  obtain ⟨x, hx⟩ := tv_nonempty hT true
  obtain ⟨k, ψ, a, ha, hψ, hu⟩ := hx
  have h1 := hu (!x) (pure_all ψ a ha x (!x) hψ)
  cases x <;> simp at h1

end OMA.P_mo_331068

open OMA.P_mo_331068

theorem OMA.solution : type_of% @OMA.S_mo_331068.main := by
  refine ⟨fun L M S => elem_iff_tv M S, fun L M A => ⟨fun x hx => dcl_self M A x hx,
    fun x hx => acl_of_dcl hx, fun x => ⟨dcl_idem M A x, dcl_mono (fun y hy => dcl_self M A y hy)⟩,
    fun x => ⟨acl_idem M A x, acl_mono (fun y hy => acl_of_dcl (dcl_self M A y hy))⟩⟩,
    fun L M S hE x => elem_acl M S hE x, fun L M A σ hσ b hb => aut_dcl M A σ hσ b hb,
    fun L M h => skolem_alg M h, fun L M => alg_iff M, fun L M hSM hInf => sm_alg M hSM hInf,
    fun L M c hSM hinj => expand_both M c hSM hinj,
    ⟨L0, pureS Nat, fun n => n, sm_nat, nat_not_alg,
      (expand_both _ _ sm_nat (fun i j h => h)).1, (expand_both _ _ sm_nat (fun i j h => h)).2⟩,
    ⟨L0, pureS Bool, bool_alg, bool_not_skolem⟩⟩
