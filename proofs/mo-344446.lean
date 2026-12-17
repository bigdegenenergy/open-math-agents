import OMAStatements.S_mo_344446
import Mathlib.Computability.Ackermann

open OMA.S_mo_344446

namespace OMA.P_mo_344446

theorem stepEval : ∀ {τ : Ty} {t t' : Term τ}, Step t t' → eval t = eval t' := by
  intro τ t t' h
  induction h with
  | kRedex => rfl
  | sRedex => rfl
  | recZero => rfl
  | recSucc => rfl
  | appL x _ ih => exact congrArg (fun g => g (eval x)) ih
  | appR f _ ih => exact congrArg (eval f) ih

theorem msTrans {τ : Ty} {a b c : Term τ} (h1 : MultiStep a b) (h2 : MultiStep b c) :
    MultiStep a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact MultiStep.step h (ih h2)

theorem msAppR {σ τ : Ty} (f : Term (.arr σ τ)) {x x' : Term σ} (h : MultiStep x x') :
    MultiStep (.app f x) (.app f x') := by
  induction h with
  | refl => exact MultiStep.refl _
  | step h _ ih => exact MultiStep.step (Step.appR f h) ih

theorem evalNumeral (n : Nat) : eval (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (eval (numeral n)) = n + 1; rw [ih]

def TRed : (τ : Ty) → Term τ → Prop
  | .nat, t => MultiStep t (numeral (eval t))
  | .arr σ τ, t => ∀ x, TRed σ x → TRed τ (.app t x)

theorem redBack : ∀ (τ : Ty) {t t' : Term τ}, Step t t' → TRed τ t' → TRed τ t
  | .nat, t, t', h, h' => by
      show MultiStep t (numeral (eval t))
      rw [stepEval h]; exact MultiStep.step h h'
  | .arr _ τ, _, _, h, h' => fun x hx => redBack τ (Step.appL x h) (h' x hx)

theorem redBackMs {τ : Ty} {t t' : Term τ} (h : MultiStep t t') (h' : TRed τ t') : TRed τ t := by
  induction h with
  | refl => exact h'
  | step h1 _ ih => exact redBack τ h1 (ih h')

theorem redNumeral (n : Nat) : TRed .nat (numeral n) := by
  show MultiStep (numeral n) (numeral (eval (numeral n)))
  rw [evalNumeral]; exact MultiStep.refl _

theorem redAll : ∀ {τ : Ty} (t : Term τ), TRed τ t := by
  intro τ t
  induction t with
  | zero => exact MultiStep.refl _
  | succ =>
      intro x hx
      exact msAppR Term.succ hx
  | k => intro x hx y _; exact redBack _ (Step.kRedex x y) hx
  | s => intro f hf g hg x hx; exact redBack _ (Step.sRedex f g x) (hf x hx _ (hg x hx))
  | recT σ =>
      intro z hz st hst n hn
      have key : ∀ m : Nat, TRed σ (.app (.app (.app (.recT σ) z) st) (numeral m)) := by
        intro m
        induction m with
        | zero => exact redBack _ (Step.recZero z st) hz
        | succ m ih =>
            exact redBack _ (Step.recSucc z st (numeral m)) (hst _ (redNumeral m) _ ih)
      exact redBackMs (msAppR _ hn) (key _)
  | app f x ihf ihx => exact ihf x ihx

theorem normNat (t : Term .nat) : MultiStep t (numeral (eval t)) := redAll t

theorem normFun (f : Term (.arr .nat .nat)) (n : Nat) :
    MultiStep (.app f (numeral n)) (numeral (eval f n)) := by
  have h : MultiStep (.app f (numeral n)) (numeral (eval f (eval (numeral n)))) :=
    redAll f (numeral n) (redNumeral n)
  rw [evalNumeral] at h; exact h

theorem normFun2 (g : Term (.arr .nat (.arr .nat .nat))) (m n : Nat) :
    MultiStep (.app (.app g (numeral m)) (numeral n)) (numeral (eval g m n)) := by
  have h : MultiStep (.app (.app g (numeral m)) (numeral n))
      (numeral (eval g (eval (numeral m)) (eval (numeral n)))) :=
    redAll g (numeral m) (redNumeral m) (numeral n) (redNumeral n)
  rw [evalNumeral, evalNumeral] at h; exact h

/-! Combinatory abstraction machinery. -/

def tarrs : List Ty → Ty → Ty
  | [], τ => τ
  | σ :: Γ, τ => tarrs Γ (.arr σ τ)

def TEnv : List Ty → Type
  | [] => Unit
  | σ :: Γ => InterpTy σ × TEnv Γ

def tApp : {Γ : List Ty} → {τ : Ty} → InterpTy (tarrs Γ τ) → TEnv Γ → InterpTy τ
  | [], _, f, _ => f
  | σ :: Γ, τ, f, e => (tApp (Γ := Γ) (τ := .arr σ τ) f (Prod.snd (α := InterpTy σ) e))
      (Prod.fst (β := TEnv Γ) e)

def TRep (L : Nat) (Γ : List Ty) (τ : Ty) (F : TEnv Γ → InterpTy τ) : Prop :=
  ∃ t : Term (tarrs Γ τ), t.recLevel ≤ L ∧ ∀ e, tApp (eval t) e = F e

theorem maxle {a b L : Nat} (ha : a ≤ L) (hb : b ≤ L) : Nat.max a b ≤ L := Nat.max_le.2 ⟨ha, hb⟩

theorem TRep.congr {L : Nat} {Γ : List Ty} {τ : Ty} {F G : TEnv Γ → InterpTy τ}
    (h : TRep L Γ τ F) (hFG : ∀ e, F e = G e) : TRep L Γ τ G := by
  obtain ⟨t, hl, ht⟩ := h; exact ⟨t, hl, fun e => (ht e).trans (hFG e)⟩

theorem TRep.lam {L : Nat} {σ : Ty} {Γ : List Ty} {τ : Ty} {F : TEnv (σ :: Γ) → InterpTy τ}
    (h : TRep L (σ :: Γ) τ F) :
    TRep L Γ (.arr σ τ) (fun e x => F ((x, e) : InterpTy σ × TEnv Γ)) := by
  obtain ⟨t, hl, ht⟩ := h
  exact ⟨t, hl, fun e => funext fun x => ht ((x, e) : InterpTy σ × TEnv Γ)⟩

theorem TRep.unlam {L : Nat} {σ : Ty} {Γ : List Ty} {τ : Ty} {G : TEnv Γ → InterpTy (.arr σ τ)}
    (h : TRep L Γ (.arr σ τ) G) :
    TRep L (σ :: Γ) τ (fun e => G (Prod.snd (α := InterpTy σ) e) (Prod.fst (β := TEnv Γ) e)) := by
  obtain ⟨t, hl, ht⟩ := h
  exact ⟨t, hl, fun e => congrFun (ht (Prod.snd (α := InterpTy σ) e)) (Prod.fst (β := TEnv Γ) e)⟩

def constTerm : (Γ : List Ty) → {τ : Ty} → Term τ → Term (tarrs Γ τ)
  | [], _, t => t
  | σ :: Γ, τ, t => constTerm Γ (Term.app (@Term.k τ σ) t)

theorem constTermSpec : ∀ (Γ : List Ty) {τ : Ty} (t : Term τ) (e : TEnv Γ),
    tApp (eval (constTerm Γ t)) e = eval t
  | [], _, _, _ => rfl
  | σ :: Γ, τ, t, e => by
      show tApp (eval (constTerm Γ (Term.app (@Term.k τ σ) t))) (Prod.snd (α := InterpTy σ) e)
        (Prod.fst (β := TEnv Γ) e) = eval t
      rw [constTermSpec Γ]; rfl

theorem constTermLevel {L : Nat} : ∀ (Γ : List Ty) {τ : Ty} (t : Term τ), t.recLevel ≤ L →
    (constTerm Γ t).recLevel ≤ L
  | [], _, _, h => h
  | σ :: Γ, τ, t, h => constTermLevel Γ (Term.app (@Term.k τ σ) t) (maxle (Nat.zero_le _) h)

theorem TRep.const {L : Nat} (Γ : List Ty) {τ : Ty} (t : Term τ) (hl : t.recLevel ≤ L) :
    TRep L Γ τ (fun _ => eval t) :=
  ⟨constTerm Γ t, constTermLevel Γ t hl, constTermSpec Γ t⟩

theorem TRep.app {L : Nat} : ∀ (Γ : List Ty) {σ τ : Ty} {F : TEnv Γ → InterpTy (.arr σ τ)}
    {X : TEnv Γ → InterpTy σ}, TRep L Γ (.arr σ τ) F → TRep L Γ σ X → TRep L Γ τ (fun e => F e (X e))
  | [], _, _, F, X, ⟨tf, hf, ef⟩, ⟨tx, hx, ex⟩ => ⟨Term.app tf tx, maxle hf hx, fun e => by
      have h1 : eval tf = F e := ef e
      have h2 : eval tx = X e := ex e
      exact _root_.congr h1 h2⟩
  | ρ :: Γ, σ, τ, _, _, hF, hX =>
      (TRep.app Γ (TRep.app Γ (TRep.const Γ (@Term.s ρ σ τ) (Nat.zero_le _)) hF.lam)
        hX.lam).unlam.congr (fun _ => rfl)

theorem TRep.weaken {L : Nat} {Γ : List Ty} {τ : Ty} (σ : Ty) {F : TEnv Γ → InterpTy τ}
    (h : TRep L Γ τ F) : TRep L (σ :: Γ) τ (fun e => F (Prod.snd (α := InterpTy σ) e)) :=
  (TRep.app Γ (TRep.const Γ (@Term.k τ σ) (Nat.zero_le _)) h).unlam

def idTerm (σ : Ty) : Term (.arr σ σ) :=
  Term.app (Term.app (@Term.s σ (.arr σ σ) σ) (@Term.k σ (.arr σ σ))) (@Term.k σ σ)

theorem TRep.var0 {L : Nat} (Γ : List Ty) (σ : Ty) :
    TRep L (σ :: Γ) σ (fun e => Prod.fst (β := TEnv Γ) e) :=
  (TRep.const Γ (idTerm σ) (maxle (maxle (Nat.zero_le _) (Nat.zero_le _)) (Nat.zero_le _))).unlam

def RepEnv (L : Nat) (Γ : List Ty) : (Δ : List Ty) → (TEnv Γ → TEnv Δ) → Prop
  | [], _ => True
  | σ :: Δ, Xs => TRep L Γ σ (fun e => Prod.fst (β := TEnv Δ) (Xs e)) ∧
      RepEnv L Γ Δ (fun e => Prod.snd (α := InterpTy σ) (Xs e))

theorem TRep.multi {L : Nat} {Γ : List Ty} : ∀ (Δ : List Ty) {τ : Ty}
    {G : TEnv Γ → InterpTy (tarrs Δ τ)} {Xs : TEnv Γ → TEnv Δ},
    TRep L Γ (tarrs Δ τ) G → RepEnv L Γ Δ Xs → TRep L Γ τ (fun e => tApp (G e) (Xs e))
  | [], _, _, _, hG, _ => hG.congr (fun _ => rfl)
  | σ :: Δ, τ, _, _, hG, ⟨h1, h2⟩ =>
      (TRep.app Γ (TRep.multi Δ (τ := .arr σ τ) hG h2) h1).congr (fun _ => rfl)

theorem TRep.subst {L : Nat} {Γ Δ : List Ty} {τ : Ty} {F : TEnv Δ → InterpTy τ}
    {Xs : TEnv Γ → TEnv Δ} (hF : TRep L Δ τ F) (hX : RepEnv L Γ Δ Xs) :
    TRep L Γ τ (fun e => F (Xs e)) := by
  obtain ⟨t, hl, ht⟩ := hF
  exact (TRep.multi Δ (TRep.const Γ t hl) hX).congr (fun e => ht (Xs e))

theorem RepEnv.weaken {L : Nat} {Γ : List Ty} (σ : Ty) : ∀ (Δ : List Ty) {Xs : TEnv Γ → TEnv Δ},
    RepEnv L Γ Δ Xs → RepEnv L (σ :: Γ) Δ (fun e => Xs (Prod.snd (α := InterpTy σ) e))
  | [], _, _ => trivial
  | _ :: Δ, _, ⟨h1, h2⟩ => ⟨h1.weaken σ, RepEnv.weaken σ Δ h2⟩

theorem RepEnv.ident {L : Nat} : ∀ (Γ : List Ty), RepEnv L Γ Γ (fun e => e)
  | [] => trivial
  | σ :: Γ => ⟨TRep.var0 Γ σ, RepEnv.weaken σ Γ (RepEnv.ident Γ)⟩

/-! Primitive recursion into T_0. -/

def natCtx : Nat → List Ty
  | 0 => []
  | k + 1 => .nat :: natCtx k

def toFun : {k : Nat} → TEnv (natCtx k) → Fin k → Nat
  | 0, _ => fun i => i.elim0
  | k + 1, e => finCons (Prod.fst (β := TEnv (natCtx k)) e) (toFun (Prod.snd (α := Nat) e))

def envOf : {k : Nat} → (Fin k → Nat) → TEnv (natCtx k)
  | 0, _ => ()
  | k + 1, v => ((v ⟨0, Nat.zero_lt_succ k⟩, envOf (finTail v)) : Nat × TEnv (natCtx k))

theorem toFunEnvOf : ∀ {k : Nat} (v : Fin k → Nat), toFun (envOf v) = v
  | 0, _ => funext fun i => i.elim0
  | k + 1, v => by
      funext i
      show finCons (v ⟨0, Nat.zero_lt_succ k⟩) (toFun (envOf (finTail v))) i = v i
      rw [toFunEnvOf (finTail v)]
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨j + 1, _⟩ => rfl

theorem repProj : ∀ (k : Nat) (i : Fin k), TRep 0 (natCtx k) .nat (fun e => toFun e i)
  | 0, i => i.elim0
  | k + 1, ⟨0, _⟩ => (TRep.var0 (natCtx k) .nat).congr (fun _ => rfl)
  | k + 1, ⟨j + 1, h⟩ =>
      ((repProj k ⟨j, Nat.lt_of_succ_lt_succ h⟩).weaken .nat).congr (fun _ => rfl)

theorem repEnvOf {L : Nat} {Γ : List Ty} : ∀ (m : Nat) (Fs : Fin m → TEnv Γ → Nat),
    (∀ j, TRep L Γ .nat (Fs j)) → RepEnv L Γ (natCtx m) (fun e => envOf (fun j => Fs j e))
  | 0, _, _ => trivial
  | m + 1, Fs, h =>
      ⟨(h ⟨0, Nat.zero_lt_succ m⟩).congr (fun _ => rfl),
       repEnvOf m (fun j e => Fs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ e) (fun _ => h _)⟩

theorem primrecRep : ∀ {k : Nat} {g : (Fin k → Nat) → Nat}, PrimRec k g →
    TRep 0 (natCtx k) .nat (fun e => g (toFun e)) := by
  intro k g h
  induction h with
  | zero => exact ⟨Term.zero, Nat.le_refl _, fun _ => rfl⟩
  | succ => exact (TRep.const [] Term.succ (Nat.le_refl _)).unlam.congr (fun _ => rfl)
  | proj i => exact repProj _ i
  | @comp m k g fs _ _ ihg ihfs =>
      exact (TRep.subst ihg (repEnvOf m (fun j e => fs j (toFun e)) ihfs)).congr (fun e => by
        show g (toFun (envOf (fun j => fs j (toFun e)))) = g (fun j => fs j (toFun e))
        rw [toFunEnvOf])
  | @prec k base step _ _ ihb ihs =>
      have hsw : RepEnv 0 (.nat :: .nat :: natCtx k) (natCtx (k + 2))
          (fun e => ((Prod.fst (Prod.snd e), (Prod.fst e, Prod.snd (Prod.snd e))) :
            Nat × (Nat × TEnv (natCtx k)))) :=
        ⟨(TRep.var0 (natCtx k) .nat).weaken .nat, TRep.var0 (.nat :: natCtx k) .nat,
         RepEnv.weaken _ _ (RepEnv.weaken _ _ (RepEnv.ident _))⟩
      have hs2 := (TRep.subst ihs hsw).lam.lam
      have hr := TRep.app (natCtx (k + 1)) (TRep.app _ (TRep.app _
        (TRep.const (natCtx (k + 1)) (Term.recT .nat) (Nat.le_refl _)) (ihb.weaken .nat))
        (hs2.weaken .nat)) (TRep.var0 (natCtx k) .nat)
      exact hr.congr (fun _ => rfl)

theorem part2 (f : Nat → Nat) (hf : IsPrimRecUnary f) : IsSystemTUnaryAt 0 f := by
  obtain ⟨t, hl, ht⟩ := primrecRep hf
  exact ⟨t, hl, fun n => ht ((n, ()) : Nat × Unit)⟩

/-! Ackermann in T_1. -/

def ackStep : Nat → (Nat → Nat) → Nat → Nat :=
  fun _ f n => Nat.rec (motive := fun _ => Nat) (f 1) (fun _ ih => f ih) n

def ackR (m : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) Nat.succ ackStep m

theorem ackREq : ∀ m n, ackR m n = OMA.S_mo_344446.ack m n
  | 0, n => by show Nat.succ n = _; rw [OMA.S_mo_344446.ack]
  | m + 1, 0 => by show ackR m 1 = _; rw [ackREq m 1, OMA.S_mo_344446.ack]
  | m + 1, n + 1 => by
      show ackR m (ackR (m + 1) n) = _
      rw [ackREq (m + 1) n, ackREq m, OMA.S_mo_344446.ack]

theorem repAckStep :
    TRep 1 [] (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat))) (fun _ => ackStep) := by
  have hf3 := TRep.app _ ((((TRep.var0 (L := 1) [.nat] (.arr .nat .nat)).weaken .nat).weaken
    .nat).weaken .nat) (TRep.var0 (.nat :: [.nat, .arr .nat .nat, .nat]) .nat)
  have hin := hf3.lam.lam
  have hbody := TRep.app _ (TRep.app _ (TRep.app _
    (TRep.const [.nat, .arr .nat .nat, .nat] (Term.recT .nat) (Nat.zero_le _))
      (TRep.app _ ((TRep.var0 [.nat] (.arr .nat .nat)).weaken .nat)
        (TRep.const _ (Term.app Term.succ Term.zero) (maxle (Nat.zero_le _) (Nat.zero_le _)))))
      hin) (TRep.var0 _ _)
  exact hbody.lam.lam.lam.congr (fun _ => rfl)

theorem repAck : TRep 1 [] (.arr .nat (.arr .nat .nat)) (fun _ => ackR) :=
  (TRep.app [] (TRep.app [] (TRep.const [] (Term.recT (.arr .nat .nat)) (by decide))
    (TRep.const [] Term.succ (Nat.zero_le _))) repAckStep).congr (fun _ => rfl)

theorem part3a : ∃ t : Term (.arr .nat (.arr .nat .nat)),
    t.recLevel ≤ 1 ∧ ∀ m n : Nat, eval t m n = OMA.S_mo_344446.ack m n := by
  obtain ⟨t, hl, ht⟩ := repAck
  have h1 : eval t = ackR := ht ()
  exact ⟨t, hl, fun m n => (congrFun (congrFun h1 m) n).trans (ackREq m n)⟩

theorem part3b : IsSystemTUnaryAt 1 (fun n => OMA.S_mo_344446.ack n n) := by
  obtain ⟨t, hl, ht⟩ := (TRep.app _ (TRep.app _ (repAck.weaken .nat) (TRep.var0 [] .nat))
    (TRep.var0 [] .nat)).lam
  have h1 : eval t = fun n => ackR n n := ht ()
  exact ⟨t, hl, fun n => (congrFun h1 n).trans (ackREq n n)⟩

/-! Ackermann domination. -/

theorem ackEq : ∀ m n, OMA.S_mo_344446.ack m n = _root_.ack m n
  | 0, n => by rw [OMA.S_mo_344446.ack, _root_.ack_zero]
  | m + 1, 0 => by rw [OMA.S_mo_344446.ack, _root_.ack_succ_zero, ackEq m 1]
  | m + 1, n + 1 => by
      rw [OMA.S_mo_344446.ack, _root_.ack_succ_succ, ackEq (m + 1) n, ackEq m]

theorem finSumGe : ∀ {k : Nat} (v : Fin k → Nat) (i : Fin k), v i ≤ finSum v
  | 0, _, i => i.elim0
  | k + 1, v, ⟨0, _⟩ => Nat.le_add_right _ _
  | k + 1, v, ⟨j + 1, h⟩ => by
      have := finSumGe (finTail v) ⟨j, Nat.lt_of_succ_lt_succ h⟩
      show v ⟨j + 1, h⟩ ≤ v ⟨0, Nat.zero_lt_succ k⟩ + finSum (finTail v)
      exact Nat.le_trans this (Nat.le_add_left _ _)

theorem strengthen {k : Nat} {g : (Fin k → Nat) → Nat} {c : Nat}
    (h : ∀ v, g v < _root_.ack c (finSum v)) :
    ∃ d, ∀ v, finSum v + g v < _root_.ack d (finSum v) :=
  ⟨max 2 c + 2, fun v => by
    have h1 := h v
    have h2 := lt_ack_right c (finSum v)
    have h3 := ack_ack_lt_ack_max_add_two 2 c (finSum v)
    rw [ack_two] at h3
    omega⟩

theorem sumDom {k : Nat} : ∀ (m : Nat) (Fs : Fin m → (Fin k → Nat) → Nat),
    (∀ j, ∃ b, ∀ v, Fs j v < _root_.ack b (finSum v)) →
    ∃ B, ∀ v, finSum (fun j => Fs j v) < _root_.ack B (finSum v)
  | 0, _, _ => ⟨0, fun _ => ack_pos _ _⟩
  | m + 1, Fs, h => by
      obtain ⟨b0, hb0⟩ := h ⟨0, Nat.zero_lt_succ m⟩
      obtain ⟨B, hB⟩ := sumDom m (fun j v => Fs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v)
        (fun _ => h _)
      refine ⟨max 2 (max b0 B) + 2, fun v => ?_⟩
      have e1 := hb0 v
      have e2 := hB v
      have m1 : _root_.ack b0 (finSum v) ≤ _root_.ack (max b0 B) (finSum v) :=
        ack_mono_left _ (le_max_left _ _)
      have m2 : _root_.ack B (finSum v) ≤ _root_.ack (max b0 B) (finSum v) :=
        ack_mono_left _ (le_max_right _ _)
      have h3 := ack_ack_lt_ack_max_add_two 2 (max b0 B) (finSum v)
      rw [ack_two] at h3
      show Fs ⟨0, Nat.zero_lt_succ m⟩ v +
        finSum (fun j : Fin m => Fs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v) < _
      omega

def precFun {k : Nat} (base : (Fin k → Nat) → Nat) (step : (Fin (k + 2) → Nat) → Nat)
    (w : Fin k → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (base w) (fun n ih => step (finCons n (finCons ih w))) n

theorem precDom {k : Nat} (base : (Fin k → Nat) → Nat) (step : (Fin (k + 2) → Nat) → Nat)
    (a' b' : Nat) (ha' : ∀ w, finSum w + base w < _root_.ack a' (finSum w))
    (hb' : ∀ u, finSum u + step u < _root_.ack b' (finSum u)) (w : Fin k → Nat) :
    ∀ n, n + finSum w + precFun base step w n < _root_.ack (max a' b' + 1) (n + finSum w) := by
  intro n
  induction n with
  | zero =>
    have h1 := ha' w
    show 0 + finSum w + base w < _root_.ack (max a' b' + 1) (0 + finSum w)
    have h2 : _root_.ack a' (finSum w) ≤ _root_.ack (max a' b' + 1) (0 + finSum w) :=
      ack_le_ack (by omega) (by omega)
    omega
  | succ n ih =>
    have e : precFun base step w (n + 1) =
        step (finCons n (finCons (precFun base step w n) w)) := rfl
    have h1 := hb' (finCons n (finCons (precFun base step w n) w))
    have es : finSum (finCons n (finCons (precFun base step w n) w)) =
        n + (precFun base step w n + finSum w) := rfl
    rw [es] at h1
    have h2 : _root_.ack b' (n + (precFun base step w n + finSum w)) <
        _root_.ack b' (_root_.ack (max a' b' + 1) (n + finSum w)) :=
      ack_strictMono_right _ (by omega)
    have h3 : _root_.ack b' (_root_.ack (max a' b' + 1) (n + finSum w)) ≤
        _root_.ack (max a' b') (_root_.ack (max a' b' + 1) (n + finSum w)) :=
      ack_mono_left _ (by omega)
    have h4 : _root_.ack (max a' b' + 1) (n + 1 + finSum w) =
        _root_.ack (max a' b') (_root_.ack (max a' b' + 1) (n + finSum w)) := by
      rw [show n + 1 + finSum w = (n + finSum w) + 1 by omega, ack_succ_succ]
    rw [e, h4]
    omega

theorem prDom : ∀ {k : Nat} {g : (Fin k → Nat) → Nat}, PrimRec k g →
    ∃ c, ∀ v, g v < _root_.ack c (finSum v) := by
  intro k g h
  induction h with
  | zero => exact ⟨0, fun _ => ack_pos _ _⟩
  | succ =>
      refine ⟨1, fun v => ?_⟩
      have := finSumGe v ⟨0, Nat.zero_lt_one⟩
      show v ⟨0, Nat.zero_lt_one⟩ + 1 < _
      rw [ack_one]; omega
  | proj i =>
      refine ⟨0, fun v => ?_⟩
      have := finSumGe v i
      show v i < _
      rw [ack_zero]; omega
  | @comp m k g fs _ _ ihg ihfs =>
      obtain ⟨a, ha⟩ := ihg
      obtain ⟨B, hB⟩ := sumDom m fs ihfs
      refine ⟨max a B + 2, fun v => ?_⟩
      have h1 := ha (fun j => fs j v)
      have h2 : _root_.ack a (finSum (fun j => fs j v)) < _root_.ack a (_root_.ack B (finSum v)) :=
        ack_strictMono_right a (hB v)
      have h3 := ack_ack_lt_ack_max_add_two a B (finSum v)
      exact lt_trans h1 (lt_trans h2 h3)
  | @prec k base step _ _ ihb ihs =>
      obtain ⟨a, ha⟩ := ihb
      obtain ⟨b, hb⟩ := ihs
      obtain ⟨a', ha'⟩ := strengthen ha
      obtain ⟨b', hb'⟩ := strengthen hb
      refine ⟨max a' b' + 1, fun v => ?_⟩
      have := precDom base step a' b' ha' hb' (finTail v) (v ⟨0, Nat.zero_lt_succ k⟩)
      show precFun base step (finTail v) (v ⟨0, Nat.zero_lt_succ k⟩) <
        _root_.ack (max a' b' + 1) (v ⟨0, Nat.zero_lt_succ k⟩ + finSum (finTail v))
      omega

theorem part4a (k : Nat) (g : (Fin k → Nat) → Nat) (h : PrimRec k g) :
    ∃ c : Nat, ∀ v : Fin k → Nat, g v < OMA.S_mo_344446.ack c (finSum v) := by
  obtain ⟨c, hc⟩ := prDom h
  exact ⟨c, fun v => by rw [ackEq]; exact hc v⟩

theorem part4b : ¬ IsPrimRecUnary (fun n => OMA.S_mo_344446.ack n n) := by
  intro h
  obtain ⟨c, hc⟩ := prDom h
  have h1 : OMA.S_mo_344446.ack c c < _root_.ack c (c + 0) := hc (fun _ => c)
  rw [ackEq, Nat.add_zero] at h1
  exact Nat.lt_irrefl _ h1

/-! Part 5. -/

theorem part5a (base : Term (.arr .nat .nat))
    (step : Term (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat)))) :
    ∃ it : Term (.arr .nat (.arr .nat .nat)),
      (∀ n : Nat, eval it 0 n = eval base n) ∧
      (∀ m n : Nat, eval it (m + 1) n = eval step m (eval it m) n) ∧
      (∀ m n : Nat, MultiStep (.app (.app it (numeral m)) (numeral n))
                              (numeral (eval it m n))) :=
  ⟨Term.app (Term.app (Term.recT (.arr .nat .nat)) base) step, fun _ => rfl, fun _ _ => rfl,
   fun m n => normFun2 _ m n⟩

theorem part5b : ¬ ∃ u : Term (.arr .nat (.arr .nat .nat)),
    ∀ f : Nat → Nat, IsSystemTUnary f → ∃ e : Nat, ∀ n : Nat, eval u e n = f n := by
  rintro ⟨u, hu⟩
  have hd : IsSystemTUnary (fun n => eval u n n + 1) := by
    obtain ⟨t, -, ht⟩ := (TRep.app _ (TRep.const [.nat] Term.succ (Nat.zero_le u.recLevel))
      (TRep.app _ (TRep.app _ (TRep.const [.nat] u (Nat.le_refl _)) (TRep.var0 [] .nat))
        (TRep.var0 [] .nat))).lam
    have h1 : eval t = fun n => Nat.succ (eval u n n) := ht ()
    exact ⟨t, fun n => congrFun h1 n⟩
  obtain ⟨e, he⟩ := hu _ hd
  have h2 : eval u e e = eval u e e + 1 := he e
  exact Nat.succ_ne_self _ h2.symm

end OMA.P_mo_344446

open OMA.P_mo_344446

theorem OMA.solution : type_of% @OMA.S_mo_344446.main := by
  refine ⟨⟨fun h => stepEval h, normNat, normFun⟩, part2, ⟨part3a, part3b⟩,
    ⟨part4a, part4b, ⟨_, part3b, part4b⟩⟩, ⟨part5a, part5b⟩⟩
