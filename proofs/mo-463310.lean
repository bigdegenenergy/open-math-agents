import OMAStatements.S_mo_463310
import Mathlib.SetTheory.Ordinal.Principal

open OMA.S_mo_463310

namespace OMA.P_mo_463310

/-! ### Hilbert calculus with hypotheses -/

inductive PP (T : AForm → Prop) : List AForm → AForm → Prop
  | prov {Γ φ} : Provable T φ → PP T Γ φ
  | hyp {Γ φ} : φ ∈ Γ → PP T Γ φ
  | mp {Γ φ ψ} : PP T Γ (.imp φ ψ) → PP T Γ φ → PP T Γ ψ

theorem impSelf {T : AForm → Prop} (A : AForm) : Provable T (.imp A A) :=
  .mp (.mp (.logic (.propS A (.imp A A) A)) (.logic (.propK A (.imp A A)))) (.logic (.propK A A))

theorem ded {T : AForm → Prop} {A B : AForm} {Γ : List AForm} (h : PP T (A :: Γ) B) :
    PP T Γ (.imp A B) := by
  generalize hL : A :: Γ = L at h
  induction h with
  | prov hp => exact .mp (.prov (.logic (.propK _ _))) (.prov hp)
  | hyp hm =>
    subst hL
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .prov (impSelf _)
    · exact .mp (.prov (.logic (.propK _ _))) (.hyp hm)
  | mp _ _ ih1 ih2 => exact .mp (.mp (.prov (.logic (.propS _ _ _))) ih1) ih2

theorem ofPP {T : AForm → Prop} {φ : AForm} (h : PP T [] φ) : Provable T φ := by
  generalize hL : ([] : List AForm) = L at h
  induction h with
  | prov hp => exact hp
  | hyp hm => subst hL; simp at hm
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

variable {T : AForm → Prop}

theorem efq (A : AForm) : Provable T (.imp .bot A) := by
  apply ofPP; apply ded
  refine PP.mp (PP.prov (.logic (.propDNE A))) ?_
  apply ded
  exact PP.hyp (by simp)

theorem andI (A B : AForm) :
    Provable T (.imp A (.imp B (.imp (.imp A (.imp B .bot)) .bot))) := by
  apply ofPP; apply ded; apply ded; apply ded
  exact PP.mp (φ := B) (PP.mp (φ := A) (PP.hyp (by simp)) (PP.hyp (by simp))) (PP.hyp (by simp))

theorem andE1 (A B : AForm) : Provable T (.imp (.imp (.imp A (.imp B .bot)) .bot) A) := by
  apply ofPP; apply ded
  refine PP.mp (PP.prov (.logic (.propDNE A))) ?_
  apply ded
  refine PP.mp (φ := .imp A (.imp B .bot)) (PP.hyp (by simp)) ?_
  apply ded
  refine PP.mp (φ := .bot) (PP.prov (efq _)) ?_
  exact PP.mp (φ := A) (PP.hyp (by simp [AForm.neg])) (PP.hyp (by simp))

theorem andE2 (A B : AForm) : Provable T (.imp (.imp (.imp A (.imp B .bot)) .bot) B) := by
  apply ofPP; apply ded
  refine PP.mp (PP.prov (.logic (.propDNE B))) ?_
  apply ded
  refine PP.mp (φ := .imp A (.imp B .bot)) (PP.hyp (by simp)) ?_
  apply ded
  exact PP.hyp (by simp [AForm.neg])

theorem iffI {A B : AForm} (h1 : Provable T (.imp A B)) (h2 : Provable T (.imp B A)) :
    Provable T (AForm.iff A B) :=
  .mp (.mp (andI (.imp A B) (.imp B A)) h1) h2

theorem iffMp {A B : AForm} (h : Provable T (AForm.iff A B)) : Provable T (.imp A B) :=
  .mp (andE1 (.imp A B) (.imp B A)) h

theorem iffMpr {A B : AForm} (h : Provable T (AForm.iff A B)) : Provable T (.imp B A) :=
  .mp (andE2 (.imp A B) (.imp B A)) h

theorem impTrans {A B C : AForm} (h1 : Provable T (.imp A B)) (h2 : Provable T (.imp B C)) :
    Provable T (.imp A C) :=
  ofPP (ded (PP.mp (PP.prov h2) (PP.mp (PP.prov h1) (PP.hyp (by simp)))))

theorem iffRefl (A : AForm) : Provable T (AForm.iff A A) := iffI (impSelf A) (impSelf A)

theorem iffSymm {A B : AForm} (h : Provable T (AForm.iff A B)) : Provable T (AForm.iff B A) :=
  iffI (iffMpr h) (iffMp h)

theorem iffTrans {A B C : AForm} (h1 : Provable T (AForm.iff A B))
    (h2 : Provable T (AForm.iff B C)) : Provable T (AForm.iff A C) :=
  iffI (impTrans (iffMp h1) (iffMp h2)) (impTrans (iffMpr h2) (iffMpr h1))

theorem impMono {A A' B B' : AForm} (h1 : Provable T (.imp A' A)) (h2 : Provable T (.imp B B')) :
    Provable T (.imp (.imp A B) (.imp A' B')) := by
  apply ofPP; apply ded; apply ded
  refine PP.mp (PP.prov h2) ?_
  refine PP.mp (φ := A) (PP.hyp (by simp)) ?_
  exact PP.mp (PP.prov h1) (PP.hyp (by simp))

theorem impCongr {A A' B B' : AForm} (h1 : Provable T (AForm.iff A A'))
    (h2 : Provable T (AForm.iff B B')) : Provable T (AForm.iff (.imp A B) (.imp A' B')) :=
  iffI (impMono (iffMpr h1) (iffMp h2)) (impMono (iffMp h1) (iffMpr h2))

theorem allMono (x : Nat) {A B : AForm} (h : Provable T (.imp A B)) :
    Provable T (.imp (.all x A) (.all x B)) :=
  .mp (.logic (.allDist x A B)) (.gen h)

theorem allCongr (x : Nat) {A B : AForm} (h : Provable T (AForm.iff A B)) :
    Provable T (AForm.iff (.all x A) (.all x B)) :=
  iffI (allMono x (iffMp h)) (allMono x (iffMpr h))

theorem curry (A B C : AForm) :
    Provable T (.imp (.imp (AForm.and A B) C) (.imp A (.imp B C))) := by
  apply ofPP; apply ded; apply ded; apply ded
  refine PP.mp (φ := AForm.and A B) (PP.hyp (by simp)) ?_
  exact PP.mp (φ := B) (PP.mp (φ := A) (PP.prov (andI A B)) (PP.hyp (by simp))) (PP.hyp (by simp))

theorem uncurry (A B C : AForm) :
    Provable T (.imp (.imp A (.imp B C)) (.imp (AForm.and A B) C)) := by
  apply ofPP; apply ded; apply ded
  refine PP.mp (φ := B) (PP.mp (φ := A) (PP.hyp (by simp)) ?_) ?_
  · exact PP.mp (PP.prov (andE1 A B)) (PP.hyp (by simp [AForm.and, AForm.neg]))
  · exact PP.mp (PP.prov (andE2 A B)) (PP.hyp (by simp [AForm.and, AForm.neg]))

theorem provMono {T T' : AForm → Prop} (hTT : ∀ φ, T φ → T' φ) {φ : AForm}
    (h : Provable T φ) : Provable T' φ := by
  induction h with
  | ax h => exact .ax (hTT _ h)
  | logic h => exact .logic h
  | mp _ _ i1 i2 => exact .mp i1 i2
  | gen _ i => exact .gen i

/-! ### Henkin interpretation -/

def htr (dom : Nat → AForm) (H : AForm → AForm) : AForm → AForm
  | .eq a b => H (.eq a b)
  | .bot => .bot
  | .imp φ ψ => .imp (htr dom H φ) (htr dom H ψ)
  | .all x φ => .all x (.imp (dom x) (htr dom H φ))

def hInterp (dom : Nat → AForm) (H : AForm → AForm) : Interp where
  dom := dom
  tr := htr dom H
  tr_bot := rfl
  tr_imp := fun _ _ => rfl
  tr_all := fun _ _ => rfl

theorem truth {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) :
    ∀ φ, Provable U (AForm.iff (htr D.dom D.H φ) (D.H φ))
  | .eq a b => iffRefl _
  | .bot => iffSymm D.H_bot
  | .imp φ ψ => iffTrans (impCongr (truth D φ) (truth D ψ)) (iffSymm (D.H_imp φ ψ))
  | .all x φ => iffTrans (allCongr x (impCongr (iffRefl _) (truth D φ))) (iffSymm (D.H_all x φ))

theorem transfer {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) {φ : AForm}
    (h : Provable T φ) : Provable U (D.H φ) := by
  induction h with
  | ax h => exact D.H_ax _ h
  | logic h => exact D.H_logic _ h
  | mp _ _ ih1 ih2 => exact .mp (.mp (iffMp (D.H_imp _ _)) ih1) ih2
  | @gen x φ _ ih =>
    exact .mp (iffMpr (D.H_all _ _)) (.mp (allMono x (.logic (.propK (D.H φ) (D.dom x)))) (.gen ih))

theorem part4 (U T : AForm → Prop) (D : DefinableHenkinCompletion U T) :
    ∃ I : Interp,
        Provable U (AForm.ex 0 (I.dom 0)) ∧
        (∀ φ, Provable U (AForm.iff (I.tr φ) (D.H φ))) ∧
        (∀ φ, Provable T φ → Provable U (I.tr φ)) :=
  ⟨hInterp D.dom D.H, D.dom_nonempty, truth D,
    fun φ h => .mp (iffMpr (truth D φ)) (transfer D h)⟩

theorem interpOfD {U T : AForm → Prop} (D : DefinableHenkinCompletion U T) : InterpretableIn U T := by
  obtain ⟨I, h1, _, h3⟩ := part4 U T D
  exact ⟨I, h1, h3⟩

theorem domNE {U : AForm → Prop} : Provable U (AForm.ex 0 (.eq (.var 0) (.var 0))) := by
  apply ofPP; apply ded
  refine PP.mp (φ := .eq (.var 0) (.var 0)) ?_ (PP.prov (.logic (.eqRefl _)))
  exact PP.mp (φ := .all 0 (.imp (.eq (.var 0) (.var 0)) .bot))
    (PP.prov (.logic (.allInst 0 (.var 0) (.imp (.eq (.var 0) (.var 0)) .bot) rfl)))
    (PP.hyp (by simp [AForm.neg]))

theorem allBack {U : AForm → Prop} (x : Nat) (φ : AForm) :
    Provable U (.imp (.imp (.eq (.var x) (.var x)) φ) φ) :=
  ofPP (ded (PP.mp (φ := .eq (.var x) (.var x)) (PP.hyp (by simp)) (PP.prov (.logic (.eqRefl _)))))

def idHenkin (U T : AForm → Prop) (h : ∀ φ, T φ → U φ) : DefinableHenkinCompletion U T where
  dom x := .eq (.var x) (.var x)
  dom_nonempty := domNE
  H φ := φ
  H_ax φ hφ := .ax (h φ hφ)
  H_logic φ hφ := .logic hφ
  H_bot := iffRefl _
  H_imp _ _ := iffRefl _
  H_all x φ := iffI (allMono x (.logic (.propK φ _))) (allMono x (allBack x φ))

/-! ### Transitivity -/

def kdom (I J : Interp) (x : Nat) : AForm := AForm.and (I.dom x) (I.tr (J.dom x))

def ktr (I J : Interp) : AForm → AForm
  | .eq a b => I.tr (J.tr (.eq a b))
  | .bot => .bot
  | .imp φ ψ => .imp (ktr I J φ) (ktr I J ψ)
  | .all x φ => .all x (.imp (kdom I J x) (ktr I J φ))

def kI (I J : Interp) : Interp where
  dom := kdom I J
  tr := ktr I J
  tr_bot := rfl
  tr_imp := fun _ _ => rfl
  tr_all := fun _ _ => rfl

theorem kequiv {W : AForm → Prop} (I J : Interp) :
    ∀ φ, Provable W (AForm.iff (ktr I J φ) (I.tr (J.tr φ)))
  | .eq a b => iffRefl _
  | .bot => by rw [J.tr_bot, I.tr_bot]; exact iffRefl _
  | .imp φ ψ => by rw [J.tr_imp, I.tr_imp]; exact impCongr (kequiv I J φ) (kequiv I J ψ)
  | .all x φ => by
    rw [J.tr_all, I.tr_all, I.tr_imp]
    exact allCongr x (iffTrans (impCongr (iffRefl _) (kequiv I J φ))
      (iffI (curry _ _ _) (uncurry _ _ _)))

theorem interpTrans (W U T : AForm → Prop) (hWU : InterpretableIn W U) (hUT : InterpretableIn U T) :
    InterpretableIn W T := by
  obtain ⟨I, hI1, hI2⟩ := hWU
  obtain ⟨J, hJ1, hJ2⟩ := hUT
  refine ⟨kI I J, ?_, fun φ h => .mp (iffMpr (kequiv I J φ)) (hI2 _ (hJ2 φ h))⟩
  have h := hI2 _ hJ1
  simp only [AForm.ex, AForm.neg, I.tr_imp, I.tr_all, I.tr_bot] at h
  show Provable W (.imp (.all 0 (.imp (kdom I J 0) .bot)) .bot)
  exact impTrans (allMono 0 (curry _ _ _)) h

theorem interpCons (U T : AForm → Prop) (h : InterpretableIn U T) (hU : Consistent U) :
    Consistent T := by
  obtain ⟨I, _, h⟩ := h
  intro hT
  have := h _ hT
  rw [I.tr_bot] at this
  exact hU this

/-! ### Soundness in ℕ -/

theorem evalSubst (x : Nat) (u : ATerm) (ρ : Nat → Nat) : ∀ t,
    evalTerm ρ (substTerm x u t) = evalTerm (fun n => if n == x then evalTerm ρ u else ρ n) t
  | .var n => by by_cases h : n = x <;> simp [substTerm, evalTerm, h]
  | .zero => rfl
  | .succ t => by simp [substTerm, evalTerm, evalSubst x u ρ t]
  | .add a b => by simp [substTerm, evalTerm, evalSubst x u ρ a, evalSubst x u ρ b]
  | .mul a b => by simp [substTerm, evalTerm, evalSubst x u ρ a, evalSubst x u ρ b]

theorem evalCongr : ∀ (t : ATerm) (ρ ρ' : Nat → Nat),
    (∀ n, freeInTerm n t = true → ρ n = ρ' n) → evalTerm ρ t = evalTerm ρ' t
  | .var m, _, _, h => h m (by simp [freeInTerm])
  | .zero, _, _, _ => rfl
  | .succ t, ρ, ρ', h => by simp only [evalTerm]; rw [evalCongr t ρ ρ' h]
  | .add a b, ρ, ρ', h => by
    simp only [evalTerm]
    rw [evalCongr a ρ ρ' (fun n hn => h n (by simp [freeInTerm, hn])),
      evalCongr b ρ ρ' (fun n hn => h n (by simp [freeInTerm, hn]))]
  | .mul a b, ρ, ρ', h => by
    simp only [evalTerm]
    rw [evalCongr a ρ ρ' (fun n hn => h n (by simp [freeInTerm, hn])),
      evalCongr b ρ ρ' (fun n hn => h n (by simp [freeInTerm, hn]))]

theorem satCongr : ∀ (φ : AForm) (ρ ρ' : Nat → Nat),
    (∀ n, freeInForm n φ = true → ρ n = ρ' n) → (Sat ρ φ ↔ Sat ρ' φ)
  | .eq a b, ρ, ρ', h => by
    simp only [Sat]
    rw [evalCongr a ρ ρ' (fun n hn => h n (by simp [freeInForm, hn])),
      evalCongr b ρ ρ' (fun n hn => h n (by simp [freeInForm, hn]))]
  | .bot, _, _, _ => Iff.rfl
  | .imp φ ψ, ρ, ρ', h => by
    simp only [Sat]
    rw [satCongr φ ρ ρ' (fun n hn => h n (by simp [freeInForm, hn])),
      satCongr ψ ρ ρ' (fun n hn => h n (by simp [freeInForm, hn]))]
  | .all y φ, ρ, ρ', h => by
    simp only [Sat]
    refine forall_congr' fun v => satCongr φ _ _ fun n hn => ?_
    by_cases hny : n = y
    · simp [hny]
    · have := h n (by simp [freeInForm, hn, Ne.symm hny])
      simp [hny, this]

theorem substTermId (x : Nat) (u : ATerm) : ∀ t, freeInTerm x t = false → substTerm x u t = t
  | .var n, h => by simp [freeInTerm] at h; simp [substTerm, h]
  | .zero, _ => rfl
  | .succ t, h => by simp [substTerm, substTermId x u t h]
  | .add a b, h => by
    simp [freeInTerm] at h; simp [substTerm, substTermId x u a h.1, substTermId x u b h.2]
  | .mul a b, h => by
    simp [freeInTerm] at h; simp [substTerm, substTermId x u a h.1, substTermId x u b h.2]

theorem substId (x : Nat) (u : ATerm) : ∀ φ, freeInForm x φ = false → substForm x u φ = φ
  | .eq a b, h => by
    simp [freeInForm] at h; simp [substForm, substTermId x u a h.1, substTermId x u b h.2]
  | .bot, _ => rfl
  | .imp φ ψ, h => by
    simp [freeInForm] at h; simp [substForm, substId x u φ h.1, substId x u ψ h.2]
  | .all y φ, h => by
    by_cases hy : y = x
    · simp [substForm, hy]
    · simp [freeInForm, hy] at h
      simp [substForm, hy, substId x u φ h]

theorem substLemma (x : Nat) (u : ATerm) : ∀ (φ : AForm) (ρ : Nat → Nat), freeFor x u φ = true →
    (Sat ρ (substForm x u φ) ↔ Sat (fun n => if n == x then evalTerm ρ u else ρ n) φ)
  | .eq a b, ρ, _ => by simp only [substForm, Sat, evalSubst]
  | .bot, _, _ => Iff.rfl
  | .imp φ ψ, ρ, h => by
    simp [freeFor] at h
    simp only [substForm, Sat]
    rw [substLemma x u φ ρ h.1, substLemma x u ψ ρ h.2]
  | .all y φ, ρ, h => by
    by_cases hy : y = x
    · subst hy
      rw [show substForm y u (.all y φ) = .all y φ by simp [substForm]]
      apply satCongr; intro n hn
      have : n ≠ y := by
        intro e; subst e; simp [freeInForm] at hn
      simp [this]
    · rw [show substForm x u (.all y φ) = .all y (substForm x u φ) by simp [substForm, hy]]
      simp [freeFor, hy] at h
      rcases h with h | ⟨h1, h2⟩
      · rw [substId x u φ h]
        apply satCongr; intro n hn
        have hn' : freeInForm n φ = true := by
          simp [freeInForm] at hn; exact hn.2
        have : n ≠ x := by
          rintro rfl; rw [h] at hn'; exact absurd hn' (by simp)
        simp [this]
      · simp only [Sat]
        refine forall_congr' fun v => ?_
        rw [substLemma x u φ _ h2]
        have he : evalTerm (fun n => if n == y then v else ρ n) u = evalTerm ρ u :=
          evalCongr u _ _ (fun n hn => by
            have : n ≠ y := by
              rintro rfl; rw [h1] at hn; simp at hn
            simp [this])
        rw [he]
        apply iff_of_eq; congr 1; funext n
        by_cases hnx : n = x
        · simp [hnx, Ne.symm hy]
        · simp [hnx]

theorem logicSound {φ : AForm} (h : LogicAxiom φ) (ρ : Nat → Nat) : Sat ρ φ := by
  cases h with
  | propK φ ψ => exact fun a _ => a
  | propS φ ψ χ => exact fun f g a => f a (g a)
  | propDNE φ => exact fun h => Classical.byContradiction h
  | allInst x u φ hf => exact fun h => (substLemma x u φ ρ hf).2 (h _)
  | allDist x φ ψ => exact fun h1 h2 v => h1 v (h2 v)
  | allVac x φ hfree =>
    exact fun h v => (satCongr φ _ _ (fun n hn => by
      have : n ≠ x := by
        rintro rfl; rw [hfree] at hn; simp at hn
      simp [this])).2 h
  | eqRefl t => exact rfl
  | eqSymm a b => exact fun h => h.symm
  | eqTrans a b c => exact fun h1 h2 => h1.trans h2
  | eqSucc a b => exact fun h => by show _ + 1 = _ + 1; rw [h]
  | eqAdd a b c d => exact fun h1 h2 => by show _ + _ = _ + _; rw [h1, h2]
  | eqMul a b c d => exact fun h1 h2 => by show _ * _ = _ * _; rw [h1, h2]

theorem sound {T : AForm → Prop} (hT : ∀ φ, T φ → ∀ ρ, Sat ρ φ) {φ : AForm}
    (h : Provable T φ) : ∀ ρ, Sat ρ φ := by
  induction h with
  | ax h => exact hT _ h
  | logic h => exact logicSound h
  | mp _ _ ih1 ih2 => exact fun ρ => ih1 ρ (ih2 ρ)
  | gen _ ih => exact fun ρ v => ih _

theorem qSound {φ : AForm} (h : isQAx φ) (ρ : Nat → Nat) : Sat ρ φ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Sat, evalTerm, AForm.neg]
  · simp [Sat, evalTerm]
  · simp only [Sat, evalTerm, AForm.neg, AForm.ex]
    intro v hv hall
    simp at hv hall
    exact hall (v - 1) (by omega)
  · simp [Sat, evalTerm]
  · simp [Sat, evalTerm, Nat.add_assoc]
  · simp [Sat, evalTerm]
  · simp [Sat, evalTerm, Nat.mul_succ]

theorem freeForZero (x : Nat) : ∀ ψ, freeFor x .zero ψ = true
  | .eq _ _ => rfl
  | .bot => rfl
  | .imp a b => by simp [freeFor, freeForZero x a, freeForZero x b]
  | .all y φ => by simp [freeFor, freeInTerm, freeForZero x φ]

theorem indSound {x : Nat} {ψ : AForm} (hf : freeFor x (.succ (.var x)) ψ = true)
    (ρ : Nat → Nat) : Sat ρ (indAx x ψ) := by
  intro h0 hs v
  have h0' := (substLemma x .zero ψ ρ (freeForZero x ψ)).1 h0
  induction v with
  | zero => exact h0'
  | succ k ih =>
    have := (substLemma x (.succ (.var x)) ψ _ hf).1 (hs k ih)
    refine (satCongr ψ _ _ ?_).1 this
    intro n _
    by_cases h : n = x <;> simp [h, evalTerm]

theorem paSound {φ : AForm} (h : isPAAx φ) (ρ : Nat → Nat) : Sat ρ φ := by
  rcases h with h | ⟨x, ψ, hf, rfl⟩
  · exact qSound h ρ
  · exact indSound hf ρ

theorem consPA : Consistent isPAAx := fun h => sound (fun _ h => paSound h) h (fun _ => 0)

theorem fragMono {n m : Nat} (h : n ≤ m) : ∀ φ, isPAFragAx n φ → isPAFragAx m φ := by
  rintro φ (h1 | ⟨x, ψ, hd, hf, rfl⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨x, ψ, le_trans hd h, hf, rfl⟩

theorem fragPA (n : Nat) : ∀ φ, isPAFragAx n φ → isPAAx φ := by
  rintro φ (h1 | ⟨x, ψ, _, hf, rfl⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨x, ψ, hf, rfl⟩

theorem compact (φ : AForm) : Provable isPAAx φ ↔ ∃ n, Provable (isPAFragAx n) φ := by
  constructor
  · intro h
    induction h with
    | ax h =>
      rcases h with h | ⟨x, ψ, hf, rfl⟩
      · exact ⟨0, .ax (Or.inl h)⟩
      · exact ⟨formDepth ψ, .ax (Or.inr ⟨x, ψ, le_rfl, hf, rfl⟩)⟩
    | logic h => exact ⟨0, .logic h⟩
    | mp _ _ i1 i2 =>
      obtain ⟨n1, h1⟩ := i1
      obtain ⟨n2, h2⟩ := i2
      exact ⟨max n1 n2, .mp (provMono (fragMono (le_max_left _ _)) h1)
        (provMono (fragMono (le_max_right _ _)) h2)⟩
    | gen _ i =>
      obtain ⟨n, h⟩ := i
      exact ⟨n, .gen h⟩
  · rintro ⟨n, h⟩
    exact provMono (fragPA n) h

theorem gSound {α : OrdEps0} {Γ : List AForm} (h : GentzenDeriv α Γ) : SeqValid Γ := by
  induction h with
  | init h => exact h
  | weaken _ hsub _ ih =>
    intro ρ
    obtain ⟨φ, hm, hs⟩ := ih ρ
    exact ⟨φ, hsub φ hm, hs⟩
  | cut _ _ _ _ ih1 ih2 =>
    intro ρ
    obtain ⟨ψ, hm, hs⟩ := ih1 ρ
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨χ, hm2, hs2⟩ := ih2 ρ
      rcases List.mem_cons.1 hm2 with rfl | hm2
      · exact (hs2 hs).elim
      · exact ⟨χ, hm2, hs2⟩
    · exact ⟨ψ, hm, hs⟩

/-! ### Ordinals -/

noncomputable def ev : CNF → Ordinal.{0}
  | .zero => 0
  | .cons a b => Ordinal.omega0 ^ ev a + ev b

def csize : CNF → Nat
  | .zero => 0
  | .cons a b => csize a + csize b + 1

theorem trich : ∀ x y : CNF, cnfLt x y ∨ x = y ∨ cnfLt y x
  | .zero, .zero => Or.inr (Or.inl rfl)
  | .zero, .cons _ _ => Or.inl (by simp [cnfLt])
  | .cons _ _, .zero => Or.inr (Or.inr (by simp [cnfLt]))
  | .cons a1 b1, .cons a2 b2 => by
    rcases trich a1 a2 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases trich b1 b2 with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem normHead {a b : CNF} (h : cnfNorm (.cons a b)) : cnfNorm a := by
  cases b with
  | zero => simpa [cnfNorm] using h
  | cons c d => simp only [cnfNorm] at h; exact h.1

theorem normTail {a b : CNF} (h : cnfNorm (.cons a b)) : cnfNorm b := by
  cases b with
  | zero => simp [cnfNorm]
  | cons c d => simp only [cnfNorm] at h; exact h.2.1

theorem key (n : Nat) :
    (∀ x y, csize x + csize y ≤ n → cnfNorm x → cnfNorm y → cnfLt x y → ev x < ev y) ∧
    (∀ a b, csize a + csize b ≤ n → cnfNorm (.cons a b) →
      ev (.cons a b) < Ordinal.omega0 ^ Order.succ (ev a)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  constructor
  · intro x y hs hx hy hlt
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd hlt (by simp [cnfLt])
      | cons a b =>
        simp only [ev]
        exact lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) (le_self_add)
    | cons a1 b1 =>
      cases y with
      | zero => exact absurd hlt (by simp [cnfLt])
      | cons a2 b2 =>
        simp only [csize] at hs
        rcases hlt with h | ⟨rfl, h⟩
        · have e1 := (ih (csize a1 + csize a2) (by omega)).1 a1 a2 le_rfl (normHead hx)
            (normHead hy) h
          have e2 := (ih (csize a1 + csize b1) (by omega)).2 a1 b1 le_rfl hx
          calc ev (.cons a1 b1) < Ordinal.omega0 ^ Order.succ (ev a1) := e2
            _ ≤ Ordinal.omega0 ^ ev a2 :=
              Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt e1)
            _ ≤ Ordinal.omega0 ^ ev a2 + ev b2 := le_self_add
        · have := (ih (csize b1 + csize b2) (by omega)).1 b1 b2 le_rfl (normTail hx)
            (normTail hy) h
          simp only [ev]
          exact (add_lt_add_iff_left _).2 this
  · intro a b hs h
    cases b with
    | zero =>
      simp only [ev, add_zero]
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ _)
    | cons c d =>
      simp only [csize] at hs
      have hcd : cnfNorm (.cons c d) := normTail h
      have ha : cnfNorm a := normHead h
      have hnot : ¬ cnfLt a c := by simp only [cnfNorm] at h; exact h.2.2
      have hc : cnfNorm c := normHead hcd
      have e1 := (ih (csize c + csize d) (by omega)).2 c d le_rfl hcd
      have hle : ev c ≤ ev a := by
        rcases trich c a with h' | h' | h'
        · exact le_of_lt ((ih (csize c + csize a) (by omega)).1 c a le_rfl hc ha h')
        · rw [h']
        · exact absurd h' hnot
      have h2 : ev (.cons c d) < Ordinal.omega0 ^ Order.succ (ev a) :=
        lt_of_lt_of_le e1 (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_succ hle))
      show Ordinal.omega0 ^ ev a + ev (.cons c d) < _
      exact Ordinal.isPrincipal_add_omega0_opow _
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ _)) h2

theorem evMono (α β : OrdEps0) (h : ordLt α β) : ev α.val < ev β.val :=
  (key _).1 _ _ le_rfl α.2 β.2 h

theorem towerLt : ∀ n, ordLt (ordTower n) (ordTower (n + 1))
  | 0 => by simp [ordLt, ordTower, ordZero, ordOmegaPow, cnfLt]
  | n + 1 => by
    show cnfLt (.cons (ordTower n).val .zero) (.cons (ordTower (n + 1)).val .zero)
    exact Or.inl (towerLt n)

end OMA.P_mo_463310

open OMA.P_mo_463310 in
theorem OMA.solution : type_of% @OMA.S_mo_463310.main := by
  have hv : SeqValid [.eq .zero .zero] := fun _ => ⟨_, List.mem_singleton_self _, rfl⟩
  refine ⟨⟨fun T => interpOfD (idHenkin T T (fun _ h => h)), interpTrans, interpCons⟩,
    ⟨fun α h => lt_irrefl _ (evMono α α h), ?_, towerLt, ?_⟩,
    ⟨fun _ _ h => gSound h, fun α h => ?_, compact, fun n h => consPA (provMono (fragPA n) h),
      consPA⟩,
    part4,
    ⟨fun U h => interpOfD (idHenkin U isPAAx h), fun U ⟨D⟩ => interpOfD D,
      ⟨idHenkin _ _ (fun _ h => h)⟩, interpOfD (idHenkin _ _ (fun _ h => Or.inl h)),
      ⟨_, .init hv, hv⟩⟩⟩
  · intro α β γ h1 h2
    rcases trich α.val γ.val with h | h | h
    · exact h
    · exact absurd (lt_trans (evMono α β h1) (evMono β γ h2)) (by rw [h]; exact lt_irrefl _)
    · exact absurd (lt_trans (evMono α β h1) (evMono β γ h2))
        (not_lt_of_gt (evMono γ α h))
  · exact Subrelation.wf (fun {a b} h => evMono a b h)
      (InvImage.wf (fun α : OrdEps0 => ev α.val) wellFounded_lt)
  · obtain ⟨φ, hm, _⟩ := gSound h (fun _ => 0)
    simp at hm
