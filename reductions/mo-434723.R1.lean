import OMAStatements.S_mo_434723
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_434723_R1

open OMA.S_mo_434723

/-- Lindenbaum extension, with the classical truth table built into the extension. -/
def H1 : Prop :=
  ∀ Γ : Form → Prop, ¬ Derives Γ .bot →
    ∃ T : Form → Prop, (∀ p, Γ p → T p) ∧ ¬ T .bot ∧
      (∀ p q, T (.imp p q) ↔ (T p → T q)) ∧
      (∀ p, Provable p → T p)

/-- Failure of a box makes its successor requirements consistent with negating its argument. -/
def H2 : Prop :=
  ∀ T : Form → Prop, ¬ T .bot →
    (∀ p q, T (.imp p q) ↔ (T p → T q)) →
    (∀ p, Provable p → T p) → ∀ p,
    (¬ T (.box p) → ¬ Derives (fun q => T (.box q) ∨ q = neg p) .bot) ∧
    (¬ T (.cbox p) → ¬ Derives (fun q => T (.cbox q) ∨ q = neg p) .bot)

/-- The union of the two canonical accessibility relations is an equivalence. -/
def H3 : Prop :=
  let X := {T : Form → Prop // ¬ T .bot ∧
    (∀ p q, T (.imp p q) ↔ (T p → T q)) ∧ (∀ p, Provable p → T p)}
  Equivalence (fun x y : X =>
    (∀ p, x.val (.box p) → y.val p) ∨ (∀ p, x.val (.cbox p) → y.val p))

theorem selfImp (Γ : Form → Prop) (p : Form) : Derives Γ (.imp p p) :=
  .mp (.mp (.thm (Provable.axS p (.imp p p) p)) (.thm (Provable.axK p (.imp p p))))
    (.thm (Provable.axK p p))

private theorem deduce {Γ : Form → Prop} {p q : Form}
    (h : Derives (fun r => Γ r ∨ r = p) q) : Derives Γ (.imp p q) := by
  induction h with
  | @hyp r hr =>
    rcases hr with hr | he
    · exact .mp (.thm (Provable.axK r p)) (.hyp hr)
    · subst r
      exact selfImp Γ p
  | @thm r hr => exact .mp (.thm (Provable.axK r p)) (.thm hr)
  | @mp r s _ _ ihr ihs => exact .mp (.mp (.thm (Provable.axS p r s)) ihr) ihs

private theorem evalDia (M : KripkeModel) (w : M.W) (p : Form) :
    (eval M w (dia p) ↔ ∃ v, M.R w v ∧ eval M v p) ∧
    (eval M w (cdia p) ↔ ∃ v, ¬ M.R w v ∧ eval M v p) := by
  classical
  change (¬ (∀ v, M.R w v → ¬ eval M v p) ↔ _) ∧
    (¬ (∀ v, ¬ M.R w v → ¬ eval M v p) ↔ _)
  simp only [not_forall, not_not, exists_prop, iff_self, and_self]

private theorem evalA (M : KripkeModel) (w : M.W) (p : Form) :
    eval M w (univ p) ↔ ∀ v, eval M v p := by
  classical
  change (¬ ((∀ v, M.R w v → eval M v p) → ¬ (∀ v, ¬ M.R w v → eval M v p))) ↔ _
  simp only [Classical.not_imp, not_not]
  constructor
  · intro h v
    by_cases hv : M.R w v
    · exact h.1 v hv
    · exact h.2 v hv
  · intro h
    exact ⟨fun v _ => h v, fun v _ => h v⟩

private theorem evalE (M : KripkeModel) (w : M.W) (p : Form) :
    eval M w (exis p) ↔ ∃ v, eval M v p := by
  classical
  change (¬ eval M w (dia p) → eval M w (cdia p)) ↔ _
  rw [(evalDia M w p).1, (evalDia M w p).2]
  constructor
  · intro h
    by_cases hd : ∃ v, M.R w v ∧ eval M v p
    · obtain ⟨v, _, hv⟩ := hd
      exact ⟨v, hv⟩
    · obtain ⟨v, _, hv⟩ := h hd
      exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩ hn
    exact ⟨v, fun hr => hn ⟨v, hr, hv⟩, hv⟩

private theorem sound {p : Form} (h : Provable p) : Valid p := by
  classical
  induction h with
  | axK _ _ => intro M w hp _; exact hp
  | axS _ _ _ => intro M w h₁ h₂ h₃; exact h₁ h₃ (h₂ h₃)
  | axDNE _ => intro M w h; exact Classical.byContradiction h
  | axKBox _ _ => intro M w h₁ h₂ v hr; exact h₁ v hr (h₂ v hr)
  | axKCBox _ _ => intro M w h₁ h₂ v hr; exact h₁ v hr (h₂ v hr)
  | axUnivT p => intro M w h; exact (evalA M w p).1 h w
  | axUniv4 p =>
    intro M w h
    exact (evalA M w _).2 (fun v => (evalA M v p).2 ((evalA M w p).1 h))
  | axUnivB p =>
    intro M w h
    apply (evalA M w _).2
    intro v hn
    exact (evalA M v (neg p)).1 hn w h
  | mp _ _ ih₁ ih₂ => intro M w; exact ih₁ M w (ih₂ M w)
  | necBox _ ih => intro M w v _; exact ih M v
  | necCBox _ ih => intro M w v _; exact ih M v

private theorem soundFrom {Γ : Form → Prop} {p : Form} (h : Derives Γ p) :
    SemConseq Γ p := by
  intro M w hΓ
  induction h with
  | hyp h => exact hΓ _ h
  | thm h => exact sound h M w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

private theorem completeFrom (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (Γ : Form → Prop) (p : Form) (hs : SemConseq Γ p) : Derives Γ p := by
  classical
  by_contra hp
  have hc : ¬ Derives (fun q => Γ q ∨ q = neg p) .bot := fun h =>
    hp (.mp (.thm (Provable.axDNE p)) (deduce h))
  obtain ⟨T, hT, hb, hi, ht⟩ := h₁ _ hc
  let X := {U : Form → Prop // ¬ U .bot ∧
    (∀ q r, U (.imp q r) ↔ (U q → U r)) ∧ (∀ q, Provable q → U q)}
  let x₀ : X := ⟨T, hb, hi, ht⟩
  let A (x y : X) : Prop := ∀ q, x.val (.box q) → y.val q
  let B (x y : X) : Prop := ∀ q, x.val (.cbox q) → y.val q
  let U (x y : X) : Prop := A x y ∨ B x y
  have hU : Equivalence U := h₃
  let Y := {x : X // U x₀ x}
  have step {x : Y} {y : X} (h : U x.val y) : U x₀ y := hU.trans x.property h
  have total (x y : Y) : U x.val y.val := hU.trans (hU.symm x.property) y.property
  let M : KripkeModel := {
    W := Y × Bool
    R := fun x y => A x.1.val y.1.val ∧ (¬ B x.1.val y.1.val ∨ y.2 = true)
    V := fun x n => x.1.val.val (.var n) }
  have forthA (x y : M.W) (h : M.R x y) : A x.1.val y.1.val := h.1
  have forthB (x y : M.W) (h : ¬ M.R x y) : B x.1.val y.1.val := by
    by_contra hn
    rcases total x.1 y.1 with ha | hb'
    · exact h ⟨ha, Or.inl hn⟩
    · exact hn hb'
  have backA (x : M.W) (y : Y) (h : A x.1.val y.val) : M.R x (y, true) :=
    ⟨h, Or.inr rfl⟩
  have backB (x : M.W) (y : Y) (h : B x.1.val y.val) : ¬ M.R x (y, false) := by
    rintro ⟨_, hn | he⟩
    · exact hn h
    · cases he
  have truth (q : Form) (x : M.W) : eval M x q ↔ x.1.val.val q := by
    induction q generalizing x with
    | var n => rfl
    | bot => exact ⟨False.elim, x.1.val.property.1⟩
    | imp q r ihq ihr =>
      change (eval M x q → eval M x r) ↔ x.1.val.val (.imp q r)
      rw [ihq, ihr, x.1.val.property.2.1]
    | box q ih =>
      constructor
      · intro he
        by_contra hn
        let S := x.1.val.val
        have hh := x.1.val.property
        obtain ⟨D, hD, hbD, hiD, htD⟩ := h₁ _ ((h₂ S hh.1 hh.2.1 hh.2.2 q).1 hn)
        let y : X := ⟨D, hbD, hiD, htD⟩
        have ha : A x.1.val y := fun r hr => hD r (Or.inl hr)
        let z : Y := ⟨y, step (Or.inl ha)⟩
        exact hbD ((hiD q .bot).1 (hD _ (Or.inr rfl))
          ((ih (z, true)).1 (he (z, true) (backA x z ha))))
      · intro h y hr
        exact (ih y).2 (forthA x y hr q h)
    | cbox q ih =>
      constructor
      · intro he
        by_contra hn
        let S := x.1.val.val
        have hh := x.1.val.property
        obtain ⟨D, hD, hbD, hiD, htD⟩ := h₁ _ ((h₂ S hh.1 hh.2.1 hh.2.2 q).2 hn)
        let y : X := ⟨D, hbD, hiD, htD⟩
        have ha : B x.1.val y := fun r hr => hD r (Or.inl hr)
        let z : Y := ⟨y, step (Or.inr ha)⟩
        exact hbD ((hiD q .bot).1 (hD _ (Or.inr rfl))
          ((ih (z, false)).1 (he (z, false) (backB x z ha))))
      · intro h y hr
        exact (ih y).2 (forthB x y hr q h)
  let w : M.W := (⟨x₀, hU.refl x₀⟩, false)
  exact hb ((hi p .bot).1 (hT _ (Or.inr rfl))
    ((truth p w).1 (hs M w (fun q hq => (truth q w).2 (hT q (Or.inl hq))))))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_434723.main := by
  intro h₁ h₂ h₃
  refine ⟨evalDia, fun M w p => ⟨evalA M w p, evalE M w p⟩, ?_, ?_⟩
  · exact fun Γ p => ⟨soundFrom, completeFrom h₁ h₂ h₃ Γ p⟩
  · intro p
    refine ⟨sound, fun hv => ?_⟩
    have h := completeFrom h₁ h₂ h₃ (fun _ => False) p (fun M w _ => hv M w)
    clear hv
    induction h with
    | hyp hf => exact hf.elim
    | thm ht => exact ht
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end OMA.R_mo_434723_R1
