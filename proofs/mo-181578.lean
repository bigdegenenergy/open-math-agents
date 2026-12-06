import OMAStatements.S_mo_181578

open OMA.S_mo_181578

namespace OMA.P_mo_181578

def FUP {n : ℕ} (p : (Fin n → ℝ) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P : ι → List (IntAffineIneq n)),
    ∀ x, p x ↔ ∃ i, polyMem (P i) x

lemma fup_congr {n : ℕ} {p q : (Fin n → ℝ) → Prop} (h : ∀ x, p x ↔ q x) (hp : FUP p) :
    FUP q := by
  obtain ⟨ι, hι, P, hP⟩ := hp
  exact ⟨ι, hι, P, fun x => (h x).symm.trans (hP x)⟩

lemma fup_true {n : ℕ} : FUP (fun _ : Fin n → ℝ => True) :=
  ⟨Unit, inferInstance, fun _ => [], fun x => by simp [polyMem]⟩

lemma fup_false {n : ℕ} : FUP (fun _ : Fin n → ℝ => False) :=
  ⟨Empty, inferInstance, fun _ => [], fun x => by simp⟩

lemma fup_and {n : ℕ} {p q : (Fin n → ℝ) → Prop} (hp : FUP p) (hq : FUP q) :
    FUP (fun x => p x ∧ q x) := by
  obtain ⟨ι, hι, P, hP⟩ := hp
  obtain ⟨κ, hκ, Q, hQ⟩ := hq
  refine ⟨ι × κ, inferInstance, fun ij => P ij.1 ++ Q ij.2, fun x => ?_⟩
  show p x ∧ q x ↔ _
  rw [hP, hQ]
  simp only [polyMem, List.mem_append, or_imp, forall_and, Prod.exists]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

lemma fup_or {n : ℕ} {p q : (Fin n → ℝ) → Prop} (hp : FUP p) (hq : FUP q) :
    FUP (fun x => p x ∨ q x) := by
  obtain ⟨ι, hι, P, hP⟩ := hp
  obtain ⟨κ, hκ, Q, hQ⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim P Q, fun x => ?_⟩
  show p x ∨ q x ↔ _
  rw [hP, hQ]
  simp

lemma fup_forall_list {n : ℕ} {β : Type} (q : β → (Fin n → ℝ) → Prop) :
    ∀ l : List β, (∀ b ∈ l, FUP (q b)) → FUP (fun x => ∀ b ∈ l, q b x)
  | [], _ => fup_congr (fun x => by simp) fup_true
  | a :: l, h =>
      fup_congr (fun x => by simp)
        (fup_and (h a (by simp)) (fup_forall_list q l (fun b hb => h b (by simp [hb]))))

lemma fup_exists_list {n : ℕ} {β : Type} (q : β → (Fin n → ℝ) → Prop) :
    ∀ l : List β, (∀ b ∈ l, FUP (q b)) → FUP (fun x => ∃ b ∈ l, q b x)
  | [], _ => fup_congr (fun x => by simp) fup_false
  | a :: l, h =>
      fup_congr (fun x => by simp)
        (fup_or (h a (by simp)) (fup_exists_list q l (fun b hb => h b (by simp [hb]))))

lemma fup_forall_finset {n : ℕ} {β : Type} (q : β → (Fin n → ℝ) → Prop) (s : Finset β)
    (h : ∀ b ∈ s, FUP (q b)) : FUP (fun x => ∀ b ∈ s, q b x) :=
  fup_congr (fun x => by simp only [Finset.mem_toList])
    (fup_forall_list q s.toList (fun b hb => h b (Finset.mem_toList.mp hb)))

lemma fup_exists_finset {n : ℕ} {β : Type} (q : β → (Fin n → ℝ) → Prop) (s : Finset β)
    (h : ∀ b ∈ s, FUP (q b)) : FUP (fun x => ∃ b ∈ s, q b x) :=
  fup_congr (fun x => by simp only [Finset.mem_toList])
    (fup_exists_list q s.toList (fun b hb => h b (Finset.mem_toList.mp hb)))

lemma fup_half {n : ℕ} (k m : Mon n) : FUP (fun x => monEval k x ≤ monEval m x) := by
  refine ⟨Unit, inferInstance,
    fun _ => [(fun j => ((k.2 j : ℤ) - (m.2 j : ℤ)), m.1 - k.1)], fun x => ?_⟩
  simp only [polyMem, List.mem_singleton, forall_eq, exists_const, monEval]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

lemma fup_le {n : ℕ} (f g : TropPoly n) : FUP (fun x => tropEval f x ≤ tropEval g x) := by
  refine fup_congr (p := fun x => ∀ k ∈ f, ∃ m ∈ g, monEval k x ≤ monEval m x) ?_
    (fup_forall_finset _ f (fun k _ => fup_exists_finset _ g (fun m _ => fup_half k m)))
  intro x
  simp only [tropEval, Finset.sup_le_iff]
  refine forall₂_congr (fun k _ => ?_)
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe _)]
  simp only [WithBot.coe_le_coe]

lemma fup_semialg {n : ℕ} : ∀ s : TropSemialg n, FUP (fun x => x ∈ semialgSet s)
  | TropSemialg.basic eqs ineqs => by
      refine fup_congr (fun x => ?_)
        (fup_and (fup_forall_list (fun r x => tropEval r.1 x = tropEval r.2 x) eqs
            (fun r _ => fup_congr (fun x => le_antisymm_iff.symm)
              (fup_and (fup_le r.1 r.2) (fup_le r.2 r.1))))
          (fup_forall_list (fun r x => tropEval r.1 x ≤ tropEval r.2 x) ineqs
            (fun r _ => fup_le r.1 r.2)))
      simp [semialgSet]
  | TropSemialg.union s t => by
      refine fup_congr (fun x => ?_) (fup_or (fup_semialg s) (fup_semialg t))
      simp [semialgSet]

end OMA.P_mo_181578

theorem OMA.solution : type_of% @OMA.S_mo_181578.main := by
  intro n s
  obtain ⟨ι, hι, P, hP⟩ := OMA.P_mo_181578.fup_semialg s
  refine ⟨ι, hι, P, hP, fun f => ?_⟩
  have h0 : ∀ x, (0 : WithBot ℝ) < tropEval f x ↔ ∃ m ∈ f, 0 < monEval m x := by
    intro x
    simp only [tropEval, Finset.lt_sup_iff]
    refine exists_congr (fun m => and_congr_right (fun _ => ?_))
    rw [← WithBot.coe_zero, WithBot.coe_lt_coe]
  constructor
  · rintro h i ⟨x, hx, hm⟩
    obtain ⟨m, hm', hpos⟩ := (h0 x).1 (h x ((hP x).2 ⟨i, hx⟩))
    linarith [hm m hm']
  · intro h x hx
    obtain ⟨i, hi⟩ := (hP x).1 hx
    rw [h0]
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    exact h i ⟨x, hi, hc⟩
