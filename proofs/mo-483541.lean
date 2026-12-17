import OMAStatements.S_mo_483541

namespace OMA.P_mo_483541

open OMA.S_mo_483541

private lemma oldPoint_injective {r : ℕ} : Function.Injective (@oldPoint r) := by
  intro a b h
  have hz : (oldPoint a).2 = (oldPoint b).2 := congrArg Prod.snd h
  exact Prod.ext (Fin.castSucc_injective r (congrArg Prod.fst h)) hz

private lemma oldPoint_ne_last {r : ℕ} (p : NormalPoint r) (z : Option ℂ) :
    oldPoint p ≠ (Fin.last r, z) := by
  intro h
  exact Fin.castSucc_ne_last p.1 (congrArg Prod.fst h)

private lemma last_ne_oldPoint {r : ℕ} (p : NormalPoint r) (z : Option ℂ) :
    (Fin.last r, z) ≠ oldPoint p :=
  Ne.symm (oldPoint_ne_last p z)

private lemma insertBridge_injective {r : ℕ} {N : Type}
    {C : Gluing r (Option N)} (hC : Function.Injective C) :
    Function.Injective (insertBridge C) := by
  intro a b h
  rcases a with ⟨(_ | (_ | i)), (_ | _)⟩ <;>
    rcases b with ⟨(_ | (_ | j)), (_ | _)⟩ <;>
    first
    | rfl
    | simp [insertBridge, oldPoint_injective.eq_iff, hC.eq_iff,
        oldPoint_ne_last, last_ne_oldPoint] at h ⊢ <;> exact h

private lemma bridgeMark_smooth {r : ℕ} {N : Type} (C : Gluing r (Option N)) :
    IsSmooth (insertBridge C) (bridgeMark r) := by
  rintro ⟨(_ | (_ | i)), (_ | _)⟩ <;>
    simp [insertBridge, bridgeMark, oldPoint_ne_last]

private noncomputable def oneComponent (m : ℕ) : Gluing 1 (Option (Fin m)) :=
  fun a => (0, some ((Fintype.equivFin (Option (Fin m) × Bool) a).val : ℂ))

private lemma oneComponent_injective (m : ℕ) : Function.Injective (oneComponent m) := by
  intro a b h
  apply (Fintype.equivFin (Option (Fin m) × Bool)).injective
  apply Fin.ext
  have hz := Option.some.inj (congrArg Prod.snd h)
  exact_mod_cast hz

private lemma oneComponent_semistable (m : ℕ) : Semistable (oneComponent m) := by
  refine ⟨by decide, oneComponent_injective m, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim j i]
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨(none, false), (none, true), by simp, rfl, rfl⟩

private lemma twoComponents_semistable (m : ℕ) :
    Semistable (insertBridge (oneComponent m)) := by
  refine ⟨by decide, insertBridge_injective (oneComponent_injective m), ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨none, false, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨none, true, rfl, rfl⟩
    · exact Relation.ReflTransGen.refl
  · intro i
    fin_cases i
    · exact ⟨(some none, false), (none, false), by simp, rfl, rfl⟩
    · exact ⟨(some none, true), (none, true), by simp, rfl, rfl⟩

lemma positiveGenusCounterexample : type_of% @OMA.S_mo_483541.main := by
  intro g hg
  cases g with
  | zero => omega
  | succ m =>
    refine ⟨1, m, oneComponent m, insertBridge (oneComponent m), oneComponent_semistable m,
      twoComponents_semistable m, ?_, ?_, ?_, rfl, bridgeMark_smooth (oneComponent m)⟩
    · simp [genus]
    · simp [genus]
      ring
    · rintro ⟨e⟩
      simpa using Fintype.card_congr e

end OMA.P_mo_483541

theorem OMA.solution : type_of% @OMA.S_mo_483541.main :=
  OMA.P_mo_483541.positiveGenusCounterexample
