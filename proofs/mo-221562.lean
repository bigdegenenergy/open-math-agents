import OMAStatements.S_mo_221562

open OMA.S_mo_221562

namespace OMA.P_mo_221562

noncomputable def encode (k d : ℕ) (c : CoverPartition k d) (i : Fin k) :
    Equiv.Perm (Fin d) := by
  classical
  have hs : Function.Surjective (fun j : Fin d => c.val (i, j)) := by
    intro a
    obtain ⟨⟨j, b⟩, hy, ha⟩ := c.property.1 (i, a) a
    change i = j at hy
    subst j
    exact ⟨b, ha⟩
  exact Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

def decode (k d : ℕ) (p : Fin k → Equiv.Perm (Fin d)) : CoverPartition k d := by
  refine ⟨fun y => p y.1 y.2, ?_, ?_⟩
  · intro x a
    exact ⟨(x.1, (p x.1).symm a), rfl, (p x.1).apply_symm_apply a⟩
  · intro a
    let e : {y : Vertex k d // p y.1 y.2 = a} ≃ Fin k :=
      { toFun := fun y => y.val.1
        invFun := fun i => ⟨(i, (p i).symm a), (p i).apply_symm_apply a⟩
        left_inv := by
          rintro ⟨⟨i, j⟩, hj⟩
          apply Subtype.ext
          change (i, (p i).symm a) = (i, j)
          have h : (p i).symm a = j := by
            apply (p i).injective
            rw [(p i).apply_symm_apply]
            exact hj.symm
          rw [h]
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_fin k)

noncomputable def partitionEquiv (k d : ℕ) :
    CoverPartition k d ≃ (Fin k → Equiv.Perm (Fin d)) where
  toFun := encode k d
  invFun := decode k d
  left_inv := by
    intro c
    apply Subtype.ext
    funext y
    rfl
  right_inv := by
    intro p
    funext i
    apply Equiv.ext
    intro j
    rfl

end OMA.P_mo_221562

theorem OMA.solution : type_of% @OMA.S_mo_221562.main := by
  intro k d hd
  rw [Nat.card_congr (OMA.P_mo_221562.partitionEquiv k d), Nat.card_fun,
    Nat.card_perm, Nat.card_fin, Nat.card_fin]
