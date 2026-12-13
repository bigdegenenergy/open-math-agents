import OMAStatements.S_mo_398023

open OMA.S_mo_398023

namespace OMA.P_mo_398023

theorem quotientBijective {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Submodule R M) (hP : P = ⊥) : Function.Bijective P.mkQ := by
  refine ⟨?_, P.mkQ_surjective⟩
  intro x y h
  apply sub_eq_zero.mp
  have hm := (Submodule.Quotient.eq P).mp h
  rwa [hP, Submodule.mem_bot] at hm

end OMA.P_mo_398023

theorem OMA.solution : type_of% @OMA.S_mo_398023.main := by
  intro R _ E _ _ E_inf _ _ d hsub hinf H _ _ F htop hbot hanti gr
  have pageSub (p q : ℕ) (h : Subsingleton (E 2 p q)) (r : ℕ) (hr : 2 ≤ r) :
      Subsingleton (E r p q) := by
    exact Nat.le_induction h (fun k _ ih => hsub k p q ih) r hr
  have step (n p q : ℕ) (hpq : p + q = n) (hs : Subsingleton (E_inf p q)) :
      F n p = F n (p + 1) := by
    apply le_antisymm _ (hanti n p)
    intro x hx
    let P := (F n (p + 1)).comap (F n p).subtype
    have hz : P.mkQ ⟨x, hx⟩ = 0 := by
      apply (gr n p q hpq).injective
      exact hs.elim _ _
    exact (Submodule.Quotient.mk_eq_zero P).mp hz
  constructor
  · intro hcol
    constructor
    · intro r hr p q h
      ext x
      have hs := pageSub (p + r) (q + 1 - r) (hcol _ _ (by omega)) r hr
      exact hs.elim _ _
    · intro n
      have hf : F n 1 = ⊥ := by
        refine Nat.decreasingInduction' (P := fun p => F n p = ⊥)
          (fun p hp hp' ih => ?_) (Nat.succ_le_succ (Nat.zero_le n)) (hbot n)
        exact (step n p (n - p) (by omega) (hinf _ _ (hcol _ _ (by omega)))).trans ih
      refine ⟨hf, ?_⟩
      let a : H n → F n 0 := fun x => ⟨x, (htop n).symm ▸ Submodule.mem_top⟩
      have ha : Function.Bijective a := by
        refine ⟨fun _ _ h => congrArg Subtype.val h, ?_⟩
        intro x
        exact ⟨x.1, Subtype.ext rfl⟩
      let P := (F n 1).comap (F n 0).subtype
      have hp : P = ⊥ := by
        simp [P, hf]
      change Function.Bijective ((gr n 0 n (Nat.zero_add n)) ∘ P.mkQ ∘ a)
      exact (gr n 0 n (Nat.zero_add n)).bijective.comp
        ((OMA.P_mo_398023.quotientBijective P hp).comp ha)
  · intro hrow
    constructor
    · intro r hr p q h
      ext x
      have hs := pageSub p q (hrow _ _ (by omega)) r hr
      have hx : x = 0 := hs.elim _ _
      simp [hx]
    · intro n
      have hf (p : ℕ) (hp : p ≤ n) : F n p = ⊤ := by
        induction p with
        | zero => exact htop n
        | succ p ih =>
          exact (step n p (n - p) (by omega) (hinf _ _ (hrow _ _ (by omega)))).symm.trans
            (ih (by omega))
      refine ⟨hf n le_rfl, ?_⟩
      intro eLeft hedge
      let P := (F n (n + 1)).comap (F n n).subtype
      have hp : P = ⊥ := by
        simp [P, hbot n]
      let b : F n n → E_inf n 0 := (gr n n 0 (Nat.add_zero n)) ∘ P.mkQ
      have hb : Function.Bijective b := (gr n n 0 (Nat.add_zero n)).bijective.comp
        (OMA.P_mo_398023.quotientBijective P hp)
      have hc : Function.Bijective (eLeft ∘ b) := by
        refine ⟨?_, ?_⟩
        · intro x y h
          apply Subtype.ext
          exact (hedge x).symm.trans (h.trans (hedge y))
        · intro x
          let z : F n n := ⟨x, (hf n le_rfl).symm ▸ Submodule.mem_top⟩
          exact ⟨z, hedge z⟩
      have he := (Function.Bijective.of_comp_iff eLeft hb).mp hc
      refine ⟨he, ?_⟩
      intro ψ hψ
      ext x
      obtain ⟨y, rfl⟩ := he.surjective x
      exact congrArg eLeft (LinearMap.congr_fun hψ y)
