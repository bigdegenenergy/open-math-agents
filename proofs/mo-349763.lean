import OMAStatements.S_mo_349763
import Mathlib

open OMA.S_mo_349763
open scoped BigOperators

namespace OMA.P_mo_349763

lemma fold_sum {A R : Type} [AddMonoid R] (g : A → R) (l : List A) (a : R) :
    l.foldl (fun b i => b + g i) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [List.foldl_cons, ih, add_assoc]

end OMA.P_mo_349763

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_349763.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ M r f hf
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨i, hi⟩
      exact ⟨⟨i.castAdd r, by simpa only [Fin.addCases_left] using hi⟩,
        ⟨i.castAdd r, by simpa only [Fin.addCases_left] using hi⟩⟩
    · rintro x y ⟨u, hu⟩
      constructor
      · refine ⟨u, Fin.addCases ?_ ?_⟩
        · intro i
          simpa only [Fin.addCases_left] using hu i
        · intro j
          simp only [Fin.addCases_right]
          rw [show x = (fun i => (u : K) * y i) from funext hu, hf]
      · refine ⟨u, Fin.addCases ?_ ?_⟩
        · intro i
          simpa only [Fin.addCases_left] using hu i
        · intro j
          simp only [Fin.addCases_right, mul_zero]
    · rintro x y ⟨u, hu⟩
      exact ⟨u, fun i => by simpa only [Fin.addCases_left] using hu (i.castAdd r)⟩
    · rintro x y ⟨u, hu⟩
      exact ⟨u, fun i => by simpa only [Fin.addCases_left] using hu (i.castAdd r)⟩
    · intro x y
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨u, fun i => ?_⟩, fun j => ?_⟩
        · simpa only [Fin.addCases_left] using hu (i.castAdd r)
        · simpa only [Fin.addCases_right, mul_zero] using hu (j.natAdd (M + 1))
      · rintro ⟨⟨u, hu⟩, hz⟩
        refine ⟨u, Fin.addCases ?_ ?_⟩
        · intro i
          simpa only [Fin.addCases_left] using hu i
        · intro j
          simp only [Fin.addCases_right, mul_zero, hz]
  · intro R _ J r f hgen F
    let G := Set.range (fun a : R => (a, a)) ∪ Set.range (fun j : Fin r => (f j, (0 : R)))
    let C := Subring.closure G
    have hdiag (a : R) : (a, a) ∈ C := Subring.subset_closure (Or.inl ⟨a, rfl⟩)
    have hpiece (j : Fin r) : (f j, 0) ∈ C := Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    have hmem (a b : R) : (a, b) ∈ F ↔ a - b ∈ J := Ideal.Quotient.eq
    refine ⟨?_, ?_, ?_⟩
    · change F = C
      apply le_antisymm
      · rintro ⟨a, b⟩ hab
        obtain ⟨c, hc⟩ := (hgen (a - b)).mp ((hmem a b).mp hab)
        have hterm (j : Fin r) : (c j * f j, 0) ∈ C := by
          simpa using C.mul_mem (hdiag (c j)) (hpiece j)
        have hfold (l : List (Fin r)) (s : R) (hs : (s, 0) ∈ C) :
            (l.foldl (fun acc j => acc + c j * f j) s, 0) ∈ C := by
          induction l generalizing s with
          | nil => exact hs
          | cons j l ih =>
            apply ih
            simpa using C.add_mem hs (hterm j)
        have hd : (a - b, 0) ∈ C := by
          rw [← hc]
          exact hfold _ 0 C.zero_mem
        simpa using C.add_mem hd (hdiag b)
      · apply Subring.closure_le.mpr
        rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
        · rfl
        · apply (hmem _ _).mpr
          rw [sub_zero]
          classical
          apply (hgen (f j)).mpr
          refine ⟨fun k => if k = j then 1 else 0, ?_⟩
          rw [OMA.P_mo_349763.fold_sum, zero_add,
            ← List.sum_toFinset _ (List.nodup_finRange r), List.toFinset_finRange]
          simp [ite_mul]
    · intro T _ α β h
      let γ : T →+* F := (α.prod β).codRestrict F fun t =>
        DFunLike.congr_fun h t
      refine ⟨γ, fun _ => ⟨rfl, rfl⟩, ?_⟩
      intro γ' hγ'
      apply RingHom.ext
      intro t
      apply Subtype.ext
      exact Prod.ext (hγ' t).1 (hγ' t).2
    · intro S _ I φ h
      refine ⟨fun p => ⟨(φ p.1.1, φ p.1.2), (hmem _ _).mpr ?_⟩, fun _ => rfl⟩
      rw [← map_sub]
      exact h _ (Ideal.Quotient.eq.mp p.2)
  · intro P _ deg L₁ L₂ d₁ d₂ hd₁ hd₂ h₁ h₂
    constructor
    · simp [map_sub, map_nsmul, h₁, h₂, mul_comm]
    · constructor
      · rintro ⟨a, b, ha, hb, h⟩
        have hdeg := congrArg deg h
        simp only [map_nsmul, h₁, h₂, Int.nsmul_eq_mul] at hdeg
        change (a : Int) * (d₁ : Int) = (b : Int) * (d₂ : Int) at hdeg
        have hd : a * d₁ = b * d₂ := by exact_mod_cast hdeg
        refine ⟨a, ha, ?_⟩
        rw [smul_sub, smul_smul, smul_smul, hd, Nat.mul_comm b d₂,
          Nat.mul_comm a d₂, ← smul_smul, ← smul_smul, h, sub_self]
      · rintro ⟨m, hm, h⟩
        refine ⟨m * d₂, m * d₁, Nat.mul_pos hm hd₂, Nat.mul_pos hm hd₁, ?_⟩
        rwa [smul_sub, smul_smul, smul_smul, sub_eq_zero] at h
