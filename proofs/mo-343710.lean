import OMAStatements.S_mo_343710
import Mathlib.RingTheory.Nakayama

open OMA.S_mo_343710

namespace OMA.P_mo_343710

theorem part1 : ∀ (D₀ F₀ D₁ F₁ D₂ F₂ : Type)
      (dW₁ : ChainW D₁ F₁ → ChainW D₀ F₀) (dW₂ : ChainW D₂ F₂ → ChainW D₁ F₁)
      (dB₁ : ChainB D₁ F₁ → ChainB D₀ F₀) (dB₂ : ChainB D₂ F₂ → ChainB D₁ F₁)
      (dR₁ : (F₁ → Bool) → (F₀ → Bool)) (dR₂ : (F₂ → Bool) → (F₁ → Bool)),
      (∀ u v, dW₁ (addW u v) = addW (dW₁ u) (dW₁ v)) →
      (∀ u v, dW₂ (addW u v) = addW (dW₂ u) (dW₂ v)) →
      (∀ w, dW₁ (dW₂ w) = zeroW) →
      (∀ b, dW₁ (smithTransfer b) = smithTransfer (dB₁ b)) →
      (∀ b, dW₂ (smithTransfer b) = smithTransfer (dB₂ b)) →
      (∀ w, smithProj (dW₁ w) = dR₁ (smithProj w)) →
      (∀ w, smithProj (dW₂ w) = dR₂ (smithProj w)) →
      (∀ b, dB₁ b = zeroB → ∃ b', dB₂ b' = b) →
      (∀ r, dR₁ r = f2Zero → ∃ r', dR₂ r' = r) →
      ∀ w, dW₁ w = zeroW → ∃ w', dW₂ w' = w := by
  intro D₀ F₀ D₁ F₁ D₂ F₂ dW₁ dW₂ dB₁ dB₂ dR₁ dR₂ hW1 hW2 hWW hT1 hT2 hP1 hP2 hB hR w hw
  obtain ⟨a, x, y⟩ := w
  have hr : dR₁ (smithProj (a, x, y)) = f2Zero := by
    rw [← hP1, hw]; funext i; simp [smithProj, zeroW, f2Add, f2Zero]
  obtain ⟨r', hr'⟩ := hR _ hr
  set w₂ : ChainW D₂ F₂ := (f2Zero, r', f2Zero) with hw₂
  have hpw₂ : smithProj w₂ = r' := by funext i; simp [w₂, smithProj, f2Add, f2Zero]
  rcases hv : dW₂ w₂ with ⟨va, vx, vy⟩
  have hpv : smithProj (va, vx, vy) = smithProj (a, x, y) := by
    rw [← hv, hP2, hpw₂, hr']
  have hpt : ∀ i, xor (vx i) (vy i) = xor (x i) (y i) := fun i => congrFun hpv i
  set b : ChainB D₁ F₁ := (f2Add a va, f2Add x vx) with hb
  have hsb : smithTransfer b = addW (a, x, y) (va, vx, vy) := by
    simp only [smithTransfer, addW, b]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i; have := hpt i; simp only [f2Add] at *
    cases h1 : x i <;> cases h2 : y i <;> cases h3 : vx i <;> cases h4 : vy i <;> simp_all
  have hdb : dB₁ b = zeroB := by
    have h := hT1 b
    rw [hsb, hW1, hw, ← hv, hWW] at h
    have e1 := congrArg (fun t => t.1) h
    have e2 := congrArg (fun t => t.2.1) h
    simp only [smithTransfer, zeroW] at e1 e2
    exact Prod.ext e1.symm e2.symm
  obtain ⟨b', hb'⟩ := hB b hdb
  refine ⟨addW (smithTransfer b') w₂, ?_⟩
  rw [hW2, hT2, hb', hsb, hv]
  simp only [addW]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> simp [f2Add, Bool.xor_assoc]

theorem part2 : ∀ (I₀ I₁ I₂ : Type)
      (d₁ : (I₁ → Int) → (I₀ → Int)) (d₂ : (I₂ → Int) → (I₁ → Int))
      (d₁_f2 : (I₁ → Bool) → (I₀ → Bool)) (d₂_f2 : (I₂ → Bool) → (I₁ → Bool)),
      (∀ u v, d₁ (addIntChain u v) = addIntChain (d₁ u) (d₁ v)) →
      (∀ u, d₁ (negIntChain u) = negIntChain (d₁ u)) →
      (∀ w, d₁ (d₂ w) = zeroIntChain) →
      (∀ z, mod2Chain (d₁ z) = d₁_f2 (mod2Chain z)) →
      (∀ w, mod2Chain (d₂ w) = d₂_f2 (mod2Chain w)) →
      (∀ y, d₁_f2 y = f2Zero → ∃ y', d₂_f2 y' = y) →
      ∀ z, d₁ z = zeroIntChain →
        ∃ (w : I₂ → Int) (z' : I₁ → Int),
          d₁ z' = zeroIntChain ∧ ∀ i, z i = d₂ w i + 2 * z' i := by
  intro I₀ I₁ I₂ d₁ d₂ d₁f d₂f hadd hneg hdd hm1 hm2 hex z hz
  have h0 : d₁f (mod2Chain z) = f2Zero := by
    rw [← hm1, hz]; funext i; simp [mod2Chain, zeroIntChain, f2Zero]
  obtain ⟨y', hy'⟩ := hex _ h0
  let w : I₂ → Int := fun j => if y' j then 1 else 0
  have hw : mod2Chain w = y' := by
    funext j; simp only [mod2Chain, w]; by_cases h : y' j <;> simp [h]
  have hpar : mod2Chain (d₂ w) = mod2Chain z := by rw [hm2, hw, hy']
  have hev : ∀ i, 2 ∣ z i - d₂ w i := by
    intro i
    have := congrFun hpar i
    simp only [mod2Chain] at this
    have h1 := Int.emod_two_eq_zero_or_one (z i)
    have h2 := Int.emod_two_eq_zero_or_one (d₂ w i)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all <;> omega
  let z' : I₁ → Int := fun i => (z i - d₂ w i) / 2
  have hz2 : addIntChain z' z' = addIntChain z (negIntChain (d₂ w)) := by
    funext i; simp only [addIntChain, negIntChain, z']
    have := Int.ediv_mul_cancel (hev i); omega
  have hd2 : addIntChain (d₁ z') (d₁ z') = zeroIntChain := by
    rw [← hadd, hz2, hadd, hneg, hdd, hz]
    funext i; simp [addIntChain, negIntChain, zeroIntChain]
  refine ⟨w, z', ?_, ?_⟩
  · funext i; have := congrFun hd2 i
    simp only [addIntChain, zeroIntChain] at this ⊢; omega
  · intro i; simp only [z']; have := Int.ediv_mul_cancel (hev i); omega

theorem part3 : ∀ (I : Type) (B : (I → Int) → Prop) (m : Nat) (g : Nat → (I → Int))
      (c : Nat → Nat → Int),
      B zeroIntChain →
      (∀ u v, B u → B v → B (addIntChain u v)) →
      (∀ u, B u → B (negIntChain u)) →
      (∀ i, i < m →
        B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) →
      ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i)) := by
  intro I B m g c h0 hadd hneg hg
  let S0 : AddSubgroup (I → Int) :=
    { carrier := {u | B u}
      add_mem' := fun {u v} hu hv => hadd u v hu hv
      zero_mem' := h0
      neg_mem' := fun {u} hu => hneg u hu }
  let S : Submodule ℤ (I → Int) := S0.toIntSubmodule
  have memS : ∀ u, u ∈ S ↔ B u := fun u => Iff.rfl
  let P : Submodule ℤ (I → Int) := Submodule.span ℤ (Set.range (fun i : Fin m => g i))
  have hPfg : P.FG := Submodule.fg_span (Set.finite_range _)
  have hgP : ∀ i, i < m → g i ∈ P := fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hLP : ∀ (d : Nat → Int) (k : Nat), k ≤ m → intLinComb d g k ∈ P := by
    intro d k
    induction k with
    | zero => intro _; exact P.zero_mem
    | succ k ih =>
      intro hk
      have e : intLinComb d g (k + 1) = intLinComb d g k + d k • g k := by
        funext i; simp [intLinComb, addIntChain, smulIntChain]
      rw [e]
      exact P.add_mem (ih (by omega)) (P.smul_mem _ (hgP k (by omega)))
  let J : Ideal ℤ := Ideal.span {2}
  have hle : P ≤ S ⊔ J • P := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hL := hLP (c i) m le_rfl
    have e : g i = addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m)))
        + (2 : ℤ) • intLinComb (c i) g m := by
      funext x; simp [addIntChain, negIntChain, smulIntChain]
    show g i ∈ S ⊔ J • P
    rw [e]
    refine Submodule.add_mem_sup ((memS _).2 (hg i hi)) ?_
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) hL
  obtain ⟨r, hr1, hrP⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hPfg le_rfl hle
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 hr1
    omega
  · intro i hi
    have := hrP (Submodule.smul_mem_pointwise_smul (g i) r P (hgP i hi))
    have e : smulIntChain r (g i) = r • g i := by
      funext x; simp [smulIntChain]
    rw [e]; exact (memS _).1 this

end OMA.P_mo_343710

theorem OMA.solution : type_of% @OMA.S_mo_343710.main :=
  ⟨OMA.P_mo_343710.part1, OMA.P_mo_343710.part2, OMA.P_mo_343710.part3⟩
