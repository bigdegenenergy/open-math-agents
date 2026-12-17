import OMAStatements.S_mo_184333
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.OpenPos

open OMA.S_mo_184333
open MeasureTheory
open scoped SchwartzMap InnerProductSpace

namespace OMA.P_mo_184333

theorem L_injective : Function.Injective L := by
  intro f g h
  change f.toLp 2 volume = g.toLp 2 volume at h
  apply SchwartzMap.ext
  have hae : (f : Space → Spin) =ᵐ[volume] (g : Space → Spin) :=
    (f.coeFn_toLp 2 volume).symm.trans (h ▸ g.coeFn_toLp 2 volume)
  exact congrFun (Measure.eq_of_ae_eq hae f.continuous g.continuous)

theorem pairing_separates (f g : Pauli)
    (h : ∀ k : Pauli, ⟪L k, L f⟫_ℂ = ⟪L k, L g⟫_ℂ) : f = g := by
  apply L_injective
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, sub_eq_zero, ← map_sub]
  exact h (f - g)

theorem position_apply (i : Fin 3) (f : Pauli) (x : Space) :
    position i f x = coord i x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply (coord i).hasTemperateGrowth f x

theorem momentum_apply (j : Fin 3) (f : Pauli) (x : Space) :
    momentum j f x = -fderiv ℝ f x (Pi.single j (1 : ℝ)) := by
  change (-SchwartzMap.evalCLM ℂ Space Spin (Pi.single j (1 : ℝ))
    (SchwartzMap.fderivCLM ℂ Space Spin f)) x = _
  rw [SchwartzMap.neg_apply, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]

theorem pauli_commutator (i j : Fin 3) (f : Pauli) :
    position i (momentum j f) - momentum j (position i f) = if i = j then f else 0 := by
  have hpos : ⇑(position i f) = fun x => coord i x • f x :=
    funext (position_apply i f)
  have hcoord : coord i (Pi.single j (1 : ℝ)) = if i = j then (1 : ℂ) else 0 := by
    change Complex.ofReal ((Pi.single j (1 : ℝ) : Space) i) = _
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]
  apply SchwartzMap.ext
  intro x
  change position i (momentum j f) x - momentum j (position i f) x =
    (if i = j then f else 0) x
  rw [position_apply, momentum_apply, momentum_apply, hpos,
    fderiv_fun_smul (coord i).differentiableAt f.differentiableAt,
    (coord i).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, hcoord, smul_neg, sub_neg_eq_add, neg_add_cancel_left]
  split <;> simp_all

end OMA.P_mo_184333

open OMA.P_mo_184333

theorem OMA.solution : type_of% @OMA.S_mo_184333.main := by
  intro V _ _ C A Ω hΩ hvac hcar
  let T := createPlus C Ω
  change Function.Injective T ∧ _
  have hpair (f g : Pauli) : A (f, 0) (T g) = ⟪L f, L g⟫_ℂ • Ω := by
    change A (f, 0) (C (g, 0) Ω) = _
    simpa [hvac, pairing] using hcar (f, 0) (g, 0) Ω
  have hT : Function.Injective T := by
    intro f g h
    apply pairing_separates
    intro k
    apply smul_left_injective ℂ hΩ
    change ⟪L k, L f⟫_ℂ • Ω = ⟪L k, L g⟫_ℂ • Ω
    rw [← hpair, ← hpair, h]
  let e := LinearEquiv.ofInjective T hT
  have hsep (a b : LinearMap.range T)
      (h : ∀ k : Pauli, A (k, 0) a.val = A (k, 0) b.val) : a = b := by
    obtain ⟨f, rfl⟩ := e.surjective a
    obtain ⟨g, rfl⟩ := e.surjective b
    apply congrArg e
    apply pairing_separates
    intro k
    apply smul_left_injective ℂ hΩ
    change ⟪L k, L f⟫_ℂ • Ω = ⟪L k, L g⟫_ℂ • Ω
    rw [← hpair, ← hpair]
    exact h k
  have hact (B : Module.End ℂ Pauli) (D : Module.End ℂ (LinearMap.range T))
      (hD : represents A Ω T B D) (g : Pauli) : D (e g) = e (B g) := by
    apply hsep
    intro k
    change A (k, 0) (D (T.rangeRestrict g)).val = A (k, 0) (T (B g))
    rw [hD k g, hpair]
  refine ⟨hT, ?_, ?_⟩
  · intro B
    let D := e.toLinearMap.comp (B.comp e.symm.toLinearMap)
    have hD (g : Pauli) : D (e g) = e (B g) := by
      change e (B (e.symm (e g))) = _
      rw [e.symm_apply_apply]
    refine ⟨D, ?_, ?_⟩
    · intro k g
      change A (k, 0) (D (e g)).val = _
      rw [hD]
      exact hpair k (B g)
    · intro E hE
      ext v
      obtain ⟨g, rfl⟩ := e.surjective v
      rw [hact B E hE g, hD g]
  · intro i j X P hX hP v
    obtain ⟨g, rfl⟩ := e.surjective v
    rw [hact _ _ hP, hact _ _ hX, hact _ _ hX, hact _ _ hP, ← map_sub, pauli_commutator]
    split <;> simp
