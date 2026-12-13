import OMAStatements.S_mo_228553
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_228553

theorem OMA.solution : type_of% @OMA.S_mo_228553.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J J' _ _ sigma push pull h
    rcases h with ⟨⟨hs, hi⟩, hp, hl, hnorm, hpush, hpull⟩
    let S : J →+ J := AddMonoidHom.mk' sigma hs
    let F : J →+ J' := AddMonoidHom.mk' push hp
    let G : J' →+ J := AddMonoidHom.mk' pull hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro z ⟨x, rfl⟩
      constructor
      · change F (x - sigma x) = 0
        rw [map_sub]
        change push x - push (sigma x) = 0
        rw [hpush, sub_self]
      · change S (x - sigma x) = -(x - sigma x)
        rw [map_sub]
        change sigma x - sigma (sigma x) = -(x - sigma x)
        rw [hi, neg_sub]
    · intro y hy
      have hz := hnorm y
      rw [hy] at hz
      change G 0 = y + sigma y at hz
      rw [map_zero] at hz
      have he := eq_neg_of_add_eq_zero_right hz.symm
      exact ⟨he, y, by rw [he, sub_neg_eq_add]⟩
    · rintro z ⟨w, rfl⟩ ⟨x, hx⟩
      have he : sigma (pull w) = -(pull w) := by
        rw [hx]
        change S (x - sigma x) = -(x - sigma x)
        rw [map_sub]
        change sigma x - sigma (sigma x) = -(x - sigma x)
        rw [hi, neg_sub]
      rw [hpull] at he
      exact add_eq_zero_iff_eq_neg.mpr he
    · intro x
      rw [hnorm, add_assoc, sub_eq_add_neg, add_left_comm (sigma x) x, add_neg_cancel, add_zero]
  · intro R _ g half T hhalf hT
    rcases hT with ⟨ha, hm, ht⟩
    let A : (Fin g → R) →ₗ[R] (Fin g → R) :=
      { toFun := T
        map_add' := ha
        map_smul' := hm }
    have hA (u : Fin g → R) : A (A u) = u := ht u
    have hp (u : Fin g → R) : T (projPlus half T u) = projPlus half T u := by
      change A (half • (u + A u)) = half • (u + A u)
      rw [map_smul, map_add, hA, add_comm (A u) u]
    have hn (u : Fin g → R) :
        T (projMinus half T u) = (fun i => -(projMinus half T u i)) := by
      change A (half • (u - A u)) = -(half • (u - A u))
      rw [map_smul, map_sub, hA, ← neg_sub, smul_neg]
    have hplus (x : R) : half * (x + x) = x := by
      linear_combination x * hhalf
    refine ⟨?_, ?_⟩
    · intro u
      refine ⟨?_, hp u, hn u, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp [projPlus, projMinus]
        linear_combination u i * hhalf
      · funext i
        change half * (projPlus half T u i + T (projPlus half T u) i) = _
        rw [hp, hplus]
      · funext i
        change half * (projMinus half T u i - T (projMinus half T u) i) = _
        rw [hn, sub_neg_eq_add, hplus]
      · funext i
        change half * (projMinus half T u i + T (projMinus half T u) i) = 0
        rw [hn, add_neg_cancel, mul_zero]
      · funext i
        change half * (projPlus half T u i - T (projPlus half T u) i) = 0
        rw [hp, sub_self, mul_zero]
    · intro v hv w hw
      obtain ⟨c, hc⟩ := hv w
      let B : (Fin g → R) →ₗ[R] (Fin g → R) :=
        half • (LinearMap.id - A)
      have hB (u : Fin g → R) : B u = projMinus half T u := rfl
      have hsum : (∑ j : Fin g, c j • v j) = w := by
        funext i
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, linComb] using congrFun hc i
      have hb : B w = w := by
        funext i
        change half * (w i - T w i) = w i
        rw [hw, sub_neg_eq_add, hplus]
      refine ⟨c, ?_⟩
      have he := map_sum B (fun j : Fin g => c j • v j) Finset.univ
      rw [hsum, hb] at he
      simp only [map_smul] at he
      funext i
      have hi := congrFun he.symm i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB, linComb] using hi
  · intro C J _ alpha sigma d hs
    let S : J →+ J := AddMonoidHom.mk' sigma hs.1
    have hsum (p : Fin d → C) :
        abelPrymSum alpha sigma p = (∑ i, alpha (p i)) - sigma (∑ i, alpha (p i)) := by
      change (∑ i : Fin d, (alpha (p i) - S (alpha (p i)))) =
        (∑ i : Fin d, alpha (p i)) - S (∑ i : Fin d, alpha (p i))
      rw [map_sum, Finset.sum_sub_distrib]
    refine ⟨?_, fun p => ⟨_, hsum p⟩, ?_⟩
    · intro perm inv hleft hright p
      let e : Fin d ≃ Fin d := ⟨perm, inv, hleft, hright⟩
      exact e.sum_comp (fun i => alpha (p i) - sigma (alpha (p i)))
    · rintro h z ⟨x, rfl⟩
      obtain ⟨p, hp⟩ := h x
      exact ⟨p, by rw [hsum, hp]⟩
  · intro C P Q _ d N q Gamma hq hGamma hkill hmul
    choose repr hrepr using hq
    let chi : Q → P := fun y => N • repr y
    have hchi (x : P) : chi (q x) = N • x := by
      have hz := hkill _ ((hGamma (repr (q x)) x).mp (hrepr (q x)))
      rw [nsmul_sub] at hz
      exact sub_eq_zero.mp hz
    have hsurj (z : P) : ∃ y : Q, chi y = z := by
      obtain ⟨x, hx⟩ := hmul z
      exact ⟨q x, (hchi x).trans hx⟩
    refine ⟨chi, hchi, ?_, ?_, hsurj, ?_⟩
    · intro chi' hchi'
      funext y
      rw [← hrepr y, hchi', hchi]
    · intro x1 x2
      rw [hchi, hchi, hchi, nsmul_add]
    · intro psi hsym hpsi
      constructor
      · intro perm inv hleft hright p
        exact congrArg chi (hsym perm inv hleft hright p)
      · intro z
        obtain ⟨y, hy⟩ := hsurj z
        obtain ⟨p, hp⟩ := hpsi y
        exact ⟨p, by rw [hp, hy]⟩
