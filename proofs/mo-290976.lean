import OMAStatements.S_mo_290976

open OMA.S_mo_290976
open scoped Matrix RestrictedProduct
open Filter Matrix

namespace OMA.P_mo_290976

abbrev Integers := Π p : Primes, PadicInt.subring p.val

noncomputable def incl : Integers → FiniteAdeles :=
  RestrictedProduct.inclusion _ _ (le_top : cofinite ≤ ⊤) ∘ (RestrictedProduct.homeoTop (R := fun p : Primes => ℚ_[p.val])
    (A := fun p => (PadicInt.subring p.val : Set ℚ_[p.val])))

lemma incl_cont : Continuous incl := by
  exact (RestrictedProduct.continuous_inclusion le_top).comp
    ((RestrictedProduct.homeoTop (R := fun p : Primes => ℚ_[p.val])
    (A := fun p => (PadicInt.subring p.val : Set ℚ_[p.val])))).continuous

lemma mul_entry (g h : SL2) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change ((↑(g * h) : Matrix (Fin 2) (Fin 2) Adeles) i j) = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma normalized (n : ℕ) (hn : n ≠ 0) :
    IsConj (unipotent (n : Adeles)) (unipotent (1, (n : FiniteAdeles))) := by
  let s := Real.sqrt (n : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn')
  have hsq : s * s = (n : ℝ) := Real.mul_self_sqrt hn'.le
  let a : Adeles := (s⁻¹, 1)
  let d : Adeles := (s, 1)
  have had : a * d = 1 := by ext <;> simp [a, d, hs]
  let g : SL2 := ⟨!![a, 0; 0, d], by simp [Matrix.det_fin_two, had]⟩
  apply isConj_iff.mpr
  refine ⟨g, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [mul_entry, mul_entry]
  fin_cases i <;> fin_cases j <;>
    simp [g, unipotent, Matrix.SpecialLinearGroup.coe_mk, a, d]
  apply Prod.ext
  · change s⁻¹ * (n : ℝ) = s
    rw [← hsq, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  · simp

noncomputable def ev (p : Primes) : Adeles →+* ℚ_[p.val] :=
  (RestrictedProduct.evalRingHom (fun p : Primes => ℚ_[p.val]) p :
    FiniteAdeles →+* ℚ_[p.val]).comp (RingHom.snd ℝ FiniteAdeles)

lemma not_conj (p q : Primes) (hpq : p ≠ q) :
    ¬ IsConj (unipotent (p.val : Adeles)) (unipotent (q.val : Adeles)) := by
  rintro ⟨g, hg⟩
  let G : SL2 := g
  have h : G * unipotent (p.val : Adeles) = unipotent (q.val : Adeles) * G := hg
  have h0 := congrArg (fun M : SL2 => ev p (M 0 0)) h
  have h1 := congrArg (fun M : SL2 => ev p (M 0 1)) h
  have hd := congrArg (ev p) G.property
  let a := ev p (G 0 0)
  let b := ev p (G 0 1)
  let c := ev p (G 1 0)
  let d := ev p (G 1 1)
  have hc : (q.val : ℚ_[p.val]) * c = 0 := by
    change ev p ((G * unipotent (p.val : Adeles)) 0 0) =
      ev p ((unipotent (q.val : Adeles) * G) 0 0) at h0
    rw [mul_entry, mul_entry] at h0
    simp [unipotent, Matrix.SpecialLinearGroup.coe_mk] at h0
    change (q.val : ℚ_[p.val]) * ev p (G 1 0) = 0
    rcases h0 with h0 | h0
    · exact (q.property.ne_zero h0).elim
    · rw [h0, mul_zero]
  have hq0 : (q.val : ℚ_[p.val]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have hp0 : (p.val : ℚ_[p.val]) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_left hq0
  have hab : a * (p.val : ℚ_[p.val]) = (q.val : ℚ_[p.val]) * d := by
    change ev p ((G * unipotent (p.val : Adeles)) 0 1) =
      ev p ((unipotent (q.val : Adeles) * G) 0 1) at h1
    rw [mul_entry, mul_entry] at h1
    simp [unipotent, Matrix.SpecialLinearGroup.coe_mk] at h1
    change ev p (G 0 0) * (p.val : ℚ_[p.val]) = (q.val : ℚ_[p.val]) * ev p (G 1 1)
    linear_combination h1
  have had : a * d = 1 := by
    simp only [Matrix.det_fin_two, map_sub, map_mul, map_one] at hd
    change a * d - b * c = 1 at hd
    simpa [hc0] using hd
  have ha : a ≠ 0 := by intro hz; simp [hz] at had
  have hh : a ^ 2 * (p.val : ℚ_[p.val]) = (q.val : ℚ_[p.val]) := by
    calc
      _ = a * (a * (p.val : ℚ_[p.val])) := by ring
      _ = _ := by rw [hab, ← mul_assoc, mul_comm a (q.val : ℚ_[p.val]), mul_assoc, had, mul_one]
  have hv := congrArg Padic.valuation hh
  rw [Padic.valuation_mul (pow_ne_zero _ ha) hp0, Padic.valuation_pow,
    Padic.valuation_p, Padic.valuation_natCast,
    padicValNat_primes (fun he => hpq (Subtype.ext he))] at hv
  omega

end OMA.P_mo_290976

open OMA.P_mo_290976

theorem OMA.solution : type_of% @OMA.S_mo_290976.main := by
  classical
  refine ⟨Nat.infinite_setOfPred_prime, ?_⟩
  let f : Integers → SL2 := fun x => unipotent (1, incl x)
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x : Integers => ((1 : ℝ), incl x)) :=
      continuous_const.prodMk incl_cont
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [f, unipotent] <;> constructor <;> first | exact incl_cont | exact continuous_const
  letI : ∀ p : Primes, CompactSpace (PadicInt.subring p.val) :=
    fun p => PadicInt.compactSpace p.val
  refine ⟨Set.range f, isCompact_range hf, ?_, not_conj⟩
  intro p
  let x : Integers := fun r => (p.val : PadicInt.subring r.val)
  refine ⟨f x, Set.mem_range_self x, ?_⟩
  have hx : incl x = (p.val : FiniteAdeles) := by
    ext r
    simp [incl, x, Function.comp_def, RestrictedProduct.homeoTop]
    rfl
  simpa [f, hx] using normalized p.val p.property.ne_zero
