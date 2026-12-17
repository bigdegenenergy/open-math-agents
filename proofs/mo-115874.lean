import OMAStatements.S_mo_115874
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

open OMA.S_mo_115874

namespace OMA.P_mo_115874

abbrev fieldOf (F : FieldObj) : Field F.Carrier :=
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Inv F.Carrier := ⟨F.inv⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  Field.ofMinimalAxioms _ F.add_assoc F.zero_add
    (fun a => (F.add_comm _ _).trans (F.add_neg a)) F.mul_assoc F.mul_comm
    F.one_mul F.mul_inv_cancel F.inv_zero F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

theorem fpow_eq (F : FieldObj) (x : F.Carrier) (n : Nat) :
    letI := fieldOf F
    fpow F x n = x ^ n := by
  letI := fieldOf F
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    rw [fpow, pow_succ, ih]
    rfl

theorem iter_eq (K : FrobField) (i : Nat) (x : K.field.Carrier) :
    letI := fieldOf K.field
    iterFrob K i x = x ^ K.q ^ i := by
  letI := fieldOf K.field
  induction i with
  | zero => simp [iterFrob]
  | succ i ih => rw [iterFrob, frob, fpow_eq, ih, ← pow_mul, pow_succ]

theorem iter_mul (K : FrobField) (i : Nat) (u v : K.field.Carrier) :
    iterFrob K i (K.field.mul u v) =
      K.field.mul (iterFrob K i u) (iterFrob K i v) := by
  letI := fieldOf K.field
  change iterFrob K i (u * v) = iterFrob K i u * iterFrob K i v
  simp only [iter_eq, mul_pow]

theorem iter_fixed (K : FrobField) (d n : Nat) (u : K.field.Carrier)
    (h : iterFrob K d u = u) : iterFrob K (d * n) u = u := by
  letI := fieldOf K.field
  have hadd (i j : Nat) : iterFrob K (i + j) u = iterFrob K j (iterFrob K i u) := by
    simp only [iter_eq, pow_add, pow_mul]
  induction n with
  | zero => simp [iterFrob]
  | succ n ih => rw [Nat.mul_succ, hadd, ih, h]

theorem conj_one (K : FrobField) (f : TwistPoly K) :
    twistPolyEq (conjTwistPoly K K.field.one f) f := by
  letI := fieldOf K.field
  intro i
  change 1 * (f.coeff i * (iterFrob K i 1)⁻¹) = f.coeff i
  simp [iter_eq]

theorem conj_mul (K : FrobField) (u v : K.field.Carrier) (f : TwistPoly K) :
    twistPolyEq (conjTwistPoly K u (conjTwistPoly K v f))
      (conjTwistPoly K (K.field.mul u v) f) := by
  letI := fieldOf K.field
  intro i
  change u * ((v * (f.coeff i * (iterFrob K i v)⁻¹)) * (iterFrob K i u)⁻¹) =
    (u * v) * (f.coeff i * (iterFrob K i (K.field.mul u v))⁻¹)
  rw [iter_mul]
  change _ = (u * v) * (f.coeff i * (iterFrob K i u * iterFrob K i v)⁻¹)
  rw [mul_inv_rev]
  ac_rfl

abbrev coeffConj (K : FrobField) (i : Nat) (u x : K.field.Carrier) :=
  K.field.mul u (K.field.mul x (K.field.inv (iterFrob K i u)))

theorem coeff_action (K : FrobField) (i : Nat) (u v x : K.field.Carrier) :
    coeffConj K i u (coeffConj K i v x) = coeffConj K i (K.field.mul u v) x := by
  letI := fieldOf K.field
  simp only [coeffConj, iter_mul]
  change u * ((v * (x * (iterFrob K i v)⁻¹)) * (iterFrob K i u)⁻¹) =
    (u * v) * (x * (iterFrob K i u * iterFrob K i v)⁻¹)
  rw [mul_inv_rev]
  ac_rfl

theorem coeff_one (K : FrobField) (i : Nat) (x : K.field.Carrier) :
    coeffConj K i K.field.one x = x := by
  letI := fieldOf K.field
  change 1 * (x * (iterFrob K i 1)⁻¹) = x
  simp [iter_eq]

theorem coeff_cancel (K : FrobField) (i : Nat) {u x y : K.field.Carrier}
    (hu : u ≠ K.field.zero) (h : coeffConj K i u x = coeffConj K i u y) : x = y := by
  letI := fieldOf K.field
  have h1 : K.field.mul (K.field.inv u) u = K.field.one := inv_mul_cancel₀ hu
  simpa only [coeff_action, h1, coeff_one] using congrArg (coeffConj K i (K.field.inv u)) h

abbrev conjugate (K : FrobField) {Idx : Type} (φ : DrinfeldFamily K Idx)
    (u : K.field.Carrier) (hu : u ≠ K.field.zero) : DrinfeldFamily K Idx where
  phi a := conjTwistPoly K u (φ.phi a)
  deg := φ.deg
  lead_ne_zero a h := by
    apply φ.lead_ne_zero a
    apply coeff_cancel K (φ.deg a) hu
    exact h.trans (by simp [coeffConj, K.field.zero_mul, K.field.mul_zero])
  coeff_gt_deg a i hi := by
    change coeffConj K i u ((φ.phi a).coeff i) = _
    simp [coeffConj, φ.coeff_gt_deg a i hi, K.field.zero_mul, K.field.mul_zero]

theorem map_iter (K : FrobField) (σ : FieldAut K) (i : Nat) (x : K.field.Carrier) :
    σ.toFun (iterFrob K i x) = iterFrob K i (σ.toFun x) := by
  letI := fieldOf K.field
  let m : K.field.Carrier →* K.field.Carrier := ⟨⟨σ.toFun, σ.map_one⟩, σ.map_mul⟩
  simp only [iter_eq]
  exact map_pow m x _

theorem map_coeff (K : FrobField) (σ : FieldAut K) (i : Nat) (u x : K.field.Carrier) :
    σ.toFun (coeffConj K i u x) = coeffConj K i (σ.toFun u) (σ.toFun x) := by
  simp only [coeffConj, σ.map_mul, σ.map_inv, map_iter]

theorem nonfixed (K : FrobField) {Idx : Type} (G : FieldAut K → Prop) (d : Nat)
    (φ : DrinfeldFamily K Idx)
    (h : ∃ σ, G σ ∧ ¬ ∀ a, twistPolyEq (actTwistPoly K σ (φ.phi a)) (φ.phi a)) :
    ¬ IsDefinedOver K (IsFixedField K G) φ ∧
      ((∀ v, iterFrob K d v = v → IsFixedField K G v) →
        ∀ v ψ, iterFrob K d v = v → IsIsoDrinfeld K φ ψ v →
          ¬ IsDefinedOver K (IsFixedField K G) ψ) := by
  obtain ⟨σ, hσ, hn⟩ := h
  refine ⟨fun hf => hn (fun a i => hf a i σ hσ), ?_⟩
  intro hfix v ψ hv hi hf
  apply hn
  intro a i
  apply coeff_cancel K i hi.1
  have e := hi.2 a i
  change (ψ.phi a).coeff i = coeffConj K i v ((φ.phi a).coeff i) at e
  change coeffConj K i v (σ.toFun ((φ.phi a).coeff i)) = _
  have h := hf a i σ hσ
  change σ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i at h
  rw [e, map_coeff, hfix v hv σ hσ] at h
  exact h

theorem finite_example : ∃ (K : FrobField) (G : FieldAut K → Prop) (Idx : Type)
    (sgn : Idx → K.field.Carrier) (φ ψ : DrinfeldFamily K Idx) (u : K.field.Carrier),
    K.q = 2 ∧ IsSignNormalized K 2 sgn φ ∧ IsIsoDrinfeld K φ ψ u ∧
      IsDefinedOver K (IsFixedField K G) ψ ∧ ¬ IsDefinedOver K (IsFixedField K G) φ ∧
      (∀ v ψ', iterFrob K 2 v = v → IsIsoDrinfeld K φ ψ' v →
        ¬ IsDefinedOver K (IsFixedField K G) ψ') := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := GaloisField 2 6
  have hc : Nat.card L = 64 := GaloisField.card 2 6 (by decide)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Lˣ)
  rw [Nat.card_units, hc] at hg
  let x : L := (g : L) ^ 7
  have hx : x ≠ 0 := pow_ne_zero _ g.ne_zero
  have h9 : x ^ 9 = 1 := by
    have h := congrArg (fun a : Lˣ => (a : L)) (pow_orderOf_eq_one g)
    rw [hg] at h
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, x, ← pow_mul] using h
  have h4 : x ^ 4 ≠ x := by
    intro h
    have h3 : x ^ 3 = 1 := mul_right_cancel₀ hx (by simpa only [← pow_succ, one_mul] using h)
    have hg21 : g ^ 21 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,
      Units.val_one, x, ← pow_mul] using h3)
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hg21
    rw [hg] at hd
    omega
  let F : FieldObj := ⟨L, 0, 1, (· + ·), Neg.neg, (· * ·), Inv.inv,
    zero_ne_one, add_assoc, add_comm, zero_add, add_neg_cancel, mul_assoc, mul_comm,
    one_mul, zero_mul, mul_zero, mul_add, fun _ h => mul_inv_cancel₀ h, inv_zero⟩
  have hp (a : L) (n : Nat) : fpow F a n = a ^ n := by
    induction n with
    | zero => rw [fpow, pow_zero]
    | succ n ih =>
      rw [fpow, pow_succ]
      exact congrArg (· * a) ih
  let K : FrobField := ⟨F, 2, by decide, fun a b => by
    change fpow F (a + b) 2 = fpow F a 2 + fpow F b 2
    simp only [hp, add_pow_char]⟩
  have hiter (a : L) : ∀ i, iterFrob K i a = a ^ 2 ^ i := by
    intro i
    induction i with
    | zero => simp [iterFrob]
    | succ i ih =>
      rw [iterFrob]
      change fpow F (iterFrob K i a) 2 = _
      rw [hp, ih, ← pow_mul, pow_succ]
  let e := (frobeniusEquiv L 2).trans (frobeniusEquiv L 2)
  have he (a : L) : e a = a ^ 4 := by
    change (a ^ 2) ^ 2 = a ^ 4
    rw [← pow_mul]
  let σ : FieldAut K := ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply,
    e.map_zero, e.map_one, e.map_add, e.map_mul, map_inv₀ e⟩
  let G : FieldAut K → Prop := fun τ => τ = σ
  let p : TwistPoly K := ⟨fun i => if i = 1 then x else if i = 2 then 1 else 0, 3,
    fun i hi => by
      change (if i = 1 then x else if i = 2 then (1 : L) else 0) = 0
      simp [show i ≠ 1 by omega, show i ≠ 2 by omega]⟩
  let φ : DrinfeldFamily K Unit := ⟨fun _ => p, fun _ => 2, fun _ => one_ne_zero,
    fun _ i hi => p.coeff_ge i hi⟩
  let ψ := conjugate K φ x hx
  have hn := nonfixed K G 2 φ ⟨σ, rfl, fun h => h4 (by simpa [φ, p, actTwistPoly, σ, he] using h () 1)⟩
  refine ⟨K, G, Unit, fun _ => 1, φ, ψ, x, rfl, ⟨fun _ => dvd_refl _, fun _ => rfl⟩,
    ⟨hx, fun _ _ => rfl⟩, ?_, hn.1, hn.2 ?_⟩
  · intro a i τ ht
    change τ = σ at ht
    subst τ
    change e (x * (p.coeff i * (iterFrob K i x)⁻¹)) = x * (p.coeff i * (iterFrob K i x)⁻¹)
    rw [hiter]
    by_cases h1 : i = 1
    · subst i
      rw [show p.coeff 1 = x by rfl, pow_one]
      rw [← mul_assoc, ← pow_two, mul_inv_cancel₀ (pow_ne_zero _ hx), e.map_one]
    by_cases h2 : i = 2
    · subst i
      rw [show p.coeff 2 = (1 : L) by rfl, one_mul, he]
      have hp4 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hp4, pow_succ x 3, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hx, one_mul,
        inv_pow, ← pow_mul]
      norm_num
      rw [show x ^ 12 = x ^ 9 * x ^ 3 by rw [← pow_add], h9, one_mul]
    · simp [p, h1, h2]
  · intro v hv τ ht
    change τ = σ at ht
    subst τ
    change e v = v
    rw [he]
    rw [hiter] at hv
    exact hv

theorem geom (q d : Nat) (hq : 2 ≤ q) :
    (q - 1) * geomSum q d = q ^ d - 1 := by
  have hp (n : Nat) : 0 < q ^ n := pow_pos (by omega) _
  induction d with
  | zero => simp [geomSum]
  | succ d ih =>
    rw [geomSum, Nat.mul_add, ih, pow_succ, Nat.sub_mul]
    simp only [Nat.one_mul]
    have := hp d
    have hle : q ^ d ≤ q * q ^ d := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_comm (q ^ d) q]
    omega

theorem geom_gt (q d : Nat) (hq : 2 ≤ q) (hd : 2 ≤ d) : 1 < geomSum q d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  induction n with
  | zero => simpa [geomSum] using (show 0 < q by omega)
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, geomSum]
    omega

end OMA.P_mo_115874

open OMA.P_mo_115874

theorem OMA.solution : type_of% @OMA.S_mo_115874.main := by
  refine ⟨⟨conj_one, fun K u v f _ _ => conj_mul K u v f, ?_, ?_, ?_⟩, ?_, finite_example⟩
  · intro K Idx d sgn φ u hn hu hf
    letI := fieldOf K.field
    refine ⟨hu, fun a => ?_⟩
    obtain ⟨n, hn'⟩ := hn.1 a
    change u * ((φ.phi a).coeff (φ.deg a) * (iterFrob K (φ.deg a) u)⁻¹) = sgn a
    rw [show iterFrob K (φ.deg a) u = u by rw [hn']; exact iter_fixed K d n u hf]
    rw [mul_left_comm, mul_inv_cancel₀ hu, mul_one, hn.2 a]
  · intro K Idx φ u ⟨a, ha⟩ ⟨hu, hi⟩
    letI := fieldOf K.field
    let x := (φ.phi a).coeff 1
    have h := hi a 1
    change x = u * (x * (iterFrob K 1 u)⁻¹) at h
    have hf : iterFrob K 1 u ≠ K.field.zero := by
      rw [iter_eq]
      exact pow_ne_zero _ hu
    have h' := congrArg (· * iterFrob K 1 u) h
    simp only [mul_assoc, inv_mul_cancel₀ hf, mul_one] at h'
    rw [mul_comm u x] at h'
    have hc := mul_left_cancel₀ ha h'
    simpa only [iterFrob] using hc
  · intro q d hq hd
    refine ⟨geom q d hq, ⟨fun h => ?_, fun h => by simp [h, geomSum]⟩, geom_gt q d hq⟩
    by_contra hn
    have := geom_gt q d hq (by omega)
    omega
  · intro K G Idx d sgn φ c hn hi
    letI := fieldOf K.field
    refine ⟨?_, nonfixed K G d φ, ?_⟩
    · intro u hu hc
      have hu' : K.field.inv u ≠ K.field.zero := inv_ne_zero hu
      refine ⟨conjugate K φ (K.field.inv u) hu', ⟨hu', fun _ _ => rfl⟩, ?_⟩
      intro a i σ hσ
      have e := hi σ hσ |>.2 a i
      change σ.toFun ((φ.phi a).coeff i) = coeffConj K i (c σ hσ) ((φ.phi a).coeff i) at e
      change σ.toFun (coeffConj K i (K.field.inv u) ((φ.phi a).coeff i)) = _
      rw [map_coeff, σ.map_inv, e, coeff_action, ← hc σ hσ]
      have hne : σ.toFun u ≠ K.field.zero := by
        intro hz
        apply hu
        exact (σ.left_inv u).symm.trans ((congrArg σ.invFun (hz.trans σ.map_zero.symm)).trans
          (σ.left_inv _))
      have hs : K.field.mul (K.field.inv (σ.toFun u))
          (K.field.mul (σ.toFun u) (K.field.inv u)) = K.field.inv u := by
        change (σ.toFun u)⁻¹ * (σ.toFun u * u⁻¹) = u⁻¹
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [hs]
      rfl
    · intro w ψ τ hw ht
      refine ⟨K.field.mul (K.field.inv (τ.toFun w)) w, ⟨?_, ?_⟩⟩
      · change (τ.toFun w)⁻¹ * w ≠ 0
        apply mul_ne_zero (inv_ne_zero ?_) hw.1
        intro hz
        apply hw.1
        exact (τ.left_inv w).symm.trans ((congrArg τ.invFun (hz.trans τ.map_zero.symm)).trans
          (τ.left_inv _))
      · intro a i
        have e := hw.2 a i
        change (ψ.phi a).coeff i = coeffConj K i w ((φ.phi a).coeff i) at e
        have h := ht a i
        rw [e, map_coeff] at h
        have hne : τ.toFun w ≠ K.field.zero := by
          intro hz
          apply hw.1
          exact (τ.left_inv w).symm.trans ((congrArg τ.invFun (hz.trans τ.map_zero.symm)).trans
            (τ.left_inv _))
        have h1 : K.field.mul (K.field.inv (τ.toFun w)) (τ.toFun w) = K.field.one :=
          inv_mul_cancel₀ hne
        change τ.toFun ((φ.phi a).coeff i) =
          coeffConj K i (K.field.mul (K.field.inv (τ.toFun w)) w) ((φ.phi a).coeff i)
        simpa only [coeff_action, h1, coeff_one] using
          congrArg (coeffConj K i (K.field.inv (τ.toFun w))) h
