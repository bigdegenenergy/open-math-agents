import OMAStatements.S_mo_472573

open OMA.S_mo_472573 PowerSeries

namespace OMA.P_mo_472573

variable {K : Type*} [Field K] {m : ℕ}

theorem lower_congr (a : Coeffs K m) (n : ℕ) {f g : Series K}
    (h : ∀ k < n + m, coeff k f = coeff k g) :
    coeff n (lower a f) = coeff n (lower a g) := by
  simp only [lower, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  simp only [dx, coeff_mk, coeff_iterate_derivative]
  rw [h (p.2 + j.val) (by have := j.isLt; omega)]

theorem cauchy [CharZero K] (a : Coeffs K m) (b : Series K) (d : Fin m → PowerSeries K) :
    ∃! f : Series K, op a f = b ∧ traces m f = d := by
  let w (n : ℕ) : K := (n + 1).ascFactorial m
  have wn (n : ℕ) : w n ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos n m).ne'
  have ws (n : ℕ) (x : PowerSeries K) :
      w n • x = ((n + 1).ascFactorial m : PowerSeries K) * x := by
    rw [Algebra.smul_def, map_natCast]
  let step (k : ℕ) (r : ∀ l < k, PowerSeries K) : PowerSeries K :=
    if h : k < m then d ⟨k,h⟩ else
      (w (k-m))⁻¹ • (coeff (k-m) b + coeff (k-m)
        (lower a (PowerSeries.mk fun l => if hl : l < k then r l hl else 0)))
  let c (k : ℕ) : PowerSeries K := Nat.strongRec (motive := fun _ => PowerSeries K) step k
  let f : Series K := PowerSeries.mk c
  have hc (k : ℕ) : c k = step k (fun l _ => c l) := Nat.strongRec_eq ..
  have htr : traces m f = d := by
    funext j
    change coeff j.val (PowerSeries.mk c) = d j
    rw [coeff_mk, hc]
    simp [step, j.isLt]
  have recEq (n : ℕ) : w n • coeff (n+m) f = coeff n b + coeff n (lower a f) := by
    change w n • coeff (n+m) (PowerSeries.mk c) = _
    rw [coeff_mk, hc]
    dsimp only [step]
    rw [dif_neg (show ¬ n + m < m by omega), Nat.add_sub_cancel]
    rw [smul_smul, mul_inv_cancel₀ (wn n), one_smul]
    congr 1
    apply lower_congr
    intro k hk
    simp [f, hk]
  refine ⟨f, ⟨?_,htr⟩, ?_⟩
  · apply PowerSeries.ext
    intro n
    rw [op, map_sub, coeff_iterate_derivative, ← ws, recEq, add_sub_cancel_right]
  · rintro g ⟨hg, hd⟩
    apply PowerSeries.ext
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < m
      · exact (congrFun hd ⟨k,hk⟩).trans (congrFun htr ⟨k,hk⟩).symm
      · obtain ⟨n,rfl⟩ : ∃ n, k = n + m := ⟨k-m, by omega⟩
        have h := congrArg (fun z => coeff n z) hg
        rw [op, map_sub, coeff_iterate_derivative, ← ws, sub_eq_iff_eq_add,
          lower_congr a n ih, ← recEq] at h
        simpa only [smul_smul, inv_mul_cancel₀ (wn n), one_smul] using
          congrArg (fun x : PowerSeries K => (w n)⁻¹ • x) h

theorem xmul (i q : ℕ) (f : Series K) : dx i (X ^ q * f) = X ^ q * dx i f := by
  apply PowerSeries.ext
  intro n
  by_cases h : q ≤ n <;>
    simp [dx, coeff_X_pow_mul', h, iterate_map_zero]

theorem homogeneous_char [NeZero m] (a : Coeffs K m)
    (H : ∀ d, ∃! f : Series K, op a f = 0 ∧ traces m f = d) : CharZero K := by
  by_contra hc
  have hp : 0 < ringChar K := Nat.pos_of_ne_zero (fun h => hc ((CharP.ringChar_zero_iff_CharZero (R := K)).mp h))
  let q := ringChar K * m
  have hq : m ≤ q := Nat.le_mul_of_pos_left m hp
  have qz : (q : PowerSeries K) = 0 := by
    have h : ((ringChar K : ℕ) : K) = 0 := CharP.cast_eq_zero K (ringChar K)
    rw [← map_natCast (PowerSeries.C : K →+* PowerSeries K)]
    simp [q, h]
  let z : Series K := X ^ q
  have dz : derivative (PowerSeries K) z = 0 := by
    have hcast : (q : Series K) = 0 := by
      rw [← map_natCast (PowerSeries.C : PowerSeries K →+* Series K), qz, map_zero]
    change derivative (PowerSeries K) (X ^ q) = 0
    rw [derivative_pow, hcast, zero_mul, zero_mul]
  have commute (j : ℕ) (f : Series K) :
      (derivative (PowerSeries K))^[j] (z*f) = z * (derivative (PowerSeries K))^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih, Derivation.leibniz, dz, smul_zero,
        smul_eq_mul, mul_zero, add_zero]
  obtain ⟨f, ⟨hf, hd⟩, _⟩ := H (fun _ => 1)
  obtain ⟨g, hg, hu⟩ := H 0
  have hzf : op a (z*f) = 0 := by
    have eq : lower a (z*f) = z * lower a f := by
      simp only [lower, commute, z, xmul, Finset.mul_sum]
      simp only [mul_left_comm]
    rw [op, commute, eq, ← mul_sub, ← op, hf, mul_zero]
  have ht : traces m (z*f) = 0 := by
    funext j
    have : ¬ q ≤ j.val := by have := j.isLt; omega
    simp [traces, z, coeff_X_pow_mul', this]
  have d0 (i : ℕ) : dx i (0 : Series K) = 0 := PowerSeries.ext fun n => by
    simp [dx, iterate_map_zero]
  have ho : op a (0 : Series K) = 0 := by simp [op, lower, d0, iterate_map_zero]
  have ht0 : traces m (0 : Series K) = 0 := funext fun j => map_zero (coeff j.val)
  have hz := (hu (z*f) ⟨hzf,ht⟩).trans (hu 0 ⟨ho,ht0⟩).symm
  have h0 := congrFun hd ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  change coeff 0 f = 1 at h0
  have hz' := congrArg (fun s : Series K => coeff q s) hz
  have hcoeff : coeff q (z*f) = coeff 0 f := by
    simpa only [z, zero_add, add_zero] using coeff_X_pow_mul f q 0
  exact one_ne_zero (show (1 : PowerSeries K) = 0 from
    (h0.symm.trans hcoeff.symm).trans (hz'.trans (map_zero (coeff q))))

theorem op_add (a : Coeffs K m) (f g : Series K) : op a (f+g) = op a f + op a g := by
  have hx (i : ℕ) (f g : Series K) : dx i (f+g) = dx i f + dx i g := by
    apply PowerSeries.ext
    simp [dx, iterate_map_add]
  simp only [op, lower, iterate_map_add, hx, mul_add, Finset.sum_add_distrib]
  abel

theorem op_smul (a : Coeffs K m) (r : K) (f : Series K) :
    op a (r • f) = r • op a f := by
  have dy (j : ℕ) : (derivative (PowerSeries K))^[j] (r • f) =
      r • (derivative (PowerSeries K))^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih => simp [Function.iterate_succ_apply', ih, Derivation.map_smul_of_tower]
  have hx (i : ℕ) (g : Series K) : dx i (r • g) = r • dx i g := by
    apply PowerSeries.ext
    intro n
    simp only [dx, coeff_mk, coeff_smul]
    induction i with
    | zero => rfl
    | succ i ih => simp [Function.iterate_succ_apply', ih]
  simp [op, lower, dy, hx, mul_smul_comm, Finset.smul_sum, smul_sub]

noncomputable def opLinear (a : Coeffs K m) : Series K →ₗ[K] Series K where
  toFun := op a
  map_add' := op_add a
  map_smul' := op_smul a

theorem linear_part [NeZero m] [CharZero K] (a : Coeffs K m) :
    ∃ S : Submodule K (Series K), (∀ f, f ∈ S ↔ op a f = 0) ∧
      Nonempty (S ≃ₗ[K] PowerSeries K) := by
  let S := (opLinear a).ker
  let interlace (f : Series K) : PowerSeries K := PowerSeries.mk fun n =>
    coeff (Nat.divModEquiv m n).1 (traces m f (Nat.divModEquiv m n).2)
  let T : S →ₗ[K] PowerSeries K :=
    { toFun := fun f => interlace (f : Series K)
      map_add' := fun f g => PowerSeries.ext fun n => by simp [interlace, traces]
      map_smul' := fun r f => PowerSeries.ext fun n => by simp [interlace, traces, coeff_smul] }
  refine ⟨S, fun _ => Iff.rfl, ⟨LinearEquiv.ofBijective T ⟨?_,?_⟩⟩⟩
  · intro f g h
    have ht : traces m (f : Series K) = traces m (g : Series K) := by
      funext j
      apply PowerSeries.ext
      intro n
      have H := congrArg (fun p : PowerSeries K => coeff ((Nat.divModEquiv m).symm (n,j)) p) h
      change coeff _ (interlace (f : Series K)) = coeff _ (interlace (g : Series K)) at H
      simpa only [interlace, coeff_mk, Equiv.apply_symm_apply] using H
    obtain ⟨p, _, hp⟩ := cauchy a 0 (traces m (g : Series K))
    exact Subtype.ext ((hp f ⟨f.property,ht⟩).trans (hp g ⟨g.property,rfl⟩).symm)
  · intro p
    obtain ⟨f, ⟨hf,hd⟩, _⟩ := cauchy a 0
      (fun j => PowerSeries.mk fun n => coeff ((Nat.divModEquiv m).symm (n,j)) p)
    refine ⟨⟨f,hf⟩, PowerSeries.ext fun n => ?_⟩
    change coeff n (interlace f) = _
    simp only [interlace, coeff_mk, hd, Prod.eta, Equiv.symm_apply_apply]

theorem defect (a : Coeffs K 1) (f g : Series K) :
    op a (f*g) = f * op a g + g * op a f - op a 1 * (f*g) := by
  have hx (f : Series K) (n : ℕ) : coeff n (dx 1 f) = derivative K (coeff n f) := by
    simp [dx]
  have prod : dx 1 (f*g) = f * dx 1 g + g * dx 1 f := by
    apply PowerSeries.ext
    intro n
    rw [hx, coeff_mul, map_sum, map_add, coeff_mul, mul_comm g, coeff_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hx, Derivation.leibniz, smul_eq_mul, mul_comm]
  have one : dx 1 (1 : Series K) = 0 := by
    apply PowerSeries.ext
    intro n
    rw [hx, coeff_one]
    split <;> simp [derivative_one]
  have zero (p : Series K) : dx 0 p = p :=
    PowerSeries.ext fun n => by simp [dx]
  have form (p : Series K) : op a p =
      derivative (PowerSeries K) p - (a 0 0 * p + a 0 1 * dx 1 p) := by
    unfold op lower
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    change derivative (PowerSeries K) p - (a 0 0 * dx 0 p + a 0 1 * dx 1 p) = _
    rw [zero]
  simp only [form, one, derivative_one, prod, Derivation.leibniz, smul_eq_mul]
  ring

theorem square_iff [CharZero K] [NeZero m] (a : Coeffs K m) :
    (∀ f, op a f = 0 → op a (f*f) = 0) ↔ m = 1 ∧ op a 1 = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro H
    have he : m = 1 := by
      by_contra hn
      let d : Fin m → PowerSeries K := fun j => if j.val = m-1 then 1 else 0
      obtain ⟨f, ⟨hf,hd⟩, _⟩ := cauchy a 0 d
      have hcoef (j : ℕ) (hj : j < m) : coeff j f = d ⟨j,hj⟩ := congrFun hd ⟨j,hj⟩
      have ff : f ≠ 0 := by
        intro hh
        simpa [d, hh] using hcoef (m-1) (by omega)
      have htr : traces m (f*f) = 0 := by
        funext j
        change coeff j.val (f*f) = 0
        rw [coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hj := j.isLt
        rw [hcoef p.1 (by omega), hcoef p.2 (by omega)]
        by_cases h : p.1 = m-1
        · simp [d, show p.2 ≠ m-1 from by omega]
        · simp [d, h]
      obtain ⟨z, _, hz⟩ := cauchy a 0 0
      have hz0 : op a (0 : Series K) = 0 := (opLinear a).map_zero
      have eq := (hz (f*f) ⟨H f hf,htr⟩).trans (hz 0 ⟨hz0,funext fun j => map_zero (coeff j.val)⟩).symm
      exact (mul_ne_zero ff ff) eq
    subst m
    refine ⟨rfl, ?_⟩
    obtain ⟨f, ⟨hf,hd⟩, _⟩ := cauchy a 0 (fun _ => 1)
    have fn : f ≠ 0 := by
      intro h
      simpa [traces, h] using congrFun hd 0
    have h := H f hf
    simp only [defect, hf, mul_zero, add_zero, zero_sub, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero fn fn)
  · rintro ⟨rfl,h⟩ f hf
    simp [defect, h, hf]

theorem literal_iff [CharZero K] [NeZero m] (a : Coeffs K m) :
    literal a ↔ m = 1 ∧ op a 1 = 0 := by
  constructor
  · rintro ⟨S,hS,-⟩
    exact (square_iff a).mp fun f hf => (hS _).mp (S.mul_mem ((hS f).mpr hf) ((hS f).mpr hf))
  · rintro ⟨rfl,h⟩
    let S : Subalgebra K (Series K) :=
      { carrier := {f | op a f = 0}
        add_mem' := fun hf hg => by rw [Set.mem_setOf_eq, op_add, hf, hg, add_zero]
        mul_mem' := fun hf hg => by rw [Set.mem_setOf_eq, defect, hf, hg, h]; simp
        algebraMap_mem' := fun r => by
          rw [Set.mem_setOf_eq, Algebra.algebraMap_eq_smul_one, op_smul, h, smul_zero] }
    let c : S →ₐ[K] PowerSeries K :=
      { (constantCoeff (R := PowerSeries K)).comp S.val.toRingHom with
        commutes' := fun r => by simp [S, PowerSeries.algebraMap_apply] }
    have ct (f : S) : c f = coeff 0 (f : Series K) :=
      (coeff_zero_eq_constantCoeff_apply _).symm
    refine ⟨S, fun _ => Iff.rfl, AlgEquiv.ofBijective c ⟨?_,?_⟩, fun _ => rfl⟩
    · intro f g he
      have hd : traces 1 (f : Series K) = traces 1 (g : Series K) := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        simpa [hj, traces, ct] using he
      obtain ⟨p, _, hp⟩ := cauchy a 0 (traces 1 (g : Series K))
      exact Subtype.ext ((hp f ⟨f.property,hd⟩).trans (hp g ⟨g.property,rfl⟩).symm)
    · intro x
      obtain ⟨f, ⟨hf,hd⟩, _⟩ := cauchy a 0 (fun _ => x)
      exact ⟨⟨f,hf⟩, (ct ⟨f,hf⟩).trans (congrFun hd 0)⟩

end OMA.P_mo_472573

open OMA.P_mo_472573

theorem OMA.solution : type_of% @OMA.S_mo_472573.main := by
  intro K _ m _ a
  exact ⟨⟨homogeneous_char a, fun _ => cauchy a 0⟩,
    fun _ => ⟨cauchy a, linear_part a, square_iff a, literal_iff a⟩⟩
