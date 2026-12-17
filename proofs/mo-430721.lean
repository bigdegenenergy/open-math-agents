import OMAStatements.S_mo_430721
import Mathlib

open OMA.S_mo_430721

open Polynomial

namespace OMA.P_mo_430721

abbrev ofMod (M : Type) [AddCommGroup M] [Module ℚ M] : QVec where
  Carrier := M
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  smul_zero := smul_zero
  zero_smul := fun x => zero_smul ℚ x
  one_smul := fun x => one_smul ℚ x
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul

def ofLin {M : Type} [AddCommGroup M] [Module ℚ M] (f : M →ₗ[ℚ] M) :
    QLinMap (ofMod M) (ofMod M) where
  fn := f
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := f.map_smul

theorem qlin_ext {V W : QVec} {f g : QLinMap V W} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  rcases f with ⟨f, _, _, _⟩
  rcases g with ⟨g, _, _, _⟩
  obtain rfl : f = g := funext h
  rfl

theorem sl2hom_ext {M N : Sl2Mod} {f g : Sl2Hom M N} (h : ∀ v, f.toLin.fn v = g.toLin.fn v) :
    f = g := by
  rcases f with ⟨f, _, _, _⟩
  rcases g with ⟨g, _, _, _⟩
  obtain rfl : f = g := qlin_ext h
  rfl

def homComp {A B C : Sl2Mod} (g : Sl2Hom B C) (f : Sl2Hom A B) : Sl2Hom A C where
  toLin :=
    { fn := fun x => g.toLin.fn (f.toLin.fn x)
      map_zero := by rw [f.toLin.map_zero, g.toLin.map_zero]
      map_add := fun x y => by rw [f.toLin.map_add, g.toLin.map_add]
      map_smul := fun r x => by rw [f.toLin.map_smul, g.toLin.map_smul] }
  commE v := by show g.toLin.fn (f.toLin.fn _) = _; rw [f.commE, g.commE]
  commH v := by show g.toLin.fn (f.toLin.fn _) = _; rw [f.commH, g.commH]
  commF v := by show g.toLin.fn (f.toLin.fn _) = _; rw [f.commF, g.commF]

/-! Operators on the Verma module `ℚ[X]` (basis `X^k = F^k v0`). -/

noncomputable def opF : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := X * p
  map_add' p q := mul_add X p q
  map_smul' r p := mul_smul_comm r X p

noncomputable def opH (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (n : ℚ) • LinearMap.id - (2 : ℚ) • (opF ∘ₗ derivative)

noncomputable def opE (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (n : ℚ) • derivative - (opF ∘ₗ derivative ∘ₗ derivative)

theorem opF_apply (p : ℚ[X]) : opF p = X * p := rfl

theorem opH_apply (n : ℕ) (p : ℚ[X]) : opH n p = (n : ℚ) • p - (2 : ℚ) • (X * derivative p) := rfl

theorem opE_apply (n : ℕ) (p : ℚ[X]) :
    opE n p = (n : ℚ) • derivative p - X * derivative (derivative p) := rfl

theorem coeff_opH (n : ℕ) (p : ℚ[X]) (j : ℕ) :
    (opH n p).coeff j = ((n : ℚ) - 2 * (j : ℚ)) * p.coeff j := by
  rw [opH_apply, coeff_sub, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul]
  rcases j with _ | j
  · rw [coeff_X_mul_zero]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_opE (n : ℕ) (p : ℚ[X]) (j : ℕ) :
    (opE n p).coeff j = ((j : ℚ) + 1) * ((n : ℚ) - (j : ℚ)) * p.coeff (j + 1) := by
  rw [opE_apply, coeff_sub, coeff_smul, smul_eq_mul]
  rcases j with _ | j
  · rw [coeff_X_mul_zero, coeff_derivative]; push_cast; ring
  · rw [coeff_X_mul, coeff_derivative, coeff_derivative, coeff_derivative]; push_cast; ring

theorem brHE (n : ℕ) (v : ℚ[X]) : opH n (opE n v) - opE n (opH n v) = (2 : ℚ) • opE n v := by
  ext j
  simp only [coeff_sub, coeff_smul, coeff_opH, coeff_opE, smul_eq_mul]
  push_cast; ring

theorem brHF (n : ℕ) (v : ℚ[X]) : opH n (opF v) - opF (opH n v) = (-2 : ℚ) • opF v := by
  ext j
  simp only [coeff_sub, coeff_smul, coeff_opH, opF_apply, smul_eq_mul]
  rcases j with _ | j
  · simp only [coeff_X_mul_zero]; ring
  · simp only [coeff_X_mul, coeff_opH]; push_cast; ring

theorem brEF (n : ℕ) (v : ℚ[X]) : opE n (opF v) - opF (opE n v) = opH n v := by
  ext j
  simp only [coeff_sub, coeff_opH, coeff_opE, opF_apply]
  rcases j with _ | j
  · simp only [coeff_X_mul_zero, coeff_X_mul]; push_cast; ring
  · simp only [coeff_X_mul, coeff_opE]; push_cast; ring

noncomputable abbrev Vm (n : ℕ) : Sl2Mod where
  V := ofMod ℚ[X]
  actE := ofLin (opE n)
  actH := ofLin (opH n)
  actF := ofLin opF
  bracket_HE v := by
    show opH n (opE n v) + -(opE n (opH n v)) = (2 : ℚ) • opE n v
    rw [← sub_eq_add_neg]; exact brHE n v
  bracket_HF v := by
    show opH n (opF v) + -(opF (opH n v)) = (-2 : ℚ) • opF v
    rw [← sub_eq_add_neg]; exact brHF n v
  bracket_EF v := by
    show opE n (opF v) + -(opF (opE n v)) = opH n v
    rw [← sub_eq_add_neg]; exact brEF n v

/-! Truncation and the irreducible quotient `L = degreeLT ℚ (n+1)`. -/

noncomputable def truncL (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := ∑ k ∈ Finset.range (n + 1), monomial k (p.coeff k)
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' r p := by simp [Finset.smul_sum, smul_monomial]

theorem coeff_truncL (n : ℕ) (p : ℚ[X]) (j : ℕ) :
    (truncL n p).coeff j = if j ≤ n then p.coeff j else 0 := by
  show (∑ k ∈ Finset.range (n + 1), monomial k (p.coeff k)).coeff j = _
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem memL_iff {n : ℕ} {p : ℚ[X]} :
    p ∈ degreeLT ℚ (n + 1) ↔ ∀ m, n < m → p.coeff m = 0 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  constructor
  · intro h m hm; exact h m (by omega)
  · intro h m hm; exact h m (by omega)

theorem truncL_mem (n : ℕ) (p : ℚ[X]) : truncL n p ∈ degreeLT ℚ (n + 1) := by
  rw [memL_iff]; intro m hm; rw [coeff_truncL, if_neg (by omega)]

theorem trunc_of_mem {n : ℕ} {p : ℚ[X]} (hp : p ∈ degreeLT ℚ (n + 1)) : truncL n p = p := by
  ext j; rw [coeff_truncL]
  split_ifs with h
  · rfl
  · exact (memL_iff.mp hp j (by omega)).symm

theorem opE_mem (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) : opE n p ∈ degreeLT ℚ (n + 1) := by
  rw [memL_iff] at *; intro m hm; rw [coeff_opE, hp (m + 1) (by omega), mul_zero]

theorem opH_mem (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) : opH n p ∈ degreeLT ℚ (n + 1) := by
  rw [memL_iff] at *; intro m hm; rw [coeff_opH, hp m hm, mul_zero]

theorem trunc_E (n : ℕ) (p : ℚ[X]) : truncL n (opE n p) = opE n (truncL n p) := by
  ext j
  simp only [coeff_truncL, coeff_opE]
  by_cases h1 : j + 1 ≤ n
  · rw [if_pos (by omega), if_pos h1]
  · by_cases h2 : j ≤ n
    · have : j = n := by omega
      subst this; simp
    · rw [if_neg h2, if_neg h1]; ring

theorem trunc_H (n : ℕ) (p : ℚ[X]) : truncL n (opH n p) = opH n (truncL n p) := by
  ext j
  simp only [coeff_truncL, coeff_opH]
  split_ifs <;> ring

theorem trunc_F (n : ℕ) (p : ℚ[X]) : truncL n (X * truncL n p) = truncL n (X * p) := by
  ext j
  simp only [coeff_truncL]
  split_ifs with h
  · rcases j with _ | j
    · simp only [coeff_X_mul_zero]
    · rw [coeff_X_mul, coeff_X_mul, coeff_truncL, if_pos (by omega)]
  · rfl

noncomputable def LE (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] degreeLT ℚ (n + 1) :=
  (opE n).restrict (fun p hp => opE_mem n p hp)

noncomputable def LH (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] degreeLT ℚ (n + 1) :=
  (opH n).restrict (fun p hp => opH_mem n p hp)

noncomputable def LF (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] degreeLT ℚ (n + 1) :=
  (truncL n ∘ₗ opF).restrict (fun p _ => truncL_mem n _)

theorem coe_LE (n : ℕ) (v : degreeLT ℚ (n + 1)) : ((LE n v : degreeLT ℚ (n + 1)) : ℚ[X]) = opE n v.1 :=
  LinearMap.coe_restrict_apply _ _

theorem coe_LH (n : ℕ) (v : degreeLT ℚ (n + 1)) : ((LH n v : degreeLT ℚ (n + 1)) : ℚ[X]) = opH n v.1 :=
  LinearMap.coe_restrict_apply _ _

theorem coe_LF (n : ℕ) (v : degreeLT ℚ (n + 1)) :
    ((LF n v : degreeLT ℚ (n + 1)) : ℚ[X]) = truncL n (X * v.1) := by
  rw [LF, LinearMap.coe_restrict_apply, LinearMap.comp_apply, opF_apply]

noncomputable abbrev Lm (n : ℕ) : Sl2Mod where
  V := ofMod (degreeLT ℚ (n + 1))
  actE := ofLin (LE n)
  actH := ofLin (LH n)
  actF := ofLin (LF n)
  bracket_HE v := by
    show LH n (LE n v) + -(LE n (LH n v)) = (2 : ℚ) • LE n v
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul, coe_LE, coe_LH]
    rw [← sub_eq_add_neg]; exact brHE n v.1
  bracket_HF v := by
    show LH n (LF n v) + -(LF n (LH n v)) = (-2 : ℚ) • LF n v
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul, coe_LF, coe_LH]
    rw [← sub_eq_add_neg, ← trunc_H, ← map_sub, ← map_smul]
    congr 1
    exact brHF n v.1
  bracket_EF v := by
    show LE n (LF n v) + -(LF n (LE n v)) = LH n v
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_neg, coe_LE, coe_LF, coe_LH]
    rw [← sub_eq_add_neg, ← trunc_E, ← map_sub]
    have := brEF n v.1
    rw [opF_apply, opF_apply] at this
    rw [this, trunc_H, trunc_of_mem v.2]

noncomputable def piH (n : ℕ) : Sl2Hom (Vm n) (Lm n) where
  toLin :=
    { fn := fun x => (⟨truncL n x, truncL_mem n x⟩ : degreeLT ℚ (n + 1))
      map_zero := by apply Subtype.ext; exact map_zero (truncL n)
      map_add := fun x y => by apply Subtype.ext; exact map_add (truncL n) x y
      map_smul := fun r x => by apply Subtype.ext; exact map_smul (truncL n) r x }
  commE v := by apply Subtype.ext; exact trunc_E n v
  commH v := by apply Subtype.ext; exact trunc_H n v
  commF v := by apply Subtype.ext; exact (trunc_F n v).symm

theorem pi_val (n : ℕ) (v : degreeLT ℚ (n + 1)) : (piH n).toLin.fn v.1 = v :=
  Subtype.ext (trunc_of_mem v.2)

/-! Maximality: a submodule containing a vector with a nonzero coefficient of index `≤ n`
is everything. -/

theorem coeff_iterE (n : ℕ) (m : ℕ) : ∀ (z : ℚ[X]) (j : ℕ), ((opE n)^[m] z).coeff j =
    (∏ i ∈ Finset.range m, (((j + i : ℕ) : ℚ) + 1) * ((n : ℚ) - ((j + i : ℕ) : ℚ))) *
      z.coeff (j + m) := by
  induction m with
  | zero => intro z j; simp
  | succ m ih =>
    intro z j
    rw [Function.iterate_succ_apply, ih, coeff_opE, Finset.prod_range_succ]
    rw [show j + (m + 1) = j + m + 1 from rfl]
    ring

noncomputable def hop (n : ℕ) : ℕ → ℚ[X] → ℚ[X]
  | 0, z => z
  | K + 1, z => opH n (hop n K z) + (-((n : ℚ) - 2 * ((K : ℚ) + 1))) • hop n K z

theorem coeff_hop (n : ℕ) (K : ℕ) (z : ℚ[X]) (j : ℕ) :
    (hop n K z).coeff j = (∏ k ∈ Finset.range K, (2 * ((k : ℚ) + 1) - 2 * (j : ℚ))) * z.coeff j := by
  induction K with
  | zero => simp [hop]
  | succ K ih =>
    simp only [hop, coeff_add, coeff_smul, coeff_opH, ih, smul_eq_mul, Finset.prod_range_succ]
    ring

theorem hop_eq (n : ℕ) (K : ℕ) (z : ℚ[X]) (hz : z.natDegree ≤ K) :
    hop n K z = C ((∏ k ∈ Finset.range K, (2 * ((k : ℚ) + 1))) * z.coeff 0) := by
  ext j
  rw [coeff_hop, coeff_C]
  rcases j with _ | j
  · simp
  · rw [if_neg (by omega)]
    by_cases hj : j < K
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by push_cast; ring), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem full (n : ℕ) (S : Sl2Submod (Vm n)) (x : ℚ[X]) (hx : S.P x) (m : ℕ) (hm : m ≤ n)
    (hxm : x.coeff m ≠ 0) : ∀ y, S.P y := by
  have hiter : ∀ k (z : ℚ[X]), S.P z → S.P ((opE n)^[k] z) := by
    intro k
    induction k with
    | zero => intro z hz; exact hz
    | succ k ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact S.actE_mem _ (ih z hz)
  have hhop : ∀ K (z : ℚ[X]), S.P z → S.P (hop n K z) := by
    intro K
    induction K with
    | zero => intro z hz; exact hz
    | succ K ih =>
      intro z hz
      exact S.add_mem _ _ (S.actH_mem _ (ih z hz)) (S.smul_mem _ _ (ih z hz))
  set z := (opE n)^[m] x with hzdef
  have hzS : S.P z := hiter m x hx
  have hz0 : z.coeff 0 ≠ 0 := by
    rw [hzdef, coeff_iterE]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => ?_) (by simpa using hxm)
    have := Finset.mem_range.mp hi
    refine mul_ne_zero (by positivity) (sub_ne_zero.mpr ?_)
    intro h
    have h' : (n : ℚ) = ((0 + i : ℕ) : ℚ) := h
    have h'' : n = 0 + i := by exact_mod_cast h'
    omega
  have hw := hhop z.natDegree z hzS
  rw [hop_eq n _ z le_rfl] at hw
  set c := (∏ k ∈ Finset.range z.natDegree, (2 * ((k : ℚ) + 1))) * z.coeff 0 with hcdef
  have hc : c ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => by positivity) hz0
  have h1 : S.P 1 := by
    have := S.smul_mem c⁻¹ _ hw
    convert this using 1
    show (1 : ℚ[X]) = c⁻¹ • C c
    rw [smul_C, smul_eq_mul, inv_mul_cancel₀ hc, C_1]
  have hXk : ∀ k, S.P (X ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact h1
    | succ k ih =>
      have := S.actF_mem _ ih
      convert this using 1
      show X ^ (k + 1) = X * X ^ k
      ring
  intro y
  induction y using Polynomial.induction_on' with
  | add p q hp hq => exact S.add_mem _ _ hp hq
  | monomial k a =>
    have := S.smul_mem a _ (hXk k)
    convert this using 1
    show monomial k a = a • X ^ k
    rw [smul_X_eq_monomial]

theorem exists_coeff_of_pi_ne (n : ℕ) (x : ℚ[X]) (h : (piH n).toLin.fn x ≠ (Lm n).V.zero) :
    ∃ m ≤ n, x.coeff m ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply h
  apply Subtype.ext
  show truncL n x = 0
  ext j
  rw [coeff_truncL, coeff_zero]
  split_ifs with hj
  · exact hall j hj
  · rfl

theorem exists_coeff_of_ne (n : ℕ) (v : degreeLT ℚ (n + 1)) (hv : v ≠ 0) :
    ∃ m ≤ n, (v : ℚ[X]).coeff m ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hv
  apply Subtype.ext
  show (v : ℚ[X]) = 0
  ext j
  rw [coeff_zero]
  by_cases hj : j ≤ n
  · exact hall j hj
  · exact memL_iff.mp v.2 j (by omega)

theorem pi1_ne (n : ℕ) : (piH n).toLin.fn 1 ≠ (Lm n).V.zero := by
  intro h
  have := congrArg (fun z : degreeLT ℚ (n + 1) => (z : ℚ[X]).coeff 0) h
  have h2 : (truncL n 1).coeff 0 = (0 : ℚ[X]).coeff 0 := this
  rw [coeff_truncL] at h2
  simp at h2

/-! The Verma universal property. -/

abbrev acg (W : QVec) : AddCommGroup W.Carrier :=
  letI : Add W.Carrier := ⟨W.add⟩
  letI : Zero W.Carrier := ⟨W.zero⟩
  letI : Neg W.Carrier := ⟨W.neg⟩
  { add_assoc := W.add_assoc
    zero_add := W.zero_add
    add_zero := W.add_zero
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := W.add_left_neg
    add_comm := W.add_comm }

theorem opH_mono (n k : ℕ) (a : ℚ) : opH n (monomial k a) = monomial k (((n : ℚ) - 2 * k) * a) := by
  ext j
  rw [coeff_opH, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; ring
  · ring

theorem opE_mono0 (n : ℕ) (a : ℚ) : opE n (monomial 0 a) = 0 := by
  ext j
  rw [coeff_opE, coeff_monomial, coeff_zero, if_neg (by omega), mul_zero]

theorem opE_mono (n k : ℕ) (a : ℚ) :
    opE n (monomial (k + 1) a) = monomial k ((((k : ℚ) + 1) * ((n : ℚ) - k)) * a) := by
  ext j
  rw [coeff_opE, coeff_monomial, coeff_monomial]
  by_cases h : k = j
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (by omega), if_neg h, mul_zero]

theorem verma (n : ℕ) (W : Sl2Mod) (w : BPlusHWVec W n) :
    ∃ f : Sl2Hom (Vm n) W, f.toLin.fn 1 = w.vec ∧
      ∀ g : Sl2Hom (Vm n) W, g.toLin.fn 1 = w.vec → g = f := by
  letI i1 : AddCommGroup W.V.Carrier := acg W.V
  letI i2 : Module ℚ W.V.Carrier :=
    { smul := W.V.smul
      one_smul := W.V.one_smul
      mul_smul := W.V.mul_smul
      smul_zero := W.V.smul_zero
      smul_add := W.V.smul_add
      add_smul := W.V.add_smul
      zero_smul := W.V.zero_smul }
  let Fe : Module.End ℚ W.V.Carrier :=
    { toFun := W.actF.fn, map_add' := W.actF.map_add, map_smul' := W.actF.map_smul }
  let He : Module.End ℚ W.V.Carrier :=
    { toFun := W.actH.fn, map_add' := W.actH.map_add, map_smul' := W.actH.map_smul }
  let Ee : Module.End ℚ W.V.Carrier :=
    { toFun := W.actE.fn, map_add' := W.actE.map_add, map_smul' := W.actE.map_smul }
  have hHF : ∀ v, He (Fe v) = Fe (He v) + (-2 : ℚ) • Fe v := by
    intro v
    have h : He (Fe v) + -(Fe (He v)) = (-2 : ℚ) • Fe v := W.bracket_HF v
    rw [← h]; abel
  have hEF : ∀ v, Ee (Fe v) = Fe (Ee v) + He v := by
    intro v
    have h : Ee (Fe v) + -(Fe (Ee v)) = He v := W.bracket_EF v
    rw [← h]; abel
  have hpow : ∀ k v, (Fe ^ (k + 1)) v = Fe ((Fe ^ k) v) := by
    intro k v; rw [pow_succ', Module.End.mul_apply]
  have hw0 : He w.vec = (n : ℚ) • w.vec := w.wtH
  have hwE : Ee w.vec = 0 := w.annE
  have hwt : ∀ k : ℕ, He ((Fe ^ k) w.vec) = ((n : ℚ) - 2 * (k : ℚ)) • (Fe ^ k) w.vec := by
    intro k
    induction k with
    | zero => rw [pow_zero, Module.End.one_apply, hw0]; simp
    | succ k ih =>
      rw [hpow, hHF, ih, map_smul, ← add_smul]
      congr 1; push_cast; ring
  have hlow : ∀ k : ℕ, Ee ((Fe ^ (k + 1)) w.vec) =
      (((k : ℚ) + 1) * ((n : ℚ) - k)) • (Fe ^ k) w.vec := by
    intro k
    induction k with
    | zero =>
      rw [hpow, pow_zero, Module.End.one_apply, hEF, hwE, map_zero, hw0, zero_add]
      congr 1; push_cast; ring
    | succ k ih =>
      rw [hpow, hEF, ih, map_smul, ← hpow, hwt, ← add_smul]
      congr 1; push_cast; ring
  have hmono : ∀ (k : ℕ) (a : ℚ), (aeval Fe (monomial k a : ℚ[X])) w.vec = a • (Fe ^ k) w.vec := by
    intro k a
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
  let f : Sl2Hom (Vm n) W :=
    { toLin :=
        { fn := fun p => (aeval Fe p) w.vec
          map_zero := by
            show (aeval Fe (0 : ℚ[X])) w.vec = 0
            simp
          map_add := fun x y => by
            show (aeval Fe (x + y)) w.vec = (aeval Fe x) w.vec + (aeval Fe y) w.vec
            simp [map_add]
          map_smul := fun r x => by
            show (aeval Fe (r • x)) w.vec = r • (aeval Fe x) w.vec
            simp [map_smul] }
      commE := fun v => by
        show (aeval Fe (opE n v)) w.vec = Ee ((aeval Fe v) w.vec)
        induction v using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add (aeval Fe) p q, LinearMap.add_apply, map_add]
        | monomial k a =>
          rcases k with _ | k
          · rw [opE_mono0, map_zero, LinearMap.zero_apply, hmono, map_smul, pow_zero,
              Module.End.one_apply, hwE, smul_zero]
          · rw [opE_mono, hmono, hmono, map_smul, hlow, smul_smul, mul_comm]
      commH := fun v => by
        show (aeval Fe (opH n v)) w.vec = He ((aeval Fe v) w.vec)
        induction v using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add, map_add, LinearMap.add_apply, hp, hq, map_add (aeval Fe) p q, LinearMap.add_apply, map_add]
        | monomial k a =>
          rw [opH_mono, hmono, hmono, map_smul, hwt, smul_smul, mul_comm]
      commF := fun v => by
        show (aeval Fe (X * v)) w.vec = Fe ((aeval Fe v) w.vec)
        rw [map_mul, aeval_X, Module.End.mul_apply] }
  refine ⟨f, ?_, ?_⟩
  · show (aeval Fe (1 : ℚ[X])) w.vec = w.vec
    simp
  · intro g hg
    apply sl2hom_ext
    intro p
    show g.toLin.fn p = (aeval Fe p) w.vec
    have hgX : ∀ k : ℕ, g.toLin.fn (X ^ k) = (Fe ^ k) w.vec := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Module.End.one_apply]; exact hg
      | succ k ih =>
        have h := g.commF (X ^ k)
        have h' : g.toLin.fn (X * X ^ k) = Fe (g.toLin.fn (X ^ k)) := h
        rw [pow_succ', h', ih, hpow]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : g.toLin.fn (p + q) = g.toLin.fn p + g.toLin.fn q := g.toLin.map_add p q
      rw [h, hp, hq, map_add, LinearMap.add_apply]
    | monomial k a =>
      rw [← smul_X_eq_monomial]
      have h : g.toLin.fn (a • X ^ k) = a • g.toLin.fn (X ^ k) := g.toLin.map_smul a (X ^ k)
      rw [h, hgX, map_smul, LinearMap.smul_apply, aeval_X_pow]

/-! Shapovalov form and the embedding of `L` into `V^tau`. -/

def beta (n k : ℕ) : ℚ := ∏ i ∈ Finset.range k, (((i : ℚ) + 1) * ((n : ℚ) - i))

theorem beta_succ (n k : ℕ) : beta n (k + 1) = beta n k * (((k : ℚ) + 1) * ((n : ℚ) - k)) := by
  unfold beta; rw [Finset.prod_range_succ]

theorem beta_ne (n k : ℕ) (hk : k ≤ n) : beta n k ≠ 0 := by
  unfold beta
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  have := Finset.mem_range.mp hi
  refine mul_ne_zero (by positivity) (sub_ne_zero.mpr ?_)
  intro h
  have h'' : n = i := by exact_mod_cast h
  omega

noncomputable def embFun (n : ℕ) (z : ℚ[X]) : QLinMap (Vm n).V qVecRat where
  fn y := ∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * (y : ℚ[X]).coeff k
  map_zero := by
    show ∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * (0 : ℚ[X]).coeff k = 0
    simp
  map_add x y := by
    show ∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * (x + y).coeff k =
      (∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * x.coeff k) +
      (∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * y.coeff k)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [coeff_add]; ring
  map_smul r x := by
    show ∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * (r • x).coeff k =
      r * (∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * x.coeff k)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [coeff_smul, smul_eq_mul]; ring

theorem embFun_X (n : ℕ) (z : ℚ[X]) (i : ℕ) (hi : i ≤ n) :
    (embFun n z).fn (X ^ i) = beta n i * z.coeff i := by
  show ∑ k ∈ Finset.range (n + 1), beta n k * z.coeff k * (X ^ i : ℚ[X]).coeff k = _
  simp only [coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (by omega))]

noncomputable def embL (n : ℕ) : Sl2Hom (Lm n) (tauDual (Vm n)) where
  toLin :=
    { fn := fun (z : degreeLT ℚ (n + 1)) => embFun n (z : ℚ[X])
      map_zero := by
        apply qlin_ext; intro y
        show ∑ k ∈ Finset.range (n + 1), beta n k * (0 : ℚ[X]).coeff k * (y : ℚ[X]).coeff k = 0
        simp
      map_add := fun x y => by
        apply qlin_ext; intro v
        show ∑ k ∈ Finset.range (n + 1), beta n k * ((x : ℚ[X]) + y).coeff k * (v : ℚ[X]).coeff k =
          (∑ k ∈ Finset.range (n + 1), beta n k * (x : ℚ[X]).coeff k * (v : ℚ[X]).coeff k) +
          (∑ k ∈ Finset.range (n + 1), beta n k * (y : ℚ[X]).coeff k * (v : ℚ[X]).coeff k)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [coeff_add]; ring
      map_smul := fun r x => by
        apply qlin_ext; intro v
        show ∑ k ∈ Finset.range (n + 1), beta n k * (r • (x : ℚ[X])).coeff k * (v : ℚ[X]).coeff k =
          r * (∑ k ∈ Finset.range (n + 1), beta n k * (x : ℚ[X]).coeff k * (v : ℚ[X]).coeff k)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [coeff_smul, smul_eq_mul]; ring }
  commE z := by
    apply qlin_ext; intro y
    show (embFun n ((LE n z : degreeLT ℚ (n + 1)) : ℚ[X])).fn y = (embFun n (z : ℚ[X])).fn (X * y)
    rw [coe_LE]
    show ∑ k ∈ Finset.range (n + 1), beta n k * (opE n (z : ℚ[X])).coeff k * (y : ℚ[X]).coeff k =
      ∑ k ∈ Finset.range (n + 1), beta n k * (z : ℚ[X]).coeff k * (X * (y : ℚ[X])).coeff k
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [coeff_opE, coeff_X_mul, coeff_X_mul_zero, sub_self, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [beta_succ]; ring
  commH z := by
    apply qlin_ext; intro y
    show (embFun n ((LH n z : degreeLT ℚ (n + 1)) : ℚ[X])).fn y = (embFun n (z : ℚ[X])).fn (opH n y)
    rw [coe_LH]
    show ∑ k ∈ Finset.range (n + 1), beta n k * (opH n (z : ℚ[X])).coeff k * (y : ℚ[X]).coeff k =
      ∑ k ∈ Finset.range (n + 1), beta n k * (z : ℚ[X]).coeff k * (opH n (y : ℚ[X])).coeff k
    simp only [coeff_opH]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  commF z := by
    apply qlin_ext; intro y
    show (embFun n ((LF n z : degreeLT ℚ (n + 1)) : ℚ[X])).fn y = (embFun n (z : ℚ[X])).fn (opE n y)
    rw [coe_LF]
    show ∑ k ∈ Finset.range (n + 1), beta n k * (truncL n (X * (z : ℚ[X]))).coeff k * (y : ℚ[X]).coeff k =
      ∑ k ∈ Finset.range (n + 1), beta n k * (z : ℚ[X]).coeff k * (opE n (y : ℚ[X])).coeff k
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : (truncL n (X * (z : ℚ[X]))).coeff 0 = 0 := by
      rw [coeff_truncL]; simp
    rw [h0]
    simp only [coeff_opE, sub_self, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [coeff_truncL, if_pos (by omega), coeff_X_mul, beta_succ]
    ring

theorem embL_inj (n : ℕ) (z1 z2 : degreeLT ℚ (n + 1))
    (h : (embL n).toLin.fn z1 = (embL n).toLin.fn z2) : z1 = z2 := by
  apply Subtype.ext
  ext i
  by_cases hi : i ≤ n
  · have h1 := congrArg (fun f : QLinMap (Vm n).V qVecRat => f.fn (X ^ i)) h
    have h2 : (embFun n (z1 : ℚ[X])).fn (X ^ i) = (embFun n (z2 : ℚ[X])).fn (X ^ i) := h1
    rw [embFun_X n _ i hi, embFun_X n _ i hi] at h2
    exact mul_left_cancel₀ (beta_ne n i hi) h2
  · rw [memL_iff.mp z1.2 i (by omega), memL_iff.mp z2.2 i (by omega)]

/-! Polynomial bookkeeping for sections. -/

theorem ratPow_eq (r : ℚ) (k : ℕ) : ratPow r k = r ^ k := by
  induction k with
  | zero => simp [ratPow]
  | succ k ih => show r * ratPow r k = r ^ (k + 1); rw [ih, pow_succ]; ring

noncomputable def toPoly (fa fb fc fd : ℚ[X]) : Poly4 → ℚ[X]
  | [] => 0
  | m :: l => C m.2.2.2.2 * fa ^ m.1 * fb ^ m.2.1 * fc ^ m.2.2.1 * fd ^ m.2.2.2.1 + toPoly fa fb fc fd l

theorem evalPoly4_cons (m : ℕ × ℕ × ℕ × ℕ × ℚ) (l : Poly4) (a b c d : ℚ) :
    evalPoly4 (m :: l) a b c d =
      m.2.2.2.2 * ratPow a m.1 * ratPow b m.2.1 * ratPow c m.2.2.1 * ratPow d m.2.2.2.1 +
        evalPoly4 l a b c d := rfl

theorem eval_toPoly (fa fb fc fd : ℚ[X]) (P : Poly4) (s : ℚ) :
    (toPoly fa fb fc fd P).eval s = evalPoly4 P (fa.eval s) (fb.eval s) (fc.eval s) (fd.eval s) := by
  induction P with
  | nil => simp [toPoly, evalPoly4]
  | cons m l ih =>
    rw [toPoly, evalPoly4_cons, eval_add, ih]
    simp only [eval_mul, eval_pow, eval_C, ratPow_eq]

def secAux (n : ℕ) (q : ℚ[X]) : ℕ → Poly4
  | 0 => []
  | m + 1 => (0, m, 0, n - m, q.coeff m) :: secAux n q m

theorem evalAux (n : ℕ) (q : ℚ[X]) (m : ℕ) (a b c d : ℚ) :
    evalPoly4 (secAux n q m) a b c d = ∑ k ∈ Finset.range m, q.coeff k * b ^ k * d ^ (n - k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [secAux, evalPoly4_cons, ih, Finset.sum_range_succ]
    simp only [ratPow_eq, pow_zero]
    ring

noncomputable def evalSec (n : ℕ) (y : degreeLT ℚ (n + 1)) (g : SL2) : ℚ :=
  evalPoly4 (secAux n (y : ℚ[X]) (n + 1)) g.a g.b g.c g.d

theorem evalSec_eq (n : ℕ) (y : degreeLT ℚ (n + 1)) (g : SL2) :
    evalSec n y g = ∑ k ∈ Finset.range (n + 1), (y : ℚ[X]).coeff k * g.b ^ k * g.d ^ (n - k) :=
  evalAux n _ _ _ _ _ _

theorem natDeg_lt (n : ℕ) (y : degreeLT ℚ (n + 1)) : (y : ℚ[X]).natDegree < n + 1 := by
  have : (y : ℚ[X]).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => memL_iff.mp y.2 m hm)
  omega

theorem sl2_ext {g h : SL2} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) :
    g = h := by
  rcases g with ⟨a, b, c, d, e⟩
  rcases h with ⟨a', b', c', d', e'⟩
  simp only at ha hb hc hd
  subst ha hb hc hd
  rfl

def sU (s : ℚ) : SL2 := ⟨1, s, 0, 1, by ring⟩
def sW (s : ℚ) : SL2 := ⟨0, 1, -1, s, by ring⟩
def sL (s : ℚ) : SL2 := ⟨1, 0, s, 1, by ring⟩
def sV (s : ℚ) : SL2 := ⟨s, -1, 1, 0, by ring⟩

theorem evalSec_inj (n : ℕ) (y1 y2 : degreeLT ℚ (n + 1)) (h : evalSec n y1 = evalSec n y2) :
    y1 = y2 := by
  apply Subtype.ext
  apply Polynomial.funext
  intro s
  have h1 := congrFun h (sU s)
  rw [evalSec_eq, evalSec_eq] at h1
  rw [eval_eq_sum_range' (natDeg_lt n y1), eval_eq_sum_range' (natDeg_lt n y2)]
  simpa [sU] using h1

theorem eval_reflect' (x : ℚ) (hx : x ≠ 0) (N : ℕ) (f : ℚ[X]) (hf : f.natDegree ≤ N) :
    (reflect N f).eval x = x ^ N * f.eval x⁻¹ := by
  letI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (RingHom.id ℚ) x⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  have h' : eval x (reflect N f) * x⁻¹ ^ N = eval x⁻¹ f := h
  rw [← h', mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow, mul_one]

theorem lemA (n : ℕ) (p h : ℚ[X]) (H : ∀ x : ℚ, x ≠ 0 → p.eval x = x ^ n * h.eval x⁻¹) :
    p.natDegree ≤ n ∧ h.coeff 0 = p.coeff n := by
  set D := h.natDegree with hD
  have hQ : X ^ D * p = X ^ n * reflect D h := by
    have h1 : (X ^ D * p - X ^ n * reflect D h) * X = 0 := by
      apply Polynomial.funext
      intro x
      rw [eval_zero]
      by_cases hx : x = 0
      · simp [hx]
      · rw [eval_mul, eval_sub, eval_mul, eval_mul, eval_pow, eval_pow, eval_X,
          eval_reflect' x hx D h le_rfl, H x hx]
        ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact sub_eq_zero.mp h2
    · exact absurd h2 X_ne_zero
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have e1 := congrArg (fun q => q.coeff (k + D)) hQ
    simp only [coeff_X_pow_mul] at e1
    rw [e1, show k + D = (k + D - n) + n by omega, coeff_X_pow_mul, coeff_reflect,
      revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have e1 := congrArg (fun q => q.coeff (n + D)) hQ
    simp only [coeff_X_pow_mul] at e1
    rw [add_comm n D, coeff_X_pow_mul, coeff_reflect, revAt_le le_rfl, Nat.sub_self] at e1
    exact e1.symm

theorem lemB (n : ℕ) (p q : ℚ[X]) (hn : 1 ≤ n)
    (H : ∀ c : ℚ, c ≠ 0 → p.eval c = (c ^ n)⁻¹ * q.eval c⁻¹) : p = 0 ∧ q = 0 := by
  set D := q.natDegree with hD
  have hQ : X ^ (n + D) * p = reflect D q := by
    have h1 : (X ^ (n + D) * p - reflect D q) * X = 0 := by
      apply Polynomial.funext
      intro x
      rw [eval_zero]
      by_cases hx : x = 0
      · simp [hx]
      · rw [eval_mul, eval_sub, eval_mul, eval_pow, eval_X, eval_reflect' x hx D q le_rfl, H x hx]
        rw [pow_add]
        field_simp
        ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact sub_eq_zero.mp h2
    · exact absurd h2 X_ne_zero
  have hq : q = 0 := by
    ext j
    rw [coeff_zero]
    by_cases hj : j ≤ D
    · have e1 := congrArg (fun r => r.coeff (D - j)) hQ
      simp only [coeff_reflect, revAt_le (Nat.sub_le D j), Nat.sub_sub_self hj] at e1
      rw [← e1, coeff_X_pow_mul', if_neg (by omega)]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, hq⟩
  rw [hq, reflect_zero] at hQ
  rcases mul_eq_zero.mp hQ with h | h
  · exact absurd h (pow_ne_zero _ X_ne_zero)
  · exact h

theorem decomp1 (g : SL2) (hd : g.d ≠ 0) :
    g = SL2.mul (sU (g.b / g.d)) (bMinus g.d⁻¹ (inv_ne_zero hd) g.c) := by
  have e := g.det_eq
  have hdd : g.d * g.d⁻¹ = 1 := mul_inv_cancel₀ hd
  apply sl2_ext <;> simp only [SL2.mul, sU, bMinus, inv_inv]
  · linear_combination g.d⁻¹ * e - g.a * hdd
  · linear_combination (-g.b) * hdd
  · ring
  · ring

theorem decomp2 (g : SL2) (hb : g.b ≠ 0) :
    g = SL2.mul (sW (g.d / g.b)) (bMinus g.b⁻¹ (inv_ne_zero hb) g.a) := by
  have e := g.det_eq
  have hbb : g.b * g.b⁻¹ = 1 := mul_inv_cancel₀ hb
  apply sl2_ext <;> simp only [SL2.mul, sW, bMinus, inv_inv]
  · ring
  · ring
  · linear_combination (-g.b⁻¹) * e - g.c * hbb
  · linear_combination (-g.d) * hbb

theorem decompP1 (g : SL2) (ha : g.a ≠ 0) :
    g = SL2.mul (sL (g.c / g.a)) (bPlus g.a ha g.b) := by
  have e := g.det_eq
  have haa : g.a * g.a⁻¹ = 1 := mul_inv_cancel₀ ha
  apply sl2_ext <;> simp only [SL2.mul, sL, bPlus]
  · ring
  · ring
  · linear_combination (-g.c) * haa
  · linear_combination g.a⁻¹ * e - g.d * haa

theorem decompP2 (g : SL2) (hc : g.c ≠ 0) :
    g = SL2.mul (sV (g.a / g.c)) (bPlus g.c hc g.d) := by
  have e := g.det_eq
  have hcc : g.c * g.c⁻¹ = 1 := mul_inv_cancel₀ hc
  apply sl2_ext <;> simp only [SL2.mul, sV, bPlus]
  · linear_combination (-g.a) * hcc
  · linear_combination (-g.c⁻¹) * e - g.b * hcc
  · ring
  · ring

theorem sec_minus (n : ℕ) (y : degreeLT ℚ (n + 1)) : IsBorelWeilSectionMinus n (evalSec n y) := by
  refine ⟨⟨secAux n (y : ℚ[X]) (n + 1), fun g => rfl⟩, ?_⟩
  intro g t ht u
  rw [evalSec_eq, evalSec_eq, ratPow_eq, Finset.mul_sum]
  simp only [SL2.mul, bMinus, mul_zero, zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, pow_add, mul_pow, mul_pow, inv_pow, inv_pow, mul_inv]
  ring

theorem sec_char (n : ℕ) (F : SL2 → ℚ) (hF : IsBorelWeilSectionMinus n F) :
    ∃ y : degreeLT ℚ (n + 1), evalSec n y = F := by
  obtain ⟨⟨P, hP⟩, heq⟩ := hF
  have hD1 : ∀ g : SL2, g.d ≠ 0 → F g = g.d ^ n * F (sU (g.b / g.d)) := by
    intro g hd
    conv_lhs => rw [decomp1 g hd]
    rw [heq, ratPow_eq, inv_pow, inv_inv]
  have hD2 : ∀ g : SL2, g.b ≠ 0 → F g = g.b ^ n * F (sW (g.d / g.b)) := by
    intro g hb
    conv_lhs => rw [decomp2 g hb]
    rw [heq, ratPow_eq, inv_pow, inv_inv]
  set p := toPoly 1 X 0 1 P with hpdef
  set h := toPoly 0 1 (-1) X P with hhdef
  have hp : ∀ s, p.eval s = F (sU s) := by
    intro s; rw [hpdef, eval_toPoly, hP]; simp [sU]
  have hh : ∀ s, h.eval s = F (sW s) := by
    intro s; rw [hhdef, eval_toPoly, hP]; simp [sW]
  have hrel : ∀ x : ℚ, x ≠ 0 → p.eval x = x ^ n * h.eval x⁻¹ := by
    intro x hx
    rw [hp, hh, hD2 (sU x) (by simpa [sU] using hx)]
    simp [sU]
  obtain ⟨hdeg, h0⟩ := lemA n p h hrel
  have hmem : p ∈ degreeLT ℚ (n + 1) :=
    memL_iff.mpr (fun m hm => coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨⟨p, hmem⟩, ?_⟩
  funext g
  rw [evalSec_eq]
  show ∑ k ∈ Finset.range (n + 1), p.coeff k * g.b ^ k * g.d ^ (n - k) = F g
  by_cases hd : g.d = 0
  · have hb : g.b ≠ 0 := by
      intro hb; have := g.det_eq; rw [hd, hb] at this; simp at this
    rw [hD2 g hb, ← hh, hd, zero_div, ← coeff_zero_eq_eval_zero, h0, Finset.sum_range_succ,
      Finset.sum_eq_zero]
    · simp only [Nat.sub_self, pow_zero, zero_add]; ring
    · intro k hk
      have := Finset.mem_range.mp hk
      rw [zero_pow (by omega), mul_zero]
  · rw [hD1 g hd, ← hp, eval_eq_sum_range' (n := n + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [Nat.add_sub_cancel_left, div_pow, pow_add]
    field_simp

theorem plus_zero (n : ℕ) (hn : 1 ≤ n) (F : SL2 → ℚ) (hF : IsBorelWeilSectionPlus n F) (g : SL2) :
    F g = 0 := by
  obtain ⟨⟨P, hP⟩, heq⟩ := hF
  have hE1 : ∀ g : SL2, g.a ≠ 0 → F g = (g.a ^ n)⁻¹ * F (sL (g.c / g.a)) := by
    intro g ha
    conv_lhs => rw [decompP1 g ha]
    rw [heq, ratPow_eq]
  have hE2 : ∀ g : SL2, g.c ≠ 0 → F g = (g.c ^ n)⁻¹ * F (sV (g.a / g.c)) := by
    intro g hc
    conv_lhs => rw [decompP2 g hc]
    rw [heq, ratPow_eq]
  set p := toPoly 1 0 X 1 P with hpdef
  set q := toPoly X (-1) 1 0 P with hqdef
  have hp : ∀ s, p.eval s = F (sL s) := by
    intro s; rw [hpdef, eval_toPoly, hP]; simp [sL]
  have hq : ∀ s, q.eval s = F (sV s) := by
    intro s; rw [hqdef, eval_toPoly, hP]; simp [sV]
  have hrel : ∀ c : ℚ, c ≠ 0 → p.eval c = (c ^ n)⁻¹ * q.eval c⁻¹ := by
    intro c hc
    rw [hp, hq, hE2 (sL c) (by simpa [sL] using hc)]
    simp [sL]
  obtain ⟨hp0, hq0⟩ := lemB n p q hn hrel
  by_cases ha : g.a = 0
  · have hc : g.c ≠ 0 := by
      intro hc; have := g.det_eq; rw [ha, hc] at this; simp at this
    rw [hE2 g hc, ← hq, hq0, eval_zero, mul_zero]
  · rw [hE1 g ha, ← hp, hp0, eval_zero, mul_zero]

noncomputable def evI (n : ℕ) : BMinusProj (Lm n) n where
  func :=
    { fn := fun (y : degreeLT ℚ (n + 1)) => (y : ℚ[X]).coeff 0
      map_zero := by show ((0 : degreeLT ℚ (n + 1)) : ℚ[X]).coeff 0 = 0; simp
      map_add := fun x y => by
        show (((x + y : degreeLT ℚ (n + 1))) : ℚ[X]).coeff 0 = (x : ℚ[X]).coeff 0 + (y : ℚ[X]).coeff 0
        simp
      map_smul := fun r x => by
        show (((r • x : degreeLT ℚ (n + 1))) : ℚ[X]).coeff 0 = r * (x : ℚ[X]).coeff 0
        simp }
  wtH v := by
    show ((LH n v : degreeLT ℚ (n + 1)) : ℚ[X]).coeff 0 = (n : ℚ) * (v : ℚ[X]).coeff 0
    rw [coe_LH, coeff_opH]; simp
  annF v := by
    show ((LF n v : degreeLT ℚ (n + 1)) : ℚ[X]).coeff 0 = 0
    rw [coe_LF, coeff_truncL]; simp

end OMA.P_mo_430721

open OMA.P_mo_430721

theorem OMA.solution : type_of% @OMA.S_mo_430721.main := by
  intro n
  refine ⟨Vm n, Lm n, Lm n, ⟨1, ?_, ?_⟩, piH n, evalSec n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show opH n 1 = (n : ℚ) • 1
    ext j; rw [coeff_opH, coeff_smul, coeff_one, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · ring
  · show opE n 1 = 0
    ext j; rw [coeff_opE, coeff_one, coeff_zero, if_neg (by omega), mul_zero]
  · intro W w
    exact verma n W w
  · intro y
    exact ⟨(y : degreeLT ℚ (n + 1)).1, pi_val n y⟩
  · exact ⟨1, pi1_ne n⟩
  · intro S hS x hx
    by_contra hne
    obtain ⟨m, hm, hxm⟩ := exists_coeff_of_pi_ne n x hne
    obtain ⟨y, hy⟩ := hS
    exact hy (full n S x hx m hm hxm y)
  · refine ⟨⟨(piH n).toLin.fn 1, pi1_ne n⟩, ?_⟩
    intro S v hv hne x
    let S' : Sl2Submod (Vm n) :=
      { P := fun p => S.P ((piH n).toLin.fn p)
        zero_mem := by
          show S.P ((piH n).toLin.fn (Vm n).V.zero)
          rw [(piH n).toLin.map_zero]; exact S.zero_mem
        add_mem := fun p q hp hq => by
          show S.P ((piH n).toLin.fn ((Vm n).V.add p q))
          rw [(piH n).toLin.map_add]; exact S.add_mem _ _ hp hq
        smul_mem := fun r p hp => by
          show S.P ((piH n).toLin.fn ((Vm n).V.smul r p))
          rw [(piH n).toLin.map_smul]; exact S.smul_mem _ _ hp
        actE_mem := fun p hp => by
          show S.P ((piH n).toLin.fn ((Vm n).actE.fn p))
          rw [(piH n).commE]; exact S.actE_mem _ hp
        actH_mem := fun p hp => by
          show S.P ((piH n).toLin.fn ((Vm n).actH.fn p))
          rw [(piH n).commH]; exact S.actH_mem _ hp
        actF_mem := fun p hp => by
          show S.P ((piH n).toLin.fn ((Vm n).actF.fn p))
          rw [(piH n).commF]; exact S.actF_mem _ hp }
    have hv' : S'.P (v : degreeLT ℚ (n + 1)).1 := by
      show S.P ((piH n).toLin.fn (v : degreeLT ℚ (n + 1)).1)
      rw [pi_val]; exact hv
    obtain ⟨m, hm, hcm⟩ := exists_coeff_of_ne n v hne
    have hall := full n S' _ hv' m hm hcm (x : degreeLT ℚ (n + 1)).1
    have hx : S.P ((piH n).toLin.fn (x : degreeLT ℚ (n + 1)).1) := hall
    rw [pi_val] at hx
    exact hx
  · intro x
    exact sec_minus n x
  · intro F hF
    obtain ⟨y, hy⟩ := sec_char n F hF
    refine ⟨y, hy, fun y' hy' => evalSec_inj n y' y (hy'.trans hy.symm)⟩
  · refine ⟨evI n, ?_, ⟨⟨1, ?_⟩, ?_⟩⟩
    · intro x
      show (x : ℚ[X]).coeff 0 = evalSec n x SL2.one
      rw [evalSec_eq, Finset.sum_range_succ']
      simp [SL2.one]
    · rw [memL_iff]; intro m hm; rw [coeff_one, if_neg (by omega)]
    · show (1 : ℚ[X]).coeff 0 ≠ 0
      simp
  · refine ⟨⟨⟨fun y => y, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩, ⟨⟨fun y => y, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  · refine ⟨homComp (embL n) (piH n), embL n, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        apply embL_inj
        rw [(embL n).toLin.map_zero]
        exact h
      · intro h
        show (embL n).toLin.fn ((piH n).toLin.fn x) = _
        rw [h, (embL n).toLin.map_zero]
    · exact embL_inj n
    · intro phi
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z : degreeLT ℚ (n + 1)).1, by
          show (embL n).toLin.fn ((piH n).toLin.fn _) = _
          rw [pi_val]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(piH n).toLin.fn x, rfl⟩
  · intro W
    refine ⟨fun p => ⟨p.func, qlin_ext (fun v => p.wtH v), qlin_ext (fun v => p.annF v)⟩,
      fun w => ⟨w.vec, fun v => congrArg (fun f => QLinMap.fn f v) w.wtH,
        fun v => congrArg (fun f => QLinMap.fn f v) w.annE⟩, fun _ => rfl, fun _ => rfl⟩
  · intro hn F hF g
    exact plus_zero n hn F hF g
