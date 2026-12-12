import OMAStatements.S_mo_236352
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open OMA.S_mo_236352

namespace OMA.P_mo_236352

variable {I : Type} (S : EquivExpCechSystem I)

lemma submap {A B : Type} [AddGroup A] [AddGroup B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y :=
  (AddMonoidHom.mk' f h).map_sub x y

lemma invmap {A B : Type} [Group A] [Group B] (f : A → B)
    (h : ∀ x y, f (x * y) = f x * f y) (x : A) :
    f x⁻¹ = (f x)⁻¹ :=
  (MonoidHom.mk' f h).map_inv x

lemma addZero {A B : Type} [AddGroup A] [AddGroup B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  (AddMonoidHom.mk' f h).map_zero

lemma mulOne {A B : Type} [Group A] [Group B] (f : A → B)
    (h : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 :=
  (MonoidHom.mk' f h).map_one

lemma expsub {A B : Type} [AddGroup A] [Group B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x * f y) (x y : A) :
    f (x - y) = f x * (f y)⁻¹ := by
  rw [← div_eq_mul_inv]
  exact (MonoidHom.mk' (fun x : Multiplicative A => f x.toAdd) h).map_div x y

lemma expd0 (a : AddC0 S.A) (i j : I) :
    S.exp1 i j (deltaAdd0 S.A a i j) = deltaMul0 S.M (fun i => S.exp0 i (a i)) i j := by
  simp only [deltaAdd0, deltaMul0, expsub _ (S.exp1_add i j), S.exp_res01_0, S.exp_res01_1]

lemma expd1 (a : AddC1 S.A) (i j k : I) :
    S.exp2 i j k (deltaAdd1 S.A a i j k) = deltaMul1 S.M (fun i j => S.exp1 i j (a i j)) i j k := by
  simp only [deltaAdd1, deltaMul1, S.exp2_add, expsub _ (S.exp2_add i j k),
    S.exp_res12_0, S.exp_res12_1, S.exp_res12_2]

lemma iod1 (b : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z b i j k) = deltaAdd1 S.A (fun i j => S.iota1 i j (b i j)) i j k := by
  simp only [deltaAdd1, S.iota2_add, submap _ (S.iota2_add i j k), S.iota_res12_0,
    S.iota_res12_1, S.iota_res12_2]

lemma iod2 (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) =
      deltaAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) i j k l := by
  simp only [deltaAdd2, S.iota3_add, submap _ (S.iota3_add i j k l), S.iota_res23_0,
    S.iota_res23_1, S.iota_res23_2, S.iota_res23_3]

lemma d1add (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j + b i j) i j k = deltaAdd1 F a i j k + deltaAdd1 F b i j k := by
  simp only [deltaAdd1, F.res12_0_add, F.res12_1_add, F.res12_2_add]
  abel

lemma d1sub (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j - b i j) i j k = deltaAdd1 F a i j k - deltaAdd1 F b i j k := by
  simp only [deltaAdd1, submap _ (F.res12_0_add i j k), submap _ (F.res12_1_add i j k),
    submap _ (F.res12_2_add i j k)]
  abel

lemma d1d0 (F : EquivAddCech I) (f : AddC0 F) (i j k : I) :
    deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  simp only [deltaAdd1, deltaAdd0, submap _ (F.res12_0_add i j k),
    submap _ (F.res12_1_add i j k), submap _ (F.res12_2_add i j k),
    F.compat02_0, F.compat02_1, F.compat02_2]
  abel

lemma d1tau (F : EquivAddCech I) (a : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => F.tau1 i j (a i j)) i j k = F.tau2 i j k (deltaAdd1 F a i j k) := by
  simp only [deltaAdd1, F.tau2_add, submap _ (F.tau2_add i j k),
    F.tau_res12_0, F.tau_res12_1, F.tau_res12_2]

lemma nmInv (g : MulC1 S.M) : IsInvMul1 S.M (norm1 S g) := by
  intro i j
  simp only [norm1, S.M.tau1_mul, S.M.tau1_invol, mul_comm]

lemma trInv (c : AddC2 S.Z) : IsInvAdd2 S.Z (transfer2 S c) := by
  intro i j k
  simp only [transfer2, S.Z.tau2_add, S.Z.tau2_invol, add_comm]

lemma commute (g : MulC1 S.M) (c : AddC2 S.Z) (h : IsEulerClass S g c) :
    IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨fun i j => a i j + S.A.tau1 i j (a i j), ?_, ?_, ?_⟩
  · intro i j
    simp only [S.A.tau1_add, S.A.tau1_invol, add_comm]
  · intro i j
    simp only [norm1, S.exp1_add, S.exp1_tau, ha]
  · intro i j k
    simp only [transfer2, S.iota2_add, S.iota2_tau, hc, d1add, d1tau]

lemma compare (a b : AddC1 S.A) (c d : AddC2 S.Z)
    (ha : ∀ i j, S.exp1 i j (a i j) = S.exp1 i j (b i j))
    (hc : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k)
    (hd : ∀ i j k, S.iota2 i j k (d i j k) = deltaAdd1 S.A b i j k) :
    ∃ z : AddC1 S.Z, (∀ i j, S.iota1 i j (z i j) = a i j - b i j) ∧
      ∀ i j k, c i j k = d i j k + deltaAdd1 S.Z z i j k := by
  classical
  have h i j := S.exact1 i j (a i j - b i j) (by rw [expsub _ (S.exp1_add i j), ha, mul_inv_cancel])
  choose z hz using h
  refine ⟨z, hz, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  rw [S.iota2_add, iod1, hc, hd]
  simp_rw [hz]
  rw [d1sub]
  abel

lemma trivialize (a b : AddC1 S.A) (f : AddC0 S.A)
    (h : ∀ i j, a i j - b i j = deltaAdd0 S.A f i j) (i j : I) :
    S.exp1 i j (a i j) = S.exp1 i j (b i j) *
      deltaMul0 S.M (fun i => S.exp0 i (f i)) i j := by
  rw [← expd0, ← h, expsub _ (S.exp1_add i j)]
  rw [mul_left_comm, mul_inv_cancel, mul_one]

abbrev V := ℤ × ℤ

def swap (x : V) : V := (x.2, x.1)

abbrev model {B : Type} [AddCommGroup B] (t : B → B)
    (ht : ∀ x y, t (x + y) = t x + t y) (hi : ∀ x, t (t x) = x)
    (f : B →+ V) (hf : ∀ x, swap (f x) = f (t x)) : EquivAddCech (Fin 4) := by
  refine {
    F0 := fun _ => PUnit
    F1 := fun _ _ => B
    F2 := fun _ _ _ => V
    F3 := fun _ _ _ _ => V
    inst0 := fun _ => inferInstance
    inst1 := fun _ _ => inferInstance
    inst2 := fun _ _ _ => inferInstance
    inst3 := fun _ _ _ _ => inferInstance
    res01_0 := fun _ _ _ => 0
    res01_1 := fun _ _ _ => 0
    res12_0 := fun _ _ _ => f
    res12_1 := fun _ _ _ _ => 0
    res12_2 := fun _ _ _ _ => 0
    res23_0 := fun _ _ _ _ x => x
    res23_1 := fun _ _ _ _ x => x
    res23_2 := fun _ _ _ _ _ => 0
    res23_3 := fun _ _ _ _ _ => 0
    tau0 := fun _ x => x
    tau1 := fun _ _ => t
    tau2 := fun _ _ _ => swap
    tau3 := fun _ _ _ _ => swap
    res12_0_add := fun _ _ _ => f.map_add
    tau1_add := fun _ _ => ht
    tau1_invol := fun _ _ => hi
    tau_res12_0 := fun _ _ _ => hf
    res01_0_add := ?_
    res01_1_add := ?_
    res12_1_add := ?_
    res12_2_add := ?_
    res23_0_add := ?_
    res23_1_add := ?_
    res23_2_add := ?_
    res23_3_add := ?_
    compat02_0 := ?_
    compat02_1 := ?_
    compat02_2 := ?_
    compat13_0 := ?_
    compat13_1 := ?_
    compat13_2 := ?_
    compat13_3 := ?_
    compat13_4 := ?_
    compat13_5 := ?_
    tau0_add := ?_
    tau2_add := ?_
    tau3_add := ?_
    tau0_invol := ?_
    tau2_invol := ?_
    tau3_invol := ?_
    tau_res01_0 := ?_
    tau_res01_1 := ?_
    tau_res12_1 := ?_
    tau_res12_2 := ?_
    tau_res23_0 := ?_
    tau_res23_1 := ?_
    tau_res23_2 := ?_
    tau_res23_3 := ?_ } <;>
    intros <;> first | rfl | exact (AddMonoidHom.mk' t ht).map_zero | simp

abbrev modelM : EquivMulCech (Fin 4) := by
  refine {
    G0 := fun _ => PUnit
    G1 := fun _ _ => Multiplicative V
    G2 := fun _ _ _ => PUnit
    inst0 := fun _ => inferInstance
    inst1 := fun _ _ => inferInstance
    inst2 := fun _ _ _ => inferInstance
    res01_0 := fun _ _ _ => 1
    res01_1 := fun _ _ _ => 1
    res12_0 := fun _ _ _ _ => PUnit.unit
    res12_1 := fun _ _ _ _ => PUnit.unit
    res12_2 := fun _ _ _ _ => PUnit.unit
    tau0 := fun _ x => x
    tau1 := fun _ _ x => Multiplicative.ofAdd (swap x.toAdd)
    tau2 := fun _ _ _ x => x
    res01_0_mul := ?_
    res01_1_mul := ?_
    res12_0_mul := ?_
    res12_1_mul := ?_
    res12_2_mul := ?_
    compat02_0 := ?_
    compat02_1 := ?_
    compat02_2 := ?_
    tau0_mul := ?_
    tau1_mul := ?_
    tau2_mul := ?_
    tau0_invol := ?_
    tau1_invol := ?_
    tau2_invol := ?_
    tau_res01_0 := ?_
    tau_res01_1 := ?_
    tau_res12_0 := ?_
    tau_res12_1 := ?_
    tau_res12_2 := ?_ } <;>
    intros <;> first | rfl | exact Subsingleton.elim _ _

abbrev modelA := model swap (fun _ _ => rfl) (fun _ => rfl) (AddMonoidHom.id V) (fun _ => rfl)
abbrev modelZ := model (id : PUnit → PUnit) (fun _ _ => rfl) (fun _ => rfl) 0 (fun _ => rfl)

abbrev exampleS : EquivExpCechSystem (Fin 4) := by
  refine {
    A := modelA
    Z := modelZ
    M := modelM
    iota0 := fun _ x => x
    iota1 := fun _ _ _ => 0
    iota2 := fun _ _ _ x => x
    iota3 := fun _ _ _ _ x => x
    exp0 := fun _ x => x
    exp1 := fun _ _ => Multiplicative.ofAdd
    exp2 := fun _ _ _ _ => PUnit.unit
    exp0_surj := fun _ x => ⟨x, rfl⟩
    exp1_surj := fun _ _ x => ⟨x.toAdd, rfl⟩
    exp0_inv_surj := fun _ x h => ⟨x, h, rfl⟩
    exp1_inv_surj := fun _ _ x h => ⟨x.toAdd, h, rfl⟩
    exact1 := fun _ _ _ h => ⟨PUnit.unit, h.symm⟩
    exact2 := fun _ _ _ x _ => ⟨x, rfl⟩
    iota0_add := ?_
    iota1_add := ?_
    iota2_add := ?_
    iota3_add := ?_
    iota1_inj := ?_
    iota2_inj := ?_
    iota3_inj := ?_
    iota_res01_0 := ?_
    iota_res01_1 := ?_
    iota_res12_0 := ?_
    iota_res12_1 := ?_
    iota_res12_2 := ?_
    iota_res23_0 := ?_
    iota_res23_1 := ?_
    iota_res23_2 := ?_
    iota_res23_3 := ?_
    iota1_tau := ?_
    iota2_tau := ?_
    exp0_add := ?_
    exp1_add := ?_
    exp2_add := ?_
    exp_res01_0 := ?_
    exp_res01_1 := ?_
    exp_res12_0 := ?_
    exp_res12_1 := ?_
    exp_res12_2 := ?_
    exp0_tau := ?_
    exp1_tau := ?_
    exp1_iota := ?_
    exp2_iota := ?_ } <;>
    intros <;> first | rfl | assumption | exact Subsingleton.elim _ _

lemma model1 (a : AddC1 modelA) (i j k : Fin 4) : deltaAdd1 modelA a i j k = a j k := by
  change a j k - 0 + 0 = a j k
  simp


lemma modelAcyclic1 (a : AddC1 modelA) (h : IsAddCocycle1 modelA a) :
    ∀ i j, a i j = deltaAdd0 modelA (fun _ => PUnit.unit) i j := by
  intro i j
  have hz := h 0 i j
  rw [model1] at hz
  exact hz.trans (sub_self (0 : V)).symm

lemma modelAcyclic2 (c : AddC2 modelA) (h : IsAddCocycle2 modelA c) :
    ∀ i j k, c i j k = deltaAdd1 modelA (fun j k => c 0 j k) i j k := by
  intro i j k
  rw [model1]
  have hz := h 0 i j k
  change c i j k - c 0 j k + (0 : V) - 0 = 0 at hz
  exact sub_eq_zero.mp (by simpa using hz)

lemma concrete : ∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
    IsAcyclic12 S.A ∧ IsAcyclic12Inv S.A ∧ IsMulCocycle1 S.M g ∧
    IsAddCocycle2 S.Z c ∧ IsEulerClass S g c ∧ ¬ IsAddCoboundary2 S.Z c ∧
    ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧ ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
    IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  let a : AddC1 exampleS.A := fun _ _ => (1, 0)
  let g : MulC1 exampleS.M := fun i j => exampleS.exp1 i j (a i j)
  let c : AddC2 exampleS.Z := fun _ _ _ => (1, 0)
  have hc : IsEulerClass exampleS g c := ⟨a, fun _ _ => rfl, fun i j k => (model1 a i j k).symm⟩
  refine ⟨exampleS, g, c, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hc, ?_, ?_, ?_, commute _ _ _ hc⟩
  · exact fun b h => ⟨fun _ => PUnit.unit, modelAcyclic1 b h⟩
  · exact fun b h => ⟨fun j k => b 0 j k, modelAcyclic2 b h⟩
  · exact fun b _ h => ⟨fun _ => PUnit.unit, fun _ => rfl, modelAcyclic1 b h⟩
  · exact fun b hb h => ⟨fun j k => b 0 j k, hb 0, modelAcyclic2 b h⟩
  · intro i j k
    exact Subsingleton.elim _ _
  · intro i j k l
    rfl
  · rintro ⟨b, hb⟩
    have e : (1 : ℤ) = 0 := congrArg Prod.fst (hb 0 0 0)
    exact one_ne_zero e
  · rintro ⟨b, hb⟩
    have e : (1 : ℤ) = 0 := congrArg Prod.fst (hb 0 0 0)
    exact one_ne_zero e
  · rintro ⟨b, _, hb⟩
    have e : (1 : ℤ) = 0 := congrArg Prod.fst (hb 0 0 0)
    exact one_ne_zero e

lemma eulerUnique (g : MulC1 S.M) (c d : AddC2 S.Z)
    (hc : IsEulerClassInv S g c) (hd : IsEulerClassInv S g d) : AddCohom2Inv S.Z c d := by
  obtain ⟨a, ia, ha, hc⟩ := hc
  obtain ⟨b, ib, hb, hd⟩ := hd
  obtain ⟨z, hz, he⟩ := compare S a b c d (fun i j => (ha i j).trans (hb i j).symm) hc hd
  refine ⟨z, fun i j => S.iota1_inj i j _ _ ?_, he⟩
  rw [S.iota1_tau, hz, submap _ (S.A.tau1_add i j), ia, ib]

lemma adjusted (b : AddC1 S.A) (z : AddC1 S.Z) (h : AddC0 S.A) :
    ∀ i j, S.exp1 i j (b i j + S.iota1 i j (z i j) + deltaAdd0 S.A h i j) =
      S.exp1 i j (b i j) * deltaMul0 S.M (fun i => S.exp0 i (h i)) i j := by
  intro i j
  rw [S.exp1_add, S.exp1_add, S.exp1_iota, mul_one, expd0]

lemma adjust (b : AddC1 S.A) (z : AddC1 S.Z) (h : AddC0 S.A) (i j k : I) :
    deltaAdd1 S.A (fun i j => b i j + S.iota1 i j (z i j) + deltaAdd0 S.A h i j) i j k =
      deltaAdd1 S.A b i j k + S.iota2 i j k (deltaAdd1 S.Z z i j k) := by
  rw [d1add, d1add, ← iod1, d1d0, add_zero]

lemma imageCycle (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) :
    IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
  intro i j k l
  rw [← iod2, hc]
  exact (AddMonoidHom.mk' _ (S.iota3_add i j k l)).map_zero

lemma expCycle (a : AddC1 S.A) (c : AddC2 S.Z)
    (h : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k) :
    IsMulCocycle1 S.M (fun i j => S.exp1 i j (a i j)) := by
  intro i j k
  rw [← expd1, ← h, S.exp2_iota]

lemma diffCycle (a b : AddC1 S.A) (c d : AddC2 S.Z) (z : AddC1 S.Z)
    (hc : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k)
    (hd : ∀ i j k, S.iota2 i j k (d i j k) = deltaAdd1 S.A b i j k)
    (hz : ∀ i j k, c i j k = d i j k + deltaAdd1 S.Z z i j k) :
    IsAddCocycle1 S.A (fun i j => a i j - (b i j + S.iota1 i j (z i j))) := by
  intro i j k
  rw [d1sub, d1add, ← iod1, ← hc, ← hd, ← S.iota2_add, ← hz, sub_self]

lemma diffInv (a b : AddC1 S.A) (z : AddC1 S.Z)
    (ha : IsInvAdd1 S.A a) (hb : IsInvAdd1 S.A b) (hz : IsInvAdd1 S.Z z) :
    IsInvAdd1 S.A (fun i j => a i j - (b i j + S.iota1 i j (z i j))) := by
  intro i j
  rw [submap _ (S.A.tau1_add i j), S.A.tau1_add, ha, hb, ← S.iota1_tau, hz]

lemma zeroEuler (i j k : I) :
    S.iota2 i j k 0 = deltaAdd1 S.A (fun _ _ => 0) i j k := by
  simp only [deltaAdd1, addZero _ (S.iota2_add i j k),
    addZero _ (S.A.res12_0_add i j k),
    addZero _ (S.A.res12_1_add i j k),
    addZero _ (S.A.res12_2_add i j k), sub_zero, add_zero]

end OMA.P_mo_236352

open OMA.P_mo_236352

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_236352.main := by
  classical
  refine ⟨?_, ?_, ?_, concrete⟩
  · intro I S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      refine ⟨nmInv S g, fun i j k => ?_⟩
      have h := hg i j k
      have ht := congrArg (S.M.tau2 i j k) h
      rw [deltaMul1, S.M.tau2_mul, S.M.tau2_mul, invmap _ (S.M.tau2_mul i j k),
        S.M.tau_res12_0, S.M.tau_res12_1, S.M.tau_res12_2,
        mulOne _ (S.M.tau2_mul i j k)] at ht
      conv_rhs => rw [← (congrArg₂ (· * ·) h ht).trans (one_mul 1)]
      simp only [deltaMul1, norm1, S.M.res12_0_mul, S.M.res12_1_mul, S.M.res12_2_mul, mul_inv_rev]
      ac_rfl
    · rintro g h ⟨b, hb⟩
      refine ⟨fun i => b i * S.M.tau0 i (b i), ?_, ?_⟩
      · intro i
        simp only [S.M.tau0_mul, S.M.tau0_invol, mul_comm]
      · intro i j
        rw [norm1, hb]
        simp only [norm1, deltaMul0, S.M.tau1_mul, invmap _ (S.M.tau1_mul i j),
          S.M.tau_res01_0, S.M.tau_res01_1, S.M.res01_0_mul, S.M.res01_1_mul, mul_inv_rev]
        ac_rfl
    · intros
      simp only [norm1, mulC1, S.M.tau1_mul]
      ac_rfl
    · intro c hc
      refine ⟨trInv S c, fun i j k l => ?_⟩
      have h := hc i j k l
      have ht := congrArg (S.Z.tau3 i j k l) h
      simp only [deltaAdd2, S.Z.tau3_add, submap _ (S.Z.tau3_add i j k l),
        S.Z.tau_res23_0, S.Z.tau_res23_1, S.Z.tau_res23_2, S.Z.tau_res23_3,
        addZero _ (S.Z.tau3_add i j k l)] at ht
      conv_rhs => rw [← (congrArg₂ (· + ·) h ht).trans (zero_add 0)]
      simp only [deltaAdd2, transfer2, S.Z.res23_0_add, S.Z.res23_1_add,
        S.Z.res23_2_add, S.Z.res23_3_add]
      abel
    · rintro c d ⟨b, hb⟩
      refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), ?_, ?_⟩
      · intro i j
        simp only [S.Z.tau1_add, S.Z.tau1_invol, add_comm]
      · intro i j k
        rw [transfer2, hb]
        simp only [transfer2, S.Z.tau2_add, d1add, d1tau]
        ac_rfl
    · intros
      simp only [transfer2, addC2, S.Z.tau2_add]
      ac_rfl
    · rintro g h c d ⟨m, hm⟩ ⟨a, ha, hc⟩ ⟨b, hb, hd⟩
      choose f hf using fun i => S.exp0_surj i (m i)
      let b' : AddC1 S.A := fun i j => b i j + deltaAdd0 S.A f i j
      have he i j : S.exp1 i j (a i j) = S.exp1 i j (b' i j) := by
        simp only [b', ha, hm, S.exp1_add, expd0, hf, hb]
      have hd' i j k : S.iota2 i j k (d i j k) = deltaAdd1 S.A b' i j k := by
        rw [hd, d1add, d1d0, add_zero]
      obtain ⟨z, _, hz⟩ := compare S a b' c d he hc hd'
      exact ⟨z, hz⟩
    · rintro g h c d ⟨a, ha, hc⟩ ⟨b, hb, hd⟩
      refine ⟨fun i j => a i j + b i j, ?_, ?_⟩
      · intro i j
        rw [mulC1, S.exp1_add, ha, hb]
      · intro i j k
        rw [addC2, S.iota2_add, d1add, hc, hd]
    · intro g c h
      have e := commute S g c h
      exact ⟨nmInv S g, trInv S c, e, fun _ e' => eulerUnique S _ _ _ e' e⟩
  · intro I S
    constructor
    · intro g h
      funext i j
      simp only [norm1, mulC1, h i j]
    · intro c h
      funext i j k
      simp only [transfer2, addC2, h i j k]
  · intro I S hA hInv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro g c ⟨a, ha, hc⟩ ⟨z, hz⟩
      have h := diffCycle S a (fun _ _ => 0) c (fun _ _ _ => 0) z hc (zeroEuler S)
        (fun i j k => (hz i j k).trans (zero_add _).symm)
      obtain ⟨f, hf⟩ := hA.1 _ h
      refine ⟨fun i => S.exp0 i (f i), fun i j => ?_⟩
      simpa only [ha, zero_add, S.exp1_iota, one_mul] using trivialize S _ _ f hf i j
    · intro c hc
      obtain ⟨a, ha⟩ := hA.2 _ (imageCycle S c hc)
      have h i j k := ha i j k
      exact ⟨_, expCycle S a c h, a, fun _ _ => rfl, h⟩
    · rintro g c _ ⟨a, ia, ha, hc⟩ ⟨z, iz, hz⟩
      have h := diffCycle S a (fun _ _ => 0) c (fun _ _ _ => 0) z hc (zeroEuler S)
        (fun i j k => (hz i j k).trans (zero_add _).symm)
      have i0 : IsInvAdd1 S.A (fun _ _ => 0) :=
        fun i j => (AddMonoidHom.mk' _ (S.A.tau1_add i j)).map_zero
      obtain ⟨f, if', hf⟩ := hInv.1 _ (diffInv S _ _ z ia i0 iz) h
      refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
      · rw [← S.exp0_tau, if']
      · simpa only [ha, zero_add, S.exp1_iota, one_mul] using trivialize S _ _ f hf i j
    · intro c ic hc
      have hi : IsInvAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
        intro i j k
        rw [← S.iota2_tau, ic]
      obtain ⟨a, ia, ha⟩ := hInv.2 _ hi (imageCycle S c hc)
      refine ⟨_, ?_, expCycle S a c ha, a, ia, fun _ _ => rfl, ha⟩
      intro i j
      rw [← S.exp1_tau, ia]
    · rintro g g' c c' hg _ ⟨a, ia, ha, hc⟩ ⟨z, iz, hz⟩
      obtain ⟨b, ib, hb, hd⟩ := commute S g c hg
      obtain ⟨f, if', hf⟩ := hInv.1 _ (diffInv S a b z ia ib iz)
        (diffCycle S a b c' (transfer2 S c) z hc hd hz)
      refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
      · rw [← S.exp0_tau, if']
      · simpa only [ha, S.exp1_add, S.exp1_iota, mul_one, hb] using trivialize S _ _ f hf i j
