import OMAStatements.S_mo_449132
import Mathlib

open OMA.S_mo_449132

namespace OMA.P_mo_449132

theorem foldl_add_eq {M : Type} [AddCommMonoid M] {α : Type} (f : α → M) (l : List α) (a : M) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [List.foldl_cons, ih, add_assoc]

theorem cPair_eq {r : Nat} (y x : Cochar r) : cPair y x = ∑ i, y i * x i := by
  unfold cPair
  rw [Fin.sum_univ_def]
  exact (foldl_add_eq (fun i => y i * x i) _ 0).trans (zero_add _)

theorem matMul_eq {m : Nat} (A B : Mat m) :
    matMul A B = @HMul.hMul (Matrix (Fin m) (Fin m) ℚ) (Matrix (Fin m) (Fin m) ℚ)
      (Matrix (Fin m) (Fin m) ℚ) _ A B := by
  funext i j
  unfold matMul
  exact ((foldl_add_eq (fun k => A i k * B k j) _ 0).trans (zero_add _)).trans
    ((Fin.sum_univ_def _).symm.trans Matrix.mul_apply.symm)

theorem ratNPow_eq (a : ℚ) (n : ℕ) : ratNPow a n = a ^ n := by
  induction n with
  | zero => simp [ratNPow]
  | succ n ih => rw [ratNPow, ih, pow_succ, mul_comm]

theorem ratZPow_eq (a : ℚ) (z : ℤ) : ratZPow a z = a ^ z := by
  cases z with
  | ofNat n => rw [ratZPow, ratNPow_eq]; simp
  | negSucc n => rw [ratZPow, ratNPow_eq, zpow_negSucc]

theorem cPair_smul {r : Nat} (k : ℤ) (y x : Cochar r) : cPair (cSmul k y) x = k * cPair y x := by
  simp only [cPair_eq, cSmul, Finset.mul_sum, mul_assoc]

theorem cAdd_comm' {r : Nat} (mu nu : Cochar r) : cAdd mu nu = cAdd nu mu := by
  funext i; simp [cAdd, add_comm]

section Gen
variable {r n : Nat} {D : RootDatum r n} {v : ℚ} {A : Type} (Q : ReductiveQGAlg D v A)

theorem negK_mul (mu : Cochar r) : Q.mul (Q.K (cNeg mu)) (Q.K mu) = Q.one := by
  rw [Q.K_add, ← Q.K_zero]; congr 1; funext i; simp [cAdd, cNeg, cZero]

theorem K_mul_neg (mu : Cochar r) : Q.mul (Q.K mu) (Q.K (cNeg mu)) = Q.one := by
  rw [Q.K_add, ← Q.K_zero]; congr 1; funext i; simp [cAdd, cNeg, cZero]

theorem KE (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.K mu) (Q.E j) =
      Q.smul (ratZPow v (cPair mu (D.simpleRoot j))) (Q.mul (Q.E j) (Q.K mu)) := by
  rw [← Q.smul_mul_left, ← Q.K_E_conj, Q.mul_assoc (Q.mul (Q.K mu) (Q.E j)), negK_mul, Q.mul_one]

theorem KF (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.K mu) (Q.F j) =
      Q.smul (ratZPow v (-(cPair mu (D.simpleRoot j)))) (Q.mul (Q.F j) (Q.K mu)) := by
  rw [← Q.smul_mul_left, ← Q.K_F_conj, Q.mul_assoc (Q.mul (Q.K mu) (Q.F j)), negK_mul, Q.mul_one]

theorem EKneg (mu : Cochar r) (j : Fin n) :
    Q.mul (Q.E j) (Q.K (cNeg mu)) =
      Q.smul (ratZPow v (cPair mu (D.simpleRoot j))) (Q.mul (Q.K (cNeg mu)) (Q.E j)) := by
  rw [← Q.smul_mul_right, ← Q.K_E_conj, ← Q.mul_assoc (Q.K (cNeg mu)) (Q.mul (Q.K mu) (Q.E j)),
    ← Q.mul_assoc (Q.K (cNeg mu)) (Q.K mu), negK_mul, Q.one_mul]

theorem Kk (mu nu : Cochar r) : Q.mul (Q.K mu) (Q.K nu) = Q.mul (Q.K nu) (Q.K mu) := by
  rw [Q.K_add, Q.K_add, cAdd_comm']

def acg : AddCommGroup A :=
  letI : Zero A := ⟨Q.zero⟩
  letI : Add A := ⟨Q.add⟩
  letI : Neg A := ⟨Q.neg⟩
  { add := Q.add
    zero := Q.zero
    neg := Q.neg
    add_assoc := Q.add_assoc
    zero_add := Q.zero_add
    add_zero := fun x => show Q.add x Q.zero = x by rw [Q.add_comm, Q.zero_add]
    add_comm := Q.add_comm
    neg_add_cancel := fun x => show Q.add (Q.neg x) x = Q.zero by rw [Q.add_comm, Q.add_neg]
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

def qmod : @Module ℚ A _ (acg Q).toAddCommMonoid := by
  letI := acg Q
  exact
  { smul := Q.smul
    one_smul := Q.one_smul
    mul_smul := fun a b x => (Q.smul_smul a b x).symm
    smul_zero := Q.smul_zero
    smul_add := Q.smul_add
    add_smul := Q.add_smul
    zero_smul := fun x => by
      show Q.smul 0 x = Q.zero
      have h := Q.add_smul 0 0 x
      rw [add_zero] at h
      have h2 : Q.add (Q.smul 0 x) (Q.smul 0 x) = Q.add (Q.smul 0 x) Q.zero := by
        rw [← h, Q.add_comm, Q.zero_add]
      have h3 : Q.smul 0 x + Q.smul 0 x = Q.smul 0 x + 0 := h2
      exact add_left_cancel h3 }

end Gen

theorem part1 : ∀ (r n : Nat) (D : RootDatum r n) (v : Rat) (A : Type) (Q : ReductiveQGAlg D v A),
      v ≠ 0 →
      (∀ mu, IsCentralCochar D mu → CommutesWithAllGens Q (Q.K mu)) ∧
      (∀ i j,
        Q.mul (Q.mul (Q.K (ssCoroot D i)) (Q.E j)) (Q.K (cNeg (ssCoroot D i))) =
          Q.smul (ratZPow v (D.d i * cartanEntry D i j)) (Q.E j) ∧
        Q.mul (Q.mul (Q.K (ssCoroot D i)) (Q.F j)) (Q.K (cNeg (ssCoroot D i))) =
          Q.smul (ratZPow v (-(D.d i * cartanEntry D i j))) (Q.F j)) := by
  intro r n D v A Q hv
  refine ⟨fun mu hmu => ⟨fun nu => Kk Q mu nu, fun i => ?_, fun i => ?_⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [KE, hmu i, ratZPow_eq, zpow_zero, Q.one_smul]
  · rw [KF, hmu i, neg_zero, ratZPow_eq, zpow_zero, Q.one_smul]
  · rw [Q.K_E_conj]; simp only [ssCoroot, cartanEntry, cPair_smul]
  · rw [Q.K_F_conj]; simp only [ssCoroot, cartanEntry, cPair_smul]

theorem part2 : ∀ (r n : Nat) (D : RootDatum r n) (v : Rat) (A : Type) (Q : ReductiveQGAlg D v A),
      v ≠ 0 →
      (∀ mu,
        Q.mul (Q.K (cNeg mu)) (Q.K mu) = Q.one ∧
        Q.mul (Q.K mu) (Q.K (cNeg mu)) = Q.one) ∧
      (∀ i,
        Q.add (Q.mul (Q.neg (Q.mul (Q.K (cNeg (ssCoroot D i))) (Q.E i))) Q.one)
          (Q.mul (Q.K (cNeg (ssCoroot D i))) (Q.E i)) = Q.zero ∧
        Q.add (Q.mul (Q.F i) (Q.K (ssCoroot D i)))
          (Q.mul Q.one (Q.neg (Q.mul (Q.F i) (Q.K (ssCoroot D i))))) = Q.zero) ∧
      (∀ i j,
        Q.mul (Q.K (ssCoroot D i)) (Q.F j) =
          Q.smul (ratZPow v (-(D.d i * cartanEntry D i j)))
            (Q.mul (Q.F j) (Q.K (ssCoroot D i))) ∧
        Q.mul (Q.E i) (Q.K (cNeg (ssCoroot D j))) =
          Q.smul (ratZPow v (D.d j * cartanEntry D j i))
            (Q.mul (Q.K (cNeg (ssCoroot D j))) (Q.E i)) ∧
        ratZPow v (-(D.d i * cartanEntry D i j)) *
          ratZPow v (D.d j * cartanEntry D j i) = 1) := by
  intro r n D v A Q hv
  refine ⟨fun mu => ⟨negK_mul Q mu, K_mul_neg Q mu⟩, fun i => ⟨?_, ?_⟩, fun i j => ⟨?_, ?_, ?_⟩⟩
  · rw [Q.mul_one, Q.add_comm, Q.add_neg]
  · rw [Q.one_mul, Q.add_neg]
  · rw [KF]; simp only [ssCoroot, cartanEntry, cPair_smul]
  · rw [EKneg]; simp only [ssCoroot, cartanEntry, cPair_smul]
  · rw [ratZPow_eq, ratZPow_eq]; unfold cartanEntry
    rw [D.symm i j, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv)]

def D2 : RootDatum 2 1 where
  simpleCoroot := fun _ => vec2 1 (-1)
  simpleRoot := fun _ => vec2 1 (-1)
  d := fun _ => 1
  d_pos := by decide
  cartan_diag := by decide
  cartan_off_nonpos := by decide
  symm := by decide

theorem casimir (v : ℚ) (A : Type) (Q : ReductiveQGAlg D2 v A) (hv : v ≠ 0) (hv2 : v * v ≠ 1) :
    CommutesWithAllGens Q (gl2Casimir Q) := by
  have hvv : v - v⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hv2
    calc v * v = v * v⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ hv
  have hv2' : v * v - 1 ≠ 0 := sub_ne_zero.mpr hv2
  letI := acg Q
  letI := qmod Q
  have hadd : ∀ x y, Q.add x y = x + y := fun _ _ => rfl
  have hsm : ∀ (c : ℚ) x, Q.smul c x = c • x := fun _ _ => rfl
  have hneg : ∀ x, Q.neg x = -x := fun _ => rfl
  have mul_add' : ∀ x y z, Q.mul x (y + z) = Q.mul x y + Q.mul x z := Q.left_distrib
  have add_mul' : ∀ x y z, Q.mul (x + y) z = Q.mul x z + Q.mul y z := Q.right_distrib
  have mul_smul' : ∀ (c : ℚ) x y, Q.mul x (c • y) = c • Q.mul x y := Q.smul_mul_right
  have smul_mul' : ∀ (c : ℚ) x y, Q.mul (c • x) y = c • Q.mul x y := Q.smul_mul_left
  have neg_mul' : ∀ x y, Q.mul (-x) y = -(Q.mul x y) := by
    intro x y; rw [← neg_one_smul ℚ x, smul_mul', neg_one_smul]
  have mul_neg' : ∀ x y, Q.mul x (-y) = -(Q.mul x y) := by
    intro x y; rw [← neg_one_smul ℚ y, mul_smul', neg_one_smul]
  have hp : cPair (ssCoroot D2 ⟨0, by omega⟩) (D2.simpleRoot ⟨0, by omega⟩) = 2 := by decide
  have hpn : cPair (cNeg (ssCoroot D2 ⟨0, by omega⟩)) (D2.simpleRoot ⟨0, by omega⟩) = -2 := by
    decide
  have hd : D2.d ⟨0, by omega⟩ = 1 := rfl
  have hkE := KE Q (ssCoroot D2 ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [hp, ratZPow_eq, zpow_two, hsm] at hkE
  have hk'E := KE Q (cNeg (ssCoroot D2 ⟨0, by omega⟩)) ⟨0, by omega⟩
  rw [hpn, ratZPow_eq, zpow_neg, zpow_two, hsm] at hk'E
  have hkF := KF Q (ssCoroot D2 ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [hp, ratZPow_eq, zpow_neg, zpow_two, hsm] at hkF
  have hk'F := KF Q (cNeg (ssCoroot D2 ⟨0, by omega⟩)) ⟨0, by omega⟩
  rw [hpn, neg_neg, ratZPow_eq, zpow_two, hsm] at hk'F
  have hEF0 := Q.E_F_comm ⟨0, by omega⟩ ⟨0, by omega⟩
  rw [if_pos rfl, hd, ratZPow_eq, ratZPow_eq, zpow_neg, zpow_one] at hEF0
  simp only [hadd, hsm, hneg] at hEF0
  have hEF : Q.mul (Q.E ⟨0, by omega⟩) (Q.F ⟨0, by omega⟩) =
      Q.mul (Q.F ⟨0, by omega⟩) (Q.E ⟨0, by omega⟩) +
        (v - v⁻¹)⁻¹ • (Q.K (ssCoroot D2 ⟨0, by omega⟩) + -Q.K (cNeg (ssCoroot D2 ⟨0, by omega⟩))) := by
    rw [← hEF0]; abel
  have hEFx : ∀ X, Q.mul (Q.E ⟨0, by omega⟩) (Q.mul (Q.F ⟨0, by omega⟩) X) =
      Q.mul (Q.F ⟨0, by omega⟩) (Q.mul (Q.E ⟨0, by omega⟩) X) +
        (v - v⁻¹)⁻¹ • (Q.mul (Q.K (ssCoroot D2 ⟨0, by omega⟩)) X +
          -Q.mul (Q.K (cNeg (ssCoroot D2 ⟨0, by omega⟩))) X) := by
    intro X
    rw [← Q.mul_assoc (Q.E ⟨0, by omega⟩) (Q.F ⟨0, by omega⟩) X, hEF]
    simp only [add_mul', smul_mul', neg_mul', Q.mul_assoc]
  refine ⟨fun mu => ?_, fun i => ?_, fun i => ?_⟩
  · have hcoef : ratZPow v (-(cPair mu (D2.simpleRoot ⟨0, by omega⟩))) *
        ratZPow v (cPair mu (D2.simpleRoot ⟨0, by omega⟩)) = 1 := by
      rw [ratZPow_eq, ratZPow_eq, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hv)]
    have KFE : Q.mul (Q.K mu) (Q.mul (Q.F ⟨0, by omega⟩) (Q.E ⟨0, by omega⟩)) =
        Q.mul (Q.mul (Q.F ⟨0, by omega⟩) (Q.E ⟨0, by omega⟩)) (Q.K mu) := by
      rw [← Q.mul_assoc (Q.K mu) (Q.F ⟨0, by omega⟩) (Q.E ⟨0, by omega⟩), KF Q mu,
        Q.smul_mul_left, Q.mul_assoc (Q.F ⟨0, by omega⟩) (Q.K mu) (Q.E ⟨0, by omega⟩), KE Q mu,
        Q.smul_mul_right, Q.smul_smul, hcoef, Q.one_smul,
        ← Q.mul_assoc (Q.F ⟨0, by omega⟩) (Q.E ⟨0, by omega⟩) (Q.K mu)]
    unfold gl2Casimir
    simp only [hadd, hsm, add_mul', mul_add', smul_mul', mul_smul']
    rw [KFE, Kk Q mu (ssCoroot D2 ⟨0, by omega⟩), Kk Q mu (cNeg (ssCoroot D2 ⟨0, by omega⟩))]
  · have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst hi
    unfold gl2Casimir
    simp only [hadd, hsm, hneg]
    simp only [add_mul', mul_add', smul_mul', mul_smul', Q.mul_assoc, hEFx, hkE, hk'E, neg_mul',
      mul_neg', smul_add, smul_neg, smul_smul]
    match_scalars <;> (try field_simp) <;> ring
  · have hi : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst hi
    unfold gl2Casimir
    simp only [hadd, hsm, hneg]
    simp only [add_mul', mul_add', smul_mul', mul_smul', Q.mul_assoc, hEF, hkF, hk'F, neg_mul',
      mul_neg', smul_add, smul_neg, smul_smul]
    match_scalars <;> (try field_simp) <;> ring

def mkQG {r n m : Nat} (D : RootDatum r n) (v : ℚ) (K : Cochar r → Matrix (Fin m) (Fin m) ℚ)
    (E F : Fin n → Matrix (Fin m) (Fin m) ℚ)
    (h0 : K (cZero r) = 1) (hadd : ∀ mu nu, K mu * K nu = K (cAdd mu nu))
    (hE : ∀ mu j, K mu * E j * K (cNeg mu) = ratZPow v (cPair mu (D.simpleRoot j)) • E j)
    (hF : ∀ mu j, K mu * F j * K (cNeg mu) = ratZPow v (-(cPair mu (D.simpleRoot j))) • F j)
    (hEF : ∀ i j, E i * F j + -(F j * E i) = if i = j then
        (ratZPow v (D.d i) - ratZPow v (-(D.d i)))⁻¹ •
          (K (ssCoroot D i) + -(K (cNeg (ssCoroot D i)))) else 0) :
    ReductiveQGAlg D v (Mat m) where
  zero := (0 : Matrix (Fin m) (Fin m) ℚ)
  one := (1 : Matrix (Fin m) (Fin m) ℚ)
  add := fun (x y : Matrix (Fin m) (Fin m) ℚ) => x + y
  neg := fun (x : Matrix (Fin m) (Fin m) ℚ) => -x
  mul := fun (x y : Matrix (Fin m) (Fin m) ℚ) => x * y
  smul := fun (c : ℚ) (x : Matrix (Fin m) (Fin m) ℚ) => c • x
  add_assoc := fun x y z => add_assoc (G := Matrix (Fin m) (Fin m) ℚ) x y z
  add_comm := fun x y => add_comm (G := Matrix (Fin m) (Fin m) ℚ) x y
  zero_add := fun x => zero_add (M := Matrix (Fin m) (Fin m) ℚ) x
  add_neg := fun x => add_neg_cancel (G := Matrix (Fin m) (Fin m) ℚ) x
  mul_assoc := fun x y z => Matrix.mul_assoc (L := x) (M := y) (N := z)
  one_mul := fun x => Matrix.one_mul (M := x)
  mul_one := fun x => Matrix.mul_one (M := x)
  left_distrib := fun x y z => Matrix.mul_add (L := x) (M := y) (N := z)
  right_distrib := fun x y z => Matrix.add_mul (L := x) (M := y) (N := z)
  smul_zero := fun c => smul_zero (A := Matrix (Fin m) (Fin m) ℚ) c
  smul_add := fun c x y => smul_add (M := ℚ) (A := Matrix (Fin m) (Fin m) ℚ) c x y
  smul_mul_left := fun c x y => Matrix.smul_mul (M := x) (N := y) c
  smul_mul_right := fun c x y => Matrix.mul_smul (M := x) (N := y) c
  smul_smul := fun c1 c2 x => smul_smul (α := Matrix (Fin m) (Fin m) ℚ) c1 c2 x
  add_smul := fun c1 c2 x => add_smul (M := Matrix (Fin m) (Fin m) ℚ) c1 c2 x
  one_smul := fun x => one_smul ℚ (x : Matrix (Fin m) (Fin m) ℚ)
  K := K
  E := E
  F := F
  K_zero := h0
  K_add := hadd
  K_E_conj := hE
  K_F_conj := hF
  E_F_comm := hEF

theorem mkQG_mul {r n m : Nat} (D : RootDatum r n) (v : ℚ) K E F h0 hadd hE hF hEF :
    (mkQG (m := m) D v K E F h0 hadd hE hF hEF).mul = matMul := by
  funext A B
  exact (matMul_eq A B).symm

def Kd (v : ℚ) {m : Nat} (mu : Cochar m) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.diagonal fun i => v ^ (mu i)

theorem Kd_zero (v : ℚ) (m : Nat) : Kd v (cZero m) = 1 := by
  simp [Kd, cZero]

theorem Kd_add {v : ℚ} (hv : v ≠ 0) {m : Nat} (mu nu : Cochar m) :
    Kd v mu * Kd v nu = Kd v (cAdd mu nu) := by
  simp [Kd, Matrix.diagonal_mul_diagonal, cAdd, zpow_add₀ hv]

theorem Kd_conj {v : ℚ} (hv : v ≠ 0) {m : Nat} (mu : Cochar m) (M : Matrix (Fin m) (Fin m) ℚ) :
    Kd v mu * M * Kd v (cNeg mu) = Matrix.of fun i j => v ^ (mu i - mu j) * M i j := by
  ext i j
  simp [Kd, Matrix.mul_diagonal, Matrix.diagonal_mul, cNeg, zpow_sub₀ hv, zpow_neg, div_eq_mul_inv]
  ring

def E2 : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := fun _ => !![0, 1; 0, 0]
def F2 : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := fun _ => !![0, 0; 1, 0]

theorem hvv_of {v : ℚ} (hv : v ≠ 0) (hv2 : v * v ≠ 1) : v - v⁻¹ ≠ 0 := by
  rw [sub_ne_zero]; intro h; apply hv2
  calc v * v = v * v⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel₀ hv

def Q2 (v : ℚ) (hv : v ≠ 0) (hv2 : v * v ≠ 1) : ReductiveQGAlg D2 v (Mat 2) :=
  mkQG D2 v (Kd v) E2 F2 (Kd_zero v 2) (Kd_add hv)
    (by
      intro mu j
      rw [Kd_conj hv]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [E2, cPair_eq, Fin.sum_univ_two, vec2, D2, ratZPow_eq] <;> ring_nf)
    (by
      intro mu j
      rw [Kd_conj hv]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [F2, cPair_eq, Fin.sum_univ_two, vec2, D2, ratZPow_eq] <;> ring_nf)
    (by
      intro i j
      have hvv := hvv_of hv hv2
      have h1 : (-1 + v ^ 2) ≠ 0 := by
        intro h; apply hv2; nlinarith
      have h2 : v ^ 2 - 1 ≠ 0 := by
        intro h; apply hv2; nlinarith
      rw [if_pos (Subsingleton.elim i j)]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [E2, F2, Kd, ssCoroot, cSmul, cNeg, D2, vec2, ratZPow_eq, Matrix.mul_apply,
          Fin.sum_univ_two] <;> field_simp <;> ring)

def D3 : RootDatum 3 2 where
  simpleCoroot := ![vec3 1 (-1) 0, vec3 0 1 (-1)]
  simpleRoot := ![vec3 1 (-1) 0, vec3 0 1 (-1)]
  d := fun _ => 1
  d_pos := by decide
  cartan_diag := by decide
  cartan_off_nonpos := by decide
  symm := by decide

def E3 : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]
def F3 : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]]

def Q3 (v : ℚ) (hv : v ≠ 0) (hv2 : v * v ≠ 1) : ReductiveQGAlg D3 v (Mat 3) :=
  mkQG D3 v (Kd v) E3 F3 (Kd_zero v 3) (Kd_add hv)
    (by
      intro mu j
      rw [Kd_conj hv]
      ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [E3, cPair_eq, Fin.sum_univ_three, vec3, D3, ratZPow_eq] <;> ring_nf)
    (by
      intro mu j
      rw [Kd_conj hv]
      ext a b
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [F3, cPair_eq, Fin.sum_univ_three, vec3, D3, ratZPow_eq] <;> ring_nf)
    (by
      intro i j
      have hvv := hvv_of hv hv2
      have h1 : (-1 + v ^ 2) ≠ 0 := by
        intro h; apply hv2; nlinarith
      have h2 : v ^ 2 - 1 ≠ 0 := by
        intro h; apply hv2; nlinarith
      fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [E3, F3, Kd, ssCoroot, cSmul, cNeg, D3, vec3, ratZPow_eq, Matrix.mul_apply,
          Fin.sum_univ_three] <;> field_simp <;> ring)

end OMA.P_mo_449132

theorem OMA.solution : type_of% @OMA.S_mo_449132.main := by
  refine ⟨OMA.P_mo_449132.part1, OMA.P_mo_449132.part2,
    ⟨OMA.P_mo_449132.D2, rfl, rfl, rfl, ?_,
      fun v A Q hv hv2 => OMA.P_mo_449132.casimir v A Q hv hv2, ?_⟩,
    ⟨OMA.P_mo_449132.D3, rfl, rfl, rfl, rfl, ?_, ?_⟩⟩
  · intro i
    show cPair (vec2 1 1) (vec2 1 (-1)) = 0
    decide
  · intro v hv hv2
    have hv1 : v ≠ 1 := by
      rintro rfl; exact hv2 (by norm_num)
    refine ⟨OMA.P_mo_449132.Q2 v hv hv2, OMA.P_mo_449132.mkQG_mul .., ?_, ?_, ?_, ?_, ?_⟩
    · intro mu
      simp [OMA.P_mo_449132.Q2, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd,
        OMA.P_mo_449132.ratZPow_eq]
    · intro mu
      simp [OMA.P_mo_449132.Q2, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd,
        OMA.P_mo_449132.ratZPow_eq]
    · simp [OMA.P_mo_449132.Q2, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec2]
    · simp [OMA.P_mo_449132.Q2, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec2]
    · simp [OMA.P_mo_449132.Q2, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec2, hv1]
  · show ∀ i : Fin 2, cPair (vec3 1 1 1) (OMA.P_mo_449132.D3.simpleRoot i) = 0
    decide
  · intro v hv hv2
    refine ⟨OMA.P_mo_449132.Q3 v hv hv2, OMA.P_mo_449132.mkQG_mul .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.P_mo_449132.Q3, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec3]
    · simp [OMA.P_mo_449132.Q3, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec3]
    · simp [OMA.P_mo_449132.Q3, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.Kd, vec3]
    all_goals
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [qSerreExpr, OMA.P_mo_449132.Q3, OMA.P_mo_449132.mkQG, OMA.P_mo_449132.E3,
          OMA.P_mo_449132.F3, Matrix.mul_apply, Fin.sum_univ_three]
