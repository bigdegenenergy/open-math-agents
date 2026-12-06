import OMAStatements.S_mo_455351

open OMA.S_mo_455351 Matrix BigOperators
open scoped TensorProduct

namespace OMA.P_mo_455351

section Helpers

lemma map_pow_mat {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : Mat n R) :
    ∀ k : ℕ, (M ^ k).map f = (M.map f) ^ k
  | 0 => by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | k + 1 => by rw [pow_succ, pow_succ, Matrix.map_mul, map_pow_mat f M k]

lemma map_det_mat {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : Mat n R) :
    f M.det = (M.map f).det :=
  RingHom.map_det f M

lemma map_add_mat {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : Mat n R) :
    (A + B).map f = A.map f + B.map f := by
  ext i j; simp

lemma map_sub_mat {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : Mat n R) :
    (A - B).map f = A.map f - B.map f := by
  ext i j; simp

lemma sum_smul_single {n : ℕ} {R : Type*} [CommRing R] (M : Mat n R) :
    ∑ a : Fin n, ∑ b : Fin n, M a b • Matrix.single a b (1 : R) = M := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    simp [hai]
  · intro h; exact absurd (Finset.mem_univ i) h

end Helpers

section ReducedOfSmooth

lemma isReduced_of_isStandardSmooth_field (K : Type*) [Field K] (B : Type*) [CommRing B]
    [Algebra K B] [Algebra.IsStandardSmooth K B] : IsReduced B := by
  obtain ⟨m, g, _, hg⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (RingHom.isStandardSmooth_algebraMap.mpr ‹Algebra.IsStandardSmooth K B›)
  let P := MvPolynomial (Fin m) K
  algebraize [g]
  have hEt : Algebra.Etale P B := RingHom.etale_algebraMap.mp hg
  have : Algebra.Smooth P B := inferInstance
  have : Module.Flat P B := Algebra.Smooth.flat P B
  have : Algebra.FormallyUnramified P B := inferInstance
  let L := FractionRing P
  have h_inj_PL : Function.Injective (Algebra.linearMap P L) := IsFractionRing.injective P L
  have h_inj_tensor : Function.Injective ((Algebra.linearMap P L).rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap P L) h_inj_PL
  let e : P ⊗[P] B ≃ₗ[P] B := TensorProduct.lid P B
  have h_inj : Function.Injective
      (Algebra.TensorProduct.includeRight (R := P) (A := L) (B := B)) := by
    intro b₁ b₂ h
    apply e.symm.injective
    apply h_inj_tensor
    simpa [e, Algebra.TensorProduct.includeRight_apply] using h
  have : Algebra.FormallyUnramified L (L ⊗[P] B) := inferInstance
  have : IsReduced (L ⊗[P] B) := Algebra.FormallyUnramified.isReduced_of_field L (L ⊗[P] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight (R := P) (A := L) (B := B)) h_inj

lemma isReduced_of_smooth_field (K : Type*) [Field K] (S : Type*) [CommRing S] [Algebra K S]
    [Algebra.Smooth K S] : IsReduced S := by
  obtain ⟨t, ht_top, ht_ss⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K S
  refine ⟨fun x hx ↦ ?_⟩
  let I : Ideal S := {
    carrier := {y : S | y * x = 0}
    add_mem' := fun {a b} ha hb ↦ by dsimp at ha hb ⊢; rw [add_mul, ha, hb, add_zero]
    zero_mem' := by simp
    smul_mem' := fun c {a} ha ↦ by dsimp at ha ⊢; rw [mul_assoc, ha, mul_zero]
  }
  have ht_rad : t ⊆ I.radical := by
    intro f hf
    have : Algebra.IsStandardSmooth K (Localization.Away f) := ht_ss f hf
    have : IsReduced (Localization.Away f) :=
      isReduced_of_isStandardSmooth_field K (Localization.Away f)
    have h0 : algebraMap S (Localization.Away f) x = 0 :=
      IsNilpotent.eq_zero (hx.map (algebraMap S (Localization.Away f)))
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
      (Localization.Away f) x).mp h0
    exact ⟨m, hm⟩
  have h_top : I.radical = ⊤ := eq_top_iff.mpr (ht_top ▸ Ideal.span_le.mpr ht_rad)
  have h1 : (1 : S) ∈ I.radical := h_top ▸ Submodule.mem_top
  obtain ⟨k, hk⟩ := h1
  simpa [I] using hk

end ReducedOfSmooth

section TraceVanishing

lemma mul_eq_zero_of_sq_zero {n : ℕ} {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {M N : Mat n B} (hM : ∀ i j, M i j ∈ I) (hN : ∀ i j, N i j ∈ I) : M * N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hmem : M i k * N k j ∈ I ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (hM i k) (hN k j)
  rw [hI] at hmem
  exact hmem

lemma mul_mem_left {n : ℕ} {B : Type*} [CommRing B] {I : Ideal B}
    (A : Mat n B) {M : Mat n B} (hM : ∀ i j, M i j ∈ I) : ∀ i j, (A * M) i j ∈ I := by
  intro i j
  simp only [Matrix.mul_apply]
  exact I.sum_mem fun k _ ↦ I.mul_mem_left (A i k) (hM k j)

lemma comm_mul_of_bracket_mem {n : ℕ} {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {X Y M : Mat n B} (hE : ∀ i j, bracket X Y i j ∈ I) (hM : ∀ i j, M i j ∈ I) :
    Y * X * M = X * Y * M := by
  have h := mul_eq_zero_of_sq_zero hI hE hM
  rw [bracket, sub_mul, sub_eq_zero] at h
  exact h.symm

lemma y_mul_xpow_mul {n : ℕ} {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {X Y : Mat n B} (hE : ∀ i j, bracket X Y i j ∈ I) :
    ∀ (a : ℕ) {M : Mat n B}, (∀ i j, M i j ∈ I) → Y * X ^ a * M = X ^ a * Y * M
  | 0, _, _ => by simp
  | a + 1, M, hM => by
    calc Y * X ^ (a + 1) * M
        = Y * X * (X ^ a * M) := by rw [pow_succ']; simp only [mul_assoc]
      _ = X * Y * (X ^ a * M) := comm_mul_of_bracket_mem hI hE (mul_mem_left (X ^ a) hM)
      _ = X * (Y * X ^ a * M) := by simp only [mul_assoc]
      _ = X * (X ^ a * Y * M) := by rw [y_mul_xpow_mul hI hE a hM]
      _ = X ^ (a + 1) * Y * M := by rw [pow_succ']; simp only [mul_assoc]

lemma ypow_mul_xpow_mul {n : ℕ} {B : Type*} [CommRing B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {X Y : Mat n B} (hE : ∀ i j, bracket X Y i j ∈ I) :
    ∀ (b a : ℕ) {M : Mat n B}, (∀ i j, M i j ∈ I) → Y ^ b * X ^ a * M = X ^ a * Y ^ b * M
  | 0, _, _, _ => by simp
  | b + 1, a, M, hM => by
    calc Y ^ (b + 1) * X ^ a * M
        = Y * (Y ^ b * X ^ a * M) := by rw [pow_succ']; simp only [mul_assoc]
      _ = Y * (X ^ a * Y ^ b * M) := by rw [ypow_mul_xpow_mul hI hE b a hM]
      _ = Y * X ^ a * (Y ^ b * M) := by simp only [mul_assoc]
      _ = X ^ a * Y * (Y ^ b * M) := y_mul_xpow_mul hI hE a (mul_mem_left (Y ^ b) hM)
      _ = X ^ a * Y ^ (b + 1) * M := by rw [pow_succ']; simp only [mul_assoc]

lemma comm_pow_right {R : Type*} [Ring R] (A C : R) :
    ∀ k : ℕ, A * C ^ (k + 1) - C ^ (k + 1) * A =
      ∑ j : Fin (k + 1), C ^ (j : ℕ) * (A * C - C * A) * C ^ (k - (j : ℕ))
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := comm_pow_right A C k
    have hsplit : A * C ^ (k + 2) - C ^ (k + 2) * A =
        (A * C ^ (k + 1) - C ^ (k + 1) * A) * C + C ^ (k + 1) * (A * C - C * A) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have hj : k + 1 - (j : ℕ) = (k - (j : ℕ)) + 1 := by omega
      simp only [Fin.coe_castSucc, hj, pow_succ, mul_assoc]
    · simp

lemma comm_pow_left {R : Type*} [Ring R] (A C : R) :
    ∀ k : ℕ, A ^ (k + 1) * C - C * A ^ (k + 1) =
      ∑ i : Fin (k + 1), A ^ (i : ℕ) * (A * C - C * A) * A ^ (k - (i : ℕ))
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := comm_pow_left A C k
    have hsplit : A ^ (k + 2) * C - C * A ^ (k + 2) =
        (A ^ (k + 1) * C - C * A ^ (k + 1)) * A + A ^ (k + 1) * (A * C - C * A) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]
      abel
    rw [hsplit, ih, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hi : k + 1 - (i : ℕ) = (k - (i : ℕ)) + 1 := by omega
      simp only [Fin.coe_castSucc, hi, pow_succ, mul_assoc]
    · simp

lemma trace_pow_mul_bracket_eq_zero {n : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    {I : Ideal B} (hI : I ^ 2 = ⊥) {X Y : Mat n B}
    (hE : ∀ i j, bracket X Y i j ∈ I) (a b : ℕ) :
    Matrix.trace (X ^ a * Y ^ b * bracket X Y) = 0 := by
  have h0 : Matrix.trace (X ^ (a + 1) * Y ^ (b + 1) - Y ^ (b + 1) * X ^ (a + 1)) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [comm_pow_left X (Y ^ (b + 1)) a, Matrix.trace_sum] at h0
  have h1 : ∀ i : Fin (a + 1),
      Matrix.trace (X ^ (i : ℕ) * (X * Y ^ (b + 1) - Y ^ (b + 1) * X) * X ^ (a - (i : ℕ))) =
      Matrix.trace (X ^ a * (X * Y ^ (b + 1) - Y ^ (b + 1) * X)) := by
    intro i
    rw [Matrix.trace_mul_cycle, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  rw [comm_pow_right X Y b, Finset.mul_sum, Matrix.trace_sum] at h0
  have h2 : ∀ j : Fin (b + 1),
      Matrix.trace (X ^ a * (Y ^ (j : ℕ) * (X * Y - Y * X) * Y ^ (b - (j : ℕ)))) =
      Matrix.trace (X ^ a * Y ^ b * bracket X Y) := by
    intro j
    have hcyc : Matrix.trace (X ^ a * (Y ^ (j : ℕ) * bracket X Y * Y ^ (b - (j : ℕ)))) =
        Matrix.trace (Y ^ (b - (j : ℕ)) * X ^ a * (Y ^ (j : ℕ) * bracket X Y)) := by
      have := Matrix.trace_mul_comm (X ^ a * (Y ^ (j : ℕ) * bracket X Y)) (Y ^ (b - (j : ℕ)))
      simpa only [mul_assoc] using this
    rw [show X * Y - Y * X = bracket X Y from rfl, hcyc,
      ypow_mul_xpow_mul hI hE (b - (j : ℕ)) a (mul_mem_left (Y ^ (j : ℕ)) hE)]
    simp only [mul_assoc, ← mul_assoc (Y ^ (b - (j : ℕ))) (Y ^ (j : ℕ)), ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  have hnz : ((a + 1 : ℂ) * (b + 1 : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_add_one_ne_zero a) (Nat.cast_add_one_ne_zero b)
  have hmul : algebraMap ℂ B ((a + 1 : ℂ) * (b + 1 : ℂ)) *
      Matrix.trace (X ^ a * Y ^ b * bracket X Y) = 0 := by
    simpa only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one,
      mul_assoc] using h0
  have hinv := congrArg (algebraMap ℂ B ((a + 1 : ℂ) * (b + 1 : ℂ))⁻¹ * ·) hmul
  rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hnz, map_one, one_mul] at hinv
  exact hinv

lemma trace_pow_linComb_mul_bracket_aux {n : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    {I : Ideal B} (hI : I ^ 2 = ⊥) {X Y : Mat n B}
    (hE : ∀ i j, bracket X Y i j ∈ I) (t : ℂ) :
    ∀ (k a b : ℕ),
      Matrix.trace (X ^ a * Y ^ b * (X + algebraMap ℂ B t • Y) ^ k * bracket X Y) = 0
  | 0, a, b => by
    simpa using trace_pow_mul_bracket_eq_zero hI hE a b
  | k + 1, a, b => by
    set M := (X + algebraMap ℂ B t • Y) ^ k * bracket X Y
    have hM : ∀ i j, M i j ∈ I := mul_mem_left _ hE
    have hsplit : X ^ a * Y ^ b * (X + algebraMap ℂ B t • Y) ^ (k + 1) * bracket X Y =
        X ^ a * (Y ^ b * X * M) + algebraMap ℂ B t • (X ^ a * Y ^ (b + 1) * M) := by
      calc X ^ a * Y ^ b * (X + algebraMap ℂ B t • Y) ^ (k + 1) * bracket X Y
          = X ^ a * Y ^ b * ((X + algebraMap ℂ B t • Y) * M) := by
            rw [pow_succ']; simp only [M, mul_assoc]
        _ = X ^ a * Y ^ b * (X * M + algebraMap ℂ B t • (Y * M)) := by
            rw [add_mul, smul_mul_assoc]
        _ = X ^ a * Y ^ b * (X * M) + algebraMap ℂ B t • (X ^ a * Y ^ b * (Y * M)) := by
            rw [mul_add, mul_smul_comm]
        _ = X ^ a * (Y ^ b * X * M) + algebraMap ℂ B t • (X ^ a * Y ^ (b + 1) * M) := by
            rw [pow_succ]; simp only [mul_assoc]
    rw [hsplit, Matrix.trace_add, Matrix.trace_smul]
    have hcomm : Y ^ b * X * M = X * Y ^ b * M := by
      simpa using ypow_mul_xpow_mul hI hE b 1 hM
    rw [hcomm]
    have hterm1 : X ^ a * (X * Y ^ b * M) =
        X ^ (a + 1) * Y ^ b * (X + algebraMap ℂ B t • Y) ^ k * bracket X Y := by
      rw [pow_succ]; simp only [M, mul_assoc]
    have hterm2 : X ^ a * Y ^ (b + 1) * M =
        X ^ a * Y ^ (b + 1) * (X + algebraMap ℂ B t • Y) ^ k * bracket X Y := by
      simp only [M, mul_assoc]
    rw [hterm1, hterm2, trace_pow_linComb_mul_bracket_aux hI hE t k (a + 1) b,
      trace_pow_linComb_mul_bracket_aux hI hE t k a (b + 1), smul_zero, add_zero]

lemma trace_linComb_pow_mul_bracket_eq_zero {n : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    {I : Ideal B} (hI : I ^ 2 = ⊥) {X Y : Mat n B}
    (hE : ∀ i j, bracket X Y i j ∈ I) (t : ℂ) (k : ℕ) :
    Matrix.trace ((X + algebraMap ℂ B t • Y) ^ k * bracket X Y) = 0 := by
  simpa using trace_pow_linComb_mul_bracket_aux hI hE t k 0 0

end TraceVanishing

section LinearAlgebra

variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

def colMat (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (j : Fin n) : Mat n R :=
  (X + algebraMap ℂ R (s j).1 • Y) ^ (s j).2

def Lmap (X Y : Mat n R) : Mat n R × Mat n R →ₗ[R] Mat n R where
  toFun p := bracket p.1 Y + bracket X p.2
  map_add' p q := by simp [bracket, add_mul, mul_add]; abel
  map_smul' r p := by
    simp only [bracket, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]

def piMap (s : Fin n → ℂ × ℕ) (X Y : Mat n R) : Mat n R →ₗ[R] (Fin n → R) where
  toFun M j := Matrix.trace (colMat s X Y j * M)
  map_add' M N := by ext j; simp [mul_add]
  map_smul' r M := by ext j; simp [mul_smul_comm]

def iotaMap (v : Fin n → R) (ginv : Mat n R) : (Fin n → R) →ₗ[R] Mat n R where
  toFun w := Matrix.of fun l k ↦ v l * (ginvᵀ *ᵥ w) k
  map_add' w₁ w₂ := by
    ext l k
    simp only [Matrix.of_apply, Matrix.add_apply, mulVec_add, Pi.add_apply, mul_add]
  map_smul' r w := by
    ext l k
    simp only [Matrix.of_apply, Matrix.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_left_comm]

def LstarMap (X Y : Mat n R) : Mat n R →ₗ[R] Mat n R × Mat n R where
  toFun Z := (bracket Y Z, bracket Z X)
  map_add' Z₁ Z₂ := by ext <;> simp [bracket, mul_add, add_mul] <;> abel
  map_smul' r Z := by
    ext <;> simp [bracket, smul_sub, smul_mul_assoc, mul_smul_comm]

def piStarMap (s : Fin n → ℂ × ℕ) (X Y : Mat n R) : (Fin n → R) →ₗ[R] Mat n R where
  toFun c := ∑ j : Fin n, c j • colMat s X Y j
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, smul_smul]

lemma piMap_iotaMap (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R)
    (ginv : Mat n R) (hinv : ginv * frame s X Y v = 1) (w : Fin n → R) :
    piMap s X Y (iotaMap v ginv w) = w := by
  ext j
  simp only [piMap, iotaMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.of_apply]
  have h1 : ∀ k : Fin n,
      (∑ l : Fin n, colMat s X Y j k l * (v l * (ginvᵀ *ᵥ w) k)) =
      frame s X Y v k j * (ginvᵀ *ᵥ w) k := by
    intro k
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    rfl
  simp_rw [h1]
  have h2 : ∑ k : Fin n, frame s X Y v k j * (ginvᵀ *ᵥ w) k =
      ∑ m : Fin n, (∑ k : Fin n, ginv m k * frame s X Y v k j) * w m := by
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [h2]
  have h3 : ∀ m : Fin n, (∑ k : Fin n, ginv m k * frame s X Y v k j) = (1 : Mat n R) m j := by
    intro m
    rw [← hinv, Matrix.mul_apply]
  simp_rw [h3, Matrix.one_apply]
  simp

lemma comm_colMat_left (s : Fin n → ℂ × ℕ) {X Y : Mat n R} (hXY : X * Y = Y * X) (j : Fin n) :
    X * colMat s X Y j = colMat s X Y j * X := by
  have hcomm : Commute X (X + algebraMap ℂ R (s j).1 • Y) := by
    rw [Commute, SemiconjBy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hXY]
  exact hcomm.pow_right (s j).2

lemma comm_colMat_right (s : Fin n → ℂ × ℕ) {X Y : Mat n R} (hXY : X * Y = Y * X) (j : Fin n) :
    Y * colMat s X Y j = colMat s X Y j * Y := by
  have hcomm : Commute Y (X + algebraMap ℂ R (s j).1 • Y) := by
    rw [Commute, SemiconjBy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hXY]
  exact hcomm.pow_right (s j).2

lemma piMap_Lmap (s : Fin n → ℂ × ℕ) {X Y : Mat n R} (hXY : X * Y = Y * X)
    (p : Mat n R × Mat n R) : piMap s X Y (Lmap X Y p) = 0 := by
  ext j
  simp only [piMap, Lmap, bracket, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  rw [mul_add, Matrix.trace_add, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (colMat s X Y j * (p.1 * Y)) =
      Matrix.trace (colMat s X Y j * (Y * p.1)) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, comm_colMat_right s hXY j, mul_assoc]
  have h2 : Matrix.trace (colMat s X Y j * (X * p.2)) =
      Matrix.trace (colMat s X Y j * (p.2 * X)) := by
    rw [← mul_assoc, ← comm_colMat_left s hXY j, mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
  rw [h1, h2, sub_self, sub_self, add_zero]

lemma ker_LstarMap_le_range_piStarMap (s : Fin n → ℂ × ℕ) {X Y : Mat n R} (hXY : X * Y = Y * X)
    (v : Fin n → R) (ginv : Mat n R) (hinvL : ginv * frame s X Y v = 1)
    (hinvR : frame s X Y v * ginv = 1) :
    LinearMap.ker (LstarMap X Y) ≤ LinearMap.range (piStarMap s X Y) := by
  intro Z hZ
  rw [LinearMap.mem_ker] at hZ
  have hZY : Y * Z = Z * Y := sub_eq_zero.mp (congrArg Prod.fst hZ)
  have hZX : Z * X = X * Z := sub_eq_zero.mp (congrArg Prod.snd hZ)
  let c : Fin n → R := ginv *ᵥ (Z *ᵥ v)
  refine ⟨c, ?_⟩
  set Z' := piStarMap s X Y c
  have hZ'v : Z' *ᵥ v = Z *ᵥ v := by
    have h1 : Z' *ᵥ v = frame s X Y v *ᵥ c := by
      ext i
      simp only [Z', piStarMap, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, frame, colMat,
        Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, mulVec_mulVec, hinvR, one_mulVec]
  have hZcomm : ∀ j : Fin n, Z * colMat s X Y j = colMat s X Y j * Z := by
    intro j
    have hc : Commute Z (X + algebraMap ℂ R (s j).1 • Y) := by
      rw [Commute, SemiconjBy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZX, hZY]
    exact hc.pow_right (s j).2
  have hZ'comm : ∀ j : Fin n, Z' * colMat s X Y j = colMat s X Y j * Z' := by
    intro j
    have hZ'X : Z' * X = X * Z' := by
      simp only [Z', piStarMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [comm_colMat_left s hXY m]
    have hZ'Y : Z' * Y = Y * Z' := by
      simp only [Z', piStarMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [comm_colMat_right s hXY m]
    have hc : Commute Z' (X + algebraMap ℂ R (s j).1 • Y) := by
      rw [Commute, SemiconjBy, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hZ'X, hZ'Y]
    exact hc.pow_right (s j).2
  have hmul : Z' * frame s X Y v = Z * frame s X Y v := by
    ext i j
    have hcol : ∀ (M : Mat n R), (M * frame s X Y v) i j = ((M * colMat s X Y j) *ᵥ v) i := by
      intro M
      simp only [Matrix.mul_apply, frame, colMat, Matrix.of_apply, mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hcol Z', hcol Z, hZ'comm j, hZcomm j, ← mulVec_mulVec, ← mulVec_mulVec, hZ'v]
  calc Z' = Z' * (frame s X Y v * ginv) := by rw [hinvR, mul_one]
    _ = (Z' * frame s X Y v) * ginv := by rw [mul_assoc]
    _ = (Z * frame s X Y v) * ginv := by rw [hmul]
    _ = Z * (frame s X Y v * ginv) := by rw [mul_assoc]
    _ = Z := by rw [hinvR, mul_one]

lemma trace_mul_Lmap (X Y Z : Mat n R) (p : Mat n R × Mat n R) :
    Matrix.trace (Z * Lmap X Y p) =
      Matrix.trace ((LstarMap X Y Z).1 * p.1) + Matrix.trace ((LstarMap X Y Z).2 * p.2) := by
  simp only [Lmap, LstarMap, bracket, LinearMap.coe_mk, AddHom.coe_mk, mul_add, mul_sub, sub_mul,
    Matrix.trace_add, Matrix.trace_sub]
  have h1 : Matrix.trace (Z * (p.1 * Y)) = Matrix.trace (Y * Z * p.1) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
  have h2 : Matrix.trace (Z * (Y * p.1)) = Matrix.trace (Z * Y * p.1) := by
    rw [mul_assoc]
  have h3 : Matrix.trace (Z * (X * p.2)) = Matrix.trace (Z * X * p.2) := by
    rw [mul_assoc]
  have h4 : Matrix.trace (Z * (p.2 * X)) = Matrix.trace (X * Z * p.2) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
  rw [h1, h2, h3, h4]

section FieldCase

variable {k : Type*} [Field k] [Algebra ℂ k]

def traceDualLin : Mat n k →ₗ[k] Module.Dual k (Mat n k) where
  toFun A :=
    { toFun := fun C ↦ Matrix.trace (A * C)
      map_add' := fun C₁ C₂ ↦ by simp [mul_add]
      map_smul' := fun r C ↦ by simp [mul_smul_comm] }
  map_add' A₁ A₂ := by
    ext C
    simp [add_mul]
  map_smul' r A := by
    ext C
    simp [smul_mul_assoc]

lemma traceDualLin_injective : Function.Injective (traceDualLin (n := n) (k := k)) := by
  intro A₁ A₂ h
  rw [← sub_eq_zero]
  ext i j
  have h0 : Matrix.trace ((A₁ - A₂) * Matrix.single j i (1 : k)) = 0 := by
    have := LinearMap.congr_fun h (Matrix.single j i (1 : k))
    have hsub := sub_eq_zero.mpr this
    simpa [traceDualLin, sub_mul, Matrix.trace_sub] using hsub
  have htr : Matrix.trace ((A₁ - A₂) * Matrix.single j i (1 : k)) = (A₁ - A₂) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro a _ hai
      apply Finset.sum_eq_zero
      intro b _
      simp [Ne.symm hai]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [htr] at h0
  exact h0

noncomputable def traceDualEquiv : Mat n k ≃ₗ[k] Module.Dual k (Mat n k) :=
  LinearEquiv.ofBijective traceDualLin
    ⟨traceDualLin_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq.symm)).mp traceDualLin_injective⟩

noncomputable def prodTraceDualEquiv :
    (Mat n k × Mat n k) ≃ₗ[k] Module.Dual k (Mat n k × Mat n k) :=
  (traceDualEquiv.prodCongr traceDualEquiv).trans (Module.dualProdDualEquivDual k (Mat n k) (Mat n k))

lemma ker_piMap_le_range_Lmap_field (s : Fin n → ℂ × ℕ) {X Y : Mat n k} (hXY : X * Y = Y * X)
    (v : Fin n → k) (ginv : Mat n k) (hinvL : ginv * frame s X Y v = 1)
    (hinvR : frame s X Y v * ginv = 1) :
    LinearMap.ker (piMap s X Y) ≤ LinearMap.range (Lmap X Y) := by
  have hle : LinearMap.range (Lmap X Y) ≤ LinearMap.ker (piMap s X Y) := by
    rintro _ ⟨p, rfl⟩
    exact piMap_Lmap s hXY p
  suffices hfr : Module.finrank k (LinearMap.ker (piMap s X Y)) ≤
      Module.finrank k (LinearMap.range (Lmap X Y)) by
    exact (Submodule.eq_of_le_of_finrank_le hle hfr).symm.le
  have hdual : prodTraceDualEquiv.toLinearMap.comp (LstarMap X Y) =
      (Lmap X Y).dualMap.comp traceDualEquiv.toLinearMap := by
    apply LinearMap.ext
    intro Z
    apply LinearMap.ext
    intro p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.dualMap_apply,
      prodTraceDualEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Module.dualProdDualEquivDual_apply, traceDualEquiv, LinearEquiv.ofBijective_apply,
      traceDualLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact (trace_mul_Lmap X Y Z p).symm
  have hrank_eq : Module.finrank k (LinearMap.range (LstarMap X Y)) =
      Module.finrank k (LinearMap.range (Lmap X Y)) := by
    calc Module.finrank k (LinearMap.range (LstarMap X Y))
        = Module.finrank k (LinearMap.range (prodTraceDualEquiv.toLinearMap.comp (LstarMap X Y))) := by
          rw [LinearMap.range_comp,
            LinearEquiv.finrank_map_eq prodTraceDualEquiv (LinearMap.range (LstarMap X Y))]
      _ = Module.finrank k (LinearMap.range ((Lmap X Y).dualMap.comp traceDualEquiv.toLinearMap)) := by
          rw [hdual]
      _ = Module.finrank k (LinearMap.range (Lmap X Y).dualMap) := by
          rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
      _ = Module.finrank k (LinearMap.range (Lmap X Y)) :=
          LinearMap.finrank_range_dualMap_eq_finrank_range (Lmap X Y)
  have hpi_surj : Function.Surjective (piMap s X Y) :=
    Function.RightInverse.surjective (piMap_iotaMap s X Y v ginv hinvL)
  have hpi_rn := LinearMap.finrank_range_add_finrank_ker (piMap s X Y)
  rw [LinearMap.range_eq_top.mpr hpi_surj, finrank_top] at hpi_rn
  have hLstar_rn := LinearMap.finrank_range_add_finrank_ker (LstarMap X Y)
  have hker_le : Module.finrank k (LinearMap.ker (LstarMap X Y)) ≤
      Module.finrank k (Fin n → k) := by
    calc Module.finrank k (LinearMap.ker (LstarMap X Y))
        ≤ Module.finrank k (LinearMap.range (piStarMap s X Y)) :=
          Submodule.finrank_mono (ker_LstarMap_le_range_piStarMap s hXY v ginv hinvL hinvR)
      _ ≤ Module.finrank k (Fin n → k) :=
          LinearMap.finrank_range_le (piStarMap s X Y)
  omega

end FieldCase

lemma ker_piMap_le_range_Lmap (s : Fin n → ℂ × ℕ) {X Y : Mat n R} (hXY : X * Y = Y * X)
    (v : Fin n → R) (ginv : Mat n R) (hinvL : ginv * frame s X Y v = 1)
    (hinvR : frame s X Y v * ginv = 1) :
    LinearMap.ker (piMap s X Y) ≤ LinearMap.range (Lmap X Y) := by
  let K := LinearMap.ker (piMap s X Y)
  let L₁ : Mat n R × Mat n R →ₗ[R] K :=
    LinearMap.codRestrict K (Lmap X Y) (fun p ↦ piMap_Lmap s hXY p)
  suffices htop : LinearMap.range L₁ = ⊤ by
    intro M hM
    have hmem : (⟨M, hM⟩ : K) ∈ LinearMap.range L₁ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, congrArg Subtype.val hp⟩
  let proj : Mat n R →ₗ[R] K :=
    LinearMap.codRestrict K (LinearMap.id - (iotaMap v ginv).comp (piMap s X Y)) (fun M ↦ by
      show piMap s X Y (M - iotaMap v ginv (piMap s X Y M)) = 0
      rw [map_sub, piMap_iotaMap s X Y v ginv hinvL, sub_self])
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨M, hM⟩
    refine ⟨M, Subtype.ext ?_⟩
    simp [proj, LinearMap.mem_ker.mp hM]
  have : Module.Finite R K := Module.Finite.of_surjective proj hproj_surj
  let Q := K ⧸ LinearMap.range L₁
  have : Module.Finite R Q :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  by_contra hne
  have : Nontrivial Q := by
    have hex_not : ∃ x : K, x ∉ LinearMap.range L₁ := by
      by_contra hall
      push_neg at hall
      exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨x, hx⟩ := hex_not
    refine ⟨Submodule.Quotient.mk x, 0, ?_⟩
    rw [ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hx
  have hann_ne : Module.annihilator R Q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ Module.annihilator R Q := htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := exists_ne (0 : Q)
    exact hq (by simpa using Module.mem_annihilator.mp h1 q)
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Module.annihilator R Q) hann_ne
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  let φ : R →ₐ[ℂ] R ⧸ m := Ideal.Quotient.mkₐ ℂ m
  have hle_smul : (⊤ : Submodule R Q) ≤ m • (⊤ : Submodule R Q) := by
    intro q _
    obtain ⟨⟨M, hM⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    let Xk := X.map φ
    let Yk := Y.map φ
    let vk := φ ∘ v
    let ginvk := ginv.map φ
    have hXYk : Xk * Yk = Yk * Xk := by
      have := congrArg (Matrix.map · φ) hXY
      simpa [Xk, Yk, Matrix.map_mul] using this
    have hcolk : ∀ j, colMat s Xk Yk j = (colMat s X Y j).map φ := by
      intro j
      have hbase : Xk + algebraMap ℂ (R ⧸ m) (s j).1 • Yk =
          (X + algebraMap ℂ R (s j).1 • Y).map φ.toRingHom := by
        ext a b
        simp [Xk, Yk, φ.commutes]
      rw [colMat, colMat, hbase, ← map_pow_mat φ.toRingHom]
      rfl
    have hframek : frame s Xk Yk vk = (frame s X Y v).map φ := by
      ext i j
      simp only [frame, Matrix.of_apply, Matrix.map_apply, vk]
      have hpow := hcolk j
      simp only [colMat] at hpow
      rw [hpow]
      simp only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]
    have hinvLk : ginvk * frame s Xk Yk vk = 1 := by
      rw [hframek]
      have := congrArg (Matrix.map · φ) hinvL
      simpa [ginvk, Matrix.map_mul, Matrix.map_one] using this
    have hinvRk : frame s Xk Yk vk * ginvk = 1 := by
      rw [hframek]
      have := congrArg (Matrix.map · φ) hinvR
      simpa [ginvk, Matrix.map_mul, Matrix.map_one] using this
    have hMk : M.map φ ∈ LinearMap.ker (piMap s Xk Yk) := by
      rw [LinearMap.mem_ker]
      ext j
      have h0 : φ (piMap s X Y M j) = 0 := by
        rw [LinearMap.mem_ker.mp hM, Pi.zero_apply, map_zero]
      have hmul : colMat s Xk Yk j * M.map φ = (colMat s X Y j * M).map φ := by
        rw [hcolk j, ← Matrix.map_mul]
      simpa only [piMap, LinearMap.coe_mk, AddHom.coe_mk, hmul, Matrix.trace, Matrix.diag_apply,
        Matrix.map_apply, Pi.zero_apply, ← map_sum] using h0
    obtain ⟨⟨dXk, dYk⟩, hd⟩ := ker_piMap_le_range_Lmap_field s hXYk vk ginvk hinvLk hinvRk hMk
    have hsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective
    let dX : Mat n R := Matrix.of fun i j ↦ (hsurj (dXk i j)).choose
    let dY : Mat n R := Matrix.of fun i j ↦ (hsurj (dYk i j)).choose
    have hdX : dX.map φ = dXk := by ext i j; exact (hsurj (dXk i j)).choose_spec
    have hdY : dY.map φ = dYk := by ext i j; exact (hsurj (dYk i j)).choose_spec
    let D : Mat n R := M - Lmap X Y (dX, dY)
    have hDK : D ∈ K := K.sub_mem hM (piMap_Lmap s hXY (dX, dY))
    have hDmem : ∀ i j, D i j ∈ m := by
      intro i j
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change φ (D i j) = 0
      have hDmap : D.map φ = 0 := by
        have hLm : (Lmap X Y (dX, dY)).map φ.toRingHom = Lmap Xk Yk (dXk, dYk) := by
          simp only [Lmap, bracket, LinearMap.coe_mk, AddHom.coe_mk, map_add_mat,
            map_sub_mat, Matrix.map_mul]
          change dX.map φ * Y.map φ - Y.map φ * dX.map φ +
            (X.map φ * dY.map φ - dY.map φ * X.map φ) = _
          rw [hdX, hdY]
        change (M - Lmap X Y (dX, dY)).map φ.toRingHom = 0
        rw [map_sub_mat, hLm]
        simpa [hd] using sub_self (M.map φ)
      exact congrFun (congrFun hDmap i) j
    have hD_eq : (⟨D, hDK⟩ : K) = ∑ a : Fin n, ∑ b : Fin n,
        D a b • proj (Matrix.single a b (1 : R)) := by
      have hprojD : proj D = ⟨D, hDK⟩ := by
        apply Subtype.ext
        simp [proj, LinearMap.mem_ker.mp hDK]
      rw [← hprojD]
      conv_lhs => rw [← sum_smul_single D]
      simp only [map_sum, map_smul]
    have hmk_eq : Submodule.mkQ (LinearMap.range L₁) ⟨M, hM⟩ =
        Submodule.mkQ (LinearMap.range L₁) ⟨D, hDK⟩ := by
      change Submodule.Quotient.mk (⟨M, hM⟩ : K) = Submodule.Quotient.mk (⟨D, hDK⟩ : K)
      rw [Submodule.Quotient.eq]
      refine ⟨(dX, dY), Subtype.ext ?_⟩
      change Lmap X Y (dX, dY) = M - D
      simp [D]
    rw [hmk_eq, hD_eq, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem_smul (hDmem a b) Submodule.mem_top
  obtain ⟨r, hr_mem, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m (⊤ : Submodule R Q) (Module.Finite.fg_top) hle_smul
  have h_in_ann : r ∈ Module.annihilator R Q :=
    Module.mem_annihilator.mpr fun q ↦ hr_ann q Submodule.mem_top
  have h1 : (1 : R) ∈ m := by
    have := m.sub_mem (hm_le h_in_ann) hr_mem
    simpa using this
  exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)

end LinearAlgebra

section Lifting

lemma formallySmooth_chart (n : ℕ) (s : Fin n → ℂ × ℕ) :
    Algebra.FormallySmooth ℂ (Ambient n ⧸ chartIdeal s) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr fun B _ _ I hI f ↦ ?_
  let R := B ⧸ I
  let q : B →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ I
  let f₀ : Ambient n →ₐ[ℂ] R := f.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal s))
  let p₀ : Indeterminate n → R := fun idx ↦ f₀ (MvPolynomial.X idx)
  have hf₀_rel : ∀ r, f₀ (relation s r) = 0 := by
    intro r
    have hr : relation s r ∈ chartIdeal s := Ideal.subset_span ⟨r, rfl⟩
    change f (Ideal.Quotient.mk (chartIdeal s) (relation s r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  let X₀ := firstMatrix p₀
  let Y₀ := secondMatrix p₀
  let v₀ := vector p₀
  let d₀ := p₀ inverseIndex
  have hXY₀ : X₀ * Y₀ = Y₀ * X₀ := by
    ext i j
    have h0 := hf₀_rel (some (i, j))
    have heval : f₀ (relation s (some (i, j))) = bracket X₀ Y₀ i j := by
      simp only [relation, bracket, firstMatrix, secondMatrix, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.of_apply, map_sub, map_sum, map_mul, X₀, Y₀, p₀]
    rw [heval, bracket, Matrix.sub_apply, sub_eq_zero] at h0
    exact h0
  let g₀ := frame s X₀ Y₀ v₀
  have hdet₀ : g₀.det * d₀ = 1 := by
    have h0 := hf₀_rel none
    have hframe_eval : (frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
        (vector MvPolynomial.X)).map f₀ = g₀ := by
      ext a b
      have hbase : (firstMatrix MvPolynomial.X +
          algebraMap ℂ (Ambient n) (s b).1 • secondMatrix MvPolynomial.X).map f₀ =
          X₀ + algebraMap ℂ R (s b).1 • Y₀ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          firstMatrix, secondMatrix, Matrix.of_apply, map_add, map_mul, AlgHom.commutes,
          X₀, Y₀, p₀]
      have hmat : ((firstMatrix MvPolynomial.X +
          algebraMap ℂ (Ambient n) (s b).1 • secondMatrix MvPolynomial.X) ^ (s b).2).map f₀ =
          (X₀ + algebraMap ℂ R (s b).1 • Y₀) ^ (s b).2 := by
        rw [← hbase]
        exact map_pow_mat f₀.toRingHom _ (s b).2
      simp only [frame, g₀, Matrix.map_apply, Matrix.of_apply, mulVec, dotProduct, map_sum,
        map_mul, vector, v₀, p₀]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hentry := congrFun (congrFun hmat a) k
      simp only [Matrix.map_apply] at hentry
      rw [hentry]
    have hdet_eval : f₀ (frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
        (vector MvPolynomial.X)).det = g₀.det := by
      have h1 := map_det_mat f₀.toRingHom (frame s (firstMatrix MvPolynomial.X)
        (secondMatrix MvPolynomial.X) (vector MvPolynomial.X))
      exact h1.trans (congrArg Matrix.det hframe_eval)
    have heval : f₀ (relation s none) = g₀.det * d₀ - 1 := by
      simp only [relation, map_sub, map_mul, map_one, hdet_eval, d₀, p₀]
    rw [heval, sub_eq_zero] at h0
    exact h0
  let g₀inv : Mat n R := d₀ • g₀.adjugate
  have hinvL : g₀inv * g₀ = 1 := by
    simp only [g₀inv, smul_mul_assoc, Matrix.adjugate_mul, smul_smul, mul_comm d₀ g₀.det, hdet₀,
      one_smul]
  have hinvR : g₀ * g₀inv = 1 := by
    simp only [g₀inv, mul_smul_comm, Matrix.mul_adjugate, smul_smul, mul_comm d₀ g₀.det, hdet₀,
      one_smul]
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
  let p_lift : Indeterminate n → B := fun idx ↦ (hq_surj (p₀ idx)).choose
  have hp_lift : ∀ idx, q (p_lift idx) = p₀ idx := fun idx ↦ (hq_surj (p₀ idx)).choose_spec
  let X := firstMatrix p_lift
  let Y := secondMatrix p_lift
  let v := vector p_lift
  let d_lift := p_lift inverseIndex
  have hXq : X.map q = X₀ := by ext i j; exact hp_lift (.inl (i, j))
  have hYq : Y.map q = Y₀ := by ext i j; exact hp_lift (.inr (.inl (i, j)))
  have hvq : q ∘ v = v₀ := by ext i; exact hp_lift (.inr (.inr (.inl i)))
  let E : Mat n B := bracket X Y
  have hE : ∀ i j, E i j ∈ I := by
    intro i j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q (E i j) = 0
    have hEq : E.map q = 0 := by
      change (X * Y - Y * X).map q.toRingHom = 0
      rw [map_sub_mat, Matrix.map_mul, Matrix.map_mul]
      change X.map q * Y.map q - Y.map q * X.map q = 0
      rw [hXq, hYq, hXY₀, sub_self]
    exact congrFun (congrFun hEq i) j
  have hex : ∀ (a b : Fin n), ∃ pair : Mat n R × Mat n R,
      Lmap X₀ Y₀ pair = Matrix.single a b (1 : R) -
        iotaMap v₀ g₀inv (piMap s X₀ Y₀ (Matrix.single a b (1 : R))) := by
    intro a b
    have hmem : Matrix.single a b (1 : R) -
        iotaMap v₀ g₀inv (piMap s X₀ Y₀ (Matrix.single a b (1 : R))) ∈
        LinearMap.ker (piMap s X₀ Y₀) := by
      show piMap s X₀ Y₀ (Matrix.single a b (1 : R) -
        iotaMap v₀ g₀inv (piMap s X₀ Y₀ (Matrix.single a b (1 : R)))) = 0
      rw [map_sub, piMap_iotaMap s X₀ Y₀ v₀ g₀inv hinvL, sub_self]
    exact ker_piMap_le_range_Lmap s hXY₀ v₀ g₀inv hinvL hinvR hmem
  let A_lift : Fin n → Fin n → Mat n B := fun a b ↦
    Matrix.of fun i j ↦ (hq_surj ((hex a b).choose.1 i j)).choose
  let C_lift : Fin n → Fin n → Mat n B := fun a b ↦
    Matrix.of fun i j ↦ (hq_surj ((hex a b).choose.2 i j)).choose
  have hA_q : ∀ a b, (A_lift a b).map q = (hex a b).choose.1 := fun a b ↦ by
    ext i j; exact (hq_surj ((hex a b).choose.1 i j)).choose_spec
  have hC_q : ∀ a b, (C_lift a b).map q = (hex a b).choose.2 := fun a b ↦ by
    ext i j; exact (hq_surj ((hex a b).choose.2 i j)).choose_spec
  let ginv_lift : Mat n B := Matrix.of fun i j ↦ (hq_surj (g₀inv i j)).choose
  have hginv_q : ginv_lift.map q = g₀inv := by
    ext i j; exact (hq_surj (g₀inv i j)).choose_spec
  let δX : Mat n B := ∑ a : Fin n, ∑ b : Fin n, E a b • A_lift a b
  let δY : Mat n B := ∑ a : Fin n, ∑ b : Fin n, E a b • C_lift a b
  have hδX_mem : ∀ i j, δX i j ∈ I := by
    intro i j
    simp only [δX, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact I.sum_mem fun a _ ↦ I.sum_mem fun b _ ↦ I.mul_mem_right _ (hE a b)
  have hδY_mem : ∀ i j, δY i j ∈ I := by
    intro i j
    simp only [δY, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact I.sum_mem fun a _ ↦ I.sum_mem fun b _ ↦ I.mul_mem_right _ (hE a b)
  have hmul_eq_of_q : ∀ {e : B}, e ∈ I → ∀ {M₁ M₂ : Mat n B}, M₁.map q = M₂.map q →
      e • M₁ = e • M₂ := by
    intro e he M₁ M₂ hqeq
    ext i j
    have hdiff : M₁ i j - M₂ i j ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change q (M₁ i j - M₂ i j) = 0
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrFun hqeq i) j
    have hprod : e * (M₁ i j - M₂ i j) ∈ I ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul he hdiff
    rw [hI] at hprod
    exact sub_eq_zero.mp (by simpa [mul_sub] using hprod)
  have hL_lift_q : ∀ a b : Fin n,
      (Lmap X Y (A_lift a b, C_lift a b)).map q =
        (Matrix.single a b (1 : B) -
          iotaMap v ginv_lift (piMap s X Y (Matrix.single a b (1 : B)))).map q := by
    intro a b
    have hLHS : (Lmap X Y (A_lift a b, C_lift a b)).map q =
        Lmap X₀ Y₀ ((hex a b).choose) := by
      change (A_lift a b * Y - Y * A_lift a b + (X * C_lift a b - C_lift a b * X)).map q.toRingHom =
        (hex a b).choose.1 * Y₀ - Y₀ * (hex a b).choose.1 +
        (X₀ * (hex a b).choose.2 - (hex a b).choose.2 * X₀)
      rw [map_add_mat, map_sub_mat, map_sub_mat, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
        Matrix.map_mul]
      change (A_lift a b).map q * Y.map q - Y.map q * (A_lift a b).map q +
        (X.map q * (C_lift a b).map q - (C_lift a b).map q * X.map q) = _
      rw [hA_q a b, hC_q a b, hXq, hYq]
    have hcolq : ∀ j, (colMat s X Y j).map q = colMat s X₀ Y₀ j := by
      intro j
      have hbase : (X + algebraMap ℂ B (s j).1 • Y).map q =
          X₀ + algebraMap ℂ R (s j).1 • Y₀ := by
        ext i k
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_mul, q.commutes, show q (X i k) = X₀ i k from congrFun (congrFun hXq i) k,
          show q (Y i k) = Y₀ i k from congrFun (congrFun hYq i) k]
      rw [colMat, colMat, ← hbase]
      exact map_pow_mat q.toRingHom _ (s j).2
    have hsingleq : (Matrix.single a b (1 : B)).map q = Matrix.single a b (1 : R) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.single_apply, apply_ite q, map_one, map_zero]
    have hpiq : ∀ j, q (piMap s X Y (Matrix.single a b (1 : B)) j) =
        piMap s X₀ Y₀ (Matrix.single a b (1 : R)) j := by
      intro j
      have hmul : (colMat s X Y j * Matrix.single a b (1 : B)).map q =
          colMat s X₀ Y₀ j * Matrix.single a b (1 : R) := by
        rw [Matrix.map_mul, hcolq j, hsingleq]
      simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
        map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact congrFun (congrFun hmul k) k
    have hiotaq : (iotaMap v ginv_lift (piMap s X Y (Matrix.single a b (1 : B)))).map q =
        iotaMap v₀ g₀inv (piMap s X₀ Y₀ (Matrix.single a b (1 : R))) := by
      ext l k
      simp only [iotaMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Matrix.of_apply,
        map_mul, mulVec, dotProduct, transpose_apply, map_sum]
      rw [show q (v l) = v₀ l from congrFun hvq l]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show q (ginv_lift j k) = g₀inv j k from congrFun (congrFun hginv_q j) k, hpiq j]
    rw [hLHS, (hex a b).choose_spec]
    change _ = (Matrix.single a b (1 : B) -
      iotaMap v ginv_lift (piMap s X Y (Matrix.single a b (1 : B)))).map q.toRingHom
    rw [map_sub_mat]
    exact congrArg₂ (· - ·) hsingleq.symm hiotaq.symm
  have hLδ : Lmap X Y (δX, δY) = E := by
    have h1 : Lmap X Y (δX, δY) = ∑ a : Fin n, ∑ b : Fin n,
        E a b • Lmap X Y (A_lift a b, C_lift a b) := by
      simp only [Lmap, bracket, LinearMap.coe_mk, AddHom.coe_mk, δX, δY, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, smul_add, smul_sub]
    rw [h1]
    have h2 : ∀ a b : Fin n, E a b • Lmap X Y (A_lift a b, C_lift a b) =
        E a b • (Matrix.single a b (1 : B) -
          iotaMap v ginv_lift (piMap s X Y (Matrix.single a b (1 : B)))) :=
      fun a b ↦ hmul_eq_of_q (hE a b) (hL_lift_q a b)
    simp_rw [h2, smul_sub, Finset.sum_sub_distrib]
    have hsumE : ∑ a : Fin n, ∑ b : Fin n, E a b • Matrix.single a b (1 : B) = E :=
      sum_smul_single E
    have hsumIota : ∑ a : Fin n, ∑ b : Fin n,
        E a b • iotaMap v ginv_lift (piMap s X Y (Matrix.single a b (1 : B))) =
        iotaMap v ginv_lift (piMap s X Y E) := by
      conv_rhs => rw [← hsumE]
      simp only [map_sum, map_smul]
    have hpiE : piMap s X Y E = 0 := by
      ext j
      exact trace_linComb_pow_mul_bracket_eq_zero hI hE (s j).1 (s j).2
    rw [hsumE, hsumIota, hpiE, map_zero, sub_zero]
  let X' := X - δX
  let Y' := Y - δY
  have hX'q : X'.map q = X₀ := by
    ext i j
    have hδ0 : q (δX i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hδX_mem i j)
    simp [X', hδ0, show q (X i j) = X₀ i j from congrFun (congrFun hXq i) j]
  have hY'q : Y'.map q = Y₀ := by
    ext i j
    have hδ0 : q (δY i j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hδY_mem i j)
    simp [Y', hδ0, show q (Y i j) = Y₀ i j from congrFun (congrFun hYq i) j]
  have hXY' : bracket X' Y' = 0 := by
    have hδδ : δX * δY = 0 := mul_eq_zero_of_sq_zero hI hδX_mem hδY_mem
    have hδδ' : δY * δX = 0 := mul_eq_zero_of_sq_zero hI hδY_mem hδX_mem
    have hexpand : bracket X' Y' = E - Lmap X Y (δX, δY) + (δX * δY - δY * δX) := by
      simp only [X', Y', E, Lmap, bracket, LinearMap.coe_mk, AddHom.coe_mk,
        mul_sub, sub_mul]
      abel
    rw [hexpand, hLδ, hδδ, hδδ', sub_self, sub_self, add_zero]
  let u : B := (frame s X' Y' v).det
  have huq : q u = g₀.det := by
    have hframe'q : (frame s X' Y' v).map q = g₀ := by
      ext a b
      have hbase : (X' + algebraMap ℂ B (s b).1 • Y').map q =
          X₀ + algebraMap ℂ R (s b).1 • Y₀ := by
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_mul, q.commutes,
          show q (X' i j) = X₀ i j from congrFun (congrFun hX'q i) j,
          show q (Y' i j) = Y₀ i j from congrFun (congrFun hY'q i) j]
      have hpow : ((X' + algebraMap ℂ B (s b).1 • Y') ^ (s b).2).map q =
          (X₀ + algebraMap ℂ R (s b).1 • Y₀) ^ (s b).2 := by
        rw [← hbase]
        exact map_pow_mat q.toRingHom _ (s b).2
      simp only [frame, g₀, Matrix.map_apply, Matrix.of_apply, mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 := congrFun (congrFun hpow a) k
      simp only [Matrix.map_apply] at h1
      rw [h1, show q (v k) = v₀ k from congrFun hvq k]
    rw [show q u = ((frame s X' Y' v).map q).det from map_det_mat q.toRingHom _, hframe'q]
  let ε : B := u * d_lift - 1
  have hε_mem : ε ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q ε = 0
    have hqε : q ε = g₀.det * d₀ - 1 := by
      simp only [ε, map_sub, map_mul, map_one, huq, d_lift, hp_lift, d₀]
    rw [hqε, hdet₀, sub_self]
  have hε_sq : ε * ε = 0 := by
    have hmem : ε * ε ∈ I ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hε_mem hε_mem
    rw [hI] at hmem
    exact hmem
  let d' : B := d_lift * (1 - ε)
  have hd'_eq : u * d' = 1 := by
    calc u * d' = (u * d_lift) * (1 - ε) := by ring
      _ = (1 + ε) * (1 - ε) := by simp [ε]
      _ = 1 - ε * ε := by ring
      _ = 1 := by rw [hε_sq, sub_zero]
  have hd'q : q d' = d₀ := by
    have hε0 : q ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hε_mem
    simp [d', hε0, d_lift, hp_lift, d₀]
  let p' : Indeterminate n → B
    | .inl (i, j) => X' i j
    | .inr (.inl (i, j)) => Y' i j
    | .inr (.inr (.inl i)) => v i
    | .inr (.inr (.inr ())) => d'
  have hp'q : ∀ idx, q (p' idx) = p₀ idx := by
    rintro (⟨i, j⟩ | ⟨i, j⟩ | i | ⟨⟩)
    · exact congrFun (congrFun hX'q i) j
    · exact congrFun (congrFun hY'q i) j
    · exact congrFun hvq i
    · exact hd'q
  let g_amb : Ambient n →ₐ[ℂ] B := MvPolynomial.aeval p'
  have hg_rel : ∀ r, g_amb (relation s r) = 0 := by
    rintro (_ | ⟨i, j⟩)
    · have hframe_eval : (frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
          (vector MvPolynomial.X)).map g_amb = frame s X' Y' v := by
        ext a b
        have hbase : (firstMatrix MvPolynomial.X +
            algebraMap ℂ (Ambient n) (s b).1 • secondMatrix MvPolynomial.X).map g_amb =
            X' + algebraMap ℂ B (s b).1 • Y' := by
          ext i j
          simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            firstMatrix, secondMatrix, Matrix.of_apply, map_add, map_mul, AlgHom.commutes,
            g_amb, MvPolynomial.aeval_X, p']
        have hmat : ((firstMatrix MvPolynomial.X +
            algebraMap ℂ (Ambient n) (s b).1 • secondMatrix MvPolynomial.X) ^ (s b).2).map g_amb =
            (X' + algebraMap ℂ B (s b).1 • Y') ^ (s b).2 := by
          rw [← hbase]
          exact map_pow_mat g_amb.toRingHom _ (s b).2
        simp only [frame, Matrix.map_apply, Matrix.of_apply, mulVec, dotProduct, map_sum, map_mul,
          vector, g_amb, MvPolynomial.aeval_X, p']
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hentry := congrFun (congrFun hmat a) k
        simp only [Matrix.map_apply] at hentry
        rw [hentry]
      have hdet_eval : g_amb (frame s (firstMatrix MvPolynomial.X) (secondMatrix MvPolynomial.X)
          (vector MvPolynomial.X)).det = u := by
        have h1 := map_det_mat g_amb.toRingHom (frame s (firstMatrix MvPolynomial.X)
          (secondMatrix MvPolynomial.X) (vector MvPolynomial.X))
        exact h1.trans (congrArg Matrix.det hframe_eval)
      have heval : g_amb (relation s none) = u * d' - 1 := by
        simp only [relation, map_sub, map_mul, map_one, hdet_eval, g_amb, MvPolynomial.aeval_X,
          inverseIndex, p']
      rw [heval, hd'_eq, sub_self]
    · have heval : g_amb (relation s (some (i, j))) = bracket X' Y' i j := by
        simp only [relation, bracket, firstMatrix, secondMatrix, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.of_apply, map_sub, map_sum, map_mul, g_amb, MvPolynomial.aeval_X, p']
      rw [heval, hXY', Matrix.zero_apply]
  have hg_ker : chartIdeal s ≤ RingHom.ker g_amb.toRingHom := by
    rw [chartIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    exact hg_rel r
  let g : (Ambient n ⧸ chartIdeal s) →ₐ[ℂ] B :=
    Ideal.Quotient.liftₐ (chartIdeal s) g_amb (fun a ha ↦ hg_ker ha)
  refine ⟨g, ?_⟩
  have hcomp : ((Ideal.Quotient.mkₐ ℂ I).comp g).comp (Ideal.Quotient.mkₐ ℂ (chartIdeal s)) =
      f.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal s)) := by
    apply MvPolynomial.algHom_ext
    intro idx
    change q (g_amb (MvPolynomial.X idx)) = p₀ idx
    simp only [g_amb, MvPolynomial.aeval_X, hp'q]
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hcomp y

lemma smooth_chart (n : ℕ) (s : Fin n → ℂ × ℕ) :
    Algebra.Smooth ℂ (Ambient n ⧸ chartIdeal s) where
  formallySmooth := formallySmooth_chart n s
  finitePresentation := by
    have : Algebra.FiniteType ℂ (Ambient n) := inferInstance
    have : Algebra.FiniteType ℂ (Ambient n ⧸ chartIdeal s) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (chartIdeal s))
        Ideal.Quotient.mk_surjective
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

end Lifting

end OMA.P_mo_455351

theorem OMA.solution : type_of% @OMA.S_mo_455351.main := by
  intro n s
  have : Algebra.Smooth ℂ (Ambient n ⧸ chartIdeal s) := OMA.P_mo_455351.smooth_chart n s
  have : IsReduced (Ambient n ⧸ chartIdeal s) :=
    OMA.P_mo_455351.isReduced_of_smooth_field ℂ (Ambient n ⧸ chartIdeal s)
  have hrad : (chartIdeal s).radical = chartIdeal s := by
    apply le_antisymm _ Ideal.le_radical
    intro x ⟨k, hk⟩
    have hnil : IsNilpotent (Ideal.Quotient.mk (chartIdeal s) x) :=
      ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  rw [hrad]
  infer_instance
