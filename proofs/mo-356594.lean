import OMAStatements.S_mo_356594

open OMA.S_mo_356594

namespace OMA.P_mo_356594

section RingAndFinSum

lemma r_add_zero (R : CommRingData) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

lemma r_neg_add (R : CommRingData) (x : R.Carrier) : R.add (R.neg x) x = R.zero := by
  rw [R.add_comm, R.add_neg]

lemma r_add_left_cancel (R : CommRingData) {x y z : R.Carrier}
    (h : R.add x y = R.add x z) : y = z := by
  have h1 : R.add (R.neg x) (R.add x y) = R.add (R.neg x) (R.add x z) :=
    congrArg (R.add (R.neg x)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

lemma r_mul_zero (R : CommRingData) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) R.zero = R.add (R.mul x R.zero) (R.mul x R.zero) := by
    calc
      R.add (R.mul x R.zero) R.zero = R.mul x R.zero := r_add_zero R _
      _ = R.mul x (R.add R.zero R.zero) := by rw [R.zero_add]
      _ = R.add (R.mul x R.zero) (R.mul x R.zero) := R.mul_add x R.zero R.zero
  exact (r_add_left_cancel R h).symm

lemma r_zero_mul (R : CommRingData) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm, r_mul_zero]

lemma r_add_mul (R : CommRingData) (x y z : R.Carrier) :
    R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm z x, R.mul_comm z y]

lemma r_mul_one (R : CommRingData) (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

lemma rFinSum_congr (R : CommRingData) :
    ∀ {m : Nat} {f g : Fin m → R.Carrier}, (∀ i, f i = g i) → rFinSum R f = rFinSum R g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [rFinSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, rFinSum_congr R (fun i => h i.succ)]

lemma rFinSum_zero (R : CommRingData) :
    ∀ (m : Nat), rFinSum R (fun _ : Fin m => R.zero) = R.zero
  | 0 => rfl
  | m + 1 => by
    simp only [rFinSum]
    rw [rFinSum_zero R m, R.zero_add]

lemma rFinSum_add (R : CommRingData) :
    ∀ {m : Nat} (f g : Fin m → R.Carrier),
      rFinSum R (fun i => R.add (f i) (g i)) = R.add (rFinSum R f) (rFinSum R g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | _ + 1, f, g => by
    simp only [rFinSum]
    rw [rFinSum_add R (fun i => f i.succ) (fun i => g i.succ)]
    rw [R.add_assoc, R.add_assoc]
    apply congrArg (R.add _)
    rw [← R.add_assoc, R.add_comm (g ⟨0, Nat.zero_lt_succ _⟩), R.add_assoc]

lemma rFinSum_mul_left (R : CommRingData) (c : R.Carrier) :
    ∀ {m : Nat} (f : Fin m → R.Carrier),
      R.mul c (rFinSum R f) = rFinSum R (fun i => R.mul c (f i))
  | 0, _ => r_mul_zero R c
  | _ + 1, f => by
    simp only [rFinSum]
    rw [R.mul_add, rFinSum_mul_left R c (fun i => f i.succ)]

lemma rFinSum_mul_right (R : CommRingData) :
    ∀ {m : Nat} (f : Fin m → R.Carrier) (c : R.Carrier),
      R.mul (rFinSum R f) c = rFinSum R (fun i => R.mul (f i) c)
  | m, f, c => by
    rw [R.mul_comm, rFinSum_mul_left]
    apply rFinSum_congr
    intro i
    exact R.mul_comm c (f i)

lemma rFinSum_comm (R : CommRingData) :
    ∀ {m n : Nat} (f : Fin m → Fin n → R.Carrier),
      rFinSum R (fun i => rFinSum R (fun j => f i j)) =
        rFinSum R (fun j => rFinSum R (fun i => f i j))
  | 0, n, _ => (rFinSum_zero R n).symm
  | _ + 1, _, f => by
    simp only [rFinSum]
    rw [rFinSum_comm R (fun i j => f i.succ j)]
    exact (rFinSum_add R (fun j => f ⟨0, Nat.zero_lt_succ _⟩ j)
      (fun j => rFinSum R (fun i => f i.succ j))).symm

lemma rFinSum_single (R : CommRingData) :
    ∀ {m : Nat} (k : Fin m) (f : Fin m → R.Carrier),
      (∀ j, j ≠ k → f j = R.zero) → rFinSum R f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, ⟨0, hk⟩, f, h => by
    simp only [rFinSum]
    have htail : rFinSum R (fun i : Fin m => f i.succ) = R.zero := by
      have hz : (fun i : Fin m => f i.succ) = (fun _ => R.zero) := by
        funext i
        apply h i.succ
        intro heq
        exact Nat.succ_ne_zero i.1 (congrArg Fin.val heq)
      rw [hz, rFinSum_zero]
    rw [htail, r_add_zero]
  | m + 1, ⟨k + 1, hk⟩, f, h => by
    simp only [rFinSum]
    have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = R.zero := by
      apply h ⟨0, Nat.zero_lt_succ m⟩
      intro heq
      exact Nat.zero_ne_add_one k (congrArg Fin.val heq)
    have hrec := rFinSum_single R ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i : Fin m => f i.succ)
      (fun j hj => h j.succ (fun heq => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))
    rw [h0, R.zero_add, hrec]
    rfl

end RingAndFinSum

section VecAndMat

lemma vecAdd_zero (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecAdd R u (fun _ => R.zero) = u := by
  funext i
  exact r_add_zero R (u i)

lemma zero_vecAdd (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecAdd R (fun _ => R.zero) u = u := by
  funext i
  exact R.zero_add (u i)

lemma vecAdd_assoc (R : CommRingData) {d : Nat} (u v w : Fin d → R.Carrier) :
    vecAdd R (vecAdd R u v) w = vecAdd R u (vecAdd R v w) := by
  funext i
  exact R.add_assoc (u i) (v i) (w i)

lemma vecAdd_comm (R : CommRingData) {d : Nat} (u v : Fin d → R.Carrier) :
    vecAdd R u v = vecAdd R v u := by
  funext i
  exact R.add_comm (u i) (v i)

lemma vecSmul_zero (R : CommRingData) {d : Nat} (r : R.Carrier) :
    vecSmul R r (fun _ : Fin d => R.zero) = fun _ => R.zero := by
  funext i
  exact r_mul_zero R r

lemma zero_vecSmul (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecSmul R R.zero u = fun _ => R.zero := by
  funext i
  exact r_zero_mul R (u i)

lemma vecSmul_one (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecSmul R R.one u = u := by
  funext i
  exact R.one_mul (u i)

lemma vecSmul_add (R : CommRingData) {d : Nat} (r : R.Carrier) (u v : Fin d → R.Carrier) :
    vecSmul R r (vecAdd R u v) = vecAdd R (vecSmul R r u) (vecSmul R r v) := by
  funext i
  exact R.mul_add r (u i) (v i)

lemma add_vecSmul (R : CommRingData) {d : Nat} (r s : R.Carrier) (u : Fin d → R.Carrier) :
    vecSmul R (R.add r s) u = vecAdd R (vecSmul R r u) (vecSmul R s u) := by
  funext i
  exact r_add_mul R r s (u i)

lemma a_mul_zero {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (a : Fin d → R.Carrier) :
    A.mul a (fun _ => R.zero) = fun _ => R.zero := by
  have hz : (fun _ : Fin d => R.zero) = vecSmul R R.zero A.one := (zero_vecSmul R A.one).symm
  calc
    A.mul a (fun _ => R.zero) = A.mul a (vecSmul R R.zero A.one) := congrArg (A.mul a) hz
    _ = vecSmul R R.zero (A.mul a A.one) := A.mul_smul _ _ _
    _ = fun _ => R.zero := zero_vecSmul R _

lemma a_zero_mul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (b : Fin d → R.Carrier) :
    A.mul (fun _ => R.zero) b = fun _ => R.zero := by
  have hz : (fun _ : Fin d => R.zero) = vecSmul R R.zero A.one := (zero_vecSmul R A.one).symm
  calc
    A.mul (fun _ => R.zero) b = A.mul (vecSmul R R.zero A.one) b := congrArg (fun x => A.mul x b) hz
    _ = vecSmul R R.zero (A.mul A.one b) := A.smul_mul _ _ _
    _ = fun _ => R.zero := zero_vecSmul R _

def vecFinSum (R : CommRingData) :
    ∀ {m d : Nat}, (Fin m → Fin d → R.Carrier) → Fin d → R.Carrier
  | _, _, f => fun j => rFinSum R (fun i => f i j)

lemma vecFinSum_stdBasis_smul (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)) = u := by
  funext j
  dsimp [vecFinSum, vecSmul, stdBasis]
  have h := rFinSum_single R j (fun k => R.mul (u k) (if k = j then R.one else R.zero))
    (fun k hk => by simp [hk, r_mul_zero])
  rw [h]
  simp [r_mul_one]

lemma a_mul_vecFinSum_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) :
    ∀ {m : Nat} (f : Fin m → Fin d → R.Carrier) (b : Fin d → R.Carrier),
      A.mul (vecFinSum R f) b = vecFinSum R (fun i => A.mul (f i) b)
  | 0, _, b => a_zero_mul A b
  | m + 1, f, b => by
    have hsplit : vecFinSum R f = vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := by
      funext j
      rfl
    rw [hsplit, A.add_mul, a_mul_vecFinSum_left A (fun i => f i.succ) b]
    funext j
    rfl

lemma a_mul_vecFinSum_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (a : Fin d → R.Carrier) :
    ∀ {m : Nat} (f : Fin m → Fin d → R.Carrier),
      A.mul a (vecFinSum R f) = vecFinSum R (fun i => A.mul a (f i))
  | 0, _ => a_mul_zero A a
  | m + 1, f => by
    have hsplit : vecFinSum R f = vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := by
      funext j
      rfl
    rw [hsplit, A.mul_add, a_mul_vecFinSum_right A a (fun i => f i.succ)]
    funext j
    rfl

lemma vecPair_stdBasis_right (R : CommRingData) {d : Nat} (φ : Fin d → R.Carrier) (k : Fin d) :
    vecPair R φ (stdBasis R d k) = φ k := by
  dsimp [vecPair, stdBasis]
  have h := rFinSum_single R k (fun i => R.mul (φ i) (if k = i then R.one else R.zero))
    (fun i hi => by
      have hki : k ≠ i := fun h' => hi h'.symm
      simp [hki, r_mul_zero])
  rw [h]
  simp [r_mul_one]

lemma vecPair_stdBasis_left (R : CommRingData) {d : Nat} (k : Fin d) (u : Fin d → R.Carrier) :
    vecPair R (stdBasis R d k) u = u k := by
  dsimp [vecPair, stdBasis]
  have h := rFinSum_single R k (fun i => R.mul (if k = i then R.one else R.zero) (u i))
    (fun i hi => by
      have hki : k ≠ i := fun h' => hi h'.symm
      simp [hki, r_zero_mul])
  rw [h]
  simp [R.one_mul]

lemma vecPair_add_left (R : CommRingData) {d : Nat} (φ ψ u : Fin d → R.Carrier) :
    vecPair R (vecAdd R φ ψ) u = R.add (vecPair R φ u) (vecPair R ψ u) := by
  dsimp [vecPair, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  exact r_add_mul R (φ i) (ψ i) (u i)

lemma vecPair_add_right (R : CommRingData) {d : Nat} (φ u v : Fin d → R.Carrier) :
    vecPair R φ (vecAdd R u v) = R.add (vecPair R φ u) (vecPair R φ v) := by
  dsimp [vecPair, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  exact R.mul_add (φ i) (u i) (v i)

lemma vecPair_zero_left (R : CommRingData) {d : Nat} (u : Fin d → R.Carrier) :
    vecPair R (fun _ => R.zero) u = R.zero := by
  dsimp [vecPair]
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr; intro i; exact r_zero_mul R (u i)

lemma vecPair_zero_right (R : CommRingData) {d : Nat} (φ : Fin d → R.Carrier) :
    vecPair R φ (fun _ => R.zero) = R.zero := by
  dsimp [vecPair]
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr; intro i; exact r_mul_zero R (φ i)

lemma vecPair_smul_right (R : CommRingData) {d : Nat} (φ : Fin d → R.Carrier) (r : R.Carrier)
    (u : Fin d → R.Carrier) :
    vecPair R φ (vecSmul R r u) = R.mul r (vecPair R φ u) := by
  dsimp [vecPair, vecSmul]
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [← R.mul_assoc, R.mul_comm (φ i) r, R.mul_assoc]

lemma vecPair_vecFinSum_right (R : CommRingData) {d : Nat} (φ : Fin d → R.Carrier) :
    ∀ {m : Nat} (f : Fin m → Fin d → R.Carrier),
      vecPair R φ (vecFinSum R f) = rFinSum R (fun i => vecPair R φ (f i))
  | 0, _ => vecPair_zero_right R φ
  | m + 1, f => by
    have hsplit : vecFinSum R f = vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := by
      funext j; rfl
    rw [hsplit, vecPair_add_right, vecPair_vecFinSum_right R φ (fun i => f i.succ)]
    rfl

lemma vecPair_daLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ u : Fin d → R.Carrier) :
    vecPair R (daLeftAct A a φ) u = vecPair R φ (A.mul u a) := by
  have hu : vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)) = u :=
    vecFinSum_stdBasis_smul R u
  have hL : vecPair R (daLeftAct A a φ) u =
      vecPair R (daLeftAct A a φ) (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k))) := by
    rw [hu]
  have hR : vecPair R φ (A.mul u a) =
      vecPair R φ (A.mul (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k))) a) := by
    rw [hu]
  rw [hL, hR, a_mul_vecFinSum_left, vecPair_vecFinSum_right, vecPair_vecFinSum_right]
  apply rFinSum_congr
  intro k
  rw [vecPair_smul_right, vecPair_stdBasis_right, A.smul_mul, vecPair_smul_right]
  dsimp [daLeftAct]

lemma vecPair_daRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ b u : Fin d → R.Carrier) :
    vecPair R (daRightAct A φ b) u = vecPair R φ (A.mul b u) := by
  have hu : vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)) = u :=
    vecFinSum_stdBasis_smul R u
  have hL : vecPair R (daRightAct A φ b) u =
      vecPair R (daRightAct A φ b) (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k))) := by
    rw [hu]
  have hR : vecPair R φ (A.mul b u) =
      vecPair R φ (A.mul b (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)))) := by
    rw [hu]
  rw [hL, hR, a_mul_vecFinSum_right, vecPair_vecFinSum_right, vecPair_vecFinSum_right]
  apply rFinSum_congr
  intro k
  rw [vecPair_smul_right, vecPair_stdBasis_right, A.mul_smul, vecPair_smul_right]
  dsimp [daRightAct]

lemma vec_eq_of_vecPair (R : CommRingData) {d : Nat} {φ ψ : Fin d → R.Carrier}
    (h : ∀ u, vecPair R φ u = vecPair R ψ u) : φ = ψ := by
  funext k
  have hk := h (stdBasis R d k)
  rwa [vecPair_stdBasis_right, vecPair_stdBasis_right] at hk

lemma daLeftAct_add_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b φ : Fin d → R.Carrier) :
    daLeftAct A (vecAdd R a b) φ = vecAdd R (daLeftAct A a φ) (daLeftAct A b φ) := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, A.mul_add, vecPair_add_right, vecPair_add_left,
      vecPair_daLeftAct, vecPair_daLeftAct]

lemma daLeftAct_add_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ ψ : Fin d → R.Carrier) :
    daLeftAct A a (vecAdd R φ ψ) = vecAdd R (daLeftAct A a φ) (daLeftAct A a ψ) := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, vecPair_add_left, vecPair_add_left, vecPair_daLeftAct, vecPair_daLeftAct]

lemma daLeftAct_zero_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) :
    daLeftAct A (fun _ => R.zero) φ = fun _ => R.zero := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, a_mul_zero, vecPair_zero_right, vecPair_zero_left]

lemma daLeftAct_zero_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) :
    daLeftAct A a (fun _ => R.zero) = fun _ => R.zero := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, vecPair_zero_left, vecPair_zero_left]

lemma daLeftAct_mul {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b φ : Fin d → R.Carrier) :
    daLeftAct A (A.mul a b) φ = daLeftAct A a (daLeftAct A b φ) := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, ← A.mul_assoc, ← vecPair_daLeftAct, ← vecPair_daLeftAct]

lemma daLeftAct_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) :
    daLeftAct A A.one φ = φ := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, A.mul_one]

lemma daLeftAct_smul_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (r : R.Carrier) (φ : Fin d → R.Carrier) :
    daLeftAct A (vecSmul R r A.one) φ = vecSmul R r φ := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, A.mul_smul, A.mul_one, vecPair_smul_right]
  dsimp [vecPair, vecSmul]
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [← R.mul_assoc]

lemma daRightAct_smul_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (φ : Fin d → R.Carrier) (r : R.Carrier) :
    daRightAct A φ (vecSmul R r A.one) = vecSmul R r φ := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daRightAct, A.smul_mul, A.one_mul, vecPair_smul_right]
  dsimp [vecPair, vecSmul]
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [← R.mul_assoc]

lemma da_lr_assoc {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ b : Fin d → R.Carrier) :
    daLeftAct A a (daRightAct A φ b) = daRightAct A (daLeftAct A a φ) b := by
  apply vec_eq_of_vecPair R
  intro u
  rw [vecPair_daLeftAct, vecPair_daRightAct, vecPair_daRightAct, vecPair_daLeftAct, A.mul_assoc]

def matAdd (R : CommRingData) {d : Nat} (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier) :
    Fin d → Fin d → R.Carrier :=
  fun i j => R.add (Λ₁ i j) (Λ₂ i j)

def matFinSum (R : CommRingData) :
    ∀ {m d : Nat}, (Fin m → Fin d → Fin d → R.Carrier) → Fin d → Fin d → R.Carrier
  | _, _, F => fun i j => rFinSum R (fun k => F k i j)

def outerMat (R : CommRingData) {d : Nat} (φ ψ : Fin d → R.Carrier) :
    Fin d → Fin d → R.Carrier :=
  fun i j => R.mul (φ i) (ψ j)

lemma matPair_stdBasis_left (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (k : Fin d) (v : Fin d → R.Carrier) :
    matPair R Λ (stdBasis R d k) v = vecPair R (fun q => Λ k q) v := by
  dsimp [matPair, vecPair]
  have h := rFinSum_single R k
    (fun i => rFinSum R (fun j => R.mul (Λ i j) (R.mul (stdBasis R d k i) (v j))))
    (fun i hi => by
      have hki : k ≠ i := fun h' => hi h'.symm
      refine Eq.trans ?_ (rFinSum_zero R d)
      apply rFinSum_congr
      intro j
      dsimp [stdBasis]
      simp [hki, r_zero_mul, r_mul_zero])
  rw [h]
  apply rFinSum_congr
  intro j
  dsimp [stdBasis]
  simp [R.one_mul]

lemma matPair_stdBasis_right (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u : Fin d → R.Carrier) (j : Fin d) :
    matPair R Λ u (stdBasis R d j) = vecPair R (fun p => Λ p j) u := by
  dsimp [matPair, vecPair]
  apply rFinSum_congr
  intro i
  have h := rFinSum_single R j
    (fun q => R.mul (Λ i q) (R.mul (u i) (stdBasis R d j q)))
    (fun q hq => by
      have hjq : j ≠ q := fun h' => hq h'.symm
      dsimp [stdBasis]
      simp [hjq, r_mul_zero])
  rw [h]
  dsimp [stdBasis]
  simp [r_mul_one]

lemma matPair_stdBasis (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (i j : Fin d) :
    matPair R Λ (stdBasis R d i) (stdBasis R d j) = Λ i j := by
  rw [matPair_stdBasis_left, vecPair_stdBasis_right]

lemma matPair_outer (R : CommRingData) {d : Nat} (φ ψ u v : Fin d → R.Carrier) :
    matPair R (outerMat R φ ψ) u v = R.mul (vecPair R φ u) (vecPair R ψ v) := by
  dsimp [matPair, outerMat, vecPair]
  rw [rFinSum_mul_right]
  apply rFinSum_congr
  intro i
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro j
  rw [R.mul_assoc (φ i) (u i), ← R.mul_assoc (u i) (ψ j) (v j), R.mul_comm (u i) (ψ j),
      R.mul_assoc (ψ j) (u i) (v j), ← R.mul_assoc (φ i) (ψ j)]

lemma matPair_add_mat (R : CommRingData) {d : Nat} (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier)
    (u v : Fin d → R.Carrier) :
    matPair R (matAdd R Λ₁ Λ₂) u v = R.add (matPair R Λ₁ u v) (matPair R Λ₂ u v) := by
  dsimp [matPair, matAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro j
  exact r_add_mul R (Λ₁ i j) (Λ₂ i j) (R.mul (u i) (v j))

lemma matPair_zero_mat (R : CommRingData) {d : Nat} (u v : Fin d → R.Carrier) :
    matPair R (fun _ _ => R.zero) u v = R.zero := by
  dsimp [matPair]
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr
  intro i
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr; intro j; exact r_zero_mul R _

lemma matPair_add_left (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u₁ u₂ v : Fin d → R.Carrier) :
    matPair R Λ (vecAdd R u₁ u₂) v = R.add (matPair R Λ u₁ v) (matPair R Λ u₂ v) := by
  dsimp [matPair, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro j
  rw [r_add_mul, R.mul_add]

lemma matPair_add_right (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u v₁ v₂ : Fin d → R.Carrier) :
    matPair R Λ u (vecAdd R v₁ v₂) = R.add (matPair R Λ u v₁) (matPair R Λ u v₂) := by
  dsimp [matPair, vecAdd]
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro i
  rw [← rFinSum_add]
  apply rFinSum_congr
  intro j
  rw [R.mul_add, R.mul_add]

lemma matPair_zero_left (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (v : Fin d → R.Carrier) :
    matPair R Λ (fun _ => R.zero) v = R.zero := by
  dsimp [matPair]
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr
  intro i
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr; intro j; rw [r_zero_mul, r_mul_zero]

lemma matPair_zero_right (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u : Fin d → R.Carrier) :
    matPair R Λ u (fun _ => R.zero) = R.zero := by
  dsimp [matPair]
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr
  intro i
  refine Eq.trans ?_ (rFinSum_zero R d)
  apply rFinSum_congr; intro j; rw [r_mul_zero, r_mul_zero]

lemma matPair_smul_left (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (r : R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R Λ (vecSmul R r u) v = R.mul r (matPair R Λ u v) := by
  dsimp [matPair, vecSmul]
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro j
  rw [R.mul_assoc r (u i) (v j), ← R.mul_assoc (Λ i j) r, R.mul_comm (Λ i j) r,
      R.mul_assoc r (Λ i j)]

lemma matPair_smul_right (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u : Fin d → R.Carrier) (r : R.Carrier) (v : Fin d → R.Carrier) :
    matPair R Λ u (vecSmul R r v) = R.mul r (matPair R Λ u v) := by
  dsimp [matPair, vecSmul]
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro i
  rw [rFinSum_mul_left]
  apply rFinSum_congr
  intro j
  rw [← R.mul_assoc (u i) r (v j), R.mul_comm (u i) r, R.mul_assoc r (u i) (v j),
      ← R.mul_assoc (Λ i j) r, R.mul_comm (Λ i j) r, R.mul_assoc]

lemma matPair_vecFinSum_left (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier) :
    ∀ {m : Nat} (f : Fin m → Fin d → R.Carrier) (v : Fin d → R.Carrier),
      matPair R Λ (vecFinSum R f) v = rFinSum R (fun k => matPair R Λ (f k) v)
  | 0, _, v => matPair_zero_left R Λ v
  | m + 1, f, v => by
    have hsplit : vecFinSum R f = vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := by
      funext j; rfl
    rw [hsplit, matPair_add_left, matPair_vecFinSum_left R Λ (fun i => f i.succ) v]
    rfl

lemma matPair_vecFinSum_right (R : CommRingData) {d : Nat} (Λ : Fin d → Fin d → R.Carrier)
    (u : Fin d → R.Carrier) :
    ∀ {m : Nat} (g : Fin m → Fin d → R.Carrier),
      matPair R Λ u (vecFinSum R g) = rFinSum R (fun k => matPair R Λ u (g k))
  | 0, _ => matPair_zero_right R Λ u
  | m + 1, g => by
    have hsplit : vecFinSum R g = vecAdd R (g ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => g i.succ)) := by
      funext j; rfl
    rw [hsplit, matPair_add_right, matPair_vecFinSum_right R Λ u (fun i => g i.succ)]
    rfl

lemma matPair_daeLeftAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R (daeLeftAct A a b Λ) u v = matPair R Λ (A.mul u a) (A.mul b v) := by
  have hu : vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)) = u :=
    vecFinSum_stdBasis_smul R u
  have hv : vecFinSum R (fun l => vecSmul R (v l) (stdBasis R d l)) = v :=
    vecFinSum_stdBasis_smul R v
  have hLR : matPair R Λ (A.mul u a) (A.mul b v) =
      matPair R Λ (A.mul (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k))) a)
        (A.mul b (vecFinSum R (fun l => vecSmul R (v l) (stdBasis R d l)))) := by
    rw [hu, hv]
  rw [hLR, a_mul_vecFinSum_left, a_mul_vecFinSum_right, matPair_vecFinSum_left]
  have hL : matPair R (daeLeftAct A a b Λ) u v =
      rFinSum R (fun k => rFinSum R (fun l =>
        R.mul (daeLeftAct A a b Λ k l) (R.mul (u k) (v l)))) := rfl
  rw [hL]
  apply rFinSum_congr
  intro k
  rw [matPair_vecFinSum_right]
  apply rFinSum_congr
  intro l
  dsimp [daeLeftAct]
  rw [A.smul_mul, A.mul_smul, matPair_smul_left, matPair_smul_right]
  rw [R.mul_comm (v l) (matPair R Λ (A.mul (stdBasis R d k) a) (A.mul b (stdBasis R d l)))]
  rw [R.mul_comm (u k) (v l), ← R.mul_assoc]
  exact R.mul_comm _ (u k)

lemma matPair_daeRightAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Λ : Fin d → Fin d → R.Carrier) (a b u v : Fin d → R.Carrier) :
    matPair R (daeRightAct A Λ a b) u v = matPair R Λ (A.mul a u) (A.mul v b) := by
  have hu : vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k)) = u :=
    vecFinSum_stdBasis_smul R u
  have hv : vecFinSum R (fun l => vecSmul R (v l) (stdBasis R d l)) = v :=
    vecFinSum_stdBasis_smul R v
  have hR : matPair R Λ (A.mul a u) (A.mul v b) =
      matPair R Λ (A.mul a (vecFinSum R (fun k => vecSmul R (u k) (stdBasis R d k))))
        (A.mul (vecFinSum R (fun l => vecSmul R (v l) (stdBasis R d l))) b) := by
    rw [hu, hv]
  rw [hR, a_mul_vecFinSum_right, a_mul_vecFinSum_left, matPair_vecFinSum_left]
  have hL : matPair R (daeRightAct A Λ a b) u v =
      rFinSum R (fun k => rFinSum R (fun l =>
        R.mul (daeRightAct A Λ a b k l) (R.mul (u k) (v l)))) := rfl
  rw [hL]
  apply rFinSum_congr
  intro k
  rw [matPair_vecFinSum_right]
  apply rFinSum_congr
  intro l
  dsimp [daeRightAct]
  rw [A.mul_smul, A.smul_mul, matPair_smul_left, matPair_smul_right]
  rw [R.mul_comm (v l) (matPair R Λ (A.mul a (stdBasis R d k)) (A.mul (stdBasis R d l) b))]
  rw [R.mul_comm (u k) (v l), ← R.mul_assoc]
  exact R.mul_comm _ (u k)

lemma mat_eq_of_matPair (R : CommRingData) {d : Nat} {Λ₁ Λ₂ : Fin d → Fin d → R.Carrier}
    (h : ∀ u v, matPair R Λ₁ u v = matPair R Λ₂ u v) : Λ₁ = Λ₂ := by
  funext i j
  have hij := h (stdBasis R d i) (stdBasis R d j)
  rwa [matPair_stdBasis, matPair_stdBasis] at hij

lemma daeLeftAct_add_mat {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a b (matAdd R Λ₁ Λ₂) = matAdd R (daeLeftAct A a b Λ₁) (daeLeftAct A a b Λ₂) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_add_mat, matPair_add_mat, matPair_daeLeftAct, matPair_daeLeftAct]

lemma daeLeftAct_zero_mat {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) :
    daeLeftAct A a b (fun _ _ => R.zero) = fun _ _ => R.zero := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_zero_mat, matPair_zero_mat]

lemma daeLeftAct_add_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ a₂ b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (vecAdd R a₁ a₂) b Λ = matAdd R (daeLeftAct A a₁ b Λ) (daeLeftAct A a₂ b Λ) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, A.mul_add, matPair_add_left, matPair_add_mat,
      matPair_daeLeftAct, matPair_daeLeftAct]

lemma daeLeftAct_add_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b₁ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a (vecAdd R b₁ b₂) Λ = matAdd R (daeLeftAct A a b₁ Λ) (daeLeftAct A a b₂ Λ) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, A.add_mul, matPair_add_right, matPair_add_mat,
      matPair_daeLeftAct, matPair_daeLeftAct]

lemma daeLeftAct_zero_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (fun _ => R.zero) b Λ = fun _ _ => R.zero := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, a_mul_zero, matPair_zero_left, matPair_zero_mat]

lemma daeLeftAct_zero_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a (fun _ => R.zero) Λ = fun _ _ => R.zero := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, a_zero_mul, matPair_zero_right, matPair_zero_mat]

lemma daeLeftAct_mul_left {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ a₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (A.mul a₁ a₂) A.one Λ = daeLeftAct A a₁ A.one (daeLeftAct A a₂ A.one Λ) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_daeLeftAct, matPair_daeLeftAct]
  simp only [A.one_mul, A.mul_assoc]

lemma daeLeftAct_mul_right {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b₁ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A A.one (A.mul b₁ b₂) Λ = daeLeftAct A A.one b₂ (daeLeftAct A A.one b₁ Λ) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_daeLeftAct, matPair_daeLeftAct]
  simp only [A.mul_one, A.mul_assoc]

lemma daeLeftAct_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A A.one A.one Λ = Λ := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, A.mul_one, A.one_mul]

lemma daeLeftAct_lr_assoc {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a A.one (daeLeftAct A A.one b Λ) =
      daeLeftAct A A.one b (daeLeftAct A a A.one Λ) := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_daeLeftAct, matPair_daeLeftAct, matPair_daeLeftAct]
  simp only [A.one_mul, A.mul_one]

lemma daeLeftAct_daeRightAct_comm {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a₁ b₁ a₂ b₂ : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a₁ b₁ (daeRightAct A Λ a₂ b₂) = daeRightAct A (daeLeftAct A a₁ b₁ Λ) a₂ b₂ := by
  apply mat_eq_of_matPair R
  intro u v
  rw [matPair_daeLeftAct, matPair_daeRightAct, matPair_daeRightAct, matPair_daeLeftAct,
      A.mul_assoc, A.mul_assoc]

lemma outer_add_left (R : CommRingData) {d : Nat} (φ₁ φ₂ ψ : Fin d → R.Carrier) :
    outerMat R (vecAdd R φ₁ φ₂) ψ = matAdd R (outerMat R φ₁ ψ) (outerMat R φ₂ ψ) := by
  funext i j
  exact r_add_mul R (φ₁ i) (φ₂ i) (ψ j)

lemma outer_add_right (R : CommRingData) {d : Nat} (φ ψ₁ ψ₂ : Fin d → R.Carrier) :
    outerMat R φ (vecAdd R ψ₁ ψ₂) = matAdd R (outerMat R φ ψ₁) (outerMat R φ ψ₂) := by
  funext i j
  exact R.mul_add (φ i) (ψ₁ j) (ψ₂ j)

lemma outer_zero_left (R : CommRingData) {d : Nat} (ψ : Fin d → R.Carrier) :
    outerMat R (fun _ => R.zero) ψ = fun _ _ => R.zero := by
  funext i j
  exact r_zero_mul R (ψ j)

lemma outer_zero_right (R : CommRingData) {d : Nat} (φ : Fin d → R.Carrier) :
    outerMat R φ (fun _ => R.zero) = fun _ _ => R.zero := by
  funext i j
  exact r_mul_zero R (φ i)

lemma daeLeftAct_one_outer {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b φ ψ : Fin d → R.Carrier) :
    daeLeftAct A A.one b (outerMat R φ ψ) = outerMat R φ (daRightAct A ψ b) := by
  funext i j
  dsimp [daeLeftAct, outerMat, daRightAct]
  rw [matPair_outer, A.mul_one, vecPair_stdBasis_right]

lemma daeRightAct_one_outer {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (b φ ψ : Fin d → R.Carrier) :
    daeRightAct A (outerMat R φ ψ) A.one b = outerMat R φ (daLeftAct A b ψ) := by
  funext i j
  dsimp [daeRightAct, outerMat, daLeftAct]
  rw [matPair_outer, A.one_mul, vecPair_stdBasis_right]

lemma daeRightAct_outer_one {R : CommRingData} {d : Nat} (A : FinFreeAlg R d)
    (a φ ψ : Fin d → R.Carrier) :
    daeRightAct A (outerMat R φ ψ) a A.one = outerMat R (daRightAct A φ a) ψ := by
  funext i j
  dsimp [daeRightAct, outerMat, daRightAct]
  rw [matPair_outer, A.mul_one, vecPair_stdBasis_right]

end VecAndMat

section AddMonoidAndLift

structure AddMonData (γ : Type) where
  zero : γ
  add : γ → γ → γ
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x

lemma addMon_add_zero {γ : Type} (Z : AddMonData γ) (x : γ) : Z.add x Z.zero = x := by
  rw [Z.add_comm, Z.zero_add]

lemma addMon_add_left_comm {γ : Type} (Z : AddMonData γ) (x y z : γ) :
    Z.add x (Z.add y z) = Z.add y (Z.add x z) := by
  rw [← Z.add_assoc, Z.add_comm x y, Z.add_assoc]

lemma addMon_interchange {α : Type} (Z : AddMonData α) (a b c d : α) :
    Z.add (Z.add a b) (Z.add c d) = Z.add (Z.add a c) (Z.add b d) := by
  rw [Z.add_assoc, addMon_add_left_comm Z b c d, ← Z.add_assoc]

def modAddMon {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {γ : Type}
    (M : LeftModOn A γ) : AddMonData γ where
  zero := M.zero
  add := M.add
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_comm := M.add_comm

lemma leftMod_add_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {γ : Type}
    (M : LeftModOn A γ) (x : γ) : M.add x M.zero = x :=
  addMon_add_zero (modAddMon M) x

def listFold {α γ : Type} (Z : AddMonData γ) (g : α → γ) : List α → γ
  | [] => Z.zero
  | x :: l => Z.add (g x) (listFold Z g l)

lemma listFold_append {α γ : Type} (Z : AddMonData γ) (g : α → γ) (l₁ l₂ : List α) :
    listFold Z g (l₁ ++ l₂) = Z.add (listFold Z g l₁) (listFold Z g l₂) := by
  induction l₁ with
  | nil => exact (Z.zero_add (listFold Z g l₂)).symm
  | cons x l₁ ih =>
    dsimp [listFold]
    rw [ih, Z.add_assoc]

def monFinSum {γ : Type} (Z : AddMonData γ) : ∀ {m : Nat}, (Fin m → γ) → γ
  | 0, _ => Z.zero
  | m + 1, f => Z.add (f ⟨0, Nat.zero_lt_succ m⟩) (monFinSum Z (fun i => f i.succ))

lemma monFinSum_congr {γ : Type} (Z : AddMonData γ) :
    ∀ {m : Nat} {f g : Fin m → γ}, (∀ i, f i = g i) → monFinSum Z f = monFinSum Z g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [monFinSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, monFinSum_congr Z (fun i => h i.succ)]

lemma monFinSum_zero {γ : Type} (Z : AddMonData γ) :
    ∀ (m : Nat), monFinSum Z (fun _ : Fin m => Z.zero) = Z.zero
  | 0 => rfl
  | m + 1 => by
    simp only [monFinSum]
    rw [monFinSum_zero Z m, Z.zero_add]

lemma monFinSum_add {γ : Type} (Z : AddMonData γ) :
    ∀ {m : Nat} (f g : Fin m → γ),
      monFinSum Z (fun i => Z.add (f i) (g i)) = Z.add (monFinSum Z f) (monFinSum Z g)
  | 0, _, _ => (Z.zero_add Z.zero).symm
  | _ + 1, f, g => by
    simp only [monFinSum]
    rw [monFinSum_add Z (fun i => f i.succ) (fun i => g i.succ)]
    rw [Z.add_assoc, Z.add_assoc]
    apply congrArg (Z.add _)
    rw [← Z.add_assoc, Z.add_comm (g ⟨0, Nat.zero_lt_succ _⟩), Z.add_assoc]

lemma monFinSum_comm {γ : Type} (Z : AddMonData γ) :
    ∀ {m n : Nat} (f : Fin m → Fin n → γ),
      monFinSum Z (fun i => monFinSum Z (fun j => f i j)) =
        monFinSum Z (fun j => monFinSum Z (fun i => f i j))
  | 0, n, _ => (monFinSum_zero Z n).symm
  | _ + 1, _, f => by
    simp only [monFinSum]
    rw [monFinSum_comm Z (fun i j => f i.succ j)]
    exact (monFinSum_add Z (fun j => f ⟨0, Nat.zero_lt_succ _⟩ j)
      (fun j => monFinSum Z (fun i => f i.succ j))).symm

lemma monFinSum_map {γ δ : Type} (Z₁ : AddMonData γ) (Z₂ : AddMonData δ) (h : γ → δ)
    (h0 : h Z₁.zero = Z₂.zero) (ha : ∀ x y, h (Z₁.add x y) = Z₂.add (h x) (h y)) :
    ∀ {m : Nat} (f : Fin m → γ), h (monFinSum Z₁ f) = monFinSum Z₂ (fun i => h (f i))
  | 0, _ => h0
  | _ + 1, f => by
    simp only [monFinSum]
    rw [ha, monFinSum_map Z₁ Z₂ h h0 ha (fun i => f i.succ)]

def tensAdd {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) : TensA N M → TensA N M → TensA N M :=
  fun x y =>
    Quot.lift
      (fun l₁ => Quot.lift
        (fun l₂ => Quot.mk (TensARel N M) (l₁ ++ l₂))
        (fun _ _ h₂ => Quot.sound (TensARel.append_cong (TensARel.refl l₁) h₂))
        y)
      (fun _ _ h₁ => by
        induction y using Quot.ind with
        | _ l₂ => exact Quot.sound (TensARel.append_cong h₁ (TensARel.refl l₂)))
      x

def tensAddMon {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) : AddMonData (TensA N M) where
  zero := Quot.mk (TensARel N M) []
  add := tensAdd N M
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        induction z using Quot.ind with
        | _ l₃ =>
          change Quot.mk (TensARel N M) ((l₁ ++ l₂) ++ l₃) =
            Quot.mk (TensARel N M) (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ l => rfl
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (TensARel.append_comm l₁ l₂)

lemma tensAPure_add_left {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (n₁ n₂ : α) (m : β) :
    tensAPure (N := N) (M := M) (N.add n₁ n₂) m =
      tensAdd N M (tensAPure n₁ m) (tensAPure n₂ m) :=
  Quot.sound (TensARel.add_left n₁ n₂ m)

lemma tensAPure_add_right {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (n : α) (m₁ m₂ : β) :
    tensAPure (N := N) (M := M) n (M.add m₁ m₂) =
      tensAdd N M (tensAPure n m₁) (tensAPure n m₂) :=
  Quot.sound (TensARel.add_right n m₁ m₂)

lemma tensAPure_zero_left {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (m : β) :
    tensAPure (N := N) (M := M) N.zero m = (tensAddMon N M).zero :=
  Quot.sound (TensARel.zero_left m)

lemma tensAPure_zero_right {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (n : α) :
    tensAPure (N := N) (M := M) n M.zero = (tensAddMon N M).zero :=
  Quot.sound (TensARel.zero_right n)

lemma tensAPure_act_bal {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (n : α) (a : Fin d → R.Carrier) (m : β) :
    tensAPure (N := N) (M := M) (N.rsmul n a) m = tensAPure (N := N) (M := M) n (M.lsmul a m) :=
  Quot.sound (TensARel.act_bal n a m)

def tensALiftAdd {R : CommRingData} {d : Nat} {α β γ : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (Z : AddMonData γ) (g : α → β → γ)
    (hal : ∀ n₁ n₂ m, g (N.add n₁ n₂) m = Z.add (g n₁ m) (g n₂ m))
    (har : ∀ n m₁ m₂, g n (M.add m₁ m₂) = Z.add (g n m₁) (g n m₂))
    (hzl : ∀ m, g N.zero m = Z.zero)
    (hzr : ∀ n, g n M.zero = Z.zero)
    (hb : ∀ n a m, g (N.rsmul n a) m = g n (M.lsmul a m)) :
    TensA N M → γ :=
  Quot.lift (listFold Z (fun p => g p.1 p.2))
    (fun l₁ l₂ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | append_cong _ _ ih₁ ih₂ =>
        rw [listFold_append, listFold_append, ih₁, ih₂]
      | append_comm l₁ l₂ =>
        rw [listFold_append, listFold_append, Z.add_comm]
      | add_left n₁ n₂ m =>
        dsimp [listFold]
        rw [addMon_add_zero Z (g n₂ m), addMon_add_zero, hal]
      | add_right n m₁ m₂ =>
        dsimp [listFold]
        rw [addMon_add_zero Z (g n m₂), addMon_add_zero, har]
      | zero_left m =>
        dsimp [listFold]
        rw [hzl, Z.zero_add]
      | zero_right n =>
        dsimp [listFold]
        rw [hzr, Z.zero_add]
      | act_bal n a m =>
        dsimp [listFold]
        rw [hb])

lemma tensALiftAdd_pure {R : CommRingData} {d : Nat} {α β γ : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (Z : AddMonData γ) (g : α → β → γ)
    (hal har hzl hzr hb) (n : α) (m : β) :
    tensALiftAdd N M Z g hal har hzl hzr hb (tensAPure n m) = g n m := by
  dsimp [tensALiftAdd, tensAPure, listFold]
  exact addMon_add_zero Z (g n m)

lemma tensALiftAdd_zero {R : CommRingData} {d : Nat} {α β γ : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (Z : AddMonData γ) (g : α → β → γ)
    (hal har hzl hzr hb) :
    tensALiftAdd N M Z g hal har hzl hzr hb (tensAddMon N M).zero = Z.zero := rfl

lemma tensALiftAdd_add {R : CommRingData} {d : Nat} {α β γ : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (Z : AddMonData γ) (g : α → β → γ)
    (hal har hzl hzr hb) (x y : TensA N M) :
    tensALiftAdd N M Z g hal har hzl hzr hb (tensAdd N M x y) =
      Z.add (tensALiftAdd N M Z g hal har hzl hzr hb x)
            (tensALiftAdd N M Z g hal har hzl hzr hb y) := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ =>
      change listFold Z (fun p => g p.1 p.2) (l₁ ++ l₂) =
        Z.add (listFold Z (fun p => g p.1 p.2) l₁) (listFold Z (fun p => g p.1 p.2) l₂)
      exact listFold_append Z _ l₁ l₂

lemma tensA_ext_add {R : CommRingData} {d : Nat} {α β γ : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (Z : AddMonData γ)
    (f₁ f₂ : TensA N M → γ)
    (h0₁ : f₁ (tensAddMon N M).zero = Z.zero)
    (ha₁ : ∀ x y, f₁ (tensAdd N M x y) = Z.add (f₁ x) (f₁ y))
    (h0₂ : f₂ (tensAddMon N M).zero = Z.zero)
    (ha₂ : ∀ x y, f₂ (tensAdd N M x y) = Z.add (f₂ x) (f₂ y))
    (hp : ∀ n m, f₁ (tensAPure n m) = f₂ (tensAPure n m)) :
    ∀ x, f₁ x = f₂ x := by
  intro x
  induction x using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact h0₁.trans h0₂.symm
    | cons p l ih =>
      let ql : TensA N M := Quot.mk (TensARel N M) l
      have hcons : (Quot.mk (TensARel N M) (p :: l) : TensA N M) =
          tensAdd N M (tensAPure p.1 p.2) ql := rfl
      rw [hcons, ha₁, ha₂, hp p.1 p.2, ih]

lemma tensAdd_cons {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) (p : α × β) (l : List (α × β)) :
    (Quot.mk (TensARel N M) (p :: l) : TensA N M) =
      tensAdd N M (tensAPure p.1 p.2) (Quot.mk (TensARel N M) l : TensA N M) := rfl

lemma tensAdd_mk {R : CommRingData} {d : Nat} {α β : Type}
    (N : RightAct R d α) (M : LeftAct R d β) :
    ∀ (l₁ l₂ : List (α × β)),
      tensAdd N M (Quot.mk (TensARel N M) l₁ : TensA N M)
        (Quot.mk (TensARel N M) l₂ : TensA N M) =
        (Quot.mk (TensARel N M) (l₁ ++ l₂) : TensA N M)
  | [], _ => rfl
  | p :: l₁, l₂ => by
    have h1 : (Quot.mk (TensARel N M) (p :: l₁) : TensA N M) =
        tensAdd N M (tensAPure p.1 p.2) (Quot.mk (TensARel N M) l₁ : TensA N M) :=
      tensAdd_cons N M p l₁
    have h2 : tensAdd N M (tensAdd N M (tensAPure p.1 p.2) (Quot.mk (TensARel N M) l₁ : TensA N M))
        (Quot.mk (TensARel N M) l₂ : TensA N M) =
        tensAdd N M (tensAPure p.1 p.2)
          (tensAdd N M (Quot.mk (TensARel N M) l₁ : TensA N M)
            (Quot.mk (TensARel N M) l₂ : TensA N M)) :=
      (tensAddMon N M).add_assoc (tensAPure p.1 p.2)
        (Quot.mk (TensARel N M) l₁ : TensA N M) (Quot.mk (TensARel N M) l₂ : TensA N M)
    rw [h1, h2, tensAdd_mk N M l₁ l₂, ← tensAdd_cons N M p (l₁ ++ l₂)]
    rfl

def nuAeAdd {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    NuAe A X → NuAe A X → NuAe A X :=
  fun x y =>
    Quot.lift
      (fun l₁ => Quot.lift
        (fun l₂ => Quot.mk (NuAeRel A X) (l₁ ++ l₂))
        (fun _ _ h₂ => Quot.sound (NuAeRel.append_cong (NuAeRel.refl l₁) h₂))
        y)
      (fun _ _ h₁ => by
        induction y using Quot.ind with
        | _ l₂ => exact Quot.sound (NuAeRel.append_cong h₁ (NuAeRel.refl l₂)))
      x

def nuAeAddMon {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    AddMonData (NuAe A X) where
  zero := Quot.mk (NuAeRel A X) []
  add := nuAeAdd X
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        induction z using Quot.ind with
        | _ l₃ =>
          change Quot.mk (NuAeRel A X) ((l₁ ++ l₂) ++ l₃) =
            Quot.mk (NuAeRel A X) (l₁ ++ (l₂ ++ l₃))
          rw [List.append_assoc]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ l => rfl
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (NuAeRel.append_comm l₁ l₂)

def nuAeLiftAdd {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) {γ : Type}
    (Z : AddMonData γ) (g : (Fin d → Fin d → R.Carrier) → X.Carrier → γ)
    (hal : ∀ Λ₁ Λ₂ x, g (matAdd R Λ₁ Λ₂) x = Z.add (g Λ₁ x) (g Λ₂ x))
    (har : ∀ Λ x₁ x₂, g Λ (X.add x₁ x₂) = Z.add (g Λ x₁) (g Λ x₂))
    (hzl : ∀ x, g (fun _ _ => R.zero) x = Z.zero)
    (hzr : ∀ Λ, g Λ X.zero = Z.zero)
    (hb : ∀ Λ a b x, g (daeRightAct A Λ a b) x = g Λ (X.lsmul a (X.rsmul x b))) :
    NuAe A X → γ :=
  Quot.lift (listFold Z (fun p => g p.1 p.2))
    (fun l₁ l₂ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      | append_cong _ _ ih₁ ih₂ =>
        rw [listFold_append, listFold_append, ih₁, ih₂]
      | append_comm l₁ l₂ =>
        rw [listFold_append, listFold_append, Z.add_comm]
      | add_left Λ₁ Λ₂ x =>
        dsimp [listFold]
        rw [addMon_add_zero Z (g Λ₂ x), addMon_add_zero]
        have heq : (fun i j => R.add (Λ₁ i j) (Λ₂ i j)) = matAdd R Λ₁ Λ₂ := rfl
        rw [heq, hal]
      | add_right Λ x₁ x₂ =>
        dsimp [listFold]
        rw [addMon_add_zero Z (g Λ x₂), addMon_add_zero, har]
      | zero_left x =>
        dsimp [listFold]
        rw [hzl, Z.zero_add]
      | zero_right Λ =>
        dsimp [listFold]
        rw [hzr, Z.zero_add]
      | act_bal Λ a b x =>
        dsimp [listFold]
        rw [hb])

lemma nuAeLiftAdd_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) {γ : Type}
    (Z : AddMonData γ) (g : (Fin d → Fin d → R.Carrier) → X.Carrier → γ)
    (hal har hzl hzr hb) (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nuAeLiftAdd X Z g hal har hzl hzr hb (nuAePure Λ x) = g Λ x := by
  dsimp [nuAeLiftAdd, nuAePure, listFold]
  exact addMon_add_zero Z (g Λ x)

lemma nuAeLiftAdd_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) {γ : Type}
    (Z : AddMonData γ) (g : (Fin d → Fin d → R.Carrier) → X.Carrier → γ)
    (hal har hzl hzr hb) :
    nuAeLiftAdd X Z g hal har hzl hzr hb (nuAeAddMon X).zero = Z.zero := rfl

lemma nuAeLiftAdd_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) {γ : Type}
    (Z : AddMonData γ) (g : (Fin d → Fin d → R.Carrier) → X.Carrier → γ)
    (hal har hzl hzr hb) (u v : NuAe A X) :
    nuAeLiftAdd X Z g hal har hzl hzr hb (nuAeAdd X u v) =
      Z.add (nuAeLiftAdd X Z g hal har hzl hzr hb u)
            (nuAeLiftAdd X Z g hal har hzl hzr hb v) := by
  induction u using Quot.ind with
  | _ l₁ =>
    induction v using Quot.ind with
    | _ l₂ =>
      change listFold Z (fun p => g p.1 p.2) (l₁ ++ l₂) =
        Z.add (listFold Z (fun p => g p.1 p.2) l₁) (listFold Z (fun p => g p.1 p.2) l₂)
      exact listFold_append Z _ l₁ l₂

lemma nuAe_ext_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) {γ : Type}
    (Z : AddMonData γ) (f₁ f₂ : NuAe A X → γ)
    (h0₁ : f₁ (nuAeAddMon X).zero = Z.zero)
    (ha₁ : ∀ x y, f₁ (nuAeAdd X x y) = Z.add (f₁ x) (f₁ y))
    (h0₂ : f₂ (nuAeAddMon X).zero = Z.zero)
    (ha₂ : ∀ x y, f₂ (nuAeAdd X x y) = Z.add (f₂ x) (f₂ y))
    (hp : ∀ Λ x, f₁ (nuAePure Λ x) = f₂ (nuAePure Λ x)) :
    ∀ u, f₁ u = f₂ u := by
  intro u
  induction u using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact h0₁.trans h0₂.symm
    | cons p l ih =>
      let ql : NuAe A X := Quot.mk (NuAeRel A X) l
      have hcons : (Quot.mk (NuAeRel A X) (p :: l) : NuAe A X) =
          nuAeAdd X (nuAePure p.1 p.2) ql := rfl
      rw [hcons, ha₁, ha₂, hp p.1 p.2, ih]

lemma nuAeAdd_cons {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (p : (Fin d → Fin d → R.Carrier) × X.Carrier)
    (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    (Quot.mk (NuAeRel A X) (p :: l) : NuAe A X) =
      nuAeAdd X (nuAePure p.1 p.2) (Quot.mk (NuAeRel A X) l : NuAe A X) := rfl

lemma nuAeAdd_mk {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    ∀ (l₁ l₂ : List ((Fin d → Fin d → R.Carrier) × X.Carrier)),
      nuAeAdd X (Quot.mk (NuAeRel A X) l₁ : NuAe A X)
        (Quot.mk (NuAeRel A X) l₂ : NuAe A X) =
        (Quot.mk (NuAeRel A X) (l₁ ++ l₂) : NuAe A X)
  | [], _ => rfl
  | p :: l₁, l₂ => by
    have h1 : (Quot.mk (NuAeRel A X) (p :: l₁) : NuAe A X) =
        nuAeAdd X (nuAePure p.1 p.2) (Quot.mk (NuAeRel A X) l₁ : NuAe A X) :=
      nuAeAdd_cons X p l₁
    have h2 : nuAeAdd X (nuAeAdd X (nuAePure p.1 p.2) (Quot.mk (NuAeRel A X) l₁ : NuAe A X))
        (Quot.mk (NuAeRel A X) l₂ : NuAe A X) =
        nuAeAdd X (nuAePure p.1 p.2)
          (nuAeAdd X (Quot.mk (NuAeRel A X) l₁ : NuAe A X)
            (Quot.mk (NuAeRel A X) l₂ : NuAe A X)) :=
      (nuAeAddMon X).add_assoc (nuAePure p.1 p.2)
        (Quot.mk (NuAeRel A X) l₁ : NuAe A X) (Quot.mk (NuAeRel A X) l₂ : NuAe A X)
    rw [h1, h2, nuAeAdd_mk X l₁ l₂, ← nuAeAdd_cons X p (l₁ ++ l₂)]
    rfl

lemma nuAePure_add_left {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nuAePure (A := A) (X := X) (matAdd R Λ₁ Λ₂) x =
      nuAeAdd X (nuAePure Λ₁ x) (nuAePure Λ₂ x) := by
  have h1 : nuAePure (A := A) (X := X) (matAdd R Λ₁ Λ₂) x =
      Quot.mk (NuAeRel A X) [(fun i j => R.add (Λ₁ i j) (Λ₂ i j), x)] := rfl
  have hp2 : nuAePure (A := A) (X := X) Λ₂ x = Quot.mk (NuAeRel A X) [(Λ₂, x)] := rfl
  rw [h1, hp2, ← nuAeAdd_cons X (Λ₁, x) [(Λ₂, x)]]
  exact Quot.sound (NuAeRel.add_left Λ₁ Λ₂ x)

lemma nuAePure_add_right {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (Λ : Fin d → Fin d → R.Carrier) (x₁ x₂ : X.Carrier) :
    nuAePure (A := A) (X := X) Λ (X.add x₁ x₂) =
      nuAeAdd X (nuAePure Λ x₁) (nuAePure Λ x₂) := by
  have h1 : nuAePure (A := A) (X := X) Λ (X.add x₁ x₂) =
      Quot.mk (NuAeRel A X) [(Λ, X.add x₁ x₂)] := rfl
  have hp2 : nuAePure (A := A) (X := X) Λ x₂ = Quot.mk (NuAeRel A X) [(Λ, x₂)] := rfl
  rw [h1, hp2, ← nuAeAdd_cons X (Λ, x₁) [(Λ, x₂)]]
  exact Quot.sound (NuAeRel.add_right Λ x₁ x₂)

end AddMonoidAndLift

section ModuleConstructions

structure LeftBimodAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) {α : Type}
    (N : RightAct R d α) where
  lsmul : (Fin d → R.Carrier) → α → α
  lsmul_add : ∀ a n₁ n₂, lsmul a (N.add n₁ n₂) = N.add (lsmul a n₁) (lsmul a n₂)
  add_lsmul : ∀ a b n, lsmul (vecAdd R a b) n = N.add (lsmul a n) (lsmul b n)
  lsmul_zero : ∀ a, lsmul a N.zero = N.zero
  zero_lsmul : ∀ n, lsmul (fun _ => R.zero) n = N.zero
  lsmul_mul : ∀ a b n, lsmul (A.mul a b) n = lsmul a (lsmul b n)
  one_lsmul : ∀ n, lsmul A.one n = n
  lr_assoc : ∀ a n b, lsmul a (N.rsmul n b) = N.rsmul (lsmul a n) b

lemma tensARel_map_lsmul {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {N : RightAct R d α} (B : LeftBimodAct A N) (M : LeftAct R d β) (a : Fin d → R.Carrier)
    {l₁ l₂ : List (α × β)} (h : TensARel N M l₁ l₂) :
    TensARel N M (l₁.map (fun p => (B.lsmul a p.1, p.2)))
                 (l₂.map (fun p => (B.lsmul a p.1, p.2))) := by
  induction h with
  | refl l => exact TensARel.refl _
  | symm _ ih => exact TensARel.symm ih
  | trans _ _ ih₁ ih₂ => exact TensARel.trans ih₁ ih₂
  | append_cong _ _ ih₁ ih₂ =>
    rw [List.map_append, List.map_append]
    exact TensARel.append_cong ih₁ ih₂
  | append_comm l₁ l₂ =>
    rw [List.map_append, List.map_append]
    exact TensARel.append_comm _ _
  | add_left n₁ n₂ m =>
    dsimp [List.map]
    rw [B.lsmul_add]
    exact TensARel.add_left _ _ _
  | add_right n m₁ m₂ =>
    dsimp [List.map]
    exact TensARel.add_right _ _ _
  | zero_left m =>
    dsimp [List.map]
    rw [B.lsmul_zero]
    exact TensARel.zero_left _
  | zero_right n =>
    dsimp [List.map]
    exact TensARel.zero_right _
  | act_bal n b m =>
    dsimp [List.map]
    rw [B.lr_assoc]
    exact TensARel.act_bal _ _ _

lemma tensARel_map_add_lsmul {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {N : RightAct R d α} (B : LeftBimodAct A N) (M : LeftAct R d β) (a b : Fin d → R.Carrier)
    (l : List (α × β)) :
    TensARel N M (l.map (fun p => (B.lsmul (vecAdd R a b) p.1, p.2)))
      (l.map (fun p => (B.lsmul a p.1, p.2)) ++ l.map (fun p => (B.lsmul b p.1, p.2))) := by
  induction l with
  | nil => exact TensARel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : TensARel N M [(B.lsmul (vecAdd R a b) p.1, p.2)]
        [(B.lsmul a p.1, p.2), (B.lsmul b p.1, p.2)] := by
      rw [B.add_lsmul]
      exact TensARel.add_left _ _ _
    have h1 := TensARel.append_cong hhead ih
    have hcomm1 : TensARel N M
        ([(B.lsmul b p.1, p.2)] ++
          (l.map (fun p => (B.lsmul a p.1, p.2)) ++ l.map (fun p => (B.lsmul b p.1, p.2))))
        (l.map (fun p => (B.lsmul a p.1, p.2)) ++
          ([(B.lsmul b p.1, p.2)] ++ l.map (fun p => (B.lsmul b p.1, p.2)))) := by
      rw [← List.append_assoc]
      exact TensARel.trans
        (TensARel.append_cong (TensARel.append_comm (N := N) (M := M) _ _) (TensARel.refl _))
        (by rw [List.append_assoc]; exact TensARel.refl _)
    have hcomm : TensARel N M
        ([(B.lsmul a p.1, p.2)] ++ [(B.lsmul b p.1, p.2)] ++
          (l.map (fun p => (B.lsmul a p.1, p.2)) ++ l.map (fun p => (B.lsmul b p.1, p.2))))
        (([(B.lsmul a p.1, p.2)] ++ l.map (fun p => (B.lsmul a p.1, p.2))) ++
         ([(B.lsmul b p.1, p.2)] ++ l.map (fun p => (B.lsmul b p.1, p.2)))) := by
      rw [List.append_assoc [(B.lsmul a p.1, p.2)]]
      have hmid := TensARel.append_cong (TensARel.refl [(B.lsmul a p.1, p.2)]) hcomm1
      rw [← List.append_assoc] at hmid
      exact hmid
    exact TensARel.trans h1 hcomm

lemma tensARel_map_zero_lsmul {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {N : RightAct R d α} (B : LeftBimodAct A N) (M : LeftAct R d β) (l : List (α × β)) :
    TensARel N M (l.map (fun p => (B.lsmul (fun _ => R.zero) p.1, p.2))) [] := by
  induction l with
  | nil => exact TensARel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : TensARel N M [(B.lsmul (fun _ => R.zero) p.1, p.2)] [] := by
      rw [B.zero_lsmul]
      exact TensARel.zero_left _
    exact TensARel.append_cong hhead ih

def mkTensLeftModOn {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {N : RightAct R d α} (B : LeftBimodAct A N) (M : LeftAct R d β) :
    LeftModOn A (TensA N M) where
  zero := (tensAddMon N M).zero
  add := tensAdd N M
  lsmul a := Quot.lift
    (fun l => Quot.mk (TensARel N M) (l.map (fun p => (B.lsmul a p.1, p.2))))
    (fun _ _ h => Quot.sound (tensARel_map_lsmul B M a h))
  add_assoc := (tensAddMon N M).add_assoc
  zero_add := (tensAddMon N M).zero_add
  add_comm := (tensAddMon N M).add_comm
  lsmul_add := fun a x y => by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ =>
        change Quot.lift (fun l => Quot.mk (TensARel N M) (l.map (fun p => (B.lsmul a p.1, p.2))))
            (fun _ _ h => Quot.sound (tensARel_map_lsmul B M a h))
            (tensAdd N M (Quot.mk (TensARel N M) l₁) (Quot.mk (TensARel N M) l₂)) =
          tensAdd N M (Quot.mk (TensARel N M) (l₁.map _)) (Quot.mk (TensARel N M) (l₂.map _))
        rw [tensAdd_mk, tensAdd_mk]
        change Quot.mk (TensARel N M) ((l₁ ++ l₂).map _) =
          Quot.mk (TensARel N M) (l₁.map _ ++ l₂.map _)
        rw [List.map_append]
  add_lsmul := fun a b x => by
    induction x using Quot.ind with
    | _ l =>
      change Quot.mk (TensARel N M) (l.map _) =
        tensAdd N M (Quot.mk (TensARel N M) (l.map _)) (Quot.mk (TensARel N M) (l.map _))
      rw [tensAdd_mk]
      exact Quot.sound (tensARel_map_add_lsmul B M a b l)
  lsmul_zero := fun _ => rfl
  zero_lsmul := fun x => by
    induction x using Quot.ind with
    | _ l => exact Quot.sound (tensARel_map_zero_lsmul B M l)
  lsmul_mul := fun a b x => by
    induction x using Quot.ind with
    | _ l =>
      change Quot.mk (TensARel N M) (l.map _) = Quot.mk (TensARel N M) ((l.map _).map _)
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp
      rw [B.lsmul_mul]
  one_lsmul := fun x => by
    induction x using Quot.ind with
    | _ l =>
      change Quot.mk (TensARel N M) (l.map _) = Quot.mk (TensARel N M) l
      have hm : l.map (fun p => (B.lsmul A.one p.1, p.2)) = l := by
        induction l with
        | nil => rfl
        | cons p l ih =>
          dsimp [List.map]
          rw [B.one_lsmul, ih]
      rw [hm]

def daLeftBimodAct {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) :
    LeftBimodAct A (daRightActData A) where
  lsmul := daLeftAct A
  lsmul_add := daLeftAct_add_right A
  add_lsmul := daLeftAct_add_left A
  lsmul_zero := daLeftAct_zero_right A
  zero_lsmul := daLeftAct_zero_left A
  lsmul_mul := daLeftAct_mul A
  one_lsmul := daLeftAct_one A
  lr_assoc := da_lr_assoc A

def nuAInst {R : CommRingData} {d : Nat} (A : FinFreeAlg R d) (M : LeftMod A) :
    LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct) :=
  mkTensLeftModOn (daLeftBimodAct A) M.inst.toLeftAct

def bimodLeftBimodAct {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    LeftBimodAct A X.toRightAct where
  lsmul := X.lsmul
  lsmul_add := X.lsmul_add
  add_lsmul := X.add_lsmul
  lsmul_zero := X.lsmul_zero
  zero_lsmul := X.zero_lsmul
  lsmul_mul := X.lsmul_mul
  one_lsmul := X.one_lsmul
  lr_assoc := X.lr_assoc

def bimodTensInst {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    LeftModOn A (TensA X.toRightAct M.inst.toLeftAct) :=
  mkTensLeftModOn (bimodLeftBimodAct X) M.inst.toLeftAct

lemma nuAeRel_map_daeLeftAct {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (a b : Fin d → R.Carrier)
    {l₁ l₂ : List ((Fin d → Fin d → R.Carrier) × X.Carrier)} (h : NuAeRel A X l₁ l₂) :
    NuAeRel A X (l₁.map (fun p => (daeLeftAct A a b p.1, p.2)))
                (l₂.map (fun p => (daeLeftAct A a b p.1, p.2))) := by
  induction h with
  | refl _ => exact NuAeRel.refl _
  | symm _ ih => exact NuAeRel.symm ih
  | trans _ _ ih₁ ih₂ => exact NuAeRel.trans ih₁ ih₂
  | append_cong _ _ ih₁ ih₂ =>
    rw [List.map_append, List.map_append]
    exact NuAeRel.append_cong ih₁ ih₂
  | append_comm l₁ l₂ =>
    rw [List.map_append, List.map_append]
    exact NuAeRel.append_comm _ _
  | add_left Λ₁ Λ₂ x =>
    dsimp [List.map]
    have heq : (fun i j => R.add (Λ₁ i j) (Λ₂ i j)) = matAdd R Λ₁ Λ₂ := rfl
    rw [heq, daeLeftAct_add_mat]
    exact NuAeRel.add_left _ _ _
  | add_right Λ x₁ x₂ =>
    dsimp [List.map]
    exact NuAeRel.add_right _ _ _
  | zero_left x =>
    dsimp [List.map]
    rw [daeLeftAct_zero_mat]
    exact NuAeRel.zero_left _
  | zero_right Λ =>
    dsimp [List.map]
    exact NuAeRel.zero_right _
  | act_bal Λ a₂ b₂ x =>
    dsimp [List.map]
    rw [daeLeftAct_daeRightAct_comm]
    exact NuAeRel.act_bal _ _ _ _

lemma nuAeRel_map_add_left {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (a₁ a₂ b : Fin d → R.Carrier) (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    NuAeRel A X (l.map (fun p => (daeLeftAct A (vecAdd R a₁ a₂) b p.1, p.2)))
      (l.map (fun p => (daeLeftAct A a₁ b p.1, p.2)) ++
       l.map (fun p => (daeLeftAct A a₂ b p.1, p.2))) := by
  induction l with
  | nil => exact NuAeRel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : NuAeRel A X [(daeLeftAct A (vecAdd R a₁ a₂) b p.1, p.2)]
        [(daeLeftAct A a₁ b p.1, p.2), (daeLeftAct A a₂ b p.1, p.2)] := by
      rw [daeLeftAct_add_left]
      exact NuAeRel.add_left _ _ _
    have h1 := NuAeRel.append_cong hhead ih
    have hcomm1 : NuAeRel A X
        ([(daeLeftAct A a₂ b p.1, p.2)] ++
          (l.map (fun p => (daeLeftAct A a₁ b p.1, p.2)) ++
           l.map (fun p => (daeLeftAct A a₂ b p.1, p.2))))
        (l.map (fun p => (daeLeftAct A a₁ b p.1, p.2)) ++
          ([(daeLeftAct A a₂ b p.1, p.2)] ++
           l.map (fun p => (daeLeftAct A a₂ b p.1, p.2)))) := by
      rw [← List.append_assoc]
      exact NuAeRel.trans
        (NuAeRel.append_cong (NuAeRel.append_comm _ _) (NuAeRel.refl _))
        (by rw [List.append_assoc]; exact NuAeRel.refl _)
    have hcomm : NuAeRel A X
        ([(daeLeftAct A a₁ b p.1, p.2)] ++ [(daeLeftAct A a₂ b p.1, p.2)] ++
          (l.map (fun p => (daeLeftAct A a₁ b p.1, p.2)) ++
           l.map (fun p => (daeLeftAct A a₂ b p.1, p.2))))
        (([(daeLeftAct A a₁ b p.1, p.2)] ++ l.map (fun p => (daeLeftAct A a₁ b p.1, p.2))) ++
         ([(daeLeftAct A a₂ b p.1, p.2)] ++ l.map (fun p => (daeLeftAct A a₂ b p.1, p.2)))) := by
      rw [List.append_assoc [(daeLeftAct A a₁ b p.1, p.2)]]
      have hmid := NuAeRel.append_cong (NuAeRel.refl [(daeLeftAct A a₁ b p.1, p.2)]) hcomm1
      rw [← List.append_assoc] at hmid
      exact hmid
    exact NuAeRel.trans h1 hcomm

lemma nuAeRel_map_add_right {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (a b₁ b₂ : Fin d → R.Carrier) (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    NuAeRel A X (l.map (fun p => (daeLeftAct A a (vecAdd R b₁ b₂) p.1, p.2)))
      (l.map (fun p => (daeLeftAct A a b₁ p.1, p.2)) ++
       l.map (fun p => (daeLeftAct A a b₂ p.1, p.2))) := by
  induction l with
  | nil => exact NuAeRel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : NuAeRel A X [(daeLeftAct A a (vecAdd R b₁ b₂) p.1, p.2)]
        [(daeLeftAct A a b₁ p.1, p.2), (daeLeftAct A a b₂ p.1, p.2)] := by
      rw [daeLeftAct_add_right]
      exact NuAeRel.add_left _ _ _
    have h1 := NuAeRel.append_cong hhead ih
    have hcomm1 : NuAeRel A X
        ([(daeLeftAct A a b₂ p.1, p.2)] ++
          (l.map (fun p => (daeLeftAct A a b₁ p.1, p.2)) ++
           l.map (fun p => (daeLeftAct A a b₂ p.1, p.2))))
        (l.map (fun p => (daeLeftAct A a b₁ p.1, p.2)) ++
          ([(daeLeftAct A a b₂ p.1, p.2)] ++
           l.map (fun p => (daeLeftAct A a b₂ p.1, p.2)))) := by
      rw [← List.append_assoc]
      exact NuAeRel.trans
        (NuAeRel.append_cong (NuAeRel.append_comm _ _) (NuAeRel.refl _))
        (by rw [List.append_assoc]; exact NuAeRel.refl _)
    have hcomm : NuAeRel A X
        ([(daeLeftAct A a b₁ p.1, p.2)] ++ [(daeLeftAct A a b₂ p.1, p.2)] ++
          (l.map (fun p => (daeLeftAct A a b₁ p.1, p.2)) ++
           l.map (fun p => (daeLeftAct A a b₂ p.1, p.2))))
        (([(daeLeftAct A a b₁ p.1, p.2)] ++ l.map (fun p => (daeLeftAct A a b₁ p.1, p.2))) ++
         ([(daeLeftAct A a b₂ p.1, p.2)] ++ l.map (fun p => (daeLeftAct A a b₂ p.1, p.2)))) := by
      rw [List.append_assoc [(daeLeftAct A a b₁ p.1, p.2)]]
      have hmid := NuAeRel.append_cong (NuAeRel.refl [(daeLeftAct A a b₁ p.1, p.2)]) hcomm1
      rw [← List.append_assoc] at hmid
      exact hmid
    exact NuAeRel.trans h1 hcomm

lemma nuAeRel_map_zero_left {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (b : Fin d → R.Carrier) (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    NuAeRel A X (l.map (fun p => (daeLeftAct A (fun _ => R.zero) b p.1, p.2))) [] := by
  induction l with
  | nil => exact NuAeRel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : NuAeRel A X [(daeLeftAct A (fun _ => R.zero) b p.1, p.2)] [] := by
      rw [daeLeftAct_zero_left]
      exact NuAeRel.zero_left _
    exact NuAeRel.append_cong hhead ih

lemma nuAeRel_map_zero_right {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A)
    (a : Fin d → R.Carrier) (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    NuAeRel A X (l.map (fun p => (daeLeftAct A a (fun _ => R.zero) p.1, p.2))) [] := by
  induction l with
  | nil => exact NuAeRel.refl []
  | cons p l ih =>
    dsimp [List.map]
    have hhead : NuAeRel A X [(daeLeftAct A a (fun _ => R.zero) p.1, p.2)] [] := by
      rw [daeLeftAct_zero_right]
      exact NuAeRel.zero_left _
    exact NuAeRel.append_cong hhead ih

def nuAeRightInst {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    RightModOn A (NuAe A X) where
  zero := (nuAeAddMon X).zero
  add := nuAeAdd X
  rsmul q b := Quot.lift
    (fun l => Quot.mk (NuAeRel A X) (l.map (fun p => (daeLeftAct A A.one b p.1, p.2))))
    (fun _ _ h => Quot.sound (nuAeRel_map_daeLeftAct X A.one b h)) q
  add_assoc := (nuAeAddMon X).add_assoc
  zero_add := (nuAeAddMon X).zero_add
  add_comm := (nuAeAddMon X).add_comm
  rsmul_add := fun q₁ q₂ b => by
    induction q₁ using Quot.ind with
    | _ l₁ =>
      induction q₂ using Quot.ind with
      | _ l₂ =>
        rw [nuAeAdd_mk]
        change Quot.mk (NuAeRel A X) ((l₁ ++ l₂).map _) =
          nuAeAdd X (Quot.mk (NuAeRel A X) (l₁.map _)) (Quot.mk (NuAeRel A X) (l₂.map _))
        rw [nuAeAdd_mk, List.map_append]
  add_rsmul := fun q b₁ b₂ => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) =
        nuAeAdd X (Quot.mk (NuAeRel A X) (l.map _)) (Quot.mk (NuAeRel A X) (l.map _))
      rw [nuAeAdd_mk]
      exact Quot.sound (nuAeRel_map_add_right X A.one b₁ b₂ l)
  rsmul_zero := fun _ => rfl
  zero_rsmul := fun q => by
    induction q using Quot.ind with
    | _ l => exact Quot.sound (nuAeRel_map_zero_right X A.one l)
  rsmul_mul := fun q b₁ b₂ => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) = Quot.mk (NuAeRel A X) ((l.map _).map _)
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp
      rw [daeLeftAct_mul_right]
  rsmul_one := fun q => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) = Quot.mk (NuAeRel A X) l
      have hm : l.map (fun p => (daeLeftAct A A.one A.one p.1, p.2)) = l := by
        induction l with
        | nil => rfl
        | cons p l ih =>
          dsimp [List.map]
          rw [daeLeftAct_one, ih]
      rw [hm]

def nuAeLeftBimodAct {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    LeftBimodAct A (nuAeRightInst X).toRightAct where
  lsmul a := Quot.lift
    (fun l => Quot.mk (NuAeRel A X) (l.map (fun p => (daeLeftAct A a A.one p.1, p.2))))
    (fun _ _ h => Quot.sound (nuAeRel_map_daeLeftAct X a A.one h))
  lsmul_add := fun a q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ l₁ =>
      induction q₂ using Quot.ind with
      | _ l₂ =>
        change Quot.lift (fun l => Quot.mk (NuAeRel A X) (l.map (fun p => (daeLeftAct A a A.one p.1, p.2))))
            (fun _ _ h => Quot.sound (nuAeRel_map_daeLeftAct X a A.one h))
            (nuAeAdd X (Quot.mk (NuAeRel A X) l₁) (Quot.mk (NuAeRel A X) l₂)) =
          nuAeAdd X (Quot.mk (NuAeRel A X) (l₁.map _)) (Quot.mk (NuAeRel A X) (l₂.map _))
        rw [nuAeAdd_mk, nuAeAdd_mk]
        change Quot.mk (NuAeRel A X) ((l₁ ++ l₂).map _) = Quot.mk (NuAeRel A X) (l₁.map _ ++ l₂.map _)
        rw [List.map_append]
  add_lsmul := fun a b q => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) =
        nuAeAdd X (Quot.mk (NuAeRel A X) (l.map _)) (Quot.mk (NuAeRel A X) (l.map _))
      rw [nuAeAdd_mk]
      exact Quot.sound (nuAeRel_map_add_left X a b A.one l)
  lsmul_zero := fun _ => rfl
  zero_lsmul := fun q => by
    induction q using Quot.ind with
    | _ l => exact Quot.sound (nuAeRel_map_zero_left X A.one l)
  lsmul_mul := fun a b q => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) = Quot.mk (NuAeRel A X) ((l.map _).map _)
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp
      rw [daeLeftAct_mul_left]
  one_lsmul := fun q => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) (l.map _) = Quot.mk (NuAeRel A X) l
      have hm : l.map (fun p => (daeLeftAct A A.one A.one p.1, p.2)) = l := by
        induction l with
        | nil => rfl
        | cons p l ih =>
          dsimp [List.map]
          rw [daeLeftAct_one, ih]
      rw [hm]
  lr_assoc := fun a q b => by
    induction q using Quot.ind with
    | _ l =>
      change Quot.mk (NuAeRel A X) ((l.map _).map _) = Quot.mk (NuAeRel A X) ((l.map _).map _)
      rw [List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp
      rw [daeLeftAct_lr_assoc]

def nuAeTensInst {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    LeftModOn A (TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct) :=
  mkTensLeftModOn (nuAeLeftBimodAct X) M.inst.toLeftAct

end ModuleConstructions

section IsoTools

def LeftActIso.refl {R : CommRingData} {d : Nat} {α : Type} (M : LeftAct R d α) :
    LeftActIso M M where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_lsmul := fun _ _ => rfl

def isoTrans {R : CommRingData} {d : Nat} {α β γ : Type}
    {M : LeftAct R d α} {N : LeftAct R d β} {P : LeftAct R d γ}
    (e₁ : LeftActIso M N) (e₂ : LeftActIso N P) : LeftActIso M P where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  left_inv := fun x => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by rw [e₁.right_inv, e₂.right_inv]
  map_add := fun x y => by rw [e₁.map_add, e₂.map_add]
  map_lsmul := fun a x => by rw [e₁.map_lsmul, e₂.map_lsmul]

lemma leftActIso_map_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {M : LeftModOn A α} {N : LeftModOn A β}
    (e : LeftActIso M.toLeftAct N.toLeftAct) :
    e.toFun M.zero = N.zero := by
  have h1 : M.lsmul (fun _ => R.zero) M.zero = M.zero := M.zero_lsmul M.zero
  calc
    e.toFun M.zero = e.toFun (M.lsmul (fun _ => R.zero) M.zero) := by rw [h1]
    _ = N.lsmul (fun _ => R.zero) (e.toFun M.zero) := e.map_lsmul _ _
    _ = N.zero := N.zero_lsmul _

lemma leftActIso_inv_add {R : CommRingData} {d : Nat} {α β : Type}
    {M : LeftAct R d α} {N : LeftAct R d β}
    (e : LeftActIso M N) (y₁ y₂ : β) :
    e.invFun (N.add y₁ y₂) = M.add (e.invFun y₁) (e.invFun y₂) := by
  have h : N.add y₁ y₂ = e.toFun (M.add (e.invFun y₁) (e.invFun y₂)) := by
    rw [e.map_add, e.right_inv, e.right_inv]
  rw [h, e.left_inv]

lemma leftActIso_inv_lsmul {R : CommRingData} {d : Nat} {α β : Type}
    {M : LeftAct R d α} {N : LeftAct R d β}
    (e : LeftActIso M N) (a : Fin d → R.Carrier) (y : β) :
    e.invFun (N.lsmul a y) = M.lsmul a (e.invFun y) := by
  have h : N.lsmul a y = e.toFun (M.lsmul a (e.invFun y)) := by
    rw [e.map_lsmul, e.right_inv]
  rw [h, e.left_inv]

lemma leftActIso_inv_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    {M : LeftModOn A α} {N : LeftModOn A β}
    (e : LeftActIso M.toLeftAct N.toLeftAct) :
    e.invFun N.zero = M.zero := by
  have h : N.zero = e.toFun M.zero := (leftActIso_map_zero e).symm
  rw [h, e.left_inv]

def directSumModOn {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (Y P : LeftMod A) : LeftModOn A (Y.Carrier × P.Carrier) where
  zero := (Y.inst.zero, P.inst.zero)
  add p q := (Y.inst.add p.1 q.1, P.inst.add p.2 q.2)
  lsmul a p := (Y.inst.lsmul a p.1, P.inst.lsmul a p.2)
  add_assoc := fun x y z => by apply Prod.ext; exact Y.inst.add_assoc _ _ _; exact P.inst.add_assoc _ _ _
  zero_add := fun x => by apply Prod.ext; exact Y.inst.zero_add _; exact P.inst.zero_add _
  add_comm := fun x y => by apply Prod.ext; exact Y.inst.add_comm _ _; exact P.inst.add_comm _ _
  lsmul_add := fun a x y => by apply Prod.ext; exact Y.inst.lsmul_add _ _ _; exact P.inst.lsmul_add _ _ _
  add_lsmul := fun a b x => by apply Prod.ext; exact Y.inst.add_lsmul _ _ _; exact P.inst.add_lsmul _ _ _
  lsmul_zero := fun a => by apply Prod.ext; exact Y.inst.lsmul_zero _; exact P.inst.lsmul_zero _
  zero_lsmul := fun x => by apply Prod.ext; exact Y.inst.zero_lsmul _; exact P.inst.zero_lsmul _
  lsmul_mul := fun a b x => by apply Prod.ext; exact Y.inst.lsmul_mul _ _ _; exact P.inst.lsmul_mul _ _ _
  one_lsmul := fun x => by apply Prod.ext; exact Y.inst.one_lsmul _; exact P.inst.one_lsmul _

def tensMapIso {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α : Type}
    {N : RightAct R d α} (B : LeftBimodAct A N)
    (M₁ M₂ : LeftMod A) (e : LeftActIso M₁.inst.toLeftAct M₂.inst.toLeftAct) :
    LeftActIso (mkTensLeftModOn B M₁.inst.toLeftAct).toLeftAct
      (mkTensLeftModOn B M₂.inst.toLeftAct).toLeftAct where
  toFun := tensALiftAdd N M₁.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct))
    (fun φ m₁ => tensAPure φ (e.toFun m₁))
    (fun φ₁ φ₂ _ => tensAPure_add_left N M₂.inst.toLeftAct φ₁ φ₂ _)
    (fun φ x y => by
      rw [e.map_add]
      exact tensAPure_add_right N M₂.inst.toLeftAct φ _ _)
    (fun _ => tensAPure_zero_left N M₂.inst.toLeftAct _)
    (fun φ => by
      rw [leftActIso_map_zero e]
      exact tensAPure_zero_right N M₂.inst.toLeftAct φ)
    (fun φ b m₁ => by
      rw [e.map_lsmul]
      exact tensAPure_act_bal N M₂.inst.toLeftAct φ b (e.toFun m₁))
  invFun := tensALiftAdd N M₂.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct))
    (fun φ m₂ => tensAPure φ (e.invFun m₂))
    (fun φ₁ φ₂ _ => tensAPure_add_left N M₁.inst.toLeftAct φ₁ φ₂ _)
    (fun φ x y => by
      rw [leftActIso_inv_add e]
      exact tensAPure_add_right N M₁.inst.toLeftAct φ _ _)
    (fun _ => tensAPure_zero_left N M₁.inst.toLeftAct _)
    (fun φ => by
      rw [leftActIso_inv_zero e]
      exact tensAPure_zero_right N M₁.inst.toLeftAct φ)
    (fun φ b m₂ => by
      rw [leftActIso_inv_lsmul e]
      exact tensAPure_act_bal N M₁.inst.toLeftAct φ b (e.invFun m₂))
  left_inv := fun q => by
    let G := tensALiftAdd N M₂.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct))
      (fun φ m₂ => tensAPure φ (e.invFun m₂))
      (fun φ₁ φ₂ _ => tensAPure_add_left N M₁.inst.toLeftAct φ₁ φ₂ _)
      (fun φ x y => by
        rw [leftActIso_inv_add e]
        exact tensAPure_add_right N M₁.inst.toLeftAct φ _ _)
      (fun _ => tensAPure_zero_left N M₁.inst.toLeftAct _)
      (fun φ => by
        rw [leftActIso_inv_zero e]
        exact tensAPure_zero_right N M₁.inst.toLeftAct φ)
      (fun φ b m₂ => by
        rw [leftActIso_inv_lsmul e]
        exact tensAPure_act_bal N M₁.inst.toLeftAct φ b (e.invFun m₂))
    let F := tensALiftAdd N M₁.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct))
      (fun φ m₁ => tensAPure φ (e.toFun m₁))
      (fun φ₁ φ₂ _ => tensAPure_add_left N M₂.inst.toLeftAct φ₁ φ₂ _)
      (fun φ x y => by
        rw [e.map_add]
        exact tensAPure_add_right N M₂.inst.toLeftAct φ _ _)
      (fun _ => tensAPure_zero_left N M₂.inst.toLeftAct _)
      (fun φ => by
        rw [leftActIso_map_zero e]
        exact tensAPure_zero_right N M₂.inst.toLeftAct φ)
      (fun φ b m₁ => by
        rw [e.map_lsmul]
        exact tensAPure_act_bal N M₂.inst.toLeftAct φ b (e.toFun m₁))
    change G (F q) = q
    apply tensA_ext_add N M₁.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct))
      (fun u => G (F u)) id
    · have h1 : F (tensAddMon N M₁.inst.toLeftAct).zero =
          (tensAddMon N M₂.inst.toLeftAct).zero := by
        dsimp [F]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      have h2 : G (tensAddMon N M₂.inst.toLeftAct).zero =
          (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct)).zero := by
        dsimp [G]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      change G (F (tensAddMon N M₁.inst.toLeftAct).zero) = _
      rw [h1, h2]
    · intro x y
      have h1 : F (tensAdd N M₁.inst.toLeftAct x y) =
          tensAdd N M₂.inst.toLeftAct (F x) (F y) := by
        dsimp [F]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
      have h2 : G (tensAdd N M₂.inst.toLeftAct (F x) (F y)) =
          (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct)).add (G (F x)) (G (F y)) := by
        dsimp [G]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (F x) (F y)
      rw [h1, h2]
    · rfl
    · intro _ _; rfl
    · intro φ m₁
      have h1 : F (tensAPure φ m₁) = tensAPure φ (e.toFun m₁) := by
        dsimp [F]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ m₁
      have h2 : G (tensAPure φ (e.toFun m₁)) = tensAPure φ (e.invFun (e.toFun m₁)) := by
        dsimp [G]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ (e.toFun m₁)
      rw [h1, h2, e.left_inv]
      rfl
  right_inv := fun q => by
    let F := tensALiftAdd N M₁.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct))
      (fun φ m₁ => tensAPure φ (e.toFun m₁))
      (fun φ₁ φ₂ _ => tensAPure_add_left N M₂.inst.toLeftAct φ₁ φ₂ _)
      (fun φ x y => by
        rw [e.map_add]
        exact tensAPure_add_right N M₂.inst.toLeftAct φ _ _)
      (fun _ => tensAPure_zero_left N M₂.inst.toLeftAct _)
      (fun φ => by
        rw [leftActIso_map_zero e]
        exact tensAPure_zero_right N M₂.inst.toLeftAct φ)
      (fun φ b m₁ => by
        rw [e.map_lsmul]
        exact tensAPure_act_bal N M₂.inst.toLeftAct φ b (e.toFun m₁))
    let G := tensALiftAdd N M₂.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₁.inst.toLeftAct))
      (fun φ m₂ => tensAPure φ (e.invFun m₂))
      (fun φ₁ φ₂ _ => tensAPure_add_left N M₁.inst.toLeftAct φ₁ φ₂ _)
      (fun φ x y => by
        rw [leftActIso_inv_add e]
        exact tensAPure_add_right N M₁.inst.toLeftAct φ _ _)
      (fun _ => tensAPure_zero_left N M₁.inst.toLeftAct _)
      (fun φ => by
        rw [leftActIso_inv_zero e]
        exact tensAPure_zero_right N M₁.inst.toLeftAct φ)
      (fun φ b m₂ => by
        rw [leftActIso_inv_lsmul e]
        exact tensAPure_act_bal N M₁.inst.toLeftAct φ b (e.invFun m₂))
    change F (G q) = q
    apply tensA_ext_add N M₂.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct))
      (fun u => F (G u)) id
    · have h1 : G (tensAddMon N M₂.inst.toLeftAct).zero =
          (tensAddMon N M₁.inst.toLeftAct).zero := by
        dsimp [G]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      have h2 : F (tensAddMon N M₁.inst.toLeftAct).zero =
          (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct)).zero := by
        dsimp [F]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      change F (G (tensAddMon N M₂.inst.toLeftAct).zero) = _
      rw [h1, h2]
    · intro x y
      have h1 : G (tensAdd N M₂.inst.toLeftAct x y) =
          tensAdd N M₁.inst.toLeftAct (G x) (G y) := by
        dsimp [G]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
      have h2 : F (tensAdd N M₁.inst.toLeftAct (G x) (G y)) =
          (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct)).add (F (G x)) (F (G y)) := by
        dsimp [F]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (G x) (G y)
      rw [h1, h2]
    · rfl
    · intro _ _; rfl
    · intro φ m₂
      have h1 : G (tensAPure φ m₂) = tensAPure φ (e.invFun m₂) := by
        dsimp [G]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ m₂
      have h2 : F (tensAPure φ (e.invFun m₂)) = tensAPure φ (e.toFun (e.invFun m₂)) := by
        dsimp [F]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ (e.invFun m₂)
      rw [h1, h2, e.right_inv]
      rfl
  map_add := fun x y => tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
  map_lsmul := fun a q => by
    let F := tensALiftAdd N M₁.inst.toLeftAct (modAddMon (mkTensLeftModOn B M₂.inst.toLeftAct))
      (fun φ m₁ => tensAPure φ (e.toFun m₁))
      (fun φ₁ φ₂ _ => tensAPure_add_left N M₂.inst.toLeftAct φ₁ φ₂ _)
      (fun φ x y => by
        rw [e.map_add]
        exact tensAPure_add_right N M₂.inst.toLeftAct φ _ _)
      (fun _ => tensAPure_zero_left N M₂.inst.toLeftAct _)
      (fun φ => by
        rw [leftActIso_map_zero e]
        exact tensAPure_zero_right N M₂.inst.toLeftAct φ)
      (fun φ b m₁ => by
        rw [e.map_lsmul]
        exact tensAPure_act_bal N M₂.inst.toLeftAct φ b (e.toFun m₁))
    let M1 := mkTensLeftModOn B M₁.inst.toLeftAct
    let M2 := mkTensLeftModOn B M₂.inst.toLeftAct
    change F (M1.lsmul a q) = M2.lsmul a (F q)
    apply tensA_ext_add N M₁.inst.toLeftAct (modAddMon M2)
      (fun u => F (M1.lsmul a u)) (fun u => M2.lsmul a (F u))
    · change F (M1.lsmul a M1.zero) = (modAddMon M2).zero
      rw [M1.lsmul_zero]
      dsimp [F]
      exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
    · intro x y
      change F (M1.lsmul a (M1.add x y)) = _
      rw [M1.lsmul_add]
      dsimp [F]
      exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ _ _
    · have h1 : F (tensAddMon N M₁.inst.toLeftAct).zero = (modAddMon M2).zero := by
        dsimp [F]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      rw [h1]; exact M2.lsmul_zero a
    · intro x y
      have h1 : F (tensAdd N M₁.inst.toLeftAct x y) = (modAddMon M2).add (F x) (F y) := by
        dsimp [F]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
      rw [h1]; exact M2.lsmul_add a _ _
    · intro φ m₁
      change F (tensAPure (B.lsmul a φ) m₁) = M2.lsmul a (F (tensAPure φ m₁))
      have h1 : F (tensAPure (B.lsmul a φ) m₁) = tensAPure (B.lsmul a φ) (e.toFun m₁) := by
        dsimp [F]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ (B.lsmul a φ) m₁
      have h2 : F (tensAPure φ m₁) = tensAPure φ (e.toFun m₁) := by
        dsimp [F]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ m₁
      rw [h1, h2]
      rfl

def nuAMapIso {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (M₁ M₂ : LeftMod A) (e : LeftActIso M₁.inst.toLeftAct M₂.inst.toLeftAct) :
    LeftActIso (nuAInst A M₁).toLeftAct (nuAInst A M₂).toLeftAct :=
  tensMapIso (daLeftBimodAct A) M₁ M₂ e

def nuADirectSumIso {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (Y P : LeftMod A) :
    LeftActIso (nuAInst A ⟨_, directSumModOn Y P⟩).toLeftAct
      (DirectSumAct (nuAInst A Y).toLeftAct (nuAInst A P).toLeftAct) :=
  let dsN := directSumModOn (⟨_, nuAInst A Y⟩ : LeftMod A) (⟨_, nuAInst A P⟩ : LeftMod A)
  let mapY : TensA (daRightActData A) Y.inst.toLeftAct →
      TensA (daRightActData A) (directSumModOn Y P).toLeftAct :=
    tensALiftAdd (daRightActData A) Y.inst.toLeftAct
      (modAddMon (nuAInst A ⟨_, directSumModOn Y P⟩))
      (fun φ y => tensAPure φ (y, P.inst.zero))
      (fun φ₁ φ₂ _ =>
        tensAPure_add_left (daRightActData A) (directSumModOn Y P).toLeftAct φ₁ φ₂ _)
      (fun φ y₁ y₂ => by
        have h : (Y.inst.add y₁ y₂, P.inst.zero) =
            (directSumModOn Y P).add (y₁, P.inst.zero) (y₂, P.inst.zero) := by
          apply Prod.ext
          · rfl
          · exact (P.inst.zero_add P.inst.zero).symm
        rw [h]
        exact tensAPure_add_right (daRightActData A) (directSumModOn Y P).toLeftAct φ _ _)
      (fun _ => Quot.sound (TensARel.zero_left _))
      (fun φ => Quot.sound (TensARel.zero_right φ))
      (fun φ b y => by
        have h : (Y.inst.lsmul b y, P.inst.zero) =
            (directSumModOn Y P).lsmul b (y, P.inst.zero) := by
          apply Prod.ext
          · rfl
          · exact (P.inst.lsmul_zero b).symm
        rw [h]
        exact tensAPure_act_bal (daRightActData A) (directSumModOn Y P).toLeftAct φ b (y, P.inst.zero))
  let mapP : TensA (daRightActData A) P.inst.toLeftAct →
      TensA (daRightActData A) (directSumModOn Y P).toLeftAct :=
    tensALiftAdd (daRightActData A) P.inst.toLeftAct
      (modAddMon (nuAInst A ⟨_, directSumModOn Y P⟩))
      (fun φ p => tensAPure φ (Y.inst.zero, p))
      (fun φ₁ φ₂ _ =>
        tensAPure_add_left (daRightActData A) (directSumModOn Y P).toLeftAct φ₁ φ₂ _)
      (fun φ p₁ p₂ => by
        have h : (Y.inst.zero, P.inst.add p₁ p₂) =
            (directSumModOn Y P).add (Y.inst.zero, p₁) (Y.inst.zero, p₂) := by
          apply Prod.ext
          · exact (Y.inst.zero_add Y.inst.zero).symm
          · rfl
        rw [h]
        exact tensAPure_add_right (daRightActData A) (directSumModOn Y P).toLeftAct φ _ _)
      (fun _ => Quot.sound (TensARel.zero_left _))
      (fun φ => Quot.sound (TensARel.zero_right φ))
      (fun φ b p => by
        have h : (Y.inst.zero, P.inst.lsmul b p) =
            (directSumModOn Y P).lsmul b (Y.inst.zero, p) := by
          apply Prod.ext
          · exact (Y.inst.lsmul_zero b).symm
          · rfl
        rw [h]
        exact tensAPure_act_bal (daRightActData A) (directSumModOn Y P).toLeftAct φ b (Y.inst.zero, p))
  let toF : TensA (daRightActData A) (directSumModOn Y P).toLeftAct →
      TensA (daRightActData A) Y.inst.toLeftAct × TensA (daRightActData A) P.inst.toLeftAct :=
    tensALiftAdd (daRightActData A) (directSumModOn Y P).toLeftAct (modAddMon dsN)
      (fun φ yp => (tensAPure φ yp.1, tensAPure φ yp.2))
      (fun φ₁ φ₂ _ => by
        apply Prod.ext
        · exact tensAPure_add_left (daRightActData A) Y.inst.toLeftAct φ₁ φ₂ _
        · exact tensAPure_add_left (daRightActData A) P.inst.toLeftAct φ₁ φ₂ _)
      (fun φ _ _ => by
        apply Prod.ext
        · exact tensAPure_add_right (daRightActData A) Y.inst.toLeftAct φ _ _
        · exact tensAPure_add_right (daRightActData A) P.inst.toLeftAct φ _ _)
      (fun _ => by
        apply Prod.ext
        · exact tensAPure_zero_left (daRightActData A) Y.inst.toLeftAct _
        · exact tensAPure_zero_left (daRightActData A) P.inst.toLeftAct _)
      (fun φ => by
        apply Prod.ext
        · exact tensAPure_zero_right (daRightActData A) Y.inst.toLeftAct φ
        · exact tensAPure_zero_right (daRightActData A) P.inst.toLeftAct φ)
      (fun φ b _ => by
        apply Prod.ext
        · exact tensAPure_act_bal (daRightActData A) Y.inst.toLeftAct φ b _
        · exact tensAPure_act_bal (daRightActData A) P.inst.toLeftAct φ b _)
  { toFun := toF
    invFun := fun qp => (nuAInst A ⟨_, directSumModOn Y P⟩).add (mapY qp.1) (mapP qp.2)
    left_inv := fun q => by
      apply tensA_ext_add (daRightActData A) (directSumModOn Y P).toLeftAct
        (modAddMon (nuAInst A ⟨_, directSumModOn Y P⟩))
        (fun u => (nuAInst A ⟨_, directSumModOn Y P⟩).add (mapY (toF u).1) (mapP (toF u).2)) id
      · have hz1 : toF (tensAddMon (daRightActData A) (directSumModOn Y P).toLeftAct).zero =
            ((nuAInst A Y).zero, (nuAInst A P).zero) := by
          dsimp [toF]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
        have hz2 : mapY (nuAInst A Y).zero = (nuAInst A ⟨_, directSumModOn Y P⟩).zero := by
          dsimp [mapY]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
        have hz3 : mapP (nuAInst A P).zero = (nuAInst A ⟨_, directSumModOn Y P⟩).zero := by
          dsimp [mapP]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
        dsimp
        rw [hz1]
        dsimp
        rw [hz2, hz3]
        exact (nuAInst A ⟨_, directSumModOn Y P⟩).zero_add _
      · intro x y
        have h1 : toF (tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct x y) =
            ((nuAInst A Y).add (toF x).1 (toF y).1,
             (nuAInst A P).add (toF x).2 (toF y).2) := by
          dsimp [toF]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
        have h2 : mapY ((nuAInst A Y).add (toF x).1 (toF y).1) =
            (nuAInst A ⟨_, directSumModOn Y P⟩).add (mapY (toF x).1) (mapY (toF y).1) := by
          dsimp [mapY]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (toF x).1 (toF y).1
        have h3 : mapP ((nuAInst A P).add (toF x).2 (toF y).2) =
            (nuAInst A ⟨_, directSumModOn Y P⟩).add (mapP (toF x).2) (mapP (toF y).2) := by
          dsimp [mapP]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (toF x).2 (toF y).2
        dsimp
        rw [h1]
        dsimp
        rw [h2, h3]
        exact addMon_interchange (modAddMon (nuAInst A ⟨_, directSumModOn Y P⟩)) _ _ _ _
      · rfl
      · intro _ _; rfl
      · intro φ yp
        have ht1 : toF (tensAPure φ yp) = (tensAPure φ yp.1, tensAPure φ yp.2) := by
          dsimp [toF]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ yp
        have ht2 : mapY (tensAPure φ yp.1) = tensAPure φ (yp.1, P.inst.zero) := by
          dsimp [mapY]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ yp.1
        have ht3 : mapP (tensAPure φ yp.2) = tensAPure φ (Y.inst.zero, yp.2) := by
          dsimp [mapP]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ yp.2
        dsimp
        rw [ht1]
        dsimp
        rw [ht2, ht3]
        have hsum : (nuAInst A ⟨_, directSumModOn Y P⟩).add
            (tensAPure φ (yp.1, P.inst.zero)) (tensAPure φ (Y.inst.zero, yp.2)) =
            tensAPure φ ((directSumModOn Y P).add (yp.1, P.inst.zero) (Y.inst.zero, yp.2)) :=
          (tensAPure_add_right (daRightActData A) (directSumModOn Y P).toLeftAct φ
            (yp.1, P.inst.zero) (Y.inst.zero, yp.2)).symm
        rw [hsum]
        have hyp : (directSumModOn Y P).add (yp.1, P.inst.zero) (Y.inst.zero, yp.2) = yp := by
          apply Prod.ext
          · exact leftMod_add_zero Y.inst yp.1
          · exact P.inst.zero_add yp.2
        rw [hyp]
    right_inv := fun qp => by
      rcases qp with ⟨q, p⟩
      change toF (tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapY q) (mapP p)) = (q, p)
      have hadd : toF (tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapY q) (mapP p)) =
          (modAddMon dsN).add (toF (mapY q)) (toF (mapP p)) := by
        dsimp [toF]
        exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (mapY q) (mapP p)
      rw [hadd]
      have hq : toF (mapY q) = (q, (nuAInst A P).zero) := by
        apply tensA_ext_add (daRightActData A) Y.inst.toLeftAct (modAddMon dsN)
          (fun u => toF (mapY u)) (fun u => (u, (nuAInst A P).zero))
        · have hz1 : mapY (tensAddMon (daRightActData A) Y.inst.toLeftAct).zero =
              (nuAInst A ⟨_, directSumModOn Y P⟩).zero := by
            dsimp [mapY]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
          have hz2 : toF (nuAInst A ⟨_, directSumModOn Y P⟩).zero =
              ((nuAInst A Y).zero, (nuAInst A P).zero) := by
            dsimp [toF]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
          dsimp
          rw [hz1, hz2]
          rfl
        · intro x y
          have ha1 : mapY (tensAdd (daRightActData A) Y.inst.toLeftAct x y) =
              tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapY x) (mapY y) := by
            dsimp [mapY]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
          have ha2 : toF (tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapY x) (mapY y)) =
              (modAddMon dsN).add (toF (mapY x)) (toF (mapY y)) := by
            dsimp [toF]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (mapY x) (mapY y)
          dsimp
          rw [ha1, ha2]
        · rfl
        · intro x y
          apply Prod.ext
          · rfl
          · exact ((nuAInst A P).zero_add (nuAInst A P).zero).symm
        · intro φ y
          have hy1 : mapY (tensAPure φ y) = tensAPure φ (y, P.inst.zero) := by
            dsimp [mapY]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ y
          have hy2 : toF (tensAPure φ (y, P.inst.zero)) =
              (tensAPure φ y, tensAPure φ P.inst.zero) := by
            dsimp [toF]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ (y, P.inst.zero)
          rw [hy1, hy2]
          apply Prod.ext
          · rfl
          · exact tensAPure_zero_right (daRightActData A) P.inst.toLeftAct φ
      have hp : toF (mapP p) = ((nuAInst A Y).zero, p) := by
        apply tensA_ext_add (daRightActData A) P.inst.toLeftAct (modAddMon dsN)
          (fun v => toF (mapP v)) (fun v => ((nuAInst A Y).zero, v))
        · have hz1 : mapP (tensAddMon (daRightActData A) P.inst.toLeftAct).zero =
              (nuAInst A ⟨_, directSumModOn Y P⟩).zero := by
            dsimp [mapP]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
          have hz2 : toF (nuAInst A ⟨_, directSumModOn Y P⟩).zero =
              ((nuAInst A Y).zero, (nuAInst A P).zero) := by
            dsimp [toF]; exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
          dsimp
          rw [hz1, hz2]
          rfl
        · intro x y
          have ha1 : mapP (tensAdd (daRightActData A) P.inst.toLeftAct x y) =
              tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapP x) (mapP y) := by
            dsimp [mapP]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
          have ha2 : toF (tensAdd (daRightActData A) (directSumModOn Y P).toLeftAct (mapP x) (mapP y)) =
              (modAddMon dsN).add (toF (mapP x)) (toF (mapP y)) := by
            dsimp [toF]; exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ (mapP x) (mapP y)
          dsimp
          rw [ha1, ha2]
        · rfl
        · intro x y
          apply Prod.ext
          · exact ((nuAInst A Y).zero_add (nuAInst A Y).zero).symm
          · rfl
        · intro φ z
          have hp1 : mapP (tensAPure φ z) = tensAPure φ (Y.inst.zero, z) := by
            dsimp [mapP]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ z
          have hp2 : toF (tensAPure φ (Y.inst.zero, z)) =
              (tensAPure φ Y.inst.zero, tensAPure φ z) := by
            dsimp [toF]; exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ (Y.inst.zero, z)
          rw [hp1, hp2]
          apply Prod.ext
          · exact tensAPure_zero_right (daRightActData A) Y.inst.toLeftAct φ
          · rfl
      rw [hq, hp]
      apply Prod.ext
      · exact leftMod_add_zero (nuAInst A Y) q
      · exact (nuAInst A P).zero_add p
    map_add := fun x y => tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
    map_lsmul := fun a q => by
      change toF ((nuAInst A ⟨_, directSumModOn Y P⟩).lsmul a q) = dsN.lsmul a (toF q)
      apply tensA_ext_add (daRightActData A) (directSumModOn Y P).toLeftAct (modAddMon dsN)
        (fun u => toF ((nuAInst A ⟨_, directSumModOn Y P⟩).lsmul a u))
        (fun u => dsN.lsmul a (toF u))
      · change toF ((nuAInst A ⟨_, directSumModOn Y P⟩).lsmul a
            (nuAInst A ⟨_, directSumModOn Y P⟩).zero) = (modAddMon dsN).zero
        rw [(nuAInst A ⟨_, directSumModOn Y P⟩).lsmul_zero]
        exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      · intro x y
        change toF ((nuAInst A ⟨_, directSumModOn Y P⟩).lsmul a
            ((nuAInst A ⟨_, directSumModOn Y P⟩).add x y)) = _
        rw [(nuAInst A ⟨_, directSumModOn Y P⟩).lsmul_add]
        exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ _ _
      · dsimp [toF]; rw [tensALiftAdd_zero]; exact dsN.lsmul_zero a
      · intro x y; dsimp [toF]; rw [tensALiftAdd_add]; exact dsN.lsmul_add a _ _
      · intro φ yp
        dsimp [toF]
        rw [tensALiftAdd_pure]
        change toF (tensAPure (daLeftAct A a φ) yp) = _
        dsimp [toF]
        rw [tensALiftAdd_pure]
        rfl }

end IsoTools

section MainIso

lemma tensAPure_vecFinSum_left {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (M : LeftMod A) :
    ∀ {m : Nat} (f : Fin m → Fin d → R.Carrier) (x : M.Carrier),
      tensAPure (N := daRightActData A) (M := M.inst.toLeftAct) (vecFinSum R f) x =
        monFinSum (modAddMon (nuAInst A M)) (fun k => tensAPure (f k) x)
  | 0, _, x => Quot.sound (TensARel.zero_left x)
  | m + 1, f, x => by
    have hsplit : vecFinSum R f = vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ)) := by
      funext j; rfl
    rw [hsplit]
    have hadd : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
        (vecAdd R (f ⟨0, Nat.zero_lt_succ m⟩) (vecFinSum R (fun i => f i.succ))) x =
        (nuAInst A M).add (tensAPure (f ⟨0, Nat.zero_lt_succ m⟩) x)
          (tensAPure (vecFinSum R (fun i => f i.succ)) x) :=
      tensAPure_add_left (daRightActData A) M.inst.toLeftAct _ _ x
    rw [hadd, tensAPure_vecFinSum_left M (fun i => f i.succ) x]
    rfl

lemma nuAePure_matFinSum_left {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} (X : Bimod A) :
    ∀ {m : Nat} (F : Fin m → Fin d → Fin d → R.Carrier) (x : X.Carrier),
      nuAePure (A := A) (X := X) (matFinSum R F) x =
        monFinSum (nuAeAddMon X) (fun k => nuAePure (F k) x)
  | 0, _, x => Quot.sound (NuAeRel.zero_left x)
  | m + 1, F, x => by
    have hsplit : matFinSum R F = matAdd R (F ⟨0, Nat.zero_lt_succ m⟩) (matFinSum R (fun i => F i.succ)) := by
      funext i j; rfl
    rw [hsplit]
    have hadd : nuAePure (A := A) (X := X)
        (matAdd R (F ⟨0, Nat.zero_lt_succ m⟩) (matFinSum R (fun i => F i.succ))) x =
        nuAeAdd X (nuAePure (F ⟨0, Nat.zero_lt_succ m⟩) x)
          (nuAePure (matFinSum R (fun i => F i.succ)) x) :=
      nuAePure_add_left X _ _ x
    rw [hadd, nuAePure_matFinSum_left X (fun i => F i.succ) x]
    rfl

lemma tensAPure_monFinSum_right {R : CommRingData} {d : Nat} {A : FinFreeAlg R d} {α β : Type}
    (N : RightAct R d α) (M : LeftModOn A β) (n : α) :
    ∀ {m : Nat} (f : Fin m → β),
      tensAPure (N := N) (M := M.toLeftAct) n (monFinSum (modAddMon M) f) =
        monFinSum (tensAddMon N M.toLeftAct) (fun k => tensAPure n (f k))
  | 0, _ => Quot.sound (TensARel.zero_right n)
  | m + 1, f => by
    simp only [monFinSum]
    change tensAPure (N := N) (M := M.toLeftAct) n
        (M.toLeftAct.add (f ⟨0, Nat.zero_lt_succ m⟩) (monFinSum (modAddMon M) (fun i => f i.succ))) = _
    have hadd : tensAPure (N := N) (M := M.toLeftAct) n
        (M.toLeftAct.add (f ⟨0, Nat.zero_lt_succ m⟩) (monFinSum (modAddMon M) (fun i => f i.succ))) =
        tensAdd N M.toLeftAct (tensAPure n (f ⟨0, Nat.zero_lt_succ m⟩))
          (tensAPure n (monFinSum (modAddMon M) (fun i => f i.succ))) :=
      tensAPure_add_right N M.toLeftAct n _ _
    rw [hadd, tensAPure_monFinSum_right N M n (fun i => f i.succ)]
    rfl

lemma tensAPure_monFinSum_left_nuAe {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    ∀ {m : Nat} (f : Fin m → NuAe A X) (x : M.Carrier),
      tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
        (monFinSum (nuAeAddMon X) f) x =
        monFinSum (modAddMon (nuAeTensInst X M)) (fun k => tensAPure (f k) x)
  | 0, _, x => Quot.sound (TensARel.zero_left x)
  | m + 1, f, x => by
    simp only [monFinSum]
    change tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
        ((nuAeRightInst X).toRightAct.add (f ⟨0, Nat.zero_lt_succ m⟩)
          (monFinSum (nuAeAddMon X) (fun i => f i.succ))) x = _
    have hadd : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
        ((nuAeRightInst X).toRightAct.add (f ⟨0, Nat.zero_lt_succ m⟩)
          (monFinSum (nuAeAddMon X) (fun i => f i.succ))) x =
        (nuAeTensInst X M).add (tensAPure (f ⟨0, Nat.zero_lt_succ m⟩) x)
          (tensAPure (monFinSum (nuAeAddMon X) (fun i => f i.succ)) x) :=
      tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct _ _ x
    rw [hadd, tensAPure_monFinSum_left_nuAe X M (fun i => f i.succ) x]
    rfl

lemma t2_smul_transport {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (r : R.Carrier)
    (φ ψ : Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) :
    tensAPure (N := daRightActData A)
      (M := (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct)
      (vecSmul R r φ) (tensAPure x (tensAPure ψ m)) =
    tensAPure (N := daRightActData A)
      (M := (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct)
      φ (tensAPure x (tensAPure (vecSmul R r ψ) m)) := by
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  calc
    tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
        (vecSmul R r φ) (tensAPure x (tensAPure ψ m))
      = tensAPure (daRightAct A φ (vecSmul R r A.one)) (tensAPure x (tensAPure ψ m)) := by
          rw [daRightAct_smul_one]
    _ = tensAPure φ (Mmid.lsmul (vecSmul R r A.one) (tensAPure x (tensAPure ψ m))) :=
          Quot.sound (TensARel.act_bal φ (vecSmul R r A.one) (tensAPure x (tensAPure ψ m)))
    _ = tensAPure φ (tensAPure (X.lsmul (vecSmul R r A.one) x) (tensAPure ψ m)) := rfl
    _ = tensAPure φ (tensAPure (X.rsmul x (vecSmul R r A.one)) (tensAPure ψ m)) := by
          rw [X.r_central]
    _ = tensAPure φ (tensAPure x (Minn.lsmul (vecSmul R r A.one) (tensAPure ψ m))) := by
          apply congrArg (tensAPure φ)
          exact Quot.sound (TensARel.act_bal x (vecSmul R r A.one) (tensAPure ψ m))
    _ = tensAPure φ (tensAPure x (tensAPure (daLeftAct A (vecSmul R r A.one) ψ) m)) := rfl
    _ = tensAPure φ (tensAPure x (tensAPure (vecSmul R r ψ) m)) := by
          rw [daLeftAct_smul_one]

def nuAeTensToF0 {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (m : M.Carrier)
    (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    TensA (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct :=
  monFinSum (modAddMon (nuAInst A ⟨_, bimodTensInst X ⟨_, nuAInst A M⟩⟩))
    (fun k => tensAPure (stdBasis R d k) (tensAPure x (tensAPure (fun j => Λ k j) m)))

set_option maxHeartbeats 400000 in
def nuAeTensToFNuAe {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (m : M.Carrier) :
    NuAe A X → TensA (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct :=
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let Z2 := modAddMon (nuAInst A ⟨_, Mmid⟩)
  nuAeLiftAdd X Z2 (nuAeTensToF0 X M m)
    (fun Λ₁ Λ₂ x => by
      dsimp [nuAeTensToF0]
      rw [← monFinSum_add]
      apply monFinSum_congr; intro k
      have hadd : (fun j => matAdd R Λ₁ Λ₂ k j) =
          vecAdd R (fun j => Λ₁ k j) (fun j => Λ₂ k j) := rfl
      rw [hadd]
      have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
          (vecAdd R (fun j => Λ₁ k j) (fun j => Λ₂ k j)) m =
          Minn.add (tensAPure (fun j => Λ₁ k j) m) (tensAPure (fun j => Λ₂ k j) m) :=
        tensAPure_add_left (daRightActData A) M.inst.toLeftAct _ _ m
      rw [h1]
      have h2 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) x
          (Minn.add (tensAPure (fun j => Λ₁ k j) m) (tensAPure (fun j => Λ₂ k j) m)) =
          Mmid.add (tensAPure x (tensAPure (fun j => Λ₁ k j) m))
            (tensAPure x (tensAPure (fun j => Λ₂ k j) m)) :=
        tensAPure_add_right X.toRightAct Minn.toLeftAct x _ _
      rw [h2]
      exact tensAPure_add_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k) _ _)
    (fun Λ x₁ x₂ => by
      dsimp [nuAeTensToF0]
      rw [← monFinSum_add]
      apply monFinSum_congr; intro k
      have h1 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) (X.add x₁ x₂)
          (tensAPure (fun j => Λ k j) m) =
          Mmid.add (tensAPure x₁ (tensAPure (fun j => Λ k j) m))
            (tensAPure x₂ (tensAPure (fun j => Λ k j) m)) :=
        tensAPure_add_left X.toRightAct Minn.toLeftAct x₁ x₂ _
      rw [h1]
      exact tensAPure_add_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k) _ _)
    (fun x => by
      dsimp [nuAeTensToF0]
      refine Eq.trans ?_ (monFinSum_zero Z2 d)
      apply monFinSum_congr; intro k
      have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
          (fun _ => R.zero) m = Minn.zero :=
        tensAPure_zero_left (daRightActData A) M.inst.toLeftAct m
      rw [h1]
      have h2 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) x Minn.zero = Mmid.zero :=
        tensAPure_zero_right X.toRightAct Minn.toLeftAct x
      rw [h2]
      exact tensAPure_zero_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k))
    (fun Λ => by
      dsimp [nuAeTensToF0]
      refine Eq.trans ?_ (monFinSum_zero Z2 d)
      apply monFinSum_congr; intro k
      have h1 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) X.zero
          (tensAPure (fun j => Λ k j) m) = Mmid.zero :=
        tensAPure_zero_left X.toRightAct Minn.toLeftAct _
      rw [h1]
      exact tensAPure_zero_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k))
    (fun Λ a b x => by
      dsimp [nuAeTensToF0]
      let c (p k : Fin d) : R.Carrier := daRightAct A (stdBasis R d p) a k
      have hdecomp : ∀ k, (fun j => daeRightAct A Λ a b k j) =
          vecFinSum R (fun p => vecSmul R (c p k) (daLeftAct A b (fun q => Λ p q))) := by
        intro k
        funext j
        dsimp [daeRightAct, matPair, vecFinSum, vecSmul, daLeftAct, vecPair]
        apply rFinSum_congr; intro p
        rw [rFinSum_mul_left]
        apply rFinSum_congr; intro q
        have hcpk : c p k = (A.mul a (stdBasis R d k)) p := by
          dsimp [c, daRightAct]
          exact vecPair_stdBasis_left R p _
        rw [hcpk]
        rw [← R.mul_assoc (Λ p q), R.mul_comm (Λ p q) ((A.mul a (stdBasis R d k)) p),
            R.mul_assoc ((A.mul a (stdBasis R d k)) p) (Λ p q)]
      have hstep1 : monFinSum Z2 (fun k => tensAPure (stdBasis R d k)
          (tensAPure x (tensAPure (fun j => daeRightAct A Λ a b k j) m))) =
          monFinSum Z2 (fun k => monFinSum Z2 (fun p =>
            tensAPure (stdBasis R d k) (tensAPure x
              (tensAPure (vecSmul R (c p k) (daLeftAct A b (fun q => Λ p q))) m)))) := by
        apply monFinSum_congr; intro k
        rw [hdecomp k, tensAPure_vecFinSum_left M]
        rw [tensAPure_monFinSum_right X.toRightAct Minn x]
        exact tensAPure_monFinSum_right (daRightActData A) Mmid (stdBasis R d k) _
      rw [hstep1, monFinSum_comm Z2]
      have hstep2 : monFinSum Z2 (fun p => monFinSum Z2 (fun k =>
          tensAPure (stdBasis R d k) (tensAPure x
            (tensAPure (vecSmul R (c p k) (daLeftAct A b (fun q => Λ p q))) m)))) =
          monFinSum Z2 (fun p => monFinSum Z2 (fun k =>
            tensAPure (vecSmul R (c p k) (stdBasis R d k))
              (tensAPure x (tensAPure (daLeftAct A b (fun q => Λ p q)) m)))) := by
        apply monFinSum_congr; intro p
        apply monFinSum_congr; intro k
        exact (t2_smul_transport X M (c p k) (stdBasis R d k)
          (daLeftAct A b (fun q => Λ p q)) x m).symm
      rw [hstep2]
      apply monFinSum_congr; intro p
      have hcollapse : monFinSum Z2 (fun k =>
          tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
            (vecSmul R (c p k) (stdBasis R d k))
            (tensAPure x (tensAPure (daLeftAct A b (fun q => Λ p q)) m))) =
          tensAPure (daRightAct A (stdBasis R d p) a)
            (tensAPure x (tensAPure (daLeftAct A b (fun q => Λ p q)) m)) := by
        rw [← tensAPure_vecFinSum_left ⟨_, Mmid⟩]
        have hcvec : vecFinSum R (fun k => vecSmul R (c p k) (stdBasis R d k)) =
            daRightAct A (stdBasis R d p) a :=
          vecFinSum_stdBasis_smul R (daRightAct A (stdBasis R d p) a)
        rw [hcvec]
      rw [hcollapse]
      have hbal1 : tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
          (daRightAct A (stdBasis R d p) a)
          (tensAPure x (tensAPure (daLeftAct A b (fun q => Λ p q)) m)) =
          tensAPure (stdBasis R d p)
            (tensAPure (X.lsmul a x) (tensAPure (daLeftAct A b (fun q => Λ p q)) m)) :=
        tensAPure_act_bal (daRightActData A) Mmid.toLeftAct (stdBasis R d p) a _
      rw [hbal1]
      apply congrArg (tensAPure (stdBasis R d p))
      have hbal2 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct)
          (X.lsmul a x) (tensAPure (daLeftAct A b (fun q => Λ p q)) m) =
          tensAPure (X.rsmul (X.lsmul a x) b) (tensAPure (fun q => Λ p q) m) :=
        (tensAPure_act_bal X.toRightAct Minn.toLeftAct (X.lsmul a x) b
          (tensAPure (fun q => Λ p q) m)).symm
      rw [hbal2, X.lr_assoc])

lemma nuAeTensToFNuAe_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (m : M.Carrier) :
    nuAeTensToFNuAe X M m (nuAeAddMon X).zero =
      (tensAddMon (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct).zero := by
  dsimp [nuAeTensToFNuAe]
  exact nuAeLiftAdd_zero _ _ _ _ _ _ _ _

lemma nuAeTensToFNuAe_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (m : M.Carrier) (u v : NuAe A X) :
    nuAeTensToFNuAe X M m (nuAeAdd X u v) =
      tensAdd (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct
        (nuAeTensToFNuAe X M m u) (nuAeTensToFNuAe X M m v) := by
  dsimp [nuAeTensToFNuAe]
  exact nuAeLiftAdd_add _ _ _ _ _ _ _ _ u v

lemma nuAeTensToFNuAe_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (m : M.Carrier)
    (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nuAeTensToFNuAe X M m (nuAePure Λ x) = nuAeTensToF0 X M m Λ x := by
  dsimp [nuAeTensToFNuAe]
  exact nuAeLiftAdd_pure _ _ _ _ _ _ _ _ Λ x

def nuAeTensToF {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct →
      TensA (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct :=
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let Z2 := modAddMon (nuAInst A ⟨_, Mmid⟩)
  tensALiftAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct Z2
    (fun q m => nuAeTensToFNuAe X M m q)
    (fun q₁ q₂ m => nuAeTensToFNuAe_add X M m q₁ q₂)
    (fun q m₁ m₂ => by
      apply nuAe_ext_add X Z2
        (fun u => nuAeTensToFNuAe X M (M.inst.add m₁ m₂) u)
        (fun u => Z2.add (nuAeTensToFNuAe X M m₁ u) (nuAeTensToFNuAe X M m₂ u))
      · exact nuAeTensToFNuAe_zero X M (M.inst.add m₁ m₂)
      · intro x y; exact nuAeTensToFNuAe_add X M (M.inst.add m₁ m₂) x y
      · rw [nuAeTensToFNuAe_zero, nuAeTensToFNuAe_zero]
        exact Z2.zero_add _
      · intro x y
        rw [nuAeTensToFNuAe_add, nuAeTensToFNuAe_add]
        exact addMon_interchange Z2 _ _ _ _
      · intro Λ x
        rw [nuAeTensToFNuAe_pure, nuAeTensToFNuAe_pure, nuAeTensToFNuAe_pure]
        dsimp [nuAeTensToF0]
        rw [← monFinSum_add]
        apply monFinSum_congr; intro k
        have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
            (fun j => Λ k j) (M.inst.add m₁ m₂) =
            Minn.add (tensAPure (fun j => Λ k j) m₁) (tensAPure (fun j => Λ k j) m₂) :=
          tensAPure_add_right (daRightActData A) M.inst.toLeftAct _ m₁ m₂
        rw [h1]
        have h2 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) x
            (Minn.add (tensAPure (fun j => Λ k j) m₁) (tensAPure (fun j => Λ k j) m₂)) =
            Mmid.add (tensAPure x (tensAPure (fun j => Λ k j) m₁))
              (tensAPure x (tensAPure (fun j => Λ k j) m₂)) :=
          tensAPure_add_right X.toRightAct Minn.toLeftAct x _ _
        rw [h2]
        exact tensAPure_add_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k) _ _)
    (fun m => nuAeTensToFNuAe_zero X M m)
    (fun q => by
      apply nuAe_ext_add X Z2
      · exact nuAeTensToFNuAe_zero X M M.inst.zero
      · intro x y; exact nuAeTensToFNuAe_add X M M.inst.zero x y
      · rfl
      · intro _ _; exact (Z2.zero_add Z2.zero).symm
      · intro Λ x
        rw [nuAeTensToFNuAe_pure]
        dsimp [nuAeTensToF0]
        refine Eq.trans ?_ (monFinSum_zero Z2 d)
        apply monFinSum_congr; intro k
        have h1 : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
            (fun j => Λ k j) M.inst.zero = Minn.zero :=
          tensAPure_zero_right (daRightActData A) M.inst.toLeftAct _
        rw [h1]
        have h2 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct) x Minn.zero = Mmid.zero :=
          tensAPure_zero_right X.toRightAct Minn.toLeftAct x
        rw [h2]
        exact tensAPure_zero_right (daRightActData A) Mmid.toLeftAct (stdBasis R d k))
    (fun q b m => by
      apply nuAe_ext_add X Z2
        (fun u => nuAeTensToFNuAe X M m ((nuAeRightInst X).rsmul u b))
        (fun u => nuAeTensToFNuAe X M (M.inst.lsmul b m) u)
      · change nuAeTensToFNuAe X M m ((nuAeRightInst X).rsmul (nuAeRightInst X).zero b) = Z2.zero
        rw [(nuAeRightInst X).rsmul_zero]
        exact nuAeTensToFNuAe_zero X M m
      · intro x y
        change nuAeTensToFNuAe X M m ((nuAeRightInst X).rsmul ((nuAeRightInst X).add x y) b) = _
        rw [(nuAeRightInst X).rsmul_add]
        exact nuAeTensToFNuAe_add X M m _ _
      · exact nuAeTensToFNuAe_zero X M (M.inst.lsmul b m)
      · intro x y; exact nuAeTensToFNuAe_add X M (M.inst.lsmul b m) x y
      · intro Λ x
        change nuAeTensToFNuAe X M m (nuAePure (daeLeftAct A A.one b Λ) x) =
          nuAeTensToFNuAe X M (M.inst.lsmul b m) (nuAePure Λ x)
        rw [nuAeTensToFNuAe_pure, nuAeTensToFNuAe_pure]
        dsimp [nuAeTensToF0]
        apply monFinSum_congr; intro k
        have hj : (fun j => daeLeftAct A A.one b Λ k j) = daRightAct A (fun q => Λ k q) b := by
          funext j
          dsimp [daeLeftAct, daRightAct]
          rw [A.mul_one, matPair_stdBasis_left]
        rw [hj]
        have hbal : tensAPure (N := daRightActData A) (M := M.inst.toLeftAct)
            (daRightAct A (fun q => Λ k q) b) m =
            tensAPure (fun q => Λ k q) (M.inst.lsmul b m) :=
          Quot.sound (TensARel.act_bal (fun q => Λ k q) b m)
        rw [hbal])

lemma nuAeTensToF_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    nuAeTensToF X M (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero =
      (tensAddMon (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct).zero := by
  dsimp [nuAeTensToF]
  exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _

lemma nuAeTensToF_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A)
    (x y : TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct) :
    nuAeTensToF X M (tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct x y) =
      tensAdd (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct
        (nuAeTensToF X M x) (nuAeTensToF X M y) := by
  dsimp [nuAeTensToF]
  exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y

lemma nuAeTensToF_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (q : NuAe A X) (m : M.Carrier) :
    nuAeTensToF X M (tensAPure q m) = nuAeTensToFNuAe X M m q := by
  dsimp [nuAeTensToF]
  exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ q m

def nuAeTensInvF1 {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier) :
    TensA (daRightActData A) M.inst.toLeftAct →
      TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct :=
  let Z1 := modAddMon (nuAeTensInst X M)
  tensALiftAdd (daRightActData A) M.inst.toLeftAct Z1
    (fun ψ m => tensAPure (nuAePure (outerMat R φ ψ) x) m)
    (fun ψ₁ ψ₂ m => by
      dsimp [daRightActData]
      rw [outer_add_right, nuAePure_add_left]
      exact tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct
        (nuAePure (outerMat R φ ψ₁) x) (nuAePure (outerMat R φ ψ₂) x) m)
    (fun ψ m₁ m₂ => by
      exact tensAPure_add_right (nuAeRightInst X).toRightAct M.inst.toLeftAct _ m₁ m₂)
    (fun m => by
      dsimp [daRightActData]
      rw [outer_zero_right]
      have h1 : nuAePure (A := A) (X := X) (fun _ _ => R.zero) x = (nuAeAddMon X).zero :=
        Quot.sound (NuAeRel.zero_left x)
      rw [h1]
      exact tensAPure_zero_left (nuAeRightInst X).toRightAct M.inst.toLeftAct m)
    (fun ψ => by
      exact tensAPure_zero_right (nuAeRightInst X).toRightAct M.inst.toLeftAct _)
    (fun ψ b m => by
      dsimp [daRightActData]
      rw [← daeLeftAct_one_outer A b φ ψ]
      exact Quot.sound (TensARel.act_bal (nuAePure (outerMat R φ ψ) x) b m))

lemma nuAeTensInvF1_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier) :
    nuAeTensInvF1 X M φ x (tensAddMon (daRightActData A) M.inst.toLeftAct).zero =
      (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero := by
  dsimp [nuAeTensInvF1]
  exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _

lemma nuAeTensInvF1_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier)
    (u v : TensA (daRightActData A) M.inst.toLeftAct) :
    nuAeTensInvF1 X M φ x (tensAdd (daRightActData A) M.inst.toLeftAct u v) =
      tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct
        (nuAeTensInvF1 X M φ x u) (nuAeTensInvF1 X M φ x v) := by
  dsimp [nuAeTensInvF1]
  exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ u v

lemma nuAeTensInvF1_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) (x : X.Carrier)
    (ψ : Fin d → R.Carrier) (m : M.Carrier) :
    nuAeTensInvF1 X M φ x (tensAPure ψ m) =
      tensAPure (nuAePure (outerMat R φ ψ) x) m := by
  dsimp [nuAeTensInvF1]
  exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ ψ m

def nuAeTensInvF2 {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) :
    TensA X.toRightAct (nuAInst A M).toLeftAct →
      TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct :=
  let Minn := nuAInst A M
  let Z1 := modAddMon (nuAeTensInst X M)
  tensALiftAdd X.toRightAct Minn.toLeftAct Z1 (fun x z => nuAeTensInvF1 X M φ x z)
    (fun x₁ x₂ z => by
      apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
        (fun w => nuAeTensInvF1 X M φ (X.add x₁ x₂) w)
        (fun w => Z1.add (nuAeTensInvF1 X M φ x₁ w) (nuAeTensInvF1 X M φ x₂ w))
      · exact nuAeTensInvF1_zero X M φ (X.add x₁ x₂)
      · intro u v; exact nuAeTensInvF1_add X M φ (X.add x₁ x₂) u v
      · rw [nuAeTensInvF1_zero, nuAeTensInvF1_zero]
        exact Z1.zero_add _
      · intro u v
        rw [nuAeTensInvF1_add, nuAeTensInvF1_add]
        exact addMon_interchange Z1 _ _ _ _
      · intro ψ m
        rw [nuAeTensInvF1_pure, nuAeTensInvF1_pure, nuAeTensInvF1_pure, nuAePure_add_right]
        exact tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct
          (nuAePure (outerMat R φ ψ) x₁) (nuAePure (outerMat R φ ψ) x₂) m)
    (fun x z₁ z₂ => nuAeTensInvF1_add X M φ x z₁ z₂)
    (fun z => by
      apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
        (fun w => nuAeTensInvF1 X M φ X.zero w) (fun _ => Z1.zero)
      · exact nuAeTensInvF1_zero X M φ X.zero
      · intro u v; exact nuAeTensInvF1_add X M φ X.zero u v
      · rfl
      · intro _ _; exact (Z1.zero_add Z1.zero).symm
      · intro ψ m
        rw [nuAeTensInvF1_pure]
        have h1 : nuAePure (A := A) (X := X) (outerMat R φ ψ) X.zero = (nuAeAddMon X).zero :=
          Quot.sound (NuAeRel.zero_right _)
        rw [h1]
        exact Quot.sound (TensARel.zero_left m))
    (fun x => nuAeTensInvF1_zero X M φ x)
    (fun x b z => by
      apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
        (fun u => nuAeTensInvF1 X M φ (X.rsmul x b) u)
        (fun u => nuAeTensInvF1 X M φ x (Minn.lsmul b u))
      · exact nuAeTensInvF1_zero X M φ (X.rsmul x b)
      · intro u v; exact nuAeTensInvF1_add X M φ (X.rsmul x b) u v
      · change nuAeTensInvF1 X M φ x (Minn.lsmul b Minn.zero) = Z1.zero
        rw [Minn.lsmul_zero]
        exact nuAeTensInvF1_zero X M φ x
      · intro u v
        change nuAeTensInvF1 X M φ x (Minn.lsmul b (Minn.add u v)) = _
        rw [Minn.lsmul_add]
        exact nuAeTensInvF1_add X M φ x _ _
      · intro ψ m
        rw [nuAeTensInvF1_pure]
        change _ = nuAeTensInvF1 X M φ x (tensAPure (daLeftAct A b ψ) m)
        rw [nuAeTensInvF1_pure, ← daeRightAct_one_outer A b φ ψ]
        apply congrArg (fun q => tensAPure (N := (nuAeRightInst X).toRightAct)
          (M := M.inst.toLeftAct) q m)
        have hbal : nuAePure (A := A) (X := X) (daeRightAct A (outerMat R φ ψ) A.one b) x =
            nuAePure (outerMat R φ ψ) (X.lsmul A.one (X.rsmul x b)) :=
          Quot.sound (NuAeRel.act_bal (outerMat R φ ψ) A.one b x)
        rw [hbal, X.one_lsmul])

lemma nuAeTensInvF2_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier) :
    nuAeTensInvF2 X M φ (tensAddMon X.toRightAct (nuAInst A M).toLeftAct).zero =
      (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero := by
  dsimp [nuAeTensInvF2]
  exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _

lemma nuAeTensInvF2_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier)
    (u v : TensA X.toRightAct (nuAInst A M).toLeftAct) :
    nuAeTensInvF2 X M φ (tensAdd X.toRightAct (nuAInst A M).toLeftAct u v) =
      tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct
        (nuAeTensInvF2 X M φ u) (nuAeTensInvF2 X M φ v) := by
  dsimp [nuAeTensInvF2]
  exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ u v

lemma nuAeTensInvF2_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier)
    (x : X.Carrier) (z : TensA (daRightActData A) M.inst.toLeftAct) :
    nuAeTensInvF2 X M φ (tensAPure x z) = nuAeTensInvF1 X M φ x z := by
  dsimp [nuAeTensInvF2]
  exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ x z

def nuAeTensInvF {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    TensA (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct →
      TensA (nuAeRightInst X).toRightAct M.inst.toLeftAct :=
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let Z1 := modAddMon (nuAeTensInst X M)
  tensALiftAdd (daRightActData A) Mmid.toLeftAct Z1 (fun φ y => nuAeTensInvF2 X M φ y)
    (fun φ₁ φ₂ y => by
      apply tensA_ext_add X.toRightAct Minn.toLeftAct Z1
        (fun u => nuAeTensInvF2 X M (vecAdd R φ₁ φ₂) u)
        (fun u => Z1.add (nuAeTensInvF2 X M φ₁ u) (nuAeTensInvF2 X M φ₂ u))
      · exact nuAeTensInvF2_zero X M (vecAdd R φ₁ φ₂)
      · intro u v; exact nuAeTensInvF2_add X M (vecAdd R φ₁ φ₂) u v
      · rw [nuAeTensInvF2_zero, nuAeTensInvF2_zero]
        exact Z1.zero_add _
      · intro u v
        rw [nuAeTensInvF2_add, nuAeTensInvF2_add]
        exact addMon_interchange Z1 _ _ _ _
      · intro x z
        rw [nuAeTensInvF2_pure, nuAeTensInvF2_pure, nuAeTensInvF2_pure]
        apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
          (fun w => nuAeTensInvF1 X M (vecAdd R φ₁ φ₂) x w)
          (fun w => Z1.add (nuAeTensInvF1 X M φ₁ x w) (nuAeTensInvF1 X M φ₂ x w))
        · exact nuAeTensInvF1_zero X M (vecAdd R φ₁ φ₂) x
        · intro u v; exact nuAeTensInvF1_add X M (vecAdd R φ₁ φ₂) x u v
        · rw [nuAeTensInvF1_zero, nuAeTensInvF1_zero]
          exact Z1.zero_add _
        · intro u v
          rw [nuAeTensInvF1_add, nuAeTensInvF1_add]
          exact addMon_interchange Z1 _ _ _ _
        · intro ψ m
          rw [nuAeTensInvF1_pure, nuAeTensInvF1_pure, nuAeTensInvF1_pure,
              outer_add_left, nuAePure_add_left]
          exact tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct
            (nuAePure (outerMat R φ₁ ψ) x) (nuAePure (outerMat R φ₂ ψ) x) m)
    (fun φ y₁ y₂ => nuAeTensInvF2_add X M φ y₁ y₂)
    (fun y => by
      apply tensA_ext_add X.toRightAct Minn.toLeftAct Z1
        (fun u => nuAeTensInvF2 X M (fun _ => R.zero) u) (fun _ => Z1.zero)
      · exact nuAeTensInvF2_zero X M _
      · intro u v; exact nuAeTensInvF2_add X M _ u v
      · rfl
      · intro _ _; exact (Z1.zero_add Z1.zero).symm
      · intro x z
        rw [nuAeTensInvF2_pure]
        apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
          (fun w => nuAeTensInvF1 X M (fun _ => R.zero) x w) (fun _ => Z1.zero)
        · exact nuAeTensInvF1_zero X M _ x
        · intro u v; exact nuAeTensInvF1_add X M _ x u v
        · rfl
        · intro _ _; exact (Z1.zero_add Z1.zero).symm
        · intro ψ m
          rw [nuAeTensInvF1_pure, outer_zero_left]
          have h1 : nuAePure (A := A) (X := X) (fun _ _ => R.zero) x = (nuAeAddMon X).zero :=
            Quot.sound (NuAeRel.zero_left x)
          rw [h1]
          exact Quot.sound (TensARel.zero_left m))
    (fun φ => nuAeTensInvF2_zero X M φ)
    (fun φ a y => by
      apply tensA_ext_add X.toRightAct Minn.toLeftAct Z1
        (fun u => nuAeTensInvF2 X M (daRightAct A φ a) u)
        (fun u => nuAeTensInvF2 X M φ (Mmid.lsmul a u))
      · exact nuAeTensInvF2_zero X M (daRightAct A φ a)
      · intro u v; exact nuAeTensInvF2_add X M (daRightAct A φ a) u v
      · change nuAeTensInvF2 X M φ (Mmid.lsmul a Mmid.zero) = Z1.zero
        rw [Mmid.lsmul_zero]
        exact nuAeTensInvF2_zero X M φ
      · intro u v
        change nuAeTensInvF2 X M φ (Mmid.lsmul a (Mmid.add u v)) = _
        rw [Mmid.lsmul_add]
        exact nuAeTensInvF2_add X M φ _ _
      · intro x z
        rw [nuAeTensInvF2_pure]
        change _ = nuAeTensInvF2 X M φ (tensAPure (X.lsmul a x) z)
        rw [nuAeTensInvF2_pure]
        apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z1
        · exact nuAeTensInvF1_zero X M (daRightAct A φ a) x
        · intro u v; exact nuAeTensInvF1_add X M (daRightAct A φ a) x u v
        · exact nuAeTensInvF1_zero X M φ (X.lsmul a x)
        · intro u v; exact nuAeTensInvF1_add X M φ (X.lsmul a x) u v
        · intro ψ m
          rw [nuAeTensInvF1_pure, nuAeTensInvF1_pure, ← daeRightAct_outer_one A a φ ψ]
          apply congrArg (fun q => tensAPure (N := (nuAeRightInst X).toRightAct)
            (M := M.inst.toLeftAct) q m)
          have hbal : nuAePure (A := A) (X := X) (daeRightAct A (outerMat R φ ψ) a A.one) x =
              nuAePure (outerMat R φ ψ) (X.lsmul a (X.rsmul x A.one)) :=
            Quot.sound (NuAeRel.act_bal (outerMat R φ ψ) a A.one x)
          rw [hbal, X.rsmul_one])

lemma nuAeTensInvF_zero {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    nuAeTensInvF X M (tensAddMon (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct).zero =
      (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero := by
  dsimp [nuAeTensInvF]
  exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _

lemma nuAeTensInvF_add {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A)
    (x y : TensA (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct) :
    nuAeTensInvF X M (tensAdd (daRightActData A) (bimodTensInst X ⟨_, nuAInst A M⟩).toLeftAct x y) =
      tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct
        (nuAeTensInvF X M x) (nuAeTensInvF X M y) := by
  dsimp [nuAeTensInvF]
  exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y

lemma nuAeTensInvF_pure {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) (φ : Fin d → R.Carrier)
    (y : TensA X.toRightAct (nuAInst A M).toLeftAct) :
    nuAeTensInvF X M (tensAPure φ y) = nuAeTensInvF2 X M φ y := by
  dsimp [nuAeTensInvF]
  exact tensALiftAdd_pure _ _ _ _ _ _ _ _ _ φ y

lemma nuAeTens_left_inv {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    ∀ t, nuAeTensInvF X M (nuAeTensToF X M t) = t := by
  intro t
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let Z2 := modAddMon (nuAInst A ⟨_, Mmid⟩)
  let Z1 := modAddMon (nuAeTensInst X M)
  apply tensA_ext_add (nuAeRightInst X).toRightAct M.inst.toLeftAct Z1
    (fun u => nuAeTensInvF X M (nuAeTensToF X M u)) id
  · rw [nuAeTensToF_zero, nuAeTensInvF_zero]
    rfl
  · intro x y
    rw [nuAeTensToF_add, nuAeTensInvF_add]
    rfl
  · rfl
  · intro _ _; rfl
  · intro q m
    apply nuAe_ext_add X Z1
      (fun u => nuAeTensInvF X M (nuAeTensToF X M (tensAPure u m)))
      (fun u => tensAPure u m)
    · have h0 : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAddMon X).zero m = (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero :=
        tensAPure_zero_left (nuAeRightInst X).toRightAct M.inst.toLeftAct m
      rw [h0, nuAeTensToF_zero, nuAeTensInvF_zero]
      rfl
    · intro u₁ u₂
      have hadd : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAdd X u₁ u₂) m =
          tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct
            (tensAPure u₁ m) (tensAPure u₂ m) :=
        tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct u₁ u₂ m
      rw [hadd, nuAeTensToF_add, nuAeTensInvF_add]
      rfl
    · exact tensAPure_zero_left (nuAeRightInst X).toRightAct M.inst.toLeftAct m
    · intro u₁ u₂; exact tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct u₁ u₂ m
    · intro Λ x
      rw [nuAeTensToF_pure, nuAeTensToFNuAe_pure]
      dsimp [nuAeTensToF0]
      rw [monFinSum_map Z2 Z1 (nuAeTensInvF X M)
        (nuAeTensInvF_zero X M) (nuAeTensInvF_add X M)]
      have hstep : monFinSum Z1 (fun k => nuAeTensInvF X M (tensAPure (stdBasis R d k)
          (tensAPure x (tensAPure (fun j => Λ k j) m)))) =
          monFinSum Z1 (fun k =>
            tensAPure (nuAePure (outerMat R (stdBasis R d k) (fun j => Λ k j)) x) m) := by
        apply monFinSum_congr; intro k
        rw [nuAeTensInvF_pure, nuAeTensInvF2_pure, nuAeTensInvF1_pure]
      rw [hstep, ← tensAPure_monFinSum_left_nuAe X M]
      rw [← nuAePure_matFinSum_left X]
      have hmat : matFinSum R (fun k => outerMat R (stdBasis R d k) (fun j => Λ k j)) = Λ := by
        funext i j
        dsimp [matFinSum, outerMat, stdBasis]
        have hs := rFinSum_single R i
          (fun k => R.mul (if k = i then R.one else R.zero) (Λ k j))
          (fun k hk => by simp [hk, r_zero_mul])
        rw [hs]
        simp [R.one_mul]
      rw [hmat]

lemma nuAeTens_right_inv {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    ∀ t, nuAeTensToF X M (nuAeTensInvF X M t) = t := by
  intro t
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let Z2 := modAddMon (nuAInst A ⟨_, Mmid⟩)
  apply tensA_ext_add (daRightActData A) Mmid.toLeftAct Z2
    (fun u => nuAeTensToF X M (nuAeTensInvF X M u)) id
  · dsimp
    rw [nuAeTensInvF_zero, nuAeTensToF_zero]
    rfl
  · intro x y
    dsimp
    rw [nuAeTensInvF_add, nuAeTensToF_add]
    rfl
  · rfl
  · intro _ _; rfl
  · intro φ y
    apply tensA_ext_add X.toRightAct Minn.toLeftAct Z2
      (fun u => nuAeTensToF X M (nuAeTensInvF X M (tensAPure φ u))) (fun u => tensAPure φ u)
    · have h0 : tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
          φ (tensAddMon X.toRightAct Minn.toLeftAct).zero =
          (tensAddMon (daRightActData A) Mmid.toLeftAct).zero :=
        tensAPure_zero_right (daRightActData A) Mmid.toLeftAct φ
      dsimp only [Mmid, Minn] at h0 ⊢
      rw [h0, nuAeTensInvF_zero, nuAeTensToF_zero]
      rfl
    · intro u₁ u₂
      have hadd : tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
          φ (tensAdd X.toRightAct Minn.toLeftAct u₁ u₂) =
          tensAdd (daRightActData A) Mmid.toLeftAct (tensAPure φ u₁) (tensAPure φ u₂) :=
        tensAPure_add_right (daRightActData A) Mmid.toLeftAct φ u₁ u₂
      dsimp only [Mmid, Minn] at hadd ⊢
      rw [hadd, nuAeTensInvF_add, nuAeTensToF_add]
      rfl
    · exact tensAPure_zero_right (daRightActData A) Mmid.toLeftAct φ
    · intro u₁ u₂; exact tensAPure_add_right (daRightActData A) Mmid.toLeftAct φ u₁ u₂
    · intro x z
      apply tensA_ext_add (daRightActData A) M.inst.toLeftAct Z2
        (fun v => nuAeTensToF X M (nuAeTensInvF X M (tensAPure φ (tensAPure x v))))
        (fun v => tensAPure φ (tensAPure x v))
      · have h0 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct)
            x (tensAddMon (daRightActData A) M.inst.toLeftAct).zero =
            (tensAddMon X.toRightAct Minn.toLeftAct).zero :=
          tensAPure_zero_right X.toRightAct Minn.toLeftAct x
        have h0' : tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
            φ (tensAddMon X.toRightAct Minn.toLeftAct).zero =
            (tensAddMon (daRightActData A) Mmid.toLeftAct).zero :=
          tensAPure_zero_right (daRightActData A) Mmid.toLeftAct φ
        dsimp only [Mmid, Minn] at h0 h0' ⊢
        rw [h0, h0', nuAeTensInvF_zero, nuAeTensToF_zero]
        rfl
      · intro v₁ v₂
        have h1 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct)
            x (tensAdd (daRightActData A) M.inst.toLeftAct v₁ v₂) =
            tensAdd X.toRightAct Minn.toLeftAct (tensAPure x v₁) (tensAPure x v₂) :=
          tensAPure_add_right X.toRightAct Minn.toLeftAct x v₁ v₂
        have h2 : tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
            φ (tensAdd X.toRightAct Minn.toLeftAct (tensAPure x v₁) (tensAPure x v₂)) =
            tensAdd (daRightActData A) Mmid.toLeftAct
              (tensAPure φ (tensAPure x v₁)) (tensAPure φ (tensAPure x v₂)) :=
          tensAPure_add_right (daRightActData A) Mmid.toLeftAct φ (tensAPure x v₁) (tensAPure x v₂)
        dsimp only [Mmid, Minn] at h1 h2 ⊢
        rw [h1, h2, nuAeTensInvF_add, nuAeTensToF_add]
        rfl
      · have h0 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct)
            x (tensAddMon (daRightActData A) M.inst.toLeftAct).zero =
            (tensAddMon X.toRightAct Minn.toLeftAct).zero :=
          tensAPure_zero_right X.toRightAct Minn.toLeftAct x
        rw [h0]
        exact tensAPure_zero_right (daRightActData A) Mmid.toLeftAct φ
      · intro v₁ v₂
        have h1 : tensAPure (N := X.toRightAct) (M := Minn.toLeftAct)
            x (tensAdd (daRightActData A) M.inst.toLeftAct v₁ v₂) =
            tensAdd X.toRightAct Minn.toLeftAct (tensAPure x v₁) (tensAPure x v₂) :=
          tensAPure_add_right X.toRightAct Minn.toLeftAct x v₁ v₂
        rw [h1]
        exact tensAPure_add_right (daRightActData A) Mmid.toLeftAct φ (tensAPure x v₁) (tensAPure x v₂)
      · intro ψ m
        rw [nuAeTensInvF_pure, nuAeTensInvF2_pure, nuAeTensInvF1_pure,
            nuAeTensToF_pure, nuAeTensToFNuAe_pure]
        dsimp [nuAeTensToF0]
        have hstep : monFinSum Z2 (fun k => tensAPure (stdBasis R d k)
            (tensAPure x (tensAPure (fun j => outerMat R φ ψ k j) m))) =
            monFinSum Z2 (fun k => tensAPure (vecSmul R (φ k) (stdBasis R d k))
              (tensAPure x (tensAPure ψ m))) := by
          apply monFinSum_congr; intro k
          have hout : (fun j => outerMat R φ ψ k j) = vecSmul R (φ k) ψ := rfl
          rw [hout]
          exact (t2_smul_transport X M (φ k) (stdBasis R d k) ψ x m).symm
        dsimp only [Z2] at hstep ⊢
        rw [hstep, ← tensAPure_vecFinSum_left ⟨_, Mmid⟩]
        rw [vecFinSum_stdBasis_smul]

set_option maxHeartbeats 400000 in
lemma nuAeTens_map_lsmul {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    ∀ a t, nuAeTensToF X M ((nuAeTensInst X M).lsmul a t) =
      (nuAInst A ⟨_, bimodTensInst X ⟨_, nuAInst A M⟩⟩).lsmul a (nuAeTensToF X M t) := by
  intro a t
  let Minn := nuAInst A M
  let Mmid := bimodTensInst X ⟨_, Minn⟩
  let M2 := nuAInst A ⟨_, Mmid⟩
  let M1 := nuAeTensInst X M
  let Z2 := modAddMon M2
  change nuAeTensToF X M (M1.lsmul a t) = M2.lsmul a (nuAeTensToF X M t)
  apply tensA_ext_add (nuAeRightInst X).toRightAct M.inst.toLeftAct Z2
    (fun u => nuAeTensToF X M (M1.lsmul a u))
    (fun u => M2.lsmul a (nuAeTensToF X M u))
  · change nuAeTensToF X M (M1.lsmul a M1.zero) = Z2.zero
    rw [M1.lsmul_zero]
    exact nuAeTensToF_zero X M
  · intro x y
    change nuAeTensToF X M (M1.lsmul a (M1.add x y)) = _
    rw [M1.lsmul_add]
    exact nuAeTensToF_add X M (M1.lsmul a x) (M1.lsmul a y)
  · rw [nuAeTensToF_zero]; exact M2.lsmul_zero a
  · intro x y; rw [nuAeTensToF_add]; exact M2.lsmul_add a _ _
  · intro q m
    apply nuAe_ext_add X Z2
      (fun u => nuAeTensToF X M (M1.lsmul a (tensAPure u m)))
      (fun u => M2.lsmul a (nuAeTensToF X M (tensAPure u m)))
    · have h0 : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAddMon X).zero m = M1.zero :=
        tensAPure_zero_left (nuAeRightInst X).toRightAct M.inst.toLeftAct m
      dsimp
      rw [h0, M1.lsmul_zero]
      exact nuAeTensToF_zero X M
    · intro u₁ u₂
      have hadd : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAdd X u₁ u₂) m = M1.add (tensAPure u₁ m) (tensAPure u₂ m) :=
        tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct u₁ u₂ m
      dsimp
      rw [hadd, M1.lsmul_add]
      exact nuAeTensToF_add X M (M1.lsmul a (tensAPure u₁ m)) (M1.lsmul a (tensAPure u₂ m))
    · have h0 : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAddMon X).zero m =
          (tensAddMon (nuAeRightInst X).toRightAct M.inst.toLeftAct).zero :=
        tensAPure_zero_left (nuAeRightInst X).toRightAct M.inst.toLeftAct m
      dsimp
      rw [h0, nuAeTensToF_zero]
      exact M2.lsmul_zero a
    · intro u₁ u₂
      have hadd : tensAPure (N := (nuAeRightInst X).toRightAct) (M := M.inst.toLeftAct)
          (nuAeAdd X u₁ u₂) m =
          tensAdd (nuAeRightInst X).toRightAct M.inst.toLeftAct
            (tensAPure u₁ m) (tensAPure u₂ m) :=
        tensAPure_add_left (nuAeRightInst X).toRightAct M.inst.toLeftAct u₁ u₂ m
      dsimp
      rw [hadd, nuAeTensToF_add]
      exact M2.lsmul_add a _ _
    · intro Λ x
      change nuAeTensToF X M (tensAPure (nuAePure (daeLeftAct A a A.one Λ) x) m) =
        M2.lsmul a (nuAeTensToF X M (tensAPure (nuAePure Λ x) m))
      rw [nuAeTensToF_pure, nuAeTensToF_pure, nuAeTensToFNuAe_pure, nuAeTensToFNuAe_pure]
      dsimp [nuAeTensToF0]
      let c (p k : Fin d) : R.Carrier := daLeftAct A a (stdBasis R d p) k
      have hdecomp : ∀ k, (fun j => daeLeftAct A a A.one Λ k j) =
          vecFinSum R (fun p => vecSmul R (c p k) (fun j => Λ p j)) := by
        intro k
        funext j
        dsimp [daeLeftAct, vecFinSum, vecSmul]
        rw [A.one_mul, matPair_stdBasis_right]
        have huv : vecPair R (fun p => Λ p j) (A.mul (stdBasis R d k) a) =
            vecPair R (fun p => Λ p j)
              (vecFinSum R (fun p => vecSmul R ((A.mul (stdBasis R d k) a) p) (stdBasis R d p))) := by
          rw [vecFinSum_stdBasis_smul]
        rw [huv, vecPair_vecFinSum_right]
        apply rFinSum_congr; intro p
        rw [vecPair_smul_right, vecPair_stdBasis_right]
        have hcpk : c p k = (A.mul (stdBasis R d k) a) p := by
          dsimp [c, daLeftAct]
          exact vecPair_stdBasis_left R p _
        rw [hcpk]
      have hstep1 : monFinSum Z2 (fun k => tensAPure (stdBasis R d k)
          (tensAPure x (tensAPure (fun j => daeLeftAct A a A.one Λ k j) m))) =
          monFinSum Z2 (fun k => monFinSum Z2 (fun p =>
            tensAPure (stdBasis R d k) (tensAPure x
              (tensAPure (vecSmul R (c p k) (fun j => Λ p j)) m)))) := by
        apply monFinSum_congr; intro k
        rw [hdecomp k, tensAPure_vecFinSum_left M]
        rw [tensAPure_monFinSum_right X.toRightAct Minn x]
        exact tensAPure_monFinSum_right (daRightActData A) Mmid (stdBasis R d k) _
      rw [hstep1, monFinSum_comm Z2]
      have hstep2 : monFinSum Z2 (fun p => monFinSum Z2 (fun k =>
          tensAPure (stdBasis R d k) (tensAPure x
            (tensAPure (vecSmul R (c p k) (fun j => Λ p j)) m)))) =
          monFinSum Z2 (fun p => monFinSum Z2 (fun k =>
            tensAPure (vecSmul R (c p k) (stdBasis R d k))
              (tensAPure x (tensAPure (fun j => Λ p j) m)))) := by
        apply monFinSum_congr; intro p
        apply monFinSum_congr; intro k
        exact (t2_smul_transport X M (c p k) (stdBasis R d k) (fun j => Λ p j) x m).symm
      rw [hstep2]
      have hstep3 : monFinSum Z2 (fun p => monFinSum Z2 (fun k =>
          tensAPure (vecSmul R (c p k) (stdBasis R d k))
            (tensAPure x (tensAPure (fun j => Λ p j) m)))) =
          monFinSum Z2 (fun p => M2.lsmul a (tensAPure (stdBasis R d p)
            (tensAPure x (tensAPure (fun j => Λ p j) m)))) := by
        apply monFinSum_congr; intro p
        dsimp only [Z2, M2]
        rw [← tensAPure_vecFinSum_left ⟨_, Mmid⟩]
        have hcvec : vecFinSum R (fun k => vecSmul R (c p k) (stdBasis R d k)) =
            daLeftAct A a (stdBasis R d p) :=
          vecFinSum_stdBasis_smul R (daLeftAct A a (stdBasis R d p))
        rw [hcvec]
        rfl
      rw [hstep3]
      have hmap := monFinSum_map Z2 Z2 (M2.lsmul a) (M2.lsmul_zero a) (M2.lsmul_add a)
        (fun p => tensAPure (N := daRightActData A) (M := Mmid.toLeftAct)
          (stdBasis R d p) (tensAPure x (tensAPure (fun j => Λ p j) m)))
      rw [← hmap]

def nuAeTensIso {R : CommRingData} {d : Nat} {A : FinFreeAlg R d}
    (X : Bimod A) (M : LeftMod A) :
    LeftActIso (nuAeTensInst X M).toLeftAct
      (nuAInst A ⟨_, bimodTensInst X ⟨_, nuAInst A M⟩⟩).toLeftAct where
  toFun := nuAeTensToF X M
  invFun := nuAeTensInvF X M
  left_inv := nuAeTens_left_inv X M
  right_inv := nuAeTens_right_inv X M
  map_add := nuAeTensToF_add X M
  map_lsmul := nuAeTens_map_lsmul X M

end MainIso

section Part2Witness

def ringF2 : CommRingData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  zero_add := fun x => by cases x <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  add_neg := fun x => by cases x <;> rfl
  mul_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  one_mul := fun x => by cases x <;> rfl
  mul_comm := fun x y => by cases x <;> cases y <;> rfl
  mul_add := fun x y z => by cases x <;> cases y <;> cases z <;> rfl

lemma forall_fin4_bool {P : (Fin 4 → Bool) → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P (fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3)) :
    ∀ a : Fin 4 → Bool, P a := by
  intro a
  have ha : a = (fun i => match i with | 0 => a 0 | 1 => a 1 | 2 => a 2 | 3 => a 3) := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  rw [ha]
  exact h (a 0) (a 1) (a 2) (a 3)

def algF2Quiver : FinFreeAlg ringF2 4 where
  one := fun i => match i with | 0 => true | 1 => true | 2 => false | 3 => false
  mul a b := fun i => match i with
    | 0 => a 0 && b 0
    | 1 => a 1 && b 1
    | 2 => xor (a 0 && b 2) (a 2 && b 1)
    | 3 => xor (a 1 && b 3) (a 3 && b 0)
  mul_assoc := by
    refine forall_fin4_bool (fun a0 a1 a2 a3 =>
      forall_fin4_bool (fun b0 b1 b2 b3 =>
        forall_fin4_bool (fun c0 c1 c2 c3 => ?_)))
    funext i
    match i with
    | 0 => dsimp; exact Bool.and_assoc a0 b0 c0
    | 1 => dsimp; exact Bool.and_assoc a1 b1 c1
    | 2 =>
      dsimp
      cases a0 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 3 =>
      dsimp
      cases a1 <;> cases a3 <;> cases b0 <;> cases b1 <;> cases b3 <;> cases c0 <;> cases c3 <;> rfl
  one_mul := by
    refine forall_fin4_bool (fun a0 a1 a2 a3 => ?_)
    funext i
    match i with
    | 0 => dsimp; cases a0 <;> rfl
    | 1 => dsimp; cases a1 <;> rfl
    | 2 => dsimp; cases a0 <;> cases a2 <;> rfl
    | 3 => dsimp; cases a1 <;> cases a3 <;> rfl
  mul_one := by
    refine forall_fin4_bool (fun a0 a1 a2 a3 => ?_)
    funext i
    match i with
    | 0 => dsimp; cases a0 <;> rfl
    | 1 => dsimp; cases a1 <;> rfl
    | 2 => dsimp; cases a0 <;> cases a1 <;> cases a2 <;> rfl
    | 3 => dsimp; cases a0 <;> cases a1 <;> cases a3 <;> rfl
  mul_add := by
    refine forall_fin4_bool (fun a0 a1 a2 a3 =>
      forall_fin4_bool (fun b0 b1 b2 b3 =>
        forall_fin4_bool (fun c0 c1 c2 c3 => ?_)))
    funext i
    match i with
    | 0 => dsimp [vecAdd, ringF2]; cases a0 <;> cases b0 <;> cases c0 <;> rfl
    | 1 => dsimp [vecAdd, ringF2]; cases a1 <;> cases b1 <;> cases c1 <;> rfl
    | 2 => dsimp [vecAdd, ringF2]; cases a0 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 3 => dsimp [vecAdd, ringF2]; cases a1 <;> cases a3 <;> cases b0 <;> cases b3 <;> cases c0 <;> cases c3 <;> rfl
  add_mul := by
    refine forall_fin4_bool (fun a0 a1 a2 a3 =>
      forall_fin4_bool (fun b0 b1 b2 b3 =>
        forall_fin4_bool (fun c0 c1 c2 c3 => ?_)))
    funext i
    match i with
    | 0 => dsimp [vecAdd, ringF2]; cases a0 <;> cases b0 <;> cases c0 <;> rfl
    | 1 => dsimp [vecAdd, ringF2]; cases a1 <;> cases b1 <;> cases c1 <;> rfl
    | 2 => dsimp [vecAdd, ringF2]; cases a0 <;> cases a2 <;> cases b0 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 3 => dsimp [vecAdd, ringF2]; cases a1 <;> cases a3 <;> cases b1 <;> cases b3 <;> cases c0 <;> cases c3 <;> rfl
  mul_smul := by
    intro (r : Bool)
    refine forall_fin4_bool (fun a0 a1 a2 a3 =>
      forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
    funext i
    match i with
    | 0 => dsimp [vecSmul, ringF2]; cases r <;> cases a0 <;> cases b0 <;> rfl
    | 1 => dsimp [vecSmul, ringF2]; cases r <;> cases a1 <;> cases b1 <;> rfl
    | 2 => dsimp [vecSmul, ringF2]; cases r <;> cases a0 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    | 3 => dsimp [vecSmul, ringF2]; cases r <;> cases a1 <;> cases a3 <;> cases b0 <;> cases b3 <;> rfl
  smul_mul := by
    intro (r : Bool)
    refine forall_fin4_bool (fun a0 a1 a2 a3 =>
      forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
    funext i
    match i with
    | 0 => dsimp [vecSmul, ringF2]; cases r <;> cases a0 <;> cases b0 <;> rfl
    | 1 => dsimp [vecSmul, ringF2]; cases r <;> cases a1 <;> cases b1 <;> rfl
    | 2 => dsimp [vecSmul, ringF2]; cases r <;> cases a0 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
    | 3 => dsimp [vecSmul, ringF2]; cases r <;> cases a1 <;> cases a3 <;> cases b0 <;> cases b3 <;> rfl

def sigmaF2 (a : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => match i with
    | 0 => a 1
    | 1 => a 0
    | 2 => a 3
    | 3 => a 2

def fDualF2 (x : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => match i with
    | 0 => x 2
    | 1 => x 3
    | 2 => x 1
    | 3 => x 0

def regAF2 : Bimod algF2Quiver where
  Carrier := Fin 4 → ringF2.Carrier
  zero := fun _ => false
  add := vecAdd ringF2
  lsmul := algF2Quiver.mul
  rsmul := algF2Quiver.mul
  add_assoc := vecAdd_assoc ringF2
  zero_add := zero_vecAdd ringF2
  add_comm := vecAdd_comm ringF2
  lsmul_add := algF2Quiver.mul_add
  add_lsmul := algF2Quiver.add_mul
  lsmul_zero := a_mul_zero algF2Quiver
  zero_lsmul := fun _ => a_zero_mul algF2Quiver _
  lsmul_mul := algF2Quiver.mul_assoc
  one_lsmul := algF2Quiver.one_mul
  rsmul_add := fun x y a => algF2Quiver.add_mul x y a
  add_rsmul := fun x a b => algF2Quiver.mul_add x a b
  rsmul_zero := fun a => a_zero_mul algF2Quiver a
  zero_rsmul := fun x => a_mul_zero algF2Quiver x
  rsmul_mul := fun x a b => (algF2Quiver.mul_assoc x a b).symm
  rsmul_one := algF2Quiver.mul_one
  lr_assoc := fun a x b => (algF2Quiver.mul_assoc a x b).symm
  r_central := fun r x => by
    rw [algF2Quiver.smul_mul, algF2Quiver.mul_smul, algF2Quiver.one_mul, algF2Quiver.mul_one]

def S0F2 : LeftMod algF2Quiver where
  Carrier := Bool
  inst := {
    zero := false
    add := xor
    lsmul := fun a s => a 0 && s
    add_assoc := ringF2.add_assoc
    zero_add := ringF2.zero_add
    add_comm := ringF2.add_comm
    lsmul_add := fun a x y => by cases a 0 <;> cases x <;> cases y <;> rfl
    add_lsmul := fun a b x => by
      dsimp [vecAdd, ringF2]
      cases a 0 <;> cases b 0 <;> cases x <;> rfl
    lsmul_zero := fun a => by cases a 0 <;> rfl
    zero_lsmul := fun _ => rfl
    lsmul_mul := fun a b x => by dsimp [algF2Quiver]; exact Bool.and_assoc (a 0) (b 0) x
    one_lsmul := fun x => by dsimp [algF2Quiver]; cases x <;> rfl
  }

def S1F2 : LeftMod algF2Quiver where
  Carrier := Bool
  inst := {
    zero := false
    add := xor
    lsmul := fun a s => a 1 && s
    add_assoc := ringF2.add_assoc
    zero_add := ringF2.zero_add
    add_comm := ringF2.add_comm
    lsmul_add := fun a x y => by cases a 1 <;> cases x <;> cases y <;> rfl
    add_lsmul := fun a b x => by
      dsimp [vecAdd, ringF2]
      cases a 1 <;> cases b 1 <;> cases x <;> rfl
    lsmul_zero := fun a => by cases a 1 <;> rfl
    zero_lsmul := fun _ => rfl
    lsmul_mul := fun a b x => by dsimp [algF2Quiver]; exact Bool.and_assoc (a 1) (b 1) x
    one_lsmul := fun x => by dsimp [algF2Quiver]; cases x <;> rfl
  }

lemma daRightAct_f2_2 (φ b : Fin 4 → ringF2.Carrier) :
    daRightAct algF2Quiver φ b 2 = ringF2.mul (φ 2) (b 0) := by
  revert φ b
  refine forall_fin4_bool (fun φ0 φ1 φ2 φ3 => forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
  dsimp [daRightAct, vecPair, rFinSum, ringF2, algF2Quiver, stdBasis]
  simp

lemma daLeftAct_f2_2 (a φ : Fin 4 → ringF2.Carrier) :
    daLeftAct algF2Quiver a φ 2 = ringF2.mul (a 1) (φ 2) := by
  revert a φ
  refine forall_fin4_bool (fun a0 a1 a2 a3 => forall_fin4_bool (fun φ0 φ1 φ2 φ3 => ?_))
  dsimp [daLeftAct, vecPair, rFinSum, ringF2, algF2Quiver, stdBasis]
  simp
  exact Bool.and_comm φ2 a1

lemma daRightAct_f2_3 (φ b : Fin 4 → ringF2.Carrier) :
    daRightAct algF2Quiver φ b 3 = ringF2.mul (φ 3) (b 1) := by
  revert φ b
  refine forall_fin4_bool (fun φ0 φ1 φ2 φ3 => forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
  dsimp [daRightAct, vecPair, rFinSum, ringF2, algF2Quiver, stdBasis]
  simp

lemma daLeftAct_f2_3 (a φ : Fin 4 → ringF2.Carrier) :
    daLeftAct algF2Quiver a φ 3 = ringF2.mul (a 0) (φ 3) := by
  revert a φ
  refine forall_fin4_bool (fun a0 a1 a2 a3 => forall_fin4_bool (fun φ0 φ1 φ2 φ3 => ?_))
  dsimp [daLeftAct, vecPair, rFinSum, ringF2, algF2Quiver, stdBasis]
  simp
  exact Bool.and_comm φ3 a0

def s0ToS1Val (φ : Fin 4 → ringF2.Carrier) (s : S0F2.Carrier) : S1F2.Carrier :=
  ringF2.mul (φ 2) s

lemma vecSmul_f2_false {d : Nat} (u : Fin d → ringF2.Carrier) :
    vecSmul ringF2 false u = fun _ => ringF2.zero :=
  zero_vecSmul ringF2 u

lemma vecSmul_f2_true {d : Nat} (u : Fin d → ringF2.Carrier) :
    vecSmul ringF2 true u = u :=
  vecSmul_one ringF2 u

lemma s0ToS1_hal (φ₁ φ₂ : Fin 4 → ringF2.Carrier) (s : S0F2.Carrier) :
    s0ToS1Val ((daRightActData algF2Quiver).add φ₁ φ₂) s =
      (modAddMon S1F2.inst).add (s0ToS1Val φ₁ s) (s0ToS1Val φ₂ s) := by
  dsimp [s0ToS1Val, daRightActData, vecAdd, modAddMon, S1F2, ringF2]
  exact r_add_mul ringF2 (φ₁ 2) (φ₂ 2) s

lemma s0ToS1_har (φ : Fin 4 → ringF2.Carrier) (s₁ s₂ : S0F2.Carrier) :
    s0ToS1Val φ (S0F2.inst.add s₁ s₂) =
      (modAddMon S1F2.inst).add (s0ToS1Val φ s₁) (s0ToS1Val φ s₂) := by
  dsimp [s0ToS1Val, modAddMon, S0F2, S1F2]
  exact ringF2.mul_add (φ 2) s₁ s₂

lemma s0ToS1_hzl (s : S0F2.Carrier) :
    s0ToS1Val (daRightActData algF2Quiver).zero s = (modAddMon S1F2.inst).zero :=
  r_zero_mul ringF2 s

lemma s0ToS1_hzr (φ : Fin 4 → ringF2.Carrier) :
    s0ToS1Val φ S0F2.inst.zero = (modAddMon S1F2.inst).zero :=
  r_mul_zero ringF2 (φ 2)

lemma s0ToS1_hb (φ b : Fin 4 → ringF2.Carrier) (s : S0F2.Carrier) :
    s0ToS1Val ((daRightActData algF2Quiver).rsmul φ b) s = s0ToS1Val φ (S0F2.inst.lsmul b s) := by
  dsimp [s0ToS1Val, daRightActData, S0F2]
  rw [daRightAct_f2_2]
  exact ringF2.mul_assoc (φ 2) (b 0) s

def nuAS0IsoS1 :
    LeftActIso (nuAInst algF2Quiver S0F2).toLeftAct S1F2.inst.toLeftAct :=
  let toF : TensA (daRightActData algF2Quiver) S0F2.inst.toLeftAct → S1F2.Carrier :=
    tensALiftAdd (daRightActData algF2Quiver) S0F2.inst.toLeftAct (modAddMon S1F2.inst)
      s0ToS1Val s0ToS1_hal s0ToS1_har s0ToS1_hzl s0ToS1_hzr s0ToS1_hb
  { toFun := toF
    invFun := fun s => tensAPure (stdBasis ringF2 4 2) s
    left_inv := fun q => by
      let M0 := nuAInst algF2Quiver S0F2
      let Z0 := modAddMon M0
      apply tensA_ext_add (daRightActData algF2Quiver) S0F2.inst.toLeftAct Z0
        (fun u => tensAPure (stdBasis ringF2 4 2) (toF u)) id
      · change tensAPure (stdBasis ringF2 4 2) false = M0.zero
        exact Quot.sound (TensARel.zero_right _)
      · intro x y
        dsimp [toF]
        rw [tensALiftAdd_add]
        exact tensAPure_add_right (daRightActData algF2Quiver) S0F2.inst.toLeftAct (stdBasis ringF2 4 2) _ _
      · rfl
      · intro _ _; rfl
      · intro φ s
        dsimp [toF]
        rw [tensALiftAdd_pure]
        have hφ : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct) φ s =
            tensAPure (vecFinSum ringF2 (fun k => vecSmul ringF2 (φ k) (stdBasis ringF2 4 k))) s := by
          rw [vecFinSum_stdBasis_smul]
        rw [hφ, tensAPure_vecFinSum_left S0F2]
        have h0 : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 0) (stdBasis ringF2 4 0)) s = M0.zero := by
          cases hφ0 : φ 0
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 0 =
                daRightAct algF2Quiver (stdBasis ringF2 4 3) (stdBasis ringF2 4 3) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 3) (stdBasis ringF2 4 3)) s =
                tensAPure (stdBasis ringF2 4 3) (S0F2.inst.lsmul (stdBasis ringF2 4 3) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S0F2.inst.lsmul (stdBasis ringF2 4 3) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h1 : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 1) (stdBasis ringF2 4 1)) s = M0.zero := by
          cases hφ1 : φ 1
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 1 =
                daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 2) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 2)) s =
                tensAPure (stdBasis ringF2 4 2) (S0F2.inst.lsmul (stdBasis ringF2 4 2) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S0F2.inst.lsmul (stdBasis ringF2 4 2) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h3 : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 3) (stdBasis ringF2 4 3)) s = M0.zero := by
          cases hφ3 : φ 3
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 3 =
                daRightAct algF2Quiver (stdBasis ringF2 4 3) (stdBasis ringF2 4 1) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 3) (stdBasis ringF2 4 1)) s =
                tensAPure (stdBasis ringF2 4 3) (S0F2.inst.lsmul (stdBasis ringF2 4 1) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S0F2.inst.lsmul (stdBasis ringF2 4 1) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h2 : tensAPure (N := daRightActData algF2Quiver) (M := S0F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 2) (stdBasis ringF2 4 2)) s =
            tensAPure (stdBasis ringF2 4 2) (s0ToS1Val φ s) := by
          dsimp [s0ToS1Val]
          cases hφ2 : φ 2
          · rw [vecSmul_f2_false]
            have hfalse : ringF2.mul false s = false := rfl
            rw [hfalse]
            exact (Quot.sound (TensARel.zero_left s)).trans (Quot.sound (TensARel.zero_right _)).symm
          · rw [vecSmul_f2_true]
            have htrue : ringF2.mul true s = s := rfl
            rw [htrue]
            rfl
        dsimp [monFinSum, Fin.succ, modAddMon]
        rw [h0, h1, h2, h3]
        rw [M0.zero_add, M0.zero_add, M0.zero_add]
        exact (leftMod_add_zero M0 (tensAPure (stdBasis ringF2 4 2) (s0ToS1Val φ s))).symm
    right_inv := fun s => by
      dsimp [toF]
      refine Eq.trans (tensALiftAdd_pure _ _ _ _ _ _ _ _ _ (stdBasis ringF2 4 2) s) ?_
      dsimp [s0ToS1Val, ringF2]
      exact Bool.true_and (s : Bool)
    map_add := fun x y => tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
    map_lsmul := fun a q => by
      apply tensA_ext_add (daRightActData algF2Quiver) S0F2.inst.toLeftAct (modAddMon S1F2.inst)
        (fun u => toF ((nuAInst algF2Quiver S0F2).lsmul a u))
        (fun u => S1F2.inst.lsmul a (toF u))
      · change toF ((nuAInst algF2Quiver S0F2).lsmul a (nuAInst algF2Quiver S0F2).zero) =
          (modAddMon S1F2.inst).zero
        rw [(nuAInst algF2Quiver S0F2).lsmul_zero]
        exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      · intro x y
        change toF ((nuAInst algF2Quiver S0F2).lsmul a ((nuAInst algF2Quiver S0F2).add x y)) = _
        rw [(nuAInst algF2Quiver S0F2).lsmul_add]
        exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ _ _
      · dsimp [toF]; rw [tensALiftAdd_zero]; exact S1F2.inst.lsmul_zero a
      · intro x y; dsimp [toF]; rw [tensALiftAdd_add]; exact S1F2.inst.lsmul_add a _ _
      · intro φ s
        change toF (tensAPure (daLeftAct algF2Quiver a φ) s) = S1F2.inst.lsmul a (toF (tensAPure φ s))
        dsimp [toF]
        rw [tensALiftAdd_pure, tensALiftAdd_pure]
        dsimp [s0ToS1Val, S1F2]
        rw [daLeftAct_f2_2]
        dsimp [ringF2]
        exact Bool.and_assoc (a 1 : Bool) (φ 2 : Bool) (s : Bool) }

def s1ToS0Val (φ : Fin 4 → ringF2.Carrier) (s : S1F2.Carrier) : S0F2.Carrier :=
  ringF2.mul (φ 3) s

lemma s1ToS0_hal (φ₁ φ₂ : Fin 4 → ringF2.Carrier) (s : S1F2.Carrier) :
    s1ToS0Val ((daRightActData algF2Quiver).add φ₁ φ₂) s =
      (modAddMon S0F2.inst).add (s1ToS0Val φ₁ s) (s1ToS0Val φ₂ s) := by
  dsimp [s1ToS0Val, daRightActData, vecAdd, modAddMon, S0F2, ringF2]
  exact r_add_mul ringF2 (φ₁ 3) (φ₂ 3) s

lemma s1ToS0_har (φ : Fin 4 → ringF2.Carrier) (s₁ s₂ : S1F2.Carrier) :
    s1ToS0Val φ (S1F2.inst.add s₁ s₂) =
      (modAddMon S0F2.inst).add (s1ToS0Val φ s₁) (s1ToS0Val φ s₂) := by
  dsimp [s1ToS0Val, modAddMon, S1F2, S0F2]
  exact ringF2.mul_add (φ 3) s₁ s₂

lemma s1ToS0_hzl (s : S1F2.Carrier) :
    s1ToS0Val (daRightActData algF2Quiver).zero s = (modAddMon S0F2.inst).zero :=
  r_zero_mul ringF2 s

lemma s1ToS0_hzr (φ : Fin 4 → ringF2.Carrier) :
    s1ToS0Val φ S1F2.inst.zero = (modAddMon S0F2.inst).zero :=
  r_mul_zero ringF2 (φ 3)

lemma s1ToS0_hb (φ b : Fin 4 → ringF2.Carrier) (s : S1F2.Carrier) :
    s1ToS0Val ((daRightActData algF2Quiver).rsmul φ b) s = s1ToS0Val φ (S1F2.inst.lsmul b s) := by
  dsimp [s1ToS0Val, daRightActData, S1F2]
  rw [daRightAct_f2_3]
  exact ringF2.mul_assoc (φ 3) (b 1) s

def nuAS1IsoS0 :
    LeftActIso (nuAInst algF2Quiver S1F2).toLeftAct S0F2.inst.toLeftAct :=
  let toF : TensA (daRightActData algF2Quiver) S1F2.inst.toLeftAct → S0F2.Carrier :=
    tensALiftAdd (daRightActData algF2Quiver) S1F2.inst.toLeftAct (modAddMon S0F2.inst)
      s1ToS0Val s1ToS0_hal s1ToS0_har s1ToS0_hzl s1ToS0_hzr s1ToS0_hb
  { toFun := toF
    invFun := fun s => tensAPure (stdBasis ringF2 4 3) s
    left_inv := fun q => by
      let M1 := nuAInst algF2Quiver S1F2
      let Z1 := modAddMon M1
      apply tensA_ext_add (daRightActData algF2Quiver) S1F2.inst.toLeftAct Z1
        (fun u => tensAPure (stdBasis ringF2 4 3) (toF u)) id
      · change tensAPure (stdBasis ringF2 4 3) false = M1.zero
        exact Quot.sound (TensARel.zero_right _)
      · intro x y
        dsimp [toF]
        rw [tensALiftAdd_add]
        exact tensAPure_add_right (daRightActData algF2Quiver) S1F2.inst.toLeftAct (stdBasis ringF2 4 3) _ _
      · rfl
      · intro _ _; rfl
      · intro φ s
        dsimp [toF]
        rw [tensALiftAdd_pure]
        have hφ : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct) φ s =
            tensAPure (vecFinSum ringF2 (fun k => vecSmul ringF2 (φ k) (stdBasis ringF2 4 k))) s := by
          rw [vecFinSum_stdBasis_smul]
        rw [hφ, tensAPure_vecFinSum_left S1F2]
        have h0 : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 0) (stdBasis ringF2 4 0)) s = M1.zero := by
          cases hφ0 : φ 0
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 0 =
                daRightAct algF2Quiver (stdBasis ringF2 4 0) (stdBasis ringF2 4 0) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 0) (stdBasis ringF2 4 0)) s =
                tensAPure (stdBasis ringF2 4 0) (S1F2.inst.lsmul (stdBasis ringF2 4 0) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S1F2.inst.lsmul (stdBasis ringF2 4 0) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h1 : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 1) (stdBasis ringF2 4 1)) s = M1.zero := by
          cases hφ1 : φ 1
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 1 =
                daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 2) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 2)) s =
                tensAPure (stdBasis ringF2 4 2) (S1F2.inst.lsmul (stdBasis ringF2 4 2) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S1F2.inst.lsmul (stdBasis ringF2 4 2) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h2 : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 2) (stdBasis ringF2 4 2)) s = M1.zero := by
          cases hφ2 : φ 2
          · rw [vecSmul_f2_false]; exact Quot.sound (TensARel.zero_left s)
          · rw [vecSmul_f2_true]
            have hstd : stdBasis ringF2 4 2 =
                daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 0) := by
              funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
            rw [hstd]
            have hbal : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
                (daRightAct algF2Quiver (stdBasis ringF2 4 2) (stdBasis ringF2 4 0)) s =
                tensAPure (stdBasis ringF2 4 2) (S1F2.inst.lsmul (stdBasis ringF2 4 0) s) :=
              Quot.sound (TensARel.act_bal _ _ s)
            rw [hbal]
            have hs0 : S1F2.inst.lsmul (stdBasis ringF2 4 0) s = false := rfl
            rw [hs0]
            exact Quot.sound (TensARel.zero_right _)
        have h3 : tensAPure (N := daRightActData algF2Quiver) (M := S1F2.inst.toLeftAct)
            (vecSmul ringF2 (φ 3) (stdBasis ringF2 4 3)) s =
            tensAPure (stdBasis ringF2 4 3) (s1ToS0Val φ s) := by
          dsimp [s1ToS0Val]
          cases hφ3 : φ 3
          · rw [vecSmul_f2_false]
            have hfalse : ringF2.mul false s = false := rfl
            rw [hfalse]
            exact (Quot.sound (TensARel.zero_left s)).trans (Quot.sound (TensARel.zero_right _)).symm
          · rw [vecSmul_f2_true]
            have htrue : ringF2.mul true s = s := rfl
            rw [htrue]
            rfl
        dsimp [monFinSum, Fin.succ, modAddMon]
        rw [h0, h1, h2, h3]
        rw [M1.zero_add, M1.zero_add, M1.zero_add]
        exact (leftMod_add_zero M1 (tensAPure (stdBasis ringF2 4 3) (s1ToS0Val φ s))).symm
    right_inv := fun s => by
      dsimp [toF]
      refine Eq.trans (tensALiftAdd_pure _ _ _ _ _ _ _ _ _ (stdBasis ringF2 4 3) s) ?_
      dsimp [s1ToS0Val, ringF2]
      exact Bool.true_and (s : Bool)
    map_add := fun x y => tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
    map_lsmul := fun a q => by
      apply tensA_ext_add (daRightActData algF2Quiver) S1F2.inst.toLeftAct (modAddMon S0F2.inst)
        (fun u => toF ((nuAInst algF2Quiver S1F2).lsmul a u))
        (fun u => S0F2.inst.lsmul a (toF u))
      · change toF ((nuAInst algF2Quiver S1F2).lsmul a (nuAInst algF2Quiver S1F2).zero) =
          (modAddMon S0F2.inst).zero
        rw [(nuAInst algF2Quiver S1F2).lsmul_zero]
        exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      · intro x y
        change toF ((nuAInst algF2Quiver S1F2).lsmul a ((nuAInst algF2Quiver S1F2).add x y)) = _
        rw [(nuAInst algF2Quiver S1F2).lsmul_add]
        exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ _ _
      · dsimp [toF]; rw [tensALiftAdd_zero]; exact S0F2.inst.lsmul_zero a
      · intro x y; dsimp [toF]; rw [tensALiftAdd_add]; exact S0F2.inst.lsmul_add a _ _
      · intro φ s
        change toF (tensAPure (daLeftAct algF2Quiver a φ) s) = S0F2.inst.lsmul a (toF (tensAPure φ s))
        dsimp [toF]
        rw [tensALiftAdd_pure, tensALiftAdd_pure]
        dsimp [s1ToS0Val, S0F2]
        rw [daLeftAct_f2_3]
        dsimp [ringF2]
        exact Bool.and_assoc (a 0 : Bool) (φ 3 : Bool) (s : Bool) }

def regAOne : regAF2.Carrier := algF2Quiver.one

def regATensVal (M : LeftMod algF2Quiver) (a : regAF2.Carrier) (m : M.Carrier) : M.Carrier :=
  M.inst.lsmul a m

lemma regATens_hal (M : LeftMod algF2Quiver) (a₁ a₂ : regAF2.Carrier) (m : M.Carrier) :
    regATensVal M (regAF2.toRightAct.add a₁ a₂) m =
      (modAddMon M.inst).add (regATensVal M a₁ m) (regATensVal M a₂ m) :=
  M.inst.add_lsmul a₁ a₂ m

lemma regATens_har (M : LeftMod algF2Quiver) (a : regAF2.Carrier) (m₁ m₂ : M.Carrier) :
    regATensVal M a (M.inst.toLeftAct.add m₁ m₂) =
      (modAddMon M.inst).add (regATensVal M a m₁) (regATensVal M a m₂) :=
  M.inst.lsmul_add a m₁ m₂

lemma regATens_hzl (M : LeftMod algF2Quiver) (m : M.Carrier) :
    regATensVal M regAF2.toRightAct.zero m = (modAddMon M.inst).zero :=
  M.inst.zero_lsmul m

lemma regATens_hzr (M : LeftMod algF2Quiver) (a : regAF2.Carrier) :
    regATensVal M a M.inst.toLeftAct.zero = (modAddMon M.inst).zero :=
  M.inst.lsmul_zero a

lemma regATens_hb (M : LeftMod algF2Quiver) (a : regAF2.Carrier) (b : Fin 4 → ringF2.Carrier)
    (m : M.Carrier) :
    regATensVal M (regAF2.toRightAct.rsmul a b) m =
      regATensVal M a (M.inst.toLeftAct.lsmul b m) :=
  M.inst.lsmul_mul a b m

lemma regA_one_mul (a : regAF2.Carrier) : regAF2.rsmul regAOne a = a :=
  algF2Quiver.one_mul a

lemma regATens_lsmul_mul (M : LeftMod algF2Quiver) (a : Fin 4 → ringF2.Carrier)
    (x : regAF2.Carrier) (m : M.Carrier) :
    regATensVal M (regAF2.lsmul a x) m = M.inst.lsmul a (regATensVal M x m) :=
  M.inst.lsmul_mul a x m

def regATensIso (M : LeftMod algF2Quiver) :
    LeftActIso (bimodTensInst regAF2 M).toLeftAct M.inst.toLeftAct :=
  let toF : TensA regAF2.toRightAct M.inst.toLeftAct → M.Carrier :=
    tensALiftAdd regAF2.toRightAct M.inst.toLeftAct (modAddMon M.inst)
      (regATensVal M) (regATens_hal M) (regATens_har M) (regATens_hzl M) (regATens_hzr M)
      (regATens_hb M)
  { toFun := toF
    invFun := fun m => tensAPure regAOne m
    left_inv := fun q => by
      let Mreg := bimodTensInst regAF2 M
      apply tensA_ext_add regAF2.toRightAct M.inst.toLeftAct (modAddMon Mreg)
        (fun u => tensAPure regAOne (toF u)) id
      · change tensAPure (N := regAF2.toRightAct) (M := M.inst.toLeftAct)
          regAOne M.inst.zero = Mreg.zero
        exact tensAPure_zero_right regAF2.toRightAct M.inst.toLeftAct regAOne
      · intro x y
        dsimp [toF]
        rw [tensALiftAdd_add]
        exact tensAPure_add_right regAF2.toRightAct M.inst.toLeftAct regAOne _ _
      · rfl
      · intro _ _; rfl
      · intro a m
        change tensAPure (N := regAF2.toRightAct) (M := M.inst.toLeftAct)
          regAOne (toF (tensAPure a m)) = tensAPure a m
        dsimp [toF]
        rw [tensALiftAdd_pure]
        have hbal : tensAPure (N := regAF2.toRightAct) (M := M.inst.toLeftAct)
            (regAF2.rsmul regAOne a) m =
            tensAPure regAOne (regATensVal M a m) :=
          tensAPure_act_bal regAF2.toRightAct M.inst.toLeftAct regAOne a m
        rw [regA_one_mul] at hbal
        exact hbal.symm
    right_inv := fun m => by
      dsimp [toF]
      rw [tensALiftAdd_pure]
      dsimp [regATensVal, regAOne]
      exact M.inst.one_lsmul m
    map_add := fun x y => tensALiftAdd_add _ _ _ _ _ _ _ _ _ x y
    map_lsmul := fun a q => by
      apply tensA_ext_add regAF2.toRightAct M.inst.toLeftAct (modAddMon M.inst)
        (fun u => toF ((bimodTensInst regAF2 M).lsmul a u))
        (fun u => M.inst.lsmul a (toF u))
      · change toF ((bimodTensInst regAF2 M).lsmul a (bimodTensInst regAF2 M).zero) =
          (modAddMon M.inst).zero
        rw [(bimodTensInst regAF2 M).lsmul_zero]
        exact tensALiftAdd_zero _ _ _ _ _ _ _ _ _
      · intro x y
        change toF ((bimodTensInst regAF2 M).lsmul a ((bimodTensInst regAF2 M).add x y)) = _
        rw [(bimodTensInst regAF2 M).lsmul_add]
        exact tensALiftAdd_add _ _ _ _ _ _ _ _ _ _ _
      · dsimp [toF]; rw [tensALiftAdd_zero]; exact M.inst.lsmul_zero a
      · intro x y; dsimp [toF]; rw [tensALiftAdd_add]; exact M.inst.lsmul_add a _ _
      · intro x m
        change toF (tensAPure (regAF2.lsmul a x) m) = M.inst.lsmul a (toF (tensAPure x m))
        dsimp [toF]
        rw [tensALiftAdd_pure, tensALiftAdd_pure]
        exact regATens_lsmul_mul M a x m }

lemma s0_not_iso_s1 : ¬ Nonempty (LeftActIso S0F2.inst.toLeftAct S1F2.inst.toLeftAct) := by
  intro ⟨e⟩
  let xt : S0F2.Carrier := true
  let xf : S0F2.Carrier := S0F2.inst.zero
  have h1 : e.toFun xt = e.toFun (S0F2.inst.lsmul (stdBasis ringF2 4 0) xt) := rfl
  rw [e.map_lsmul] at h1
  have h2 : S1F2.inst.lsmul (stdBasis ringF2 4 0) (e.toFun xt) = S1F2.inst.zero := rfl
  rw [h2] at h1
  have h0 : e.toFun xf = S1F2.inst.zero := leftActIso_map_zero e
  have hfalse : e.toFun xt = e.toFun xf := h1.trans h0.symm
  have htf : xt = xf := by
    calc
      xt = e.invFun (e.toFun xt) := (e.left_inv xt).symm
      _ = e.invFun (e.toFun xf) := by rw [hfalse]
      _ = xf := e.left_inv xf
  have htb : (true : Bool) = false := htf
  exact Bool.noConfusion htb

end Part2Witness

end OMA.P_mo_356594

theorem OMA.solution : type_of% @OMA.S_mo_356594.main := by
  constructor
  · intro R d A
    refine ⟨OMA.P_mo_356594.nuAInst A,
            OMA.P_mo_356594.bimodTensInst,
            OMA.P_mo_356594.nuAeRightInst,
            OMA.P_mo_356594.nuAeTensInst, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M a φ m; rfl
    · intro X M a x m; rfl
    · intro X Λ x b; rfl
    · intro X M a Λ x m; rfl
    · intro X M
      exact ⟨OMA.P_mo_356594.nuAeTensIso X M⟩
    · intro X M Y P ⟨e⟩
      let ds := OMA.P_mo_356594.directSumModOn Y P
      have e1 := OMA.P_mo_356594.nuAeTensIso X M
      have e2 := OMA.P_mo_356594.nuAMapIso ⟨_, OMA.P_mo_356594.bimodTensInst X ⟨_, OMA.P_mo_356594.nuAInst A M⟩⟩ ⟨_, ds⟩ e
      have e3 := OMA.P_mo_356594.nuADirectSumIso Y P
      exact ⟨OMA.P_mo_356594.isoTrans e1 (OMA.P_mo_356594.isoTrans e2 e3)⟩
  · refine ⟨OMA.P_mo_356594.ringF2,
            OMA.P_mo_356594.algF2Quiver,
            OMA.P_mo_356594.sigmaF2,
            OMA.P_mo_356594.fDualF2,
            OMA.P_mo_356594.regAF2,
            OMA.P_mo_356594.S0F2,
            OMA.P_mo_356594.S1F2,
            OMA.P_mo_356594.nuAInst OMA.P_mo_356594.algF2Quiver,
            OMA.P_mo_356594.nuAeRightInst OMA.P_mo_356594.regAF2,
            OMA.P_mo_356594.nuAeTensInst OMA.P_mo_356594.regAF2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine OMA.P_mo_356594.forall_fin4_bool (fun a0 a1 a2 a3 =>
        OMA.P_mo_356594.forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    · intro a
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    · refine ⟨stdBasis OMA.P_mo_356594.ringF2 4 0, ?_⟩
      intro h
      have h0 := congrArg (fun f : Fin 4 → OMA.P_mo_356594.ringF2.Carrier => f 0) h
      exact Bool.noConfusion h0
    · intro x y h
      funext i
      match i with
      | 0 => exact congrArg (fun f : Fin 4 → OMA.P_mo_356594.ringF2.Carrier => f 3) h
      | 1 => exact congrArg (fun f : Fin 4 → OMA.P_mo_356594.ringF2.Carrier => f 2) h
      | 2 => exact congrArg (fun f : Fin 4 → OMA.P_mo_356594.ringF2.Carrier => f 0) h
      | 3 => exact congrArg (fun f : Fin 4 → OMA.P_mo_356594.ringF2.Carrier => f 1) h
    · intro φ
      refine ⟨fun i => match i with | 0 => φ 3 | 1 => φ 2 | 2 => φ 0 | 3 => φ 1, ?_⟩
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
    · refine OMA.P_mo_356594.forall_fin4_bool (fun a0 a1 a2 a3 =>
        OMA.P_mo_356594.forall_fin4_bool (fun x0 x1 x2 x3 => ?_))
      funext i
      match i with
      | 0 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, daLeftAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; cases a0 <;> cases a2 <;> cases x1 <;> cases x2 <;> rfl
      | 1 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, daLeftAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; cases a1 <;> cases a3 <;> cases x0 <;> cases x3 <;> rfl
      | 2 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, daLeftAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; exact Bool.and_comm a1 x1
      | 3 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, daLeftAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; exact Bool.and_comm a0 x0
    · refine OMA.P_mo_356594.forall_fin4_bool (fun x0 x1 x2 x3 =>
        OMA.P_mo_356594.forall_fin4_bool (fun b0 b1 b2 b3 => ?_))
      funext i
      match i with
      | 0 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, OMA.P_mo_356594.sigmaF2, daRightAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; cases x0 <;> cases x2 <;> cases b0 <;> cases b3 <;> rfl
      | 1 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, OMA.P_mo_356594.sigmaF2, daRightAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp; cases x1 <;> cases x3 <;> cases b1 <;> cases b2 <;> rfl
      | 2 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, OMA.P_mo_356594.sigmaF2, daRightAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp
      | 3 => dsimp [OMA.P_mo_356594.fDualF2, OMA.P_mo_356594.algF2Quiver, OMA.P_mo_356594.sigmaF2, daRightAct, vecPair, rFinSum, OMA.P_mo_356594.ringF2, stdBasis]; simp
    · refine ⟨rfl, ?_, ?_⟩
      · intro a x; rfl
      · intro x b; rfl
    · intro M a φ m; rfl
    · intro Λ x b; rfl
    · intro M a Λ x m; rfl
    · exact ⟨OMA.P_mo_356594.nuAS0IsoS1⟩
    · exact ⟨OMA.P_mo_356594.nuAS1IsoS0⟩
    · have e1 := OMA.P_mo_356594.nuAeTensIso OMA.P_mo_356594.regAF2 OMA.P_mo_356594.S0F2
      have e2a := OMA.P_mo_356594.tensMapIso (OMA.P_mo_356594.bimodLeftBimodAct OMA.P_mo_356594.regAF2)
        ⟨_, OMA.P_mo_356594.nuAInst OMA.P_mo_356594.algF2Quiver OMA.P_mo_356594.S0F2⟩
        OMA.P_mo_356594.S1F2
        OMA.P_mo_356594.nuAS0IsoS1
      have e2b := OMA.P_mo_356594.regATensIso OMA.P_mo_356594.S1F2
      have e2 := OMA.P_mo_356594.nuAMapIso
        ⟨_, OMA.P_mo_356594.bimodTensInst OMA.P_mo_356594.regAF2 ⟨_, OMA.P_mo_356594.nuAInst OMA.P_mo_356594.algF2Quiver OMA.P_mo_356594.S0F2⟩⟩
        OMA.P_mo_356594.S1F2
        (OMA.P_mo_356594.isoTrans e2a e2b)
      exact ⟨OMA.P_mo_356594.isoTrans e1 (OMA.P_mo_356594.isoTrans e2 OMA.P_mo_356594.nuAS1IsoS0)⟩
    · exact OMA.P_mo_356594.s0_not_iso_s1
