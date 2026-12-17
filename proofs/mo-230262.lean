import OMAStatements.S_mo_230262
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Prod

open OMA.S_mo_230262

namespace OMA.P_mo_230262

-- Part 1 lemmas

lemma part1_fv {R : Type} [CommRing R] (p : Nat) (hp : 1 ≤ p) (γ : Nat → R) (n : Nat) :
    curveFrobenius p (curveVerschiebung p γ) n = (p : R) * γ n := by
  unfold curveFrobenius curveVerschiebung
  have hpos : 1 ≤ p * (n + 1) := Nat.mul_pos hp (Nat.succ_pos n)
  have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := by omega
  rw [hsub]
  have hdvd : p ∣ p * (n + 1) := Nat.dvd_mul_right p (n + 1)
  rw [if_pos hdvd, Nat.mul_div_cancel_left (n + 1) hp]
  simp

lemma part1_fh {R : Type} [CommRing R] (p : Nat) (hp : 1 ≤ p) (a : R) (γ : Nat → R) (n : Nat) :
    curveFrobenius p (curveHomothety a γ) n = curveHomothety (a ^ p) (curveFrobenius p γ) n := by
  unfold curveFrobenius curveHomothety
  have hpos : 1 ≤ p * (n + 1) := Nat.mul_pos hp (Nat.succ_pos n)
  have hsub : p * (n + 1) - 1 + 1 = p * (n + 1) := by omega
  rw [hsub, ← pow_mul]
  ring

lemma part1_hv {R : Type} [CommRing R] (p : Nat) (hp : 1 ≤ p) (a : R) (γ : Nat → R) (n : Nat) :
    curveHomothety a (curveVerschiebung p γ) n = curveVerschiebung p (curveHomothety (a ^ p) γ) n := by
  unfold curveHomothety curveVerschiebung
  by_cases hdiv : p ∣ (n + 1)
  · rw [if_pos hdiv, if_pos hdiv]
    dsimp only [curveHomothety]
    have hq : 1 ≤ (n + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdiv) hp
    have hsub : (n + 1) / p - 1 + 1 = (n + 1) / p := by omega
    rw [hsub, ← pow_mul, Nat.mul_div_cancel' hdiv]
  · simp [hdiv]

-- Part 2 lemmas: σInv, iterAut, dOverlap, DEq, dMul, dTau

lemma σInv_zero {W : Type} [CommRing W] (σ σInv : W → W)
    (h0 : σ 0 = 0) (hinvL : ∀ a, σInv (σ a) = a) : σInv 0 = 0 := by
  calc σInv 0 = σInv (σ 0) := by rw [h0]
    _ = 0 := hinvL 0

lemma σInv_one {W : Type} [CommRing W] (σ σInv : W → W)
    (h1 : σ 1 = 1) (hinvL : ∀ a, σInv (σ a) = a) : σInv 1 = 1 := by
  calc σInv 1 = σInv (σ 1) := by rw [h1]
    _ = 1 := hinvL 1

lemma σInv_add {W : Type} [CommRing W] (σ σInv : W → W)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hinvR : ∀ a, σ (σInv a) = a)
    (hinvL : ∀ a, σInv (σ a) = a) (a b : W) : σInv (a + b) = σInv a + σInv b := by
  calc σInv (a + b) = σInv (σ (σInv a) + σ (σInv b)) := by rw [hinvR, hinvR]
    _ = σInv (σ (σInv a + σInv b)) := by rw [hadd]
    _ = σInv a + σInv b := hinvL _

lemma σInv_mul {W : Type} [CommRing W] (σ σInv : W → W)
    (hmul : ∀ a b, σ (a * b) = σ a * σ b) (hinvR : ∀ a, σ (σInv a) = a)
    (hinvL : ∀ a, σInv (σ a) = a) (a b : W) : σInv (a * b) = σInv a * σInv b := by
  calc σInv (a * b) = σInv (σ (σInv a) * σ (σInv b)) := by rw [hinvR, hinvR]
    _ = σInv (σ (σInv a * σInv b)) := by rw [hmul]
    _ = σInv a * σInv b := hinvL _

lemma σInv_p {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (hp : σ p = p) (hinvL : ∀ a, σInv (σ a) = a) : σInv p = p := by
  calc σInv p = σInv (σ p) := by rw [hp]
    _ = p := hinvL p

lemma repeat_succ_apply {α : Type} (f : α → α) : ∀ n x, Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x))
      rw [repeat_succ_apply f n x]

lemma repeat_add {α : Type} (f : α → α) : ∀ m n x, Nat.repeat f m (Nat.repeat f n x) = Nat.repeat f (m + n) x
  | 0, n, x => by simp [Nat.repeat]
  | m + 1, n, x => by
      change f (Nat.repeat f m (Nat.repeat f n x)) = Nat.repeat f (m + 1 + n) x
      rw [repeat_add f m n x, show m + 1 + n = m + n + 1 by omega]
      rfl

lemma repeat_σ_σInv {W : Type} (σ σInv : W → W) (hinvR : ∀ a, σ (σInv a) = a) :
    ∀ k a, Nat.repeat σ k (Nat.repeat σInv k a) = a
  | 0, a => rfl
  | k + 1, a => by
      rw [repeat_succ_apply σInv k a]
      change σ (Nat.repeat σ k (Nat.repeat σInv k (σInv a))) = a
      rw [repeat_σ_σInv σ σInv hinvR k (σInv a), hinvR]

lemma repeat_σInv_σ {W : Type} (σ σInv : W → W) (hinvL : ∀ a, σInv (σ a) = a) :
    ∀ k a, Nat.repeat σInv k (Nat.repeat σ k a) = a :=
  repeat_σ_σInv σInv σ hinvL

lemma iterAut_zero {W : Type} (σ σInv : W → W) (x : W) : iterAut σ σInv 0 x = x := rfl

lemma iterAut_succ {W : Type} (σ σInv : W → W)
    (hinvR : ∀ a, σ (σInv a) = a) (n : Int) (x : W) :
    iterAut σ σInv (n + 1) x = σ (iterAut σ σInv n x) := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change iterAut σ σInv 0 x = σ (σInv x)
      rw [iterAut_zero, hinvR]
    | succ m =>
      change Nat.repeat σInv (m + 1) x = σ (σInv (Nat.repeat σInv (m + 1) x))
      rw [hinvR]

lemma iterAut_pred {W : Type} (σ σInv : W → W)
    (hinvL : ∀ a, σInv (σ a) = a) (n : Int) (x : W) :
    iterAut σ σInv (n - 1) x = σInv (iterAut σ σInv n x) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp]
      change Nat.repeat σ m x = σInv (σ (Nat.repeat σ m x))
      rw [hinvL]
  | negSucc k =>
    change Nat.repeat σInv (k + 2) x = σInv (Nat.repeat σInv (k + 1) x)
    rfl

lemma iterAut_add {W : Type} (σ σInv : W → W)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (m n : Int) (x : W) :
    iterAut σ σInv (m + n) x = iterAut σ σInv m (iterAut σ σInv n x) := by
  induction m using Int.induction_on with
  | zero => simp [iterAut_zero]
  | succ k ih =>
    rw [show (k : Int) + 1 + n = (k + n) + 1 by omega]
    rw [iterAut_succ σ σInv hinvR, ih, iterAut_succ σ σInv hinvR]
  | pred k ih =>
    rw [show (-(k : Int) - 1) + n = (-(k : Int) + n) - 1 by omega]
    rw [iterAut_pred σ σInv hinvL, ih, iterAut_pred σ σInv hinvL]

lemma iterAut_zero_val {W : Type} [CommRing W] (σ σInv : W → W)
    (h0 : σ 0 = 0) (hinvL : ∀ a, σInv (σ a) = a) (n : Int) :
    iterAut σ σInv n 0 = 0 := by
  have h0i : σInv 0 = 0 := σInv_zero σ σInv h0 hinvL
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih => change σ (iterAut σ σInv (Int.ofNat k) 0) = 0; rw [ih, h0]
  | negSucc k =>
    induction k with
    | zero => exact h0i
    | succ k ih => change σInv (iterAut σ σInv (Int.negSucc k) 0) = 0; rw [ih, h0i]

lemma iterAut_one {W : Type} [CommRing W] (σ σInv : W → W)
    (h1 : σ 1 = 1) (hinvL : ∀ a, σInv (σ a) = a) (n : Int) :
    iterAut σ σInv n 1 = 1 := by
  have h1i : σInv 1 = 1 := σInv_one σ σInv h1 hinvL
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih => change σ (iterAut σ σInv (Int.ofNat k) 1) = 1; rw [ih, h1]
  | negSucc k =>
    induction k with
    | zero => exact h1i
    | succ k ih => change σInv (iterAut σ σInv (Int.negSucc k) 1) = 1; rw [ih, h1i]

lemma iterAut_add_hom {W : Type} [CommRing W] (σ σInv : W → W)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hinvR : ∀ a, σ (σInv a) = a)
    (hinvL : ∀ a, σInv (σ a) = a) (n : Int) (a b : W) :
    iterAut σ σInv n (a + b) = iterAut σ σInv n a + iterAut σ σInv n b := by
  have haddi : ∀ x y, σInv (x + y) = σInv x + σInv y := σInv_add σ σInv hadd hinvR hinvL
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      change σ (iterAut σ σInv (Int.ofNat k) (a + b)) =
        σ (iterAut σ σInv (Int.ofNat k) a) + σ (iterAut σ σInv (Int.ofNat k) b)
      rw [ih, hadd]
  | negSucc k =>
    induction k with
    | zero => exact haddi a b
    | succ k ih =>
      change σInv (iterAut σ σInv (Int.negSucc k) (a + b)) =
        σInv (iterAut σ σInv (Int.negSucc k) a) + σInv (iterAut σ σInv (Int.negSucc k) b)
      rw [ih, haddi]

lemma iterAut_mul_hom {W : Type} [CommRing W] (σ σInv : W → W)
    (hmul : ∀ a b, σ (a * b) = σ a * σ b) (hinvR : ∀ a, σ (σInv a) = a)
    (hinvL : ∀ a, σInv (σ a) = a) (n : Int) (a b : W) :
    iterAut σ σInv n (a * b) = iterAut σ σInv n a * iterAut σ σInv n b := by
  have hmuli : ∀ x y, σInv (x * y) = σInv x * σInv y := σInv_mul σ σInv hmul hinvR hinvL
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      change σ (iterAut σ σInv (Int.ofNat k) (a * b)) =
        σ (iterAut σ σInv (Int.ofNat k) a) * σ (iterAut σ σInv (Int.ofNat k) b)
      rw [ih, hmul]
  | negSucc k =>
    induction k with
    | zero => exact hmuli a b
    | succ k ih =>
      change σInv (iterAut σ σInv (Int.negSucc k) (a * b)) =
        σInv (iterAut σ σInv (Int.negSucc k) a) * σInv (iterAut σ σInv (Int.negSucc k) b)
      rw [ih, hmuli]

lemma iterAut_p {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (hp : σ p = p) (hinvL : ∀ a, σInv (σ a) = a) (n : Int) :
    iterAut σ σInv n p = p := by
  have hpi : σInv p = p := σInv_p σ σInv p hp hinvL
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih => change σ (iterAut σ σInv (Int.ofNat k) p) = p; rw [ih, hp]
  | negSucc k =>
    induction k with
    | zero => exact hpi
    | succ k ih => change σInv (iterAut σ σInv (Int.negSucc k) p) = p; rw [ih, hpi]

lemma iterAut_pow_p {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (h1 : σ 1 = 1) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (n : Int) (k : Nat) :
    iterAut σ σInv n (p ^ k) = p ^ k := by
  induction k with
  | zero => simp [iterAut_one σ σInv h1 hinvL]
  | succ k ih =>
    rw [pow_succ, iterAut_mul_hom σ σInv hmul hinvR hinvL, ih, iterAut_p σ σInv p hp hinvL]

lemma dOverlap_zero_left (n : Int) : dOverlap 0 n = 0 := by
  simp [dOverlap]

lemma dOverlap_zero_right (m : Int) : dOverlap m 0 = 0 := by
  simp [dOverlap]

lemma dOverlap_neg (m n : Int) : dOverlap (-n) (-m) = dOverlap m n := by
  simp only [dOverlap]
  have h1 : (-n + -m).natAbs = (m + n).natAbs := by
    rw [show -n + -m = -(m + n) by omega, Int.natAbs_neg]
  rw [Int.natAbs_neg, Int.natAbs_neg, h1, Nat.add_comm n.natAbs m.natAbs]

lemma dOverlap_assoc (m n k : Int) :
    dOverlap m n + dOverlap (m + n) k = dOverlap m (n + k) + dOverlap n k := by
  simp only [dOverlap]
  omega

lemma dOverlap_nat_neg (a b : Nat) :
    dOverlap (Int.ofNat a) (Int.negSucc b) = min a (b + 1) := by
  simp only [dOverlap]
  rw [Int.ofNat_eq_coe, Int.negSucc_eq]
  omega

lemma dOverlap_neg_nat (a b : Nat) :
    dOverlap (Int.negSucc a) (Int.ofNat b) = min (a + 1) b := by
  simp only [dOverlap]
  rw [Int.ofNat_eq_coe, Int.negSucc_eq]
  omega

lemma DEq_refl {W : Type} [CommRing W] (x : RawD W) : DEq x x := fun _ => rfl

lemma DEq_symm {W : Type} [CommRing W] {x y : RawD W} (h : DEq x y) : DEq y x :=
  fun k => (h k).symm

lemma DEq_trans {W : Type} [CommRing W] {x y z : RawD W} (h1 : DEq x y) (h2 : DEq y z) : DEq x z :=
  fun k => (h1 k).trans (h2 k)

lemma dCoeff_append {W : Type} [CommRing W] (x y : RawD W) (k : Int) :
    dCoeff (x ++ y) k = dCoeff x k + dCoeff y k := by
  induction x with
  | nil => simp [dCoeff]
  | cons t rest ih =>
    rcases t with ⟨n, a⟩
    simp [dCoeff, ih, add_assoc]

lemma dMul_append_left {W : Type} [CommRing W] (σ σInv : W → W) (p : W) (x₁ x₂ y : RawD W) :
    dMul σ σInv p (x₁ ++ x₂) y = dMul σ σInv p x₁ y ++ dMul σ σInv p x₂ y := by
  simp [dMul, List.flatMap_append]

lemma DEq_dMul_append_right {W : Type} [CommRing W] (σ σInv : W → W) (p : W) (x y₁ y₂ : RawD W) :
    DEq (dMul σ σInv p x (y₁ ++ y₂)) (dAdd (dMul σ σInv p x y₁) (dMul σ σInv p x y₂)) := by
  intro k
  induction x with
  | nil => simp [dMul, dAdd, dCoeff]
  | cons t rest ih =>
    rcases t with ⟨m, a⟩
    change dCoeff ((y₁ ++ y₂).map _ ++ dMul σ σInv p rest (y₁ ++ y₂)) k =
      dCoeff ((y₁.map _ ++ dMul σ σInv p rest y₁) ++ (y₂.map _ ++ dMul σ σInv p rest y₂)) k
    rw [List.map_append, dCoeff_append, dCoeff_append, dCoeff_append, dCoeff_append, dCoeff_append]
    rw [ih]
    change _ + _ + dCoeff (dAdd (dMul σ σInv p rest y₁) (dMul σ σInv p rest y₂)) k = _
    rw [dAdd, dCoeff_append]
    ring

lemma DEq_dMul_assoc {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (h1 : σ 1 = 1) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (x y z : RawD W) :
    DEq (dMul σ σInv p (dMul σ σInv p x y) z) (dMul σ σInv p x (dMul σ σInv p y z)) := by
  let f : Int × W → Int × W → Int × W := fun t₁ t₂ =>
    (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2)
  have hf_assoc : ∀ t₁ t₂ t₃ : Int × W, f (f t₁ t₂) t₃ = f t₁ (f t₂ t₃) := by
    intro ⟨m, a⟩ ⟨n, b⟩ ⟨k, c⟩
    apply Prod.ext
    · exact Int.add_assoc m n k
    · dsimp [f]
      rw [iterAut_mul_hom σ σInv hmul hinvR hinvL m, iterAut_mul_hom σ σInv hmul hinvR hinvL m]
      rw [iterAut_pow_p σ σInv p h1 hmul hinvR hinvL hp]
      rw [iterAut_add σ σInv hinvR hinvL m n c]
      have hpow : p ^ dOverlap (m + n) k * p ^ dOverlap m n =
          p ^ dOverlap m (n + k) * p ^ dOverlap n k := by
        rw [← pow_add, ← pow_add, Nat.add_comm (dOverlap (m + n) k), dOverlap_assoc]
      calc p ^ dOverlap (m + n) k * (p ^ dOverlap m n * a * iterAut σ σInv m b) *
              iterAut σ σInv m (iterAut σ σInv n c)
          = (p ^ dOverlap (m + n) k * p ^ dOverlap m n) *
              (a * iterAut σ σInv m b * iterAut σ σInv m (iterAut σ σInv n c)) := by ring
        _ = (p ^ dOverlap m (n + k) * p ^ dOverlap n k) *
              (a * iterAut σ σInv m b * iterAut σ σInv m (iterAut σ σInv n c)) := by rw [hpow]
        _ = p ^ dOverlap m (n + k) * a *
              (p ^ dOverlap n k * iterAut σ σInv m b * iterAut σ σInv m (iterAut σ σInv n c)) := by ring
  have hmap : ∀ (t₁ : Int × W) (y' : RawD W),
      DEq (dMul σ σInv p (y'.map (f t₁)) z) ((dMul σ σInv p y' z).map (f t₁)) := by
    intro t₁ y'
    induction y' with
    | nil => intro k; simp [dMul, dCoeff]
    | cons t₂ rest ih =>
      intro k
      have hl : dMul σ σInv p ((t₂ :: rest).map (f t₁)) z =
          z.map (f (f t₁ t₂)) ++ dMul σ σInv p (rest.map (f t₁)) z := by
        simp [dMul, f]
      have hr : (dMul σ σInv p (t₂ :: rest) z).map (f t₁) =
          (z.map (f t₂)).map (f t₁) ++ (dMul σ σInv p rest z).map (f t₁) := by
        simp [dMul, f]
      rw [hl, hr, dCoeff_append, dCoeff_append, ih k, List.map_map]
      have hlist : z.map (f (f t₁ t₂)) = z.map (f t₁ ∘ f t₂) := by
        apply List.map_congr_left
        intro t₃ _
        exact hf_assoc t₁ t₂ t₃
      rw [hlist]
  intro k
  induction x with
  | nil => simp [dMul, dCoeff]
  | cons t₁ rest ih =>
    change dCoeff (dMul σ σInv p (y.map (f t₁) ++ dMul σ σInv p rest y) z) k =
      dCoeff ((dMul σ σInv p y z).map (f t₁) ++ dMul σ σInv p rest (dMul σ σInv p y z)) k
    rw [dMul_append_left, dCoeff_append, dCoeff_append, hmap t₁ y k, ih]

lemma dMul_one_left {W : Type} [CommRing W] (σ σInv : W → W) (p : W) (x : RawD W) :
    dMul σ σInv p (dOne W) x = x := by
  have hmap : ∀ l : RawD W, dMul σ σInv p (dOne W) l =
      l.map (fun t₂ => (0 + t₂.1, p ^ dOverlap 0 t₂.1 * 1 * iterAut σ σInv 0 t₂.2)) := by
    intro l
    simp [dMul, dOne]
  rw [hmap x]
  induction x with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨n, a⟩
    rw [List.map_cons, dOverlap_zero_left, pow_zero, one_mul, one_mul, Int.zero_add, iterAut_zero, ih]

lemma dMul_one_right {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (h1 : σ 1 = 1) (hinvL : ∀ a, σInv (σ a) = a) (x : RawD W) :
    dMul σ σInv p x (dOne W) = x := by
  induction x with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m, a⟩
    change (m + 0, p ^ dOverlap m 0 * a * iterAut σ σInv m 1) :: dMul σ σInv p rest (dOne W) =
      (m, a) :: rest
    rw [Int.add_zero, dOverlap_zero_right, pow_zero, one_mul, iterAut_one σ σInv h1 hinvL, mul_one, ih]

lemma dTau_dTau {W : Type} (σ σInv : W → W)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (x : RawD W) :
    dTau σ σInv (dTau σ σInv x) = x := by
  induction x with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨m, a⟩
    change (-(-m), iterAut σ σInv (-(-m)) (iterAut σ σInv (-m) a)) :: dTau σ σInv (dTau σ σInv rest) =
      (m, a) :: rest
    rw [← iterAut_add σ σInv hinvR hinvL, show -(-m) + -m = 0 by omega, iterAut_zero, Int.neg_neg, ih]

lemma DEq_dTau_dMul {W : Type} [CommRing W] (σ σInv : W → W) (p : W)
    (h1 : σ 1 = 1) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (x y : RawD W) :
    DEq (dTau σ σInv (dMul σ σInv p x y)) (dMul σ σInv p (dTau σ σInv y) (dTau σ σInv x)) := by
  let g : Int × W → Int × W := fun t => (-t.1, iterAut σ σInv (-t.1) t.2)
  let f : Int × W → Int × W → Int × W := fun t₁ t₂ =>
    (t₁.1 + t₂.1, p ^ dOverlap t₁.1 t₂.1 * t₁.2 * iterAut σ σInv t₁.1 t₂.2)
  have hgf : ∀ t₁ t₂ : Int × W, g (f t₁ t₂) = f (g t₂) (g t₁) := by
    intro ⟨m, a⟩ ⟨n, b⟩
    apply Prod.ext
    · dsimp [g, f]; omega
    · dsimp [g, f]
      rw [iterAut_mul_hom σ σInv hmul hinvR hinvL, iterAut_mul_hom σ σInv hmul hinvR hinvL]
      rw [iterAut_pow_p σ σInv p h1 hmul hinvR hinvL hp]
      rw [← iterAut_add σ σInv hinvR hinvL (-(m + n)) m b]
      rw [← iterAut_add σ σInv hinvR hinvL (-n) (-m) a]
      rw [show -(m + n) + m = -n by omega, show -n + -m = -(m + n) by omega]
      rw [dOverlap_neg]
      ring
  intro k
  induction x generalizing k with
  | nil =>
    simp only [dMul, dTau, List.flatMap_nil, List.map_nil]
    have hnil : ∀ l : RawD W, l.flatMap (fun _ => ([] : RawD W)) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons _ r ihr => exact ihr
    rw [hnil]
  | cons t₁ rest ih =>
    have ihk := ih k
    dsimp only [dTau] at ihk
    change dCoeff ((y.map (f t₁) ++ dMul σ σInv p rest y).map g) k =
      dCoeff (dMul σ σInv p (y.map g) (g t₁ :: rest.map g)) k
    rw [List.map_append, dCoeff_append, ihk]
    have hsplit : ∀ l : RawD W,
        DEq (dMul σ σInv p l (g t₁ :: rest.map g))
            (dAdd (dMul σ σInv p l [g t₁]) (dMul σ σInv p l (rest.map g))) := by
      intro l
      change DEq (dMul σ σInv p l ([g t₁] ++ rest.map g)) _
      exact DEq_dMul_append_right σ σInv p l [g t₁] (rest.map g)
    rw [hsplit (y.map g) k, dAdd, dCoeff_append]
    have hhead : ∀ y' : RawD W, (y'.map (f t₁)).map g = dMul σ σInv p (y'.map g) [g t₁] := by
      intro y'
      induction y' with
      | nil => rfl
      | cons t₂ yr ihy =>
        change g (f t₁ t₂) :: (yr.map (f t₁)).map g = f (g t₂) (g t₁) :: dMul σ σInv p (yr.map g) [g t₁]
        rw [hgf t₁ t₂, ihy]
    rw [hhead y]

-- Part 3 lemmas: finSum, applySemi, IsDieudonneMat, dual, stdPairing, iterOp, dAct

lemma finSum_congr {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R), (∀ k, k < n → f k = g k) → finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

lemma finSum_zero {R : Type} [CommRing R] : ∀ n : Nat, finSum n (fun _ => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by simp [finSum, finSum_zero n]

lemma finSum_add {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Nat → R), finSum n (fun k => f k + g k) = finSum n f + finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add n f g]
    ring

lemma finSum_mul_left {R : Type} [CommRing R] :
    ∀ (n : Nat) (c : R) (f : Nat → R), finSum n (fun k => c * f k) = c * finSum n f
  | 0, _, _ => by simp [finSum]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left n c f]
    ring

lemma finSum_mul_right {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Nat → R) (c : R), finSum n (fun k => f k * c) = finSum n f * c
  | 0, _, _ => by simp [finSum]
  | n + 1, f, c => by
    simp only [finSum]
    rw [finSum_mul_right n f c]
    ring

lemma finSum_map {R : Type} [CommRing R] (τ : R → R)
    (h0 : τ 0 = 0) (hadd : ∀ a b, τ (a + b) = τ a + τ b) :
    ∀ (n : Nat) (f : Nat → R), τ (finSum n f) = finSum n (fun k => τ (f k))
  | 0, _ => by simpa [finSum] using h0
  | n + 1, f => by
    simp only [finSum]
    rw [hadd, finSum_map τ h0 hadd n f]

lemma finSum_comm {R : Type} [CommRing R] :
    ∀ (m n : Nat) (f : Nat → Nat → R),
      finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => by simp [finSum, finSum_zero]
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm m n f, ← finSum_add]

lemma finSum_single_aux {R : Type} [CommRing R] (h : Nat) (i : Fin h) (f : Fin h → R) :
    ∀ n ≤ h,
      finSum n (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = i then f ⟨j, hj⟩ else 0) else 0) =
      if i.val < n then f i else 0
  | 0, _ => by simp [finSum]
  | n + 1, hn => by
    have ih := finSum_single_aux h i f n (Nat.le_of_succ_le hn)
    have hnlt : n < h := hn
    simp only [finSum, ih, dif_pos hnlt]
    by_cases hlt : i.val < n
    · have hne : (⟨n, hn⟩ : Fin h) ≠ i := by
        intro heq
        have : n = i.val := congrArg Fin.val heq
        omega
      have hlt2 : i.val < n + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt2, hne]
    · by_cases heq : i.val = n
      · have hfin : (⟨n, hn⟩ : Fin h) = i := Fin.ext heq.symm
        have hlt2 : i.val < n + 1 := by omega
        simp [hlt, hlt2, hfin]
      · have hne : (⟨n, hn⟩ : Fin h) ≠ i := by
          intro heq2
          have : n = i.val := congrArg Fin.val heq2
          omega
        have hlt2 : ¬ i.val < n + 1 := by omega
        simp [hlt, hlt2, hne]

lemma finSum_single {R : Type} [CommRing R] (h : Nat) (i : Fin h) (f : Fin h → R) :
    finSum h (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = i then f ⟨j, hj⟩ else 0) else 0) = f i := by
  have := finSum_single_aux h i f h (Nat.le_refl h)
  simpa [i.isLt] using this

lemma finSum_single_mul {R : Type} [CommRing R] (h : Nat) (i : Fin h) (g : Fin h → R) :
    finSum h (fun j => if hj : j < h then g ⟨j, hj⟩ * (if (⟨j, hj⟩ : Fin h) = i then 1 else 0) else 0) = g i := by
  rw [← finSum_single h i g]
  apply finSum_congr
  intro k _
  split_ifs <;> simp

lemma applySemi_comp {W : Type} [CommRing W] {h : Nat}
    (τ₁ τ₂ : W → W)
    (h0₁ : τ₁ 0 = 0) (hadd₁ : ∀ a b, τ₁ (a + b) = τ₁ a + τ₁ b) (hmul₁ : ∀ a b, τ₁ (a * b) = τ₁ a * τ₁ b)
    (hcomp : ∀ a, τ₁ (τ₂ a) = a)
    (M₁ M₂ : Fin h → Fin h → W) (v : Fin h → W) (i : Fin h) :
    applySemi τ₁ M₁ (applySemi τ₂ M₂ v) i =
      finSum h (fun l => if hl : l < h then
        finSum h (fun j => if hj : j < h then M₁ i ⟨j, hj⟩ * τ₁ (M₂ ⟨j, hj⟩ ⟨l, hl⟩) else 0) * v ⟨l, hl⟩
      else 0) := by
  unfold applySemi
  have step1 :
      finSum h (fun j => if hj : j < h then
        M₁ i ⟨j, hj⟩ * τ₁ (finSum h (fun l => if hl : l < h then M₂ ⟨j, hj⟩ ⟨l, hl⟩ * τ₂ (v ⟨l, hl⟩) else 0))
      else 0) =
      finSum h (fun j => finSum h (fun l =>
        if hj : j < h then if hl : l < h then
          M₁ i ⟨j, hj⟩ * τ₁ (M₂ ⟨j, hj⟩ ⟨l, hl⟩) * v ⟨l, hl⟩
        else 0 else 0)) := by
    apply finSum_congr
    intro j hj
    rw [dif_pos hj, finSum_map τ₁ h0₁ hadd₁, ← finSum_mul_left]
    apply finSum_congr
    intro l hl
    rw [dif_pos hl, dif_pos hj, dif_pos hl]
    rw [hmul₁, hcomp, mul_assoc]
  rw [step1, finSum_comm]
  apply finSum_congr
  intro l hl
  rw [dif_pos hl, ← finSum_mul_right]
  apply finSum_congr
  intro j hj
  rw [dif_pos hj, dif_pos hj, dif_pos hl]

lemma dieudonne_entry_fv {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm)
    (i l : Fin h) :
    finSum h (fun j => if hj : j < h then Fm i ⟨j, hj⟩ * σ (Vm ⟨j, hj⟩ l) else 0) =
      if i = l then p else 0 := by
  let e : Fin h → W := fun x => if x = l then 1 else 0
  have hrow := congrFun (hd.1 e) i
  rw [applySemi_comp σ σInv h0 hadd hmul hinvR Fm Vm e i] at hrow
  have hlhs :
      finSum h (fun l' => if hl' : l' < h then
        finSum h (fun j => if hj : j < h then Fm i ⟨j, hj⟩ * σ (Vm ⟨j, hj⟩ ⟨l', hl'⟩) else 0) * e ⟨l', hl'⟩
      else 0) =
      finSum h (fun j => if hj : j < h then Fm i ⟨j, hj⟩ * σ (Vm ⟨j, hj⟩ l) else 0) :=
    finSum_single_mul h l (fun x => finSum h (fun j => if hj : j < h then Fm i ⟨j, hj⟩ * σ (Vm ⟨j, hj⟩ x) else 0))
  rw [hlhs] at hrow
  simpa [e] using hrow

lemma dieudonne_entry_vf {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm)
    (i l : Fin h) :
    finSum h (fun j => if hj : j < h then Vm i ⟨j, hj⟩ * σInv (Fm ⟨j, hj⟩ l) else 0) =
      if i = l then p else 0 := by
  have h0i := σInv_zero σ σInv h0 hinvL
  have haddi := σInv_add σ σInv hadd hinvR hinvL
  have hmuli := σInv_mul σ σInv hmul hinvR hinvL
  let e : Fin h → W := fun x => if x = l then 1 else 0
  have hrow := congrFun (hd.2 e) i
  rw [applySemi_comp σInv σ h0i haddi hmuli hinvL Vm Fm e i] at hrow
  have hlhs :
      finSum h (fun l' => if hl' : l' < h then
        finSum h (fun j => if hj : j < h then Vm i ⟨j, hj⟩ * σInv (Fm ⟨j, hj⟩ ⟨l', hl'⟩) else 0) * e ⟨l', hl'⟩
      else 0) =
      finSum h (fun j => if hj : j < h then Vm i ⟨j, hj⟩ * σInv (Fm ⟨j, hj⟩ l) else 0) :=
    finSum_single_mul h l (fun x => finSum h (fun j => if hj : j < h then Vm i ⟨j, hj⟩ * σInv (Fm ⟨j, hj⟩ x) else 0))
  rw [hlhs] at hrow
  simpa [e] using hrow

lemma dual_isDieudonne {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm) :
    IsDieudonneMat σ σInv p (dualFMat σ Vm) (dualVMat σInv Fm) := by
  have h0i := σInv_zero σ σInv h0 hinvL
  have haddi := σInv_add σ σInv hadd hinvR hinvL
  have hmuli := σInv_mul σ σInv hmul hinvR hinvL
  constructor
  · intro v
    funext i
    rw [applySemi_comp σ σInv h0 hadd hmul hinvR]
    have hcoeff : ∀ l : Fin h,
        finSum h (fun j => if hj : j < h then
          dualFMat σ Vm i ⟨j, hj⟩ * σ (dualVMat σInv Fm ⟨j, hj⟩ l) else 0) =
        if l = i then p else 0 := by
      intro l
      have heq :
          finSum h (fun j => if hj : j < h then
            dualFMat σ Vm i ⟨j, hj⟩ * σ (dualVMat σInv Fm ⟨j, hj⟩ l) else 0) =
          finSum h (fun j => if hj : j < h then Fm l ⟨j, hj⟩ * σ (Vm ⟨j, hj⟩ i) else 0) := by
        apply finSum_congr
        intro j hj
        rw [dif_pos hj, dif_pos hj]
        simp only [dualFMat, dualVMat, hinvR]
        ring
      rw [heq, dieudonne_entry_fv σ σInv p h0 hadd hmul hinvR Fm Vm hd l i]
    have hsum :
        finSum h (fun l => if hl : l < h then
          finSum h (fun j => if hj : j < h then
            dualFMat σ Vm i ⟨j, hj⟩ * σ (dualVMat σInv Fm ⟨j, hj⟩ ⟨l, hl⟩) else 0) * v ⟨l, hl⟩
        else 0) =
        finSum h (fun l => if hl : l < h then
          (if (⟨l, hl⟩ : Fin h) = i then p * v ⟨l, hl⟩ else 0)
        else 0) := by
      apply finSum_congr
      intro l hl
      rw [dif_pos hl, dif_pos hl, hcoeff ⟨l, hl⟩]
      split_ifs <;> simp
    rw [hsum, finSum_single h i (fun x => p * v x)]
  · intro v
    funext i
    rw [applySemi_comp σInv σ h0i haddi hmuli hinvL]
    have hcoeff : ∀ l : Fin h,
        finSum h (fun j => if hj : j < h then
          dualVMat σInv Fm i ⟨j, hj⟩ * σInv (dualFMat σ Vm ⟨j, hj⟩ l) else 0) =
        if l = i then p else 0 := by
      intro l
      have heq :
          finSum h (fun j => if hj : j < h then
            dualVMat σInv Fm i ⟨j, hj⟩ * σInv (dualFMat σ Vm ⟨j, hj⟩ l) else 0) =
          finSum h (fun j => if hj : j < h then Vm l ⟨j, hj⟩ * σInv (Fm ⟨j, hj⟩ i) else 0) := by
        apply finSum_congr
        intro j hj
        rw [dif_pos hj, dif_pos hj]
        simp only [dualFMat, dualVMat, hinvL]
        ring
      rw [heq, dieudonne_entry_vf σ σInv p h0 hadd hmul hinvR hinvL Fm Vm hd l i]
    have hsum :
        finSum h (fun l => if hl : l < h then
          finSum h (fun j => if hj : j < h then
            dualVMat σInv Fm i ⟨j, hj⟩ * σInv (dualFMat σ Vm ⟨j, hj⟩ ⟨l, hl⟩) else 0) * v ⟨l, hl⟩
        else 0) =
        finSum h (fun l => if hl : l < h then
          (if (⟨l, hl⟩ : Fin h) = i then p * v ⟨l, hl⟩ else 0)
        else 0) := by
      apply finSum_congr
      intro l hl
      rw [dif_pos hl, dif_pos hl, hcoeff ⟨l, hl⟩]
      split_ifs <;> simp
    rw [hsum, finSum_single h i (fun x => p * v x)]

lemma stdPairing_adjoint_gen {W : Type} [CommRing W] {h : Nat}
    (τ τInv : W → W) (M : Fin h → Fin h → W)
    (h0 : τ 0 = 0) (hadd : ∀ a b, τ (a + b) = τ a + τ b) (hmul : ∀ a b, τ (a * b) = τ a * τ b)
    (hcomp : ∀ a, τ (τInv a) = a)
    (u v : Fin h → W) :
    stdPairing (applySemi τ (fun i j => τ (M j i)) u) v =
      τ (stdPairing u (applySemi τInv M v)) := by
  unfold stdPairing applySemi
  rw [finSum_map τ h0 hadd]
  have hL :
      finSum h (fun i => if hi : i < h then
        finSum h (fun j => if hj : j < h then τ (M ⟨j, hj⟩ ⟨i, hi⟩) * τ (u ⟨j, hj⟩) else 0) * v ⟨i, hi⟩
      else 0) =
      finSum h (fun i => finSum h (fun j =>
        if hi : i < h then if hj : j < h then τ (M ⟨j, hj⟩ ⟨i, hi⟩) * τ (u ⟨j, hj⟩) * v ⟨i, hi⟩
        else 0 else 0)) := by
    apply finSum_congr
    intro i hi
    rw [dif_pos hi, ← finSum_mul_right]
    apply finSum_congr
    intro j hj
    rw [dif_pos hj, dif_pos hi, dif_pos hj]
  have hR :
      finSum h (fun j => τ (if hj : j < h then
        u ⟨j, hj⟩ * finSum h (fun i => if hi : i < h then M ⟨j, hj⟩ ⟨i, hi⟩ * τInv (v ⟨i, hi⟩) else 0)
      else 0)) =
      finSum h (fun j => finSum h (fun i =>
        if hi : i < h then if hj : j < h then τ (M ⟨j, hj⟩ ⟨i, hi⟩) * τ (u ⟨j, hj⟩) * v ⟨i, hi⟩
        else 0 else 0)) := by
    apply finSum_congr
    intro j hj
    rw [dif_pos hj, hmul, finSum_map τ h0 hadd, ← finSum_mul_left]
    apply finSum_congr
    intro i hi
    rw [dif_pos hi, dif_pos hi, dif_pos hj, hmul, hcomp]
    ring
  rw [hL, hR, finSum_comm]

lemma applySemi_add_smul {W : Type} [CommRing W] {h : Nat}
    (τ : W → W) (h0 : τ 0 = 0) (hadd : ∀ a b, τ (a + b) = τ a + τ b)
    (hmul : ∀ a b, τ (a * b) = τ a * τ b)
    (M : Fin h → Fin h → W) (a : W) (u w : Fin h → W) :
    applySemi τ M (fun i => a * u i + w i) =
      fun i => τ a * applySemi τ M u i + applySemi τ M w i := by
  funext i
  unfold applySemi
  rw [← finSum_mul_left, ← finSum_add]
  apply finSum_congr
  intro j hj
  rw [dif_pos hj, dif_pos hj, dif_pos hj, hadd, hmul]
  ring

lemma applySemi_zero {W : Type} [CommRing W] {h : Nat}
    (τ : W → W) (h0 : τ 0 = 0) (M : Fin h → Fin h → W) :
    applySemi τ M (fun _ => 0) = fun _ => 0 := by
  funext i
  unfold applySemi
  have : (fun j => if hj : j < h then M i ⟨j, hj⟩ * τ 0 else 0) = fun _ => 0 := by
    funext j; split_ifs <;> simp [h0]
  rw [this, finSum_zero]

lemma iterOp_zero_vec {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (h0 : σ 0 = 0) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (m : Int) :
    iterOp σ σInv Fm Vm m (fun _ => 0) = fun _ => 0 := by
  have h0i := σInv_zero σ σInv h0 hinvL
  cases m with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      change applySemi σ Fm (iterOp σ σInv Fm Vm (Int.ofNat k) (fun _ => 0)) = _
      rw [ih, applySemi_zero σ h0]
  | negSucc k =>
    induction k with
    | zero => exact applySemi_zero σInv h0i Vm
    | succ k ih =>
      change applySemi σInv Vm (iterOp σ σInv Fm Vm (Int.negSucc k) (fun _ => 0)) = _
      rw [ih, applySemi_zero σInv h0i]

lemma iterOp_add_smul {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (m : Int) (a : W) (u w : Fin h → W) :
    iterOp σ σInv Fm Vm m (fun i => a * u i + w i) =
      fun i => iterAut σ σInv m a * iterOp σ σInv Fm Vm m u i + iterOp σ σInv Fm Vm m w i := by
  have h0i := σInv_zero σ σInv h0 hinvL
  have haddi := σInv_add σ σInv hadd hinvR hinvL
  have hmuli := σInv_mul σ σInv hmul hinvR hinvL
  cases m with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      change applySemi σ Fm (iterOp σ σInv Fm Vm (Int.ofNat k) (fun i => a * u i + w i)) = _
      rw [ih, applySemi_add_smul σ h0 hadd hmul]
      rfl
  | negSucc k =>
    induction k with
    | zero => exact applySemi_add_smul σInv h0i haddi hmuli Vm a u w
    | succ k ih =>
      change applySemi σInv Vm (iterOp σ σInv Fm Vm (Int.negSucc k) (fun i => a * u i + w i)) = _
      rw [ih, applySemi_add_smul σInv h0i haddi hmuli]
      rfl

lemma iterOp_smul {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (m : Int) (a : W) (u : Fin h → W) :
    iterOp σ σInv Fm Vm m (fun i => a * u i) =
      fun i => iterAut σ σInv m a * iterOp σ σInv Fm Vm m u i := by
  have := iterOp_add_smul σ σInv h0 hadd hmul hinvR hinvL Fm Vm m a u (fun _ => 0)
  simpa [iterOp_zero_vec σ σInv h0 hinvL] using this

lemma iterOp_add_vec {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a)
    (Fm Vm : Fin h → Fin h → W) (m : Int) (u w : Fin h → W) :
    iterOp σ σInv Fm Vm m (fun i => u i + w i) =
      fun i => iterOp σ σInv Fm Vm m u i + iterOp σ σInv Fm Vm m w i := by
  have := iterOp_add_smul σ σInv h0 hadd hmul hinvR hinvL Fm Vm m 1 u w
  simpa [iterAut_one σ σInv h1 hinvL] using this

lemma iterOp_nat_neg {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm) :
    ∀ (a b : Nat) (v : Fin h → W),
      Nat.repeat (applySemi σ Fm) a (Nat.repeat (applySemi σInv Vm) b v) =
        fun i => p ^ min a b * iterOp σ σInv Fm Vm ((a : Int) - (b : Int)) v i
  | 0, 0, v => by simp [Nat.repeat, iterOp]
  | 0, b + 1, v => by
    simp only [Nat.repeat, Nat.zero_min, pow_zero, one_mul]
    rfl
  | a + 1, 0, v => by
    simp only [Nat.repeat, Nat.min_zero, pow_zero, one_mul]
    rfl
  | a + 1, b + 1, v => by
    rw [repeat_succ_apply (applySemi σ Fm) a]
    change Nat.repeat (applySemi σ Fm) a
        (applySemi σ Fm (applySemi σInv Vm (Nat.repeat (applySemi σInv Vm) b v))) = _
    rw [hd.1 (Nat.repeat (applySemi σInv Vm) b v)]
    have hsm := iterOp_smul σ σInv h0 hadd hmul hinvR hinvL Fm Vm (Int.ofNat a) p
      (Nat.repeat (applySemi σInv Vm) b v)
    change iterOp σ σInv Fm Vm (Int.ofNat a) (fun i => p * Nat.repeat (applySemi σInv Vm) b v i) = _
    rw [hsm, iterAut_p σ σInv p hp hinvL]
    change (fun i => p * Nat.repeat (applySemi σ Fm) a (Nat.repeat (applySemi σInv Vm) b v) i) = _
    rw [iterOp_nat_neg σ σInv p h0 hadd hmul hinvR hinvL hp Fm Vm hd a b v]
    funext i
    rw [show ((a + 1 : Nat) : Int) - ((b + 1 : Nat) : Int) = (a : Int) - (b : Int) by omega]
    rw [show min (a + 1) (b + 1) = min a b + 1 by omega, pow_succ]
    ring

lemma iterOp_neg_nat {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm) :
    ∀ (a b : Nat) (v : Fin h → W),
      Nat.repeat (applySemi σInv Vm) a (Nat.repeat (applySemi σ Fm) b v) =
        fun i => p ^ min a b * iterOp σ σInv Fm Vm ((b : Int) - (a : Int)) v i
  | 0, 0, v => by simp [Nat.repeat, iterOp]
  | 0, b + 1, v => by
    simp only [Nat.repeat, Nat.zero_min, pow_zero, one_mul]
    rfl
  | a + 1, 0, v => by
    simp only [Nat.repeat, Nat.min_zero, pow_zero, one_mul]
    rfl
  | a + 1, b + 1, v => by
    rw [repeat_succ_apply (applySemi σInv Vm) a]
    change Nat.repeat (applySemi σInv Vm) a
        (applySemi σInv Vm (applySemi σ Fm (Nat.repeat (applySemi σ Fm) b v))) = _
    rw [hd.2 (Nat.repeat (applySemi σ Fm) b v)]
    have hsm := iterOp_smul σ σInv h0 hadd hmul hinvR hinvL Fm Vm (-(a : Int)) p
      (Nat.repeat (applySemi σ Fm) b v)
    have hiter : ∀ k w, Nat.repeat (applySemi σInv Vm) k w = iterOp σ σInv Fm Vm (-(k : Int)) w := by
      intro k w
      cases k with
      | zero => rfl
      | succ k' => rfl
    rw [hiter a, hsm, iterAut_p σ σInv p hp hinvL, ← hiter a]
    rw [iterOp_neg_nat σ σInv p h0 hadd hmul hinvR hinvL hp Fm Vm hd a b v]
    funext i
    rw [show ((b + 1 : Nat) : Int) - ((a + 1 : Nat) : Int) = (b : Int) - (a : Int) by omega]
    rw [show min (a + 1) (b + 1) = min a b + 1 by omega, pow_succ]
    ring

lemma iterOp_iterOp {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm)
    (m n : Int) (v : Fin h → W) :
    iterOp σ σInv Fm Vm m (iterOp σ σInv Fm Vm n v) =
      fun i => p ^ dOverlap m n * iterOp σ σInv Fm Vm (m + n) v i := by
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      have hov : dOverlap (Int.ofNat a) (Int.ofNat b) = 0 := by simp [dOverlap]; omega
      rw [hov, pow_zero]
      funext i
      simp only [one_mul]
      change Nat.repeat (applySemi σ Fm) a (Nat.repeat (applySemi σ Fm) b v) i =
        Nat.repeat (applySemi σ Fm) (a + b) v i
      rw [repeat_add]
    | negSucc b =>
      rw [dOverlap_nat_neg]
      change Nat.repeat (applySemi σ Fm) a (Nat.repeat (applySemi σInv Vm) (b + 1) v) = _
      rw [iterOp_nat_neg σ σInv p h0 hadd hmul hinvR hinvL hp Fm Vm hd a (b + 1) v]
      rfl
  | negSucc a =>
    cases n with
    | ofNat b =>
      rw [dOverlap_neg_nat]
      change Nat.repeat (applySemi σInv Vm) (a + 1) (Nat.repeat (applySemi σ Fm) b v) = _
      rw [iterOp_neg_nat σ σInv p h0 hadd hmul hinvR hinvL hp Fm Vm hd (a + 1) b v]
      funext i
      have hidx : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        change -(a + 1 : Int) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int)
        omega
      rw [hidx]
    | negSucc b =>
      have hov : dOverlap (Int.negSucc a) (Int.negSucc b) = 0 := by simp [dOverlap]; omega
      rw [hov, pow_zero]
      funext i
      simp only [one_mul]
      change Nat.repeat (applySemi σInv Vm) (a + 1) (Nat.repeat (applySemi σInv Vm) (b + 1) v) i = _
      rw [repeat_add, show Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) by omega]
      change Nat.repeat (applySemi σInv Vm) (a + 1 + (b + 1)) v i =
        Nat.repeat (applySemi σInv Vm) (a + b + 1 + 1) v i
      rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega]

def nodupInts : List Int → List Int
  | [] => []
  | k :: ks => if k ∈ nodupInts ks then nodupInts ks else k :: nodupInts ks

def NodupInts : List Int → Prop
  | [] => True
  | k :: ks => k ∉ ks ∧ NodupInts ks

lemma nodupInts_mem (k : Int) : ∀ l : List Int, k ∈ nodupInts l ↔ k ∈ l
  | [] => by simp [nodupInts]
  | x :: xs => by
    dsimp [nodupInts]
    by_cases hx : x ∈ nodupInts xs
    · rw [if_pos hx, nodupInts_mem k xs, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hk)
        · exact (nodupInts_mem k xs).1 hx
        · exact hk
    · rw [if_neg hx, List.mem_cons, List.mem_cons, nodupInts_mem k xs]

lemma nodupInts_nodup : ∀ l : List Int, NodupInts (nodupInts l)
  | [] => trivial
  | x :: xs => by
    dsimp [nodupInts]
    split_ifs with hx
    · exact nodupInts_nodup xs
    · exact ⟨hx, nodupInts_nodup xs⟩

def sumIntList {W : Type} [CommRing W] (f : Int → W) : List Int → W
  | [] => 0
  | k :: ks => f k + sumIntList f ks

lemma sumIntList_zero {W : Type} [CommRing W] : ∀ l : List Int, sumIntList (fun _ => (0 : W)) l = 0
  | [] => rfl
  | _ :: ks => by simp [sumIntList, sumIntList_zero ks]

lemma sumIntList_add {W : Type} [CommRing W] (f g : Int → W) :
    ∀ l : List Int, sumIntList (fun k => f k + g k) l = sumIntList f l + sumIntList g l
  | [] => by simp [sumIntList]
  | _ :: ks => by simp [sumIntList, sumIntList_add f g ks]; ring

lemma sumIntList_single {W : Type} [CommRing W] (m : Int) (c : W) :
    ∀ l : List Int, NodupInts l → m ∈ l →
      sumIntList (fun k => if m = k then c else 0) l = c
  | [], _, hm => by simp at hm
  | x :: xs, ⟨hnot, hnodup⟩, hm => by
    dsimp [sumIntList]
    rcases List.mem_cons.1 hm with rfl | hm'
    · have hz : sumIntList (fun k => if m = k then c else 0) xs = 0 := by
        have heq : ∀ l', m ∉ l' → sumIntList (fun k => if m = k then c else 0) l' = 0 := by
          intro l' hml'
          induction l' with
          | nil => rfl
          | cons y ys ihy =>
            dsimp [sumIntList]
            have hne : m ≠ y := fun h => hml' (by simp [h])
            rw [if_neg hne, zero_add]
            exact ihy (fun h => hml' (by simp [h]))
        exact heq xs hnot
      simp [hz]
    · have hne : m ≠ x := fun h => hnot (by simpa [h] using hm')
      rw [if_neg hne, zero_add, sumIntList_single m c xs hnodup hm']

lemma dAct_eq_sumIntList {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (Fm Vm : Fin h → Fin h → W) (v : Fin h → W) (i : Fin h)
    (S : List Int) (hnd : NodupInts S) :
    ∀ x : RawD W, (∀ t ∈ x, t.1 ∈ S) →
      dAct σ σInv Fm Vm x v i = sumIntList (fun k => dCoeff x k * iterOp σ σInv Fm Vm k v i) S
  | [], _ => by
    simp only [dAct, dCoeff, zero_mul]
    rw [sumIntList_zero]
  | (m, a) :: rest, hx => by
    have hm : m ∈ S := hx (m, a) (by simp)
    have hrest : ∀ t ∈ rest, t.1 ∈ S := fun t ht => hx t (by simp [ht])
    dsimp [dAct]
    rw [dAct_eq_sumIntList σ σInv Fm Vm v i S hnd rest hrest]
    have hsplit : (fun k => dCoeff ((m, a) :: rest) k * iterOp σ σInv Fm Vm k v i) =
        fun k => (if m = k then a * iterOp σ σInv Fm Vm m v i else 0) +
          dCoeff rest k * iterOp σ σInv Fm Vm k v i := by
      funext k
      dsimp [dCoeff]
      split_ifs with hmk
      · subst hmk; ring
      · ring
    rw [hsplit, sumIntList_add, sumIntList_single m (a * iterOp σ σInv Fm Vm m v i) S hnd hm]

lemma dAct_congr {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (Fm Vm : Fin h → Fin h → W)
    {x y : RawD W} (hxy : DEq x y) (v : Fin h → W) :
    dAct σ σInv Fm Vm x v = dAct σ σInv Fm Vm y v := by
  let S := nodupInts (x.map Prod.fst ++ y.map Prod.fst)
  have hnd : NodupInts S := nodupInts_nodup _
  have hx : ∀ t ∈ x, t.1 ∈ S := fun t ht =>
    (nodupInts_mem t.1 _).2 (List.mem_append_left _ (List.mem_map_of_mem ht))
  have hy : ∀ t ∈ y, t.1 ∈ S := fun t ht =>
    (nodupInts_mem t.1 _).2 (List.mem_append_right _ (List.mem_map_of_mem ht))
  funext i
  rw [dAct_eq_sumIntList σ σInv Fm Vm v i S hnd x hx]
  rw [dAct_eq_sumIntList σ σInv Fm Vm v i S hnd y hy]
  congr 1
  funext k
  rw [hxy k]

lemma dAct_append {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (Fm Vm : Fin h → Fin h → W) (x y : RawD W) (v : Fin h → W) (i : Fin h) :
    dAct σ σInv Fm Vm (x ++ y) v i = dAct σ σInv Fm Vm x v i + dAct σ σInv Fm Vm y v i := by
  induction x with
  | nil => simp [dAct]
  | cons t rest ih =>
    rcases t with ⟨k, a⟩
    simp [dAct, ih, add_assoc]

lemma dAct_dMul {W : Type} [CommRing W] {h : Nat}
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hadd : ∀ a b, σ (a + b) = σ a + σ b) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (Fm Vm : Fin h → Fin h → W) (hd : IsDieudonneMat σ σInv p Fm Vm)
    (x y : RawD W) (v : Fin h → W) :
    dAct σ σInv Fm Vm (dMul σ σInv p x y) v = dAct σ σInv Fm Vm x (dAct σ σInv Fm Vm y v) := by
  have hsingle : ∀ (m : Int) (a : W) (y' : RawD W),
      dAct σ σInv Fm Vm (y'.map (fun t₂ =>
        (m + t₂.1, p ^ dOverlap m t₂.1 * a * iterAut σ σInv m t₂.2))) v =
      fun i => a * iterOp σ σInv Fm Vm m (dAct σ σInv Fm Vm y' v) i := by
    intro m a y'
    induction y' with
    | nil =>
      funext i
      simp [dAct, iterOp_zero_vec σ σInv h0 hinvL]
    | cons t₂ rest ih =>
      rcases t₂ with ⟨n, b⟩
      funext i
      change (p ^ dOverlap m n * a * iterAut σ σInv m b) * iterOp σ σInv Fm Vm (m + n) v i +
          dAct σ σInv Fm Vm (rest.map _) v i =
        a * iterOp σ σInv Fm Vm m (fun j => b * iterOp σ σInv Fm Vm n v j + dAct σ σInv Fm Vm rest v j) i
      rw [ih]
      rw [iterOp_add_smul σ σInv h0 hadd hmul hinvR hinvL Fm Vm m b]
      rw [iterOp_iterOp σ σInv p h0 hadd hmul hinvR hinvL hp Fm Vm hd m n v]
      ring
  induction x with
  | nil =>
    funext i
    simp [dMul, dAct]
  | cons t₁ rest ih =>
    rcases t₁ with ⟨m, a⟩
    funext i
    change dAct σ σInv Fm Vm (y.map _ ++ dMul σ σInv p rest y) v i =
      a * iterOp σ σInv Fm Vm m (dAct σ σInv Fm Vm y v) i + dAct σ σInv Fm Vm rest (dAct σ σInv Fm Vm y v) i
    rw [dAct_append, hsingle m a y, ih]

-- Part 4 lemmas: Honda module and separation

lemma honda_apply_F {W : Type} [CommRing W]
    (σ : W → W) (h0 : σ 0 = 0) (p : W) (h : Nat) (hh : 1 ≤ h)
    (v : Fin h → W) (i : Fin h) :
    applySemi σ (hondaFMat p h) v i =
      if hi : i.val = 0 then p * σ (v ⟨h - 1, by omega⟩)
      else σ (v ⟨i.val - 1, by omega⟩) := by
  unfold applySemi
  by_cases hi : i.val = 0
  · rw [dif_pos hi]
    let k : Fin h := ⟨h - 1, by omega⟩
    have heq :
        finSum h (fun j => if hj : j < h then hondaFMat p h i ⟨j, hj⟩ * σ (v ⟨j, hj⟩) else 0) =
        finSum h (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = k then p * σ (v ⟨j, hj⟩) else 0) else 0) := by
      apply finSum_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj]
      unfold hondaFMat
      have hj1 : j + 1 = i.val → False := by omega
      by_cases hjk : (⟨j, hj⟩ : Fin h) = k
      · have hjval : j = h - 1 := congrArg Fin.val hjk
        have hcond : i.val = 0 ∧ j + 1 = h := ⟨hi, by omega⟩
        rw [if_pos hcond, if_pos hjk]
      · have hne : ¬ (i.val = 0 ∧ j + 1 = h) := by
          intro hc
          apply hjk
          exact Fin.ext (by dsimp [k]; omega)
        rw [if_neg hne, if_neg hj1, zero_mul, if_neg hjk]
    rw [heq, finSum_single h k (fun x => p * σ (v x))]
  · rw [dif_neg hi]
    let k : Fin h := ⟨i.val - 1, by omega⟩
    have heq :
        finSum h (fun j => if hj : j < h then hondaFMat p h i ⟨j, hj⟩ * σ (v ⟨j, hj⟩) else 0) =
        finSum h (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = k then σ (v ⟨j, hj⟩) else 0) else 0) := by
      apply finSum_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj]
      unfold hondaFMat
      have hne0 : ¬ (i.val = 0 ∧ j + 1 = h) := fun hc => hi hc.1
      rw [if_neg hne0]
      by_cases hjk : (⟨j, hj⟩ : Fin h) = k
      · have hjval : j = i.val - 1 := congrArg Fin.val hjk
        have hcond : j + 1 = i.val := by omega
        rw [if_pos hcond, one_mul, if_pos hjk]
      · have hcond : j + 1 ≠ i.val := by
          intro hc
          apply hjk
          exact Fin.ext (by dsimp [k]; omega)
        rw [if_neg hcond, zero_mul, if_neg hjk]
    rw [heq, finSum_single h k (fun x => σ (v x))]

lemma honda_apply_V {W : Type} [CommRing W]
    (σInv : W → W) (p : W) (h : Nat) (hh : 1 ≤ h)
    (v : Fin h → W) (i : Fin h) :
    applySemi σInv (hondaVMat p h) v i =
      if hi : i.val + 1 = h then σInv (v ⟨0, hh⟩)
      else p * σInv (v ⟨i.val + 1, by omega⟩) := by
  unfold applySemi
  by_cases hi : i.val + 1 = h
  · rw [dif_pos hi]
    let k : Fin h := ⟨0, hh⟩
    have heq :
        finSum h (fun j => if hj : j < h then hondaVMat p h i ⟨j, hj⟩ * σInv (v ⟨j, hj⟩) else 0) =
        finSum h (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = k then σInv (v ⟨j, hj⟩) else 0) else 0) := by
      apply finSum_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj]
      unfold hondaVMat
      have hne1 : i.val + 1 ≠ j := by omega
      by_cases hjk : (⟨j, hj⟩ : Fin h) = k
      · have hjval : j = 0 := congrArg Fin.val hjk
        have hcond : i.val + 1 = h ∧ j = 0 := ⟨hi, hjval⟩
        rw [if_pos hcond, one_mul, if_pos hjk]
      · have hcond : ¬ (i.val + 1 = h ∧ j = 0) := by
          intro hc
          apply hjk
          exact Fin.ext hc.2
        rw [if_neg hcond, if_neg hne1, zero_mul, if_neg hjk]
    rw [heq, finSum_single h k (fun x => σInv (v x))]
  · rw [dif_neg hi]
    let k : Fin h := ⟨i.val + 1, by omega⟩
    have heq :
        finSum h (fun j => if hj : j < h then hondaVMat p h i ⟨j, hj⟩ * σInv (v ⟨j, hj⟩) else 0) =
        finSum h (fun j => if hj : j < h then (if (⟨j, hj⟩ : Fin h) = k then p * σInv (v ⟨j, hj⟩) else 0) else 0) := by
      apply finSum_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj]
      unfold hondaVMat
      have hne0 : ¬ (i.val + 1 = h ∧ j = 0) := fun hc => hi hc.1
      rw [if_neg hne0]
      by_cases hjk : (⟨j, hj⟩ : Fin h) = k
      · have hjval : j = i.val + 1 := congrArg Fin.val hjk
        have hcond : i.val + 1 = j := hjval.symm
        rw [if_pos hcond, if_pos hjk]
      · have hcond : i.val + 1 ≠ j := by
          intro hc
          apply hjk
          exact Fin.ext hc.symm
        rw [if_neg hcond, zero_mul, if_neg hjk]
    rw [heq, finSum_single h k (fun x => p * σInv (v x))]

lemma honda_isDieudonne {W : Type} [CommRing W]
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hinvR : ∀ a, σ (σInv a) = a) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p)
    (h : Nat) (hh : 1 ≤ h) :
    IsDieudonneMat σ σInv p (hondaFMat p h) (hondaVMat p h) := by
  have h0i := σInv_zero σ σInv h0 hinvL
  have hmuli := σInv_mul σ σInv hmul hinvR hinvL
  have hpi := σInv_p σ σInv p hp hinvL
  constructor
  · intro v
    funext i
    rw [honda_apply_F σ h0 p h hh _ i]
    by_cases hi : i.val = 0
    · rw [dif_pos hi, honda_apply_V σInv p h hh v ⟨h - 1, by omega⟩]
      have hlast : (h - 1) + 1 = h := by omega
      rw [dif_pos hlast, hinvR]
      have hi0 : (⟨0, hh⟩ : Fin h) = i := Fin.ext hi.symm
      rw [hi0]
    · rw [dif_neg hi, honda_apply_V σInv p h hh v ⟨i.val - 1, by omega⟩]
      have hnotlast : (i.val - 1) + 1 ≠ h := by omega
      rw [dif_neg hnotlast, hmul, hp, hinvR]
      have hii : (⟨i.val - 1 + 1, by omega⟩ : Fin h) = i := Fin.ext (by dsimp; omega)
      rw [hii]
  · intro v
    funext i
    rw [honda_apply_V σInv p h hh _ i]
    by_cases hi : i.val + 1 = h
    · rw [dif_pos hi, honda_apply_F σ h0 p h hh v ⟨0, hh⟩]
      rw [dif_pos rfl, hmuli, hpi, hinvL]
      have hil : (⟨h - 1, by omega⟩ : Fin h) = i := Fin.ext (by dsimp; omega)
      rw [hil]
    · rw [dif_neg hi, honda_apply_F σ h0 p h hh v ⟨i.val + 1, by omega⟩]
      have hne0 : i.val + 1 ≠ 0 := by omega
      rw [dif_neg hne0, hinvL]
      have hii : (⟨i.val + 1 - 1, by omega⟩ : Fin h) = i := Fin.ext rfl
      rw [hii]

lemma honda2_self_dual {W : Type} [CommRing W]
    (σ σInv : W → W) (p : W)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) (hinvL : ∀ a, σInv (σ a) = a) (hp : σ p = p) :
    ∃ Φ : (Fin 2 → W) → (Fin 2 → W),
      (∀ u, Φ (Φ u) = u) ∧
      (∀ a u v i, Φ (fun j => a * u j + v j) i = a * Φ u i + Φ v i) ∧
      (∀ u, Φ (applySemi σ (dualFMat σ (hondaVMat p 2)) u) = applySemi σ (hondaFMat p 2) (Φ u)) ∧
      (∀ u, Φ (applySemi σInv (dualVMat σInv (hondaFMat p 2)) u) = applySemi σInv (hondaVMat p 2) (Φ u)) := by
  have h0i := σInv_zero σ σInv h0 hinvL
  have h1i := σInv_one σ σInv h1 hinvL
  have hpi := σInv_p σ σInv p hp hinvL
  let Φ : (Fin 2 → W) → (Fin 2 → W) := fun u i =>
    if i.val = 0 then u ⟨1, by omega⟩ else u ⟨0, by omega⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro u
    funext i
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega
  · intro a u v i
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega
  · intro u
    funext i
    rcases i with ⟨_ | _ | n, hn⟩
    · simp only [Φ, applySemi, finSum, dualFMat, hondaVMat, hondaFMat]
      simp [h0, h1, hp]
    · simp only [Φ, applySemi, finSum, dualFMat, hondaVMat, hondaFMat]
      simp [h0, h1, hp]
    · omega
  · intro u
    funext i
    rcases i with ⟨_ | _ | n, hn⟩
    · simp only [Φ, applySemi, finSum, dualVMat, hondaFMat, hondaVMat]
      simp [h0i, h1i, hpi]
    · simp only [Φ, applySemi, finSum, dualVMat, hondaFMat, hondaVMat]
      simp [h0i, h1i, hpi]
    · omega

lemma honda1_not_self_dual {W : Type} [CommRing W]
    (σ : W → W) (p : W)
    (h1 : σ 1 = 1) (hmul : ∀ a b, σ (a * b) = σ a * σ b)
    (hnp : ¬ ∃ q : W, p * q = 1) :
    ¬ ∃ Φ Ψ : (Fin 1 → W) → (Fin 1 → W),
      (∀ u, Φ (Ψ u) = u) ∧
      (∀ a u i, Φ (fun j => a * u j) i = a * Φ u i) ∧
      (∀ u, Φ (applySemi σ (hondaFMat p 1) u) =
        applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ u)) := by
  rintro ⟨Φ, Ψ, hΦΨ, hlin, hF⟩
  let z0 : Fin 1 := ⟨0, by omega⟩
  let e : Fin 1 → W := fun _ => 1
  let c : W := Φ e z0
  let d : W := Ψ e z0
  have hscale : ∀ u : Fin 1 → W, Φ u z0 = u z0 * c := by
    intro u
    have hu : u = fun j => u z0 * e j := by
      funext j
      rcases j with ⟨_ | n, hn⟩
      · simp [e, z0]
      · omega
    calc Φ u z0 = Φ (fun j => u z0 * e j) z0 := by rw [← hu]
      _ = u z0 * Φ e z0 := hlin (u z0) e z0
  have hdc : d * c = 1 := by
    have h1' := congrFun (hΦΨ e) z0
    rw [hscale (Ψ e)] at h1'
    simpa [e, d] using h1'
  have hFe := congrFun (hF e) z0
  have hlhs : applySemi σ (hondaFMat p 1) e = fun _ => p := by
    funext i
    rcases i with ⟨_ | n, hn⟩
    · simp [applySemi, finSum, hondaFMat, e, h1]
    · omega
  have hrhs : applySemi σ (dualFMat σ (hondaVMat p 1)) (Φ e) z0 = σ c := by
    simp [applySemi, finSum, dualFMat, hondaVMat, h1, c, z0]
  rw [hlhs, hscale (fun _ => p), hrhs] at hFe
  apply hnp
  refine ⟨c * σ d, ?_⟩
  calc p * (c * σ d) = (p * c) * σ d := by ring
    _ = σ c * σ d := by rw [hFe]
    _ = σ (c * d) := (hmul c d).symm
    _ = σ 1 := by rw [mul_comm c d, hdc]
    _ = 1 := h1

-- Part 4c witness

lemma part4c_witness :
    ∃ (W : Type) (_ : CommRing W) (σ σInv : W → W) (p a : W),
      σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ x y, σ (x * y) = σ x * σ y) ∧
      (∀ x, σ (σInv x) = x) ∧ (∀ x, σInv (σ x) = x) ∧ σ p = p ∧
      (¬ ∃ q : W, p * q = 1) ∧
      ¬ DEq (dMul σ σInv p (dF W) (dScalar a)) (dMul σ σInv p (dScalar a) (dF W)) := by
  let σ : Int × Int → Int × Int := fun x => (x.2, x.1)
  refine ⟨Int × Int, inferInstance, σ, σ, (0, 0), (1, 0), rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro x y; rfl
  · intro x y; rfl
  · intro x; rfl
  · intro x; rfl
  · rintro ⟨q, hq⟩
    have hfst := congrArg Prod.fst hq
    simp at hfst
  · intro hdeq
    have hk := hdeq 1
    simp [dMul, dF, dScalar, dCoeff, dOverlap, iterAut, Nat.repeat, σ] at hk

end OMA.P_mo_230262

theorem OMA.solution : type_of% @OMA.S_mo_230262.main := by
  refine ⟨?_, ?_, OMA.P_mo_230262.part4c_witness⟩
  · intro R _ p hp a γ
    exact ⟨OMA.P_mo_230262.part1_fv p hp γ,
           OMA.P_mo_230262.part1_fh p hp a γ,
           OMA.P_mo_230262.part1_hv p hp a γ⟩
  · intro W _ σ σInv p h0 h1 hadd hmul hinvR hinvL hp
    have h0i := OMA.P_mo_230262.σInv_zero σ σInv h0 hinvL
    have h1i := OMA.P_mo_230262.σInv_one σ σInv h1 hinvL
    have haddi := OMA.P_mo_230262.σInv_add σ σInv hadd hinvR hinvL
    have hmuli := OMA.P_mo_230262.σInv_mul σ σInv hmul hinvR hinvL
    have hpi := OMA.P_mo_230262.σInv_p σ σInv p hp hinvL
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_230262.DEq_dMul_assoc σ σInv p h1 hmul hinvR hinvL hp
    · intro x
      exact ⟨fun k => by rw [OMA.P_mo_230262.dMul_one_left],
             fun k => by rw [OMA.P_mo_230262.dMul_one_right σ σInv p h1 hinvL]⟩
    · exact OMA.P_mo_230262.DEq_dMul_append_right σ σInv p
    · intro x y z k
      rw [dAdd, OMA.P_mo_230262.dMul_append_left, OMA.P_mo_230262.dCoeff_append,
        dAdd, OMA.P_mo_230262.dCoeff_append]
    · intro a k
      simp [dMul, dF, dScalar, dOverlap, iterAut, dCoeff, Nat.repeat]
    · intro a k
      simp [dMul, dV, dScalar, dOverlap, dCoeff]
      rw [show (-1 : Int) = Int.negSucc 0 from rfl]
      simp [iterAut, Nat.repeat, hinvL]
    · intro k
      simp [dMul, dF, dV, dScalar, dOverlap, iterAut, dCoeff, Nat.repeat, h1]
    · intro k
      simp [dMul, dV, dF, dScalar, dOverlap, dCoeff]
      rw [show (-1 : Int) = Int.negSucc 0 from rfl]
      simp [iterAut, Nat.repeat, h1i]
    · intro x k
      rw [OMA.P_mo_230262.dTau_dTau σ σInv hinvR hinvL]
    · intro x y k
      simp [dTau, dAdd]
    · exact OMA.P_mo_230262.DEq_dTau_dMul σ σInv p h1 hmul hinvR hinvL hp
    · intro a k
      simp [dTau, dScalar, iterAut, Nat.repeat]
    · intro k
      simp [dTau, dF, dV]
      rw [show (-1 : Int) = Int.negSucc 0 from rfl]
      simp [iterAut, Nat.repeat, h1i]
    · intro k
      simp [dTau, dV, dF, iterAut, Nat.repeat, h1]
    · intro h Fm Vm hd
      refine ⟨OMA.P_mo_230262.dual_isDieudonne σ σInv p h0 hadd hmul hinvR hinvL Fm Vm hd,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext i j; simp [dualFMat, dualVMat, hinvR]
      · funext i j; simp [dualVMat, dualFMat, hinvL]
      · intro u v
        exact OMA.P_mo_230262.stdPairing_adjoint_gen σ σInv Vm h0 hadd hmul hinvR u v
      · intro u v
        exact OMA.P_mo_230262.stdPairing_adjoint_gen σInv σ Fm h0i haddi hmuli hinvL u v
      · intro x y hxy v
        exact OMA.P_mo_230262.dAct_congr σ σInv Fm Vm hxy v
      · intro v; rfl
      · intro v
        funext i
        simp [dOne, dAct, iterOp, Nat.repeat]
      · exact OMA.P_mo_230262.dAct_dMul σ σInv p h0 h1 hadd hmul hinvR hinvL hp Fm Vm hd
    · exact OMA.P_mo_230262.honda_isDieudonne σ σInv p h0 hmul hinvR hinvL hp
    · exact OMA.P_mo_230262.honda2_self_dual σ σInv p h0 h1 hinvL hp
    · exact OMA.P_mo_230262.honda1_not_self_dual σ p h1 hmul
