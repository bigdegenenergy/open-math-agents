import OMAStatements.S_mo_262090
import Mathlib

open OMA.S_mo_262090

namespace OMA.P_mo_262090

variable {K : CommQRing}

theorem finSum_map {α β : Type} {z : α} {add : α → α → α} {z' : β} {add' : β → β → β}
    (f : α → β) (hz : f z = z') (ha : ∀ a b, f (add a b) = add' (f a) (f b)) :
    ∀ {n : Nat} (g : Fin n → α), f (finSum z add g) = finSum z' add' (fun i => f (g i))
  | 0, _ => hz
  | n + 1, g => by
    simp only [finSum]
    rw [ha, finSum_map f hz ha]

theorem finSum_const {α : Type} (z : α) (add : α → α → α) (h1 : ∀ a, add z a = a) :
    ∀ {n : Nat} (g : Fin n → α), (∀ i, g i = z) → finSum z add g = z
  | 0, _, _ => rfl
  | n + 1, g, h => by
    simp only [finSum]
    rw [finSum_const z add h1 (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _), h, h1]

theorem finSum_single {α : Type} (z : α) (add : α → α → α) (h1 : ∀ a, add z a = a)
    (h2 : ∀ a, add a z = a) :
    ∀ {n : Nat} (g : Fin n → α) (j : Nat) (hj : j < n),
      (∀ i : Fin n, i.val ≠ j → g i = z) → finSum z add g = g ⟨j, hj⟩
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, g, j, hj, h => by
    simp only [finSum]
    by_cases hjn : j = n
    · rw [finSum_const z add h1 (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => h _ (by show i.val ≠ j; have := i.isLt; omega)), h1]
      subst hjn
      rfl
    · rw [finSum_single z add h1 h2 (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) j
        (by omega) (fun i hi => h _ hi), h ⟨n, Nat.lt_succ_self n⟩ (fun e => hjn e.symm)]
      exact h2 _

theorem K_add_zero (a : K.carrier) : K.add a K.zero = a := by rw [K.add_comm, K.zero_add]

theorem K_cancel {x : K.carrier} (h : K.add x x = x) : x = K.zero := by
  have h2 : K.add (K.add x x) (K.neg x) = K.add x (K.neg x) := by rw [h]
  rw [K.add_assoc, K.add_neg, K_add_zero] at h2
  exact h2

theorem K_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero :=
  K_cancel (by rw [K.mul_comm, ← K.left_distrib, K.zero_add])

theorem K_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact K_zero_mul a

theorem A_add_zero (A : CommKAlg K) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem A_cancel (A : CommKAlg K) {x : A.carrier} (h : A.add x x = x) : x = A.zero := by
  have h2 : A.add (A.add x x) (A.neg x) = A.add x (A.neg x) := by rw [h]
  rw [A.add_assoc, A.add_neg, A_add_zero] at h2
  exact h2

theorem A_zero_mul (A : CommKAlg K) (a : A.carrier) : A.mul A.zero a = A.zero :=
  A_cancel A (by rw [A.mul_comm, ← A.left_distrib, A.zero_add])

theorem A_mul_zero (A : CommKAlg K) (a : A.carrier) : A.mul a A.zero = A.zero := by
  rw [A.mul_comm]; exact A_zero_mul A a

theorem A_mul_one (A : CommKAlg K) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

theorem A_smul_zero (A : CommKAlg K) (r : K.carrier) : A.smul r A.zero = A.zero :=
  A_cancel A (by rw [← A.smul_add_right, A.zero_add])

theorem ksum_single {n : Nat} (g : Fin n → K.carrier) (j : Nat) (hj : j < n)
    (h : ∀ i : Fin n, i.val ≠ j → g i = K.zero) : finSum K.zero K.add g = g ⟨j, hj⟩ :=
  finSum_single K.zero K.add K.zero_add K_add_zero g j hj h

theorem asum_single (A : CommKAlg K) {n : Nat} (g : Fin n → A.carrier) (j : Nat) (hj : j < n)
    (h : ∀ i : Fin n, i.val ≠ j → g i = A.zero) : finSum A.zero A.add g = g ⟨j, hj⟩ :=
  finSum_single A.zero A.add A.zero_add (A_add_zero A) g j hj h

theorem tAdd_zero_left {A : CommKAlg K} {W : WeilAlg K} (u : TensorElem A W) :
    tensorAdd (tensorZero : TensorElem A W) u = u := funext fun l => A.zero_add (u l)

theorem tAdd_zero_right {A : CommKAlg K} {W : WeilAlg K} (u : TensorElem A W) :
    tensorAdd u (tensorZero : TensorElem A W) = u := funext fun l => A_add_zero A (u l)

theorem tsum_single {A : CommKAlg K} {W : WeilAlg K} {n : Nat} (g : Fin n → TensorElem A W)
    (j : Nat) (hj : j < n) (h : ∀ i : Fin n, i.val ≠ j → g i = tensorZero) :
    finSum tensorZero tensorAdd g = g ⟨j, hj⟩ :=
  finSum_single tensorZero tensorAdd tAdd_zero_left tAdd_zero_right g j hj h

theorem triv_val (i : Fin ((trivialWeil K).dim + 1)) : i.val = 0 :=
  Nat.le_zero.mp (Nat.le_of_lt_succ i.isLt)

theorem invFact_zero : K.invFact 0 = K.one := by
  have h : K.mul (K.add K.zero K.one) (K.invPos 1 Nat.zero_lt_one) = K.one :=
    K.mul_invPos 1 Nat.zero_lt_one
  rw [K.zero_add, K.one_mul] at h
  exact h

theorem unitL (W : WeilAlg K) (j l : Fin (W.dim + 1)) (h : j.val = l.val) :
    W.mulCoeff ⟨0, Nat.zero_lt_succ _⟩ j l = K.one := by rw [W.unit_left, if_pos h]

theorem unitL0 (W : WeilAlg K) (j l : Fin (W.dim + 1)) (h : j.val ≠ l.val) :
    W.mulCoeff ⟨0, Nat.zero_lt_succ _⟩ j l = K.zero := by rw [W.unit_left, if_neg h]

theorem tensorOfBase_zero {A : CommKAlg K} {W : WeilAlg K} (a : A.carrier) (h : 0 < W.dim + 1) :
    (tensorOfBase a : TensorElem A W) ⟨0, h⟩ = a := if_pos rfl

theorem tensorOfBase_ne {A : CommKAlg K} {W : WeilAlg K} (a : A.carrier) {i : Fin (W.dim + 1)}
    (h : i.val ≠ 0) : (tensorOfBase a : TensorElem A W) i = A.zero := if_neg h

theorem tensorOfBase_apply {A : CommKAlg K} {W : WeilAlg K} (a : A.carrier) (l : Fin (W.dim + 1)) :
    (tensorOfBase a : TensorElem A W) l = if l.val = 0 then a else A.zero := rfl

theorem eval_finSum {A : CommKAlg K} {W : WeilAlg K} {n : Nat} (g : Fin n → TensorElem A W)
    (l : Fin (W.dim + 1)) :
    (finSum tensorZero tensorAdd g) l = finSum A.zero A.add (fun i => g i l) :=
  finSum_map (z := (tensorZero : TensorElem A W)) (add := tensorAdd) (z' := A.zero) (add' := A.add)
    (fun u : TensorElem A W => u l) rfl (fun _ _ => rfl) g

theorem tensorMul_ofBase_left {A : CommKAlg K} {W : WeilAlg K} (a : A.carrier) (v : TensorElem A W) :
    tensorMul (tensorOfBase a : TensorElem A W) v = fun l => A.mul a (v l) := by
  funext l
  show finSum A.zero A.add (fun i => finSum A.zero A.add (fun j =>
    A.smul (W.mulCoeff i j l) (A.mul (tensorOfBase a i) (v j)))) = A.mul a (v l)
  rw [asum_single A _ 0 (Nat.zero_lt_succ _)]
  · rw [asum_single A _ l.val l.isLt]
    · rw [tensorOfBase_zero, unitL W ⟨l.val, l.isLt⟩ l rfl, A.smul_one]
    · intro j hj
      rw [unitL0 W j l hj, A.smul_zero]
  · intro i hi
    apply finSum_const _ _ A.zero_add
    intro j
    rw [tensorOfBase_ne a hi, A_zero_mul, A_smul_zero]

theorem tensorMul_ofBase_right {A : CommKAlg K} {W : WeilAlg K} (u : TensorElem A W) (a : A.carrier) :
    tensorMul u (tensorOfBase a : TensorElem A W) = fun l => A.mul (u l) a := by
  funext l
  show finSum A.zero A.add (fun i => finSum A.zero A.add (fun j =>
    A.smul (W.mulCoeff i j l) (A.mul (u i) (tensorOfBase a j)))) = A.mul (u l) a
  rw [asum_single A _ l.val l.isLt]
  · rw [asum_single A _ 0 (Nat.zero_lt_succ _)]
    · rw [tensorOfBase_zero, W.comm, unitL W ⟨l.val, l.isLt⟩ l rfl, A.smul_one]
    · intro j hj
      rw [tensorOfBase_ne a hj, A_mul_zero, A_smul_zero]
  · intro i hi
    rw [asum_single A _ 0 (Nat.zero_lt_succ _)]
    · rw [tensorOfBase_zero, W.comm, unitL0 W i l hi, A.smul_zero]
    · intro j hj
      rw [tensorOfBase_ne a hj, A_mul_zero, A_smul_zero]

theorem tensorMul_zero_left {A : CommKAlg K} {W : WeilAlg K} (v : TensorElem A W) :
    tensorMul (tensorZero : TensorElem A W) v = tensorZero := by
  funext l
  show finSum A.zero A.add (fun i => finSum A.zero A.add (fun j =>
    A.smul (W.mulCoeff i j l) (A.mul A.zero (v j)))) = A.zero
  apply finSum_const _ _ A.zero_add
  intro i
  apply finSum_const _ _ A.zero_add
  intro j
  rw [A_zero_mul, A_smul_zero]

theorem mbt_finSum {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b)) {n : Nat}
    (g : Fin n → TensorElem A W) :
    mapBaseTensor f (finSum tensorZero tensorAdd g) =
      finSum tensorZero tensorAdd (fun i => mapBaseTensor f (g i)) :=
  finSum_map (z := (tensorZero : TensorElem A W)) (add := tensorAdd)
    (z' := (tensorZero : TensorElem B W)) (add' := tensorAdd)
    (mapBaseTensor f) (funext fun _ => hz) (fun _ _ => funext fun _ => ha _ _) g

theorem mbt_smulK {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hs : ∀ r a, f (A.smul r a) = B.smul r (f a)) (r : K.carrier) (u : TensorElem A W) :
    mapBaseTensor f (tensorSmulK r u) = tensorSmulK r (mapBaseTensor f u) :=
  funext fun l => hs r (u l)

theorem mbt_ofBase {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hz : f A.zero = B.zero) (a : A.carrier) :
    mapBaseTensor f (tensorOfBase a : TensorElem A W) = tensorOfBase (f a) := by
  funext l
  show f (if l.val = 0 then a else A.zero) = (if l.val = 0 then f a else B.zero)
  by_cases hl : l.val = 0
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, hz]

theorem mbt_tzero {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hz : f A.zero = B.zero) : mapBaseTensor f (tensorZero : TensorElem A W) = tensorZero :=
  funext fun _ => hz

theorem mbt_mul_hom {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (hm : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)) (hs : ∀ r a, f (A.smul r a) = B.smul r (f a))
    (u v : TensorElem A W) :
    mapBaseTensor f (tensorMul u v) = tensorMul (mapBaseTensor f u) (mapBaseTensor f v) := by
  funext l
  simp only [mapBaseTensor, tensorMul, finSum_map f hz ha, hs, hm]

theorem mbt_mul_lin_right {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (p : B.carrier → A.carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (hs : ∀ r a, f (A.smul r a) = B.smul r (f a)) (hm : ∀ a b, f (A.mul a (p b)) = B.mul (f a) b)
    (u : TensorElem A W) (v : TensorElem B W) :
    mapBaseTensor f (tensorMul u (mapBaseTensor p v)) = tensorMul (mapBaseTensor f u) v := by
  funext l
  simp only [mapBaseTensor, tensorMul, finSum_map f hz ha, hs, hm]

theorem mbt_mul_lin_left {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (p : B.carrier → A.carrier)
    (hz : f A.zero = B.zero) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (hs : ∀ r a, f (A.smul r a) = B.smul r (f a)) (hm : ∀ a b, f (A.mul (p a) b) = B.mul a (f b))
    (u : TensorElem B W) (v : TensorElem A W) :
    mapBaseTensor f (tensorMul (mapBaseTensor p u) v) = tensorMul u (mapBaseTensor f v) := by
  funext l
  simp only [mapBaseTensor, tensorMul, finSum_map f hz ha, hs, hm]

theorem mbt_pow {A B : CommKAlg K} {W : WeilAlg K} (f : A.carrier → B.carrier)
    (hz : f A.zero = B.zero) (h1 : f A.one = B.one) (ha : ∀ a b, f (A.add a b) = B.add (f a) (f b))
    (hm : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)) (hs : ∀ r a, f (A.smul r a) = B.smul r (f a))
    (u : TensorElem A W) : ∀ k, mapBaseTensor f (tensorPow u k) = tensorPow (mapBaseTensor f u) k
  | 0 => by
    show mapBaseTensor f (tensorOfBase A.one) = tensorOfBase B.one
    rw [mbt_ofBase f hz, h1]
  | k + 1 => by
    show mapBaseTensor f (tensorMul u (tensorPow u k)) =
      tensorMul (mapBaseTensor f u) (tensorPow (mapBaseTensor f u) k)
    rw [mbt_mul_hom f hz ha hm hs, mbt_pow f hz h1 ha hm hs u k]

theorem taylor_zero {A B : CommKAlg K} {W : WeilAlg K} (hstar : A.carrier → B.carrier) (V : KDeriv A)
    (a : A.carrier) : taylorExpand hstar V (tensorZero : TensorElem B W) a = tensorOfBase (hstar a) := by
  unfold taylorExpand
  rw [tsum_single _ 0 (Nat.zero_lt_succ _)]
  · show tensorSmulK (K.invFact 0) (tensorMul (tensorOfBase (hstar a)) (tensorOfBase B.one)) =
      tensorOfBase (hstar a)
    rw [tensorMul_ofBase_left, invFact_zero]
    funext l
    show B.smul K.one (B.mul (hstar a) (tensorOfBase B.one l)) = tensorOfBase (hstar a) l
    rw [B.smul_one, tensorOfBase_apply, tensorOfBase_apply]
    by_cases hl : l.val = 0
    · rw [if_pos hl, if_pos hl, A_mul_one]
    · rw [if_neg hl, if_neg hl, A_mul_zero]
  · intro i hi
    obtain ⟨_ | k, hk⟩ := i
    · exact absurd rfl hi
    · show tensorSmulK (K.invFact (k + 1)) (tensorMul (tensorOfBase (hstar (V.iter (k + 1) a)))
        (tensorMul tensorZero (tensorPow tensorZero k))) = tensorZero
      rw [tensorMul_zero_left, tensorMul_ofBase_left]
      funext l
      show B.smul (K.invFact (k + 1)) (B.mul (hstar (V.iter (k + 1) a)) B.zero) = B.zero
      rw [A_mul_zero, A_smul_zero]

def zeroDeriv (A : CommKAlg K) : KDeriv A where
  deriv := fun _ => A.zero
  deriv_zero := rfl
  deriv_add := fun _ _ => (A.zero_add A.zero).symm
  deriv_smul := fun r _ => (A_smul_zero A r).symm
  deriv_mul := fun a b => by
    show A.zero = A.add (A.mul A.zero b) (A.mul a A.zero)
    rw [A_zero_mul, A_mul_zero, A.zero_add]

def zeroHoriz (S : SmoothIntSystem K) (N : S.Man) : HorizDeriv S N where
  base := zeroDeriv _
  liftM := zeroDeriv _
  leibniz := fun _ => (S.intM_zero N).symm

def unitHom (W : WeilAlg K) : WeilHom (trivialWeil K) W where
  mat := fun _ j => if j.val = 0 then K.one else K.zero
  map_one := fun _ => rfl
  map_mul := by
    intro i₁ i₂ l
    rw [ksum_single _ 0 (Nat.zero_lt_succ _)]
    · rw [ksum_single _ 0 (Nat.zero_lt_succ _)]
      · rw [ksum_single _ 0 (Nat.zero_lt_succ _)]
        · show K.mul K.one (if l.val = 0 then K.one else K.zero) =
            K.mul (K.mul K.one K.one) (W.mulCoeff ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ l)
          rw [W.unit_left]
          simp only [K.one_mul]
          exact if_congr eq_comm rfl rfl
        · intro q hq
          show K.mul (K.mul _ (if q.val = 0 then K.one else K.zero)) _ = K.zero
          rw [if_neg hq, K_mul_zero, K_zero_mul]
      · intro p hp
        apply finSum_const _ _ K.zero_add
        intro q
        show K.mul (K.mul (if p.val = 0 then K.one else K.zero) _) _ = K.zero
        rw [if_neg hp, K_zero_mul, K_zero_mul]
    · intro i hi
      exact absurd (triv_val i) hi

def mor (S : SmoothIntSystem K) {N₂ N₁ : S.Man} (h : S.Hom N₂ N₁) (W : WeilAlg K) :
    CahiersMor S ⟨N₂, W⟩ ⟨N₁, trivialWeil K⟩ where
  baseMap := h
  vecField := zeroHoriz S N₁
  shift := tensorZero
  shift_nilp := rfl
  weilMap := unitHom W

theorem triv_sum {A B : CommKAlg K} {W : WeilAlg K} (hstar : B.carrier → A.carrier) (V : KDeriv B)
    (eps : TensorElem A W) (he : eps = tensorZero) (u : Fin ((trivialWeil K).dim + 1) → B.carrier) :
    finSum tensorZero tensorAdd (fun i : Fin ((trivialWeil K).dim + 1) =>
      tensorMul (taylorExpand hstar V eps (u i)) (fun l => A.smul ((unitHom W).mat i l) A.one)) =
      tensorOfBase (hstar (u ⟨0, Nat.zero_lt_succ _⟩)) := by
  subst he
  rw [tsum_single _ 0 (Nat.zero_lt_succ _)]
  · rw [taylor_zero]
    refine (tensorMul_ofBase_left _ _).trans ?_
    funext l
    show A.mul (hstar (u ⟨0, Nat.zero_lt_succ _⟩)) (A.smul (if l.val = 0 then K.one else K.zero) A.one) =
      (if l.val = 0 then hstar (u ⟨0, Nat.zero_lt_succ _⟩) else A.zero)
    by_cases hl : l.val = 0
    · rw [if_pos hl, if_pos hl, A.smul_one, A_mul_one]
    · rw [if_neg hl, if_neg hl, A.smul_zero, A_mul_zero]
  · intro i hi
    exact absurd (triv_val i) hi

theorem actR_mor (S : SmoothIntSystem K) {N₂ N₁ : S.Man} (h : S.Hom N₂ N₁) (W : WeilAlg K)
    (u : TensorElem (S.CInf N₁) (trivialWeil K)) :
    actR (mor S h W) u = tensorOfBase (S.pullback h (u ⟨0, Nat.zero_lt_succ _⟩)) :=
  triv_sum (W := W) (S.pullback h) (zeroDeriv _) tensorZero rfl u

theorem actRM_mor (S : SmoothIntSystem K) {N₂ N₁ : S.Man} (h : S.Hom N₂ N₁) (W : WeilAlg K)
    (F : TensorElem (S.CInf (S.prodM N₁)) (trivialWeil K)) :
    actRM (mor S h W) F = tensorOfBase (S.pullback (S.mapProdM h) (F ⟨0, Nat.zero_lt_succ _⟩)) :=
  triv_sum (W := W) (S.pullback (S.mapProdM h)) (zeroDeriv _)
    (mapBaseTensor (S.pullback (S.projN N₂)) (tensorZero : TensorElem (S.CInf N₂) W))
    (funext fun _ => S.pullback_zero _) F

theorem leib_iter {S : SmoothIntSystem K} {N : S.Man} (V : HorizDeriv S N) :
    ∀ (k : Nat) (f : (S.CInf (S.prodM N)).carrier),
      S.intM N (V.liftM.iter k f) = V.base.iter k (S.intM N f)
  | 0, _ => rfl
  | k + 1, f => by
    show S.intM N (V.liftM.deriv (V.liftM.iter k f)) = V.base.deriv (V.base.iter k (S.intM N f))
    rw [← V.leibniz, leib_iter V k f]

theorem hmr (S : SmoothIntSystem K) (N : S.Man) :
    ∀ a b, S.intM N ((S.CInf (S.prodM N)).mul a (S.pullback (S.projN N) b)) =
      (S.CInf N).mul (S.intM N a) b := by
  intro a b
  rw [(S.CInf (S.prodM N)).mul_comm, S.intM_mul_base, (S.CInf N).mul_comm]

theorem constC (S : SmoothIntSystem K) {N₂ N₁ : S.Man} (g : S.Hom N₂ N₁) {W : WeilAlg K}
    (c : Fin (W.dim + 1) → K.carrier) :
    (fun l => (S.CInf N₂).smul (c l) (S.CInf N₂).one : TensorElem (S.CInf N₂) W) =
      mapBaseTensor (S.pullback g) (fun l => (S.CInf N₁).smul (c l) (S.CInf N₁).one) := by
  funext l
  show (S.CInf N₂).smul (c l) (S.CInf N₂).one = S.pullback g ((S.CInf N₁).smul (c l) (S.CInf N₁).one)
  rw [S.pullback_smul, S.pullback_one]

theorem int_tensorMul_C (S : SmoothIntSystem K) (N : S.Man) {W : WeilAlg K}
    (c : Fin (W.dim + 1) → K.carrier) (U : TensorElem (S.CInf (S.prodM N)) W) :
    mapBaseTensor (S.intM N) (tensorMul U
      (fun l => (S.CInf (S.prodM N)).smul (c l) (S.CInf (S.prodM N)).one)) =
      tensorMul (mapBaseTensor (S.intM N) U) (fun l => (S.CInf N).smul (c l) (S.CInf N).one) :=
  (congrArg (fun C : TensorElem (S.CInf (S.prodM N)) W => mapBaseTensor (S.intM N) (tensorMul U C))
    (constC S (S.projN N) c)).trans
    (mbt_mul_lin_right (S.intM N) (S.pullback (S.projN N)) (S.intM_zero N) (S.intM_add N)
      (S.intM_smul N) (hmr S N) U (fun l => (S.CInf N).smul (c l) (S.CInf N).one))

theorem int_taylor (S : SmoothIntSystem K) {N₂ N₁ : S.Man} (h : S.Hom N₂ N₁) (V : HorizDeriv S N₁)
    {W : WeilAlg K} (s : TensorElem (S.CInf N₂) W) (f : (S.CInf (S.prodM N₁)).carrier) :
    mapBaseTensor (S.intM N₂)
      (taylorExpand (S.pullback (S.mapProdM h)) V.liftM (mapBaseTensor (S.pullback (S.projN N₂)) s) f) =
      taylorExpand (S.pullback h) V.base s (S.intM N₁ f) := by
  unfold taylorExpand
  rw [mbt_finSum (S.intM N₂) (S.intM_zero _) (S.intM_add _)]
  refine congrArg (finSum _ _) (funext fun k => ?_)
  rw [mbt_smulK (S.intM N₂) (S.intM_smul _),
    ← mbt_pow (S.pullback (S.projN N₂)) (S.pullback_zero _) (S.pullback_one _) (S.pullback_add _)
      (S.pullback_mul _) (S.pullback_smul _),
    mbt_mul_lin_right (S.intM N₂) (S.pullback (S.projN N₂)) (S.intM_zero _) (S.intM_add _)
      (S.intM_smul _) (hmr S N₂),
    mbt_ofBase (S.intM N₂) (S.intM_zero _), ← S.intM_pullback, leib_iter]

theorem natural_int {S : SmoothIntSystem K} {X₂ X₁ : CahiersObj S} (ψ : CahiersMor S X₂ X₁)
    (F : TensorElem (S.CInf (S.prodM X₁.base)) X₁.weil) :
    actR ψ (mapBaseTensor (S.intM X₁.base) F) = mapBaseTensor (S.intM X₂.base) (actRM ψ F) := by
  unfold actR actRM
  rw [mbt_finSum (S.intM X₂.base) (S.intM_zero _) (S.intM_add _)]
  refine congrArg (finSum _ _) (funext fun i => ?_)
  rw [int_tensorMul_C S X₂.base (ψ.weilMap.mat i), int_taylor]
  try rfl

def phiBar (S : SmoothIntSystem K) : SmoothToposHom S where
  comp := fun X F => mapBaseTensor (S.intM X.base) F
  natural := fun ψ F => natural_int ψ F

theorem phiBar_lin (S : SmoothIntSystem K) : IsInternalRLinear (phiBar S) :=
  And.intro (fun X F₁ F₂ => funext fun l => S.intM_add X.base (F₁ l) (F₂ l))
    (fun X a F => mbt_mul_lin_left (S.intM X.base) (S.pullback (S.projN X.base)) (S.intM_zero _)
      (S.intM_add _) (S.intM_smul _) (S.intM_mul_base _) a F)

theorem sheaf (S : SmoothIntSystem K) (N : S.Man) (W : WeilAlg K) (U : OpenCover S N)
    (F : TensorElem (S.CInf (S.prodM N)) W) (g : TensorElem (S.CInf N) W)
    (hg : ∀ i : U.Idx, mapBaseTensor (S.pullback (U.incl i)) g =
      (phiBar S).comp ⟨U.patch i, W⟩ (mapBaseTensor (S.pullback (S.mapProdM (U.incl i))) F)) :
    g = (phiBar S).comp ⟨N, W⟩ F := by
  funext l
  apply U.jointly_monic
  intro i
  exact (congrFun (hg i) l).trans (S.intM_pullback (U.incl i) (F l)).symm

theorem part2a (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S)
    (hpt : ∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
      ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F)
    (N : S.Man) (F : TensorElem (S.CInf (S.prodM N)) (trivialWeil K)) :
    ψ₁.comp ⟨N, trivialWeil K⟩ F = ψ₂.comp ⟨N, trivialWeil K⟩ F := by
  funext l
  obtain rfl : l = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (triv_val l)
  refine S.pt_ext (N := N) _ _ (fun x => ?_)
  have h1 := ψ₁.natural (mor S (S.ptMap x) (trivialWeil K)) F
  have h2 := ψ₂.natural (mor S (S.ptMap x) (trivialWeil K)) F
  rw [actR_mor, hpt] at h1
  rw [actR_mor] at h2
  have h3 := congrFun (h1.trans h2.symm) ⟨0, Nat.zero_lt_succ _⟩
  rw [tensorOfBase_zero, tensorOfBase_zero] at h3
  exact congrArg S.evalPt h3

def eb (S : SmoothIntSystem K) (N : S.Man) (W : WeilAlg K) (i : Fin (W.dim + 1)) :
    TensorElem (S.CInf N) W :=
  fun a => if a.val = i.val then (S.CInf N).one else (S.CInf N).zero

theorem decomp (S : SmoothIntSystem K) (N : S.Man) (W : WeilAlg K)
    (F : TensorElem (S.CInf (S.prodM N)) W) :
    F = finSum tensorZero tensorAdd (fun i =>
      tensorMul (mapBaseTensor (S.pullback (S.projN N)) (eb S N W i)) (tensorOfBase (F i))) := by
  funext l
  rw [eval_finSum]
  simp only [tensorMul_ofBase_right]
  rw [asum_single (S.CInf (S.prodM N)) _ l.val l.isLt]
  · show F l = (S.CInf (S.prodM N)).mul
      (S.pullback (S.projN N) (if l.val = l.val then (S.CInf N).one else (S.CInf N).zero))
      (F ⟨l.val, l.isLt⟩)
    rw [if_pos rfl, S.pullback_one, (S.CInf _).one_mul]
  · intro i hi
    show (S.CInf (S.prodM N)).mul
      (S.pullback (S.projN N) (if l.val = i.val then (S.CInf N).one else (S.CInf N).zero))
      (F i) = (S.CInf (S.prodM N)).zero
    rw [if_neg (Ne.symm hi), S.pullback_zero, A_zero_mul]

theorem decomp_eval (S : SmoothIntSystem K) (ψ : SmoothToposHom S) (hψ : IsInternalRLinear ψ)
    (N : S.Man) (W : WeilAlg K) (F : TensorElem (S.CInf (S.prodM N)) W) :
    ψ.comp ⟨N, W⟩ F = finSum tensorZero tensorAdd (fun i =>
      tensorMul (eb S N W i) (actR (mor S (S.id N) W) (ψ.comp ⟨N, trivialWeil K⟩ (fun _ => F i)))) := by
  obtain ⟨hadd, hmul⟩ := hψ
  have h0 : ψ.comp ⟨N, W⟩ tensorZero = tensorZero := by
    funext l
    have h1 := congrFun (hadd ⟨N, W⟩ tensorZero tensorZero) l
    rw [tAdd_zero_left] at h1
    exact A_cancel (S.CInf N) h1.symm
  refine ((congrArg (ψ.comp ⟨N, W⟩) (decomp S N W F)).trans
    (finSum_map (ψ.comp ⟨N, W⟩) h0 (hadd ⟨N, W⟩) _)).trans ?_
  refine congrArg (finSum _ _) (funext fun i => ?_)
  refine (hmul ⟨N, W⟩ (eb S N W i) (tensorOfBase (F i))).trans (congrArg (tensorMul (eb S N W i)) ?_)
  refine Eq.trans ?_ (ψ.natural (mor S (S.id N) W) (fun _ => F i)).symm
  refine congrArg (ψ.comp ⟨N, W⟩) ?_
  refine Eq.trans ?_ (actRM_mor S (S.id N) W (fun _ => F i)).symm
  have e : S.pullback (S.mapProdM (S.id N)) (F i) = F i := by rw [S.mapProdM_id, S.pullback_id]
  exact (congrArg tensorOfBase e).symm

theorem part2b (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S)
    (h1 : IsInternalRLinear ψ₁) (h2 : IsInternalRLinear ψ₂)
    (hpt : ∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
      ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F)
    (X : CahiersObj S) (F : TensorElem (S.CInf (S.prodM X.base)) X.weil) :
    ψ₁.comp X F = ψ₂.comp X F := by
  obtain ⟨N, W⟩ := X
  change TensorElem (S.CInf (S.prodM N)) W at F
  refine (decomp_eval S ψ₁ h1 N W F).trans ((congrArg (finSum _ _) (funext fun i => ?_)).trans
    (decomp_eval S ψ₂ h2 N W F).symm)
  exact congrArg (fun G => tensorMul (eb S N W i) (actR (mor S (S.id N) W) G))
    (part2a S ψ₁ ψ₂ hpt N (fun _ => F i))

theorem natrec_eq : ∀ m : Nat, (Nat.rec (motive := fun _ => ℚ) 0 (fun _ acc => acc + 1) m : ℚ) = (m : ℚ)
  | 0 => Nat.cast_zero.symm
  | k + 1 => by
    show (Nat.rec (motive := fun _ => ℚ) 0 (fun _ acc => acc + 1) k : ℚ) + 1 = ((k + 1 : Nat) : ℚ)
    rw [natrec_eq k, Nat.cast_succ]

abbrev QR : CommQRing where
  carrier := ℚ
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  mul_comm := fun a b => mul_comm a b
  one_mul := fun a => one_mul a
  left_distrib := fun a b c => mul_add a b c
  invPos := fun n _ => 1 / (n : ℚ)
  mul_invPos := fun n hn => by
    show (Nat.rec (motive := fun _ => ℚ) 0 (fun _ acc => acc + 1) n : ℚ) * (1 / (n : ℚ)) = 1
    rw [natrec_eq n]
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_one_div_cancel hn'

abbrev QAlg : CommKAlg QR where
  carrier := ℚ
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  smul := fun (r : ℚ) (a : ℚ) => r * a
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  mul_comm := fun a b => mul_comm a b
  one_mul := fun a => one_mul a
  left_distrib := fun a b c => mul_add a b c
  smul_one := fun a => one_mul (a : ℚ)
  smul_zero := fun a => zero_mul (a : ℚ)
  smul_add_left := fun r s a => add_mul (r : ℚ) s a
  smul_add_right := fun r a b => mul_add (r : ℚ) a b
  smul_mul_assoc := fun r s a => mul_assoc (r : ℚ) s a
  smul_mul_left := fun r a b => mul_assoc (r : ℚ) a b

def TS : SmoothIntSystem QR where
  Man := Unit
  pt := ()
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  toPt := fun _ => ()
  ptOf := fun _ => Unit
  ptMap := fun _ => ()
  CInf := fun _ => QAlg
  pullback := fun _ a => a
  pullback_id := fun _ => rfl
  pullback_comp := fun _ _ _ => rfl
  pullback_zero := fun _ => rfl
  pullback_one := fun _ => rfl
  pullback_add := fun _ _ _ => rfl
  pullback_mul := fun _ _ _ => rfl
  pullback_smul := fun _ _ _ => rfl
  evalPt := fun a => a
  pt_ext := fun _ _ h => h ()
  prodM := fun N => N
  projN := fun _ => ()
  mapProdM := fun _ => ()
  projN_nat := fun _ => rfl
  mapProdM_id := fun _ => rfl
  intM := fun _ f => f
  intM_zero := fun _ => rfl
  intM_add := fun _ _ _ => rfl
  intM_smul := fun _ _ _ => rfl
  intM_pullback := fun _ _ => rfl
  intM_mul_base := fun _ _ _ => rfl

end OMA.P_mo_262090

open OMA.P_mo_262090

theorem OMA.solution : type_of% @OMA.S_mo_262090.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K S
    exact ⟨phiBar S, phiBar_lin S, fun F => rfl, fun N W U F g hg => sheaf S N W U F g hg⟩
  · intro K S ψ₁ ψ₂ hpt N F
    exact part2a S ψ₁ ψ₂ hpt N F
  · intro K S ψ₁ ψ₂ h1 h2 hpt X F
    exact part2b S ψ₁ ψ₂ h1 h2 hpt X F
  · refine ⟨QR, TS, (), fun _ => (1 : ℚ), ?_, ?_⟩
    · exact (one_ne_zero : (1 : ℚ) ≠ 0)
    · intro φ hφ hcl
      have hpt : ∀ G, φ.comp ⟨TS.pt, trivialWeil QR⟩ G = (phiBar TS).comp ⟨TS.pt, trivialWeil QR⟩ G := by
        intro G
        funext l
        obtain rfl : l = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (triv_val l)
        exact hcl G
      intro h
      apply (one_ne_zero : (1 : ℚ) ≠ 0)
      have h4 := congrFun (part2b TS φ (phiBar TS) hφ (phiBar_lin TS) hpt ⟨(), dualWeil QR⟩
        (fun _ => (1 : ℚ))) ⟨1, Nat.lt_succ_self 1⟩
      exact h4.symm.trans h
