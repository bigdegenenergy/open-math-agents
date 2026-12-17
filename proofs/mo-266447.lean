import OMAStatements.S_mo_266447

open OMA.S_mo_266447

namespace OMA.P_mo_266447

theorem choice' {α : Sort _} {β : α → Sort _} {P : ∀ a, β a → Prop} (h : ∀ a, ∃ b, P a b) :
    ∃ f : ∀ a, β a, ∀ a, P a (f a) :=
  ⟨fun a => Classical.choose (h a), fun a => Classical.choose_spec (h a)⟩

section Basic
variable {A : RingData} (M : ModData A)

theorem add_zero' (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm]; exact M.zero_add x

theorem add_neg' (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm]; exact M.add_left_neg x

theorem cancel' {a x y : M.Carrier} (h : M.add a x = M.add a y) : x = y := by
  have h2 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

theorem eq_zero_of_add_self {x : M.Carrier} (h : M.add x x = x) : x = M.zero := by
  apply cancel' M (a := x)
  rw [h, add_zero' M]

theorem neg_unique {x y : M.Carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  apply cancel' M (a := x)
  rw [h, add_neg' M]

theorem smul_zero' (a : A.Carrier) : M.smul a M.zero = M.zero := by
  apply eq_zero_of_add_self M
  rw [← M.smul_add, M.zero_add]

theorem zero_smul' (x : M.Carrier) : M.smul A.zero x = M.zero := by
  apply eq_zero_of_add_self M
  rw [← M.add_smul, A.zero_add]

theorem smul_neg' (a : A.Carrier) (x : M.Carrier) : M.smul a (M.neg x) = M.neg (M.smul a x) := by
  apply neg_unique M
  rw [← M.smul_add, add_neg' M, smul_zero' M]

theorem add4 (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, ← M.add_assoc]

theorem neg_add' (x y : M.Carrier) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm; apply neg_unique M
  rw [add4 M, add_neg' M, add_neg' M, M.zero_add]

theorem neg_neg' (x : M.Carrier) : M.neg (M.neg x) = x := by
  symm; apply neg_unique M; exact M.add_left_neg x

theorem sub_eq_zero' {x y : M.Carrier} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg M.neg (neg_unique M h)
  rw [neg_neg', neg_neg'] at h1; exact h1.symm

theorem finSum_zero' (n : Nat) : finSum M n (fun _ => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show M.add (finSum M k (fun _ => M.zero)) M.zero = M.zero
    rw [ih, M.zero_add]

theorem finSum_congr' (n : Nat) {f g : Fin n → M.Carrier} (h : ∀ i, f i = g i) :
    finSum M n f = finSum M n g := congrArg _ (funext h)

theorem finSum_add' (n : Nat) (f g : Fin n → M.Carrier) :
    finSum M n (fun i => M.add (f i) (g i)) = M.add (finSum M n f) (finSum M n g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ k ih =>
    show M.add (finSum M k (fun i => M.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (M.add (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩)) =
      M.add (M.add (finSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩))
        (M.add (finSum M k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (g ⟨k, Nat.lt_succ_self k⟩))
    rw [ih, add4 M]

theorem finSum_neg' (n : Nat) (f : Fin n → M.Carrier) :
    finSum M n (fun i => M.neg (f i)) = M.neg (finSum M n f) := by
  apply neg_unique M
  rw [← finSum_add' M]
  rw [finSum_congr' M n (fun i => add_neg' M (f i)), finSum_zero']

theorem finSum_smul' (n : Nat) (a : A.Carrier) (f : Fin n → M.Carrier) :
    M.smul a (finSum M n f) = finSum M n (fun i => M.smul a (f i)) := by
  induction n with
  | zero => exact smul_zero' M a
  | succ k ih =>
    show M.smul a (M.add (finSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)) =
      M.add (finSum M k (fun i => M.smul a (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) (M.smul a (f ⟨k, Nat.lt_succ_self k⟩))
    rw [M.smul_add, ih]

theorem smul_finSum' (n : Nat) (c : Fin n → A.Carrier) (x : M.Carrier) :
    M.smul (finSum (regMod A) n c) x = finSum M n (fun i => M.smul (c i) x) := by
  induction n with
  | zero => exact zero_smul' M x
  | succ k ih =>
    show M.smul (A.add (finSum (regMod A) k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (c ⟨k, Nat.lt_succ_self k⟩)) x =
      M.add (finSum M k (fun i => M.smul (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) x)) (M.smul (c ⟨k, Nat.lt_succ_self k⟩) x)
    rw [M.add_smul, ih]

theorem finSum_comm' (n m : Nat) (f : Fin n → Fin m → M.Carrier) :
    finSum M n (fun i => finSum M m (fun j => f i j)) = finSum M m (fun j => finSum M n (fun i => f i j)) := by
  induction n with
  | zero => exact (finSum_zero' M m).symm
  | succ k ih =>
    show M.add (finSum M k (fun i => finSum M m (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
        (finSum M m (fun j => f ⟨k, Nat.lt_succ_self k⟩ j)) =
      finSum M m (fun j => M.add (finSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) (f ⟨k, Nat.lt_succ_self k⟩ j))
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), finSum_add']

theorem finSum_append' (n : Nat) : ∀ (m : Nat) (F : Fin (n + m) → M.Carrier),
    finSum M (n + m) F = M.add (finSum M n (fun i => F ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩))
      (finSum M m (fun j => F ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩))
  | 0, F => (add_zero' M _).symm
  | m + 1, F => by
    have h1 : finSum M (n + (m + 1)) F = M.add (finSum M (n + m) (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (F ⟨n + m, Nat.lt_succ_self (n + m)⟩) := rfl
    rw [h1, finSum_append' n m]
    exact M.add_assoc _ _ _

end Basic

section Hom
variable {A : RingData} {M N : ModData A} (φ : ModHom M N)

theorem hom_zero : φ.fn M.zero = N.zero := by
  apply eq_zero_of_add_self N
  rw [← φ.map_add, M.zero_add]

theorem hom_neg (x : M.Carrier) : φ.fn (M.neg x) = N.neg (φ.fn x) := by
  apply neg_unique N
  rw [← φ.map_add, add_neg' M, hom_zero]

theorem hom_finSum (n : Nat) (f : Fin n → M.Carrier) :
    φ.fn (finSum M n f) = finSum N n (fun i => φ.fn (f i)) := by
  induction n with
  | zero => exact hom_zero φ
  | succ k ih =>
    show φ.fn (M.add (finSum M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)) =
      N.add (finSum N k (fun i => φ.fn (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) (φ.fn (f ⟨k, Nat.lt_succ_self k⟩))
    rw [φ.map_add, ih]

end Hom

theorem ModHom.ext' {A : RingData} {M N : ModData A} {φ ψ : ModHom M N} (h : ∀ x, φ.fn x = ψ.fn x) : φ = ψ := by
  cases φ with
  | mk f1 a1 s1 =>
    cases ψ with
    | mk f2 a2 s2 =>
      have e : f1 = f2 := funext h
      subst e; rfl

def app {X : Sort _} {N p : Nat} (f : Fin N → X) (g : Fin p → X) (t : Fin (N + p)) : X :=
  if h : t.val < N then f ⟨t.val, h⟩ else g ⟨t.val - N, by have := t.isLt; omega⟩

theorem app_left {X : Sort _} {N p : Nat} (f : Fin N → X) (g : Fin p → X) (i : Fin N) (hi : i.val < N + p) :
    app f g ⟨i.val, hi⟩ = f i := by
  unfold app
  rw [dif_pos i.isLt]

theorem app_right {X : Sort _} {N p : Nat} (f : Fin N → X) (g : Fin p → X) (j : Fin p) (hj : N + j.val < N + p) :
    app f g ⟨N + j.val, hj⟩ = g j := by
  unfold app
  dsimp only
  rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right N j.val))]
  exact congrArg g (Fin.eq_of_val_eq (Nat.add_sub_cancel_left N j.val))

theorem finSum_restrict {R : CommRingData} (A : RAlgebra R) (M : ModData A.ring) :
    ∀ (n : Nat) (f : Fin n → M.Carrier), finSum (restrictMod A M) n f = finSum M n f
  | 0, _ => rfl
  | k + 1, f => congrArg (fun z => M.add z (f ⟨k, Nat.lt_succ_self k⟩))
      (finSum_restrict A M k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

theorem ring_mul_finSum {A : RingData} (n : Nat) (f : Fin n → A.Carrier) (b : A.Carrier) :
    A.mul (finSum (regMod A) n f) b = finSum (regMod A) n (fun i => A.mul (f i) b) :=
  smul_finSum' (regMod A) n f b

theorem ring_finSum_mul {A : RingData} (n : Nat) (a : A.Carrier) (f : Fin n → A.Carrier) :
    A.mul a (finSum (regMod A) n f) = finSum (regMod A) n (fun i => A.mul a (f i)) :=
  finSum_smul' (regMod A) n a f

theorem ring_finSum_add {A : RingData} (n : Nat) (f g : Fin n → A.Carrier) :
    finSum (regMod A) n (fun i => A.add (f i) (g i)) = A.add (finSum (regMod A) n f) (finSum (regMod A) n g) :=
  finSum_add' (regMod A) n f g

theorem ring_finSum_neg {A : RingData} (n : Nat) (f : Fin n → A.Carrier) :
    finSum (regMod A) n (fun i => A.neg (f i)) = A.neg (finSum (regMod A) n f) :=
  finSum_neg' (regMod A) n f

theorem ring_neg_mul {A : RingData} (x y : A.Carrier) : A.mul (A.neg x) y = A.neg (A.mul x y) := by
  apply neg_unique (regMod A)
  show A.add (A.mul x y) (A.mul (A.neg x) y) = A.zero
  rw [← A.right_distrib, show A.add x (A.neg x) = A.zero from add_neg' (regMod A) x]
  exact zero_smul' (regMod A) y

theorem ring_mul_neg {A : RingData} (x y : A.Carrier) : A.mul x (A.neg y) = A.neg (A.mul x y) :=
  smul_neg' (regMod A) x y

theorem flatten {B : RingData} (M : ModData B) (p : Nat) :
    ∀ (n : Nat) (g : Fin n → Fin p → M.Carrier) (l : Fin n → Fin p → ModHom M (regMod B)),
    ∃ (N : Nat) (G : Fin N → M.Carrier) (L : Fin N → ModHom M (regMod B)),
      ∀ x, finSum M N (fun t => M.smul ((L t).fn x) (G t)) =
        finSum M n (fun i => finSum M p (fun j => M.smul ((l i j).fn x) (g i j)))
  | 0, _, _ => ⟨0, fun t => absurd t.isLt (Nat.not_lt_zero _), fun t => absurd t.isLt (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, g, l => by
    obtain ⟨N, G, L, hN⟩ := flatten M p k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => l ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    refine ⟨N + p, app G (g ⟨k, Nat.lt_succ_self k⟩), app L (l ⟨k, Nat.lt_succ_self k⟩), fun x => ?_⟩
    rw [finSum_append' M N p]
    have e1 : ∀ i : Fin N, M.smul ((app L (l ⟨k, Nat.lt_succ_self k⟩) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N p)⟩).fn x)
        (app G (g ⟨k, Nat.lt_succ_self k⟩) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N p)⟩) =
        M.smul ((L i).fn x) (G i) := fun i => by rw [app_left, app_left]
    have e2 : ∀ j : Fin p, M.smul ((app L (l ⟨k, Nat.lt_succ_self k⟩) ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩).fn x)
        (app G (g ⟨k, Nat.lt_succ_self k⟩) ⟨N + j.val, Nat.add_lt_add_left j.isLt N⟩) =
        M.smul ((l ⟨k, Nat.lt_succ_self k⟩ j).fn x) (g ⟨k, Nat.lt_succ_self k⟩ j) := fun j => by rw [app_right, app_right]
    rw [finSum_congr' M N e1, finSum_congr' M p e2, hN x]
    rfl

theorem fgp_of_double {B : RingData} (M : ModData B) (n p : Nat) (g : Fin n → Fin p → M.Carrier)
    (l : Fin n → Fin p → ModHom M (regMod B))
    (h : ∀ x, finSum M n (fun i => finSum M p (fun j => M.smul ((l i j).fn x) (g i j))) = x) :
    IsFGProjective M := by
  obtain ⟨N, G, L, hN⟩ := flatten M p n g l
  exact ⟨N, G, L, fun x => (hN x).trans (h x)⟩

section Bil
variable {R : CommRingData} {A : RAlgebra R} {N : ModData R.toRingData} (B : RBilinear A N)

theorem bil_zero_left (y : A.ring.Carrier) : B.fn A.ring.zero y = N.zero := by
  apply eq_zero_of_add_self N
  rw [← B.map_add_left, A.ring.zero_add]

theorem bil_neg_left (x y : A.ring.Carrier) : B.fn (A.ring.neg x) y = N.neg (B.fn x y) := by
  apply neg_unique N
  rw [← B.map_add_left, show A.ring.add x (A.ring.neg x) = A.ring.zero from add_neg' (regMod A.ring) x,
    bil_zero_left]

end Bil

theorem part1 (R : CommRingData) (A : RAlgebra R) (hA : IsAzumaya A) : IsSeparable A := by
  obtain ⟨_, ⟨m, q, g, hg⟩, hsurj, hinj⟩ := hA
  have gadd : ∀ j (x y : A.ring.Carrier), (g j).fn (A.ring.add x y) = R.add ((g j).fn x) ((g j).fn y) :=
    fun j x y => (g j).map_add x y
  have gsmul : ∀ j r (x : A.ring.Carrier), (g j).fn (A.ring.mul (A.algMap r) x) = R.mul r ((g j).fn x) :=
    fun j r x => (g j).map_smul r x
  let φ : A.ring.Carrier → R.Carrier := fun z =>
    finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) z))
  have φadd : ∀ x y, φ (A.ring.add x y) = R.add (φ x) (φ y) := by
    intro x y
    have e : ∀ j, (g j).fn (A.ring.mul (q j) (A.ring.add x y)) =
        R.add ((g j).fn (A.ring.mul (q j) x)) ((g j).fn (A.ring.mul (q j) y)) := fun j => by
      rw [A.ring.left_distrib, gadd]
    show finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) (A.ring.add x y))) = R.add (φ x) (φ y)
    rw [finSum_congr' _ m e]
    exact finSum_add' (regMod R.toRingData) m _ _
  have φsmul : ∀ r z, φ (A.ring.mul (A.algMap r) z) = R.mul r (φ z) := by
    intro r z
    have e : ∀ j, (g j).fn (A.ring.mul (q j) (A.ring.mul (A.algMap r) z)) =
        R.mul r ((g j).fn (A.ring.mul (q j) z)) := fun j => by
      rw [← A.ring.mul_assoc, ← A.map_central r (q j), A.ring.mul_assoc, gsmul]
    show finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) (A.ring.mul (A.algMap r) z))) = R.mul r (φ z)
    rw [finSum_congr' _ m e]
    exact (finSum_smul' (regMod R.toRingData) m r _).symm
  have φ1 : φ A.ring.one = R.one := by
    have e : ∀ j, (g j).fn (A.ring.mul (q j) A.ring.one) = (g j).fn (q j) := fun j => by rw [A.ring.mul_one]
    show finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) A.ring.one)) = R.one
    rw [finSum_congr' _ m e]; exact hg
  let α : ModHom (restrictMod A (regMod A.ring)) (restrictMod A (regMod A.ring)) :=
    { fn := fun z => A.algMap (φ z)
      map_add := fun x y => by
        show A.algMap (φ (A.ring.add x y)) = A.ring.add (A.algMap (φ x)) (A.algMap (φ y))
        rw [φadd, A.map_add]
      map_smul := fun r x => by
        show A.algMap (φ (A.ring.mul (A.algMap r) x)) = A.ring.mul (A.algMap r) (A.algMap (φ x))
        rw [φsmul, A.map_mul] }
  obtain ⟨s, u, v, huv⟩ := hsurj α
  have huv' : ∀ z, finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k)) = A.algMap (φ z) := huv
  refine ⟨s, u, v, ?_, ?_⟩
  · have h1 := huv' A.ring.one
    have e : ∀ k, A.ring.mul (A.ring.mul (u k) A.ring.one) (v k) = A.ring.mul (u k) (v k) := fun k => by
      rw [A.ring.mul_one]
    rw [finSum_congr' _ s e, φ1, A.map_one] at h1
    exact h1
  · intro N B a
    let U : Fin (s + s) → A.ring.Carrier := app (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k))
    let V : Fin (s + s) → A.ring.Carrier := app v (fun k => A.ring.mul (v k) a)
    have hΦ : ∀ z, finSum (regMod A.ring) (s + s) (fun k => A.ring.mul (A.ring.mul (U k) z) (V k)) = A.ring.zero := by
      intro z
      rw [finSum_append' (regMod A.ring) s s]
      have e1 : ∀ k : Fin s, A.ring.mul (A.ring.mul (U ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right s s)⟩) z)
          (V ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right s s)⟩) =
          A.ring.mul a (A.ring.mul (A.ring.mul (u k) z) (v k)) := fun k => by
        show A.ring.mul (A.ring.mul (app (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k)) _) z) (app v _ _) = _
        rw [app_left, app_left, A.ring.mul_assoc a (u k) z, A.ring.mul_assoc a]
      have e2 : ∀ k : Fin s, A.ring.mul (A.ring.mul (U ⟨s + k.val, Nat.add_lt_add_left k.isLt s⟩) z)
          (V ⟨s + k.val, Nat.add_lt_add_left k.isLt s⟩) =
          A.ring.neg (A.ring.mul (A.ring.mul (A.ring.mul (u k) z) (v k)) a) := fun k => by
        show A.ring.mul (A.ring.mul (app (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k)) _) z) (app v (fun k => A.ring.mul (v k) a) _) = _
        rw [app_right, app_right, ring_neg_mul, ring_neg_mul, A.ring.mul_assoc _ (v k) a]
      rw [finSum_congr' (regMod A.ring) s e1]
      rw [finSum_congr' (regMod A.ring) s e2]
      show A.ring.add _ _ = _
      rw [← ring_finSum_mul, ring_finSum_neg, ← ring_mul_finSum, huv' z, A.map_central]
      exact add_neg' (regMod A.ring) _
    have key := hinj (s + s) U V hΦ N B
    rw [finSum_append' N s s] at key
    have e1 : ∀ k : Fin s, B.fn (U ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right s s)⟩)
          (V ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right s s)⟩) = B.fn (A.ring.mul a (u k)) (v k) := fun k => by
      show B.fn (app (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k)) _) (app v _ _) = _
      rw [app_left, app_left]
    have e2 : ∀ k : Fin s, B.fn (U ⟨s + k.val, Nat.add_lt_add_left k.isLt s⟩)
          (V ⟨s + k.val, Nat.add_lt_add_left k.isLt s⟩) = N.neg (B.fn (u k) (A.ring.mul (v k) a)) := fun k => by
      show B.fn (app (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k)) _) (app v (fun k => A.ring.mul (v k) a) _) = _
      rw [app_right, app_right, bil_neg_left]
    rw [finSum_congr' N s e1] at key
    rw [finSum_congr' N s e2] at key
    rw [finSum_neg'] at key
    exact sub_eq_zero' N key

theorem part2 (R : CommRingData) (A : RAlgebra R)
    (hfg : IsFGProjective (restrictMod A (regMod A.ring))) (hsep : IsSeparable A)
    (M : ModData A.ring) : IsFGProjective M ↔ IsFGProjective (restrictMod A M) := by
  obtain ⟨p, e, mu, hA⟩ := hfg
  have hA' : ∀ a, finSum (regMod A.ring) p (fun j => A.ring.mul (A.algMap ((mu j).fn a)) (e j)) = a := fun a =>
    (finSum_restrict A (regMod A.ring) p _).symm.trans (hA a)
  have muadd : ∀ j x y, (mu j).fn (A.ring.add x y) = R.add ((mu j).fn x) ((mu j).fn y) := fun j x y => (mu j).map_add x y
  have musmul : ∀ j r x, (mu j).fn (A.ring.mul (A.algMap r) x) = R.mul r ((mu j).fn x) := fun j r x => (mu j).map_smul r x
  obtain ⟨r, xs, ys, hxy, hsep⟩ := hsep
  constructor
  · rintro ⟨n, u, lam, hM⟩
    refine fgp_of_double (restrictMod A M) n p (fun i j => M.smul (e j) (u i))
      (fun i j => { fn := fun x => (mu j).fn ((lam i).fn x)
                    map_add := fun x y => by
                      show (mu j).fn ((lam i).fn (M.add x y)) = R.add _ _
                      rw [(lam i).map_add, muadd]
                    map_smul := fun c x => by
                      show (mu j).fn ((lam i).fn (M.smul (A.algMap c) x)) = R.mul c _
                      rw [(lam i).map_smul, musmul] }) ?_
    intro x
    rw [finSum_restrict]
    have e1 : ∀ i, finSum (restrictMod A M) p (fun j => (restrictMod A M).smul ((mu j).fn ((lam i).fn x)) (M.smul (e j) (u i))) =
        M.smul ((lam i).fn x) (u i) := fun i => by
      rw [finSum_restrict]
      show finSum M p (fun j => M.smul (A.algMap ((mu j).fn ((lam i).fn x))) (M.smul (e j) (u i))) = _
      have e2 : ∀ j, M.smul (A.algMap ((mu j).fn ((lam i).fn x))) (M.smul (e j) (u i)) =
          M.smul (A.ring.mul (A.algMap ((mu j).fn ((lam i).fn x))) (e j)) (u i) := fun j => (M.mul_smul _ _ _).symm
      rw [finSum_congr' M p e2, ← smul_finSum', hA']
    rw [finSum_congr' M n e1]
    exact hM x
  · rintro ⟨n, u, lam, hM⟩
    have lamadd : ∀ i x y, (lam i).fn (M.add x y) = R.add ((lam i).fn x) ((lam i).fn y) := fun i x y => (lam i).map_add x y
    have lamsmul : ∀ i c x, (lam i).fn (M.smul (A.algMap c) x) = R.mul c ((lam i).fn x) := fun i c x => (lam i).map_smul c x
    have hM' : ∀ z, finSum M n (fun i => M.smul (A.algMap ((lam i).fn z)) (u i)) = z := fun z =>
      (finSum_restrict A M n _).symm.trans (hM z)
    let Λ : Fin n → ModHom M (regMod A.ring) := fun i =>
      { fn := fun m => finSum (regMod A.ring) r (fun k => A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) m))))
        map_add := fun m1 m2 => by
          have e : ∀ k, A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) (M.add m1 m2)))) =
              A.ring.add (A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) m1))))
                (A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) m2)))) := fun k => by
            rw [M.smul_add, lamadd, A.map_add, A.ring.left_distrib]
          show finSum (regMod A.ring) r _ = A.ring.add _ _
          rw [finSum_congr' (regMod A.ring) r e]
          exact ring_finSum_add r _ _
        map_smul := fun a m => by
          show _ = A.ring.mul a _
          rw [ring_finSum_mul]
          let Bf : RBilinear A (restrictMod A (regMod A.ring)) :=
            { fn := fun s t => A.ring.mul s (A.algMap ((lam i).fn (M.smul t m)))
              map_add_left := fun x1 x2 y => A.ring.right_distrib _ _ _
              map_add_right := fun x y1 y2 => by
                show A.ring.mul x (A.algMap ((lam i).fn (M.smul (A.ring.add y1 y2) m))) = A.ring.add _ _
                rw [M.add_smul, lamadd, A.map_add, A.ring.left_distrib]
              map_smul_left := fun c x y => A.ring.mul_assoc _ _ _
              map_smul_right := fun c x y => by
                show A.ring.mul x (A.algMap ((lam i).fn (M.smul (A.ring.mul (A.algMap c) y) m))) =
                  A.ring.mul (A.algMap c) (A.ring.mul x (A.algMap ((lam i).fn (M.smul y m))))
                rw [M.mul_smul, lamsmul, A.map_mul, ← A.ring.mul_assoc, ← A.map_central c x, A.ring.mul_assoc] }
          have hs := hsep (restrictMod A (regMod A.ring)) Bf a
          rw [finSum_restrict, finSum_restrict] at hs
          have e1 : ∀ k, A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) (M.smul a m)))) =
              Bf.fn (xs k) (A.ring.mul (ys k) a) := fun k => by
            show _ = A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (A.ring.mul (ys k) a) m)))
            rw [M.mul_smul]
          have e2 : ∀ k, A.ring.mul a (A.ring.mul (xs k) (A.algMap ((lam i).fn (M.smul (ys k) m)))) =
              Bf.fn (A.ring.mul a (xs k)) (ys k) := fun k => (A.ring.mul_assoc _ _ _).symm
          show finSum (regMod A.ring) r _ = _
          rw [finSum_congr' (regMod A.ring) r e1]
          rw [finSum_congr' (regMod A.ring) r e2]
          exact hs.symm }
    refine ⟨n, u, Λ, fun m => ?_⟩
    have e1 : ∀ i, M.smul ((Λ i).fn m) (u i) =
        finSum M r (fun k => M.smul (xs k) (M.smul (A.algMap ((lam i).fn (M.smul (ys k) m))) (u i))) := fun i => by
      show M.smul (finSum (regMod A.ring) r _) (u i) = _
      rw [smul_finSum']
      exact finSum_congr' M r (fun k => M.mul_smul _ _ _)
    rw [finSum_congr' M n e1, finSum_comm']
    have e2 : ∀ k, finSum M n (fun i => M.smul (xs k) (M.smul (A.algMap ((lam i).fn (M.smul (ys k) m))) (u i))) =
        M.smul (A.ring.mul (xs k) (ys k)) m := fun k => by
      rw [← finSum_smul', hM', M.mul_smul]
    rw [finSum_congr' M r e2, ← smul_finSum', hxy, M.one_smul]

section Casts
variable {B : RingData} (C : ChainComplex B)

theorem cast_add' {m n : Int} (hmn : m = n) (h : (C.obj m).Carrier = (C.obj n).Carrier) (x y : (C.obj m).Carrier) :
    cast h ((C.obj m).add x y) = (C.obj n).add (cast h x) (cast h y) := by subst hmn; rfl

theorem cast_neg' {m n : Int} (hmn : m = n) (h : (C.obj m).Carrier = (C.obj n).Carrier) (x : (C.obj m).Carrier) :
    cast h ((C.obj m).neg x) = (C.obj n).neg (cast h x) := by subst hmn; rfl

theorem cast_smul' {m n : Int} (hmn : m = n) (h : (C.obj m).Carrier = (C.obj n).Carrier) (a : B.Carrier)
    (x : (C.obj m).Carrier) : cast h ((C.obj m).smul a x) = (C.obj n).smul a (cast h x) := by subst hmn; rfl

theorem cast_zero' {m n : Int} (hmn : m = n) (h : (C.obj m).Carrier = (C.obj n).Carrier) :
    cast h (C.obj m).zero = (C.obj n).zero := by subst hmn; rfl

theorem cast_finSum' {m n : Int} (hmn : m = n) (h : (C.obj m).Carrier = (C.obj n).Carrier) (k : Nat)
    (f : Fin k → (C.obj m).Carrier) : cast h (finSum (C.obj m) k f) = finSum (C.obj n) k (fun i => cast h (f i)) := by
  subst hmn; rfl

end Casts

theorem cast_fn' {R : CommRingData} (A : RAlgebra R) (N : ChainComplex R.toRingData) {m n : Int} (hmn : m = n)
    (h : ((homComplex A N).obj m).Carrier = ((homComplex A N).obj n).Carrier)
    (ψ : ((homComplex A N).obj m).Carrier) (a : A.ring.Carrier) :
    (cast h ψ).fn a = cast (congrArg (fun k => (N.obj k).Carrier) hmn) (ψ.fn a) := by
  subst hmn; rfl

def build {R : CommRingData} {A : RAlgebra R} {p : Nat}
    (mu : Fin p → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData))
    (P : ModData R.toRingData) (c : Fin p → P.Carrier) : ModHom (restrictMod A (regMod A.ring)) P where
  fn a := finSum P p (fun j => P.smul ((mu j).fn a) (c j))
  map_add x y := by
    show finSum P p (fun j => P.smul ((mu j).fn (A.ring.add x y)) (c j)) =
      P.add (finSum P p (fun j => P.smul ((mu j).fn x) (c j))) (finSum P p (fun j => P.smul ((mu j).fn y) (c j)))
    rw [← finSum_add']
    exact finSum_congr' P p (fun j => by rw [(mu j).map_add, P.add_smul])
  map_smul r x := by
    show finSum P p (fun j => P.smul ((mu j).fn (A.ring.mul (A.algMap r) x)) (c j)) =
      P.smul r (finSum P p (fun j => P.smul ((mu j).fn x) (c j)))
    rw [finSum_smul']
    exact finSum_congr' P p (fun j => by rw [(mu j).map_smul, P.mul_smul])

theorem expandA {R : CommRingData} {A : RAlgebra R} {p : Nat} (e : Fin p → A.ring.Carrier)
    (mu : Fin p → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData))
    (hA : ∀ x, finSum (restrictMod A (regMod A.ring)) p (fun i => (restrictMod A (regMod A.ring)).smul ((mu i).fn x) (e i)) = x)
    (P : ModData R.toRingData) (z : ModHom (restrictMod A (regMod A.ring)) P) (a : A.ring.Carrier) :
    z.fn a = finSum P p (fun j => P.smul ((mu j).fn a) (z.fn (e j))) := by
  have h1 := congrArg z.fn (hA a)
  rw [← h1, hom_finSum]
  exact finSum_congr' P p (fun j => z.map_smul _ _)

theorem homMod_fn_finSum {R : CommRingData} (A : RAlgebra R) (P : ModData R.toRingData) :
    ∀ (k : Nat) (f : Fin k → (homMod A P).Carrier) (b : A.ring.Carrier),
      (finSum (homMod A P) k f).fn b = finSum P k (fun t => (f t).fn b)
  | 0, _, _ => rfl
  | k + 1, f, b => congrArg (fun z => P.add z ((f ⟨k, Nat.lt_succ_self k⟩).fn b))
      (homMod_fn_finSum A P k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) b)

theorem part3c (R : CommRingData) (A : RAlgebra R) (hsep : IsSeparable A) (M : ChainComplex A.ring) :
    ∃ (η : ChainMap M (homComplex A (restrictComplex A M)))
          (ρ : ChainMap (homComplex A (restrictComplex A M)) M),
          ∀ (n : Int) (x : (M.obj n).Carrier), (ρ.f n).fn ((η.f n).fn x) = x := by
  obtain ⟨r, xs, ys, hxy, hsep⟩ := hsep
  let ρn : ∀ n : Int, ModHom ((homComplex A (restrictComplex A M)).obj n) (M.obj n) := fun n =>
    { fn := fun φ => finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (φ.fn (ys k)))
      map_add := fun φ ψ => by
        show finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) ((M.obj n).add (φ.fn (ys k)) (ψ.fn (ys k)))) =
          (M.obj n).add (finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (φ.fn (ys k))))
            (finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (ψ.fn (ys k))))
        rw [← finSum_add']
        exact finSum_congr' _ r (fun k => (M.obj n).smul_add _ _ _)
      map_smul := fun a φ => by
        show finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (φ.fn (A.ring.mul (ys k) a))) =
          (M.obj n).smul a (finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (φ.fn (ys k))))
        let Bf : RBilinear A (restrictMod A (M.obj n)) :=
          { fn := fun s t => (M.obj n).smul s (φ.fn t)
            map_add_left := fun x1 x2 y => (M.obj n).add_smul _ _ _
            map_add_right := fun x y1 y2 => by
              show (M.obj n).smul x (φ.fn (A.ring.add y1 y2)) = (M.obj n).add _ _
              rw [φ.map_add]; exact (M.obj n).smul_add _ _ _
            map_smul_left := fun c x y => (M.obj n).mul_smul _ _ _
            map_smul_right := fun c x y => by
              show (M.obj n).smul x (φ.fn (A.ring.mul (A.algMap c) y)) =
                (M.obj n).smul (A.algMap c) ((M.obj n).smul x (φ.fn y))
              rw [φ.map_smul]
              show (M.obj n).smul x ((M.obj n).smul (A.algMap c) (φ.fn y)) = _
              exact ((M.obj n).mul_smul x (A.algMap c) (φ.fn y)).symm.trans
                ((congrArg (fun t => (M.obj n).smul t (φ.fn y)) (A.map_central c x)).symm.trans
                  ((M.obj n).mul_smul (A.algMap c) x (φ.fn y))) }
        have hs := hsep (restrictMod A (M.obj n)) Bf a
        rw [finSum_restrict, finSum_restrict] at hs
        rw [finSum_smul']
        refine hs.symm.trans ?_
        exact finSum_congr' _ r (fun k => (M.obj n).mul_smul _ _ _) }
  refine ⟨{ f := fun n =>
              { fn := fun x =>
                  { fn := fun b => (M.obj n).smul b x
                    map_add := fun b1 b2 => (M.obj n).add_smul b1 b2 x
                    map_smul := fun c b => (M.obj n).mul_smul _ _ _ }
                map_add := fun x y => ModHom.ext' (fun b => (M.obj n).smul_add b x y)
                map_smul := fun a x => ModHom.ext' (fun b => ((M.obj n).mul_smul b a x).symm) }
            comm := fun n x => ModHom.ext' (fun b => (M.d n).map_smul b x) },
          { f := ρn
            comm := fun n φ => by
              show (M.d n).fn (finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) (φ.fn (ys k)))) =
                finSum (M.obj (n - 1)) r (fun k => (M.obj (n - 1)).smul (xs k) ((M.d n).fn (φ.fn (ys k))))
              rw [hom_finSum]
              exact finSum_congr' _ r (fun k => (M.d n).map_smul _ _) }, fun n x => ?_⟩
  show finSum (M.obj n) r (fun k => (M.obj n).smul (xs k) ((M.obj n).smul (ys k) x)) = x
  rw [finSum_congr' _ r (fun k => ((M.obj n).mul_smul (xs k) (ys k) x).symm), ← smul_finSum', hxy, (M.obj n).one_smul]

theorem part3d (R : CommRingData) (A : RAlgebra R) (hfg : IsFGProjective (restrictMod A (regMod A.ring)))
    (Q N : ChainComplex R.toRingData) (g : ChainMap Q N) (hq : IsQuasiIso g) :
    IsQuasiIso (homChainMap A g) := by
  obtain ⟨p, e, mu, hA⟩ := hfg
  intro n
  constructor
  · intro z hz
    have hz' : ∀ b, (N.d n).fn (z.fn b) = (N.obj (n - 1)).zero := fun b =>
      congrArg (fun φ : ((homComplex A N).obj (n - 1)).Carrier => φ.fn b) hz
    obtain ⟨X, hX⟩ := choice' (fun j => (hq n).1 (z.fn (e j)) (hz' (e j)))
    obtain ⟨Bb, hB⟩ := choice' hX
    refine ⟨build mu (Q.obj n) X, build mu (N.obj (n + 1)) Bb, ?_, ?_⟩
    · apply ModHom.ext'; intro a
      show (Q.d n).fn (finSum (Q.obj n) p (fun j => (Q.obj n).smul ((mu j).fn a) (X j))) = (Q.obj (n - 1)).zero
      rw [hom_finSum]
      have h0 : ∀ j, (Q.d n).fn ((Q.obj n).smul ((mu j).fn a) (X j)) = (Q.obj (n - 1)).zero := fun j => by
        rw [(Q.d n).map_smul, (hB j).1, smul_zero']
      rw [finSum_congr' _ p h0, finSum_zero']
    · apply ModHom.ext'; intro a
      rw [cast_fn' A N (Int.add_sub_cancel n 1)]
      show (N.obj n).add ((g.f n).fn (finSum (Q.obj n) p (fun j => (Q.obj n).smul ((mu j).fn a) (X j))))
          ((N.obj n).neg (z.fn a)) =
        cast _ ((N.d (n + 1)).fn (finSum (N.obj (n + 1)) p (fun j => (N.obj (n + 1)).smul ((mu j).fn a) (Bb j))))
      rw [hom_finSum, hom_finSum, expandA e mu hA _ z a, cast_finSum' N (Int.add_sub_cancel n 1),
        ← finSum_neg', ← finSum_add']
      apply finSum_congr'; intro j
      rw [(g.f n).map_smul, (N.d (n + 1)).map_smul, cast_smul' N (Int.add_sub_cancel n 1), ← smul_neg',
        ← (N.obj n).smul_add, (hB j).2]
  · intro x b hx hgb
    have hx' : ∀ a, (Q.d n).fn (x.fn a) = (Q.obj (n - 1)).zero := fun a =>
      congrArg (fun φ : ((homComplex A Q).obj (n - 1)).Carrier => φ.fn a) hx
    have hgb' : ∀ a, (g.f n).fn (x.fn a) = cast (congrArg (fun k => (N.obj k).Carrier) (Int.add_sub_cancel n 1))
        ((N.d (n + 1)).fn (b.fn a)) := fun a => by
      have h1 : (((homChainMap A g).f n).fn x).fn a = (@cast _ ((homComplex A N).obj n).Carrier _ (((homComplex A N).d (n + 1)).fn b)).fn a :=
        congrArg (fun φ : ((homComplex A N).obj n).Carrier => φ.fn a) hgb
      rw [cast_fn' A N (Int.add_sub_cancel n 1)] at h1
      exact h1
    obtain ⟨Cc, hC⟩ := choice' (fun j => (hq n).2 (x.fn (e j)) (b.fn (e j)) (hx' (e j)) (hgb' (e j)))
    refine ⟨build mu (Q.obj (n + 1)) Cc, ?_⟩
    apply ModHom.ext'; intro a
    rw [cast_fn' A Q (Int.add_sub_cancel n 1)]
    show x.fn a = cast _ ((Q.d (n + 1)).fn (finSum (Q.obj (n + 1)) p (fun j => (Q.obj (n + 1)).smul ((mu j).fn a) (Cc j))))
    rw [expandA e mu hA _ x a, hom_finSum, cast_finSum' Q (Int.add_sub_cancel n 1)]
    apply finSum_congr'; intro j
    rw [(Q.d (n + 1)).map_smul, cast_smul' Q (Int.add_sub_cancel n 1), hC j]

theorem part3e (R : CommRingData) (A : RAlgebra R) (hfg : IsFGProjective (restrictMod A (regMod A.ring)))
    (hsep : IsSeparable A) (Q : ChainComplex R.toRingData) (hQ : IsBoundedFGProj Q) :
    IsBoundedFGProj (homComplex A Q) := by
  obtain ⟨⟨lo, hi, hb⟩, hf⟩ := hQ
  refine ⟨⟨lo, hi, fun n hn φ => ModHom.ext' (fun a => hb n hn (φ.fn a))⟩, fun n => ?_⟩
  apply (part2 R A hfg hsep ((homComplex A Q).obj n)).mpr
  show IsFGProjective (restrictMod A (homMod A (Q.obj n)))
  obtain ⟨p, e, mu, hA⟩ := hfg
  obtain ⟨q, w, nu, hP⟩ := hf n
  let P := Q.obj n
  let E : Fin p → Fin q → ModHom (restrictMod A (regMod A.ring)) P := fun j l =>
    { fn := fun b => P.smul ((mu j).fn b) (w l)
      map_add := fun x y => by
        show P.smul ((mu j).fn (A.ring.add x y)) (w l) = P.add _ _
        rw [(mu j).map_add, P.add_smul]
      map_smul := fun c x => by
        show P.smul ((mu j).fn (A.ring.mul (A.algMap c) x)) (w l) = P.smul c _
        rw [(mu j).map_smul, P.mul_smul] }
  let Θ : Fin p → Fin q → ModHom (restrictMod A (homMod A P)) (regMod R.toRingData) := fun j l =>
    { fn := fun φ => (nu l).fn (φ.fn (e j))
      map_add := fun φ ψ => (nu l).map_add _ _
      map_smul := fun c φ => by
        show (nu l).fn (φ.fn (A.ring.mul (e j) (A.algMap c))) = R.mul c ((nu l).fn (φ.fn (e j)))
        have hφ : φ.fn (A.ring.mul (A.algMap c) (e j)) = P.smul c (φ.fn (e j)) := φ.map_smul c (e j)
        rw [← A.map_central, hφ, (nu l).map_smul] }
  refine fgp_of_double (restrictMod A (homMod A P)) p q E Θ ?_
  intro φ
  rw [finSum_restrict]
  apply ModHom.ext'; intro b
  rw [homMod_fn_finSum]
  have e1 : ∀ j, (finSum (restrictMod A (homMod A P)) q
      (fun l => (restrictMod A (homMod A P)).smul ((Θ j l).fn φ) (E j l))).fn b =
      P.smul ((mu j).fn b) (φ.fn (e j)) := fun j => by
    rw [finSum_restrict, homMod_fn_finSum]
    have e2 : ∀ l, ((restrictMod A (homMod A P)).smul ((Θ j l).fn φ) (E j l)).fn b =
        P.smul ((mu j).fn b) (P.smul ((nu l).fn (φ.fn (e j))) (w l)) := fun l => by
      show P.smul ((mu j).fn (A.ring.mul b (A.algMap ((nu l).fn (φ.fn (e j)))))) (w l) = _
      rw [← A.map_central, (mu j).map_smul, ← P.mul_smul]
      show P.smul (R.mul _ _) (w l) = P.smul (R.mul _ _) (w l)
      rw [R.mul_comm]
    rw [finSum_congr' P q e2, ← finSum_smul']
    have hP' := hP (φ.fn (e j))
    rw [hP']
  rw [finSum_congr' P p e1]
  exact (expandA e mu hA P φ b).symm

theorem ds_val_finSum {B : RingData} (I : Type) (F : I → ModData B) :
    ∀ (k : Nat) (f : Fin k → (directSumMod I F).Carrier) (i : I),
      (finSum (directSumMod I F) k f).val i = finSum (F i) k (fun t => (f t).val i)
  | 0, _, _ => rfl
  | k + 1, f, i => congrArg (fun z => (F i).add z ((f ⟨k, Nat.lt_succ_self k⟩).val i))
      (ds_val_finSum I F k (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) i)

theorem cast_val' {B : RingData} {I : Type} (C : I → ChainComplex B) {m n : Int} (hmn : m = n)
    (h : ((directSumComplex I C).obj m).Carrier = ((directSumComplex I C).obj n).Carrier)
    (v : ((directSumComplex I C).obj m).Carrier) (i : I) :
    (cast h v).val i = cast (congrArg (fun k => ((C i).obj k).Carrier) hmn) (v.val i) := by
  subst hmn; rfl

def bigU {I : Type} : (p : Nat) → (Fin p → List I) → List I
  | 0, _ => []
  | k + 1, L => bigU k (fun j => L ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++ L ⟨k, Nat.lt_succ_self k⟩

theorem mem_bigU {I : Type} : ∀ (p : Nat) (L : Fin p → List I) (j : Fin p) (i : I), i ∈ L j → i ∈ bigU p L
  | 0, _, j, _, _ => absurd j.isLt (Nat.not_lt_zero _)
  | k + 1, L, j, i, hj => by
    show i ∈ bigU k (fun j => L ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++ L ⟨k, Nat.lt_succ_self k⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
    · exact List.mem_append_left _ (mem_bigU k (fun j => L ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨j.val, hlt⟩ i hj)
    · apply List.mem_append_right
      have : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.eq_of_val_eq heq
      rw [← this]; exact hj

theorem not_mem_bigU {I : Type} (p : Nat) (L : Fin p → List I) (i : I) (hi : i ∉ bigU p L) (j : Fin p) :
    i ∉ L j := fun hj => hi (mem_bigU p L j i hj)

theorem ds_val_finSum' {B : RingData} {I : Type} (C : I → ChainComplex B) (n : Int) (k : Nat)
    (f : Fin k → ((directSumComplex I C).obj n).Carrier) (i : I) :
    (finSum ((directSumComplex I C).obj n) k f).val i = finSum ((C i).obj n) k (fun t => (f t).val i) :=
  ds_val_finSum I (fun i => (C i).obj n) k f i

theorem restrict_hom_finSum {R : CommRingData} (A : RAlgebra R) (M : ChainComplex A.ring) (n : Int)
    {Y : ModData R.toRingData} (φ : ModHom ((restrictComplex A M).obj n) Y) (k : Nat)
    (fs : Fin k → (M.obj n).Carrier) :
    φ.fn (finSum (M.obj n) k fs) = finSum Y k (fun j => φ.fn (fs j)) := by
  have h1 := hom_finSum φ k fs
  have h2 : finSum ((restrictComplex A M).obj n) k fs = finSum (M.obj n) k fs := finSum_restrict A (M.obj n) k fs
  rw [h2] at h1; exact h1

def avg {R : CommRingData} {A : RAlgebra R} {r : Nat} (xs ys : Fin r → A.ring.Carrier)
    (hsep : ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a : A.ring.Carrier),
      finSum N r (fun k => B.fn (A.ring.mul a (xs k)) (ys k)) = finSum N r (fun k => B.fn (xs k) (A.ring.mul (ys k) a)))
    {X Y : ModData A.ring} (ψ : X.Carrier → Y.Carrier)
    (hadd : ∀ x y, ψ (X.add x y) = Y.add (ψ x) (ψ y))
    (hsm : ∀ c x, ψ (X.smul (A.algMap c) x) = Y.smul (A.algMap c) (ψ x)) : ModHom X Y where
  fn x := finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) x)))
  map_add x1 x2 := by
    show finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) (X.add x1 x2)))) =
      Y.add (finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) x1))))
        (finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) x2))))
    rw [← finSum_add']
    exact finSum_congr' Y r (fun k => by rw [X.smul_add, hadd, Y.smul_add])
  map_smul a x := by
    show finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) (X.smul a x)))) =
      Y.smul a (finSum Y r (fun k => Y.smul (xs k) (ψ (X.smul (ys k) x))))
    let Bf : RBilinear A (restrictMod A Y) :=
      { fn := fun s t => Y.smul s (ψ (X.smul t x))
        map_add_left := fun x1 x2 y => Y.add_smul _ _ _
        map_add_right := fun s y1 y2 => by
          show Y.smul s (ψ (X.smul (A.ring.add y1 y2) x)) = Y.add _ _
          rw [X.add_smul, hadd, Y.smul_add]
        map_smul_left := fun c s y => Y.mul_smul _ _ _
        map_smul_right := fun c s y => by
          show Y.smul s (ψ (X.smul (A.ring.mul (A.algMap c) y) x)) = Y.smul (A.algMap c) (Y.smul s (ψ (X.smul y x)))
          rw [X.mul_smul, hsm, ← Y.mul_smul, ← Y.mul_smul, A.map_central] }
    have hs := hsep (restrictMod A Y) Bf a
    rw [finSum_restrict, finSum_restrict] at hs
    rw [finSum_smul']
    have e1 : ∀ k, Y.smul (xs k) (ψ (X.smul (ys k) (X.smul a x))) = Bf.fn (xs k) (A.ring.mul (ys k) a) := fun k => by
      show _ = Y.smul (xs k) (ψ (X.smul (A.ring.mul (ys k) a) x))
      rw [X.mul_smul]
    rw [finSum_congr' Y r e1, ← hs]
    exact finSum_congr' Y r (fun k => Y.mul_smul _ _ _)

theorem part4b (R : CommRingData) (A : RAlgebra R) (hsep : IsSeparable A) (M : ChainComplex A.ring)
    (hc : IsCompactInK (restrictComplex A M)) : IsCompactInK M := by
  obtain ⟨r, xs, ys, hxy, hsep⟩ := hsep
  intro I F f
  let f' : ChainMap (restrictComplex A M) (directSumComplex I (fun i => restrictComplex A (F i))) :=
    { f := fun n => { fn := (f.f n).fn, map_add := (f.f n).map_add,
                      map_smul := fun c x => (f.f n).map_smul (A.algMap c) x }
      comm := f.comm }
  obtain ⟨S, g', hS, ⟨h'⟩⟩ := hc I (fun i => restrictComplex A (F i)) f'
  let gf : ∀ n : Int, ModHom (M.obj n) ((directSumComplex I F).obj n) := fun n =>
    avg xs ys hsep (X := M.obj n) (Y := (directSumComplex I F).obj n) (g'.f n).fn (g'.f n).map_add
      (fun c x => (g'.f n).map_smul c x)
  let hf : ∀ n : Int, ModHom (M.obj n) ((directSumComplex I F).obj (n + 1)) := fun n =>
    avg xs ys hsep (X := M.obj n) (Y := (directSumComplex I F).obj (n + 1)) (h'.h n).fn (h'.h n).map_add
      (fun c x => (h'.h n).map_smul c x)
  let g : ChainMap M (directSumComplex I F) :=
    { f := gf
      comm := fun n x => by
        show ((directSumComplex I F).d n).fn (finSum ((directSumComplex I F).obj n) r
            (fun k => ((directSumComplex I F).obj n).smul (xs k) ((g'.f n).fn ((M.obj n).smul (ys k) x)))) =
          finSum ((directSumComplex I F).obj (n - 1)) r
            (fun k => ((directSumComplex I F).obj (n - 1)).smul (xs k) ((g'.f (n - 1)).fn ((M.obj (n - 1)).smul (ys k) ((M.d n).fn x))))
        rw [hom_finSum]
        apply finSum_congr'; intro k
        refine (((directSumComplex I F).d n).map_smul (xs k) _).trans ?_
        congr 1
        exact (g'.comm n ((M.obj n).smul (ys k) x)).trans (congrArg (g'.f (n - 1)).fn ((M.d n).map_smul (ys k) x)) }
  refine ⟨S, g, fun n x i hi => ?_, ⟨{ h := hf, homotopy := fun n x => ?_ }⟩⟩
  · show (finSum ((directSumComplex I F).obj n) r
        (fun k => ((directSumComplex I F).obj n).smul (xs k) ((g'.f n).fn ((M.obj n).smul (ys k) x)))).val i = _
    rw [ds_val_finSum' F]
    have e : ∀ k, (((directSumComplex I F).obj n).smul (xs k) ((g'.f n).fn ((M.obj n).smul (ys k) x))).val i =
        ((F i).obj n).zero := fun k =>
      (congrArg (((F i).obj n).smul (xs k)) (hS n ((M.obj n).smul (ys k) x) i hi)).trans (smul_zero' _ _)
    rw [finSum_congr' _ r e, finSum_zero']
  · have hfx : (f.f n).fn x = finSum ((directSumComplex I F).obj n) r
        (fun k => ((directSumComplex I F).obj n).smul (xs k) ((f.f n).fn ((M.obj n).smul (ys k) x))) := by
      have e : ∀ k, ((directSumComplex I F).obj n).smul (xs k) ((f.f n).fn ((M.obj n).smul (ys k) x)) =
          ((directSumComplex I F).obj n).smul (A.ring.mul (xs k) (ys k)) ((f.f n).fn x) := fun k => by
        rw [(f.f n).map_smul, ((directSumComplex I F).obj n).mul_smul]
      rw [finSum_congr' _ r e, ← smul_finSum', hxy, ((directSumComplex I F).obj n).one_smul]
    have p1 : ((directSumComplex I F).obj (n + 1 - 1)).Carrier = ((directSumComplex I F).obj n).Carrier := by
      rw [Int.add_sub_cancel]
    have p2 : ((directSumComplex I F).obj (n - 1 + 1)).Carrier = ((directSumComplex I F).obj n).Carrier := by
      rw [Int.sub_add_cancel]
    have E : ∀ k, ((directSumComplex I F).obj n).add
        (((directSumComplex I F).obj n).smul (xs k) ((f.f n).fn ((M.obj n).smul (ys k) x)))
        (((directSumComplex I F).obj n).neg (((directSumComplex I F).obj n).smul (xs k) ((g'.f n).fn ((M.obj n).smul (ys k) x)))) =
        ((directSumComplex I F).obj n).add
          (((directSumComplex I F).obj n).smul (xs k)
            (@cast _ ((directSumComplex I F).obj n).Carrier p1
              (((directSumComplex I F).d (n + 1)).fn ((h'.h n).fn ((M.obj n).smul (ys k) x)))))
          (((directSumComplex I F).obj n).smul (xs k)
            (@cast _ ((directSumComplex I F).obj n).Carrier p2
              ((h'.h (n - 1)).fn ((M.obj (n - 1)).smul (ys k) ((M.d n).fn x))))) := fun k => by
      have H := h'.homotopy n ((M.obj n).smul (ys k) x)
      exact (congrArg (((directSumComplex I F).obj n).add _) (smul_neg' ((directSumComplex I F).obj n) (xs k) _).symm).trans
        ((((directSumComplex I F).obj n).smul_add _ _ _).symm.trans
          ((congrArg (((directSumComplex I F).obj n).smul (xs k))
            (H.trans (congrArg (fun z => ((directSumComplex I F).obj n).add
              (@cast _ ((directSumComplex I F).obj n).Carrier p1
                (((directSumComplex I F).d (n + 1)).fn ((h'.h n).fn ((M.obj n).smul (ys k) x))))
              (@cast _ ((directSumComplex I F).obj n).Carrier p2 ((h'.h (n - 1)).fn z)))
              ((M.d n).map_smul (ys k) x)))).trans
            (((directSumComplex I F).obj n).smul_add _ _ _)))
    show ((directSumComplex I F).obj n).add ((f.f n).fn x)
        (((directSumComplex I F).obj n).neg (finSum ((directSumComplex I F).obj n) r
          (fun k => ((directSumComplex I F).obj n).smul (xs k) ((g'.f n).fn ((M.obj n).smul (ys k) x))))) =
      ((directSumComplex I F).obj n).add
        (@cast ((directSumComplex I F).obj (n + 1 - 1)).Carrier ((directSumComplex I F).obj n).Carrier p1
          (((directSumComplex I F).d (n + 1)).fn (finSum ((directSumComplex I F).obj (n + 1)) r
            (fun k => ((directSumComplex I F).obj (n + 1)).smul (xs k) ((h'.h n).fn ((M.obj n).smul (ys k) x))))))
        (@cast ((directSumComplex I F).obj (n - 1 + 1)).Carrier ((directSumComplex I F).obj n).Carrier p2
          (finSum ((directSumComplex I F).obj (n - 1 + 1)) r
            (fun k => ((directSumComplex I F).obj (n - 1 + 1)).smul (xs k)
              ((h'.h (n - 1)).fn ((M.obj (n - 1)).smul (ys k) ((M.d n).fn x))))))
    rw [hfx, hom_finSum, cast_finSum' (directSumComplex I F) (Int.add_sub_cancel n 1),
      cast_finSum' (directSumComplex I F) (Int.sub_add_cancel n 1), ← finSum_neg', ← finSum_add', ← finSum_add']
    apply finSum_congr'; intro k
    have r1 := (congrArg (@cast _ ((directSumComplex I F).obj n).Carrier p1)
      (((directSumComplex I F).d (n + 1)).map_smul (xs k) ((h'.h n).fn ((M.obj n).smul (ys k) x)))).trans
      (cast_smul' (directSumComplex I F) (Int.add_sub_cancel n 1) p1 (xs k) _)
    have r2 := cast_smul' (directSumComplex I F) (Int.sub_add_cancel n 1) p2 (xs k)
      ((h'.h (n - 1)).fn ((M.obj (n - 1)).smul (ys k) ((M.d n).fn x)))
    exact (E k).trans (congrArg₂ ((directSumComplex I F).obj n).add r1.symm r2.symm)

theorem part4a (R : CommRingData) (A : RAlgebra R) (hfg : IsFGProjective (restrictMod A (regMod A.ring)))
    (M : ChainComplex A.ring) (hc : IsCompactInK M) : IsCompactInK (restrictComplex A M) := by
  obtain ⟨p, e, mu, hA⟩ := hfg
  intro I G f
  have hexp : ∀ n (b : A.ring.Carrier) (x : (M.obj n).Carrier), (M.obj n).smul b x =
      finSum (M.obj n) p (fun j => (M.obj n).smul (A.algMap ((mu j).fn b)) ((M.obj n).smul (e j) x)) := by
    intro n b x
    have h1 := hA b
    rw [finSum_restrict] at h1
    calc (M.obj n).smul b x = (M.obj n).smul (finSum (regMod A.ring) p
          (fun i => (restrictMod A (regMod A.ring)).smul ((mu i).fn b) (e i))) x := by rw [h1]
      _ = _ := by
        rw [smul_finSum']
        exact finSum_congr' _ p (fun j => (M.obj n).mul_smul _ _ _)
  let fi : ∀ (n : Int) (x : (M.obj n).Carrier) (i : I), ModHom (restrictMod A (regMod A.ring)) ((G i).obj n) :=
    fun n x i =>
    { fn := fun b => ((f.f n).fn ((M.obj n).smul b x)).val i
      map_add := fun b1 b2 => congrArg (fun v : ((directSumComplex I G).obj n).Carrier => v.val i)
        ((congrArg (f.f n).fn ((M.obj n).add_smul b1 b2 x)).trans ((f.f n).map_add _ _))
      map_smul := fun c b => congrArg (fun v : ((directSumComplex I G).obj n).Carrier => v.val i)
        ((congrArg (f.f n).fn ((M.obj n).mul_smul (A.algMap c) b x)).trans ((f.f n).map_smul _ _)) }
  have supp : ∀ n x, ∃ S : List I, ∀ i, i ∉ S → fi n x i = (homMod A ((G i).obj n)).zero := by
    intro n x
    obtain ⟨Sf, hSf⟩ := choice' (fun j => ((f.f n).fn ((M.obj n).smul (e j) x)).property)
    refine ⟨bigU p Sf, fun i hi => ModHom.ext' (fun b => ?_)⟩
    show ((f.f n).fn ((M.obj n).smul b x)).val i = ((G i).obj n).zero
    rw [hexp n b x, restrict_hom_finSum A M n (f.f n), ds_val_finSum' G n]
    have e1 : ∀ j, ((f.f n).fn ((M.obj n).smul (A.algMap ((mu j).fn b)) ((M.obj n).smul (e j) x))).val i =
        ((G i).obj n).zero := fun j =>
      (congrArg (fun v : ((directSumComplex I G).obj n).Carrier => v.val i)
        ((f.f n).map_smul ((mu j).fn b) ((M.obj n).smul (e j) x))).trans
        ((congrArg (((G i).obj n).smul ((mu j).fn b)) (hSf j i (not_mem_bigU p Sf i hi j))).trans (smul_zero' _ _))
    rw [finSum_congr' _ p e1, finSum_zero']
  let fs : ChainMap M (directSumComplex I (fun i => homComplex A (G i))) :=
    { f := fun n =>
        { fn := fun x => ⟨fun i => fi n x i, supp n x⟩
          map_add := fun x y => Subtype.ext (funext fun i => ModHom.ext' fun b => by
            show ((f.f n).fn ((M.obj n).smul b ((M.obj n).add x y))).val i =
              ((G i).obj n).add (((f.f n).fn ((M.obj n).smul b x)).val i) (((f.f n).fn ((M.obj n).smul b y)).val i)
            exact congrArg (fun v : ((directSumComplex I G).obj n).Carrier => v.val i)
              ((congrArg (f.f n).fn ((M.obj n).smul_add b x y)).trans ((f.f n).map_add _ _)))
          map_smul := fun a x => Subtype.ext (funext fun i => ModHom.ext' fun b => by
            show ((f.f n).fn ((M.obj n).smul b ((M.obj n).smul a x))).val i =
              ((f.f n).fn ((M.obj n).smul (A.ring.mul b a) x)).val i
            rw [(M.obj n).mul_smul]) }
      comm := fun n x => Subtype.ext (funext fun i => ModHom.ext' fun b => by
        show ((G i).d n).fn (((f.f n).fn ((M.obj n).smul b x)).val i) =
          ((f.f (n - 1)).fn ((M.obj (n - 1)).smul b ((M.d n).fn x))).val i
        exact (congrArg (fun v : ((directSumComplex I G).obj (n - 1)).Carrier => v.val i) (f.comm n ((M.obj n).smul b x))).trans
          (congrArg (fun y => ((f.f (n - 1)).fn y).val i) ((M.d n).map_smul b x))) }
  obtain ⟨S, gs, hS, ⟨hs⟩⟩ := hc I (fun i => homComplex A (G i)) fs
  have ev : ∀ (k : Int) (v : ((directSumComplex I (fun i => homComplex A (G i))).obj k).Carrier),
      ∃ S' : List I, ∀ i, i ∉ S' → (v.val i).fn A.ring.one = ((G i).obj k).zero := fun k v => by
    obtain ⟨S', hS'⟩ := v.property
    exact ⟨S', fun i hi => congrArg (fun φ : ((homComplex A (G i)).obj k).Carrier => φ.fn A.ring.one) (hS' i hi)⟩
  let evm : ∀ (k k' : Int) (φ : ModHom (M.obj k) ((directSumComplex I (fun i => homComplex A (G i))).obj k')),
      ModHom ((restrictComplex A M).obj k) ((directSumComplex I G).obj k') := fun k k' φ =>
    { fn := fun x => ⟨fun i => ((φ.fn x).val i).fn A.ring.one, ev k' (φ.fn x)⟩
      map_add := fun x y => Subtype.ext (funext fun i =>
        congrArg (fun v : ((directSumComplex I (fun i => homComplex A (G i))).obj k').Carrier => (v.val i).fn A.ring.one)
          (φ.map_add x y))
      map_smul := fun c x => Subtype.ext (funext fun i => by
        have h1 := congrArg (fun v : ((directSumComplex I (fun i => homComplex A (G i))).obj k').Carrier =>
          (v.val i).fn A.ring.one) (φ.map_smul (A.algMap c) x)
        have h2 : A.ring.mul A.ring.one (A.algMap c) = A.ring.mul (A.algMap c) A.ring.one := by
          rw [A.ring.one_mul, A.ring.mul_one]
        exact h1.trans ((congrArg ((φ.fn x).val i).fn h2).trans (((φ.fn x).val i).map_smul c A.ring.one))) }
  refine ⟨S, { f := fun n => evm n n (gs.f n), comm := fun n x => ?_ }, fun n x i hi => ?_,
    ⟨{ h := fun n => evm n (n + 1) (hs.h n), homotopy := fun n x => ?_ }⟩⟩
  · apply Subtype.ext; funext i
    exact congrArg (fun v : ((directSumComplex I (fun i => homComplex A (G i))).obj (n - 1)).Carrier =>
      (v.val i).fn A.ring.one) (gs.comm n x)
  · show (((gs.f n).fn x).val i).fn A.ring.one = ((G i).obj n).zero
    exact congrArg (fun φ : ((homComplex A (G i)).obj n).Carrier => φ.fn A.ring.one) (hS n x i hi)
  · apply Subtype.ext; funext i
    have H : ((G i).obj n).add (((f.f n).fn ((M.obj n).smul A.ring.one x)).val i)
          (((G i).obj n).neg ((((gs.f n).fn x).val i).fn A.ring.one)) =
        ((G i).obj n).add
          (((@cast ((directSumComplex I (fun i => homComplex A (G i))).obj (n + 1 - 1)).Carrier
            ((directSumComplex I (fun i => homComplex A (G i))).obj n).Carrier (by rw [Int.add_sub_cancel])
            (((directSumComplex I (fun i => homComplex A (G i))).d (n + 1)).fn ((hs.h n).fn x))).val i).fn A.ring.one)
          (((@cast ((directSumComplex I (fun i => homComplex A (G i))).obj (n - 1 + 1)).Carrier
            ((directSumComplex I (fun i => homComplex A (G i))).obj n).Carrier (by rw [Int.sub_add_cancel])
            ((hs.h (n - 1)).fn ((M.d n).fn x))).val i).fn A.ring.one) :=
      congrArg (fun v : ((directSumComplex I (fun i => homComplex A (G i))).obj n).Carrier => (v.val i).fn A.ring.one)
        (hs.homotopy n x)
    have h1s : (f.f n).fn ((M.obj n).smul A.ring.one x) = (f.f n).fn x :=
      congrArg (f.f n).fn ((M.obj n).one_smul x)
    rw [h1s] at H
    rw [cast_val' (fun i => homComplex A (G i)) (Int.add_sub_cancel n 1),
      cast_val' (fun i => homComplex A (G i)) (Int.sub_add_cancel n 1),
      cast_fn' A (G i) (Int.add_sub_cancel n 1), cast_fn' A (G i) (Int.sub_add_cancel n 1)] at H
    show ((G i).obj n).add (((f.f n).fn x).val i) (((G i).obj n).neg ((((gs.f n).fn x).val i).fn A.ring.one)) =
      ((G i).obj n).add
        ((@cast ((directSumComplex I G).obj (n + 1 - 1)).Carrier ((directSumComplex I G).obj n).Carrier
          (by rw [Int.add_sub_cancel]) (((directSumComplex I G).d (n + 1)).fn ((evm n (n + 1) (hs.h n)).fn x))).val i)
        ((@cast ((directSumComplex I G).obj (n - 1 + 1)).Carrier ((directSumComplex I G).obj n).Carrier
          (by rw [Int.sub_add_cancel])
          ((evm (n - 1) (n - 1 + 1) (hs.h (n - 1))).fn (((restrictComplex A M).d n).fn x))).val i)
    rw [cast_val' G (Int.add_sub_cancel n 1), cast_val' G (Int.sub_add_cancel n 1)]
    exact H

end OMA.P_mo_266447

open OMA.P_mo_266447

theorem OMA.solution : type_of% @OMA.S_mo_266447.main := by
  refine ⟨fun R A hA => ⟨hA.1, part1 R A hA⟩, fun R A hfg hsep M => part2 R A hfg hsep M,
    fun R A hfg hsep => ⟨fun M N f => Iff.rfl,
      fun P => ⟨fun ⟨hb, hf⟩ => ⟨hb, fun n => (part2 R A hfg hsep (P.obj n)).mp (hf n)⟩,
        fun ⟨hb, hf⟩ => ⟨hb, fun n => (part2 R A hfg hsep (P.obj n)).mpr (hf n)⟩⟩,
      part3c R A hsep, fun Q N g hg => part3d R A hfg Q N g hg, fun Q hQ => part3e R A hfg hsep Q hQ⟩,
    fun R A hfg hsep M => ⟨part4a R A hfg M, part4b R A hsep M⟩⟩
