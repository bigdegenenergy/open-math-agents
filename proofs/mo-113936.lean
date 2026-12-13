import OMAStatements.S_mo_113936

open OMA.S_mo_113936

namespace OMA.P_mo_113936

lemma addZero {K : Type} (R : RingData K) (a : K) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma negAdd {K : Type} (R : RingData K) (a : K) :
    R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

lemma zeroMul {K : Type} (R : RingData K) (a : K) :
    R.mul R.zero a = R.zero := by
  let b := R.mul R.zero a
  have h : b = R.add b b := by
    simpa only [R.zero_add] using R.right_distrib R.zero R.zero a
  calc
    b = R.add (R.neg b) (R.add b b) := by
      rw [← R.add_assoc, negAdd, R.zero_add]
    _ = R.add (R.neg b) b := by rw [← h]
    _ = R.zero := negAdd R b

lemma towerDiff {K : Type} (R : RingData K) (F : IdealFiltration R)
    (t : AdicTower R F) (i j : Nat) (h : i ≤ j) :
    F.mem i (R.add (t.seq j) (R.neg (t.seq i))) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst i
    rw [R.add_neg]
    exact F.mem_zero 0
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with he | hl
    · subst i
      rw [R.add_neg]
      exact F.mem_zero _
    · have hij : i ≤ j := Nat.le_of_lt_succ hl
      have hs := F.mem_add i _ _ (F.antitone i j _ hij (t.compat j)) (ih hij)
      rwa [R.add_assoc (t.seq (j + 1)), ← R.add_assoc (R.neg (t.seq j)),
        negAdd, R.zero_add] at hs

lemma cofinal {K : Type} (R : RingData K) (F G : IdealFiltration R) (N : Nat)
    (hN : 1 ≤ N) (fg : ∀ n x, F.mem n x → G.mem n x)
    (gf : ∀ n x, G.mem (N * n) x → F.mem n x) :
    ∃ (φ : AdicTower R F → AdicTower R G) (ψ : AdicTower R G → AdicTower R F),
      (∀ t, TowerEq R F (ψ (φ t)) t) ∧ (∀ u, TowerEq R G (φ (ψ u)) u) := by
  let φ : AdicTower R F → AdicTower R G := fun t =>
    ⟨t.seq, fun n => fg n _ (t.compat n)⟩
  let ψ : AdicTower R G → AdicTower R F := fun u =>
    ⟨fun n => u.seq (N * n), fun n =>
      gf n _ (towerDiff R G u (N * n) (N * (n + 1))
        (Nat.mul_le_mul_left N (Nat.le_succ n)))⟩
  have hn (n : Nat) : n ≤ N * n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hN
  exact ⟨φ, ψ, fun t n => towerDiff R F t n (N * n) (hn n),
    fun u n => towerDiff R G u n (N * n) (hn n)⟩

lemma sumSingle {K : Type} (R : RingData K) (g : Nat → K) (h0 : g 0 = R.zero)
    (hs : ∀ i, g (i + 2) = R.zero) (n : Nat) :
    fpsSum R (n + 1) g = g 1 := by
  induction n with
  | zero => rw [fpsSum, fpsSum, h0, R.zero_add]
  | succ n ih => rw [fpsSum, ih, hs n, addZero]

lemma mulShift {K : Type} (R : RingData K) (f : FPS K) :
    fpsMul R (fpsX R) f = fpsShift R f := by
  funext n
  cases n with
  | zero => simp [fpsMul, fpsSum, fpsX, fpsShift, zeroMul]
  | succ n =>
    let g := fun i => R.mul (fpsX R i) (f (n + 1 - i))
    change fpsSum R (n + 1) g = f n
    have h0 : g 0 = R.zero := zeroMul R _
    have hs (i : Nat) : g (i + 2) = R.zero := zeroMul R _
    rw [sumSingle R g h0 hs n]
    simp [g, fpsX, R.one_mul]

lemma xMul (a : F2Dual) : f2DualMul f2DualX a = ⟨false, a.c0⟩ := by
  cases a with
  | mk a b => cases a <;> cases b <;> rfl

lemma dualImage (a : F2Dual) :
    a.c0 = false ↔ ∃ b : F2Dual, f2DualMul f2DualX b = a := by
  constructor
  · rcases a with ⟨a, b⟩
    intro ha
    change a = false at ha
    subst a
    exact ⟨⟨b, false⟩, xMul _⟩
  · rintro ⟨b, hb⟩
    rw [xMul] at hb
    exact (congrArg F2Dual.c0 hb).symm

end OMA.P_mo_113936

open OMA.P_mo_113936

theorem OMA.solution : type_of% @OMA.S_mo_113936.main := by
  refine ⟨⟨cofinal, ?_⟩, ?_, ?_⟩
  · intro K R t n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : R.add (t.seq (n + 1)) (R.neg (t.seq n)) = R.zero := t.compat n
      calc
        t.seq (n + 1) = R.add (R.add (t.seq (n + 1)) (R.neg (t.seq n))) (t.seq n) := by
          rw [R.add_assoc, negAdd, addZero]
        _ = t.seq 0 := by rw [h, R.zero_add, ih]
  · intro K R
    refine ⟨mulShift R, ?_, ?_, fun c => ⟨fun _ => c, rfl⟩⟩
    · intro f g h
      rw [mulShift, mulShift] at h
      exact funext (fun n => congrFun h (n + 1))
    · intro f
      constructor
      · intro h
        refine ⟨fun n => f (n + 1), ?_⟩
        refine (mulShift R _).trans ?_
        funext n
        cases n with
        | zero => exact h.symm
        | succ n => rfl
      · rintro ⟨g, rfl⟩
        rw [mulShift]
        rfl
  · refine ⟨rfl, ?_, dualImage, fun c => ⟨⟨c, false⟩, rfl⟩, ?_, ?_⟩
    · intro a
      rw [xMul]
      simpa [f2DualZero] using dualImage a
    · intro a
      rw [xMul]
      rfl
    · intro m s r hs hr
      have hzero (i : Fin m) : s false i = f2DualZero := by
        have hi := hs f2DualZero true i
        change f2DualMul f2DualZero (s true i) = s false i at hi
        rw [← hi]
        cases s true i with
        | mk a b => cases a <;> cases b <;> rfl
      have hx (i : Fin m) : f2DualMul f2DualX (s true i) = f2DualZero :=
        (hs f2DualX true i).trans (hzero i)
      have hc (i : Fin m) : (s true i).c0 = false := by
        have hi := hx i
        rw [xMul] at hi
        exact congrArg F2Dual.c1 hi
      let v : Fin m → F2Dual := fun i => ⟨(s true i).c1, false⟩
      have hv : (fun i => f2DualMul f2DualX (v i)) = s true := by
        funext i
        rw [xMul]
        change F2Dual.mk false (s true i).c1 = s true i
        exact congrArg (fun b => F2Dual.mk b (s true i).c1) (hc i).symm
      have h : r (s true) = false := hv ▸ hr f2DualX v
      rw [h]
      decide
