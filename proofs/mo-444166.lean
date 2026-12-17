import OMAStatements.S_mo_444166

open OMA.S_mo_444166

namespace OMA.P_mo_444166

variable {R : CRingData}

theorem neg_add_self' (M : ModData R) (x : M.Carrier) : M.add (M.neg x) x = M.zero := by
  have h1 : M.add (M.neg x) x =
      M.add (M.add (M.neg x) x) (M.add (M.neg x) (M.neg (M.neg x))) := by
    rw [M.add_neg (M.neg x), M.add_zero]
  rw [h1, ← M.add_assoc (M.add (M.neg x) x) (M.neg x) (M.neg (M.neg x)),
    M.add_assoc (M.neg x) x (M.neg x), M.add_neg x, M.add_zero (M.neg x), M.add_neg (M.neg x)]

theorem add_left_cancel' (M : ModData R) {a b c : M.Carrier} (h : M.add a b = M.add a c) :
    b = c :=
  calc b = M.add (M.add (M.neg a) a) b := by rw [neg_add_self' M a, M.zero_add]
    _ = M.add (M.neg a) (M.add a b) := M.add_assoc _ _ _
    _ = M.add (M.neg a) (M.add a c) := by rw [h]
    _ = M.add (M.add (M.neg a) a) c := (M.add_assoc _ _ _).symm
    _ = c := by rw [neg_add_self' M a, M.zero_add]

theorem add_right_cancel' (M : ModData R) {a b c : M.Carrier} (h : M.add b a = M.add c a) :
    b = c :=
  calc b = M.add (M.add b a) (M.neg a) := by rw [M.add_assoc, M.add_neg, M.add_zero]
    _ = M.add (M.add c a) (M.neg a) := by rw [h]
    _ = c := by rw [M.add_assoc, M.add_neg, M.add_zero]

theorem add_comm' (M : ModData R) (x y : M.Carrier) : M.add x y = M.add y x := by
  have h := M.smul_add (R.add R.one R.one) x y
  rw [M.add_smul R.one R.one (M.add x y), M.add_smul R.one R.one x, M.add_smul R.one R.one y,
    M.one_smul (M.add x y), M.one_smul x, M.one_smul y] at h
  rw [M.add_assoc x y (M.add x y), M.add_assoc x x (M.add y y)] at h
  have h2 := add_left_cancel' M h
  rw [← M.add_assoc y x y, ← M.add_assoc x y y] at h2
  exact (add_right_cancel' M h2).symm

theorem add4 (M : ModData R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc a b (M.add c d), ← M.add_assoc b c d, add_comm' M b c, M.add_assoc c b d,
    ← M.add_assoc a c (M.add b d)]

theorem finSum_succ (M : ModData R) {m : Nat} (f : Fin (m + 1) → M.Carrier) :
    finSum M f = M.add (finSum M (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩) := rfl

theorem finSum_zero' (M : ModData R) : ∀ (m : Nat), finSum M (fun _ : Fin m => M.zero) = M.zero
  | 0 => rfl
  | m + 1 => by
    rw [finSum_succ M (fun _ : Fin (m + 1) => M.zero), finSum_zero' M m, M.add_zero]

theorem finSum_add (M : ModData R) : ∀ (m : Nat) (f g : Fin m → M.Carrier),
    finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.add_zero M.zero).symm
  | m + 1, f, g => by
    rw [finSum_succ M (fun i => M.add (f i) (g i)), finSum_succ M f, finSum_succ M g,
      finSum_add M m]
    exact add4 M _ _ _ _

theorem finSum_smul (M : ModData R) (r : R.Carrier) : ∀ (m : Nat) (f : Fin m → M.Carrier),
    M.smul r (finSum M f) = finSum M (fun i => M.smul r (f i))
  | 0, _ => M.smul_zero r
  | m + 1, f => by
    rw [finSum_succ M f, M.smul_add, finSum_smul M r m]
    try rfl

theorem map_finSum {M N : ModData R} (φ : ModHom M N) : ∀ (m : Nat) (f : Fin m → M.Carrier),
    φ.toFun (finSum M f) = finSum N (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | m + 1, f => by
    rw [finSum_succ M f, φ.map_add, map_finSum φ m]
    try rfl

theorem bilin_finSum_left {M N P : ModData R} (b : BilinMap M N P) (y : N.Carrier) :
    ∀ (m : Nat) (f : Fin m → M.Carrier),
    b.toFun (finSum M f) y = finSum P (fun i => b.toFun (f i) y)
  | 0, _ => b.map_zero_left y
  | m + 1, f => by
    rw [finSum_succ M f, b.map_add_left, bilin_finSum_left b y m]
    try rfl

theorem bilin_finSum_right {M N P : ModData R} (b : BilinMap M N P) (x : M.Carrier) :
    ∀ (m : Nat) (f : Fin m → N.Carrier),
    b.toFun x (finSum N f) = finSum P (fun i => b.toFun x (f i))
  | 0, _ => b.map_zero_right x
  | m + 1, f => by
    rw [finSum_succ N f, b.map_add_right, bilin_finSum_right b x m]
    try rfl

def compHom {M N P : ModData R} (g : ModHom N P) (f : ModHom M N) : ModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_zero := (congrArg g.toFun f.map_zero).trans g.map_zero
  map_add x y := (congrArg g.toFun (f.map_add x y)).trans (g.map_add _ _)
  map_smul r x := (congrArg g.toFun (f.map_smul r x)).trans (g.map_smul _ _)

def idHom (M : ModData R) : ModHom M M where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

def rightHom {M N P : ModData R} (b : BilinMap M N P) (x : M.Carrier) : ModHom N P where
  toFun y := b.toFun x y
  map_zero := b.map_zero_right x
  map_add y₁ y₂ := b.map_add_right x y₁ y₂
  map_smul r y := b.map_smul_right r x y

def leftHom {M N P : ModData R} (b : BilinMap M N P) (y : N.Carrier) : ModHom M P where
  toFun x := b.toFun x y
  map_zero := b.map_zero_left y
  map_add x₁ x₂ := b.map_add_left x₁ x₂ y
  map_smul r x := b.map_smul_left r x y

def sumHom {M N : ModData R} {m : Nat} (F : Fin m → ModHom M N) : ModHom M N where
  toFun x := finSum N (fun i => (F i).toFun x)
  map_zero := by
    show finSum N (fun i => (F i).toFun M.zero) = N.zero
    simp only [ModHom.map_zero]
    exact finSum_zero' N m
  map_add x y := by
    show finSum N (fun i => (F i).toFun (M.add x y)) =
      N.add (finSum N (fun i => (F i).toFun x)) (finSum N (fun i => (F i).toFun y))
    simp only [ModHom.map_add]
    exact finSum_add N m _ _
  map_smul r x := by
    show finSum N (fun i => (F i).toFun (M.smul r x)) = N.smul r (finSum N (fun i => (F i).toFun x))
    simp only [ModHom.map_smul]
    exact (finSum_smul N r m _).symm

theorem kunneth_tmul {M N P : ModData R} (T : TensorProd M N) (e : BilinMap M N P)
    (x : M.Carrier) (y : N.Carrier) :
    (kunnethMap T e).toFun (T.tmul.toFun x y) = e.toFun x y := T.lift_tmul P e x y

theorem part1 {KX KY KXY : ModData R} (T : TensorProd KX KY)
    (D : ProperXDecompData KX KY KXY) :
    ∃ Ψ : ModHom KXY T.toMod,
      (∀ t : T.toMod.Carrier, Ψ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
      (∀ α : KXY.Carrier, (kunnethMap T D.extProd).toFun (Ψ.toFun α) = α) := by
  let Ψ : ModHom KXY T.toMod :=
    sumHom (fun i => compHom (rightHom T.tmul (D.diagLeft i)) (D.pushSlice i))
  have hΨ : ∀ α, Ψ.toFun α =
      finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun α)) :=
    fun _ => rfl
  refine ⟨Ψ, ?_, ?_⟩
  · intro t
    refine T.lift_unique T.toMod (compHom Ψ (kunnethMap T D.extProd)) (idHom T.toMod) ?_ t
    intro x y
    show Ψ.toFun ((kunnethMap T D.extProd).toFun (T.tmul.toFun x y)) = T.tmul.toFun x y
    rw [kunneth_tmul, hΨ]
    simp only [D.proj_formula, T.tmul.map_smul_right]
    simp only [← T.tmul.map_smul_left]
    rw [← bilin_finSum_left T.tmul y, D.diag_repro_X]
  · intro α
    rw [hΨ, map_finSum]
    simp only [kunneth_tmul]
    exact D.diag_repro_XY α

theorem part2 {KX KY KXY : ModData R} (T : TensorProd KX KY)
    (D : ProperYDualBasisData KX KY KXY) :
    ∃ Φ : ModHom KXY T.toMod,
      (∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
      (∀ t₁ t₂ : T.toMod.Carrier,
        (kunnethMap T D.extProd).toFun t₁ = (kunnethMap T D.extProd).toFun t₂ → t₁ = t₂) := by
  let Φ : ModHom KXY T.toMod :=
    sumHom (fun j => compHom (leftHom T.tmul (D.basisY j)) (D.pushFirst j))
  have hΦ : ∀ α, Φ.toFun α =
      finSum T.toMod (fun j => T.tmul.toFun ((D.pushFirst j).toFun α) (D.basisY j)) :=
    fun _ => rfl
  have key : ∀ t, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t := by
    intro t
    refine T.lift_unique T.toMod (compHom Φ (kunnethMap T D.extProd)) (idHom T.toMod) ?_ t
    intro x y
    show Φ.toFun ((kunnethMap T D.extProd).toFun (T.tmul.toFun x y)) = T.tmul.toFun x y
    rw [kunneth_tmul, hΦ]
    simp only [D.proj_formula, T.tmul.map_smul_left]
    simp only [← T.tmul.map_smul_right]
    rw [← bilin_finSum_right T.tmul x, D.dual_basis_Y]
  refine ⟨Φ, key, ?_⟩
  intro t₁ t₂ h
  exact (key t₁).symm.trans ((congrArg Φ.toFun h).trans (key t₂))

def tmulZ : BilinMap intMod intPairMod intPairMod where
  toFun := fun (n : Int) (y : Int × Int) => (n * y.1, n * y.2)
  map_zero_left := fun ⟨a, b⟩ => Prod.ext (Int.zero_mul a) (Int.zero_mul b)
  map_add_left := fun (n₁ n₂ : Int) ⟨a, b⟩ =>
    Prod.ext (Int.add_mul n₁ n₂ a) (Int.add_mul n₁ n₂ b)
  map_smul_left := fun (r n : Int) ⟨a, b⟩ =>
    Prod.ext (Int.mul_assoc r n a) (Int.mul_assoc r n b)
  map_zero_right := fun (n : Int) => Prod.ext (Int.mul_zero n) (Int.mul_zero n)
  map_add_right := fun (n : Int) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
    Prod.ext (Int.mul_add n a₁ a₂) (Int.mul_add n b₁ b₂)
  map_smul_right := fun (r : Int) (n : Int) ⟨a, b⟩ =>
    Prod.ext
      ((Int.mul_assoc n r a).symm.trans ((congrArg (fun k => k * a) (Int.mul_comm n r)).trans
        (Int.mul_assoc r n a)))
      ((Int.mul_assoc n r b).symm.trans ((congrArg (fun k => k * b) (Int.mul_comm n r)).trans
        (Int.mul_assoc r n b)))

def tensZ : TensorProd intMod intPairMod where
  toMod := intPairMod
  tmul := tmulZ
  lift P b :=
    { toFun := fun y => b.toFun (1 : Int) y
      map_zero := b.map_zero_right (1 : Int)
      map_add := fun y₁ y₂ => b.map_add_right (1 : Int) y₁ y₂
      map_smul := fun r y => b.map_smul_right r (1 : Int) y }
  lift_tmul P b x y :=
    (b.map_smul_right x (1 : Int) y).trans ((b.map_smul_left x (1 : Int) y).symm.trans
      (congrArg (fun z => b.toFun z y) (Int.mul_one x)))
  lift_unique P f g h t :=
    (congrArg f.toFun (intPairMod.one_smul t)).symm.trans
      ((h (1 : Int) t).trans (congrArg g.toFun (intPairMod.one_smul t)))

theorem part3_inj : ∀ t₁ t₂ : Int × Int,
    ((1 : Int) * t₁.1, (1 : Int) * t₁.2, (0 : Int)) = ((1 : Int) * t₂.1, (1 : Int) * t₂.2, (0 : Int)) →
    t₁ = t₂ := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have e1 : (1 : Int) * a₁ = 1 * a₂ := congrArg Prod.fst h
  have e2 : (1 : Int) * b₁ = 1 * b₂ := congrArg (fun p : Int × Int × Int => p.2.1) h
  rw [Int.one_mul, Int.one_mul] at e1 e2
  rw [e1, e2]

theorem part3_ns : ∀ t : Int × Int,
    ((1 : Int) * t.1, (1 : Int) * t.2, (0 : Int)) ≠ ((0 : Int), (0 : Int), (1 : Int)) := by
  intro t h
  have h' : (0 : Int) = 1 := congrArg (fun p : Int × Int × Int => p.2.2) h
  exact absurd h' (by decide)

theorem part4 {KX KY KXY : ModData R} (T : TensorProd KX KY) (extProd : BilinMap KX KY KXY)
    (Φ : ModHom KXY T.toMod)
    (hΦ : ∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T extProd).toFun t) = t) :
    ((∀ α : KXY.Carrier, ∃ t : T.toMod.Carrier, (kunnethMap T extProd).toFun t = α) ↔
      (∀ α : KXY.Carrier, Φ.toFun α = T.toMod.zero → α = KXY.zero)) := by
  constructor
  · intro hs α hα
    obtain ⟨t, ht⟩ := hs α
    have h0 : t = T.toMod.zero := by rw [← hΦ t, ht, hα]
    rw [← ht, h0, (kunnethMap T extProd).map_zero]
  · intro hk α
    refine ⟨Φ.toFun α, ?_⟩
    have hb : KXY.add ((kunnethMap T extProd).toFun (Φ.toFun α)) (KXY.neg α) = KXY.zero := by
      apply hk
      rw [Φ.map_add, hΦ, ← Φ.map_add, KXY.add_neg, Φ.map_zero]
    calc (kunnethMap T extProd).toFun (Φ.toFun α)
        = KXY.add ((kunnethMap T extProd).toFun (Φ.toFun α)) (KXY.add (KXY.neg α) α) := by
          rw [neg_add_self' KXY α, KXY.add_zero]
      _ = α := by rw [← KXY.add_assoc, hb, KXY.zero_add]

end OMA.P_mo_444166

theorem OMA.solution : type_of% @OMA.S_mo_444166.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R KX KY KXY T D
    exact OMA.P_mo_444166.part1 T D
  · intro R KX KY KXY T D
    exact OMA.P_mo_444166.part2 T D
  · exact ⟨OMA.P_mo_444166.tensZ, OMA.P_mo_444166.part3_inj,
      ⟨((0 : Int), (0 : Int), (1 : Int)), OMA.P_mo_444166.part3_ns⟩⟩
  · intro R KX KY KXY T extProd Φ hΦ
    exact OMA.P_mo_444166.part4 T extProd Φ hΦ
