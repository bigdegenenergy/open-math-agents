import OMAStatements.S_mo_460734

open OMA.S_mo_460734

namespace OMA.P_mo_460734

-- General module and tensor helpers

lemma rmod_smul_zero {R : CommRing} (M : RMod R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
    M.zero_add, M.zero_add] at h2
  exact h2

lemma rmod_zero_smul {R : CommRing} (M : RMod R) (m : M.carrier) :
    M.smul R.zero m = M.zero := by
  have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.add (M.smul R.zero m) M.zero := by
    rw [← M.add_smul, R.zero_add, M.add_comm _ M.zero, M.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
    M.zero_add, M.zero_add] at h2
  exact h2

lemma rmodHom_map_zero {R : CommRing} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, N.add_comm _ N.zero, N.zero_add]
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
    N.zero_add, N.zero_add] at h2
  exact h2

def rmodHomId {R : CommRing} (M : RMod R) : RModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def rmodHomComp {R : CommRing} {M N P : RMod R}
    (g : RModHom N P) (f : RModHom M N) : RModHom M P where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

def rmodHomZero {R : CommRing} (M N : RMod R) : RModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_smul r _ := (rmod_smul_zero N r).symm

lemma tensorMap_id {R : CommRing} (M N : RMod R) (t : (modTensor M N).carrier) :
    (tensorMap (rmodHomId M) (rmodHomId N)).toFun t = t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M N))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p
    exact congrArg₂ List.cons rfl ih

lemma tensorMap_comp {R : CommRing} {M M' M'' N N' N'' : RMod R}
    (f2 : RModHom M' M'') (f1 : RModHom M M')
    (g2 : RModHom N' N'') (g1 : RModHom N N')
    (t : (modTensor M N).carrier) :
    (tensorMap f2 g2).toFun ((tensorMap f1 g1).toFun t) =
      (tensorMap (rmodHomComp f2 f1) (rmodHomComp g2 g1)).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M'' N''))
  induction l with
  | nil => rfl
  | cons p rest ih => exact congrArg₂ List.cons rfl ih

lemma tensorMap_congr {R : CommRing} {M M' N N' : RMod R}
    {f1 f2 : RModHom M M'} {g1 g2 : RModHom N N'}
    (hf : ∀ x, f1.toFun x = f2.toFun x)
    (hg : ∀ y, g1.toFun y = g2.toFun y)
    (t : (modTensor M N).carrier) :
    (tensorMap f1 g1).toFun t = (tensorMap f2 g2).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M' N'))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    exact congrArg₂ List.cons (congrArg₂ Prod.mk (hf p.1) (hg p.2)) ih

-- Part 1: Universal property criterion

theorem part1 (R : CommRing) (S : CoalgInvSys R) (L : LimCoalgStruct S)
    (hinj : ∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2)
    (D : GradedCoalg R) (cone : CoalgCone S D) :
    ∃ u : GradedCoalgHom D L.toGradedCoalg,
      (∀ i d x, ((u.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) ∧
      (∀ v : GradedCoalgHom D L.toGradedCoalg,
        (∀ i d x, ((v.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) →
        ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x) := by
  let uDeg : (d : Nat) → RModHom (D.deg d) (invLimMod S d) := fun d =>
    { toFun := fun x => ⟨fun i => ((cone.leg i).degMap d).toFun x, fun i => cone.compat i d x⟩
      map_add := fun x y => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_add x y)
      map_smul := fun r x => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_smul r x) }
  let u : GradedCoalgHom D L.toGradedCoalg :=
    { degMap := uDeg
      map_comul := fun a b x => by
        apply hinj a b
        apply Subtype.ext
        funext i
        change (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
            ((tensorMap (uDeg a) (uDeg b)).toFun ((D.comul a b).toFun x)) =
          (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
            ((L.comul a b).toFun ((uDeg (a + b)).toFun x))
        rw [tensorMap_comp]
        have hcomp :
            (tensorMap (rmodHomComp (invLimProj S a i) (uDeg a))
              (rmodHomComp (invLimProj S b i) (uDeg b))).toFun ((D.comul a b).toFun x) =
            (tensorMap ((cone.leg i).degMap a) ((cone.leg i).degMap b)).toFun
              ((D.comul a b).toFun x) :=
          tensorMap_congr (fun _ => rfl) (fun _ => rfl) ((D.comul a b).toFun x)
        rw [hcomp, (cone.leg i).map_comul a b x, L.compat_comul i a b ((uDeg (a + b)).toFun x)]
      map_counit := fun x => by
        change L.counit ((uDeg 0).toFun x) = D.counit x
        rw [L.compat_counit ((uDeg 0).toFun x)]
        exact (cone.leg 0).map_counit x }
  refine ⟨u, fun i d x => rfl, fun v hv d x => ?_⟩
  exact Subtype.ext (funext fun i => hv i d x)

-- Part 2: Degreewise stabilization sufficient condition

def projDown {R : CommRing} (S : CoalgInvSys R) (d : Nat) :
    (j i : Nat) → i ≤ j → RModHom ((S.obj j).deg d) ((S.obj i).deg d)
  | 0, i, h =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    hi ▸ rmodHomId ((S.obj 0).deg d)
  | j + 1, i, h =>
    if hij : i = j + 1 then
      hij ▸ rmodHomId ((S.obj (j + 1)).deg d)
    else
      rmodHomComp
        (projDown S d j i (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hij)))
        ((S.step j).degMap d)

lemma projDown_refl {R : CommRing} (S : CoalgInvSys R) (d i : Nat) (h : i ≤ i) :
    (projDown S d i i h).toFun = id := by
  cases i with
  | zero => rfl
  | succ j =>
    dsimp only [projDown]
    rw [dif_pos rfl]
    rfl

lemma projDown_step_succ {R : CommRing} (S : CoalgInvSys R) (d j i : Nat) (h : i ≤ j)
    (h' : i ≤ j + 1) :
    (projDown S d (j + 1) i h').toFun =
      fun x => (projDown S d j i h).toFun (((S.step j).degMap d).toFun x) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt h (Nat.lt_succ_self j))
  dsimp only [projDown]
  rw [dif_neg hne]
  rfl

lemma projDown_step_left {R : CommRing} (S : CoalgInvSys R) (d j i : Nat)
    (h1 : i + 1 ≤ j) (h0 : i ≤ j) (x : ((S.obj j).deg d).carrier) :
    ((S.step i).degMap d).toFun ((projDown S d j (i + 1) h1).toFun x) =
      (projDown S d j i h0).toFun x := by
  induction j with
  | zero => exact False.elim (Nat.not_succ_le_zero i h1)
  | succ k ih =>
    by_cases hk : i + 1 = k + 1
    · have hik : i = k := Nat.succ.inj hk
      subst hik
      have hrefl := congrFun (projDown_refl S d (i + 1) h1) x
      rw [hrefl, projDown_step_succ S d i i (Nat.le_refl i) h0]
      dsimp only
      rw [congrFun (projDown_refl S d i (Nat.le_refl i)) (((S.step i).degMap d).toFun x)]
      rfl
    · have h1' : i + 1 ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h1 hk)
      have h0' : i ≤ k := Nat.le_of_succ_le h1'
      rw [projDown_step_succ S d k (i + 1) h1' h1, projDown_step_succ S d k i h0' h0]
      exact ih h1' h0' (((S.step k).degMap d).toFun x)

lemma projDown_limMod {R : CommRing} (S : CoalgInvSys R) (d j i : Nat) (h : i ≤ j)
    (x : (invLimMod S d).carrier) :
    (projDown S d j i h).toFun (x.1 j) = x.1 i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi
    rfl
  | succ k ih =>
    by_cases hk : i = k + 1
    · subst hk
      exact congrFun (projDown_refl S d (k + 1) h) (x.1 (k + 1))
    · have h' : i ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)
      rw [projDown_step_succ S d k i h' h]
      dsimp only
      have hx : ((S.step k).degMap d).toFun (x.1 (k + 1)) = x.1 k := x.2 k
      rw [hx]
      exact ih h'

lemma projDown_limTensor {R : CommRing} (S : CoalgInvSys R) (a b j i : Nat) (h : i ≤ j)
    (y : invLimTensorCarrier S a b) :
    (tensorMap (projDown S a j i h) (projDown S b j i h)).toFun (y.1 j) = y.1 i := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi
    have hcongr :
        (tensorMap (projDown S a 0 0 h) (projDown S b 0 0 h)).toFun (y.1 0) =
        (tensorMap (rmodHomId _) (rmodHomId _)).toFun (y.1 0) :=
      tensorMap_congr (fun _ => rfl) (fun _ => rfl) (y.1 0)
    rw [hcongr, tensorMap_id]
  | succ k ih =>
    by_cases hk : i = k + 1
    · subst hk
      have hcongr :
          (tensorMap (projDown S a (k + 1) (k + 1) h) (projDown S b (k + 1) (k + 1) h)).toFun (y.1 (k + 1)) =
          (tensorMap (rmodHomId _) (rmodHomId _)).toFun (y.1 (k + 1)) :=
        tensorMap_congr
          (fun z => congrFun (projDown_refl S a (k + 1) h) z)
          (fun z => congrFun (projDown_refl S b (k + 1) h) z)
          (y.1 (k + 1))
      rw [hcongr, tensorMap_id]
    · have h' : i ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hk)
      have hcongr :
          (tensorMap (projDown S a (k + 1) i h) (projDown S b (k + 1) i h)).toFun (y.1 (k + 1)) =
          (tensorMap
            (rmodHomComp (projDown S a k i h') ((S.step k).degMap a))
            (rmodHomComp (projDown S b k i h') ((S.step k).degMap b))).toFun (y.1 (k + 1)) :=
        tensorMap_congr
          (fun z => congrFun (projDown_step_succ S a k i h' h) z)
          (fun z => congrFun (projDown_step_succ S b k i h' h) z)
          (y.1 (k + 1))
      rw [hcongr, ← tensorMap_comp, y.2 k]
      exact ih h'

def liftUp {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S) (d M : Nat)
    (hM : stab.bound d ≤ M) : (i : Nat) → M ≤ i → RModHom ((S.obj M).deg d) ((S.obj i).deg d)
  | 0, hi =>
    have h0 : M = 0 := Nat.eq_zero_of_le_zero hi
    h0 ▸ rmodHomId ((S.obj 0).deg d)
  | i + 1, hi =>
    if hMi : M = i + 1 then
      hMi ▸ rmodHomId ((S.obj (i + 1)).deg d)
    else
      have hle : M ≤ i := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi hMi)
      rmodHomComp (stab.inv d i (Nat.le_trans hM hle)) (liftUp S stab d M hM i hle)

lemma liftUp_refl {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d M : Nat) (hM : stab.bound d ≤ M) (h : M ≤ M) :
    (liftUp S stab d M hM M h).toFun = id := by
  cases M with
  | zero => rfl
  | succ k =>
    dsimp only [liftUp]
    rw [dif_pos rfl]
    rfl

lemma liftUp_succ {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d M : Nat) (hM : stab.bound d ≤ M) (i : Nat) (hi : M ≤ i) (hi' : M ≤ i + 1) :
    (liftUp S stab d M hM (i + 1) hi').toFun =
      fun z => (stab.inv d i (Nat.le_trans hM hi)).toFun ((liftUp S stab d M hM i hi).toFun z) := by
  have hne : M ≠ i + 1 := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi (Nat.lt_succ_self i))
  dsimp only [liftUp]
  rw [dif_neg hne]
  rfl

lemma liftUp_left_inv {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d M : Nat) (hM : stab.bound d ≤ M) (i : Nat) (hi : M ≤ i)
    (y : ((S.obj i).deg d).carrier) :
    (liftUp S stab d M hM i hi).toFun ((projDown S d i M hi).toFun y) = y := by
  induction i with
  | zero =>
    have h0 : M = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rfl
  | succ k ih =>
    by_cases hMk : M = k + 1
    · subst hMk
      rw [congrFun (projDown_refl S d (k + 1) hi) y]
      exact congrFun (liftUp_refl S stab d (k + 1) hM hi) y
    · have hle : M ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi hMk)
      rw [projDown_step_succ S d k M hle hi, liftUp_succ S stab d M hM k hle hi]
      dsimp only
      rw [ih hle (((S.step k).degMap d).toFun y)]
      exact stab.left_inv d k (Nat.le_trans hM hle) y

def liftFrom {R : CommRing} (S : CoalgInvSys R) (stab : DegreewiseStabilization S)
    (d M : Nat) (hM : stab.bound d ≤ M) :
    RModHom ((S.obj M).deg d) (invLimMod S d) where
  toFun z :=
    ⟨fun i =>
      if hi : i ≤ M then (projDown S d M i hi).toFun z
      else (liftUp S stab d M hM i (Nat.le_of_not_le hi)).toFun z,
     fun i => by
      dsimp only
      by_cases hi1 : i + 1 ≤ M
      · have hi0 : i ≤ M := Nat.le_of_succ_le hi1
        rw [dif_pos hi1, dif_pos hi0]
        exact projDown_step_left S d M i hi1 hi0 z
      · by_cases hi0 : i ≤ M
        · have hiM : i = M := Nat.le_antisymm hi0 (Nat.le_of_lt_succ (Nat.lt_of_not_le hi1))
          subst hiM
          rw [dif_neg hi1, dif_pos hi0]
          rw [liftUp_succ S stab d i hM i hi0 (Nat.le_of_not_le hi1)]
          dsimp only
          rw [congrFun (liftUp_refl S stab d i hM hi0) z]
          rw [congrFun (projDown_refl S d i hi0) z]
          exact stab.right_inv d i hM z
        · have hMi : M ≤ i := Nat.le_of_not_le hi0
          rw [dif_neg hi1, dif_neg hi0]
          rw [liftUp_succ S stab d M hM i hMi (Nat.le_of_not_le hi1)]
          exact stab.right_inv d i (Nat.le_trans hM hMi) _⟩
  map_add x y := by
    apply Subtype.ext
    funext i
    by_cases hi : i ≤ M
    · change (if hi' : i ≤ M then (projDown S d M i hi').toFun ((S.obj M).deg d |>.add x y)
          else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun ((S.obj M).deg d |>.add x y)) =
        ((S.obj i).deg d).add
          (if hi' : i ≤ M then (projDown S d M i hi').toFun x
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun x)
          (if hi' : i ≤ M then (projDown S d M i hi').toFun y
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun y)
      simp only [dif_pos hi]
      exact (projDown S d M i hi).map_add x y
    · change (if hi' : i ≤ M then (projDown S d M i hi').toFun ((S.obj M).deg d |>.add x y)
          else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun ((S.obj M).deg d |>.add x y)) =
        ((S.obj i).deg d).add
          (if hi' : i ≤ M then (projDown S d M i hi').toFun x
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun x)
          (if hi' : i ≤ M then (projDown S d M i hi').toFun y
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun y)
      simp only [dif_neg hi]
      exact (liftUp S stab d M hM i (Nat.le_of_not_le hi)).map_add x y
  map_smul r x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ≤ M
    · change (if hi' : i ≤ M then (projDown S d M i hi').toFun ((S.obj M).deg d |>.smul r x)
          else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun ((S.obj M).deg d |>.smul r x)) =
        ((S.obj i).deg d).smul r
          (if hi' : i ≤ M then (projDown S d M i hi').toFun x
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun x)
      simp only [dif_pos hi]
      exact (projDown S d M i hi).map_smul r x
    · change (if hi' : i ≤ M then (projDown S d M i hi').toFun ((S.obj M).deg d |>.smul r x)
          else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun ((S.obj M).deg d |>.smul r x)) =
        ((S.obj i).deg d).smul r
          (if hi' : i ≤ M then (projDown S d M i hi').toFun x
            else (liftUp S stab d M hM i (Nat.le_of_not_le hi')).toFun x)
      simp only [dif_neg hi]
      exact (liftUp S stab d M hM i (Nat.le_of_not_le hi)).map_smul r x

lemma invLimProj_comp_liftFrom {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (d M : Nat) (hM : stab.bound d ≤ M)
    (z : ((S.obj M).deg d).carrier) :
    (invLimProj S d M).toFun ((liftFrom S stab d M hM).toFun z) = z := by
  change (if hi : M ≤ M then _ else _) = z
  rw [dif_pos (Nat.le_refl M)]
  exact congrFun (projDown_refl S d M (Nat.le_refl M)) z

lemma liftFrom_comp_invLimProj {R : CommRing} (S : CoalgInvSys R)
    (stab : DegreewiseStabilization S) (d M : Nat) (hM : stab.bound d ≤ M)
    (x : (invLimMod S d).carrier) :
    (liftFrom S stab d M hM).toFun ((invLimProj S d M).toFun x) = x := by
  apply Subtype.ext
  funext i
  by_cases hi : i ≤ M
  · change (if hi' : i ≤ M then _ else _) = x.1 i
    rw [dif_pos hi]
    exact projDown_limMod S d M i hi x
  · change (if hi' : i ≤ M then _ else _) = x.1 i
    rw [dif_neg hi]
    have hMi : M ≤ i := Nat.le_of_not_le hi
    change (liftUp S stab d M hM i hMi).toFun (x.1 M) = x.1 i
    rw [← projDown_limMod S d i M hMi x]
    exact liftUp_left_inv S stab d M hM i hMi (x.1 i)

lemma counit_compat_level {R : CommRing} (S : CoalgInvSys R) (i : Nat)
    (y : (invLimMod S 0).carrier) :
    (S.obj i).counit (y.1 i) = (S.obj 0).counit (y.1 0) := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← y.2 k, (S.step k).map_counit (y.1 (k + 1))]

lemma proj_leftCounitAction {R : CommRing} (S : CoalgInvSys R) (d i : Nat)
    (counit : (invLimMod S 0).carrier → R.carrier)
    (hc_add : ∀ x y, counit ((invLimMod S 0).add x y) = R.add (counit x) (counit y))
    (hc_smul : ∀ r x, counit ((invLimMod S 0).smul r x) = R.mul r (counit x))
    (hc_zero : counit (invLimMod S 0).zero = R.zero)
    (hc_eq : ∀ y, counit y = (S.obj 0).counit (y.1 0))
    (t : (modTensor (invLimMod S 0) (invLimMod S d)).carrier) :
    (invLimProj S d i).toFun (leftCounitAction counit hc_add hc_smul hc_zero t) =
      leftCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
        (S.obj i).counit_zero
        ((tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change ((S.obj i).deg d).add
        (((S.obj i).deg d).smul (counit p.1) (p.2.1 i))
        ((invLimProj S d i).toFun (leftCounitAction counit hc_add hc_smul hc_zero
          (Quot.mk (TensorRel (invLimMod S 0) (invLimMod S d)) rest))) =
      ((S.obj i).deg d).add
        (((S.obj i).deg d).smul ((S.obj i).counit (p.1.1 i)) (p.2.1 i))
        (leftCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
          (S.obj i).counit_zero
          ((tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun
            (Quot.mk (TensorRel (invLimMod S 0) (invLimMod S d)) rest)))
    rw [ih, hc_eq p.1, counit_compat_level S i p.1]

lemma proj_rightCounitAction {R : CommRing} (S : CoalgInvSys R) (d i : Nat)
    (counit : (invLimMod S 0).carrier → R.carrier)
    (hc_add : ∀ x y, counit ((invLimMod S 0).add x y) = R.add (counit x) (counit y))
    (hc_smul : ∀ r x, counit ((invLimMod S 0).smul r x) = R.mul r (counit x))
    (hc_zero : counit (invLimMod S 0).zero = R.zero)
    (hc_eq : ∀ y, counit y = (S.obj 0).counit (y.1 0))
    (t : (modTensor (invLimMod S d) (invLimMod S 0)).carrier) :
    (invLimProj S d i).toFun (rightCounitAction counit hc_add hc_smul hc_zero t) =
      rightCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
        (S.obj i).counit_zero
        ((tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun t) := by
  revert t
  refine Quot.ind (fun l => ?_)
  induction l with
  | nil => rfl
  | cons p rest ih =>
    change ((S.obj i).deg d).add
        (((S.obj i).deg d).smul (counit p.2) (p.1.1 i))
        ((invLimProj S d i).toFun (rightCounitAction counit hc_add hc_smul hc_zero
          (Quot.mk (TensorRel (invLimMod S d) (invLimMod S 0)) rest))) =
      ((S.obj i).deg d).add
        (((S.obj i).deg d).smul ((S.obj i).counit (p.2.1 i)) (p.1.1 i))
        (rightCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul
          (S.obj i).counit_zero
          ((tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun
            (Quot.mk (TensorRel (invLimMod S d) (invLimMod S 0)) rest)))
    rw [ih, hc_eq p.2, counit_compat_level S i p.2]

theorem part2 (R : CommRing) (S : CoalgInvSys R) (stab : DegreewiseStabilization S) :
    (∀ a b,
      (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
      (∀ y, ∃ t, tensorLimCmp S a b t = y)) ∧
    Nonempty (LimCoalgStruct S) := by
  let invTensor : (a b : Nat) → invLimTensorCarrier S a b →
      (modTensor (invLimMod S a) (invLimMod S b)).carrier := fun a b y =>
    let M := Nat.max (stab.bound a) (stab.bound b)
    (tensorMap
      (liftFrom S stab a M (Nat.le_max_left _ _))
      (liftFrom S stab b M (Nat.le_max_right _ _))).toFun (y.1 M)
  have hleft : ∀ a b t, invTensor a b (tensorLimCmp S a b t) = t := by
    intro a b t
    let M := Nat.max (stab.bound a) (stab.bound b)
    change (tensorMap
        (liftFrom S stab a M (Nat.le_max_left _ _))
        (liftFrom S stab b M (Nat.le_max_right _ _))).toFun
      ((tensorMap (invLimProj S a M) (invLimProj S b M)).toFun t) = t
    rw [tensorMap_comp]
    have hcongr :
        (tensorMap
          (rmodHomComp (liftFrom S stab a M (Nat.le_max_left _ _)) (invLimProj S a M))
          (rmodHomComp (liftFrom S stab b M (Nat.le_max_right _ _)) (invLimProj S b M))).toFun t =
        (tensorMap (rmodHomId (invLimMod S a)) (rmodHomId (invLimMod S b))).toFun t :=
      tensorMap_congr
        (liftFrom_comp_invLimProj S stab a M (Nat.le_max_left _ _))
        (liftFrom_comp_invLimProj S stab b M (Nat.le_max_right _ _))
        t
    rw [hcongr, tensorMap_id]
  have hright : ∀ a b y, tensorLimCmp S a b (invTensor a b y) = y := by
    intro a b y
    let M := Nat.max (stab.bound a) (stab.bound b)
    have ha : stab.bound a ≤ M := Nat.le_max_left _ _
    have hb : stab.bound b ≤ M := Nat.le_max_right _ _
    apply Subtype.ext
    funext i
    change (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
      ((tensorMap (liftFrom S stab a M ha) (liftFrom S stab b M hb)).toFun (y.1 M)) = y.1 i
    rw [tensorMap_comp]
    by_cases hi : i ≤ M
    · have hcongr :
          (tensorMap
            (rmodHomComp (invLimProj S a i) (liftFrom S stab a M ha))
            (rmodHomComp (invLimProj S b i) (liftFrom S stab b M hb))).toFun (y.1 M) =
          (tensorMap (projDown S a M i hi) (projDown S b M i hi)).toFun (y.1 M) :=
        tensorMap_congr
          (fun z => dif_pos hi)
          (fun z => dif_pos hi)
          (y.1 M)
      rw [hcongr, projDown_limTensor S a b M i hi y]
    · have hMi : M ≤ i := Nat.le_of_not_le hi
      have hcongr :
          (tensorMap
            (rmodHomComp (invLimProj S a i) (liftFrom S stab a M ha))
            (rmodHomComp (invLimProj S b i) (liftFrom S stab b M hb))).toFun (y.1 M) =
          (tensorMap (liftUp S stab a M ha i hMi) (liftUp S stab b M hb i hMi)).toFun (y.1 M) :=
        tensorMap_congr
          (fun z => dif_neg hi)
          (fun z => dif_neg hi)
          (y.1 M)
      rw [hcongr, ← projDown_limTensor S a b i M hMi y, tensorMap_comp]
      have hcongr2 :
          (tensorMap
            (rmodHomComp (liftUp S stab a M ha i hMi) (projDown S a i M hMi))
            (rmodHomComp (liftUp S stab b M hb i hMi) (projDown S b i M hMi))).toFun (y.1 i) =
          (tensorMap (rmodHomId _) (rmodHomId _)).toFun (y.1 i) :=
        tensorMap_congr
          (liftUp_left_inv S stab a M ha i hMi)
          (liftUp_left_inv S stab b M hb i hMi)
          (y.1 i)
      rw [hcongr2, tensorMap_id]
  refine ⟨?_, ?_⟩
  · intro a b
    refine ⟨fun t1 t2 h => ?_, fun y => ⟨invTensor a b y, hright a b y⟩⟩
    calc t1 = invTensor a b (tensorLimCmp S a b t1) := (hleft a b t1).symm
      _ = invTensor a b (tensorLimCmp S a b t2) := congrArg (invTensor a b) h
      _ = t2 := hleft a b t2
  · let comulFn : (a b : Nat) →
        RModHom (invLimMod S (a + b)) (modTensor (invLimMod S a) (invLimMod S b)) :=
      fun a b =>
        let M := Nat.max (stab.bound a) (stab.bound b)
        rmodHomComp
          (tensorMap
            (liftFrom S stab a M (Nat.le_max_left _ _))
            (liftFrom S stab b M (Nat.le_max_right _ _)))
          (rmodHomComp ((S.obj M).comul a b) (invLimProj S (a + b) M))
    have hcompat_comul : ∀ i a b x,
        (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun ((comulFn a b).toFun x) =
          ((S.obj i).comul a b).toFun (x.1 i) := by
      intro i a b x
      have h1 : (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun ((comulFn a b).toFun x) =
          (tensorLimCmp S a b (invTensor a b (invLimComulRaw S a b x))).1 i := rfl
      rw [h1, hright a b (invLimComulRaw S a b x)]
      rfl
    let counitFn : (invLimMod S 0).carrier → R.carrier := fun x => (S.obj 0).counit (x.1 0)
    have hc_add : ∀ x y, counitFn ((invLimMod S 0).add x y) = R.add (counitFn x) (counitFn y) :=
      fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0)
    have hc_smul : ∀ r x, counitFn ((invLimMod S 0).smul r x) = R.mul r (counitFn x) :=
      fun r x => (S.obj 0).counit_smul r (x.1 0)
    have hc_zero : counitFn (invLimMod S 0).zero = R.zero := (S.obj 0).counit_zero
    refine ⟨{
      comul := comulFn
      counit := counitFn
      counit_add := hc_add
      counit_smul := hc_smul
      counit_zero := hc_zero
      left_counit := fun d x => by
        apply Subtype.ext
        funext i
        change (invLimProj S d i).toFun
          (leftCounitAction counitFn hc_add hc_smul hc_zero
            ((comulFn 0 d).toFun ((Nat.zero_add d).symm ▸ x))) = x.1 i
        rw [proj_leftCounitAction S d i counitFn hc_add hc_smul hc_zero (fun _ => rfl)]
        rw [hcompat_comul i 0 d ((Nat.zero_add d).symm ▸ x)]
        have hcast : ((Nat.zero_add d).symm ▸ x).1 i = (Nat.zero_add d).symm ▸ (x.1 i) := by
          have hgen : ∀ {a b : Nat} (h : a = b) (y : (invLimMod S b).carrier),
              (h.symm ▸ y).1 i = h.symm ▸ (y.1 i) := by
            intro a b h y
            subst h
            rfl
          exact hgen (Nat.zero_add d) x
        rw [hcast]
        exact (S.obj i).left_counit d (x.1 i)
      right_counit := fun d x => by
        apply Subtype.ext
        funext i
        change (invLimProj S d i).toFun
          (rightCounitAction counitFn hc_add hc_smul hc_zero
            ((comulFn d 0).toFun x)) = x.1 i
        rw [proj_rightCounitAction S d i counitFn hc_add hc_smul hc_zero (fun _ => rfl)]
        rw [hcompat_comul i d 0 x]
        exact (S.obj i).right_counit d (x.1 i)
      compat_comul := hcompat_comul
      compat_counit := fun _ => rfl
    }⟩

-- Part 3: Surjective Mittag-Leffler counterexample over F2

def f2Mod : RMod f2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg a := a
  smul := and
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  smul_add r x y := by cases r <;> cases x <;> cases y <;> rfl
  add_smul r s x := by cases r <;> cases s <;> cases x <;> rfl
  mul_smul r s x := by cases r <;> cases s <;> cases x <;> rfl
  one_smul x := by cases x <;> rfl

def unitMod : RMod f2Ring where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

def vecMod (n : Nat) : RMod f2Ring where
  carrier := Fin n → Bool
  zero _ := false
  add u v k := xor (u k) (v k)
  neg u := u
  smul r u k := and r (u k)
  add_comm u v := funext fun k => by cases u k <;> cases v k <;> rfl
  add_assoc u v w := funext fun k => by dsimp only; cases u k <;> cases v k <;> cases w k <;> rfl
  zero_add u := funext fun k => by dsimp only; cases u k <;> rfl
  add_neg_cancel u := funext fun k => by cases u k <;> rfl
  smul_add r u v := funext fun k => by dsimp only; cases r <;> cases u k <;> cases v k <;> rfl
  add_smul r s u := funext fun k => by dsimp only [f2Ring]; cases r <;> cases s <;> cases u k <;> rfl
  mul_smul r s u := funext fun k => by dsimp only [f2Ring]; cases r <;> cases s <;> cases u k <;> rfl
  one_smul u := funext fun k => by change and true (u k) = u k; cases u k <;> rfl

def ceDeg (i : Nat) : Nat → RMod f2Ring
  | 0 => f2Mod
  | 1 => vecMod i
  | 2 => f2Mod
  | _ + 3 => unitMod

def ceBasis (n : Nat) (k : Fin n) : Fin n → Bool :=
  fun j => if k = j then true else false

def prependFalse {n : Nat} (u : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => false
  | ⟨k + 1, h⟩ => u ⟨k, Nat.lt_of_succ_lt_succ h⟩

def diagList : (n : Nat) → List ((Fin n → Bool) × (Fin n → Bool))
  | 0 => []
  | n + 1 =>
    (ceBasis (n + 1) 0, ceBasis (n + 1) 0) ::
      (diagList n).map (fun p => (prependFalse p.1, prependFalse p.2))

lemma modTensor_f2_self_add {M N : RMod f2Ring} (t : (modTensor M N).carrier) :
    (modTensor M N).add t t = (modTensor M N).zero := by
  have hneg : (modTensor M N).neg t = t := by
    revert t
    refine Quot.ind (fun l => ?_)
    apply congrArg (Quot.mk (TensorRel M N))
    induction l with
    | nil => rfl
    | cons p rest ih =>
      have hp : (M.smul (f2Ring.neg f2Ring.one) p.1, p.2) = p := by
        cases p
        exact congrArg (fun u => (u, _)) (M.one_smul _)
      exact congrArg₂ List.cons hp ih
  calc (modTensor M N).add t t
      = (modTensor M N).add t ((modTensor M N).neg t) := congrArg ((modTensor M N).add t) hneg.symm
    _ = (modTensor M N).zero := (modTensor M N).add_neg_cancel t

def ceComul0L (M : RMod f2Ring) : RModHom M (modTensor f2Mod M) where
  toFun x := Quot.mk (TensorRel f2Mod M) [(true, x)]
  map_add x y := Quot.sound (TensorRel.add_right (M := f2Mod) true x y [])
  map_smul r x := (Quot.sound (TensorRel.smul_left (R := f2Ring) (M := f2Mod) (N := M) r true x [])).symm

def ceComul0R (M : RMod f2Ring) : RModHom M (modTensor M f2Mod) where
  toFun x := Quot.mk (TensorRel M f2Mod) [(x, true)]
  map_add x y := Quot.sound (TensorRel.add_left (N := f2Mod) x y true [])
  map_smul r x := rfl

def ceComul11 (i : Nat) : RModHom f2Mod (modTensor (vecMod i) (vecMod i)) where
  toFun x := match x with
    | true => Quot.mk (TensorRel (vecMod i) (vecMod i)) (diagList i)
    | false => (modTensor (vecMod i) (vecMod i)).zero
  map_add x y := by
    dsimp only [f2Mod]
    cases x <;> cases y
    · rfl
    · exact ((modTensor (vecMod i) (vecMod i)).zero_add _).symm
    · rw [(modTensor (vecMod i) (vecMod i)).add_comm, (modTensor (vecMod i) (vecMod i)).zero_add]
      rfl
    · exact (modTensor_f2_self_add _).symm
  map_smul r x := by
    dsimp only [f2Mod]
    cases r <;> cases x
    · rfl
    · exact (rmod_zero_smul (modTensor (vecMod i) (vecMod i)) _).symm
    · rfl
    · exact ((modTensor (vecMod i) (vecMod i)).one_smul _).symm

def ceComul (i a b : Nat) :
    RModHom (ceDeg i (a + b)) (modTensor (ceDeg i a) (ceDeg i b)) :=
  match a, b with
  | 0, 0 => ceComul0L f2Mod
  | 0, 1 => ceComul0L (vecMod i)
  | 1, 0 => ceComul0R (vecMod i)
  | 0, 2 => ceComul0L f2Mod
  | 2, 0 => ceComul0R f2Mod
  | 1, 1 => ceComul11 i
  | _, _ => rmodHomZero _ _

def ceObj (i : Nat) : GradedCoalg f2Ring where
  deg := ceDeg i
  comul := ceComul i
  counit x := x
  counit_add _ _ := rfl
  counit_smul _ _ := rfl
  counit_zero := rfl
  left_counit d x := by
    cases d with
    | zero => cases x <;> rfl
    | succ d =>
      cases d with
      | zero =>
        let y : (vecMod i).carrier := x
        change (vecMod i).add ((vecMod i).smul f2Ring.one y) (vecMod i).zero = y
        rw [(vecMod i).one_smul, (vecMod i).add_comm, (vecMod i).zero_add]
      | succ d =>
        cases d with
        | zero => cases x <;> rfl
        | succ d => rfl
  right_counit d x := by
    cases d with
    | zero => cases x <;> rfl
    | succ d =>
      cases d with
      | zero =>
        let y : (vecMod i).carrier := x
        change (vecMod i).add ((vecMod i).smul f2Ring.one y) (vecMod i).zero = y
        rw [(vecMod i).one_smul, (vecMod i).add_comm, (vecMod i).zero_add]
      | succ d =>
        cases d with
        | zero => cases x <;> rfl
        | succ d => rfl

def ceStepDeg1 (i : Nat) : RModHom (vecMod (i + 1)) (vecMod i) where
  toFun v k := v k.succ
  map_add _ _ := rfl
  map_smul _ _ := rfl

def ceStepDeg (i : Nat) : (d : Nat) → RModHom (ceDeg (i + 1) d) (ceDeg i d)
  | 0 => rmodHomId f2Mod
  | 1 => ceStepDeg1 i
  | 2 => rmodHomId f2Mod
  | _ + 3 => rmodHomId unitMod

lemma ceStepDeg1_basis0 (i : Nat) :
    (ceStepDeg1 i).toFun (ceBasis (i + 1) 0) = (vecMod i).zero := by
  funext k
  change (if (0 : Fin (i + 1)) = k.succ then true else false) = false
  have hne : (0 : Fin (i + 1)) ≠ k.succ := Fin.ne_of_lt (Nat.succ_pos k.1)
  rw [if_neg hne]

lemma ceStepDeg1_prependFalse {i : Nat} (u : Fin i → Bool) :
    (ceStepDeg1 i).toFun (prependFalse u) = u := rfl

lemma ceComul0L_nat {M M' : RMod f2Ring} (f : RModHom M M') (x : M.carrier) :
    (tensorMap (rmodHomId f2Mod) f).toFun ((ceComul0L M).toFun x) =
      (ceComul0L M').toFun (f.toFun x) := rfl

lemma ceComul0R_nat {M M' : RMod f2Ring} (f : RModHom M M') (x : M.carrier) :
    (tensorMap f (rmodHomId f2Mod)).toFun ((ceComul0R M).toFun x) =
      (ceComul0R M').toFun (f.toFun x) := rfl

lemma tensorMap_zero {R : CommRing} {M M' N N' : RMod R}
    (f : RModHom M M') (g : RModHom N N') :
    (tensorMap f g).toFun (modTensor M N).zero = (modTensor M' N').zero := rfl

lemma ceStep_map_comul11 (i : Nat) (x : Bool) :
    (tensorMap (ceStepDeg1 i) (ceStepDeg1 i)).toFun ((ceComul11 (i + 1)).toFun x) =
      (ceComul11 i).toFun x := by
  cases x with
  | false => rfl
  | true =>
    change Quot.mk (TensorRel (vecMod i) (vecMod i))
        (((ceStepDeg1 i).toFun (ceBasis (i + 1) 0), (ceStepDeg1 i).toFun (ceBasis (i + 1) 0)) ::
          ((diagList i).map (fun p => (prependFalse p.1, prependFalse p.2))).map
            (fun p => ((ceStepDeg1 i).toFun p.1, (ceStepDeg1 i).toFun p.2))) =
      Quot.mk (TensorRel (vecMod i) (vecMod i)) (diagList i)
    rw [ceStepDeg1_basis0 i]
    have hmap :
        ((diagList i).map (fun p => (prependFalse p.1, prependFalse p.2))).map
          (fun p => ((ceStepDeg1 i).toFun p.1, (ceStepDeg1 i).toFun p.2)) = diagList i := by
      induction diagList i with
      | nil => rfl
      | cons p rest ih =>
        exact congrArg₂ List.cons rfl ih
    rw [hmap]
    exact Quot.sound (TensorRel.zero_left (M := vecMod i) (vecMod i).zero (diagList i))

def ceStep (i : Nat) : GradedCoalgHom (ceObj (i + 1)) (ceObj i) where
  degMap := ceStepDeg i
  map_comul a b x := by
    cases a with
    | zero =>
      cases b with
      | zero => exact ceComul0L_nat (rmodHomId f2Mod) x
      | succ b =>
        cases b with
        | zero => exact ceComul0L_nat (ceStepDeg1 i) x
        | succ b =>
          cases b with
          | zero => exact ceComul0L_nat (rmodHomId f2Mod) x
          | succ b => exact tensorMap_zero _ _
    | succ a =>
      cases a with
      | zero =>
        cases b with
        | zero => exact ceComul0R_nat (ceStepDeg1 i) x
        | succ b =>
          cases b with
          | zero => exact ceStep_map_comul11 i x
          | succ b => exact tensorMap_zero _ _
      | succ a =>
        cases a with
        | zero =>
          cases b with
          | zero => exact ceComul0R_nat (rmodHomId f2Mod) x
          | succ b => exact tensorMap_zero _ _
        | succ a => exact tensorMap_zero _ _
  map_counit _ := rfl

def ceSys : CoalgInvSys f2Ring where
  obj := ceObj
  step := ceStep

def dot : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | n + 1, u, w => xor (u 0 && w 0) (dot n (fun j => u j.succ) (fun j => w j.succ))

lemma dot_zero_right : ∀ (n : Nat) (w : Fin n → Bool), dot n w (fun _ => false) = false
  | 0, _ => rfl
  | n + 1, w => by
    change xor (w 0 && false) (dot n (fun j => w j.succ) (fun _ => false)) = false
    rw [dot_zero_right n (fun j => w j.succ)]
    cases w 0 <;> rfl

lemma dot_xor_right : ∀ (n : Nat) (w u1 u2 : Fin n → Bool),
    dot n w (fun k => xor (u1 k) (u2 k)) = xor (dot n w u1) (dot n w u2)
  | 0, _, _, _ => rfl
  | n + 1, w, u1, u2 => by
    change xor (w 0 && xor (u1 0) (u2 0))
        (dot n (fun j => w j.succ) (fun j => xor (u1 j.succ) (u2 j.succ))) =
      xor (xor (w 0 && u1 0) (dot n (fun j => w j.succ) (fun j => u1 j.succ)))
        (xor (w 0 && u2 0) (dot n (fun j => w j.succ) (fun j => u2 j.succ)))
    rw [dot_xor_right n (fun j => w j.succ) (fun j => u1 j.succ) (fun j => u2 j.succ)]
    cases w 0 <;> cases u1 0 <;> cases u2 0 <;>
      cases dot n (fun j => w j.succ) (fun j => u1 j.succ) <;>
      cases dot n (fun j => w j.succ) (fun j => u2 j.succ) <;> rfl

lemma dot_xor_left : ∀ (n : Nat) (u1 u2 w : Fin n → Bool),
    dot n (fun k => xor (u1 k) (u2 k)) w = xor (dot n u1 w) (dot n u2 w)
  | 0, _, _, _ => rfl
  | n + 1, u1, u2, w => by
    change xor (xor (u1 0) (u2 0) && w 0)
        (dot n (fun j => xor (u1 j.succ) (u2 j.succ)) (fun j => w j.succ)) =
      xor (xor (u1 0 && w 0) (dot n (fun j => u1 j.succ) (fun j => w j.succ)))
        (xor (u2 0 && w 0) (dot n (fun j => u2 j.succ) (fun j => w j.succ)))
    rw [dot_xor_left n (fun j => u1 j.succ) (fun j => u2 j.succ) (fun j => w j.succ)]
    cases u1 0 <;> cases u2 0 <;> cases w 0 <;>
      cases dot n (fun j => u1 j.succ) (fun j => w j.succ) <;>
      cases dot n (fun j => u2 j.succ) (fun j => w j.succ) <;> rfl

lemma dot_and_right : ∀ (n : Nat) (w u : Fin n → Bool) (b : Bool),
    dot n w (fun r => u r && b) = ((dot n u w) && b)
  | 0, _, _, b => by cases b <;> rfl
  | n + 1, w, u, b => by
    change xor (w 0 && (u 0 && b)) (dot n (fun j => w j.succ) (fun j => u j.succ && b)) =
      ((xor (u 0 && w 0) (dot n (fun j => u j.succ) (fun j => w j.succ))) && b)
    rw [dot_and_right n (fun j => w j.succ) (fun j => u j.succ) b]
    cases w 0 <;> cases u 0 <;> cases b <;>
      cases dot n (fun j => u j.succ) (fun j => w j.succ) <;> rfl

lemma dot_basis0 (n : Nat) (u : Fin (n + 1) → Bool) :
    dot (n + 1) u (ceBasis (n + 1) 0) = u 0 := by
  change xor (u 0 && true) (dot n (fun j => u j.succ) (fun j => if (0 : Fin (n + 1)) = j.succ then true else false)) = u 0
  have hfun : (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then true else false) = fun _ => false := by
    funext j
    exact if_neg (Fin.ne_of_lt (Nat.succ_pos j.1))
  rw [hfun, dot_zero_right]
  cases u 0 <;> rfl

lemma dot_diag : ∀ (n : Nat) (w : Fin n → Bool) (c : Fin n),
    dot n w (fun r => if r = c then true else false) = w c
  | 0, _, c => Fin.elim0 c
  | n + 1, w, c => by
    refine Fin.cases ?_ ?_ c
    · change xor (w 0 && true)
          (dot n (fun j => w j.succ) (fun j => if j.succ = (0 : Fin (n + 1)) then true else false)) = w 0
      have hfun : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then true else false) = fun _ => false := by
        funext j
        exact if_neg (Fin.ne_of_gt (Nat.succ_pos j.1))
      rw [hfun, dot_zero_right]
      cases w 0 <;> rfl
    · intro k
      change xor (w 0 && (if (0 : Fin (n + 1)) = k.succ then true else false))
          (dot n (fun j => w j.succ) (fun j => if j.succ = k.succ then true else false)) = w k.succ
      have h0 : (if (0 : Fin (n + 1)) = k.succ then true else false) = false :=
        if_neg (Fin.ne_of_lt (Nat.succ_pos k.1))
      have hfun : (fun j : Fin n => if j.succ = k.succ then true else false) =
          fun j => if j = k then true else false := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · have hne : j.succ ≠ k.succ := fun h => hj (Fin.succ_inj.mp h)
          rw [if_neg hne, if_neg hj]
      rw [h0, hfun, dot_diag n (fun j => w j.succ) k]
      cases w 0 <;> cases w k.succ <;> rfl

def listMat (n : Nat) (l : List ((Fin n → Bool) × (Fin n → Bool))) (r c : Fin n) : Bool :=
  l.foldr (fun p acc => xor (p.1 r && p.2 c) acc) false

lemma listMat_rel_pt (n : Nat) {l1 l2 : List ((vecMod n).carrier × (vecMod n).carrier)}
    (h : TensorRel (vecMod n) (vecMod n) l1 l2) : ∀ r c, listMat n l1 r c = listMat n l2 r c := by
  induction h with
  | swap a b p q =>
    intro r c
    induction p with
    | nil =>
      change xor (a.1 r && a.2 c) (xor (b.1 r && b.2 c) (listMat n q r c)) =
        xor (b.1 r && b.2 c) (xor (a.1 r && a.2 c) (listMat n q r c))
      cases a.1 r && a.2 c <;> cases b.1 r && b.2 c <;> cases listMat n q r c <;> rfl
    | cons x t ih =>
      exact congrArg (fun b => xor (x.1 r && x.2 c) b) ih
  | add_left m1 m2 v l =>
    intro r c
    change xor (xor (m1 r) (m2 r) && v c) (listMat n l r c) =
      xor (m1 r && v c) (xor (m2 r && v c) (listMat n l r c))
    cases m1 r <;> cases m2 r <;> cases v c <;> cases listMat n l r c <;> rfl
  | add_right u n1 n2 l =>
    intro r c
    change xor (u r && xor (n1 c) (n2 c)) (listMat n l r c) =
      xor (u r && n1 c) (xor (u r && n2 c) (listMat n l r c))
    cases u r <;> cases n1 c <;> cases n2 c <;> cases listMat n l r c <;> rfl
  | smul_left s u v l =>
    intro r c
    change xor ((s && u r) && v c) (listMat n l r c) =
      xor (u r && (s && v c)) (listMat n l r c)
    cases s <;> cases u r <;> cases v c <;> rfl
  | zero_left v l =>
    intro r c
    change xor (false && v c) (listMat n l r c) = listMat n l r c
    cases listMat n l r c <;> rfl
  | zero_right u l =>
    intro r c
    change xor (u r && false) (listMat n l r c) = listMat n l r c
    cases u r <;> cases listMat n l r c <;> rfl
  | cong_cons a _ ih =>
    intro r c
    exact congrArg (fun b => xor (a.1 r && a.2 c) b) (ih r c)

lemma listMat_rel (n : Nat) {l1 l2 : List ((vecMod n).carrier × (vecMod n).carrier)}
    (h : TensorRel (vecMod n) (vecMod n) l1 l2) : listMat n l1 = listMat n l2 :=
  funext fun r => funext fun c => listMat_rel_pt n h r c

def toMat (n : Nat) : (modTensor (vecMod n) (vecMod n)).carrier → (Fin n → Fin n → Bool) :=
  Quot.lift (listMat n) (fun _ _ h => listMat_rel n h)

lemma listMat_prependFalse_zero_left {n : Nat}
    (l : List ((Fin n → Bool) × (Fin n → Bool))) (c : Fin (n + 1)) :
    listMat (n + 1) (l.map (fun p => (prependFalse p.1, prependFalse p.2))) 0 c = false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [listMat, List.map_cons, List.foldr_cons]
    change xor (false && prependFalse p.2 c) (listMat (n + 1) _ 0 c) = false
    rw [ih]
    rfl

lemma listMat_prependFalse_zero_right {n : Nat}
    (l : List ((Fin n → Bool) × (Fin n → Bool))) (r : Fin (n + 1)) :
    listMat (n + 1) (l.map (fun p => (prependFalse p.1, prependFalse p.2))) r 0 = false := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [listMat, List.map_cons, List.foldr_cons]
    change xor (prependFalse p.1 r && false) (listMat (n + 1) _ r 0) = false
    rw [ih]
    cases prependFalse p.1 r <;> rfl

lemma listMat_prependFalse_succ {n : Nat}
    (l : List ((Fin n → Bool) × (Fin n → Bool))) (r c : Fin n) :
    listMat (n + 1) (l.map (fun p => (prependFalse p.1, prependFalse p.2))) r.succ c.succ =
      listMat n l r c := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [listMat, List.map_cons, List.foldr_cons]
    change xor (p.1 r && p.2 c) (listMat (n + 1) _ r.succ c.succ) =
      xor (p.1 r && p.2 c) (listMat n rest r c)
    rw [ih]

lemma listMat_diagList : ∀ (n : Nat) (r c : Fin n),
    listMat n (diagList n) r c = if r = c then true else false
  | 0, r, _ => Fin.elim0 r
  | n + 1, r, c => by
    refine Fin.cases ?_ (fun k => ?_) r
    · refine Fin.cases ?_ (fun j => ?_) c
      · change xor (true && true) (listMat (n + 1) _ 0 0) = true
        rw [listMat_prependFalse_zero_left]
        rfl
      · have hne0 : (0 : Fin (n + 1)) ≠ j.succ := Fin.ne_of_lt (Nat.succ_pos j.1)
        change xor (true && (if (0 : Fin (n + 1)) = j.succ then true else false))
            (listMat (n + 1) _ 0 j.succ) =
          if (0 : Fin (n + 1)) = j.succ then true else false
        rw [if_neg hne0, listMat_prependFalse_zero_left]
        rfl
    · refine Fin.cases ?_ (fun j => ?_) c
      · have hne0 : k.succ ≠ (0 : Fin (n + 1)) := Fin.ne_of_gt (Nat.succ_pos k.1)
        change xor ((if (0 : Fin (n + 1)) = k.succ then true else false) && true)
            (listMat (n + 1) _ k.succ 0) =
          if k.succ = (0 : Fin (n + 1)) then true else false
        rw [if_neg hne0.symm, if_neg hne0, listMat_prependFalse_zero_right]
        rfl
      · have h0k : (if (0 : Fin (n + 1)) = k.succ then true else false) = false :=
          if_neg (Fin.ne_of_lt (Nat.succ_pos k.1))
        change xor ((if (0 : Fin (n + 1)) = k.succ then true else false) &&
              (if (0 : Fin (n + 1)) = j.succ then true else false))
            (listMat (n + 1) _ k.succ j.succ) =
          if k.succ = j.succ then true else false
        rw [h0k, listMat_prependFalse_succ, listMat_diagList n k j]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
          rw [if_neg hne, if_neg hkj]
          rfl

lemma dot_listMat_zero (n : Nat) (l : List ((Fin n → Bool) × (Fin n → Bool)))
    (w : Fin n → Bool) (hw : ∀ p ∈ l, dot n p.1 w = false) (c : Fin n) :
    dot n w (fun r => listMat n l r c) = false := by
  induction l with
  | nil => exact dot_zero_right n w
  | cons p rest ih =>
    have hp : dot n p.1 w = false := hw p List.mem_cons_self
    have hrest : ∀ q ∈ rest, dot n q.1 w = false := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    change dot n w (fun r => xor (p.1 r && p.2 c) (listMat n rest r c)) = false
    rw [dot_xor_right, dot_and_right, hp, ih hrest]
    rfl

lemma list_split_pred {α : Type} (P : α → Bool) : ∀ (l : List α),
    (∃ x ∈ l, P x = true) →
    ∃ x : α, ∃ rest : List α, P x = true ∧ rest.length + 1 = l.length ∧
      (∀ y ∈ l, y = x ∨ y ∈ rest)
  | [], ⟨_, hmem, _⟩ => False.elim (List.not_mem_nil hmem)
  | a :: t, ⟨x, hmem, hx⟩ => by
    cases hPa : P a
    · have hxt : x ∈ t := by
        cases hmem with
        | head => rw [hPa] at hx; cases hx
        | tail _ ht => exact ht
      rcases list_split_pred P t ⟨x, hxt, hx⟩ with ⟨x', rest, hPx', hlen, hmem'⟩
      refine ⟨x', a :: rest, hPx', ?_, fun y hy => ?_⟩
      · change rest.length + 1 + 1 = t.length + 1
        rw [hlen]
      · cases hy with
        | head => exact Or.inr List.mem_cons_self
        | tail _ hyt =>
          rcases hmem' y hyt with rfl | hyr
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hyr)
    · refine ⟨a, t, hPa, rfl, fun y hy => ?_⟩
      cases hy with
      | head => exact Or.inl rfl
      | tail _ hyt => exact Or.inr hyt

lemma exists_nonzero_orth : ∀ (n : Nat) (ls : List (Fin n → Bool)),
    ls.length < n →
    ∃ w : Fin n → Bool, (∃ k : Fin n, w k = true) ∧ ∀ u ∈ ls, dot n u w = false
  | 0, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, ls, hlt => by
    by_cases hall : ∀ u ∈ ls, u 0 = false
    · refine ⟨ceBasis (n + 1) 0, ⟨0, rfl⟩, fun u hu => ?_⟩
      rw [dot_basis0, hall u hu]
    · have hex : ∃ u ∈ ls, u 0 = true := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro u hu
        cases hu0 : u 0
        · rfl
        · exact False.elim (hno ⟨u, hu, hu0⟩)
      rcases list_split_pred (fun u : Fin (n + 1) → Bool => u 0) ls hex with
        ⟨u0, rest, hu0, hlen, hsplit⟩
      have hrest_lt : rest.length < n := by
        rw [← hlen] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      let elim : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun v j =>
        if v 0 then xor (v j.succ) (u0 j.succ) else v j.succ
      have hmap_lt : (rest.map elim).length < n := by
        rw [List.length_map]
        exact hrest_lt
      rcases exists_nonzero_orth n (rest.map elim) hmap_lt with ⟨w', ⟨j0, hj0⟩, hw'⟩
      let w : Fin (n + 1) → Bool := fun k => match k with
        | ⟨0, _⟩ => dot n (fun j => u0 j.succ) w'
        | ⟨j + 1, hj⟩ => w' ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hdot_u0 : dot (n + 1) u0 w = false := by
        change xor (u0 0 && dot n (fun j => u0 j.succ) w') (dot n (fun j => u0 j.succ) w') = false
        rw [hu0]
        cases dot n (fun j => u0 j.succ) w' <;> rfl
      refine ⟨w, ⟨j0.succ, hj0⟩, fun u hu => ?_⟩
      rcases hsplit u hu with rfl | hurest
      · exact hdot_u0
      · have helim := hw' (elim u) (List.mem_map_of_mem hurest)
        cases hu_zero : u 0
        · change xor (u 0 && dot n (fun j => u0 j.succ) w') (dot n (fun j => u j.succ) w') = false
          rw [hu_zero]
          have heq : (fun j : Fin n => u j.succ) = elim u := by
            funext j
            change u j.succ = if u 0 then xor (u j.succ) (u0 j.succ) else u j.succ
            rw [hu_zero]
            rfl
          rw [heq, helim]
          rfl
        · change xor (u 0 && dot n (fun j => u0 j.succ) w') (dot n (fun j => u j.succ) w') = false
          rw [hu_zero]
          have hxor : xor (true && dot n (fun j => u0 j.succ) w') (dot n (fun j => u j.succ) w') =
              xor (dot n (fun j => u j.succ) w') (dot n (fun j => u0 j.succ) w') := by
            cases dot n (fun j => u0 j.succ) w' <;> cases dot n (fun j => u j.succ) w' <;> rfl
          rw [hxor, ← dot_xor_left]
          have heq : (fun j : Fin n => xor (u j.succ) (u0 j.succ)) = elim u := by
            funext j
            change xor (u j.succ) (u0 j.succ) = if u 0 then xor (u j.succ) (u0 j.succ) else u j.succ
            rw [hu_zero]
            rfl
          rw [heq, helim]

def ceOmega : (invLimMod ceSys 2).carrier := ⟨fun _ => true, fun _ => rfl⟩

lemma ceSys_not_in_image (t : (modTensor (invLimMod ceSys 1) (invLimMod ceSys 1)).carrier) :
    tensorLimCmp ceSys 1 1 t ≠ invLimComulRaw ceSys 1 1 ceOmega := by
  revert t
  refine Quot.ind (fun l heq => ?_)
  let n := l.length + 1
  have hlevel := congrArg (fun (z : invLimTensorCarrier ceSys 1 1) => toMat n (z.1 n)) heq
  let ls : List (Fin n → Bool) := l.map (fun p => p.1.1 n)
  have hlen : ls.length < n := by
    change (l.map (fun p => p.1.1 n)).length < l.length + 1
    rw [List.length_map]
    exact Nat.lt_succ_self l.length
  rcases exists_nonzero_orth n ls hlen with ⟨w, ⟨c, hc⟩, hw⟩
  let lproj : List ((Fin n → Bool) × (Fin n → Bool)) :=
    l.map (fun p => (p.1.1 n, p.2.1 n))
  have hrow := congrArg (fun M => dot n w (fun r => M r c)) hlevel
  have hmat_lhs :
      toMat n ((tensorLimCmp ceSys 1 1
        (Quot.mk (TensorRel (invLimMod ceSys 1) (invLimMod ceSys 1)) l)).1 n) =
      listMat n lproj := rfl
  have hmat_rhs :
      toMat n ((invLimComulRaw ceSys 1 1 ceOmega).1 n) = listMat n (diagList n) := by
    dsimp only [invLimComulRaw, ceOmega, ceSys, ceObj, ceComul, ceComul11, toMat]
    rfl
  rw [hmat_lhs, hmat_rhs] at hrow
  have hlhs_zero : dot n w (fun r => listMat n lproj r c) = false := by
    apply dot_listMat_zero n lproj w
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact hw (q.1.1 n) (List.mem_map_of_mem hq)
  have hrhs_wc : dot n w (fun r => listMat n (diagList n) r c) = w c := by
    have hfun : (fun r => listMat n (diagList n) r c) = fun r => if r = c then true else false := by
      funext r
      exact listMat_diagList n r c
    rw [hfun]
    exact dot_diag n w c
  rw [hlhs_zero, hrhs_wc, hc] at hrow
  cases hrow

theorem part3 :
    ∃ S : CoalgInvSys f2Ring,
      (∀ i d y, ∃ x, ((S.step i).degMap d).toFun x = y) ∧
      (∃ ω : (invLimMod S 2).carrier,
        ∀ t : (modTensor (invLimMod S 1) (invLimMod S 1)).carrier,
          tensorLimCmp S 1 1 t ≠ invLimComulRaw S 1 1 ω) ∧
      (LimCoalgStruct S → False) := by
  refine ⟨ceSys, ?_, ⟨ceOmega, ceSys_not_in_image⟩, ?_⟩
  · intro i d y
    cases d with
    | zero => exact ⟨y, rfl⟩
    | succ d =>
      cases d with
      | zero => exact ⟨prependFalse y, rfl⟩
      | succ d =>
        cases d with
        | zero => exact ⟨y, rfl⟩
        | succ d => exact ⟨y, rfl⟩
  · intro L
    apply ceSys_not_in_image ((L.comul 1 1).toFun ceOmega)
    apply Subtype.ext
    funext i
    exact L.compat_comul i 1 1 ceOmega

end OMA.P_mo_460734

theorem OMA.solution : type_of% @OMA.S_mo_460734.main :=
  ⟨OMA.P_mo_460734.part1, OMA.P_mo_460734.part2, OMA.P_mo_460734.part3⟩
