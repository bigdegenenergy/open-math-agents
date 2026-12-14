import OMAStatements.S_mo_130848

open OMA.S_mo_130848

namespace OMA.P_mo_130848

section GrVecLemmas

variable {k : Type} [Field k]

lemma grVec_add_neg_cancel (V : GrVec k) (x : V.carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.neg_add_cancel]

lemma grVec_neg_unique (V : GrVec k) {x y : V.carrier} (h : V.add x y = V.zero) :
    x = V.neg y := by
  calc x = V.add x V.zero := (V.add_zero x).symm
    _ = V.add x (V.add y (V.neg y)) := by rw [grVec_add_neg_cancel]
    _ = V.add (V.add x y) (V.neg y) := (V.add_assoc x y (V.neg y)).symm
    _ = V.add V.zero (V.neg y) := by rw [h]
    _ = V.neg y := V.zero_add _

lemma grVec_neg_zero (V : GrVec k) : V.neg V.zero = V.zero :=
  (grVec_neg_unique V (V.zero_add V.zero)).symm

lemma grVec_neg_neg (V : GrVec k) (x : V.carrier) : V.neg (V.neg x) = x :=
  (grVec_neg_unique V (grVec_add_neg_cancel V x)).symm

lemma grVec_neg_add (V : GrVec k) (x y : V.carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  refine (grVec_neg_unique V ?_).symm
  calc V.add (V.add (V.neg x) (V.neg y)) (V.add x y)
      = V.add (V.add (V.neg x) x) (V.add (V.neg y) y) := by
          rw [V.add_assoc, ← V.add_assoc (V.neg y), V.add_comm (V.neg y) x,
              V.add_assoc x, ← V.add_assoc]
    _ = V.add V.zero V.zero := by rw [V.neg_add_cancel, V.neg_add_cancel]
    _ = V.zero := V.zero_add V.zero

lemma grVec_smul_neg (V : GrVec k) (c : k) (x : V.carrier) :
    V.smul c (V.neg x) = V.neg (V.smul c x) := by
  refine grVec_neg_unique V ?_
  rw [← V.smul_add, V.neg_add_cancel, V.smul_zero_right]

lemma grVec_add_left_cancel (V : GrVec k) {x y z : V.carrier} (h : V.add x y = V.add x z) :
    y = z := by
  calc y = V.add (V.neg x) (V.add x y) := by rw [← V.add_assoc, V.neg_add_cancel, V.zero_add]
    _ = V.add (V.neg x) (V.add x z) := by rw [h]
    _ = z := by rw [← V.add_assoc, V.neg_add_cancel, V.zero_add]

lemma grVec_add_right_cancel (V : GrVec k) {x y z : V.carrier} (h : V.add x z = V.add y z) :
    x = y := by
  rw [V.add_comm x z, V.add_comm y z] at h
  exact grVec_add_left_cancel V h

lemma grVec_add_add_neg_cancel (V : GrVec k) (a b c : V.carrier) :
    V.add (V.add a (V.add b (V.neg c))) c = V.add a b := by
  rw [V.add_assoc, V.add_assoc, V.neg_add_cancel, V.add_zero]

lemma grVec_rearr5 (V : GrVec k) (a b c p q : V.carrier) :
    V.add a (V.add b (V.add c (V.add p q))) =
      V.add (V.add a p) (V.add (V.add b q) c) := by
  calc V.add a (V.add b (V.add c (V.add p q)))
      = V.add a (V.add p (V.add b (V.add q c))) := by
          congr 1
          rw [← V.add_assoc c p q, V.add_comm c p, V.add_assoc p c q,
              V.add_comm c q, ← V.add_assoc b p, V.add_comm b p, V.add_assoc p b]
    _ = V.add (V.add a p) (V.add (V.add b q) c) := by
          rw [← V.add_assoc a p, ← V.add_assoc b q]

end GrVecLemmas

section GrLinLemmas

variable {k : Type} [Field k]

def grLinNeg {V W : GrVec k} {d : Int} (f : GrLin V W d) : GrLin V W d where
  fn := fun x => W.neg (f.fn x)
  map_zero := by rw [f.map_zero, grVec_neg_zero]
  map_add := fun x y => by rw [f.map_add, grVec_neg_add]
  map_smul := fun c x => by rw [f.map_smul, grVec_smul_neg]
  map_hom := fun n x hx => W.isHom_neg (n + d) _ (f.map_hom n x hx)

def grLinSub {V W : GrVec k} {d : Int} (f g : GrLin V W d) : GrLin V W d :=
  grLinAdd f (grLinNeg g)

lemma grLinSum_fn_add {V W : GrVec k} {d : Int} (m : Nat) (f g : Nat → GrLin V W d)
    (x : V.carrier) :
    (grLinSum m (fun i => grLinAdd (f i) (g i))).fn x =
      W.add ((grLinSum m f).fn x) ((grLinSum m g).fn x) := by
  induction m with
  | zero => simp [grLinSum, grLinZero, W.zero_add]
  | succ m ih =>
    change W.add ((grLinSum m (fun i => grLinAdd (f i) (g i))).fn x)
        (W.add ((f m).fn x) ((g m).fn x)) =
      W.add (W.add ((grLinSum m f).fn x) ((f m).fn x))
        (W.add ((grLinSum m g).fn x) ((g m).fn x))
    rw [ih, W.add_assoc, ← W.add_assoc ((grLinSum m g).fn x),
        W.add_comm ((grLinSum m g).fn x) ((f m).fn x),
        W.add_assoc ((f m).fn x), ← W.add_assoc]

lemma grLinSum_fn_neg {V W : GrVec k} {d : Int} (m : Nat) (f : Nat → GrLin V W d)
    (x : V.carrier) :
    (grLinSum m (fun i => grLinNeg (f i))).fn x = W.neg ((grLinSum m f).fn x) := by
  induction m with
  | zero => simp [grLinSum, grLinZero, grVec_neg_zero]
  | succ m ih =>
    change W.add ((grLinSum m (fun i => grLinNeg (f i))).fn x) (W.neg ((f m).fn x)) =
      W.neg (W.add ((grLinSum m f).fn x) ((f m).fn x))
    rw [ih, grVec_neg_add]

lemma grLinSum_fn_zero {V W : GrVec k} {d : Int} (m : Nat) (f : Nat → GrLin V W d)
    (x : V.carrier) (hf : ∀ i < m, (f i).fn x = W.zero) :
    (grLinSum m f).fn x = W.zero := by
  induction m with
  | zero => simp [grLinSum, grLinZero]
  | succ m ih =>
    simp only [grLinSum, grLinAdd]
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), W.zero_add]

lemma grLinSum_fn_congr {V W : GrVec k} {d : Int} (m : Nat) (f g : Nat → GrLin V W d)
    (x : V.carrier) (h : ∀ i < m, (f i).fn x = (g i).fn x) :
    (grLinSum m f).fn x = (grLinSum m g).fn x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [grLinSum, grLinAdd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

lemma grLinSum_fn_comp_left {U V W : GrVec k} {d₁ d₂ : Int}
    (g : GrLin V W d₂) (m : Nat) (f : Nat → GrLin U V d₁) (x : U.carrier) :
    g.fn ((grLinSum m f).fn x) = (grLinSum m (fun i => grLinComp g (f i))).fn x := by
  induction m with
  | zero => simp [grLinSum, grLinZero, g.map_zero]
  | succ m ih =>
    change g.fn (V.add ((grLinSum m f).fn x) ((f m).fn x)) =
      W.add ((grLinSum m (fun i => grLinComp g (f i))).fn x) (g.fn ((f m).fn x))
    rw [g.map_add, ih]

lemma grLinSum_fn_comp_right {U V W : GrVec k} {d₁ d₂ : Int}
    (m : Nat) (g : Nat → GrLin V W d₂) (f : GrLin U V d₁) (x : U.carrier) :
    (grLinSum m g).fn (f.fn x) = (grLinSum m (fun i => grLinComp (g i) f)).fn x := by
  induction m with
  | zero => simp [grLinSum, grLinZero]
  | succ m ih =>
    change W.add ((grLinSum m g).fn (f.fn x)) ((g m).fn (f.fn x)) =
      W.add ((grLinSum m (fun i => grLinComp (g i) f)).fn x) ((g m).fn (f.fn x))
    rw [ih]

lemma grLinSum_fn_single {V W : GrVec k} {d : Int} (m s : Nat) (hs : s < m)
    (f : Nat → GrLin V W d) (x : V.carrier)
    (h0 : ∀ i < m, i ≠ s → (f i).fn x = W.zero) :
    (grLinSum m f).fn x = (f s).fn x := by
  induction m with
  | zero => exact absurd hs (Nat.not_lt_zero s)
  | succ m ih =>
    simp only [grLinSum, grLinAdd]
    by_cases hms : s = m
    · subst hms
      rw [grLinSum_fn_zero _ f x (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
          W.zero_add]
    · have hs' : s < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hms
      rw [ih hs' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (Ne.symm hms), W.add_zero]

lemma grLinSum_fn_swap {V W : GrVec k} {d : Int} (m₁ m₂ : Nat)
    (f : Nat → Nat → GrLin V W d) (x : V.carrier) :
    (grLinSum m₁ (fun i => grLinSum m₂ (fun j => f i j))).fn x =
      (grLinSum m₂ (fun j => grLinSum m₁ (fun i => f i j))).fn x := by
  induction m₁ with
  | zero =>
    simp only [grLinSum, grLinZero]
    exact (grLinSum_fn_zero m₂ _ x (fun _ _ => rfl)).symm
  | succ m₁ ih =>
    simp only [grLinSum, grLinAdd]
    rw [ih]
    symm
    have hstep :
        (grLinSum m₂ (fun j => grLinAdd (grLinSum m₁ (fun i => f i j)) (f m₁ j))).fn x =
          W.add ((grLinSum m₂ (fun j => grLinSum m₁ (fun i => f i j))).fn x)
                ((grLinSum m₂ (fun j => f m₁ j)).fn x) :=
      grLinSum_fn_add m₂ _ _ x
    exact hstep

lemma grLinSum_fn_shift {V W : GrVec k} {d : Int} (b r : Nat)
    (f : Nat → GrLin V W d) (x : V.carrier)
    (h0 : ∀ i < b, (f i).fn x = W.zero) :
    (grLinSum (b + r) f).fn x = (grLinSum r (fun c => f (b + c))).fn x := by
  induction r with
  | zero =>
    rw [Nat.add_zero]
    exact grLinSum_fn_zero b f x h0
  | succ r ih =>
    rw [← Nat.add_assoc]
    simp only [grLinSum, grLinAdd]
    rw [ih]

lemma grLinSum_fn_split_zero {V W : GrVec k} {d : Int} (m : Nat)
    (f : Nat → GrLin V W d) (x : V.carrier) :
    (grLinSum (m + 1) f).fn x =
      W.add ((f 0).fn x) ((grLinSum m (fun i => f (i + 1))).fn x) := by
  induction m with
  | zero => simp [grLinSum, grLinAdd, grLinZero, W.zero_add, W.add_zero]
  | succ m ih =>
    change W.add ((grLinSum (m + 1) f).fn x) ((f (m + 1)).fn x) =
      W.add ((f 0).fn x) (W.add ((grLinSum m (fun i => f (i + 1))).fn x) ((f (m + 1)).fn x))
    rw [ih, W.add_assoc]

end GrLinLemmas

section TriMapAlgebra

variable {k : Type} [Field k]

def triNeg {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) : TriMap X Y d where
  block := fun j n h => grLinNeg (F.block j n h)

def triSub {X Y : LenGrVec k} {d : Int} (F G : TriMap X Y d) : TriMap X Y d :=
  triAdd F (triNeg G)

lemma triEq_refl {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) : TriEq F F :=
  fun _ _ _ _ => rfl

lemma triEq_symm {X Y : LenGrVec k} {d₁ d₂ : Int} {F : TriMap X Y d₁} {G : TriMap X Y d₂}
    (h : TriEq F G) : TriEq G F :=
  fun j n hn x => (h j n hn x).symm

lemma triEq_trans {X Y : LenGrVec k} {d₁ d₂ d₃ : Int}
    {F : TriMap X Y d₁} {G : TriMap X Y d₂} {H : TriMap X Y d₃}
    (h1 : TriEq F G) (h2 : TriEq G H) : TriEq F H :=
  fun j n hn x => (h1 j n hn x).trans (h2 j n hn x)

lemma triAdd_comm {X Y : LenGrVec k} {d : Int} (F G : TriMap X Y d) :
    TriEq (triAdd F G) (triAdd G F) :=
  fun j _ _ _ => (Y j).add_comm _ _

lemma triAdd_assoc {X Y : LenGrVec k} {d : Int} (F G H : TriMap X Y d) :
    TriEq (triAdd (triAdd F G) H) (triAdd F (triAdd G H)) :=
  fun j _ _ _ => (Y j).add_assoc _ _ _

lemma triAdd_zero {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) :
    TriEq (triAdd F (triZero X Y d)) F :=
  fun j _ _ _ => (Y j).add_zero _

lemma triZero_add {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) :
    TriEq (triAdd (triZero X Y d) F) F :=
  fun j _ _ _ => (Y j).zero_add _

lemma triNeg_add_cancel {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) :
    TriEq (triAdd (triNeg F) F) (triZero X Y d) :=
  fun j _ _ _ => (Y j).neg_add_cancel _

lemma triAdd_neg_cancel {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) :
    TriEq (triAdd F (triNeg F)) (triZero X Y d) :=
  fun j _ _ _ => grVec_add_neg_cancel (Y j) _

lemma triAdd_congr_left {X Y : LenGrVec k} {d : Int} {F₁ F₂ : TriMap X Y d} (G : TriMap X Y d)
    (h : TriEq F₁ F₂) : TriEq (triAdd F₁ G) (triAdd F₂ G) :=
  fun j n hn x => by simp only [triAdd, grLinAdd]; rw [h j n hn x]

lemma triAdd_congr_right {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) {G₁ G₂ : TriMap X Y d}
    (h : TriEq G₁ G₂) : TriEq (triAdd F G₁) (triAdd F G₂) :=
  fun j n hn x => by simp only [triAdd, grLinAdd]; rw [h j n hn x]

lemma triNeg_congr {X Y : LenGrVec k} {d : Int} {F₁ F₂ : TriMap X Y d}
    (h : TriEq F₁ F₂) : TriEq (triNeg F₁) (triNeg F₂) :=
  fun j n hn x => by simp only [triNeg, grLinNeg]; rw [h j n hn x]

lemma grLinSum_fn_congr_deg {V W : GrVec k} {d₁ d₂ : Int} (m : Nat)
    (f : Nat → GrLin V W d₁) (g : Nat → GrLin V W d₂)
    (x : V.carrier) (h : ∀ i < m, (f i).fn x = (g i).fn x) :
    (grLinSum m f).fn x = (grLinSum m g).fn x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [grLinSum, grLinAdd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

lemma triComp_congr_left {X Y Z : LenGrVec k} {d₁ d₂ d₂' : Int}
    {G₁ : TriMap Y Z d₂} {G₂ : TriMap Y Z d₂'} (F : TriMap X Y d₁)
    (h : TriEq G₁ G₂) : TriEq (triComp G₁ F) (triComp G₂ F) := by
  intro j n hjn x
  simp only [triComp]
  refine grLinSum_fn_congr_deg (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp]
    exact h j (j + m) (Nat.le_add_right j m) _
  · simp only [dif_neg hjm, grLinZero]

lemma triComp_congr_right {X Y Z : LenGrVec k} {d₁ d₁' d₂ : Int}
    (G : TriMap Y Z d₂) {F₁ : TriMap X Y d₁} {F₂ : TriMap X Y d₁'}
    (h : TriEq F₁ F₂) : TriEq (triComp G F₁) (triComp G F₂) := by
  intro j n hjn x
  simp only [triComp]
  refine grLinSum_fn_congr_deg (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp]
    rw [h (j + m) n hjm x]
  · simp only [dif_neg hjm, grLinZero]

lemma triComp_triZero_left {X Y Z : LenGrVec k} (d₂ : Int) {d₁ : Int} (F : TriMap X Y d₁) :
    TriEq (triComp (triZero Y Z d₂) F) (triZero X Z (d₁ + d₂)) := by
  intro j n hjn x
  simp only [triComp, triZero]
  refine grLinSum_fn_zero (n - j + 1) _ x (fun m _ => ?_)
  by_cases hm : j + m ≤ n
  · simp [dif_pos hm, grLinComp, grLinZero]
  · simp [dif_neg hm, grLinZero]

lemma triComp_triZero_right {X Y Z : LenGrVec k} {d₂ : Int} (d₁ : Int) (G : TriMap Y Z d₂) :
    TriEq (triComp G (triZero X Y d₁)) (triZero X Z (d₁ + d₂)) := by
  intro j n hjn x
  simp only [triComp, triZero]
  refine grLinSum_fn_zero (n - j + 1) _ x (fun m _ => ?_)
  by_cases hm : j + m ≤ n
  · simp [dif_pos hm, grLinComp, grLinZero, (G.block j (j + m) _).map_zero]
  · simp [dif_neg hm, grLinZero]

lemma triComp_triAdd_left {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G₁ G₂ : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp (triAdd G₁ G₂) F) (triAdd (triComp G₁ F) (triComp G₂ F)) := by
  intro j n hjn x
  simp only [triComp, triAdd, grLinAdd]
  rw [← grLinSum_fn_add (n - j + 1) _ _ x]
  refine grLinSum_fn_congr (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp, grLinAdd]
  · simp only [dif_neg hjm, grLinAdd, grLinZero, (Z j).zero_add]

lemma triComp_triAdd_right {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F₁ F₂ : TriMap X Y d₁) :
    TriEq (triComp G (triAdd F₁ F₂)) (triAdd (triComp G F₁) (triComp G F₂)) := by
  intro j n hjn x
  simp only [triComp, triAdd, grLinAdd]
  rw [← grLinSum_fn_add (n - j + 1) _ _ x]
  refine grLinSum_fn_congr (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp, grLinAdd]
    exact (G.block j (j + m) (Nat.le_add_right j m)).map_add _ _
  · simp only [dif_neg hjm, grLinAdd, grLinZero, (Z j).zero_add]

lemma triComp_triNeg_left {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp (triNeg G) F) (triNeg (triComp G F)) := by
  intro j n hjn x
  simp only [triComp, triNeg, grLinNeg]
  rw [← grLinSum_fn_neg (n - j + 1) _ x]
  refine grLinSum_fn_congr (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp, grLinNeg]
  · simp only [dif_neg hjm, grLinNeg, grLinZero, grVec_neg_zero]

lemma triComp_triNeg_right {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp G (triNeg F)) (triNeg (triComp G F)) := by
  intro j n hjn x
  simp only [triComp, triNeg, grLinNeg]
  rw [← grLinSum_fn_neg (n - j + 1) _ x]
  refine grLinSum_fn_congr (n - j + 1) _ _ x (fun m hm => ?_)
  by_cases hjm : j + m ≤ n
  · simp only [dif_pos hjm, grLinComp, grLinNeg]
    refine grVec_neg_unique (Z j) ?_
    rw [← (G.block j (j + m) (Nat.le_add_right j m)).map_add,
        (Y (j + m)).neg_add_cancel,
        (G.block j (j + m) (Nat.le_add_right j m)).map_zero]
  · simp only [dif_neg hjm, grLinNeg, grLinZero, grVec_neg_zero]

lemma triDiag_block_self {X Y : LenGrVec k} {d : Int}
    (f : ∀ n, GrLin (X n) (Y n) d) (n : Nat) (hn : n ≤ n) (x : (X n).carrier) :
    ((triDiag f).block n n hn).fn x = (f n).fn x := by
  simp [triDiag]

lemma triDiag_block_ne {X Y : LenGrVec k} {d : Int}
    (f : ∀ n, GrLin (X n) (Y n) d) {j n : Nat} (hn : j ≤ n) (hne : j ≠ n) (x : (X n).carrier) :
    ((triDiag f).block j n hn).fn x = (Y j).zero := by
  simp [triDiag, hne, grLinZero]

lemma triComp_triDiag_left {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (g : ∀ n, GrLin (Y n) (Z n) d₂) (F : TriMap X Y d₁) :
    ∀ j n (h : j ≤ n) (x : (X n).carrier),
      ((triComp (triDiag g) F).block j n h).fn x = (g j).fn ((F.block j n h).fn x) := by
  intro j n hjn x
  simp only [triComp]
  rw [grLinSum_fn_single (n - j + 1) 0 (Nat.zero_lt_succ _) _ x]
  · simp [dif_pos hjn, grLinComp, triDiag]
  · intro m hm hm0
    by_cases hjm : j + m ≤ n
    · have hne : j ≠ j + m := by omega
      simp only [dif_pos hjm, grLinComp]
      exact triDiag_block_ne g (Nat.le_add_right j m) hne _
    · simp [dif_neg hjm, grLinZero]

lemma triComp_triDiag_right_term {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (f : ∀ n, GrLin (X n) (Y n) d₁)
    (j m n : Nat) (h1 : j ≤ j + m) (h2 : j + m ≤ n) (hjn : j ≤ n) (heq : j + m = n)
    (x : (X n).carrier) :
    (G.block j (j + m) h1).fn (((triDiag f).block (j + m) n h2).fn x) =
      (G.block j n hjn).fn ((f n).fn x) := by
  subst heq
  rw [triDiag_block_self]

lemma triComp_triDiag_right {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (f : ∀ n, GrLin (X n) (Y n) d₁) :
    ∀ j n (h : j ≤ n) (x : (X n).carrier),
      ((triComp G (triDiag f)).block j n h).fn x = (G.block j n h).fn ((f n).fn x) := by
  intro j n hjn x
  simp only [triComp]
  rw [grLinSum_fn_single (n - j + 1) (n - j) (Nat.lt_succ_self _) _ x]
  · have hjm : j + (n - j) ≤ n := by omega
    have heq : j + (n - j) = n := by omega
    simp only [dif_pos hjm, grLinComp]
    exact triComp_triDiag_right_term G f j (n - j) n (Nat.le_add_right j (n - j)) hjm hjn heq x
  · intro m hm hne
    by_cases hjm : j + m ≤ n
    · have hne' : j + m ≠ n := by omega
      simp only [dif_pos hjm, grLinComp]
      rw [triDiag_block_ne f hjm hne' x, (G.block j (j + m) _).map_zero]
    · simp [dif_neg hjm, grLinZero]

lemma triDiag_comp {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (g : ∀ n, GrLin (Y n) (Z n) d₂) (f : ∀ n, GrLin (X n) (Y n) d₁) :
    TriEq (triComp (triDiag g) (triDiag f)) (triDiag (fun n => grLinComp (g n) (f n))) := by
  intro j n hjn x
  rw [triComp_triDiag_left g (triDiag f) j n hjn x]
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    rfl
  · rw [triDiag_block_ne f hjn h x, triDiag_block_ne _ hjn h x, (g j).map_zero]

lemma triDiag_add {X Y : LenGrVec k} {d : Int}
    (f g : ∀ n, GrLin (X n) (Y n) d) :
    TriEq (triAdd (triDiag f) (triDiag g)) (triDiag (fun n => grLinAdd (f n) (g n))) := by
  intro j n hjn x
  by_cases h : j = n
  · subst h
    simp only [triAdd, grLinAdd]
    rw [triDiag_block_self, triDiag_block_self, triDiag_block_self]
  · simp only [triAdd, grLinAdd]
    rw [triDiag_block_ne f hjn h x, triDiag_block_ne g hjn h x,
        triDiag_block_ne _ hjn h x, (Y j).zero_add]

lemma triDiag_zero {X Y : LenGrVec k} (d : Int) :
    TriEq (triDiag (fun n => grLinZero (X n) (Y n) d)) (triZero X Y d) := by
  intro j n hjn x
  by_cases h : j = n
  · subst h; simp [triDiag, triZero, grLinZero]
  · rw [triDiag_block_ne _ hjn h x]; rfl

lemma triComp_triId_left {X Y : LenGrVec k} {d : Int} (F : TriMap X Y d) :
    TriEq (triComp (triId Y) F) F := by
  intro j n hjn x
  simp only [triComp]
  rw [grLinSum_fn_single (n - j + 1) 0 (Nat.zero_lt_succ _) _ x]
  · simp only [Nat.add_zero, dif_pos hjn, grLinComp]
    dsimp only [triId]
    rw [dif_pos rfl]
    rfl
  · intro m hm hm0
    by_cases hjm : j + m ≤ n
    · have hne : j ≠ j + m := by omega
      simp only [dif_pos hjm, grLinComp]
      dsimp only [triId]
      rw [dif_neg hne]
      rfl
    · simp [dif_neg hjm, grLinZero]

lemma triComp_diag_fn {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) (n : Nat) (x : (X n).carrier) :
    ((triComp G F).block n n (Nat.le_refl n)).fn x =
      (G.block n n (Nat.le_refl n)).fn ((F.block n n (Nat.le_refl n)).fn x) := by
  simp only [triComp]
  rw [grLinSum_fn_single (n - n + 1) 0 (by omega) _ x (fun m hm hm0 => by omega)]
  simp only [Nat.add_zero, dif_pos (Nat.le_refl n), grLinComp]

lemma triComp_triId_right_term {X Y : LenGrVec k} {d : Int} (G : TriMap X Y d)
    (j m n : Nat) (h1 : j ≤ j + m) (h2 : j + m ≤ n) (hjn : j ≤ n) (heq : j + m = n)
    (x : (X n).carrier) :
    (G.block j (j + m) h1).fn (((triId X).block (j + m) n h2).fn x) = (G.block j n hjn).fn x := by
  subst heq
  dsimp only [triId]
  rw [dif_pos rfl]
  rfl

lemma triComp_triId_right {X Y : LenGrVec k} {d : Int} (G : TriMap X Y d) :
    TriEq (triComp G (triId X)) G := by
  intro j n hjn x
  simp only [triComp]
  rw [grLinSum_fn_single (n - j + 1) (n - j) (Nat.lt_succ_self _) _ x]
  · have hjm : j + (n - j) ≤ n := by omega
    have heq : j + (n - j) = n := by omega
    simp only [dif_pos hjm, grLinComp]
    exact triComp_triId_right_term G j (n - j) n (Nat.le_add_right j (n - j)) hjm hjn heq x
  · intro m hm hne
    by_cases hjm : j + m ≤ n
    · have hne' : j + m ≠ n := by omega
      simp only [dif_pos hjm, grLinComp]
      dsimp only [triId]
      rw [dif_neg hne']
      simp only [grLinZero, (G.block j (j + m) _).map_zero]
    · simp [dif_neg hjm, grLinZero]

def grLinCastDeg {V W : GrVec k} {d₁ d₂ : Int} (h : d₁ = d₂) (f : GrLin V W d₁) :
    GrLin V W d₂ where
  fn := f.fn
  map_zero := f.map_zero
  map_add := f.map_add
  map_smul := f.map_smul
  map_hom := fun n x hx => h ▸ f.map_hom n x hx

lemma grLinSum_fn_castDeg {V W : GrVec k} {d₁ d₂ : Int} (h : d₁ = d₂) (m : Nat)
    (f : Nat → GrLin V W d₁) (x : V.carrier) :
    (grLinSum m (fun i => grLinCastDeg h (f i))).fn x = (grLinSum m f).fn x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [grLinSum, grLinAdd]
    rw [ih]
    rfl

lemma triComp_assoc_term {X Y Z W : LenGrVec k} {d₁ d₂ d₃ : Int}
    (H : TriMap Z W d₃) (G : TriMap Y Z d₂) (F : TriMap X Y d₁)
    (j b m₁ m₂ n : Nat) (h1 : j + b ≤ m₁) (h2 : m₁ ≤ n)
    (h3 : j + b ≤ m₂) (h4 : m₂ ≤ n) (heq : m₁ = m₂) (x : (X n).carrier) :
    (H.block j (j + b) (Nat.le_add_right j b)).fn
      ((G.block (j + b) m₁ h1).fn ((F.block m₁ n h2).fn x)) =
    (H.block j (j + b) (Nat.le_add_right j b)).fn
      ((G.block (j + b) m₂ h3).fn ((F.block m₂ n h4).fn x)) := by
  subst heq
  rfl

lemma triComp_assoc {X Y Z W : LenGrVec k} {d₁ d₂ d₃ : Int}
    (H : TriMap Z W d₃) (G : TriMap Y Z d₂) (F : TriMap X Y d₁) :
    TriEq (triComp (triComp H G) F) (triComp H (triComp G F)) := by
  intro j n hjn x
  let termR : Nat → Nat → GrLin (X n) (W j) (d₁ + d₂ + d₃) := fun b a =>
    if hba : b ≤ a then
      if han : j + a ≤ n then
        grLinComp (H.block j (j + b) (Nat.le_add_right j b))
          (grLinComp (G.block (j + b) (j + a) (by omega)) (F.block (j + a) n han))
      else
        grLinZero (X n) (W j) (d₁ + d₂ + d₃)
    else
      grLinZero (X n) (W j) (d₁ + d₂ + d₃)
  let term : Nat → Nat → GrLin (X n) (W j) (d₁ + (d₂ + d₃)) :=
    fun b a => grLinCastDeg (Int.add_assoc d₁ d₂ d₃) (termR b a)
  have hlhs : ((triComp (triComp H G) F).block j n hjn).fn x =
      (grLinSum (n - j + 1) (fun a => grLinSum (n - j + 1) (fun b => term b a))).fn x := by
    simp only [triComp]
    refine grLinSum_fn_congr (n - j + 1) _ _ x (fun a ha => ?_)
    have han : j + a ≤ n := by omega
    simp only [dif_pos han, grLinComp]
    rw [grLinSum_fn_comp_right ((j + a) - j + 1) _ (F.block (j + a) n han) x]
    have hsub : (j + a) - j + 1 = a + 1 := by omega
    rw [grLinSum_fn_congr ((j + a) - j + 1) _ (fun b => term b a) _ (fun b hb => ?_)]
    · have hzero : ∀ b < n - j + 1, ¬ (b < a + 1) → (term b a).fn x = (W j).zero := by
        intro b _ hnot
        have : ¬ (b ≤ a) := by omega
        simp [term, termR, this, grLinCastDeg, grLinZero]
      have hpad : ∀ M, a + 1 ≤ M → M ≤ n - j + 1 →
          (grLinSum (a + 1) (fun b => term b a)).fn x =
            (grLinSum M (fun b => term b a)).fn x := by
        intro M hle hle2
        induction M with
        | zero => omega
        | succ M ih =>
          by_cases heq : a + 1 = M + 1
          · rw [heq]
          · have hlt : a + 1 ≤ M := by omega
            have hlt2 : M ≤ n - j + 1 := by omega
            change (grLinSum (a + 1) (fun b => term b a)).fn x =
              (W j).add ((grLinSum M (fun b => term b a)).fn x) ((term M a).fn x)
            rw [← ih hlt hlt2, hzero M (by omega) (by omega), (W j).add_zero]
      rw [hsub]
      exact hpad (n - j + 1) (by omega) (Nat.le_refl _)
    · have hba : b ≤ a := by omega
      have hjb : j + b ≤ j + a := by omega
      simp only [grLinComp, dif_pos hjb, term, termR, grLinCastDeg, dif_pos hba, dif_pos han]
  have hrhs : ((triComp H (triComp G F)).block j n hjn).fn x =
      (grLinSum (n - j + 1) (fun b => grLinSum (n - j + 1) (fun a => termR b a))).fn x := by
    simp only [triComp]
    refine grLinSum_fn_congr (n - j + 1) _ _ x (fun b hb => ?_)
    have hjb : j + b ≤ n := by omega
    simp only [dif_pos hjb, grLinComp]
    rw [grLinSum_fn_comp_left (H.block j (j + b) (Nat.le_add_right j b)) (n - (j + b) + 1) _ x]
    have h0 : ∀ a < b, (termR b a).fn x = (W j).zero := by
      intro a ha
      have : ¬ (b ≤ a) := by omega
      simp [termR, this, grLinZero]
    have hadd : b + (n - (j + b) + 1) = n - j + 1 := by omega
    rw [← hadd, grLinSum_fn_shift b (n - (j + b) + 1) (fun a => termR b a) x h0]
    refine grLinSum_fn_congr (n - (j + b) + 1) _ _ x (fun c hc => ?_)
    have hba : b ≤ b + c := Nat.le_add_right b c
    have hcan : j + (b + c) ≤ n := by omega
    have hbc : (j + b) + c ≤ n := by omega
    simp only [dif_pos hbc, grLinComp, termR, dif_pos hba, dif_pos hcan]
    exact triComp_assoc_term H G F j b (j + b + c) (j + (b + c)) n (Nat.le_add_right (j + b) c) hbc
      (by omega) hcan (Nat.add_assoc j b c) x
  have hcast : ∀ M, (grLinSum M (fun b => grLinSum (n - j + 1) (fun a => term b a))).fn x =
      (grLinSum M (fun b => grLinSum (n - j + 1) (fun a => termR b a))).fn x := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      change (W j).add ((grLinSum M (fun b => grLinSum (n - j + 1) (fun a => term b a))).fn x)
                       ((grLinSum (n - j + 1) (fun a => term M a)).fn x) =
             (W j).add ((grLinSum M (fun b => grLinSum (n - j + 1) (fun a => termR b a))).fn x)
                       ((grLinSum (n - j + 1) (fun a => termR M a)).fn x)
      rw [ih, grLinSum_fn_castDeg]
  rw [hlhs, hrhs, grLinSum_fn_swap (n - j + 1) (n - j + 1) (fun a b => term b a) x, hcast (n - j + 1)]

end TriMapAlgebra

section TriInvAndPart1

variable {k : Type} [Field k]

def triInvAux {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) :
    Nat → ∀ j n : Nat, j ≤ n → GrLin (Y n) (X j) 0
  | 0, j, n, _ =>
    if h : j = n then h ▸ D.inv j else grLinZero (Y n) (X j) 0
  | d + 1, j, n, _ =>
    if h : j = n then
      h ▸ D.inv j
    else
      grLinNeg (grLinComp (D.inv j)
        (grLinSum (n - j) (fun m =>
          if hm : j + (m + 1) ≤ n then
            grLinComp (F.block j (j + (m + 1)) (by omega))
              (triInvAux F D d (j + (m + 1)) n hm)
          else
            grLinZero (Y n) (Y j) 0)))

lemma triInvAux_fuel {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) :
    ∀ d₁ d₂ j n (h : j ≤ n), n - j ≤ d₁ → n - j ≤ d₂ →
      (triInvAux F D d₁ j n h).fn = (triInvAux F D d₂ j n h).fn := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ j n h hd1 hd2
    have heq : j = n := by omega
    cases d₂ with
    | zero => simp [triInvAux, heq]
    | succ d₂ => simp [triInvAux, heq]
  | succ d₁ ih =>
    intro d₂ j n h hd1 hd2
    by_cases heq : j = n
    · cases d₂ with
      | zero => simp [triInvAux, heq]
      | succ d₂ => simp [triInvAux, heq]
    · have hlt : j < n := Nat.lt_of_le_of_ne h heq
      cases d₂ with
      | zero => omega
      | succ d₂ =>
        funext y
        simp only [triInvAux, dif_neg heq, grLinNeg, grLinComp]
        congr 2
        refine grLinSum_fn_congr (n - j) _ _ y (fun m hm => ?_)
        have hm' : j + (m + 1) ≤ n := by omega
        simp only [dif_pos hm']
        have hih := ih d₂ (j + (m + 1)) n hm' (by omega) (by omega)
        rw [hih]

lemma triInvAux_succ {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F)
    (d j n : Nat) (h : j ≤ n) (hd : n - j = d + 1) (y : (Y n).carrier) :
    (triInvAux F D (n - j) j n h).fn y = (triInvAux F D (d + 1) j n h).fn y := by
  rw [hd]

def triInv {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) : TriMap Y X 0 where
  block := fun j n h => triInvAux F D (n - j) j n h

lemma triInv_diag {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F)
    (n : Nat) (hn : n ≤ n) (y : (Y n).carrier) :
    ((triInv F D).block n n hn).fn y = (D.inv n).fn y := by
  simp [triInv, triInvAux]

lemma triInv_right_inv {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) :
    TriEq (triComp F (triInv F D)) (triId Y) := by
  intro j n hjn y
  by_cases heq : j = n
  · subst heq
    rw [triComp_diag_fn F (triInv F D) j y, triInv_diag, D.right_inv j y]
    dsimp only [triId]
    rw [dif_pos rfl]
    rfl
  · have hlt : j < n := Nat.lt_of_le_of_ne hjn heq
    have hid : ((triId Y).block j n hjn).fn y = (Y j).zero := by
      simp [triId, heq, grLinZero]
    rw [hid]
    simp only [triComp]
    have hsplit := grLinSum_fn_split_zero (n - j) (fun m =>
      if hm : j + m ≤ n then
        grLinComp (F.block j (j + m) (Nat.le_add_right j m)) ((triInv F D).block (j + m) n hm)
      else
        grLinZero (Y n) (Y j) (0 + 0)) y
    rw [hsplit]
    have h0 : ((if hm : j + 0 ≤ n then
        grLinComp (F.block j (j + 0) (Nat.le_add_right j 0)) ((triInv F D).block (j + 0) n hm)
      else grLinZero (Y n) (Y j) (0 + 0)).fn y) =
        (F.block j j (Nat.le_refl j)).fn (((triInv F D).block j n hjn).fn y) := by
      simp [dif_pos hjn, grLinComp]
    rw [h0]
    have hdef : ((triInv F D).block j n hjn).fn y =
        (X j).neg ((D.inv j).fn ((grLinSum (n - j) (fun m =>
          if hm : j + (m + 1) ≤ n then
            grLinComp (F.block j (j + (m + 1)) (by omega))
              ((triInv F D).block (j + (m + 1)) n hm)
          else grLinZero (Y n) (Y j) 0)).fn y)) := by
      have hnj : n - j = (n - j - 1) + 1 := by omega
      dsimp only [triInv]
      rw [triInvAux_succ F D (n - j - 1) j n hjn hnj y]
      simp only [triInvAux, dif_neg heq, grLinNeg, grLinComp]
      congr 2
      refine grLinSum_fn_congr (n - j) _ _ y (fun m hm => ?_)
      have hm' : j + (m + 1) ≤ n := by omega
      simp only [dif_pos hm']
      rw [triInvAux_fuel F D (n - j - 1) (n - (j + (m + 1))) (j + (m + 1)) n hm' (by omega) (Nat.le_refl _)]
    rw [hdef]
    let S_sum : (Y j).carrier := (grLinSum (n - j) (fun m =>
      if hm : j + (m + 1) ≤ n then
        grLinComp (F.block j (j + (m + 1)) (by omega))
          ((triInv F D).block (j + (m + 1)) n hm)
      else grLinZero (Y n) (Y j) 0)).fn y
    have hneg : (F.block j j (Nat.le_refl j)).fn ((X j).neg ((D.inv j).fn S_sum)) =
        (Y j).neg ((F.block j j (Nat.le_refl j)).fn ((D.inv j).fn S_sum)) := by
      refine grVec_neg_unique (Y j) ?_
      rw [← (F.block j j (Nat.le_refl j)).map_add, (X j).neg_add_cancel,
          (F.block j j (Nat.le_refl j)).map_zero]
    rw [hneg, D.right_inv j S_sum]
    have htail : (grLinSum (n - j) (fun i =>
        if hm : j + (i + 1) ≤ n then
          grLinComp (F.block j (j + (i + 1)) (Nat.le_add_right j (i + 1)))
            ((triInv F D).block (j + (i + 1)) n hm)
        else grLinZero (Y n) (Y j) (0 + 0))).fn y =
        (grLinSum (n - j) (fun m =>
          if hm : j + (m + 1) ≤ n then
            grLinComp (F.block j (j + (m + 1)) (by omega))
              ((triInv F D).block (j + (m + 1)) n hm)
          else grLinZero (Y n) (Y j) 0)).fn y := by
      refine grLinSum_fn_congr (n - j) _ _ y (fun m hm => ?_)
      by_cases hm' : j + (m + 1) ≤ n
      · simp [dif_pos hm', grLinComp]
      · simp [dif_neg hm', grLinZero]
    rw [htail, (Y j).neg_add_cancel]

def diagInvTriInv {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) :
    DiagInv (triInv F D) where
  inv := fun n => F.block n n (Nat.le_refl n)
  left_inv := fun n y => by rw [triInv_diag]; exact D.right_inv n y
  right_inv := fun n x => by rw [triInv_diag]; exact D.left_inv n x

lemma triInv_left_inv {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F) :
    TriEq (triComp (triInv F D) F) (triId X) := by
  let G := triInv F D
  let H := triInv G (diagInvTriInv F D)
  have hFG : TriEq (triComp F G) (triId Y) := triInv_right_inv F D
  have hGH : TriEq (triComp G H) (triId X) := triInv_right_inv G (diagInvTriInv F D)
  have hFH : TriEq F H :=
    triEq_trans (triEq_symm (triComp_triId_right F))
      (triEq_trans (triComp_congr_right F (triEq_symm hGH))
        (triEq_trans (triEq_symm (triComp_assoc F G H))
          (triEq_trans (triComp_congr_left H hFG) (triComp_triId_left H))))
  exact triEq_trans (triComp_congr_right G hFH) hGH

lemma triInv_unique_right {X Y : LenGrVec k} (F : TriMap X Y 0) (D : DiagInv F)
    (G' : TriMap Y X 0) (hFG' : TriEq (triComp F G') (triId Y)) :
    TriEq G' (triInv F D) := by
  let G := triInv F D
  have hGF : TriEq (triComp G F) (triId X) := triInv_left_inv F D
  exact triEq_trans (triEq_symm (triComp_triId_left G'))
    (triEq_trans (triComp_congr_left G' (triEq_symm hGF))
      (triEq_trans (triComp_assoc G F G')
        (triEq_trans (triComp_congr_right G hFG') (triComp_triId_right G))))

theorem part1_thm :
    ∀ (k : Type) [Field k] (X Y : LenGrVec k) (A : BarAInf X) (B : BarAInf Y)
      (F : BarAInfHom A B),
      DiagInv F.map →
      ∃ G : BarAInfHom B A,
        TriEq (triComp F.map G.map) (triId Y) ∧
        TriEq (triComp G.map F.map) (triId X) ∧
        (∀ G' : BarAInfHom B A,
          TriEq (triComp F.map G'.map) (triId Y) → TriEq G'.map G.map) := by
  intro k _ X Y A B F D
  let Gmap := triInv F.map D
  have hFG : TriEq (triComp F.map Gmap) (triId Y) := triInv_right_inv F.map D
  have hGF : TriEq (triComp Gmap F.map) (triId X) := triInv_left_inv F.map D
  have hcomm : TriEq (triComp Gmap B.b) (triComp A.b Gmap) :=
    triEq_trans (triComp_congr_right Gmap (triEq_trans (triEq_symm (triComp_triId_right B.b))
      (triComp_congr_right B.b (triEq_symm hFG))))
      (triEq_trans (triComp_congr_right Gmap (triEq_symm (triComp_assoc B.b F.map Gmap)))
        (triEq_trans (triComp_congr_right Gmap (triComp_congr_left Gmap (triEq_symm F.comm)))
          (triEq_trans (triComp_congr_right Gmap (triComp_assoc F.map A.b Gmap))
            (triEq_trans (triEq_symm (triComp_assoc Gmap F.map (triComp A.b Gmap)))
              (triEq_trans (triComp_congr_left (triComp A.b Gmap) hGF)
                (triComp_triId_left (triComp A.b Gmap)))))))
  let G : BarAInfHom B A := ⟨Gmap, hcomm⟩
  exact ⟨G, hFG, hGF, fun G' hFG' => triInv_unique_right F.map D G'.map hFG'⟩

end TriInvAndPart1

section Part2

variable {k : Type} [Field k]

def homComp {X Y Z : LenGrVec k} {A : BarAInf X} {B : BarAInf Y} {C : BarAInf Z}
    (G : BarAInfHom B C) (F : BarAInfHom A B) : BarAInfHom A C where
  map := triComp G.map F.map
  comm := by
    refine triEq_trans (triComp_assoc G.map F.map A.b) ?_
    refine triEq_trans (triComp_congr_right G.map F.comm) ?_
    refine triEq_trans (triEq_symm (triComp_assoc G.map B.b F.map)) ?_
    refine triEq_trans (triComp_congr_left F.map G.comm) ?_
    exact triComp_assoc C.b G.map F.map

theorem part2_thm :
    ∀ (k : Type) [Field k] (X Y : LenGrVec k) (A : BarAInf X)
      (MK MKS : BarAInf Y)
      (FK : BarAInfHom MK A) (GKS : BarAInfHom A MKS),
      DiagInv (triComp GKS.map FK.map) →
      ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
        TriEq Phi.map (triComp GKS.map FK.map) ∧
        TriEq (triComp Phi.map Psi.map) (triId Y) ∧
        TriEq (triComp Psi.map Phi.map) (triId Y) := by
  intro k _ X Y A MK MKS FK GKS D
  let Phi := homComp GKS FK
  obtain ⟨Psi, hPhiPsi, hPsiPhi, _⟩ := part1_thm k Y Y MK MKS Phi D
  exact ⟨Phi, Psi, triEq_refl Phi.map, hPhiPsi, hPsiPhi⟩

end Part2

section Part3BPL

variable {k : Type} [Field k]

def bplD {X Y : LenGrVec k} (S : BarSDR X Y) : TriMap X X 1 := triDiag S.dX
def bplI {X Y : LenGrVec k} (S : BarSDR X Y) : TriMap Y X 0 := triDiag S.i
def bplPr {X Y : LenGrVec k} (S : BarSDR X Y) : TriMap X Y 0 := triDiag S.p
def bplH {X Y : LenGrVec k} (S : BarSDR X Y) : TriMap X X (-1) := triDiag S.h

def bplAopInv {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 0 :=
  triAdd (triId X) (triComp P.delta (bplH S))

def bplAopInvDiag {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    DiagInv (bplAopInv S P) where
  inv := fun n => grLinId (X n)
  left_inv := fun n x => by
    dsimp only [bplAopInv, triAdd, grLinAdd, grLinId]
    have hid : ((triId X).block n n (Nat.le_refl n)).fn x = x := by
      dsimp only [triId]; rw [dif_pos rfl]; rfl
    have hdh : ((triComp P.delta (bplH S)).block n n (Nat.le_refl n)).fn x = (X n).zero := by
      dsimp only [bplH]
      rw [triComp_triDiag_right P.delta S.h n n (Nat.le_refl n) x]
      exact P.strict_diag n ((S.h n).fn x)
    rw [hid, hdh, (X n).add_zero]
  right_inv := fun n x => by
    dsimp only [bplAopInv, triAdd, grLinAdd, grLinId]
    have hid : ((triId X).block n n (Nat.le_refl n)).fn x = x := by
      dsimp only [triId]; rw [dif_pos rfl]; rfl
    have hdh : ((triComp P.delta (bplH S)).block n n (Nat.le_refl n)).fn x = (X n).zero := by
      dsimp only [bplH]
      rw [triComp_triDiag_right P.delta S.h n n (Nat.le_refl n) x]
      exact P.strict_diag n ((S.h n).fn x)
    rw [hid, hdh, (X n).add_zero]

def bplT {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 0 :=
  triInv (bplAopInv S P) (bplAopInvDiag S P)

def bplSigma {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap X X 1 :=
  triComp (bplT S P) P.delta

def bplB {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap Y Y 1 :=
  triComp (bplPr S) (triComp (bplSigma S P) (bplI S))

def bplFMap {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap Y X 0 :=
  triSub (bplI S) (triComp (bplH S) (triComp (bplSigma S P) (bplI S)))

def bplGMap {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : TriMap X Y 0 :=
  triSub (bplPr S) (triComp (bplPr S) (triComp (bplSigma S P) (bplH S)))

lemma bplSigma_diag_zero {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) (n : Nat)
    (x : (X n).carrier) :
    ((bplSigma S P).block n n (Nat.le_refl n)).fn x = (X n).zero := by
  dsimp only [bplSigma]
  rw [triComp_diag_fn (bplT S P) P.delta n x]
  rw [P.strict_diag n x, ((bplT S P).block n n (Nat.le_refl n)).map_zero]

lemma bpl_D_sq {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplD S) (bplD S)) (triZero X X 2) := by
  refine triEq_trans (triDiag_comp S.dX S.dX) ?_
  refine triEq_trans ?_ (triDiag_zero 2)
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.dX_sq j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_D_I {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplD S) (bplI S)) (triZero Y X 1) := by
  refine triEq_trans (triDiag_comp S.dX S.i) ?_
  refine triEq_trans ?_ (triDiag_zero 1)
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.dX_i j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_Pr_D {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplPr S) (bplD S)) (triZero X Y 1) := by
  refine triEq_trans (triDiag_comp S.p S.dX) ?_
  refine triEq_trans ?_ (triDiag_zero 1)
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.p_dX j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_Pr_I {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplPr S) (bplI S)) (triId Y) := by
  refine triEq_trans (triDiag_comp S.p S.i) ?_
  refine triEq_trans ?_ (triDiag_id_eq Y)
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.p_i j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]
where
  triDiag_id_eq (Z : LenGrVec k) : TriEq (triDiag (fun n => grLinId (Z n))) (triId Z) := by
    intro j n hjn x
    by_cases h : j = n
    · subst h; simp [triDiag, triId, grLinId]
    · rw [triDiag_block_ne _ hjn h x]; simp [triId, h, grLinZero]

lemma bpl_H_sq {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplH S) (bplH S)) (triZero X X (-2)) := by
  refine triEq_trans (triDiag_comp S.h S.h) ?_
  refine triEq_trans ?_ (triDiag_zero (-2))
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.h_sq j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_H_I {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplH S) (bplI S)) (triZero Y X (-1)) := by
  refine triEq_trans (triDiag_comp S.h S.i) ?_
  refine triEq_trans ?_ (triDiag_zero (-1))
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.h_i j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_Pr_H {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triComp (bplPr S) (bplH S)) (triZero X Y (-1)) := by
  refine triEq_trans (triDiag_comp S.p S.h) ?_
  refine triEq_trans ?_ (triDiag_zero (-1))
  intro j n hjn x
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self]
    exact S.p_h j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x]

lemma bpl_homotopy {X Y : LenGrVec k} (S : BarSDR X Y) :
    TriEq (triAdd (triComp (bplD S) (bplH S) : TriMap X X 0) (triComp (bplH S) (bplD S) : TriMap X X 0))
      (triSub (triId X) (triComp (bplI S) (bplPr S) : TriMap X X 0)) := by
  intro j n hjn x
  simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
  dsimp only [bplD, bplH, bplI, bplPr]
  rw [triDiag_comp S.dX S.h j n hjn x, triDiag_comp S.h S.dX j n hjn x,
      triDiag_comp S.i S.p j n hjn x]
  by_cases h : j = n
  · subst h
    rw [triDiag_block_self, triDiag_block_self, triDiag_block_self]
    simp only [triId, grLinId, grLinComp]
    exact S.homotopy j x
  · rw [triDiag_block_ne _ hjn h x, triDiag_block_ne _ hjn h x,
        triDiag_block_ne _ hjn h x]
    simp only [triId, dif_neg h, grLinZero, (X j).zero_add, grVec_neg_zero]

lemma tri_sub_eq_of_add {X Y : LenGrVec k} {d : Int} {A B C : TriMap X Y d}
    (h : TriEq (triAdd A B) C) : TriEq A (triSub C B) := by
  intro j n hn x
  have h1 := h j n hn x
  simp only [triAdd, grLinAdd] at h1
  simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg]
  calc (A.block j n hn).fn x
      = (Y j).add ((A.block j n hn).fn x) (Y j).zero := ((Y j).add_zero _).symm
    _ = (Y j).add ((A.block j n hn).fn x) ((Y j).add ((B.block j n hn).fn x) ((Y j).neg ((B.block j n hn).fn x))) := by
        rw [grVec_add_neg_cancel]
    _ = (Y j).add ((C.block j n hn).fn x) ((Y j).neg ((B.block j n hn).fn x)) := by
        rw [← (Y j).add_assoc, h1]

lemma bpl_T_eq_sub {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (bplT S P) (triSub (triId X) (triComp (bplSigma S P) (bplH S))) := by
  refine tri_sub_eq_of_add ?_
  have hTA : TriEq (triComp (bplT S P) (bplAopInv S P)) (triId X) :=
    triInv_left_inv (bplAopInv S P) (bplAopInvDiag S P)
  have h1 : TriEq (triComp (bplT S P) (bplAopInv S P))
      (triAdd (triComp (bplT S P) (triId X)) (triComp (bplT S P) (triComp P.delta (bplH S)))) :=
    triComp_triAdd_right (bplT S P) (triId X) (triComp P.delta (bplH S))
  have h2 : TriEq (triAdd (triComp (bplT S P) (triId X)) (triComp (bplT S P) (triComp P.delta (bplH S))))
      (triAdd (bplT S P) (triComp (bplSigma S P) (bplH S))) :=
    triEq_trans (triAdd_congr_left _ (triComp_triId_right (bplT S P)))
      (triAdd_congr_right _ (triEq_symm (triComp_assoc (bplT S P) P.delta (bplH S))))
  exact triEq_trans (triEq_symm h2) (triEq_trans (triEq_symm h1) hTA)

lemma bpl_delta_Bop {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp P.delta (triSub (triId X) (triComp (bplH S) (bplSigma S P)))) (bplSigma S P) := by
  have hAT : TriEq (triComp (bplAopInv S P) (bplT S P)) (triId X) :=
    triInv_right_inv (bplAopInv S P) (bplAopInvDiag S P)
  have h1 : TriEq (triComp (bplAopInv S P) (bplSigma S P)) P.delta :=
    triEq_trans (triEq_symm (triComp_assoc (bplAopInv S P) (bplT S P) P.delta))
      (triEq_trans (triComp_congr_left P.delta hAT) (triComp_triId_left P.delta))
  have h2 : TriEq (triComp (bplAopInv S P) (bplSigma S P))
      (triAdd (bplSigma S P) (triComp (triComp P.delta (bplH S)) (bplSigma S P))) := by
    refine triEq_trans (triComp_triAdd_left (triId X) (triComp P.delta (bplH S)) (bplSigma S P)) ?_
    exact triAdd_congr_left _ (triComp_triId_left (bplSigma S P))
  have hsum : TriEq (triAdd (bplSigma S P) (triComp P.delta (triComp (bplH S) (bplSigma S P)))) P.delta := by
    refine triEq_trans (triAdd_congr_right _ (triEq_symm (triComp_assoc P.delta (bplH S) (bplSigma S P)))) ?_
    exact triEq_trans (triEq_symm h2) h1
  have hsub : TriEq (bplSigma S P) (triSub P.delta (triComp P.delta (triComp (bplH S) (bplSigma S P)))) :=
    tri_sub_eq_of_add hsum
  refine triEq_trans ?_ (triEq_symm hsub)
  refine triEq_trans (triComp_triAdd_right P.delta (triId X) (triNeg (triComp (bplH S) (bplSigma S P)))) ?_
  refine triAdd_congr_left _ (triComp_triId_right P.delta) |> fun ha =>
    triEq_trans ha (triAdd_congr_right _ (triComp_triNeg_right P.delta (triComp (bplH S) (bplSigma S P))))

lemma bpl_Sigma_H_delta {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triSub P.delta (triComp (bplSigma S P) (triComp (bplH S) P.delta))) (bplSigma S P) := by
  have hTA : TriEq (triComp (bplT S P) (bplAopInv S P)) (triId X) :=
    triInv_left_inv (bplAopInv S P) (bplAopInvDiag S P)
  have hsum : TriEq (triAdd (bplSigma S P) (triComp (bplSigma S P) (triComp (bplH S) P.delta))) P.delta :=
    triEq_trans (triAdd_congr_right _ (triEq_trans (triComp_assoc (bplT S P) P.delta (triComp (bplH S) P.delta))
        (triComp_congr_right (bplT S P) (triEq_symm (triComp_assoc P.delta (bplH S) P.delta)))))
      (triEq_trans (triEq_symm (triComp_triAdd_right (bplT S P) P.delta (triComp (triComp P.delta (bplH S)) P.delta)))
        (triEq_trans (triComp_congr_right (bplT S P)
          (triEq_trans (triAdd_congr_left _ (triEq_symm (triComp_triId_left P.delta)))
            (triEq_symm (triComp_triAdd_left (triId X) (triComp P.delta (bplH S)) P.delta))))
          (triEq_trans (triEq_symm (triComp_assoc (bplT S P) (bplAopInv S P) P.delta))
            (triEq_trans (triComp_congr_left P.delta hTA) (triComp_triId_left P.delta)))))
  exact triEq_symm (tri_sub_eq_of_add hsum)

lemma bpl_pert_expanded {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triAdd (triComp (bplD S) P.delta) (triAdd (triComp P.delta (bplD S)) (triComp P.delta P.delta)))
      (triZero X X 2) := by
  have h1 : TriEq (triComp (triAdd (bplD S) P.delta) (triAdd (bplD S) P.delta)) (triZero X X 2) :=
    P.pert_sq
  have hexp : TriEq (triComp (triAdd (bplD S) P.delta) (triAdd (bplD S) P.delta))
      (triAdd (triAdd (triComp (bplD S) (bplD S)) (triComp (bplD S) P.delta))
        (triAdd (triComp P.delta (bplD S)) (triComp P.delta P.delta))) := by
    refine triEq_trans (triComp_triAdd_left (bplD S) P.delta (triAdd (bplD S) P.delta)) ?_
    exact triEq_trans (triAdd_congr_left _ (triComp_triAdd_right (bplD S) (bplD S) P.delta))
      (triAdd_congr_right _ (triComp_triAdd_right P.delta (bplD S) P.delta))
  have h2 := triEq_trans (triEq_symm hexp) h1
  refine triEq_trans ?_ h2
  refine triAdd_congr_left _ ?_
  refine triEq_symm (triEq_trans (triAdd_congr_left _ (bpl_D_sq S)) (triZero_add (triComp (bplD S) P.delta)))

lemma bpl_fundamental {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triAdd (triComp (bplD S) (bplSigma S P))
      (triAdd (triComp (bplSigma S P) (bplD S))
        (triComp (bplSigma S P) (triComp (bplI S) (triComp (bplPr S) (bplSigma S P))))))
      (triZero X X 2) := by
  let D := bplD S
  let H := bplH S
  let I := bplI S
  let Pr := bplPr S
  let Sig := bplSigma S P
  let T := bplT S P
  let Bop := triSub (triId X) (triComp H Sig)
  have hT_sub : TriEq T (triSub (triId X) (triComp Sig H)) := bpl_T_eq_sub S P
  have hdB : TriEq (triComp P.delta Bop) Sig := bpl_delta_Bop S P
  have h1 : TriEq (triComp T (triComp (triComp D P.delta) Bop))
      (triSub (triComp D Sig) (triComp Sig (triComp H (triComp D Sig)))) :=
    triEq_trans (triComp_congr_right T (triComp_assoc D P.delta Bop))
      (triEq_trans (triComp_congr_right T (triComp_congr_right D hdB))
        (triEq_trans (triComp_congr_left (triComp D Sig) hT_sub)
          (triEq_trans (triComp_triAdd_left (triId X) (triNeg (triComp Sig H)) (triComp D Sig))
            (triEq_trans (triAdd_congr_left _ (triComp_triId_left (triComp D Sig)))
              (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp Sig H) (triComp D Sig))
                (triNeg_congr (triComp_assoc Sig H (triComp D Sig)))))))))
  have h2 : TriEq (triComp T (triComp (triComp P.delta D) Bop))
      (triSub (triComp Sig D) (triComp Sig (triComp D (triComp H Sig)))) :=
    triEq_trans (triEq_trans (triEq_symm (triComp_assoc T (triComp P.delta D) Bop))
        (triEq_trans (triComp_congr_left Bop (triEq_symm (triComp_assoc T P.delta D)))
          (triComp_assoc (triComp T P.delta) D Bop)))
      (triEq_trans (triComp_congr_right Sig
        (triEq_trans (triComp_triAdd_right D (triId X) (triNeg (triComp H Sig)))
          (triEq_trans (triAdd_congr_left _ (triComp_triId_right D))
            (triAdd_congr_right _ (triComp_triNeg_right D (triComp H Sig))))))
        (triEq_trans (triComp_triAdd_right Sig D (triNeg (triComp D (triComp H Sig))))
          (triAdd_congr_right _ (triComp_triNeg_right Sig (triComp D (triComp H Sig))))))
  have h3 : TriEq (triComp T (triComp (triComp P.delta P.delta) Bop)) (triComp Sig Sig) :=
    triEq_trans (triEq_trans (triEq_symm (triComp_assoc T (triComp P.delta P.delta) Bop))
        (triEq_trans (triComp_congr_left Bop (triEq_symm (triComp_assoc T P.delta P.delta)))
          (triComp_assoc (triComp T P.delta) P.delta Bop)))
      (triComp_congr_right Sig hdB)
  have h0 : TriEq (triComp T (triComp (triAdd (triComp D P.delta)
      (triAdd (triComp P.delta D) (triComp P.delta P.delta))) Bop)) (triZero X X 2) := by
    refine triEq_trans (triComp_congr_right T (triComp_congr_left Bop (bpl_pert_expanded S P))) ?_
    refine triEq_trans (triComp_congr_right T (triComp_triZero_left 2 Bop)) ?_
    exact triComp_triZero_right 2 T
  have hsum_left : TriEq (triComp T (triComp (triAdd (triComp D P.delta)
      (triAdd (triComp P.delta D) (triComp P.delta P.delta))) Bop))
      (triAdd (triComp T (triComp (triComp D P.delta) Bop))
        (triAdd (triComp T (triComp (triComp P.delta D) Bop))
          (triComp T (triComp (triComp P.delta P.delta) Bop)))) := by
    refine triEq_trans (triComp_congr_right T (triComp_triAdd_left (triComp D P.delta)
      (triAdd (triComp P.delta D) (triComp P.delta P.delta)) Bop)) ?_
    refine triEq_trans (triComp_triAdd_right T _ _) ?_
    refine triAdd_congr_right _ ?_
    refine triEq_trans (triComp_congr_right T (triComp_triAdd_left (triComp P.delta D) (triComp P.delta P.delta) Bop)) ?_
    exact triComp_triAdd_right T _ _
  have hhom : TriEq (triAdd (triComp Sig Sig)
      (triAdd (triNeg (triComp Sig (triComp H (triComp D Sig))))
        (triNeg (triComp Sig (triComp D (triComp H Sig))))))
      (triComp Sig (triComp I (triComp Pr Sig))) := by
    let DH : TriMap X X 0 := triComp D H
    let HD : TriMap X X 0 := triComp H D
    let IP : TriMap X X 0 := triComp I Pr
    have hdh_hd : TriEq (triSub (triId X) (triAdd DH HD)) IP := by
      have hho := bpl_homotopy S
      intro j n hjn x
      have h := hho j n hjn x
      simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg] at h ⊢
      rw [h, grVec_neg_add, grVec_neg_neg, ← (X j).add_assoc, grVec_add_neg_cancel, (X j).zero_add]
    let DHS : TriMap X X 1 := triComp D (triComp H Sig)
    let HDS : TriMap X X 1 := triComp H (triComp D Sig)
    have hsub_inner : TriEq (triComp (triSub (triId X) (triAdd DH HD)) Sig)
        (triSub Sig (triAdd DHS HDS)) := by
      have ha : TriEq (triComp (triSub (triId X) (triAdd DH HD)) Sig)
          (triAdd (triComp (triId X) Sig) (triComp (triNeg (triAdd DH HD)) Sig)) :=
        triComp_triAdd_left (triId X) (triNeg (triAdd DH HD)) Sig
      have hb : TriEq (triComp (triNeg (triAdd DH HD)) Sig) (triNeg (triAdd DHS HDS)) := by
        refine triEq_trans (triComp_triNeg_left (triAdd DH HD) Sig) ?_
        refine triNeg_congr ?_
        refine triEq_trans (triComp_triAdd_left DH HD Sig) ?_
        exact triEq_trans (triAdd_congr_left _ (triComp_assoc D H Sig))
          (triAdd_congr_right _ (triComp_assoc H D Sig))
      exact triEq_trans ha (triEq_trans (triAdd_congr_left _ (triComp_triId_left Sig)) (triAdd_congr_right _ hb))
    let SDHS : TriMap X X 2 := triComp Sig DHS
    let SHDS : TriMap X X 2 := triComp Sig HDS
    have hsub_assoc : TriEq (triComp Sig (triComp (triSub (triId X) (triAdd DH HD)) Sig))
        (triAdd (triComp Sig Sig) (triAdd (triNeg SHDS) (triNeg SDHS))) := by
      refine triEq_trans (triComp_congr_right Sig hsub_inner) ?_
      refine triEq_trans (triComp_triAdd_right Sig Sig _) ?_
      refine triAdd_congr_right _ ?_
      refine triEq_trans (triComp_triNeg_right Sig (triAdd DHS HDS)) ?_
      refine triEq_trans (triNeg_congr (triComp_triAdd_right Sig DHS HDS)) ?_
      intro j n hjn x
      simp only [triNeg, triAdd, grLinNeg, grLinAdd]
      rw [grVec_neg_add, (X j).add_comm]
    refine triEq_trans (triEq_symm hsub_assoc) ?_
    refine triEq_trans (triComp_congr_right Sig (triComp_congr_left Sig hdh_hd)) ?_
    exact triComp_congr_right Sig (triComp_assoc I Pr Sig)
  have hcombine : TriEq (triAdd (triComp D Sig) (triAdd (triComp Sig D)
      (triComp Sig (triComp I (triComp Pr Sig))))) (triZero X X 2) := by
    intro j n hjn x
    have ha := h0 j n hjn x
    have hb := hsum_left j n hjn x
    have hc := h1 j n hjn x
    have hd := h2 j n hjn x
    have he := h3 j n hjn x
    have hf := hhom j n hjn x
    rw [hb] at ha
    simp only [triAdd, grLinAdd] at ha
    rw [hc, hd, he] at ha
    simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg] at ha hf ⊢
    rw [← ha, ← hf]
    exact grVec_rearr5 (X j) _ _ _ _ _
  exact hcombine

lemma bpl_MKS_sq {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplB S P) (bplB S P)) (triZero Y Y 2) := by
  let D := bplD S
  let I := bplI S
  let Pr := bplPr S
  let Sig := bplSigma S P
  have hfund := bpl_fundamental S P
  have hmul : TriEq (triComp Pr (triComp (triAdd (triComp D Sig)
      (triAdd (triComp Sig D) (triComp Sig (triComp I (triComp Pr Sig))))) I)) (triZero Y Y 2) :=
    triEq_trans (triComp_congr_right Pr (triComp_congr_left I hfund))
      (triEq_trans (triComp_congr_right Pr (triComp_triZero_left 2 I)) (triComp_triZero_right 2 Pr))
  have hPrD : TriEq (triComp Pr (triComp (triComp D Sig) I)) (triZero Y Y 2) :=
    triEq_trans (triComp_congr_right Pr (triComp_assoc D Sig I))
      (triEq_trans (triEq_symm (triComp_assoc Pr D (triComp Sig I)))
        (triEq_trans (triComp_congr_left (triComp Sig I) (bpl_Pr_D S)) (triComp_triZero_left 1 (triComp Sig I))))
  have hDI : TriEq (triComp Pr (triComp (triComp Sig D) I)) (triZero Y Y 2) :=
    triEq_trans (triComp_congr_right Pr (triComp_assoc Sig D I))
      (triEq_trans (triComp_congr_right Pr (triComp_congr_right Sig (bpl_D_I S)))
        (triEq_trans (triComp_congr_right Pr (triComp_triZero_right 1 Sig)) (triComp_triZero_right 2 Pr)))
  have hbb : TriEq (triComp (bplB S P) (bplB S P))
      (triComp Pr (triComp (triComp Sig (triComp I (triComp Pr Sig))) I)) := by
    have s1 := triComp_assoc Pr (triComp Sig I) (triComp Pr (triComp Sig I))
    have s2 := triComp_congr_right Pr (triComp_assoc Sig I (triComp Pr (triComp Sig I)))
    have s3 := triComp_congr_right Pr (triComp_congr_right Sig (triEq_symm (triComp_assoc I Pr (triComp Sig I))))
    have s4 := triComp_congr_right Pr (triComp_congr_right Sig (triEq_symm (triComp_assoc (triComp I Pr) Sig I)))
    have s5 := triComp_congr_right Pr (triComp_congr_right Sig (triComp_congr_left I (triComp_assoc I Pr Sig)))
    have s6 := triComp_congr_right Pr (triEq_symm (triComp_assoc Sig (triComp I (triComp Pr Sig)) I))
    exact triEq_trans s1 (triEq_trans s2 (triEq_trans s3 (triEq_trans s4 (triEq_trans s5 s6))))
  refine triEq_trans hbb ?_
  intro j n hjn y
  have hm := hmul j n hjn y
  have h1 : ((triComp Pr (triComp (triAdd (triComp D Sig)
      (triAdd (triComp Sig D) (triComp Sig (triComp I (triComp Pr Sig))))) I)).block j n hjn).fn y =
      (Y j).add ((triComp Pr (triComp (triComp D Sig) I)).block j n hjn |>.fn y)
        ((Y j).add ((triComp Pr (triComp (triComp Sig D) I)).block j n hjn |>.fn y)
          ((triComp Pr (triComp (triComp Sig (triComp I (triComp Pr Sig))) I)).block j n hjn |>.fn y)) := by
    let SigD_SigI : TriMap X X 2 := triAdd (triComp Sig D) (triComp Sig (triComp I (triComp Pr Sig)))
    let t1 : TriMap Y X 2 := triComp (triComp D Sig) I
    let t2 : TriMap Y X 2 := triComp SigD_SigI I
    have he1 := triComp_congr_right Pr (triComp_triAdd_left (triComp D Sig) SigD_SigI I) j n hjn y
    have he2 := triComp_triAdd_right Pr t1 t2 j n hjn y
    have he3 := triComp_congr_right Pr (triComp_triAdd_left (triComp Sig D)
      (triComp Sig (triComp I (triComp Pr Sig))) I) j n hjn y
    have he4 := triComp_triAdd_right Pr (triComp (triComp Sig D) I : TriMap Y X 2)
      (triComp (triComp Sig (triComp I (triComp Pr Sig))) I : TriMap Y X 2) j n hjn y
    have hs12 : ((triComp Pr (triComp (triAdd (triComp D Sig) SigD_SigI) I)).block j n hjn).fn y =
        (Y j).add (((triComp Pr t1).block j n hjn).fn y) (((triComp Pr t2).block j n hjn).fn y) :=
      he1.trans he2
    have hsplit : ((triComp Pr t2).block j n hjn).fn y =
        (Y j).add (((triComp Pr (triComp (triComp Sig D) I)).block j n hjn).fn y)
                  (((triComp Pr (triComp (triComp Sig (triComp I (triComp Pr Sig))) I)).block j n hjn).fn y) :=
      he3.trans he4
    exact hs12.trans (by rw [hsplit])
  have hz : ((triZero Y Y 2).block j n hjn).fn y = (Y j).zero := rfl
  rw [h1, hPrD j n hjn y, hDI j n hjn y, hz, (Y j).zero_add, (Y j).zero_add] at hm
  exact hm

def bplMKS {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) : BarAInf Y where
  b := bplB S P
  b_sq := bpl_MKS_sq S P

lemma bpl_F_comm {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplFMap S P) (bplB S P)) (triComp (perturbedAInf S P).b (bplFMap S P)) := by
  let D := bplD S
  let H := bplH S
  let I := bplI S
  let Pr := bplPr S
  let Sig := bplSigma S P
  let bKS := bplB S P
  have hDI : TriEq (triComp D I) (triZero Y X 1) := bpl_D_I S
  have hdB : TriEq (triComp P.delta (triSub (triId X) (triComp H Sig))) Sig := bpl_delta_Bop S P
  let SigIPrSigI : TriMap Y X 2 := triComp (triComp Sig (triComp I (triComp Pr Sig))) I
  let IbKS : TriMap Y X 1 := triComp I bKS
  have hF_B : TriEq (triComp (bplFMap S P) bKS)
      (triSub IbKS (triComp H SigIPrSigI)) := by
    refine triEq_trans (triComp_triAdd_left I (triNeg (triComp H (triComp Sig I))) bKS) ?_
    refine triAdd_congr_right _ ?_
    refine triEq_trans (triComp_triNeg_left (triComp H (triComp Sig I)) bKS) ?_
    refine triNeg_congr ?_
    have s1 := triComp_assoc H (triComp Sig I) (triComp Pr (triComp Sig I))
    have s2 := triComp_congr_right H (triComp_assoc Sig I (triComp Pr (triComp Sig I)))
    have s3 := triComp_congr_right H (triComp_congr_right Sig (triEq_symm (triComp_assoc I Pr (triComp Sig I))))
    have s4 := triComp_congr_right H (triComp_congr_right Sig (triEq_symm (triComp_assoc (triComp I Pr) Sig I)))
    have s5 := triComp_congr_right H (triComp_congr_right Sig (triComp_congr_left I (triComp_assoc I Pr Sig)))
    have s6 := triComp_congr_right H (triEq_symm (triComp_assoc Sig (triComp I (triComp Pr Sig)) I))
    exact triEq_trans s1 (triEq_trans s2 (triEq_trans s3 (triEq_trans s4 (triEq_trans s5 s6))))
  let DSI : TriMap Y X 2 := triComp (triComp D Sig) I
  let HDSI : TriMap Y X 1 := triComp H DSI
  have hDF : TriEq (triComp D (bplFMap S P))
      (triSub IbKS (triAdd (triComp Sig I) (triNeg HDSI))) := by
    have hDH : TriEq (triComp D (triComp H (triComp Sig I)))
        (triSub (triComp Sig I) (triAdd IbKS HDSI)) :=
      triEq_trans (triEq_symm (triComp_assoc D H (triComp Sig I)))
        (triEq_trans (triComp_congr_left (triComp Sig I) (tri_sub_eq_of_add (bpl_homotopy S)))
          (triEq_trans (triComp_triAdd_left (triSub (triId X) (triComp I Pr)) (triNeg (triComp H D)) (triComp Sig I))
            (triEq_trans (triAdd_congr_left _ (triEq_trans (triComp_triAdd_left (triId X) (triNeg (triComp I Pr)) (triComp Sig I))
              (triEq_trans (triAdd_congr_left _ (triComp_triId_left (triComp Sig I)))
                (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp I Pr) (triComp Sig I))
                  (triNeg_congr (triComp_assoc I Pr (triComp Sig I))))))))
              (triEq_trans (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp H D) (triComp Sig I))
                (triNeg_congr (triComp_assoc H D (triComp Sig I)))))
                (fun j n hjn x => by
                  simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
                  have hib : (IbKS.block j n hjn).fn x =
                      ((triComp I (triComp Pr (triComp Sig I))).block j n hjn).fn x := rfl
                  have hhd : (HDSI.block j n hjn).fn x =
                      ((triComp H (triComp D (triComp Sig I))).block j n hjn).fn x :=
                    triComp_congr_right H (triComp_assoc D Sig I) j n hjn x
                  rw [← hib, ← hhd, (X j).add_assoc, ← grVec_neg_add])))))
    refine triEq_trans (triComp_triAdd_right D I (triNeg (triComp H (triComp Sig I)))) ?_
    refine triEq_trans (triAdd_congr_left _ hDI) ?_
    refine triEq_trans (triZero_add _) ?_
    refine triEq_trans (triComp_triNeg_right D (triComp H (triComp Sig I))) ?_
    refine triEq_trans (triNeg_congr hDH) ?_
    intro j n hjn x
    simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
    rw [grVec_neg_add, grVec_neg_neg, grVec_neg_add, grVec_neg_neg]
    rw [(X j).add_comm ((X j).neg ((triComp Sig I).block j n hjn |>.fn x)), (X j).add_assoc]
    congr 1
    exact (X j).add_comm _ _
  have hdF : TriEq (triComp P.delta (bplFMap S P)) (triComp Sig I) :=
    triEq_trans (triComp_congr_right P.delta (triEq_symm (triEq_trans
        (triComp_triAdd_left (triId X) (triNeg (triComp H Sig)) I)
        (triEq_trans (triAdd_congr_left _ (triComp_triId_left I))
          (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp H Sig) I)
            (triNeg_congr (triComp_assoc H Sig I))))))))
      (triEq_trans (triEq_symm (triComp_assoc P.delta (triSub (triId X) (triComp H Sig)) I))
        (triComp_congr_left I hdB))
  have hLHS : TriEq (triComp (perturbedAInf S P).b (bplFMap S P))
      (triAdd (triComp D (bplFMap S P)) (triComp P.delta (bplFMap S P))) :=
    triComp_triAdd_left D P.delta (bplFMap S P)
  have hRHS : TriEq (triAdd (triComp D (bplFMap S P)) (triComp P.delta (bplFMap S P)))
      (triAdd IbKS HDSI) := by
    intro j n hjn x
    simp only [triAdd, grLinAdd]
    rw [hDF j n hjn x, hdF j n hjn x]
    simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
    rw [grVec_neg_add, grVec_neg_neg, (X j).add_comm ((X j).neg _)]
    exact grVec_add_add_neg_cancel (X j) _ _ _
  have hkill : TriEq (triAdd HDSI (triComp H SigIPrSigI)) (triZero Y X 1) := by
    have hfund := bpl_fundamental S P
    let SigD_SigI : TriMap X X 2 := triAdd (triComp Sig D) (triComp Sig (triComp I (triComp Pr Sig)))
    let SDI : TriMap Y X 2 := triComp (triComp Sig D) I
    have hHfund : TriEq (triComp H (triComp (triAdd (triComp D Sig) SigD_SigI) I)) (triZero Y X 1) :=
      triEq_trans (triComp_congr_right H (triComp_congr_left I hfund))
        (triEq_trans (triComp_congr_right H (triComp_triZero_left 2 I)) (triComp_triZero_right 2 H))
    have hSDI : TriEq (triComp H SDI) (triZero Y X 1) :=
      triEq_trans (triComp_congr_right H (triComp_assoc Sig D I))
        (triEq_trans (triComp_congr_right H (triComp_congr_right Sig hDI))
          (triEq_trans (triComp_congr_right H (triComp_triZero_right 1 Sig)) (triComp_triZero_right 2 H)))
    intro j n hjn x
    have hf := hHfund j n hjn x
    let t1 : TriMap Y X 2 := triComp (triComp D Sig) I
    let t2 : TriMap Y X 2 := triComp SigD_SigI I
    have he1 := triComp_congr_right H (triComp_triAdd_left (triComp D Sig) SigD_SigI I) j n hjn x
    have he2 := triComp_triAdd_right H t1 t2 j n hjn x
    have he3 := triComp_congr_right H (triComp_triAdd_left (triComp Sig D)
      (triComp Sig (triComp I (triComp Pr Sig))) I) j n hjn x
    have he4 := triComp_triAdd_right H SDI SigIPrSigI j n hjn x
    have hf' : ((triAdd (triComp H t1) (triComp H t2)).block j n hjn).fn x =
        ((triZero Y X 1).block j n hjn).fn x :=
      he2.symm.trans (he1.symm.trans hf)
    have hsplit : ((triComp H t2).block j n hjn).fn x =
        ((triAdd (triComp H SDI) (triComp H SigIPrSigI)).block j n hjn).fn x :=
      he3.trans he4
    have hz : ((triZero Y X 1).block j n hjn).fn x = (X j).zero := rfl
    simp only [triAdd, grLinAdd] at hf' ⊢
    rw [hsplit] at hf'
    simp only [triAdd, grLinAdd] at hf'
    rw [hSDI j n hjn x, hz, (X j).zero_add] at hf'
    exact hf'
  intro j n hjn x
  rw [hF_B j n hjn x, hLHS j n hjn x, hRHS j n hjn x]
  simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg]
  have hk := hkill j n hjn x
  simp only [triAdd, triZero, grLinAdd, grLinZero] at hk
  have hneg : (X j).neg ((triComp H SigIPrSigI).block j n hjn |>.fn x) =
      (HDSI.block j n hjn).fn x := by
    symm
    exact grVec_neg_unique (X j) hk
  rw [hneg]

lemma bpl_G_comm {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplGMap S P) (perturbedAInf S P).b) (triComp (bplB S P) (bplGMap S P)) := by
  let D := bplD S
  let H := bplH S
  let I := bplI S
  let Pr := bplPr S
  let Sig := bplSigma S P
  let bKS := bplB S P
  have hPrD : TriEq (triComp Pr D) (triZero X Y 1) := bpl_Pr_D S
  have hSigHd : TriEq (triSub P.delta (triComp Sig (triComp H P.delta))) Sig := bpl_Sigma_H_delta S P
  let SigIPrSigH : TriMap X X 1 := triComp (triComp Sig (triComp I (triComp Pr Sig))) H
  let bKSPr : TriMap X Y 1 := triComp bKS Pr
  have hBG : TriEq (triComp bKS (bplGMap S P))
      (triSub bKSPr (triComp Pr SigIPrSigH)) := by
    refine triEq_trans (triComp_triAdd_right bKS Pr (triNeg (triComp Pr (triComp Sig H)))) ?_
    refine triAdd_congr_right _ ?_
    refine triEq_trans (triComp_triNeg_right bKS (triComp Pr (triComp Sig H))) ?_
    refine triNeg_congr ?_
    have s1 := triComp_assoc Pr (triComp Sig I) (triComp Pr (triComp Sig H))
    have s2 := triComp_congr_right Pr (triComp_assoc Sig I (triComp Pr (triComp Sig H)))
    have s3 := triComp_congr_right Pr (triComp_congr_right Sig (triEq_symm (triComp_assoc I Pr (triComp Sig H))))
    have s4 := triComp_congr_right Pr (triComp_congr_right Sig (triEq_symm (triComp_assoc (triComp I Pr) Sig H)))
    have s5 := triComp_congr_right Pr (triComp_congr_right Sig (triComp_congr_left H (triComp_assoc I Pr Sig)))
    have s6 := triComp_congr_right Pr (triEq_symm (triComp_assoc Sig (triComp I (triComp Pr Sig)) H))
    exact triEq_trans s1 (triEq_trans s2 (triEq_trans s3 (triEq_trans s4 (triEq_trans s5 s6))))
  let SDH : TriMap X X 1 := triComp (triComp Sig D) H
  let PrSDH : TriMap X Y 1 := triComp Pr SDH
  have hGD : TriEq (triComp (bplGMap S P) D)
      (triSub bKSPr (triAdd (triComp Pr Sig) (triNeg PrSDH))) := by
    let IP : TriMap X X 0 := triComp I Pr
    let DH : TriMap X X 0 := triComp D H
    let HD : TriMap X X 0 := triComp H D
    let SigIP : TriMap X X 1 := triComp Sig IP
    let SigDH : TriMap X X 1 := triComp Sig DH
    have hHD_eq : TriEq HD (triSub (triSub (triId X) IP) DH) :=
      tri_sub_eq_of_add (triEq_trans (triAdd_comm HD DH) (bpl_homotopy S))
    have hSig_HD : TriEq (triComp Sig HD) (triSub (triSub (triComp Sig (triId X)) SigIP) SigDH) := by
      have sa := triComp_congr_right Sig hHD_eq
      have sb := triComp_triAdd_right Sig (triSub (triId X) IP) (triNeg DH)
      have sc := triComp_triAdd_right Sig (triId X) (triNeg IP)
      have sd := triComp_triNeg_right Sig IP
      have se := triComp_triNeg_right Sig DH
      exact triEq_trans sa (triEq_trans sb (triEq_trans (triAdd_congr_left _ (triEq_trans sc (triAdd_congr_right _ sd))) (triAdd_congr_right _ se)))
    have hHD : TriEq (triComp (triComp Pr (triComp Sig H)) D)
        (triSub (triComp Pr Sig) (triAdd bKSPr PrSDH)) := by
      have s1 : TriEq (triComp (triComp Pr (triComp Sig H)) D) (triComp Pr (triComp Sig HD)) :=
        triEq_trans (triComp_assoc Pr (triComp Sig H) D) (triComp_congr_right Pr (triComp_assoc Sig H D))
      have s2 := triComp_congr_right Pr hSig_HD
      have s3 := triComp_triAdd_right Pr (triSub (triComp Sig (triId X)) SigIP) (triNeg SigDH)
      have s4 := triComp_triAdd_right Pr (triComp Sig (triId X)) (triNeg SigIP)
      have s5 := triComp_triNeg_right Pr SigIP
      have s6 := triComp_triNeg_right Pr SigDH
      have s7 : TriEq (triComp Pr (triComp Sig (triId X))) (triComp Pr Sig) :=
        triComp_congr_right Pr (triComp_triId_right Sig)
      have s8 : TriEq (triComp Pr SigIP) bKSPr :=
        triEq_trans (triComp_congr_right Pr (triEq_symm (triComp_assoc Sig I Pr)))
          (triEq_symm (triComp_assoc Pr (triComp Sig I) Pr))
      have s9 : TriEq (triComp Pr SigDH) PrSDH :=
        triComp_congr_right Pr (triEq_symm (triComp_assoc Sig D H))
      intro j n hjn x
      have e1 := s1 j n hjn x
      have e2 := s2 j n hjn x
      have e3 := s3 j n hjn x
      have e4 := s4 j n hjn x
      have e5 := s5 j n hjn x
      have e6 := s6 j n hjn x
      have e7 := s7 j n hjn x
      have e8 := s8 j n hjn x
      have e9 := s9 j n hjn x
      rw [e1, e2]
      dsimp only [triSub] at e3 e4 ⊢
      rw [e3]
      simp only [triAdd, triNeg, grLinAdd, grLinNeg] at e4 e5 e6 ⊢
      rw [e4, e5, e6, e7, e8, e9]
      rw [(Y j).add_assoc, ← grVec_neg_add]
    refine triEq_trans (triComp_triAdd_left Pr (triNeg (triComp Pr (triComp Sig H))) D) ?_
    refine triEq_trans (triAdd_congr_left _ hPrD) ?_
    refine triEq_trans (triZero_add _) ?_
    refine triEq_trans (triComp_triNeg_left (triComp Pr (triComp Sig H)) D) ?_
    refine triEq_trans (triNeg_congr hHD) ?_
    intro j n hjn x
    simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
    rw [grVec_neg_add, grVec_neg_neg, grVec_neg_add, grVec_neg_neg]
    rw [(Y j).add_comm ((Y j).neg ((triComp Pr Sig).block j n hjn |>.fn x)), (Y j).add_assoc]
    congr 1
    exact (Y j).add_comm _ _
  have hGd : TriEq (triComp (bplGMap S P) P.delta) (triComp Pr Sig) :=
    triEq_trans (triComp_congr_left P.delta (triEq_symm (triEq_trans
        (triComp_triAdd_right Pr (triId X) (triNeg (triComp Sig H)))
        (triEq_trans (triAdd_congr_left _ (triComp_triId_right Pr))
          (triAdd_congr_right _ (triComp_triNeg_right Pr (triComp Sig H)))))))
      (triEq_trans (triComp_assoc Pr (triSub (triId X) (triComp Sig H)) P.delta)
        (triComp_congr_right Pr (triEq_trans (triComp_triAdd_left (triId X) (triNeg (triComp Sig H)) P.delta)
          (triEq_trans (triEq_trans (triAdd_congr_left _ (triComp_triId_left P.delta))
            (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp Sig H) P.delta)
              (triNeg_congr (triComp_assoc Sig H P.delta)))))
            hSigHd))))
  have hLHS : TriEq (triComp (bplGMap S P) (perturbedAInf S P).b)
      (triAdd (triComp (bplGMap S P) D) (triComp (bplGMap S P) P.delta)) :=
    triComp_triAdd_right (bplGMap S P) D P.delta
  have hsum : TriEq (triAdd (triComp (bplGMap S P) D) (triComp (bplGMap S P) P.delta))
      (triAdd bKSPr PrSDH) := by
    intro j n hjn x
    simp only [triAdd, grLinAdd]
    rw [hGD j n hjn x, hGd j n hjn x]
    simp only [triAdd, triSub, triNeg, grLinAdd, grLinNeg]
    rw [grVec_neg_add, grVec_neg_neg, (Y j).add_comm ((Y j).neg _)]
    exact grVec_add_add_neg_cancel (Y j) _ _ _
  have hkill : TriEq (triAdd PrSDH (triComp Pr SigIPrSigH)) (triZero X Y 1) := by
    have hfund := bpl_fundamental S P
    let SigD_SigI : TriMap X X 2 := triAdd (triComp Sig D) (triComp Sig (triComp I (triComp Pr Sig)))
    have hPrfund : TriEq (triComp Pr (triComp (triAdd (triComp D Sig) SigD_SigI) H)) (triZero X Y 1) :=
      triEq_trans (triComp_congr_right Pr (triComp_congr_left H hfund))
        (triEq_trans (triComp_congr_right Pr (triComp_triZero_left 2 H)) (triComp_triZero_right 1 Pr))
    have hDSH : TriEq (triComp Pr (triComp (triComp D Sig) H)) (triZero X Y 1) :=
      triEq_trans (triComp_congr_right Pr (triComp_assoc D Sig H))
        (triEq_trans (triEq_symm (triComp_assoc Pr D (triComp Sig H)))
          (triEq_trans (triComp_congr_left (triComp Sig H) hPrD) (triComp_triZero_left 1 (triComp Sig H))))
    intro j n hjn x
    have hf := hPrfund j n hjn x
    let t1 : TriMap X X 1 := triComp (triComp D Sig) H
    let t2 : TriMap X X 1 := triComp SigD_SigI H
    have he1 := triComp_congr_right Pr (triComp_triAdd_left (triComp D Sig) SigD_SigI H) j n hjn x
    have he2 := triComp_triAdd_right Pr t1 t2 j n hjn x
    have he3 := triComp_congr_right Pr (triComp_triAdd_left (triComp Sig D)
      (triComp Sig (triComp I (triComp Pr Sig))) H) j n hjn x
    have he4 := triComp_triAdd_right Pr SDH SigIPrSigH j n hjn x
    have hf' : ((triAdd (triComp Pr t1) (triComp Pr t2)).block j n hjn).fn x =
        ((triZero X Y 1).block j n hjn).fn x :=
      he2.symm.trans (he1.symm.trans hf)
    have hsplit : ((triComp Pr t2).block j n hjn).fn x =
        ((triAdd PrSDH (triComp Pr SigIPrSigH)).block j n hjn).fn x :=
      he3.trans he4
    have hz : ((triZero X Y 1).block j n hjn).fn x = (Y j).zero := rfl
    simp only [triAdd, grLinAdd] at hf' ⊢
    rw [hDSH j n hjn x, hz, (Y j).zero_add, hsplit] at hf'
    exact hf'
  intro j n hjn x
  rw [hLHS j n hjn x, hsum j n hjn x, hBG j n hjn x]
  simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg]
  have hk := hkill j n hjn x
  simp only [triAdd, triZero, grLinAdd, grLinZero] at hk
  have hneg : (Y j).neg ((triComp Pr (triComp (triComp Sig (triComp I (triComp Pr Sig))) H)).block j n hjn |>.fn x) =
      ((triComp Pr (triComp (triComp Sig D) H)).block j n hjn).fn x := by
    symm
    exact grVec_neg_unique (Y j) hk
  rw [hneg]

def bplFKS {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    BarAInfHom (bplMKS S P) (perturbedAInf S P) where
  map := bplFMap S P
  comm := bpl_F_comm S P

def bplGKS {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    BarAInfHom (perturbedAInf S P) (bplMKS S P) where
  map := bplGMap S P
  comm := bpl_G_comm S P

lemma bpl_G_F {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplGMap S P) (bplFMap S P)) (triId Y) := by
  let H := bplH S
  let I := bplI S
  let Pr := bplPr S
  let Sig := bplSigma S P
  have hPrI : TriEq (triComp Pr I) (triId Y) := bpl_Pr_I S
  have hPrH : TriEq (triComp Pr H) (triZero X Y (-1)) := bpl_Pr_H S
  have hHI : TriEq (triComp H I) (triZero Y X (-1)) := bpl_H_I S
  have h1 : TriEq (triComp Pr (bplFMap S P)) (triId Y) := by
    refine triEq_trans (triComp_triAdd_right Pr I (triNeg (triComp H (triComp Sig I)))) ?_
    refine triEq_trans (triAdd_congr_left _ hPrI) ?_
    refine triEq_trans (triAdd_congr_right _ (triEq_trans (triComp_triNeg_right Pr (triComp H (triComp Sig I)))
      (triNeg_congr (triEq_trans (triEq_symm (triComp_assoc Pr H (triComp Sig I)))
        (triEq_trans (triComp_congr_left (triComp Sig I) hPrH) (triComp_triZero_left (-1) (triComp Sig I))))))) ?_
    intro j n hjn y
    simp only [triAdd, triNeg, triZero, grLinAdd, grLinNeg, grLinZero]
    rw [grVec_neg_zero, (Y j).add_zero]
  have h2 : TriEq (triComp (triComp Pr (triComp Sig H)) (bplFMap S P)) (triZero Y Y 0) := by
    refine triEq_trans (triComp_assoc Pr (triComp Sig H) (bplFMap S P)) ?_
    refine triEq_trans (triComp_congr_right Pr (triComp_assoc Sig H (bplFMap S P))) ?_
    have hHF : TriEq (triComp H (bplFMap S P)) (triZero Y X (-1)) := by
      refine triEq_trans (triComp_triAdd_right H I (triNeg (triComp H (triComp Sig I)))) ?_
      refine triEq_trans (triAdd_congr_left _ hHI) ?_
      refine triEq_trans (triAdd_congr_right _ (triEq_trans (triComp_triNeg_right H (triComp H (triComp Sig I)))
        (triNeg_congr (triEq_trans (triEq_symm (triComp_assoc H H (triComp Sig I)))
          (triEq_trans (triComp_congr_left (triComp Sig I) (bpl_H_sq S)) (triComp_triZero_left (-2) (triComp Sig I))))))) ?_
      intro j n hjn y
      simp only [triAdd, triNeg, triZero, grLinAdd, grLinNeg, grLinZero]
      rw [grVec_neg_zero, (X j).add_zero]
    refine triEq_trans (triComp_congr_right Pr (triComp_congr_right Sig hHF)) ?_
    refine triEq_trans (triComp_congr_right Pr (triComp_triZero_right (-1) Sig)) ?_
    exact triComp_triZero_right 0 Pr
  refine triEq_trans (triComp_triAdd_left Pr (triNeg (triComp Pr (triComp Sig H))) (bplFMap S P)) ?_
  refine triEq_trans (triAdd_congr_left _ h1) ?_
  refine triEq_trans (triAdd_congr_right _ (triEq_trans (triComp_triNeg_left (triComp Pr (triComp Sig H)) (bplFMap S P))
    (triNeg_congr h2))) ?_
  intro j n hjn y
  simp only [triAdd, triNeg, triZero, grLinAdd, grLinNeg, grLinZero]
  rw [grVec_neg_zero, (Y j).add_zero]

lemma bpl_GKS_FKS {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    TriEq (triComp (bplGKS S P).map (bplFKS S P).map) (triId Y) := by
  dsimp only [bplGKS, bplFKS]
  exact bpl_G_F S P

lemma bpl_minimal {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) :
    IsMinimal (bplMKS S P) := by
  intro n y
  change ((triComp (bplPr S) (triComp (bplSigma S P) (bplI S))).block n n (Nat.le_refl n)).fn y = (Y n).zero
  dsimp only [bplPr, bplI]
  rw [triComp_triDiag_left S.p _ n n (Nat.le_refl n) y]
  rw [triComp_triDiag_right (bplSigma S P) S.i n n (Nat.le_refl n) y]
  rw [bplSigma_diag_zero S P n ((S.i n).fn y), (S.p n).map_zero]

lemma bpl_FKS_diag {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) (n : Nat)
    (y : (Y n).carrier) :
    ((bplFKS S P).map.block n n (Nat.le_refl n)).fn y = (S.i n).fn y := by
  change ((triSub (bplI S) (triComp (bplH S) (triComp (bplSigma S P) (bplI S)))).block n n (Nat.le_refl n)).fn y = (S.i n).fn y
  simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg]
  dsimp only [bplI, bplH]
  rw [triDiag_block_self S.i n (Nat.le_refl n) y]
  rw [triComp_triDiag_left S.h _ n n (Nat.le_refl n) y]
  rw [triComp_triDiag_right (bplSigma S P) S.i n n (Nat.le_refl n) y]
  rw [bplSigma_diag_zero S P n ((S.i n).fn y), (S.h n).map_zero, grVec_neg_zero, (X n).add_zero]

lemma bpl_GKS_diag {X Y : LenGrVec k} (S : BarSDR X Y) (P : StrictPert S) (n : Nat)
    (x : (X n).carrier) :
    ((bplGKS S P).map.block n n (Nat.le_refl n)).fn x = (S.p n).fn x := by
  change ((triSub (bplPr S) (triComp (bplPr S) (triComp (bplSigma S P) (bplH S)))).block n n (Nat.le_refl n)).fn x = (S.p n).fn x
  simp only [triSub, triAdd, triNeg, grLinAdd, grLinNeg]
  dsimp only [bplPr, bplH]
  rw [triDiag_block_self S.p n (Nat.le_refl n) x]
  rw [triComp_triDiag_left S.p _ n n (Nat.le_refl n) x]
  rw [triComp_triDiag_right (bplSigma S P) S.h n n (Nat.le_refl n) x]
  rw [bplSigma_diag_zero S P n ((S.h n).fn x), (S.p n).map_zero, grVec_neg_zero, (Y n).add_zero]

theorem part3_thm :
    ∀ (k : Type) [Field k] (X Y : LenGrVec k) (S : BarSDR X Y) (P : StrictPert S),
      ∃ (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ n y, (FKS.map.block n n (Nat.le_refl n)).fn y = (S.i n).fn y) ∧
        (∀ n x, (GKS.map.block n n (Nat.le_refl n)).fn x = (S.p n).fn x) ∧
        (∀ (MK : BarAInf Y) (FK : BarAInfHom MK (perturbedAInf S P)),
          (∀ n y, (S.p n).fn ((FK.map.block n n (Nat.le_refl n)).fn y) = y) →
          ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
            TriEq Phi.map (triComp GKS.map FK.map) ∧
            (∀ n y, (Phi.map.block n n (Nat.le_refl n)).fn y = y) ∧
            TriEq (triComp Phi.map Psi.map) (triId Y) ∧
            TriEq (triComp Psi.map Phi.map) (triId Y)) := by
  intro k _ X Y S P
  refine ⟨bplMKS S P, bplFKS S P, bplGKS S P, bpl_minimal S P, bpl_GKS_FKS S P,
    bpl_FKS_diag S P, bpl_GKS_diag S P, ?_⟩
  intro MK FK hFK
  have hdiag : ∀ n y, ((triComp (bplGKS S P).map FK.map).block n n (Nat.le_refl n)).fn y = y := by
    intro n y
    rw [triComp_diag_fn (bplGKS S P).map FK.map n y]
    rw [bpl_GKS_diag S P n ((FK.map.block n n (Nat.le_refl n)).fn y)]
    exact hFK n y
  let D : DiagInv (triComp (bplGKS S P).map FK.map) :=
    { inv := fun n => grLinId (Y n)
      left_inv := fun n y => hdiag n y
      right_inv := fun n y => hdiag n y }
  obtain ⟨Phi, Psi, hPhiEq, hPhiPsi, hPsiPhi⟩ :=
    part2_thm k X Y (perturbedAInf S P) MK (bplMKS S P) FK (bplGKS S P) D
  refine ⟨Phi, Psi, hPhiEq, ?_, hPhiPsi, hPsiPhi⟩
  intro n y
  rw [hPhiEq n n (Nat.le_refl n) y, hdiag n y]

end Part3BPL

section Part4Witness

def grVecUnit (k : Type) [Field k] : GrVec k where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  isHom := fun _ _ => True
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_zero_right := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  isHom_zero := fun _ => trivial
  isHom_add := fun _ _ _ _ _ => trivial
  isHom_neg := fun _ _ _ => trivial

def grVecDeg (k : Type) [Field k] (deg : Int) : GrVec k where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  isHom := fun n x => n = deg ∨ x = 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := fun c => mul_zero c
  smul_add := fun c x y => mul_add c x y
  isHom_zero := fun _ => Or.inr rfl
  isHom_add := fun n x y hx hy => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (add_zero 0)
  isHom_neg := fun n x hx => by
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr neg_zero

def grVecPair (k : Type) [Field k] : GrVec k where
  carrier := k × k
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun c p => (c * p.1, c * p.2)
  isHom := fun n p => (n = 0 ∧ p.2 = 0) ∨ (n = 1 ∧ p.1 = 0) ∨ (p.1 = 0 ∧ p.2 = 0)
  add_assoc := fun p q r => Prod.ext (add_assoc p.1 q.1 r.1) (add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (zero_add p.1) (zero_add p.2)
  add_zero := fun p => Prod.ext (add_zero p.1) (add_zero p.2)
  neg_add_cancel := fun p => Prod.ext (neg_add_cancel p.1) (neg_add_cancel p.2)
  add_comm := fun p q => Prod.ext (add_comm p.1 q.1) (add_comm p.2 q.2)
  smul_zero_right := fun c => Prod.ext (mul_zero c) (mul_zero c)
  smul_add := fun c p q => Prod.ext (mul_add c p.1 q.1) (mul_add c p.2 q.2)
  isHom_zero := fun _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  isHom_add := fun n p q hp hq => by
    rcases hp with ⟨rfl, hp2⟩ | ⟨rfl, hp1⟩ | ⟨hp1, hp2⟩ <;>
    rcases hq with ⟨hn, hq2⟩ | ⟨hn, hq1⟩ | ⟨hq1, hq2⟩
    · exact Or.inl ⟨rfl, by simp [hp2, hq2]⟩
    · omega
    · exact Or.inl ⟨rfl, by simp [hp2, hq2]⟩
    · omega
    · exact Or.inr (Or.inl ⟨rfl, by simp [hp1, hq1]⟩)
    · exact Or.inr (Or.inl ⟨rfl, by simp [hp1, hq1]⟩)
    · exact Or.inl ⟨hn, by simp [hp2, hq2]⟩
    · exact Or.inr (Or.inl ⟨hn, by simp [hp1, hq1]⟩)
    · exact Or.inr (Or.inr ⟨by simp [hp1, hq1], by simp [hp2, hq2]⟩)
  isHom_neg := fun n p hp => by
    rcases hp with ⟨rfl, hp2⟩ | ⟨rfl, hp1⟩ | ⟨hp1, hp2⟩
    · exact Or.inl ⟨rfl, by simp [hp2]⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp [hp1]⟩)
    · exact Or.inr (Or.inr ⟨by simp [hp1], by simp [hp2]⟩)

def witnessX (k : Type) [Field k] : LenGrVec k
  | 0 => grVecDeg k 1
  | 1 => grVecPair k
  | 2 => grVecDeg k 0
  | _ + 3 => grVecUnit k

def witnessY (k : Type) [Field k] : LenGrVec k
  | 0 => grVecDeg k 1
  | 1 => grVecUnit k
  | 2 => grVecDeg k 0
  | _ + 3 => grVecUnit k

def witnessDX1 (k : Type) [Field k] : GrLin (grVecPair k) (grVecPair k) 1 where
  fn := fun p => (0, p.1)
  map_zero := rfl
  map_add := fun p q => Prod.ext (add_zero 0).symm rfl
  map_smul := fun c p => Prod.ext (mul_zero c).symm rfl
  map_hom := fun n p hp => by
    rcases hp with ⟨rfl, _⟩ | ⟨_, hp1⟩ | ⟨hp1, _⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, hp1⟩)
    · exact Or.inr (Or.inr ⟨rfl, hp1⟩)

def witnessH1 (k : Type) [Field k] : GrLin (grVecPair k) (grVecPair k) (-1) where
  fn := fun p => (p.2, 0)
  map_zero := rfl
  map_add := fun p q => Prod.ext rfl (add_zero 0).symm
  map_smul := fun c p => Prod.ext rfl (mul_zero c).symm
  map_hom := fun n p hp => by
    rcases hp with ⟨_, hp2⟩ | ⟨rfl, _⟩ | ⟨_, hp2⟩
    · exact Or.inr (Or.inr ⟨hp2, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hp2, rfl⟩)

def witnessS (k : Type) [Field k] : BarSDR (witnessX k) (witnessY k) where
  dX := fun n => match n with
    | 1 => witnessDX1 k
    | 0 => grLinZero (grVecDeg k 1) (grVecDeg k 1) 1
    | 2 => grLinZero (grVecDeg k 0) (grVecDeg k 0) 1
    | m + 3 => grLinZero (grVecUnit k) (grVecUnit k) 1
  i := fun n => match n with
    | 0 => grLinId (grVecDeg k 1)
    | 1 => grLinZero (grVecUnit k) (grVecPair k) 0
    | 2 => grLinId (grVecDeg k 0)
    | m + 3 => grLinId (grVecUnit k)
  p := fun n => match n with
    | 0 => grLinId (grVecDeg k 1)
    | 1 => grLinZero (grVecPair k) (grVecUnit k) 0
    | 2 => grLinId (grVecDeg k 0)
    | m + 3 => grLinId (grVecUnit k)
  h := fun n => match n with
    | 1 => witnessH1 k
    | 0 => grLinZero (grVecDeg k 1) (grVecDeg k 1) (-1)
    | 2 => grLinZero (grVecDeg k 0) (grVecDeg k 0) (-1)
    | m + 3 => grLinZero (grVecUnit k) (grVecUnit k) (-1)
  dX_sq := fun n x => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  dX_i := fun n y => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  p_dX := fun n x => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  p_i := fun n y => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  homotopy := fun n x => by
    cases n with
    | zero => exact ((witnessX k 0).zero_add _).trans (grVec_add_neg_cancel (witnessX k 0) x).symm
    | succ n => cases n with
      | zero =>
        exact Prod.ext
          (by simp [witnessX, witnessY, grVecPair, witnessDX1, witnessH1, grLinZero])
          (by simp [witnessX, witnessY, grVecPair, witnessDX1, witnessH1, grLinZero])
      | succ n => cases n with
        | zero => exact ((witnessX k 2).zero_add _).trans (grVec_add_neg_cancel (witnessX k 2) x).symm
        | succ n => rfl
  h_sq := fun n x => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  h_i := fun n y => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  p_h := fun n x => by
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl

def witnessDelta01 (k : Type) [Field k] : GrLin (grVecPair k) (grVecDeg k 1) 1 where
  fn := fun p => p.1
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_hom := fun n p hp => by
    rcases hp with ⟨rfl, _⟩ | ⟨_, hp1⟩ | ⟨hp1, _⟩
    · exact Or.inl rfl
    · exact Or.inr hp1
    · exact Or.inr hp1

def witnessDelta12 (k : Type) [Field k] : GrLin (grVecDeg k 0) (grVecPair k) 1 where
  fn := fun c => (0, c)
  map_zero := rfl
  map_add := fun x y => Prod.ext (add_zero 0).symm rfl
  map_smul := fun c x => Prod.ext (mul_zero c).symm rfl
  map_hom := fun n c hc => by
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

def witnessDeltaBlock (k : Type) [Field k] : (j n : Nat) →
    GrLin (witnessX k n) (witnessX k j) 1
  | 0, 1 => witnessDelta01 k
  | 1, 2 => witnessDelta12 k
  | j, n => grLinZero (witnessX k n) (witnessX k j) 1

def witnessDelta (k : Type) [Field k] : TriMap (witnessX k) (witnessX k) 1 where
  block := fun j n _ => witnessDeltaBlock k j n

lemma witnessDelta_dX {k : Type} [Field k] :
    TriEq (triComp (bplD (witnessS k)) (witnessDelta k)) (triZero (witnessX k) (witnessX k) 2) := by
  intro j n hjn x
  dsimp only [bplD]
  rw [triComp_triDiag_left _ (witnessDelta k) j n hjn x]
  cases j with
  | zero => rfl
  | succ j => cases j with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => rfl

lemma witness_dX_Delta {k : Type} [Field k] :
    TriEq (triComp (witnessDelta k) (bplD (witnessS k))) (triZero (witnessX k) (witnessX k) 2) := by
  intro j n hjn x
  dsimp only [bplD]
  rw [triComp_triDiag_right (witnessDelta k) _ j n hjn x]
  cases j with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => rfl
  | succ j => cases j with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => rfl

lemma witnessDeltaBlock_comp {k : Type} [Field k] (a b c : Nat) (x : (witnessX k c).carrier) :
    (witnessDeltaBlock k a b).fn ((witnessDeltaBlock k b c).fn x) = (witnessX k a).zero := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => cases b with
      | zero =>
        cases c with
        | zero => rfl
        | succ c => cases c with
          | zero => rfl
          | succ c => cases c with
            | zero => rfl
            | succ c => rfl
      | succ b => cases b with
        | zero => rfl
        | succ b => rfl
  | succ a => cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => cases b with
        | zero => rfl
        | succ b => cases b with
          | zero => rfl
          | succ b => rfl
    | succ a => cases a with
      | zero => rfl
      | succ a => rfl

lemma witness_Delta_sq {k : Type} [Field k] :
    TriEq (triComp (witnessDelta k) (witnessDelta k)) (triZero (witnessX k) (witnessX k) 2) := by
  intro j n hjn x
  simp only [triComp, triZero, grLinZero]
  refine grLinSum_fn_zero (n - j + 1) _ x (fun m _ => ?_)
  by_cases hm : j + m ≤ n
  · simp only [dif_pos hm, grLinComp, witnessDelta]
    exact witnessDeltaBlock_comp j (j + m) n x
  · simp [dif_neg hm]

def witnessP (k : Type) [Field k] : StrictPert (witnessS k) where
  delta := witnessDelta k
  strict_diag := fun n x => by
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => rfl
  pert_sq := by
    let D := bplD (witnessS k)
    let del := witnessDelta k
    have hexp : TriEq (triComp (triAdd D del) (triAdd D del))
        (triAdd (triAdd (triComp D D) (triComp D del))
          (triAdd (triComp del D) (triComp del del))) := by
      refine triEq_trans (triComp_triAdd_left D del (triAdd D del)) ?_
      exact triEq_trans (triAdd_congr_left _ (triComp_triAdd_right D D del))
        (triAdd_congr_right _ (triComp_triAdd_right del D del))
    refine triEq_trans hexp ?_
    intro j n hjn x
    simp only [triAdd, grLinAdd]
    rw [bpl_D_sq (witnessS k) j n hjn x, witnessDelta_dX j n hjn x,
        witness_dX_Delta j n hjn x, witness_Delta_sq j n hjn x]
    have hz : ((triZero (witnessX k) (witnessX k) 2).block j n hjn).fn x = (witnessX k j).zero := rfl
    rw [hz, (witnessX k j).zero_add, (witnessX k j).zero_add]

lemma triComp_01_fn {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) (x : (X 1).carrier) :
    ((triComp G F).block 0 1 (by decide)).fn x =
      (Z 0).add ((G.block 0 0 (by decide)).fn ((F.block 0 1 (by decide)).fn x))
                ((G.block 0 1 (by decide)).fn ((F.block 1 1 (by decide)).fn x)) := by
  simp only [triComp, grLinSum, grLinAdd, grLinZero, grLinComp,
             dif_pos (by decide : 0 + 0 ≤ 1), dif_pos (by decide : 0 + 1 ≤ 1), (Z 0).zero_add]

lemma triComp_02_fn {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) (x : (X 2).carrier) :
    ((triComp G F).block 0 2 (by decide)).fn x =
      (Z 0).add ((Z 0).add ((G.block 0 0 (by decide)).fn ((F.block 0 2 (by decide)).fn x))
                           ((G.block 0 1 (by decide)).fn ((F.block 1 2 (by decide)).fn x)))
                ((G.block 0 2 (by decide)).fn ((F.block 2 2 (by decide)).fn x)) := by
  simp only [triComp, grLinSum, grLinAdd, grLinZero, grLinComp,
             dif_pos (by decide : 0 + 0 ≤ 2), dif_pos (by decide : 0 + 1 ≤ 2),
             dif_pos (by decide : 0 + 2 ≤ 2), (Z 0).zero_add]

theorem part4_thm :
    ∀ (k : Type) [Field k],
      ∃ (X Y : LenGrVec k) (S : BarSDR X Y) (P : StrictPert S)
        (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ x, (MKS.b.block 0 1 (by decide)).fn x = (Y 0).zero) ∧
        (∃ x : (Y 2).carrier, (MKS.b.block 0 2 (by decide)).fn x ≠ (Y 0).zero) := by
  intro k _
  let S := witnessS k
  let P := witnessP k
  refine ⟨witnessX k, witnessY k, S, P, bplMKS S P, bplFKS S P, bplGKS S P,
    bpl_minimal S P, bpl_GKS_FKS S P, ?_, ?_⟩
  · intro x
    change ((triComp (bplPr S) (triComp (bplSigma S P) (bplI S))).block 0 1 (by decide)).fn x = (witnessY k 0).zero
    dsimp only [bplPr, bplI]
    rw [triComp_triDiag_left S.p _ 0 1 (by decide) x]
    rw [triComp_triDiag_right (bplSigma S P) S.i 0 1 (by decide) x]
    have hi1 : (S.i 1).fn x = (witnessX k 1).zero := rfl
    rw [hi1, ((bplSigma S P).block 0 1 (by decide)).map_zero, (S.p 0).map_zero]
  · refine ⟨((1 : k) : (witnessY k 2).carrier), ?_⟩
    change ((triComp (bplPr S) (triComp (bplSigma S P) (bplI S))).block 0 2 (by decide)).fn ((1 : k) : (witnessY k 2).carrier) ≠ (witnessY k 0).zero
    dsimp only [bplPr, bplI]
    rw [triComp_triDiag_left S.p (triComp (bplSigma S P) (triDiag S.i)) 0 2 (by decide) ((1 : k) : (witnessY k 2).carrier)]
    rw [triComp_triDiag_right (bplSigma S P) S.i 0 2 (by decide) ((1 : k) : (witnessY k 2).carrier)]
    have hi2 : (S.i 2).fn ((1 : k) : (witnessY k 2).carrier) = ((1 : k) : (witnessX k 2).carrier) := rfl
    have hp0 : ∀ z : (witnessX k 0).carrier, (S.p 0).fn z = z := fun _ => rfl
    rw [hi2, hp0]
    have hT01 : ((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k)) = (-1 : k) := by
      have hAT := triInv_right_inv (bplAopInv S P) (bplAopInvDiag S P) 0 1 (by decide) ((0 : k), (1 : k))
      change ((triComp (bplAopInv S P) (bplT S P)).block 0 1 (by decide)).fn ((0 : k), (1 : k)) =
          ((triId (witnessX k)).block 0 1 (by decide)).fn ((0 : k), (1 : k)) at hAT
      rw [triComp_01_fn (bplAopInv S P) (bplT S P) ((0 : k), (1 : k))] at hAT
      have hid01 : ((triId (witnessX k)).block 0 1 (by decide)).fn ((0 : k), (1 : k)) = (0 : k) := by
        simp [triId, grLinZero]; rfl
      have h00 : ((bplAopInv S P).block 0 0 (by decide)).fn (((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k))) =
          ((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k)) := by
        dsimp only [bplAopInv, triAdd, grLinAdd]
        have hid00 : ((triId (witnessX k)).block 0 0 (by decide)).fn (((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k))) =
            ((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k)) := by
          simp [triId, grLinId]
        have hdh00 : ((triComp P.delta (bplH S)).block 0 0 (by decide)).fn (((bplT S P).block 0 1 (by decide)).fn ((0 : k), (1 : k))) =
            (witnessX k 0).zero := by
          dsimp only [bplH]
          rw [triComp_triDiag_right P.delta S.h 0 0 (by decide)]
          exact P.strict_diag 0 _
        rw [hid00, hdh00, (witnessX k 0).add_zero]
      have h01 : ((bplAopInv S P).block 0 1 (by decide)).fn (((bplT S P).block 1 1 (by decide)).fn ((0 : k), (1 : k))) = (1 : k) := by
        let p01 : (witnessX k 1).carrier := ((0 : k), (1 : k))
        have hT11 : ((bplT S P).block 1 1 (by decide)).fn p01 = p01 := by
          dsimp only [bplT]
          exact triInv_diag (bplAopInv S P) (bplAopInvDiag S P) 1 (by decide) p01
        change ((bplAopInv S P).block 0 1 (by decide)).fn (((bplT S P).block 1 1 (by decide)).fn p01) = (1 : k)
        rw [hT11]
        dsimp only [bplAopInv, triAdd, grLinAdd]
        have hid_01 : ((triId (witnessX k)).block 0 1 (by decide)).fn ((0 : k), (1 : k)) = (0 : k) := by
          simp [triId, grLinZero]; rfl
        have hdh : ((triComp P.delta (bplH S)).block 0 1 (by decide)).fn ((0 : k), (1 : k)) = (1 : k) := by
          dsimp only [bplH]
          rw [triComp_triDiag_right P.delta S.h 0 1 (by decide) ((0 : k), (1 : k))]
          rfl
        rw [hid_01, hdh]
        exact zero_add (1 : k)
      rw [h00, h01, hid01] at hAT
      exact grVec_neg_unique (grVecDeg k 1) hAT
    have hSig02 : ((bplSigma S P).block 0 2 (by decide)).fn ((1 : k) : (witnessX k 2).carrier) = (-1 : k) := by
      dsimp only [bplSigma]
      rw [triComp_02_fn (bplT S P) P.delta ((1 : k) : (witnessX k 2).carrier)]
      have hd02 : (P.delta.block 0 2 (by decide)).fn ((1 : k) : (witnessX k 2).carrier) = (witnessX k 0).zero := rfl
      have hd12 : (P.delta.block 1 2 (by decide)).fn ((1 : k) : (witnessX k 2).carrier) = ((0 : k), (1 : k)) := rfl
      have hd22 : (P.delta.block 2 2 (by decide)).fn ((1 : k) : (witnessX k 2).carrier) = (witnessX k 2).zero := rfl
      rw [hd02, hd12, hd22]
      rw [((bplT S P).block 0 0 (by decide)).map_zero, ((bplT S P).block 0 2 (by decide)).map_zero, hT01]
      dsimp only [witnessX, grVecDeg]
      change (0 : k) + -1 + 0 = -1
      rw [zero_add, add_zero]
    rw [hSig02]
    intro hneg
    have h10 : (1 : k) = 0 := by
      have hz0 : (witnessY k 0).zero = (0 : k) := rfl
      rw [hz0] at hneg
      calc (1 : k) = 0 + 1 := (zero_add (1 : k)).symm
        _ = -1 + 1 := by rw [hneg]
        _ = 0 := neg_add_cancel (1 : k)
    obtain ⟨a, b, hab⟩ := exists_pair_ne k
    apply hab
    calc a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h10]
      _ = 0 := mul_zero a
      _ = b * 0 := (mul_zero b).symm
      _ = b * 1 := by rw [h10]
      _ = b := mul_one b

end Part4Witness

end OMA.P_mo_130848

theorem OMA.solution : type_of% @OMA.S_mo_130848.main :=
  ⟨OMA.P_mo_130848.part1_thm, OMA.P_mo_130848.part2_thm,
   OMA.P_mo_130848.part3_thm, OMA.P_mo_130848.part4_thm⟩
