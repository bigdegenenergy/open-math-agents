import OMAStatements.S_mo_242174

open OMA.S_mo_242174
open CategoryTheory

namespace OMA.P_mo_242174

theorem tensor_objects_assoc (X Y Z : Obj) :
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z) := by
  exact congrArg Obj.mk (Nat.add_assoc ..)

theorem concatMask_assoc (a b : ℕ) (f g h : ℕ → Bool) :
    concatMask (a + b) (concatMask a f g) h =
      concatMask a f (concatMask b g h) := by
  funext i
  unfold concatMask
  by_cases ha : i < a
  · simp [ha, show i < a + b by omega]
  · by_cases hab : i < a + b
    · simp [ha, hab, show i - a < b by omega]
    · simp [ha, hab, show ¬ i - a < b by omega, show i - (a + b) = i - a - b by omega]

theorem tensor_masks_assoc {X Y Z X' Y' Z' : Obj}
    (f : SignHom X X') (g : SignHom Y Y') (h : SignHom Z Z') :
    (tensorHom (tensorHom f g) h).mask = (tensorHom f (tensorHom g h)).mask :=
  concatMask_assoc X.length Y.length f.mask g.mask h.mask

theorem tensor_act (X Y : Obj) (f : SignHom X X) (g : SignHom Y Y)
    (x : Tuple X) (y : Tuple Y) :
    act (X := tensorObj X Y) (tensorHom f g).mask (Fin.append x y) =
      Fin.append (act f.mask x) (act g.mask y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [act, tensorHom, concatMask, j.isLt]
  · simp [act, tensorHom, concatMask]

def edgeSigns : Fin 5 → Signs :=
  ![(true, false, true, false), (true, false, false, true), (false, true, false, true),
    (true, true, false, true), (true, false, true, true)]

theorem edge_block (A B C D : Obj) (e : Fin 5) (i : ℕ) :
    edgeMask A B C D e i = blockMask A B C D (edgeSigns e) i := by
  fin_cases e <;>
    simp [edgeMask, edgeSigns, blockMask, assocIso, assocMask, signIso, tensorHom, tensorObj,
      concatMask, identity] <;>
    rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem pentagon (A B C D : Obj) : MonoidalCategory.Pentagon A B C D := by
  apply SignHom.ext_mask
  funext i
  change Bool.xor (edgeMask A B C D 0 i)
      (Bool.xor (edgeMask A B C D 1 i) (edgeMask A B C D 2 i)) =
    Bool.xor (edgeMask A B C D 3 i) (edgeMask A B C D 4 i)
  simp only [edge_block, blockMask]
  split_ifs <;> rfl

theorem triangle_mask (a b i : ℕ) :
    Bool.xor (assocMask a 0 b i)
        (concatMask a (fun _ => false) (fun j => decide (j < b)) i) =
      concatMask a (fun j => decide (j < a)) (fun _ => false) i := by
  unfold assocMask concatMask
  simp only [Nat.add_zero]
  by_cases ha : i < a
  · simp [ha]
  · by_cases hab : i < a + b
    · simp [ha, hab, show a ≤ i by omega, show i - a < b by omega]
    · simp [ha, hab, show ¬ i - a < b by omega]

def monoidal : MonoidalCategory Obj where
  toMonoidalCategoryStruct := signTensor
  tensorHom_def := by
    intro X Y U V f g
    apply SignHom.ext_mask
    funext i
    change concatMask X.length f.mask g.mask i =
      Bool.xor (concatMask X.length f.mask (fun _ => false) i)
        (concatMask Y.length (fun _ => false) g.mask i)
    rw [← f.sameLength]
    by_cases hi : i < X.length <;> simp [concatMask, hi]
  id_tensorHom_id := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  tensorHom_comp_tensorHom := by
    intro X Y Z U V W f g f' g'
    apply SignHom.ext_mask
    funext i
    change Bool.xor (concatMask X.length f.mask g.mask i)
        (concatMask Y.length f'.mask g'.mask i) =
      concatMask X.length (fun j => Bool.xor (f.mask j) (f'.mask j))
        (fun j => Bool.xor (g.mask j) (g'.mask j)) i
    rw [← f.sameLength]
    by_cases hi : i < X.length <;> simp [concatMask, hi]
  whiskerLeft_id := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  id_whiskerRight := by
    intro X Y
    apply SignHom.ext_mask
    funext i
    change concatMask X.length (fun _ => false) (fun _ => false) i = false
    simp [concatMask]
  associator_naturality := by
    intro X Y Z X' Y' Z' f g h
    apply SignHom.ext_mask
    funext i
    change Bool.xor ((tensorHom (tensorHom f g) h).mask i)
        (assocMask X'.length Y'.length Z'.length i) =
      Bool.xor (assocMask X.length Y.length Z.length i)
        ((tensorHom f (tensorHom g h)).mask i)
    rw [tensor_masks_assoc f g h, ← f.sameLength, ← g.sameLength, ← h.sameLength]
    exact Bool.xor_comm _ _
  leftUnitor_naturality := by
    intro X Y f
    apply SignHom.ext_mask
    funext i
    change Bool.xor (concatMask 0 (fun _ => false) f.mask i) (decide (i < Y.length)) =
      Bool.xor (decide (i < X.length)) (f.mask i)
    rw [← f.sameLength]
    simpa [concatMask] using (Bool.xor_comm (f.mask i) (decide (i < X.length)))
  rightUnitor_naturality := by
    intro X Y f
    apply SignHom.ext_mask
    funext i
    change Bool.xor (concatMask X.length f.mask (fun _ => false) i) (decide (i < Y.length)) =
      Bool.xor (decide (i < X.length)) (f.mask i)
    rw [← f.sameLength]
    by_cases hi : i < X.length
    · simpa [concatMask, hi] using (Bool.xor_comm (f.mask i) true)
    · simp [concatMask, hi, f.outside i (Nat.le_of_not_gt hi)]
  pentagon := pentagon
  triangle := by
    intro X Y
    exact SignHom.ext_mask (funext (triangle_mask X.length Y.length))

theorem block_xor (A B C D : Obj) (s t : Signs) (i : ℕ) :
    blockMask A B C D (xorSigns s t) i =
      Bool.xor (blockMask A B C D s i) (blockMask A B C D t i) := by
  unfold blockMask
  split_ifs <;> rfl

theorem sign_mul (A B C D : Obj) (s t : Signs) :
    signFamily (xorSigns s t) A B C D = signFamily s A B C D * signFamily t A B C D := by
  apply Equiv.ext
  intro x
  funext i
  change (if blockMask A B C D (xorSigns s t) i then -x i else x i) =
    act (blockMask A B C D s) (act (blockMask A B C D t) x) i
  rw [block_xor]
  cases hs : blockMask A B C D s i <;> cases ht : blockMask A B C D t i <;>
    simp [act, hs, ht]

def wordSigns : List (Fin 5) → Signs
  | [] => (false, false, false, false)
  | e :: es => xorSigns (edgeSigns e) (wordSigns es)

theorem word_block (A B C D : Obj) (w : List (Fin 5)) :
    wordMask A B C D w = blockMask A B C D (wordSigns w) := by
  induction w with
  | nil =>
    funext i
    simp [wordMask, wordSigns, blockMask]
  | cons e w ih =>
    funext i
    simp only [wordMask, wordSigns, ih, block_xor, edge_block]

def select (b : Bool) (e : Fin 5) : List (Fin 5) :=
  if b then [e] else []

def wordFor (s : Signs) : List (Fin 5) :=
  let a := s.1
  let b := s.2.1
  let c := s.2.2.1
  let d := s.2.2.2
  let j := Bool.xor (Bool.xor a b) (Bool.xor c d)
  select c 0 ++ select (Bool.xor (Bool.xor a c) j) 1 ++
    select (Bool.xor b j) 2 ++ select j 3

theorem wordFor_correct (s : Signs) : wordSigns (wordFor s) = s := by
  rcases s with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem generated_eq : generated = Set.range signFamily := by
  ext f
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨wordSigns w, ?_⟩
    funext A B C D
    change signFamily (wordSigns w) A B C D = permOfMask _ (wordMask A B C D w)
    rw [word_block, signFamily]
  · rintro ⟨s, rfl⟩
    refine ⟨wordFor s, ?_⟩
    funext A B C D
    change permOfMask _ (wordMask A B C D (wordFor s)) = signFamily s A B C D
    rw [word_block, wordFor_correct, signFamily]

theorem sign_injective (A B C D : Obj)
    (ha : 0 < A.length) (hb : 0 < B.length) (hc : 0 < C.length) (hd : 0 < D.length) :
    Function.Injective (fun s => signFamily s A B C D) := by
  intro s t he
  have sample (i : Fin (Flat A B C D).length) :
      blockMask A B C D s i = blockMask A B C D t i := by
    have h := congrArg (fun f : Equiv.Perm (Tuple (Flat A B C D)) => f (fun _ => (1 : ℤ)) i) he
    change (if blockMask A B C D s i then (-1 : ℤ) else 1) =
      (if blockMask A B C D t i then -1 else 1) at h
    cases hs : blockMask A B C D s i <;> cases ht : blockMask A B C D t i <;>
      first | rfl | (norm_num [hs, ht] at h)
  have h₀ := sample ⟨0, by change 0 < _ + _ + _ + _; omega⟩
  have h₁ := sample ⟨A.length, by change A.length < _ + _ + _ + _; omega⟩
  have h₂ := sample ⟨A.length + B.length, by change _ + _ < _ + _ + _ + _; omega⟩
  have h₃ := sample ⟨A.length + B.length + C.length, by change _ + _ + _ < _ + _ + _ + _; omega⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [blockMask, ha] using h₀
  · simpa [blockMask, show A.length < A.length + B.length by omega] using h₁
  · simpa [blockMask, show ¬ A.length + B.length < A.length by omega,
      show A.length + B.length < A.length + B.length + C.length by omega] using h₂
  · simpa [blockMask, show ¬ A.length + B.length + C.length < A.length by omega,
      show ¬ A.length + B.length + C.length < A.length + B.length by omega,
      show A.length + B.length + C.length < A.length + B.length + C.length + D.length
        by omega] using h₃

theorem generated_card : generated.ncard = 16 := by
  have injective : Function.Injective signFamily := by
    intro s t he
    exact sign_injective ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ (by decide) (by decide) (by decide) (by decide)
      (congrFun (congrFun (congrFun (congrFun he ⟨1⟩) ⟨1⟩) ⟨1⟩) ⟨1⟩)
  rw [generated_eq, Set.ncard_range_of_injective injective, Nat.card_eq_fintype_card]
  decide

end OMA.P_mo_242174

open OMA.P_mo_242174 in
theorem OMA.solution : type_of% @OMA.S_mo_242174.main :=
  ⟨⟨monoidal, rfl⟩, tensor_objects_assoc, tensor_masks_assoc, tensor_act, pentagon,
    generated_eq, sign_mul, sign_injective, generated_card⟩
