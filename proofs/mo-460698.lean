import OMAStatements.S_mo_460698

open OMA.S_mo_460698

namespace OMA.P_mo_460698

inductive M where
  | z
  | o
  | a
  deriving DecidableEq

def M.mul : M → M → M
  | .o, y => y
  | .z, _ => .z
  | .a, .o => .a
  | .a, _ => .z

@[simp] theorem z_mul (x : M) : M.z.mul x = .z := rfl
@[simp] theorem o_mul (x : M) : M.o.mul x = x := rfl
@[simp] theorem mul_z (x : M) : x.mul .z = .z := by cases x <;> rfl
@[simp] theorem mul_o (x : M) : x.mul .o = x := by cases x <;> rfl

theorem Mmul_assoc (x y w : M) : (x.mul y).mul w = x.mul (y.mul w) := by
  cases x <;> cases y <;> cases w <;> rfl

theorem Mswap (a b c d : M) : (a.mul b).mul (c.mul d) = (a.mul c).mul (b.mul d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

abbrev H (X Y : Bool) : Type := {m : M // (X = false ∨ Y = false) → m = M.z}

def idv : Bool → M
  | true => .o
  | false => .z

theorem idl' (Y : Bool) (m : M) (h : Y = false → m = .z) : (idv Y).mul m = m := by
  cases Y <;> simp_all [idv]

theorem idr' (X : Bool) (m : M) (h : X = false → m = .z) : m.mul (idv X) = m := by
  cases X <;> simp_all [idv]

def idH (X : Bool) : H X X := ⟨idv X, by cases X <;> simp [idv]⟩

def cp {X Y Z : Bool} (g : H Y Z) (f : H X Y) : H X Z :=
  ⟨g.1.mul f.1, by
    rintro (h | h)
    · rw [f.2 (Or.inl h), mul_z]
    · rw [g.2 (Or.inr h)]; rfl⟩

def tm {X₁ Y₁ X₂ Y₂ : Bool} (f : H X₁ Y₁) (g : H X₂ Y₂) : H (X₁ && X₂) (Y₁ && Y₂) :=
  ⟨f.1.mul g.1, by
    intro h
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    cases X₁ <;> cases X₂ <;> cases Y₁ <;> cases Y₂ <;> simp_all⟩

def lU (X : Bool) : H (true && X) X := idH X

def rU (X : Bool) : H (X && true) X := ⟨idv X, by cases X <;> simp [idv]⟩

def rUi (X : Bool) : H X (X && true) := ⟨idv X, by cases X <;> simp [idv]⟩

def asc (X Y Z : Bool) : H ((X && Y) && Z) (X && (Y && Z)) :=
  ⟨idv ((X && Y) && Z), by cases X <;> cases Y <;> cases Z <;> simp [idv]⟩

def ascI (X Y Z : Bool) : H (X && (Y && Z)) ((X && Y) && Z) :=
  ⟨idv ((X && Y) && Z), by cases X <;> cases Y <;> cases Z <;> simp [idv]⟩

theorem assoc_nat_val {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Bool} (f₁ : H X₁ Y₁) (f₂ : H X₂ Y₂) (f₃ : H X₃ Y₃) :
    (idv ((Y₁ && Y₂) && Y₃)).mul ((f₁.1.mul f₂.1).mul f₃.1) =
      (f₁.1.mul (f₂.1.mul f₃.1)).mul (idv ((X₁ && X₂) && X₃)) := by
  rw [← Mmul_assoc f₁.1,
    idl' _ ((f₁.1.mul f₂.1).mul f₃.1) (fun h => (tm (tm f₁ f₂) f₃).2 (Or.inr h)),
    idr' _ ((f₁.1.mul f₂.1).mul f₃.1) (fun h => (tm (tm f₁ f₂) f₃).2 (Or.inl h))]

def Cc : MonoidalZeroCat where
  Obj := Bool
  Hom := H
  id := idH
  comp := cp
  id_comp f := Subtype.ext (idl' _ _ (fun h => f.2 (Or.inr h)))
  comp_id f := Subtype.ext (idr' _ _ (fun h => f.2 (Or.inl h)))
  comp_assoc h g f := Subtype.ext (Mmul_assoc _ _ _)
  zero X Y := ⟨.z, fun _ => rfl⟩
  zero_comp f := Subtype.ext rfl
  comp_zero g := Subtype.ext (mul_z _)
  unit := true
  tensor a b := a && b
  tensorMor := tm
  tensorMor_id X Y := Subtype.ext (by cases X <;> cases Y <;> rfl)
  tensorMor_comp g₁ f₁ g₂ f₂ := Subtype.ext (Mswap _ _ _ _)
  tensorMor_zero_left f₂ := Subtype.ext rfl
  tensorMor_zero_right f₁ := Subtype.ext (mul_z _)
  leftUnitor := lU
  leftUnitorInv := lU
  leftUnitor_inv X := Subtype.ext (by cases X <;> rfl)
  leftUnitor_nat f := Subtype.ext (by
    show f.1.mul (idv _) = (idv _).mul ((idv true).mul f.1)
    rw [idr' _ _ (fun h => f.2 (Or.inl h))]
    exact (idl' _ _ (fun h => f.2 (Or.inr h))).symm)
  rightUnitor := rU
  rightUnitorInv := rUi
  rightUnitor_inv X := Subtype.ext (by cases X <;> rfl)
  assoc := asc
  assocInv := ascI
  assoc_inv_left X Y Z := Subtype.ext (by cases X <;> cases Y <;> cases Z <;> rfl)
  assoc_nat f₁ f₂ f₃ := Subtype.ext (assoc_nat_val f₁ f₂ f₃)

theorem hs {X Y : Bool} (h : X = false ∨ Y = false) (f g : H X Y) : f = g :=
  Subtype.ext ((f.2 h).trans (g.2 h).symm)

def mk (m : M) : H true true := ⟨m, by simp⟩

def Xnil : E0Ring Cc := ⟨true, mk .a⟩
def Xnon : E0Ring Cc := ⟨true, mk .o⟩

def Eone : E1Ring Cc where
  carrier := true
  unit := mk .o
  mul := mk .o
  mul_unit_left := Subtype.ext rfl
  mul_unit_right := Subtype.ext rfl
  mul_assoc := Subtype.ext rfl

def Ezero : E1Ring Cc where
  carrier := false
  unit := ⟨.z, fun _ => rfl⟩
  mul := ⟨.z, fun _ => rfl⟩
  mul_unit_left := hs (Or.inr rfl) _ _
  mul_unit_right := hs (Or.inr rfl) _ _
  mul_assoc := hs (Or.inr rfl) _ _

def Dt : HasNilpotenceDetection Cc true where
  Idx := Unit
  fieldObj := fun _ => Eone
  detect := by
    intro Xx h
    rcases Xx with ⟨X, x⟩
    cases X
    · exact ⟨1, hs (Or.inr rfl) _ _⟩
    · rcases x with ⟨v, hv⟩
      cases v
      · exact ⟨2, Subtype.ext rfl⟩
      · exfalso
        exact h () (fun hz => absurd (congrArg Subtype.val hz) (by decide))
          ⟨mk .o, Subtype.ext rfl⟩
      · exact ⟨2, Subtype.ext rfl⟩

def Jnil : FreeE1Ring Cc Xnil where
  ring := Ezero
  inc := ⟨.z, fun _ => rfl⟩
  inc_unit := hs (Or.inr rfl) _ _
  extend := by
    intro E f hf
    rcases E with ⟨c, uE, mE, h1, h2, h3⟩
    cases c
    · exact ⟨⟨⟨.z, fun _ => rfl⟩, hs (Or.inr rfl) _ _, hs (Or.inr rfl) _ _⟩,
        hs (Or.inr rfl) _ _⟩
    · exfalso
      have e1 := congrArg Subtype.val hf
      have e2 := congrArg Subtype.val h1
      rcases f with ⟨fv, _⟩
      rcases uE with ⟨uv, _⟩
      rcases mE with ⟨mv, _⟩
      change fv.mul M.a = uv at e1
      change mv.mul (uv.mul M.o) = M.o at e2
      subst e1
      cases fv <;> cases mv <;> exact absurd e2 (by decide)

def Jnon : FreeE1Ring Cc Xnon where
  ring := Eone
  inc := mk .o
  inc_unit := Subtype.ext rfl
  extend := by
    intro E f hf
    refine ⟨⟨f, hf, ?_⟩, Subtype.ext (mul_o _)⟩
    rcases E with ⟨c, uE, mE, h1, h2, h3⟩
    cases c
    · exact hs (Or.inr rfl) _ _
    · have e1 := congrArg Subtype.val hf
      have e2 := congrArg Subtype.val h1
      rcases f with ⟨fv, _⟩
      rcases uE with ⟨uv, _⟩
      rcases mE with ⟨mv, _⟩
      change fv.mul M.o = uv at e1
      change mv.mul (uv.mul M.o) = M.o at e2
      apply Subtype.ext
      change fv.mul M.o = mv.mul (fv.mul fv)
      revert e1 e2
      cases fv <;> cases uv <;> cases mv <;> decide

theorem mapPow_non (n : Nat) : (mapPow Cc Xnon n).1 = M.o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((M.o).mul (mapPow Cc Xnon n).1).mul (idv true) = M.o
    rw [ih]; rfl

-- generic part
theorem unit_absorb (C : MonoidalZeroCat) (A : E1Ring C) {W : C.Obj} (f : C.Hom W A.carrier) :
    C.comp A.mul (C.comp (C.tensorMor A.unit f) (C.leftUnitorInv W)) = f := by
  have e : C.tensorMor A.unit f =
      C.comp (C.tensorMor A.unit (C.id A.carrier)) (C.tensorMor (C.id C.unit) f) := by
    rw [C.tensorMor_comp, C.comp_id, C.id_comp]
  rw [e, C.comp_assoc, ← C.comp_assoc A.mul, A.mul_unit_left, ← C.comp_assoc,
    ← C.leftUnitor_nat, C.comp_assoc, C.leftUnitor_inv, C.comp_id]

theorem slot0 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (n : Nat)
    (h : 0 < n + 1) :
    C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n ⟨0, h⟩) = jamesStageMap C J n := by
  have e : C.comp (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n))
      (C.comp (C.tensorMor J.inc (tensorMorPow C J.inc n))
        (C.tensorMor Xx.unitMap (C.id (tensorPow C Xx.carrier n)))) =
      C.tensorMor J.ring.unit (jamesStageMap C J n) := by
    rw [jamesStageMap, C.tensorMor_comp, C.tensorMor_comp, J.inc_unit, C.id_comp, C.comp_id]
  have hc : cofaceMap C Xx n ⟨0, h⟩ = C.comp (C.tensorMor Xx.unitMap
      (C.id (tensorPow C Xx.carrier n))) (C.leftUnitorInv (tensorPow C Xx.carrier n)) := by
    cases n <;> rfl
  rw [hc]
  show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id _) (mulPow C J.ring n)))
      (C.tensorMor J.inc (tensorMorPow C J.inc n)))
      (C.comp (C.tensorMor Xx.unitMap (C.id _)) (C.leftUnitorInv _)) = jamesStageMap C J n
  rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.tensorMor J.inc (tensorMorPow C J.inc n)),
    ← C.comp_assoc (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n)), e, unit_absorb]

theorem p1 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n i) = jamesStageMap C J n := by
  intro n
  induction n with
  | zero =>
    intro i
    rcases i with ⟨_ | i, h⟩
    · exact slot0 C Xx J 0 h
    · omega
  | succ n ih =>
    intro i
    rcases i with ⟨_ | i, h⟩
    · exact slot0 C Xx J (n + 1) h
    · have ih0 := ih ⟨i, Nat.lt_of_succ_lt_succ h⟩
      have ih' : C.comp (mulPow C J.ring (n + 1))
          (C.comp (tensorMorPow C J.inc (n + 1)) (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ h⟩)) =
          C.comp (mulPow C J.ring n) (tensorMorPow C J.inc n) := by
        rw [← C.comp_assoc]; exact ih0
      show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id _) (mulPow C J.ring (n + 1))))
          (C.tensorMor J.inc (tensorMorPow C J.inc (n + 1))))
          (C.tensorMor (C.id _) (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ h⟩)) =
          C.comp (C.comp J.ring.mul (C.tensorMor (C.id _) (mulPow C J.ring n)))
            (C.tensorMor J.inc (tensorMorPow C J.inc n))
      simp only [C.comp_assoc, C.tensorMor_comp, C.comp_id, C.id_comp]
      rw [ih']

theorem stage_mapPow (C : MonoidalZeroCat) {Xx : E0Ring C} (J : FreeE1Ring C Xx) (n : Nat) :
    C.comp (jamesStageMap C J n) (mapPow C Xx n) = J.ring.unit := by
  induction n with
  | zero =>
    show C.comp (C.comp J.ring.unit (C.id C.unit)) (C.id C.unit) = J.ring.unit
    rw [C.comp_id, C.comp_id]
  | succ n ih =>
    have e : C.comp (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n))
        (C.comp (C.tensorMor J.inc (tensorMorPow C J.inc n))
          (C.tensorMor Xx.unitMap (mapPow C Xx n))) =
        C.tensorMor J.ring.unit (C.comp (jamesStageMap C J n) (mapPow C Xx n)) := by
      rw [jamesStageMap, C.comp_assoc, C.tensorMor_comp, C.tensorMor_comp, J.inc_unit, C.id_comp]
    show C.comp (C.comp (C.comp J.ring.mul (C.tensorMor (C.id _) (mulPow C J.ring n)))
        (C.tensorMor J.inc (tensorMorPow C J.inc n)))
        (C.comp (C.tensorMor Xx.unitMap (mapPow C Xx n)) (C.leftUnitorInv C.unit)) = J.ring.unit
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.tensorMor J.inc (tensorMorPow C J.inc n)),
      ← C.comp_assoc (C.tensorMor (C.id J.ring.carrier) (mulPow C J.ring n)), e, ih, unit_absorb]

theorem unit_zero_imp (C : MonoidalZeroCat) (E : E1Ring C) (Y : C.Obj)
    (h : C.tensorMor E.unit (C.id Y) = C.zero (C.tensor C.unit Y) (C.tensor E.carrier Y)) :
    IsZeroObj C (C.tensor E.carrier Y) := by
  have hz : C.tensorMor (C.tensorMor (C.id E.carrier) E.unit) (C.id Y) =
      C.zero (C.tensor (C.tensor E.carrier C.unit) Y) (C.tensor (C.tensor E.carrier E.carrier) Y) := by
    rw [← C.id_comp (C.tensorMor (C.tensorMor (C.id E.carrier) E.unit) (C.id Y)),
      ← C.assoc_inv_left, C.comp_assoc, C.assoc_nat, h, C.tensorMor_zero_right, C.zero_comp,
      C.comp_zero]
  unfold IsZeroObj
  rw [← C.tensorMor_id, ← C.rightUnitor_inv, ← C.id_comp (C.id Y), ← C.tensorMor_comp,
    ← E.mul_unit_right, ← C.id_comp (C.id Y), ← C.tensorMor_comp, hz, C.comp_zero, C.zero_comp]

theorem p2 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (Y : C.Obj)
    (h : SmashNilpotent C Xx Y) : IsZeroObj C (C.tensor J.ring.carrier Y) := by
  obtain ⟨n, hn⟩ := h
  apply unit_zero_imp
  rw [← stage_mapPow C J n, ← C.id_comp (C.id Y), ← C.tensorMor_comp, hn, C.comp_zero]

theorem p3 (C : MonoidalZeroCat) (Xx : E0Ring C) (J : FreeE1Ring C Xx) (E : E1Ring C)
    (Y : C.Obj) (hr : RetractsAt C Xx E) (hJ : IsZeroObj C (C.tensor J.ring.carrier Y)) :
    IsZeroObj C (C.tensor E.carrier Y) := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨g, -⟩ := J.extend E r hr
  have hu : C.tensorMor J.ring.unit (C.id Y) =
      C.zero (C.tensor C.unit Y) (C.tensor J.ring.carrier Y) := by
    unfold IsZeroObj at hJ
    rw [← C.id_comp (C.tensorMor J.ring.unit (C.id Y)), hJ, C.zero_comp]
  apply unit_zero_imp
  rw [← g.map_unit, ← C.id_comp (C.id Y), ← C.tensorMor_comp, hu, C.comp_zero]

end OMA.P_mo_460698

open OMA.P_mo_460698 in
theorem OMA.solution : type_of% @OMA.S_mo_460698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C Xx J n i
    exact p1 C Xx J n i
  · intro C Xx J Y h
    exact p2 C Xx J Y h
  · intro C Xx J E Y hr hJ
    exact p3 C Xx J E Y hr hJ
  · intro C Xx J Y D
    exact ⟨fun hJ => D.detect Xx (fun α hne hret => hne (p3 C Xx J (D.fieldObj α) Y hret hJ)),
      p2 C Xx J Y⟩
  · refine ⟨Cc, true, Xnil, Xnon, ⟨Dt⟩, ?_, Subtype.ext rfl, ⟨Jnil, hs (Or.inl rfl) _ _⟩, ?_,
      ⟨Jnon, ?_⟩⟩
    · intro h
      exact absurd (congrArg Subtype.val h) (by decide)
    · rintro ⟨n, hn⟩
      have e := congrArg Subtype.val hn
      change (mapPow Cc Xnon n).1.mul (idv true) = M.z at e
      rw [mapPow_non] at e
      exact absurd e (by decide)
    · intro h
      exact absurd (congrArg Subtype.val h) (by decide)
