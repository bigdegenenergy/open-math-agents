import OMAStatements.S_mo_395093
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Group

open OMA.S_mo_395093

namespace OMA.P_mo_395093

def groupOf (G : Grp) : Group G.carrier :=
  letI : Mul G.carrier := ⟨G.mul⟩
  letI : One G.carrier := ⟨G.one⟩
  letI : Inv G.carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

lemma interchange (M : CrossedModule) (f₁ f₂ g₁ g₂ : TwoMor M)
    (hf : f₁.tgt = f₂.src) (hg : g₁.tgt = g₂.src) :
    (TwoMor.hcomp f₁ g₁).tgt = (TwoMor.hcomp f₂ g₂).src ∧
    TwoMor.hcomp (TwoMor.vcomp f₂ f₁) (TwoMor.vcomp g₂ g₁) =
      TwoMor.vcomp (TwoMor.hcomp f₂ g₂) (TwoMor.hcomp f₁ g₁) := by
  cases f₁ with | mk a x =>
    cases f₂ with | mk b y =>
      cases g₁ with | mk c z =>
        cases g₂ with | mk d w =>
          change M.G.mul (M.bd.toFun x) a = b at hf
          change M.G.mul (M.bd.toFun z) c = d at hg
          subst b
          subst d
          simp only [TwoMor.tgt, TwoMor.hcomp, TwoMor.vcomp, M.bd.map_mul,
            M.equivariant, M.act_hom, M.act_mul, M.peiffer, TwoMor.mk.injEq, true_and]
          constructor
          · letI := groupOf M.G
            change (M.bd.toFun x * (a * M.bd.toFun z * a⁻¹)) * (a * c) =
              (M.bd.toFun x * a) * (M.bd.toFun z * c)
            group
          · letI := groupOf M.H
            change (y * x) * (M.act a w * M.act a z) =
              (y * (x * M.act a w * x⁻¹)) * (x * M.act a z)
            group

lemma central (M : CrossedModule) (x y : M.H.carrier) (hx : M.bd.toFun x = M.G.one) :
    M.H.mul x y = M.H.mul y x := by
  have h := M.peiffer x y
  rw [hx, M.act_one] at h
  letI := groupOf M.H
  change y = x * y * x⁻¹ at h
  change x * y = y * x
  calc
    x * y = (x * y * x⁻¹) * x := by group
    _ = y * x := by rw [← h]

def selfCrossed (G : Grp) : CrossedModule where
  H := G
  G := G
  bd := ⟨id, fun _ _ => rfl⟩
  act g h := G.mul (G.mul g h) (G.inv g)
  act_one h := by
    letI := groupOf G
    change (1 * h) * (1 : G.carrier)⁻¹ = h
    simp
  act_mul a b h := by
    letI := groupOf G
    change (a * b) * h * (a * b)⁻¹ = a * (b * h * b⁻¹) * a⁻¹
    group
  act_hom a x y := by
    letI := groupOf G
    change a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹)
    group
  equivariant _ _ := rfl
  peiffer _ _ := rfl

lemma permExt {n : Nat} (p q : Perm n) (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have ht : p.toFun = q.toFun := funext h
  have hi : p.invFun = q.invFun := by
    funext x
    calc
      p.invFun x = p.invFun (q.toFun (q.invFun x)) := congrArg _ (q.right_inv x).symm
      _ = q.invFun x := by rw [← ht, p.left_inv]
  cases p
  cases q
  cases ht
  cases hi
  rfl

lemma adjVal (n i : Nat) (x : Fin n) :
    ((adjTrans n i).toFun x).val =
      if x.val = i ∧ i + 1 < n then i + 1 else
      if x.val = i + 1 ∧ i + 1 < n then i else x.val := by
  simp only [adjTrans]
  split
  · rfl
  · split <;> rfl

set_option maxHeartbeats 1500000 in
lemma far (n i j : Nat) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i) := by
  apply permExt
  intro x
  apply Fin.ext
  simp only [Perm.comp, adjVal]
  split_ifs <;> omega

set_option maxHeartbeats 1500000 in
lemma braid (n i : Nat) (h : i + 2 < n) :
    Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
      Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)) := by
  apply permExt
  intro x
  apply Fin.ext
  simp only [Perm.comp, adjVal]
  split_ifs <;> omega

lemma appendEval (n : Nat) (u v : List Nat) :
    evalWord n (u ++ v) = Perm.comp (evalWord n v) (evalWord n u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [List.cons_append, evalWord, ih]
    rfl

lemma sound (n : Nat) (u v : List Nat) (h : Braid2Path n u v) : evalWord n u = evalWord n v := by
  induction h with
  | refl => rfl
  | step h _ ih =>
    rw [← ih]
    cases h with
    | r3 a b i hi =>
      simp only [appendEval, evalWord]
      change Perm.comp (evalWord n b) (Perm.comp
        (Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i))
        (evalWord n a)) = _
      rw [braid n i hi]
      rfl
    | far a b i j hf =>
      simp only [appendEval, evalWord]
      change Perm.comp (evalWord n b) (Perm.comp
        (Perm.comp (adjTrans n j) (adjTrans n i)) (evalWord n a)) = _
      rw [← far n i j hf]
      rfl

lemma pathA : Braid2Path 4 [1, 0, 1, 2, 1, 0] [2, 1, 2, 0, 1, 2] :=
  .step (.r3 [1, 0] [0] 1 (by decide)) <|
  .step (.far [1] [1, 2, 0] 0 2 (by decide)) <|
  .step (.far [1, 2, 0, 1] [] 2 0 (by decide)) <|
  .step (.r3 [1, 2] [2] 0 (by decide)) <|
  .step (.r3 [] [0, 1, 2] 1 (by decide)) <| .refl _

end OMA.P_mo_395093

open OMA.P_mo_395093

theorem OMA.solution : type_of% @OMA.S_mo_395093.main := by
  refine ⟨fun M => ⟨interchange M, central M, fun g h => ⟨M.act g h, M.equivariant g h⟩⟩,
    ⟨fun G => ⟨selfCrossed G, rfl⟩, ?_, ?_, far, braid⟩, ⟨sound, ?_⟩, ?_, ?_⟩
  · intro n
    refine ⟨fun p => ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩,
      fun _ _ _ => rfl, fun _ => rfl, fun p => permExt _ _ p.left_inv⟩
  · intro n i
    exact permExt _ _ (adjTrans n i).left_inv
  · have h₁ : Braid2Step 4 [0, 1, 0, 2, 1, 0] [1, 0, 1, 2, 1, 0] :=
      .r3 [] [2, 1, 0] 0 (by decide)
    have h₂ : Braid2Step 4 [0, 1, 0, 2, 1, 0] [0, 1, 2, 0, 1, 0] :=
      .far [0, 1] [1, 0] 0 2 (by decide)
    exact ⟨_, _, by decide, h₁, pathA, h₂,
      .step (.far [0, 1] [1, 0] 2 0 (by decide)) (.step h₁ pathA)⟩
  · refine ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), ?_, ?_, ?_, ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, c, d, e, f⟩
      rfl
    · rintro ⟨a, b, c⟩
      simp
    · rintro ⟨a, b, c⟩
      simp
    · exact ⟨(0, 0, 0), by decide⟩
    · exact ⟨(0, 0, 0), by decide⟩
  · refine ⟨fun p => (-p.1, p.2), ?_, ?_, ⟨(1, 0, 0), by decide⟩⟩
    · rintro ⟨a, b, c, d, e, f⟩
      rfl
    · rintro ⟨a, b, c⟩
      simp
