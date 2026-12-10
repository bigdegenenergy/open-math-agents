import OMAStatements.S_mo_434779
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

open OMA.S_mo_434779

namespace OMA.P_mo_434779

abbrev group {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : AddCommGroup A :=
  letI : Add A := ⟨G.add⟩
  letI : Zero A := ⟨G.zero⟩
  letI : Neg A := ⟨G.neg⟩
  { AddGroup.ofRightAxioms h.1 h.2.2.1 h.2.2.2.2 with add_comm := h.2.2.2.1 }

lemma diff_zero {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x y : A) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  letI := group G h
  change x + -y = 0 ↔ x = y
  constructor
  · intro e
    calc x = (x + -y) + y := by abel
      _ = y := by rw [e, zero_add]
  · rintro rfl
    exact add_neg_cancel _

lemma recover {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x y : A) :
    G.add (G.add x (G.neg y)) y = x := by
  letI := group G h
  change (x + -y) + y = x
  abel

lemma ladder : (∀ {A B C AU BU CU : Type}
      (GA : AbGroupData A) (GB : AbGroupData B) (GC : AbGroupData C)
      (GAU : AbGroupData AU) (GBU : AbGroupData BU) (GCU : AbGroupData CU)
      (i : A → B) (p : B → C) (iU : AU → BU) (pU : BU → CU)
      (rA : A → AU) (rB : B → BU) (rC : C → CU),
      IsAbGroup GA → IsAbGroup GB → IsAbGroup GC →
      IsAbGroup GAU → IsAbGroup GBU → IsAbGroup GCU →
      IsGroupHom GA GB i → IsGroupHom GB GC p →
      IsGroupHom GAU GBU iU → IsGroupHom GBU GCU pU →
      IsGroupHom GA GAU rA → IsGroupHom GB GBU rB → IsGroupHom GC GCU rC →
      (∀ c : C, ∃ b : B, p b = c) →
      (∀ b : B, p b = GC.zero ↔ ∃ a : A, i a = b) →
      (∀ a1 a2 : AU, iU a1 = iU a2 → a1 = a2) →
      (∀ bU : BU, pU bU = GCU.zero ↔ ∃ aU : AU, iU aU = bU) →
      (∀ a : A, rB (i a) = iU (rA a)) →
      (∀ b : B, rC (p b) = pU (rB b)) →
      (∀ a1 a2 : A, rA a1 = rA a2 → a1 = a2) →
      (∀ aU : AU, ∃ a : A, rA a = aU) →
      (∀ c1 c2 : C, rC c1 = rC c2 → c1 = c2) →
      (∀ cU : CU, ∃ c : C, rC c = cU) →
      (∀ b1 b2 : B, rB b1 = rB b2 → b1 = b2) ∧ (∀ bU : BU, ∃ b : B, rB b = bU)) := by
  intro A B C AU BU CU GA GB GC GAU GBU GCU i p iU pU rA rB rC
    hA hB hC hAU hBU hCU hi hp hiU hpU hrA hrB hrC sp ex injU exU commA commC injA surA injC surC
  have ker : ∀ b, rB b = GBU.zero → b = GB.zero := by
    intro b hb
    have hpb : p b = GC.zero := injC _ _ (by rw [commC, hb, hpU.1, hrC.1])
    obtain ⟨a, ha⟩ := (ex b).mp hpb
    have hz : rA a = GAU.zero := injU _ _ (by rw [← commA, ha, hb, hiU.1])
    have haz : a = GA.zero := injA _ _ (by rwa [hrA.1])
    rw [← ha, haz, hi.1]
  constructor
  · intro b1 b2 he
    apply (diff_zero GB hB b1 b2).mp
    apply ker
    rw [hrB.2.1, hrB.2.2, he, hBU.2.2.2.2]
  · intro bU
    obtain ⟨c, hc⟩ := surC (pU bU)
    obtain ⟨b, hb⟩ := sp c
    have he : pU (rB b) = pU bU := by rw [← commC, hb, hc]
    obtain ⟨aU, haU⟩ := (exU (GBU.add bU (GBU.neg (rB b)))).mp
      (by rw [hpU.2.1, hpU.2.2, he, hCU.2.2.2.2])
    obtain ⟨a, ha⟩ := surA aU
    refine ⟨GB.add (i a) b, ?_⟩
    rw [hrB.2.1, commA, ha, haU, recover GBU hBU]

lemma x_zero {f : PS2} (h : ∀ j, f 0 j = 0) : mulX (shiftX f) = f := by
  funext i j
  cases i with
  | zero => exact (h j).symm
  | succ i => rfl

lemma xy (f : PS2) : mulX (mulY f) = mulY (mulX f) := by
  funext i j
  cases i <;> cases j <;> rfl

lemma yx_zero {f g : PS2} (h : mulY f = mulX g) : ∀ j, f 0 j = 0 := by
  intro j
  exact congrFun (congrFun h 0) (j+1)

end OMA.P_mo_434779

open OMA.P_mo_434779

theorem OMA.solution : type_of% @OMA.S_mo_434779.main := by
  refine ⟨ladder, ?_, ?_⟩
  · intro R M Rg GM smul D hR hM hD
    obtain ⟨hG, oneS, mulS, addS, distS⟩ := hM
    letI := group GM hG
    have negS (r : R) (m : M) : smul r (GM.neg m) = GM.neg (smul r m) := by
      have zeroS : smul r GM.zero = GM.zero := by
        have e := distS r GM.zero GM.zero
        rw [hG.2.1] at e
        change smul r GM.zero = smul r GM.zero + smul r GM.zero at e
        exact (add_left_cancel (show smul r GM.zero + smul r GM.zero = smul r GM.zero + 0 by rw [← e, add_zero]))
      have e := distS r m (GM.neg m)
      rw [hG.2.2.2.2, zeroS] at e
      change 0 = smul r m + smul r (GM.neg m) at e
      change smul r (GM.neg m) = -smul r m
      calc _ = -(smul r m) + (smul r m + smul r (GM.neg m)) := by abel
        _ = _ := by rw [← e, add_zero]
    have zeroS (r : R) : smul r GM.zero = GM.zero := by
      have e := distS r GM.zero GM.zero
      rw [hG.2.1] at e
      change smul r GM.zero = smul r GM.zero + smul r GM.zero at e
      exact (add_left_cancel (show smul r GM.zero + smul r GM.zero = smul r GM.zero + 0 by rw [← e, add_zero]))
    have negAdd (a b : M) : GM.neg (GM.add a b) = GM.add (GM.neg a) (GM.neg b) := by
      change -(a + b) = -a + -b
      abel
    have negZero : GM.neg GM.zero = GM.zero := by
      change -(0 : M) = 0
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s ⟨a,b⟩
      apply Prod.ext
      · exact mulS r s a
      · simp only [p1Smul, mulS, hD.2, addS, distS, negS, negAdd]
        change smul r (smul s b) + (-smul (D r) (smul s a) + -smul r (smul (D s) a)) =
          (smul r (smul s b) + -smul r (smul (D s) a)) + -smul (D r) (smul s a)
        abel
    · intro r s ⟨a,b⟩
      apply Prod.ext
      · exact addS r s a
      · simp only [p1Smul, addS, hD.1, negAdd]
        change smul r b + smul s b + (-smul (D r) a + -smul (D s) a) =
          (smul r b + -smul (D r) a) + (smul s b + -smul (D s) a)
        abel
    · intro r m
      simp only [p1Smul, zeroS, negZero, hG.2.2.1]
    · intros
      rfl
    · intro ⟨a,b⟩
      constructor
      · intro e
        exact ⟨b, Prod.ext e.symm rfl⟩
      · rintro ⟨m, e⟩
        exact (congrArg Prod.fst e).symm
    · let G : AbGroupData R := ⟨Rg.zero, Rg.add, Rg.neg⟩
      have h : IsAbGroup G := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1⟩
      letI := group G h
      intro r ⟨a,b⟩
      apply Prod.ext
      · rfl
      · have dist (r x y : R) : Rg.mul r (Rg.add x y) = Rg.add (Rg.mul r x) (Rg.mul r y) := by
          rw [hR.2.2.2.2.2.2.2.1 r, hR.2.2.2.2.2.2.2.2]
          rw [hR.2.2.2.2.2.2.2.1 x r, hR.2.2.2.2.2.2.2.1 y r]
        simp only [p1Triv, p1Smul, hD.2, dist]
        change (Rg.mul r b + -Rg.mul (D r) a) + (Rg.mul (D r) a + Rg.mul r (D a)) =
          Rg.mul r b + Rg.mul r (D a)
        abel
    · let G : AbGroupData R := ⟨Rg.zero, Rg.add, Rg.neg⟩
      have h : IsAbGroup G := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1⟩
      letI := group G h
      intro ⟨a,b⟩
      refine ⟨(a, Rg.add b (Rg.neg (D a))), Prod.ext rfl ?_, ?_⟩
      · exact recover G h b (D a)
      · intro ⟨a',b'⟩ e
        have e1 : a' = a := congrArg Prod.fst e
        subst a'
        refine Prod.ext rfl ?_
        have e2 : b' + D a = b := congrArg Prod.snd e
        change b' = b + -D a
        rw [← e2]
        abel
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro phi hx hy
      apply x_zero
      apply yx_zero (g := phi (mulY psOne))
      rw [← hy _ (by rfl), ← hx _ (by rfl), xy]
    · rfl
    · intro m hm e
      subst m
      exact Int.one_ne_zero hm
    · intro psi hx hy
      let f := psi (mulX psOne, psZero, psZero)
      have hf : mulX (shiftX f) = f := by
        apply x_zero
        apply yx_zero (g := psi (mulY psOne, psZero, psZero))
        rw [← hy _ (by rfl), ← hx _ (by rfl)]
        congr 1
        exact Prod.ext (xy psOne).symm (Prod.ext (by funext i j; cases i <;> cases j <;> rfl) (by funext i j; cases i <;> cases j <;> rfl))
      have h := hx (mulX psOne, psZero, psZero) (by rfl)
      have z : mulX psZero = psZero := by funext i j; cases i <;> rfl
      simp only [z] at h
      rw [h]
      change mulX (mulX (shiftX2 (mulX f))) = mulX f
      have eq : shiftX2 (mulX f) = shiftX f := rfl
      rw [eq, hf]
    · rfl
    · intro t ht e
      change t.1 0 0 = 0 at ht
      rw [e] at ht
      exact Int.one_ne_zero ht
