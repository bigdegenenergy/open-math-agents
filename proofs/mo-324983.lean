import OMAStatements.S_mo_324983
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.MinimalAxioms

open OMA.S_mo_324983

namespace OMA.P_mo_324983

abbrev inst (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
    add_comm := A.add_comm }

theorem key {G : Type} [AddCommGroup G] {a b c d : G} (h : a = b) (e : c - d = a - b) :
    c = d := by
  rw [← sub_eq_zero, e, h, sub_self]

theorem part1 (H : Grp) (A : AbGrp) (c₁ c₂ : NormCocycle2 H A) :
    ExtIso H A c₁ c₂ ↔ Cohomologous H A c₁ c₂ := by
  letI := inst A
  have e1 : ∀ x y : A.Carrier, A.add x y = x + y := fun _ _ => rfl
  have e2 : ∀ x : A.Carrier, A.neg x = -x := fun _ => rfl
  have e3 : A.zero = (0 : A.Carrier) := rfl
  constructor
  · rintro ⟨Φ, Ψ, -, -, hmul, hone, hsnd⟩
    have hgen : ∀ a h, Φ (a, h) = (A.add a (Φ (A.zero, h)).1, h) := by
      intro a h
      have hp : (a, h) = extMul c₁ (a, H.one) (A.zero, h) := by
        unfold extMul
        rw [c₁.one_left, H.one_mul]
        simp only [e1, e3, add_zero]
      apply Prod.ext
      · have := congrArg Prod.fst (hmul (a, H.one) (A.zero, h))
        rw [← hp, hone] at this
        rw [this]
        simp only [extMul, hsnd, c₂.one_left, e1, e3, add_zero]
      · exact hsnd _
    obtain ⟨F, hF⟩ : ∃ F : H.Carrier → A.Carrier, ∀ a h, Φ (a, h) = (A.add a (F h), h) :=
      ⟨_, hgen⟩
    refine ⟨F, ?_, ?_⟩
    · have := congrArg Prod.fst ((hone A.zero).symm.trans (hF A.zero H.one))
      simp only [e1, e3] at this ⊢
      exact key this.symm (by abel)
    · intro x y
      have := hmul (A.zero, x) (A.zero, y)
      simp only [extMul, hF] at this
      have h1 := congrArg Prod.fst this
      simp only [e1, e3] at h1 ⊢
      exact key h1 (by abel)
  · rintro ⟨f, hf1, hf⟩
    refine ⟨fun p => (A.add p.1 (f p.2), p.2), fun q => (A.add q.1 (A.neg (f q.2)), q.2),
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, h⟩
      apply Prod.ext
      · show A.add (A.add a (f h)) (A.neg (f h)) = a
        simp only [e1, e2]
        abel
      · rfl
    · rintro ⟨a, h⟩
      apply Prod.ext
      · show A.add (A.add a (A.neg (f h))) (f h) = a
        simp only [e1, e2]
        abel
      · rfl
    · rintro ⟨a, x⟩ ⟨b, y⟩
      apply Prod.ext
      · show A.add (A.add (A.add a b) (c₁.val x y)) (f (H.mul x y)) =
          A.add (A.add (A.add a (f x)) (A.add b (f y))) (c₂.val x y)
        have h := hf x y
        simp only [e1] at h ⊢
        exact key h (by abel)
      · rfl
    · intro a
      apply Prod.ext
      · show A.add a (f H.one) = a
        rw [hf1]
        simp only [e1, e3]
        abel
      · rfl
    · intro p
      rfl

theorem part2 (H : Grp) (A : AbGrp) (T : AdmissibleClass H A) :
    ForgetfulInjective T ↔
      ∀ c : NormCocycle2 H A, T.adm2 c → IsCoboundary2 H A c →
        AdmCohomologous T c (zeroCocycle H A) := by
  letI := inst A
  have e1 : ∀ x y : A.Carrier, A.add x y = x + y := fun _ _ => rfl
  have e2 : ∀ x : A.Carrier, A.neg x = -x := fun _ => rfl
  have e3 : A.zero = (0 : A.Carrier) := rfl
  constructor
  · rintro hinj c hc ⟨f, hf1, hf⟩
    apply hinj c _ hc T.adm2_zero
    refine ⟨f, hf1, fun x y => ?_⟩
    have h := hf x y
    show A.add (c.val x y) (f (H.mul x y)) = A.add A.zero (A.add (f x) (f y))
    simp only [e1, e3] at h ⊢
    exact key h (by abel)
  · rintro hk c₁ c₂ h1 h2 ⟨f, hf1, hf⟩
    have hcob : IsCoboundary2 H A (subCocycle H A c₁ c₂) := by
      refine ⟨f, hf1, fun x y => ?_⟩
      have h := hf x y
      show A.add (A.add (c₁.val x y) (A.neg (c₂.val x y))) (f (H.mul x y)) = A.add (f x) (f y)
      simp only [e1, e2] at h ⊢
      exact key h (by abel)
    obtain ⟨g, hg, hg1, hgeq⟩ := hk (subCocycle H A c₁ c₂) (T.adm2_sub _ _ h1 h2) hcob
    refine ⟨g, hg, hg1, fun x y => ?_⟩
    have h := hgeq x y
    change A.add (A.add (c₁.val x y) (A.neg (c₂.val x y))) (g (H.mul x y)) =
      A.add A.zero (A.add (g x) (g y)) at h
    simp only [e1, e2, e3] at h ⊢
    exact key h (by abel)

theorem part3a (H : Grp) (A : AbGrp) (n : Nat) (hd : IsDivisible H n) (ht : IsTorsion A n)
    (φ : GrpHom H A) (h : H.Carrier) : φ.map h = A.zero := by
  letI := inst A
  have e1 : ∀ x y : A.Carrier, A.add x y = x + y := fun _ _ => rfl
  have e3 : A.zero = (0 : A.Carrier) := rfl
  have hone : φ.map H.one = A.zero := by
    have h1 := φ.map_mul H.one H.one
    rw [H.one_mul] at h1
    simp only [e1, e3] at h1 ⊢
    exact key h1.symm (by abel)
  have hp : ∀ x k, φ.map (grpPow H x k) = abNsmul A k (φ.map x) := by
    intro x k
    induction k with
    | zero => exact hone
    | succ k ih =>
      show φ.map (H.mul x (grpPow H x k)) = A.add (φ.map x) (abNsmul A k (φ.map x))
      rw [φ.map_mul, ih]
  obtain ⟨x, rfl⟩ := hd h
  rw [hp]
  exact ht _

theorem part3b (H : Grp) (A : AbGrp) (n : Nat) (hd : IsDivisible H n) (ht : IsTorsion A n)
    (f₁ f₂ : H.Carrier → A.Carrier)
    (hE : ∀ x y, A.add (f₁ x) (A.add (f₁ y) (A.neg (f₁ (H.mul x y)))) =
                  A.add (f₂ x) (A.add (f₂ y) (A.neg (f₂ (H.mul x y))))) (x : H.Carrier) :
    f₁ x = f₂ x := by
  letI := inst A
  have e1 : ∀ x y : A.Carrier, A.add x y = x + y := fun _ _ => rfl
  have e2 : ∀ x : A.Carrier, A.neg x = -x := fun _ => rfl
  have e3 : A.zero = (0 : A.Carrier) := rfl
  let φ : GrpHom H A :=
    { map := fun x => A.add (f₁ x) (A.neg (f₂ x))
      map_mul := fun x y => by
        have h := hE x y
        show A.add (f₁ (H.mul x y)) (A.neg (f₂ (H.mul x y))) =
          A.add (A.add (f₁ x) (A.neg (f₂ x))) (A.add (f₁ y) (A.neg (f₂ y)))
        simp only [e1, e2] at h ⊢
        exact key h.symm (by abel) }
  have h := part3a H A n hd ht φ x
  change A.add (f₁ x) (A.neg (f₂ x)) = A.zero at h
  simp only [e1, e2, e3] at h
  exact key h (by abel)

theorem notcob : ¬ IsCoboundary2 z2Grp z2AbGrp carryCocycle := by
  rintro ⟨f, hf1, hf⟩
  have h : xor true (f false) = xor (f true) (f true) := hf true true
  have hf1' : f false = false := hf1
  rw [hf1'] at h
  revert h
  cases f true <;> decide

theorem notiso : ¬ ExtIso z2Grp z2AbGrp carryCocycle (zeroCocycle z2Grp z2AbGrp) := by
  intro hiso
  obtain ⟨f, hf1, hf⟩ := (part1 _ _ _ _).mp hiso
  have h : xor true (f false) = xor false (xor (f true) (f true)) := hf true true
  have hf1' : f false = false := hf1
  rw [hf1'] at h
  revert h
  cases f true <;> decide

theorem adm5 : evenClass.adm2 doubleCarryCocycle := by
  change ∀ x y : Bool, ∃ k : Int, (if (x && y) = true then (2 : Int) else 0) = 2 * k
  intro x y
  cases x <;> cases y <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

theorem cob5 : IsCoboundary2 z2Grp intAbGrp doubleCarryCocycle := by
  refine ⟨(fun x : Bool => if x = true then (1 : Int) else 0 : Bool → Int), rfl, ?_⟩
  intro x y
  change Bool at x y
  change (if (x && y) = true then (2 : Int) else 0) + (if (xor x y) = true then (1 : Int) else 0) =
    (if x = true then (1 : Int) else 0) + (if y = true then (1 : Int) else 0)
  cases x <;> cases y <;> decide

theorem coh5 : Cohomologous z2Grp intAbGrp doubleCarryCocycle (zeroCocycle z2Grp intAbGrp) := by
  refine ⟨(fun x : Bool => if x = true then (1 : Int) else 0 : Bool → Int), rfl, ?_⟩
  intro x y
  change Bool at x y
  change (if (x && y) = true then (2 : Int) else 0) + (if (xor x y) = true then (1 : Int) else 0) =
    0 + ((if x = true then (1 : Int) else 0) + (if y = true then (1 : Int) else 0))
  cases x <;> cases y <;> decide

theorem aux5 : ∀ a b k : Int, a = 2 * k → b = 0 → 2 + b = 0 + (a + a) → False := by
  intro a b k h1 h2 h3
  omega

theorem notadm5 :
    ¬ AdmCohomologous evenClass doubleCarryCocycle (zeroCocycle z2Grp intAbGrp) := by
  rintro ⟨f, hadm, hf1, hf⟩
  obtain ⟨k, hk⟩ := hadm true
  exact aux5 (f true) (f false) k hk hf1 (hf true true)

end OMA.P_mo_324983

open OMA.P_mo_324983 in
theorem OMA.solution : type_of% @OMA.S_mo_324983.main := by
  refine ⟨part1, part2, ⟨part3a, fun H A n hd ht f₁ f₂ _ _ hE x => part3b H A n hd ht f₁ f₂ hE x,
    ?_, ?_, ?_, ?_⟩, ⟨notcob, notiso⟩, ⟨adm5, cob5, notadm5, ?_⟩⟩
  · intro h
    match h with
    | ⟨0, _⟩ => exact ⟨(⟨0, by omega⟩ : Fin 3), rfl⟩
    | ⟨1, _⟩ => exact ⟨(⟨2, by omega⟩ : Fin 3), rfl⟩
    | ⟨2, _⟩ => exact ⟨(⟨1, by omega⟩ : Fin 3), rfl⟩
    | ⟨n + 3, hn⟩ => exact absurd hn (by omega)
  · intro a
    change Bool at a
    cases a <;> rfl
  · show (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩
    decide
  · show (true : Bool) ≠ false
    decide
  · intro hinj
    exact notadm5 (hinj _ _ adm5 evenClass.adm2_zero coh5)
