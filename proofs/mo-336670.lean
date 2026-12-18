import OMAStatements.S_mo_336670

open OMA.S_mo_336670

namespace OMA.P_mo_336670

lemma zero_parts {E : ExactCat} (f : QMor E E.zero E.zero) :
    f.mid = E.zero ∧ f.ker = E.zero ∧ f.coker = E.zero := by
  obtain ⟨hm, hc⟩ := E.ses_zero_zero _ _ f.mono
  have he := f.epi
  rw [hm] at he
  exact ⟨hm, (E.ses_zero_zero _ _ he).1, hc⟩

lemma unique_zero (E : ExactCat) (f g : QMor E E.zero E.zero) : f = g := by
  have hf := zero_parts f
  have hg := zero_parts g
  cases f
  cases g
  obtain ⟨hm, hk, hc⟩ := hf
  obtain ⟨hm', hk', hc'⟩ := hg
  cases hm
  cases hk
  cases hc
  cases hm'
  cases hk'
  cases hc'
  rfl

lemma map_sub {V M : ExactCat} (ι : ExactFunctor V M) (x y : K0 V) :
    K0.map ι (K0.sub x y) = K0.sub (K0.map ι x) (K0.map ι y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      simp [K0.map, K0.sub, K0.add, K0.neg, signedNeg, List.map_append,
        List.map_map, Function.comp_def] <;> rfl

lemma sub_of_ses {E : ExactCat} {A B C : E.Obj} (h : E.SES A B C) :
    K0.sub (K0.of B) (K0.of A) = K0.of C := by
  have hq : K0.of B = K0.add (K0.of A) (K0.of C) :=
    Quot.sound (K0Rel.ses_rel h)
  rw [hq]
  exact Quot.sound (K0Rel.trans (K0Rel.app_right [(A, false)]
    (K0Rel.swap (A, true) (C, true))) (K0Rel.app_left [(C, true)] (K0Rel.cancel A)))

lemma eval_append {E : ExactCat} (φ : AdditiveInvariant E) (x y : SignedSum E) :
    evalSignedSum φ (x ++ y) = evalSignedSum φ x + evalSignedSum φ y := by
  induction x with
  | nil => simp [evalSignedSum]
  | cons a x ih =>
    obtain ⟨X, b⟩ := a
    cases b <;> simp [evalSignedSum, ih, Int.add_assoc]

lemma eval_neg {E : ExactCat} (φ : AdditiveInvariant E) (x : SignedSum E) :
    evalSignedSum φ (signedNeg x) = -evalSignedSum φ x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨X, b⟩ := a
    cases b
    · change φ.val X + evalSignedSum φ (signedNeg x) = -(-φ.val X + evalSignedSum φ x)
      omega
    · change -φ.val X + evalSignedSum φ (signedNeg x) = -(φ.val X + evalSignedSum φ x)
      omega

lemma eval_sub {E : ExactCat} (φ : AdditiveInvariant E) (x y : K0 E) :
    K0.evalInvariant φ (K0.sub x y) = K0.evalInvariant φ x - K0.evalInvariant φ y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change evalSignedSum φ (a ++ signedNeg b) =
        evalSignedSum φ a - evalSignedSum φ b
      rw [eval_append, eval_neg, Int.sub_eq_add_neg]

lemma euler {V M : ExactCat} (ι : ExactFunctor V M) (rk : AdditiveInvariant M)
    (X : M.Obj) (res : FiniteResolution ι X) :
    K0.map ι (resolutionEuler res) = K0.of X ∧
    K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X := by
  induction res with
  | base P =>
    refine ⟨rfl, ?_⟩
    change rk.val (ι.obj P) + 0 = rk.val (ι.obj P)
    omega
  | @step K P X P₀ hp hs res ih =>
    subst P
    simp only [resolutionEuler, map_sub, eval_sub, ih.1, ih.2]
    refine ⟨sub_of_ses hs, ?_⟩
    change rk.val (ι.obj P₀) + 0 - rk.val K = rk.val X
    have h := rk.val_ses hs
    omega

lemma ker_eq_zero {E : ExactCat} {A B : E.Obj} (f : QMor E A B)
    (ha : A = E.zero) (hb : B = E.zero) : f.ker = E.zero := by
  subst A
  subst B
  exact (zero_parts f).2.1

lemma obstruction (M V : ExactCat) (r : QMap M V) (inv : M.Obj → K0 V)
    (T : M.Obj) (h : IsK0Compatible r inv) (ht : r.obj T = V.zero) :
    inv T = K0.zero V := by
  have he := h T
  unfold qWeight at he
  rw [ker_eq_zero _ r.map_zero ht, ker_eq_zero _ r.map_zero ht] at he
  exact he.symm.trans (Quot.sound (K0Rel.cancel V.zero))

abbrev model : ExactCat where
  Obj := Nat
  zero := 0
  SES a b c := b = a + c
  ses_zero_left := fun n => (Nat.zero_add n).symm
  ses_zero_right := fun n => (Nat.add_zero n).symm
  ses_zero_zero := by
    intro a c h
    change 0 = a + c at h
    constructor <;> change _ = (0 : Nat) <;> omega

def incl : ExactFunctor model model where
  obj := id
  map_zero := rfl
  map_ses := id

def rankZero : AdditiveInvariant model where
  val := fun _ => 0
  val_zero := rfl
  val_ses := fun _ => rfl

def degree : AdditiveInvariant model where
  val n := Int.ofNat n
  val_zero := rfl
  val_ses := by
    intro a b c h
    change b = a + c at h
    subst b
    rfl

end OMA.P_mo_336670

open OMA.P_mo_336670

theorem OMA.solution : type_of% @OMA.S_mo_336670.main := by
  refine ⟨unique_zero, @euler, obstruction, ?_⟩
  have hn : resolutionEuler (.base (ι := incl) 1) ≠ K0.zero model := by
    intro h
    have hv := congrArg (K0.evalInvariant degree) h
    change (1 : Int) = 0 at hv
    omega
  refine ⟨model, model, incl, rankZero, incl.obj 1, FiniteResolution.base (ι := incl) 1, ?_, rfl, rfl, hn, ?_⟩
  · intro X
    exact ⟨.base X⟩
  · intro r inv hcompat hinv hzero
    exact hn (hinv.symm.trans (obstruction model model r inv (incl.obj 1) hcompat hzero))
