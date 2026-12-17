import OMAStatements.S_mo_242143

open OMA.S_mo_242143

namespace OMA.P_mo_242143

section RingLemmas

variable {R : Type} (cR : CommRingData R)

lemma ring_add_zero (a : R) : cR.add a cR.zero = a := by
  rw [cR.add_comm, cR.zero_add]

lemma ring_mul_one (a : R) : cR.mul a cR.one = a := by
  rw [cR.mul_comm, cR.one_mul]

lemma ring_mul_zero (a : R) : cR.mul a cR.zero = cR.zero := by
  have h0 : cR.add (cR.mul a cR.zero) (cR.mul a cR.zero) = cR.mul a cR.zero := by
    rw [← cR.left_distrib, cR.zero_add]
  have h1 := congrArg (fun y => cR.add y (cR.neg (cR.mul a cR.zero))) h0
  simpa only [cR.add_assoc, cR.add_neg_cancel, ring_add_zero] using h1

lemma ring_zero_mul (a : R) : cR.mul cR.zero a = cR.zero := by
  rw [cR.mul_comm, ring_mul_zero]

lemma ring_right_distrib (a b c : R) :
    cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c) := by
  rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c a, cR.mul_comm c b]

end RingLemmas

section FreeModAPI

variable {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {cR : CommRingData R}

def coeff (a : α) : FreeMod R α cR → R :=
  Quotient.lift (fun l => rawCoeff cR l a) (fun _ _ h => h a)

lemma freeMod_ext {x y : FreeMod R α cR} (h : ∀ a, coeff a x = coeff a y) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

lemma coeff_zero (a : α) : coeff a (FreeMod.zero : FreeMod R α cR) = cR.zero := rfl

lemma coeff_single (a b : α) (r : R) :
    coeff a (FreeMod.single (cR := cR) b r) = if b = a then r else cR.zero := by
  change rawCoeff cR [(b, r)] a = _
  dsimp only [rawCoeff, List.foldr_cons, List.foldr_nil]
  split
  · exact ring_add_zero cR r
  · rfl

lemma rawCoeff_append (u v : List (α × R)) (a : α) :
    rawCoeff cR (u ++ v) a = cR.add (rawCoeff cR u a) (rawCoeff cR v a) := by
  induction u with
  | nil => simp [rawCoeff, cR.zero_add]
  | cons p t ih =>
    simp only [List.cons_append, rawCoeff, List.foldr_cons] at ih ⊢
    split
    · rw [ih, cR.add_assoc]
    · exact ih

lemma coeff_add (a : α) (x y : FreeMod R α cR) :
    coeff a (FreeMod.add x y) = cR.add (coeff a x) (coeff a y) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact rawCoeff_append _ _ a

lemma rawCoeff_map_mul (r : R) (u : List (α × R)) (a : α) :
    rawCoeff cR (u.map fun p => (p.1, cR.mul r p.2)) a = cR.mul r (rawCoeff cR u a) := by
  induction u with
  | nil => simp [rawCoeff, ring_mul_zero]
  | cons p t ih =>
    simp only [List.map_cons, rawCoeff, List.foldr_cons] at ih ⊢
    split
    · rw [ih, cR.left_distrib]
    · exact ih

lemma coeff_smul (a : α) (r : R) (x : FreeMod R α cR) :
    coeff a (FreeMod.smul r x) = cR.mul r (coeff a x) := by
  induction x using Quotient.inductionOn
  exact rawCoeff_map_mul r _ a

lemma fm_add_assoc (x y z : FreeMod R α cR) :
    FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z) := by
  apply freeMod_ext
  intro a
  simp only [coeff_add, cR.add_assoc]

lemma fm_zero_add (x : FreeMod R α cR) : FreeMod.add FreeMod.zero x = x := by
  apply freeMod_ext
  intro a
  simp only [coeff_add, coeff_zero, cR.zero_add]

lemma fm_add_zero (x : FreeMod R α cR) : FreeMod.add x FreeMod.zero = x := by
  apply freeMod_ext
  intro a
  simp only [coeff_add, coeff_zero, ring_add_zero]

lemma fm_add_comm (x y : FreeMod R α cR) : FreeMod.add x y = FreeMod.add y x := by
  apply freeMod_ext
  intro a
  simp only [coeff_add, cR.add_comm]

lemma fm_smul_add (r : R) (x y : FreeMod R α cR) :
    FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y) := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, coeff_add, cR.left_distrib]

lemma fm_add_smul (r s : R) (x : FreeMod R α cR) :
    FreeMod.smul (cR.add r s) x = FreeMod.add (FreeMod.smul r x) (FreeMod.smul s x) := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, coeff_add, ring_right_distrib]

lemma fm_smul_smul (r s : R) (x : FreeMod R α cR) :
    FreeMod.smul r (FreeMod.smul s x) = FreeMod.smul (cR.mul r s) x := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, cR.mul_assoc]

lemma fm_one_smul (x : FreeMod R α cR) : FreeMod.smul cR.one x = x := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, cR.one_mul]

lemma fm_zero_smul (x : FreeMod R α cR) : FreeMod.smul cR.zero x = FreeMod.zero := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, coeff_zero, ring_zero_mul]

lemma fm_smul_zero (r : R) : FreeMod.smul r (FreeMod.zero : FreeMod R α cR) = FreeMod.zero := by
  apply freeMod_ext
  intro a
  simp only [coeff_smul, coeff_zero, ring_mul_zero]

lemma fm_single_zero (a : α) : FreeMod.single (cR := cR) a cR.zero = FreeMod.zero := by
  apply freeMod_ext
  intro b
  simp only [coeff_single, coeff_zero, ite_self]

lemma fm_smul_single (r : R) (a : α) (s : R) :
    FreeMod.smul r (FreeMod.single (cR := cR) a s) = FreeMod.single a (cR.mul r s) := by
  apply freeMod_ext
  intro b
  simp only [coeff_smul, coeff_single]
  split
  · rfl
  · exact ring_mul_zero cR r

lemma fm_single_one_smul (r : R) (a : α) :
    FreeMod.smul r (FreeMod.single (cR := cR) a cR.one) = FreeMod.single a r := by
  rw [fm_smul_single, ring_mul_one]

lemma lift_zero (f : α → FreeMod R β cR) : FreeMod.lift f FreeMod.zero = FreeMod.zero := rfl

lemma lift_single (f : α → FreeMod R β cR) (a : α) (r : R) :
    FreeMod.lift f (FreeMod.single a r) = FreeMod.smul r (f a) :=
  fm_add_zero _

lemma lift_single_one (f : α → FreeMod R β cR) (a : α) :
    FreeMod.lift f (FreeMod.single a cR.one) = f a := by
  rw [lift_single, fm_one_smul]

lemma rawLift_append (f : α → FreeMod R β cR) (u v : List (α × R)) :
    (u ++ v).foldr (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero =
      FreeMod.add
        (u.foldr (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero)
        (v.foldr (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero) := by
  induction u with
  | nil => simp [fm_zero_add]
  | cons p t ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih, fm_add_assoc]

lemma lift_add (f : α → FreeMod R β cR) (x y : FreeMod R α cR) :
    FreeMod.lift f (FreeMod.add x y) = FreeMod.add (FreeMod.lift f x) (FreeMod.lift f y) := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact rawLift_append f _ _

lemma rawLift_map_mul (f : α → FreeMod R β cR) (r : R) (u : List (α × R)) :
    (u.map fun p => (p.1, cR.mul r p.2)).foldr
      (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero =
      FreeMod.smul r
        (u.foldr (fun p acc => FreeMod.add (FreeMod.smul p.2 (f p.1)) acc) FreeMod.zero) := by
  induction u with
  | nil => simp [fm_smul_zero]
  | cons p t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, fm_smul_add, fm_smul_smul]

lemma lift_smul (f : α → FreeMod R β cR) (r : R) (x : FreeMod R α cR) :
    FreeMod.lift f (FreeMod.smul r x) = FreeMod.smul r (FreeMod.lift f x) := by
  induction x using Quotient.inductionOn
  exact rawLift_map_mul f r _

lemma lift_linear (f : α → FreeMod R β cR) : IsLinear (FreeMod.lift f) :=
  ⟨lift_add f, lift_smul f⟩

lemma linear_zero {g : FreeMod R α cR → FreeMod R β cR} (hg : IsLinear g) :
    g FreeMod.zero = FreeMod.zero := by
  rw [← fm_zero_smul (cR := cR) FreeMod.zero, hg.2, fm_zero_smul]

lemma linear_eq_lift {g : FreeMod R α cR → FreeMod R β cR} (hg : IsLinear g)
    (x : FreeMod R α cR) :
    g x = FreeMod.lift (fun a => g (FreeMod.single a cR.one)) x := by
  induction x using Quotient.inductionOn with
  | _ l =>
    induction l with
    | nil => exact linear_zero hg
    | cons p t ih =>
      have hcons : Quotient.mk (freeModSetoid cR) (p :: t) =
          FreeMod.add (FreeMod.single p.1 p.2) (Quotient.mk (freeModSetoid cR) t) := rfl
      rw [hcons, hg.1, lift_add, ← fm_single_one_smul p.2 p.1, hg.2, lift_smul, lift_single_one, ih]

lemma linear_ext {g h : FreeMod R α cR → FreeMod R β cR} (hg : IsLinear g) (hh : IsLinear h)
    (hs : ∀ a, g (FreeMod.single a cR.one) = h (FreeMod.single a cR.one))
    (x : FreeMod R α cR) : g x = h x := by
  rw [linear_eq_lift hg x, linear_eq_lift hh x]
  have hfun : (fun a => g (FreeMod.single a cR.one)) = (fun a => h (FreeMod.single a cR.one)) :=
    funext hs
  rw [hfun]

lemma linear_comp {g : FreeMod R β cR → FreeMod R γ cR} {f : FreeMod R α cR → FreeMod R β cR}
    (hg : IsLinear g) (hf : IsLinear f) : IsLinear (fun x => g (f x)) :=
  ⟨fun x y => by dsimp only; rw [hf.1, hg.1], fun r x => by dsimp only; rw [hf.2, hg.2]⟩

def bilift (f : α → β → FreeMod R γ cR)
    (x : FreeMod R α cR) (y : FreeMod R β cR) : FreeMod R γ cR :=
  FreeMod.lift (fun a => FreeMod.lift (fun b => f a b) y) x

lemma bilift_single_one (f : α → β → FreeMod R γ cR) (a : α) (b : β) :
    bilift f (FreeMod.single a cR.one) (FreeMod.single b cR.one) = f a b := by
  simp only [bilift, lift_single_one]

lemma bilift_bilinear (f : α → β → FreeMod R γ cR) : IsBilinear (bilift f) := by
  refine ⟨fun y => lift_linear _, fun x => ⟨?_, ?_⟩⟩
  · intro y₁ y₂
    apply linear_ext (lift_linear _)
    · refine ⟨fun x₁ x₂ => ?_, fun r x' => ?_⟩
      · dsimp only [bilift]
        rw [lift_add, lift_add]
        apply freeMod_ext
        intro c
        simp only [coeff_add, cR.add_assoc]
        congr 1
        rw [← cR.add_assoc,
          cR.add_comm (coeff c (FreeMod.lift (fun a => FreeMod.lift (fun b => f a b) y₁) x₂)),
          cR.add_assoc]
      · dsimp only [bilift]
        rw [lift_smul, lift_smul, ← fm_smul_add]
    · intro a
      simp only [bilift, lift_single_one, lift_add]
  · intro r y
    apply linear_ext (lift_linear _)
    · exact ⟨fun x₁ x₂ => by dsimp only [bilift]; rw [lift_add, fm_smul_add],
        fun s x' => by dsimp only [bilift]; rw [lift_smul, fm_smul_smul, fm_smul_smul, cR.mul_comm r s]⟩
    · intro a
      simp only [bilift, lift_single_one, lift_smul]

lemma bilinear_ext {m₁ m₂ : FreeMod R α cR → FreeMod R β cR → FreeMod R γ cR}
    (hm₁ : IsBilinear m₁) (hm₂ : IsBilinear m₂)
    (hs : ∀ a b, m₁ (FreeMod.single a cR.one) (FreeMod.single b cR.one) =
                 m₂ (FreeMod.single a cR.one) (FreeMod.single b cR.one))
    (x : FreeMod R α cR) (y : FreeMod R β cR) : m₁ x y = m₂ x y := by
  apply linear_ext (hm₁.1 y) (hm₂.1 y)
  intro a
  apply linear_ext (hm₁.2 _) (hm₂.2 _)
  intro b
  exact hs a b

def liftR (f : α → R) (x : FreeMod R α cR) : R :=
  coeff () (FreeMod.lift (fun a => FreeMod.single () (f a)) x)

lemma liftR_zero (f : α → R) : liftR f (FreeMod.zero : FreeMod R α cR) = cR.zero := rfl

lemma liftR_single_one (f : α → R) (a : α) :
    liftR f (FreeMod.single (cR := cR) a cR.one) = f a := by
  simp only [liftR, lift_single_one, coeff_single, ite_true]

lemma liftR_add (f : α → R) (x y : FreeMod R α cR) :
    liftR f (FreeMod.add x y) = cR.add (liftR f x) (liftR f y) := by
  simp only [liftR, lift_add, coeff_add]

lemma liftR_smul (f : α → R) (r : R) (x : FreeMod R α cR) :
    liftR f (FreeMod.smul r x) = cR.mul r (liftR f x) := by
  simp only [liftR, lift_smul, coeff_smul]

def IsLinearR (φ : FreeMod R α cR → R) : Prop :=
  (∀ x y, φ (FreeMod.add x y) = cR.add (φ x) (φ y)) ∧
  (∀ r x, φ (FreeMod.smul r x) = cR.mul r (φ x))

lemma liftR_linearR (f : α → R) : IsLinearR (liftR (cR := cR) f) :=
  ⟨liftR_add f, liftR_smul f⟩

lemma linearR_zero {φ : FreeMod R α cR → R} (hφ : IsLinearR φ) :
    φ FreeMod.zero = cR.zero := by
  rw [← fm_zero_smul (cR := cR) FreeMod.zero, hφ.2, ring_zero_mul]

lemma linearR_eq_liftR {φ : FreeMod R α cR → R} (hφ : IsLinearR φ) (x : FreeMod R α cR) :
    φ x = liftR (fun a => φ (FreeMod.single a cR.one)) x := by
  induction x using Quotient.inductionOn with
  | _ l =>
    induction l with
    | nil => exact linearR_zero hφ
    | cons p t ih =>
      have hcons : Quotient.mk (freeModSetoid cR) (p :: t) =
          FreeMod.add (FreeMod.single p.1 p.2) (Quotient.mk (freeModSetoid cR) t) := rfl
      rw [hcons, hφ.1, liftR_add, ← fm_single_one_smul p.2 p.1, hφ.2, liftR_smul, liftR_single_one, ih]

lemma linearR_ext {φ ψ : FreeMod R α cR → R} (hφ : IsLinearR φ) (hψ : IsLinearR ψ)
    (hs : ∀ a, φ (FreeMod.single a cR.one) = ψ (FreeMod.single a cR.one))
    (x : FreeMod R α cR) : φ x = ψ x := by
  rw [linearR_eq_liftR hφ x, linearR_eq_liftR hψ x]
  have hfun : (fun a => φ (FreeMod.single a cR.one)) = (fun a => ψ (FreeMod.single a cR.one)) :=
    funext hs
  rw [hfun]

lemma linearR_comp {φ : FreeMod R β cR → R} {f : FreeMod R α cR → FreeMod R β cR}
    (hφ : IsLinearR φ) (hf : IsLinear f) : IsLinearR (fun x => φ (f x)) :=
  ⟨fun x y => by dsimp only; rw [hf.1, hφ.1], fun r x => by dsimp only; rw [hf.2, hφ.2]⟩

end FreeModAPI

section TensorOps

variable {R α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable {cR : CommRingData R}

lemma tensor_single_one (a : α) (b : β) :
    FreeMod.tensor (FreeMod.single (cR := cR) a cR.one) (FreeMod.single (cR := cR) b cR.one) =
      FreeMod.single (a, b) cR.one := by
  simp only [FreeMod.tensor, lift_single_one]

lemma tensor_bilinear : IsBilinear (FreeMod.tensor (R := R) (α := α) (β := β) (cR := cR)) :=
  bilift_bilinear _

lemma mapLeft_linear (f : FreeMod R α cR → FreeMod R β cR) :
    IsLinear (FreeMod.mapLeft (γ := γ) f) :=
  lift_linear _

lemma mapLeft_tensor (f : FreeMod R α cR → FreeMod R β cR) (hf : IsLinear f)
    (x : FreeMod R α cR) (y : FreeMod R γ cR) :
    FreeMod.mapLeft f (FreeMod.tensor x y) = FreeMod.tensor (f x) y := by
  apply bilinear_ext
    (m₁ := fun x y => FreeMod.mapLeft f (FreeMod.tensor x y))
    (m₂ := fun x y => FreeMod.tensor (f x) y)
  · exact ⟨fun y => linear_comp (mapLeft_linear f) (tensor_bilinear.1 y),
      fun x => linear_comp (mapLeft_linear f) (tensor_bilinear.2 x)⟩
  · exact ⟨fun y => linear_comp (tensor_bilinear.1 y) hf,
      fun x => tensor_bilinear.2 (f x)⟩
  · intro a b
    rw [tensor_single_one]
    simp only [FreeMod.mapLeft, lift_single_one]

lemma mapRight_linear (f : FreeMod R β cR → FreeMod R γ cR) :
    IsLinear (FreeMod.mapRight (α := α) f) :=
  lift_linear _

lemma mapRight_tensor (f : FreeMod R β cR → FreeMod R γ cR) (hf : IsLinear f)
    (x : FreeMod R α cR) (y : FreeMod R β cR) :
    FreeMod.mapRight f (FreeMod.tensor x y) = FreeMod.tensor x (f y) := by
  apply bilinear_ext
    (m₁ := fun x y => FreeMod.mapRight f (FreeMod.tensor x y))
    (m₂ := fun x y => FreeMod.tensor x (f y))
  · exact ⟨fun y => linear_comp (mapRight_linear f) (tensor_bilinear.1 y),
      fun x => linear_comp (mapRight_linear f) (tensor_bilinear.2 x)⟩
  · exact ⟨fun y => tensor_bilinear.1 (f y),
      fun x => linear_comp (tensor_bilinear.2 x) hf⟩
  · intro a b
    rw [tensor_single_one]
    simp only [FreeMod.mapRight, lift_single_one]

lemma reassoc_linear :
    IsLinear (FreeMod.reassoc (R := R) (α := α) (β := β) (γ := γ) (cR := cR)) :=
  lift_linear _

lemma reassoc_tensor (x : FreeMod R α cR) (y : FreeMod R β cR) (z : FreeMod R γ cR) :
    FreeMod.reassoc (FreeMod.tensor (FreeMod.tensor x y) z) =
      FreeMod.tensor x (FreeMod.tensor y z) := by
  apply linear_ext (g := fun x => FreeMod.reassoc (FreeMod.tensor (FreeMod.tensor x y) z))
    (h := fun x => FreeMod.tensor x (FreeMod.tensor y z))
  · exact linear_comp reassoc_linear (linear_comp (tensor_bilinear.1 z) (tensor_bilinear.1 y))
  · exact tensor_bilinear.1 _
  · intro a
    apply linear_ext (g := fun y => FreeMod.reassoc (FreeMod.tensor (FreeMod.tensor (FreeMod.single a cR.one) y) z))
      (h := fun y => FreeMod.tensor (FreeMod.single a cR.one) (FreeMod.tensor y z))
    · exact linear_comp reassoc_linear (linear_comp (tensor_bilinear.1 z) (tensor_bilinear.2 _))
    · exact linear_comp (tensor_bilinear.2 _) (tensor_bilinear.1 z)
    · intro b
      apply linear_ext (g := fun z => FreeMod.reassoc (FreeMod.tensor (FreeMod.tensor (FreeMod.single a cR.one) (FreeMod.single b cR.one)) z))
        (h := fun z => FreeMod.tensor (FreeMod.single a cR.one) (FreeMod.tensor (FreeMod.single b cR.one) z))
      · exact linear_comp reassoc_linear (tensor_bilinear.2 _)
      · exact linear_comp (tensor_bilinear.2 _) (tensor_bilinear.2 _)
      · intro c
        simp only [tensor_single_one, FreeMod.reassoc, lift_single_one]

lemma counitLeft_linear (ε : FreeMod R α cR → R) :
    IsLinear (FreeMod.counitLeft (β := β) ε) :=
  lift_linear _

lemma counitLeft_tensor (ε : FreeMod R α cR → R) (hε : IsLinearR ε)
    (x : FreeMod R α cR) (y : FreeMod R β cR) :
    FreeMod.counitLeft ε (FreeMod.tensor x y) = FreeMod.smul (ε x) y := by
  apply bilinear_ext
    (m₁ := fun x y => FreeMod.counitLeft ε (FreeMod.tensor x y))
    (m₂ := fun x y => FreeMod.smul (ε x) y)
  · exact ⟨fun y => linear_comp (counitLeft_linear ε) (tensor_bilinear.1 y),
      fun x => linear_comp (counitLeft_linear ε) (tensor_bilinear.2 x)⟩
  · exact ⟨fun y => ⟨fun x₁ x₂ => by dsimp only; rw [hε.1, fm_add_smul],
        fun r x' => by dsimp only; rw [hε.2, ← fm_smul_smul]⟩,
      fun x => ⟨fun y₁ y₂ => by dsimp only; rw [fm_smul_add _ y₁ y₂],
        fun r y' => by dsimp only; rw [fm_smul_smul, cR.mul_comm (ε x) r, ← fm_smul_smul]⟩⟩
  · intro a b
    rw [tensor_single_one]
    simp only [FreeMod.counitLeft, lift_single_one, fm_single_one_smul]

lemma counitRight_linear (ε : FreeMod R β cR → R) :
    IsLinear (FreeMod.counitRight (α := α) ε) :=
  lift_linear _

lemma counitRight_tensor (ε : FreeMod R β cR → R) (hε : IsLinearR ε)
    (x : FreeMod R α cR) (y : FreeMod R β cR) :
    FreeMod.counitRight ε (FreeMod.tensor x y) = FreeMod.smul (ε y) x := by
  apply bilinear_ext
    (m₁ := fun x y => FreeMod.counitRight ε (FreeMod.tensor x y))
    (m₂ := fun x y => FreeMod.smul (ε y) x)
  · exact ⟨fun y => linear_comp (counitRight_linear ε) (tensor_bilinear.1 y),
      fun x => linear_comp (counitRight_linear ε) (tensor_bilinear.2 x)⟩
  · exact ⟨fun y => ⟨fun x₁ x₂ => by dsimp only; rw [fm_smul_add _ x₁ x₂],
        fun r x' => by dsimp only; rw [fm_smul_smul, cR.mul_comm (ε y) r, ← fm_smul_smul]⟩,
      fun x => ⟨fun y₁ y₂ => by dsimp only; rw [hε.1, fm_add_smul],
        fun r y' => by dsimp only; rw [hε.2, ← fm_smul_smul]⟩⟩
  · intro a b
    rw [tensor_single_one]
    simp only [FreeMod.counitRight, lift_single_one, fm_single_one_smul]

def tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (u v : FreeMod R (α × β) cR) : FreeMod R (α × β) cR :=
  bilift (fun p q =>
    FreeMod.tensor
      (mulA (FreeMod.single p.1 cR.one) (FreeMod.single q.1 cR.one))
      (mulB (FreeMod.single p.2 cR.one) (FreeMod.single q.2 cR.one))) u v

lemma tensorMul2_bilinear
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR) :
    IsBilinear (tensorMul2 mulA mulB) :=
  bilift_bilinear _

lemma tensorMul2_tensor
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB)
    (a₁ a₂ : FreeMod R α cR) (b₁ b₂ : FreeMod R β cR) :
    tensorMul2 mulA mulB (FreeMod.tensor a₁ b₁) (FreeMod.tensor a₂ b₂) =
      FreeMod.tensor (mulA a₁ a₂) (mulB b₁ b₂) := by
  apply linear_ext (g := fun a₁ => tensorMul2 mulA mulB (FreeMod.tensor a₁ b₁) (FreeMod.tensor a₂ b₂))
    (h := fun a₁ => FreeMod.tensor (mulA a₁ a₂) (mulB b₁ b₂))
  · exact linear_comp ((tensorMul2_bilinear mulA mulB).1 _) (tensor_bilinear.1 b₁)
  · exact linear_comp (tensor_bilinear.1 _) (hmA.1 a₂)
  · intro x₁
    apply linear_ext (g := fun b₁ => tensorMul2 mulA mulB (FreeMod.tensor (FreeMod.single x₁ cR.one) b₁) (FreeMod.tensor a₂ b₂))
      (h := fun b₁ => FreeMod.tensor (mulA (FreeMod.single x₁ cR.one) a₂) (mulB b₁ b₂))
    · exact linear_comp ((tensorMul2_bilinear mulA mulB).1 _) (tensor_bilinear.2 _)
    · exact linear_comp (tensor_bilinear.2 _) (hmB.1 b₂)
    · intro y₁
      apply linear_ext (g := fun a₂ => tensorMul2 mulA mulB (FreeMod.tensor (FreeMod.single x₁ cR.one) (FreeMod.single y₁ cR.one)) (FreeMod.tensor a₂ b₂))
        (h := fun a₂ => FreeMod.tensor (mulA (FreeMod.single x₁ cR.one) a₂) (mulB (FreeMod.single y₁ cR.one) b₂))
      · exact linear_comp ((tensorMul2_bilinear mulA mulB).2 _) (tensor_bilinear.1 b₂)
      · exact linear_comp (tensor_bilinear.1 _) (hmA.2 _)
      · intro x₂
        apply linear_ext (g := fun b₂ => tensorMul2 mulA mulB (FreeMod.tensor (FreeMod.single x₁ cR.one) (FreeMod.single y₁ cR.one)) (FreeMod.tensor (FreeMod.single x₂ cR.one) b₂))
          (h := fun b₂ => FreeMod.tensor (mulA (FreeMod.single x₁ cR.one) (FreeMod.single x₂ cR.one)) (mulB (FreeMod.single y₁ cR.one) b₂))
        · exact linear_comp ((tensorMul2_bilinear mulA mulB).2 _) (tensor_bilinear.2 _)
        · exact linear_comp (tensor_bilinear.2 _) (hmB.2 _)
        · intro y₂
          simp only [tensor_single_one, tensorMul2, bilift_single_one]

lemma tensorMul2_assoc
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB)
    (haA : ∀ x y z, mulA (mulA x y) z = mulA x (mulA y z))
    (haB : ∀ x y z, mulB (mulB x y) z = mulB x (mulB y z))
    (u v w : FreeMod R (α × β) cR) :
    tensorMul2 mulA mulB (tensorMul2 mulA mulB u v) w =
      tensorMul2 mulA mulB u (tensorMul2 mulA mulB v w) := by
  apply linear_ext (g := fun u => tensorMul2 mulA mulB (tensorMul2 mulA mulB u v) w)
    (h := fun u => tensorMul2 mulA mulB u (tensorMul2 mulA mulB v w))
  · exact linear_comp ((tensorMul2_bilinear mulA mulB).1 w) ((tensorMul2_bilinear mulA mulB).1 v)
  · exact (tensorMul2_bilinear mulA mulB).1 _
  · intro p₁
    apply linear_ext (g := fun v => tensorMul2 mulA mulB (tensorMul2 mulA mulB (FreeMod.single p₁ cR.one) v) w)
      (h := fun v => tensorMul2 mulA mulB (FreeMod.single p₁ cR.one) (tensorMul2 mulA mulB v w))
    · exact linear_comp ((tensorMul2_bilinear mulA mulB).1 w) ((tensorMul2_bilinear mulA mulB).2 _)
    · exact linear_comp ((tensorMul2_bilinear mulA mulB).2 _) ((tensorMul2_bilinear mulA mulB).1 w)
    · intro p₂
      apply linear_ext (g := fun w => tensorMul2 mulA mulB (tensorMul2 mulA mulB (FreeMod.single p₁ cR.one) (FreeMod.single p₂ cR.one)) w)
        (h := fun w => tensorMul2 mulA mulB (FreeMod.single p₁ cR.one) (tensorMul2 mulA mulB (FreeMod.single p₂ cR.one) w))
      · exact (tensorMul2_bilinear mulA mulB).2 _
      · exact linear_comp ((tensorMul2_bilinear mulA mulB).2 _) ((tensorMul2_bilinear mulA mulB).2 _)
      · intro p₃
        rw [← tensor_single_one p₁.1 p₁.2, ← tensor_single_one p₂.1 p₂.2, ← tensor_single_one p₃.1 p₃.2]
        simp only [tensorMul2_tensor mulA mulB hmA hmB, haA, haB]

lemma tensorMul2_one_mul
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB)
    (oneA : FreeMod R α cR) (oneB : FreeMod R β cR)
    (hoA : ∀ x, mulA oneA x = x) (hoB : ∀ y, mulB oneB y = y)
    (u : FreeMod R (α × β) cR) :
    tensorMul2 mulA mulB (FreeMod.tensor oneA oneB) u = u := by
  apply linear_ext ((tensorMul2_bilinear mulA mulB).2 _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  rw [← tensor_single_one p.1 p.2, tensorMul2_tensor mulA mulB hmA hmB, hoA, hoB]

lemma tensorMul2_mul_one
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB)
    (oneA : FreeMod R α cR) (oneB : FreeMod R β cR)
    (hoA : ∀ x, mulA x oneA = x) (hoB : ∀ y, mulB y oneB = y)
    (u : FreeMod R (α × β) cR) :
    tensorMul2 mulA mulB u (FreeMod.tensor oneA oneB) = u := by
  apply linear_ext ((tensorMul2_bilinear mulA mulB).1 _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  rw [← tensor_single_one p.1 p.2, tensorMul2_tensor mulA mulB hmA hmB, hoA, hoB]

lemma mapLeft_tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (mulC : FreeMod R γ cR → FreeMod R γ cR → FreeMod R γ cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB) (hmC : IsBilinear mulC)
    (f : FreeMod R α cR → FreeMod R β cR) (hf_lin : IsLinear f)
    (hf_mul : ∀ x y, f (mulA x y) = mulB (f x) (f y))
    (u v : FreeMod R (α × γ) cR) :
    FreeMod.mapLeft f (tensorMul2 mulA mulC u v) =
      tensorMul2 mulB mulC (FreeMod.mapLeft f u) (FreeMod.mapLeft f v) := by
  apply bilinear_ext
    (m₁ := fun u v => FreeMod.mapLeft f (tensorMul2 mulA mulC u v))
    (m₂ := fun u v => tensorMul2 mulB mulC (FreeMod.mapLeft f u) (FreeMod.mapLeft f v))
  · exact ⟨fun v => linear_comp (mapLeft_linear f) ((tensorMul2_bilinear mulA mulC).1 v),
      fun u => linear_comp (mapLeft_linear f) ((tensorMul2_bilinear mulA mulC).2 u)⟩
  · exact ⟨fun v => linear_comp ((tensorMul2_bilinear mulB mulC).1 _) (mapLeft_linear f),
      fun u => linear_comp ((tensorMul2_bilinear mulB mulC).2 _) (mapLeft_linear f)⟩
  · intro p q
    rw [← tensor_single_one p.1 p.2, ← tensor_single_one q.1 q.2]
    rw [tensorMul2_tensor mulA mulC hmA hmC, mapLeft_tensor f hf_lin,
      mapLeft_tensor f hf_lin, mapLeft_tensor f hf_lin,
      tensorMul2_tensor mulB mulC hmB hmC, hf_mul]

lemma mapRight_tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (mulC : FreeMod R γ cR → FreeMod R γ cR → FreeMod R γ cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB) (hmC : IsBilinear mulC)
    (f : FreeMod R β cR → FreeMod R γ cR) (hf_lin : IsLinear f)
    (hf_mul : ∀ x y, f (mulB x y) = mulC (f x) (f y))
    (u v : FreeMod R (α × β) cR) :
    FreeMod.mapRight f (tensorMul2 mulA mulB u v) =
      tensorMul2 mulA mulC (FreeMod.mapRight f u) (FreeMod.mapRight f v) := by
  apply bilinear_ext
    (m₁ := fun u v => FreeMod.mapRight f (tensorMul2 mulA mulB u v))
    (m₂ := fun u v => tensorMul2 mulA mulC (FreeMod.mapRight f u) (FreeMod.mapRight f v))
  · exact ⟨fun v => linear_comp (mapRight_linear f) ((tensorMul2_bilinear mulA mulB).1 v),
      fun u => linear_comp (mapRight_linear f) ((tensorMul2_bilinear mulA mulB).2 u)⟩
  · exact ⟨fun v => linear_comp ((tensorMul2_bilinear mulA mulC).1 _) (mapRight_linear f),
      fun u => linear_comp ((tensorMul2_bilinear mulA mulC).2 _) (mapRight_linear f)⟩
  · intro p q
    rw [← tensor_single_one p.1 p.2, ← tensor_single_one q.1 q.2]
    rw [tensorMul2_tensor mulA mulB hmA hmB, mapRight_tensor f hf_lin,
      mapRight_tensor f hf_lin, mapRight_tensor f hf_lin,
      tensorMul2_tensor mulA mulC hmA hmC, hf_mul]

lemma reassoc_tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (mulB : FreeMod R β cR → FreeMod R β cR → FreeMod R β cR)
    (mulC : FreeMod R γ cR → FreeMod R γ cR → FreeMod R γ cR)
    (hmA : IsBilinear mulA) (hmB : IsBilinear mulB) (hmC : IsBilinear mulC)
    (u v : FreeMod R ((α × β) × γ) cR) :
    FreeMod.reassoc (tensorMul2 (tensorMul2 mulA mulB) mulC u v) =
      tensorMul2 mulA (tensorMul2 mulB mulC) (FreeMod.reassoc u) (FreeMod.reassoc v) := by
  apply bilinear_ext
    (m₁ := fun u v => FreeMod.reassoc (tensorMul2 (tensorMul2 mulA mulB) mulC u v))
    (m₂ := fun u v => tensorMul2 mulA (tensorMul2 mulB mulC) (FreeMod.reassoc u) (FreeMod.reassoc v))
  · exact ⟨fun v => linear_comp reassoc_linear ((tensorMul2_bilinear _ _).1 v),
      fun u => linear_comp reassoc_linear ((tensorMul2_bilinear _ _).2 u)⟩
  · exact ⟨fun v => linear_comp ((tensorMul2_bilinear _ _).1 _) reassoc_linear,
      fun u => linear_comp ((tensorMul2_bilinear _ _).2 _) reassoc_linear⟩
  · intro p q
    rw [← tensor_single_one p.1 p.2, ← tensor_single_one p.1.1 p.1.2,
      ← tensor_single_one q.1 q.2, ← tensor_single_one q.1.1 q.1.2]
    rw [tensorMul2_tensor (tensorMul2 mulA mulB) mulC (tensorMul2_bilinear mulA mulB) hmC,
      tensorMul2_tensor mulA mulB hmA hmB,
      reassoc_tensor, reassoc_tensor, reassoc_tensor,
      tensorMul2_tensor mulA (tensorMul2 mulB mulC) hmA (tensorMul2_bilinear mulB mulC),
      tensorMul2_tensor mulB mulC hmB hmC]

lemma counitLeft_tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (hmA : IsBilinear mulA)
    (ε : FreeMod R α cR → R) (hε_lin : IsLinearR ε)
    (hε_mul : ∀ x y, ε (mulA x y) = cR.mul (ε x) (ε y))
    (u v : FreeMod R (α × α) cR) :
    FreeMod.counitLeft ε (tensorMul2 mulA mulA u v) =
      mulA (FreeMod.counitLeft ε u) (FreeMod.counitLeft ε v) := by
  apply bilinear_ext
    (m₁ := fun u v => FreeMod.counitLeft ε (tensorMul2 mulA mulA u v))
    (m₂ := fun u v => mulA (FreeMod.counitLeft ε u) (FreeMod.counitLeft ε v))
  · exact ⟨fun v => linear_comp (counitLeft_linear ε) ((tensorMul2_bilinear mulA mulA).1 v),
      fun u => linear_comp (counitLeft_linear ε) ((tensorMul2_bilinear mulA mulA).2 u)⟩
  · exact ⟨fun v => linear_comp (hmA.1 _) (counitLeft_linear ε),
      fun u => linear_comp (hmA.2 _) (counitLeft_linear ε)⟩
  · intro p q
    have hm1 : ∀ y r x, mulA (FreeMod.smul r x) y = FreeMod.smul r (mulA x y) :=
      fun y r x => (hmA.1 y).2 r x
    have hm2 : ∀ x r y, mulA x (FreeMod.smul r y) = FreeMod.smul r (mulA x y) :=
      fun x r y => (hmA.2 x).2 r y
    rw [← tensor_single_one p.1 p.2, ← tensor_single_one q.1 q.2]
    rw [tensorMul2_tensor mulA mulA hmA hmA, counitLeft_tensor ε hε_lin,
      counitLeft_tensor ε hε_lin, counitLeft_tensor ε hε_lin,
      hε_mul, hm1, hm2, fm_smul_smul]

lemma counitRight_tensorMul2
    (mulA : FreeMod R α cR → FreeMod R α cR → FreeMod R α cR)
    (hmA : IsBilinear mulA)
    (ε : FreeMod R α cR → R) (hε_lin : IsLinearR ε)
    (hε_mul : ∀ x y, ε (mulA x y) = cR.mul (ε x) (ε y))
    (u v : FreeMod R (α × α) cR) :
    FreeMod.counitRight ε (tensorMul2 mulA mulA u v) =
      mulA (FreeMod.counitRight ε u) (FreeMod.counitRight ε v) := by
  apply bilinear_ext
    (m₁ := fun u v => FreeMod.counitRight ε (tensorMul2 mulA mulA u v))
    (m₂ := fun u v => mulA (FreeMod.counitRight ε u) (FreeMod.counitRight ε v))
  · exact ⟨fun v => linear_comp (counitRight_linear ε) ((tensorMul2_bilinear mulA mulA).1 v),
      fun u => linear_comp (counitRight_linear ε) ((tensorMul2_bilinear mulA mulA).2 u)⟩
  · exact ⟨fun v => linear_comp (hmA.1 _) (counitRight_linear ε),
      fun u => linear_comp (hmA.2 _) (counitRight_linear ε)⟩
  · intro p q
    have hm1 : ∀ y r x, mulA (FreeMod.smul r x) y = FreeMod.smul r (mulA x y) :=
      fun y r x => (hmA.1 y).2 r x
    have hm2 : ∀ x r y, mulA x (FreeMod.smul r y) = FreeMod.smul r (mulA x y) :=
      fun x r y => (hmA.2 x).2 r y
    rw [← tensor_single_one p.1 p.2, ← tensor_single_one q.1 q.2]
    rw [tensorMul2_tensor mulA mulA hmA hmA, counitRight_tensor ε hε_lin,
      counitRight_tensor ε hε_lin, counitRight_tensor ε hε_lin,
      hε_mul, hm1, hm2, fm_smul_smul]

end TensorOps

section FinSumOps

variable {R α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable {cR : CommRingData R}

def listSum (l : List γ) (f : γ → FreeMod R α cR) : FreeMod R α cR :=
  l.foldr (fun k acc => FreeMod.add (f k) acc) FreeMod.zero

lemma finSum_eq_listSum {n : Nat} (f : Fin n → FreeMod R α cR) :
    FreeMod.finSum f = listSum (List.finRange n) f := rfl

lemma listSum_congr (l : List γ) {f g : γ → FreeMod R α cR} (h : ∀ k, f k = g k) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum, List.foldr_cons] at ih ⊢
    rw [h a, ih]

lemma listSum_zero (l : List γ) :
    listSum l (fun _ => (FreeMod.zero : FreeMod R α cR)) = FreeMod.zero := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [listSum, List.foldr_cons] at ih ⊢
    rw [ih, fm_zero_add]

lemma listSum_add (l : List γ) (f g : γ → FreeMod R α cR) :
    listSum l (fun k => FreeMod.add (f k) (g k)) =
      FreeMod.add (listSum l f) (listSum l g) := by
  induction l with
  | nil => exact (fm_zero_add _).symm
  | cons a t ih =>
    simp only [listSum, List.foldr_cons] at ih ⊢
    rw [ih]
    rw [fm_add_assoc, ← fm_add_assoc (g a), fm_add_comm (g a),
        fm_add_assoc, ← fm_add_assoc (f a)]

lemma listSum_comm (l₁ : List γ) (l₂ : List β) (f : γ → β → FreeMod R α cR) :
    listSum l₁ (fun i => listSum l₂ (fun j => f i j)) =
      listSum l₂ (fun j => listSum l₁ (fun i => f i j)) := by
  induction l₁ with
  | nil => exact (listSum_zero l₂).symm
  | cons a t ih =>
    change FreeMod.add (listSum l₂ (fun j => f a j))
        (listSum t (fun i => listSum l₂ (fun j => f i j))) =
      listSum l₂ (fun j => FreeMod.add (f a j) (listSum t (fun i => f i j)))
    rw [ih]
    exact (listSum_add l₂ (fun j => f a j) (fun j => listSum t (fun i => f i j))).symm

lemma linear_listSum {g : FreeMod R α cR → FreeMod R β cR} (hg : IsLinear g)
    (l : List γ) (f : γ → FreeMod R α cR) :
    g (listSum l f) = listSum l (fun k => g (f k)) := by
  induction l with
  | nil => exact linear_zero hg
  | cons a t ih =>
    simp only [listSum, List.foldr_cons] at ih ⊢
    rw [hg.1, ih]

lemma listSum_ite_eq_zero (l : List γ) (a : γ) (ha : a ∉ l)
    (f : γ → FreeMod R α cR) :
    listSum l (fun k => if k = a then f k else FreeMod.zero) = FreeMod.zero := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hba : b ≠ a := fun h => ha (by subst h; exact List.mem_cons_self)
    have hnot : a ∉ t := fun h => ha (List.mem_cons_of_mem b h)
    change FreeMod.add (if b = a then f b else FreeMod.zero)
      (listSum t (fun k => if k = a then f k else FreeMod.zero)) = FreeMod.zero
    rw [if_neg hba, ih hnot, fm_zero_add]

lemma listSum_ite_eq (l : List γ) (hn : l.Nodup) (r : γ) (hr : r ∈ l)
    (f : γ → FreeMod R α cR) :
    listSum l (fun k => if k = r then f k else FreeMod.zero) = f r := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    simp only [List.nodup_cons] at hn
    simp only [listSum, List.foldr_cons]
    by_cases har : a = r
    · subst har
      have hzero : listSum t (fun k => if k = a then f k else FreeMod.zero) = FreeMod.zero :=
        listSum_ite_eq_zero t a hn.1 f
      change FreeMod.add (if a = a then f a else FreeMod.zero)
        (listSum t (fun k => if k = a then f k else FreeMod.zero)) = f a
      rw [if_pos rfl, hzero, fm_add_zero]
    · have hrt : r ∈ t := (List.mem_cons.mp hr).resolve_left (fun h => har h.symm)
      rw [if_neg har, fm_zero_add]
      exact ih hn.2 hrt

lemma finSum_congr {n : Nat} {f g : Fin n → FreeMod R α cR} (h : ∀ k, f k = g k) :
    FreeMod.finSum f = FreeMod.finSum g :=
  listSum_congr (List.finRange n) h

lemma finSum_add {n : Nat} (f g : Fin n → FreeMod R α cR) :
    FreeMod.finSum (fun k => FreeMod.add (f k) (g k)) =
      FreeMod.add (FreeMod.finSum f) (FreeMod.finSum g) :=
  listSum_add (List.finRange n) f g

lemma finSum_comm {n m : Nat} (f : Fin n → Fin m → FreeMod R α cR) :
    FreeMod.finSum (fun i => FreeMod.finSum (fun j => f i j)) =
      FreeMod.finSum (fun j => FreeMod.finSum (fun i => f i j)) :=
  listSum_comm (List.finRange n) (List.finRange m) f

lemma linear_finSum {g : FreeMod R α cR → FreeMod R β cR} (hg : IsLinear g)
    {n : Nat} (f : Fin n → FreeMod R α cR) :
    g (FreeMod.finSum f) = FreeMod.finSum (fun k => g (f k)) :=
  linear_listSum hg (List.finRange n) f

lemma finSum_ite_eq {n : Nat} (r : Fin n) (f : Fin n → FreeMod R α cR) :
    FreeMod.finSum (fun k => if k = r then f k else FreeMod.zero) = f r :=
  listSum_ite_eq (List.finRange n) (List.nodup_finRange n) r (List.mem_finRange r) f

end FinSumOps

section CrossMonoid

def crossOne {n : Nat} (e : Fin n × Fin n) : WordV n → WordV n × (Fin n × Fin n)
  | [] => ([], e)
  | r :: u =>
    let p := crossOne (r, e.2) u
    (e.1 :: p.1, p.2)

def crossWord {n : Nat} : WordE n → WordV n → WordV n × WordE n
  | [], u => (u, [])
  | e :: h, u =>
    let q := crossWord h u
    let p := crossOne e q.1
    (p.1, p.2 :: q.2)

def mulM {n : Nat} (p q : CrossBasis n) : CrossBasis n :=
  let c := crossWord p.2 q.1
  (p.1 ++ c.1, c.2 ++ q.2)

lemma crossOne_length {n : Nat} (e : Fin n × Fin n) (u : WordV n) :
    (crossOne e u).1.length = u.length := by
  induction u generalizing e with
  | nil => rfl
  | cons r u ih => simp only [crossOne, List.length_cons, ih]

lemma crossWord_length {n : Nat} (h : WordE n) (u : WordV n) :
    (crossWord h u).1.length = u.length := by
  induction h generalizing u with
  | nil => rfl
  | cons e h ih => simp only [crossWord, crossOne_length, ih]

lemma crossOne_append {n : Nat} (e : Fin n × Fin n) (u₁ u₂ : WordV n) :
    crossOne e (u₁ ++ u₂) =
      ((crossOne e u₁).1 ++ (crossOne (crossOne e u₁).2 u₂).1,
       (crossOne (crossOne e u₁).2 u₂).2) := by
  induction u₁ generalizing e with
  | nil => rfl
  | cons r u₁ ih => simp only [List.cons_append, crossOne, ih]

lemma crossWord_append_v {n : Nat} (h : WordE n) (u₁ u₂ : WordV n) :
    crossWord h (u₁ ++ u₂) =
      ((crossWord h u₁).1 ++ (crossWord (crossWord h u₁).2 u₂).1,
       (crossWord (crossWord h u₁).2 u₂).2) := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [crossWord, ih, crossOne_append]

lemma crossWord_append_e {n : Nat} (h₁ h₂ : WordE n) (u : WordV n) :
    crossWord (h₁ ++ h₂) u =
      ((crossWord h₁ (crossWord h₂ u).1).1,
       (crossWord h₁ (crossWord h₂ u).1).2 ++ (crossWord h₂ u).2) := by
  induction h₁ with
  | nil => rfl
  | cons e h₁ ih =>
    simp only [List.cons_append, crossWord, ih]

lemma crossWord_nil_e {n : Nat} (h : WordE n) : crossWord h [] = ([], h) := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [crossWord, ih, crossOne]

lemma mulM_one_left {n : Nat} (p : CrossBasis n) : mulM ([], []) p = p := by
  cases p; rfl

lemma mulM_one_right {n : Nat} (p : CrossBasis n) : mulM p ([], []) = p := by
  cases p with
  | mk u h => simp only [mulM, crossWord_nil_e, List.append_nil]

lemma mulM_assoc {n : Nat} (p q r : CrossBasis n) :
    mulM (mulM p q) r = mulM p (mulM q r) := by
  cases p with | mk u₁ h₁ =>
  cases q with | mk u₂ h₂ =>
  cases r with | mk u₃ h₃ =>
  simp only [mulM, crossWord_append_e, crossWord_append_v, List.append_assoc]

end CrossMonoid

section BialgebraConstructions

variable {R : Type} (cR : CommRingData R) {n : Nat}

def bMul : FreeMod R (CrossBasis n) cR → FreeMod R (CrossBasis n) cR → FreeMod R (CrossBasis n) cR :=
  bilift (fun p q => FreeMod.single (mulM p q) cR.one)

lemma bMul_bilinear : IsBilinear (bMul cR (n := n)) :=
  bilift_bilinear _

lemma bMul_basis (u₁ u₂ : WordV n) (h₁ h₂ : WordE n) :
    bMul cR (basisElem cR u₁ h₁) (basisElem cR u₂ h₂) =
      basisElem cR (mulM (u₁, h₁) (u₂, h₂)).1 (mulM (u₁, h₁) (u₂, h₂)).2 := by
  simp only [bMul, basisElem, bilift_single_one]

lemma bMul_assoc (x y z : FreeMod R (CrossBasis n) cR) :
    bMul cR (bMul cR x y) z = bMul cR x (bMul cR y z) := by
  apply linear_ext (g := fun x => bMul cR (bMul cR x y) z)
    (h := fun x => bMul cR x (bMul cR y z))
  · exact linear_comp ((bMul_bilinear cR).1 z) ((bMul_bilinear cR).1 y)
  · exact (bMul_bilinear cR).1 _
  · intro p
    apply linear_ext (g := fun y => bMul cR (bMul cR (FreeMod.single p cR.one) y) z)
      (h := fun y => bMul cR (FreeMod.single p cR.one) (bMul cR y z))
    · exact linear_comp ((bMul_bilinear cR).1 z) ((bMul_bilinear cR).2 _)
    · exact linear_comp ((bMul_bilinear cR).2 _) ((bMul_bilinear cR).1 z)
    · intro q
      apply linear_ext (g := fun z => bMul cR (bMul cR (FreeMod.single p cR.one) (FreeMod.single q cR.one)) z)
        (h := fun z => bMul cR (FreeMod.single p cR.one) (bMul cR (FreeMod.single q cR.one) z))
      · exact (bMul_bilinear cR).2 _
      · exact linear_comp ((bMul_bilinear cR).2 _) ((bMul_bilinear cR).2 _)
      · intro s
        simp only [bMul, bilift_single_one, mulM_assoc]

lemma bOne_mul (x : FreeMod R (CrossBasis n) cR) : bMul cR (unitElem cR n) x = x := by
  apply linear_ext ((bMul_bilinear cR).2 _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  simp only [unitElem, basisElem, bMul, bilift_single_one, mulM_one_left]

lemma bMul_one (x : FreeMod R (CrossBasis n) cR) : bMul cR x (unitElem cR n) = x := by
  apply linear_ext ((bMul_bilinear cR).1 _) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  simp only [unitElem, basisElem, bMul, bilift_single_one, mulM_one_right]

def comulGenV (r : Fin n) : FreeMod R (CrossBasis n × CrossBasis n) cR :=
  FreeMod.add
    (FreeMod.tensor (genV cR r) (unitElem cR n))
    (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR r s) (genV cR s)))

def comulGenE (i j : Fin n) : FreeMod R (CrossBasis n × CrossBasis n) cR :=
  FreeMod.finSum (fun k : Fin n => FreeMod.tensor (genE cR i k) (genE cR k j))

def unitTensor : FreeMod R (CrossBasis n × CrossBasis n) cR :=
  FreeMod.tensor (unitElem cR n) (unitElem cR n)

def bMulT : FreeMod R (CrossBasis n × CrossBasis n) cR →
    FreeMod R (CrossBasis n × CrossBasis n) cR →
    FreeMod R (CrossBasis n × CrossBasis n) cR :=
  tensorMul2 (bMul cR) (bMul cR)

lemma bMulT_eq_tensorMul (u v : FreeMod R (CrossBasis n × CrossBasis n) cR) :
    bMulT cR u v = FreeMod.tensorMul (bMul cR) u v := rfl

lemma bMulT_bilinear : IsBilinear (bMulT cR (n := n)) :=
  tensorMul2_bilinear (bMul cR) (bMul cR)

lemma bMulT_tensor (a₁ a₂ b₁ b₂ : FreeMod R (CrossBasis n) cR) :
    bMulT cR (FreeMod.tensor a₁ b₁) (FreeMod.tensor a₂ b₂) =
      FreeMod.tensor (bMul cR a₁ a₂) (bMul cR b₁ b₂) :=
  tensorMul2_tensor (bMul cR) (bMul cR) (bMul_bilinear cR) (bMul_bilinear cR) a₁ a₂ b₁ b₂

lemma bMulT_assoc (u v w : FreeMod R (CrossBasis n × CrossBasis n) cR) :
    bMulT cR (bMulT cR u v) w = bMulT cR u (bMulT cR v w) :=
  tensorMul2_assoc (bMul cR) (bMul cR) (bMul_bilinear cR) (bMul_bilinear cR)
    (bMul_assoc cR) (bMul_assoc cR) u v w

lemma bMulT_one_mul (u : FreeMod R (CrossBasis n × CrossBasis n) cR) :
    bMulT cR (unitTensor cR) u = u :=
  tensorMul2_one_mul (bMul cR) (bMul cR) (bMul_bilinear cR) (bMul_bilinear cR)
    (unitElem cR n) (unitElem cR n) (bOne_mul cR) (bOne_mul cR) u

lemma bMulT_mul_one (u : FreeMod R (CrossBasis n × CrossBasis n) cR) :
    bMulT cR u (unitTensor cR) = u :=
  tensorMul2_mul_one (bMul cR) (bMul cR) (bMul_bilinear cR) (bMul_bilinear cR)
    (unitElem cR n) (unitElem cR n) (bMul_one cR) (bMul_one cR) u

def comulV : WordV n → FreeMod R (CrossBasis n × CrossBasis n) cR
  | [] => unitTensor cR
  | r :: u => bMulT cR (comulGenV cR r) (comulV u)

def comulE : WordE n → FreeMod R (CrossBasis n × CrossBasis n) cR
  | [] => unitTensor cR
  | e :: h => bMulT cR (comulGenE cR e.1 e.2) (comulE h)

def comulBasis (p : CrossBasis n) : FreeMod R (CrossBasis n × CrossBasis n) cR :=
  bMulT cR (comulV cR p.1) (comulE cR p.2)

def bComul : FreeMod R (CrossBasis n) cR → FreeMod R (CrossBasis n × CrossBasis n) cR :=
  FreeMod.lift (comulBasis cR)

lemma comulV_append (u₁ u₂ : WordV n) :
    comulV cR (u₁ ++ u₂) = bMulT cR (comulV cR u₁) (comulV cR u₂) := by
  induction u₁ with
  | nil => simp only [List.nil_append, comulV, bMulT_one_mul]
  | cons r u₁ ih => simp only [List.cons_append, comulV, ih, bMulT_assoc]

lemma comulE_append (h₁ h₂ : WordE n) :
    comulE cR (h₁ ++ h₂) = bMulT cR (comulE cR h₁) (comulE cR h₂) := by
  induction h₁ with
  | nil => simp only [List.nil_append, comulE, bMulT_one_mul]
  | cons e h₁ ih => simp only [List.cons_append, comulE, ih, bMulT_assoc]

lemma bMul_genE_genV (i j r : Fin n) :
    bMul cR (genE cR i j) (genV cR r) = basisElem cR [i] [(r, j)] := by
  simp only [genE, genV, bMul_basis, mulM, crossWord, crossOne, List.nil_append, List.append_nil]

lemma bMul_genE_genE (i k r s : Fin n) :
    bMul cR (genE cR i k) (genE cR r s) = basisElem cR [] [(i, k), (r, s)] := by
  simp only [genE, bMul_basis, mulM, crossWord, crossOne, List.nil_append, List.singleton_append]

lemma bMul_genV_genE (r i j : Fin n) :
    bMul cR (genV cR r) (genE cR i j) = basisElem cR [r] [(i, j)] := by
  simp only [genV, genE, bMul_basis, mulM, crossWord, List.append_nil, List.nil_append]

lemma comul_cross_gen (i j r : Fin n) :
    bMulT cR (comulGenE cR i j) (comulGenV cR r) =
      bMulT cR (comulGenV cR i) (comulGenE cR r j) := by
  have h1 : bMulT cR (comulGenE cR i j) (FreeMod.tensor (genV cR r) (unitElem cR n)) =
      FreeMod.finSum (fun k : Fin n =>
        FreeMod.tensor (basisElem cR [i] [(r, k)]) (genE cR k j)) := by
    simp only [comulGenE]
    rw [linear_finSum ((bMulT_bilinear cR).1 _)]
    apply finSum_congr
    intro k
    rw [bMulT_tensor, bMul_genE_genV, bMul_one]
  have h2 : bMulT cR (comulGenE cR i j)
      (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR r s) (genV cR s))) =
      FreeMod.finSum (fun k : Fin n => FreeMod.finSum (fun s : Fin n =>
        FreeMod.tensor (basisElem cR [] [(i, k), (r, s)]) (basisElem cR [k] [(s, j)]))) := by
    simp only [comulGenE]
    rw [linear_finSum ((bMulT_bilinear cR).1 _)]
    apply finSum_congr
    intro k
    rw [linear_finSum ((bMulT_bilinear cR).2 _)]
    apply finSum_congr
    intro s
    rw [bMulT_tensor, bMul_genE_genE, bMul_genE_genV]
  have h3 : bMulT cR (FreeMod.tensor (genV cR i) (unitElem cR n)) (comulGenE cR r j) =
      FreeMod.finSum (fun k : Fin n =>
        FreeMod.tensor (basisElem cR [i] [(r, k)]) (genE cR k j)) := by
    simp only [comulGenE]
    rw [linear_finSum ((bMulT_bilinear cR).2 _)]
    apply finSum_congr
    intro k
    rw [bMulT_tensor, bMul_genV_genE, bOne_mul]
  have h4 : bMulT cR
      (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR i s) (genV cR s)))
      (comulGenE cR r j) =
      FreeMod.finSum (fun s : Fin n => FreeMod.finSum (fun k : Fin n =>
        FreeMod.tensor (basisElem cR [] [(i, s), (r, k)]) (basisElem cR [s] [(k, j)]))) := by
    simp only [comulGenE]
    rw [linear_finSum ((bMulT_bilinear cR).1 _)]
    apply finSum_congr
    intro s
    rw [linear_finSum ((bMulT_bilinear cR).2 _)]
    apply finSum_congr
    intro k
    rw [bMulT_tensor, bMul_genE_genE, bMul_genV_genE]
  calc bMulT cR (comulGenE cR i j) (comulGenV cR r)
      = FreeMod.add
          (bMulT cR (comulGenE cR i j) (FreeMod.tensor (genV cR r) (unitElem cR n)))
          (bMulT cR (comulGenE cR i j)
            (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR r s) (genV cR s)))) := by
        simp only [comulGenV, ((bMulT_bilinear cR).2 _).1]
    _ = FreeMod.add
          (FreeMod.finSum (fun k : Fin n =>
            FreeMod.tensor (basisElem cR [i] [(r, k)]) (genE cR k j)))
          (FreeMod.finSum (fun k : Fin n => FreeMod.finSum (fun s : Fin n =>
            FreeMod.tensor (basisElem cR [] [(i, k), (r, s)]) (basisElem cR [k] [(s, j)])))) := by
        rw [h1, h2]
    _ = FreeMod.add
          (bMulT cR (FreeMod.tensor (genV cR i) (unitElem cR n)) (comulGenE cR r j))
          (bMulT cR
            (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR i s) (genV cR s)))
            (comulGenE cR r j)) := by
        rw [h3, h4, finSum_comm]
    _ = bMulT cR (comulGenV cR i) (comulGenE cR r j) := by
        simp only [comulGenV, ((bMulT_bilinear cR).1 _).1]

lemma comul_crossOne (e : Fin n × Fin n) (u : WordV n) :
    bMulT cR (comulGenE cR e.1 e.2) (comulV cR u) =
      bMulT cR (comulV cR (crossOne e u).1) (comulGenE cR (crossOne e u).2.1 (crossOne e u).2.2) := by
  induction u generalizing e with
  | nil =>
    simp only [crossOne, comulV, bMulT_mul_one, bMulT_one_mul]
  | cons r u ih =>
    simp only [crossOne, comulV]
    rw [← bMulT_assoc, comul_cross_gen, bMulT_assoc, ih (r, e.2), ← bMulT_assoc]

lemma comul_crossWord (h : WordE n) (u : WordV n) :
    bMulT cR (comulE cR h) (comulV cR u) =
      bMulT cR (comulV cR (crossWord h u).1) (comulE cR (crossWord h u).2) := by
  induction h with
  | nil =>
    simp only [crossWord, comulE, bMulT_one_mul, bMulT_mul_one]
  | cons e h ih =>
    simp only [crossWord, comulE]
    rw [bMulT_assoc, ih, ← bMulT_assoc, comul_crossOne, bMulT_assoc]

lemma bComul_one : bComul cR (unitElem cR n) = FreeMod.tensor (unitElem cR n) (unitElem cR n) := by
  simp only [bComul, unitElem, basisElem, lift_single_one, comulBasis, comulV, comulE,
    bMulT_one_mul]
  rfl

lemma bComul_mul (x y : FreeMod R (CrossBasis n) cR) :
    bComul cR (bMul cR x y) = FreeMod.tensorMul (bMul cR) (bComul cR x) (bComul cR y) := by
  rw [← bMulT_eq_tensorMul]
  apply bilinear_ext (m₁ := fun x y => bComul cR (bMul cR x y))
    (m₂ := fun x y => bMulT cR (bComul cR x) (bComul cR y))
  · exact ⟨fun y => linear_comp (lift_linear _) ((bMul_bilinear cR).1 y),
      fun x => linear_comp (lift_linear _) ((bMul_bilinear cR).2 x)⟩
  · exact ⟨fun y => linear_comp ((bMulT_bilinear cR).1 _) (lift_linear _),
      fun x => linear_comp ((bMulT_bilinear cR).2 _) (lift_linear _)⟩
  · intro p q
    simp only [bMul, bilift_single_one, bComul, lift_single_one, comulBasis, mulM]
    rw [comulV_append, comulE_append]
    calc bMulT cR (bMulT cR (comulV cR p.1) (comulV cR (crossWord p.2 q.1).1))
                  (bMulT cR (comulE cR (crossWord p.2 q.1).2) (comulE cR q.2))
        = bMulT cR (comulV cR p.1)
            (bMulT cR (bMulT cR (comulV cR (crossWord p.2 q.1).1) (comulE cR (crossWord p.2 q.1).2))
              (comulE cR q.2)) := by
          simp only [bMulT_assoc]
      _ = bMulT cR (comulV cR p.1)
            (bMulT cR (bMulT cR (comulE cR p.2) (comulV cR q.1)) (comulE cR q.2)) := by
          rw [comul_crossWord]
      _ = bMulT cR (bMulT cR (comulV cR p.1) (comulE cR p.2))
            (bMulT cR (comulV cR q.1) (comulE cR q.2)) := by
          simp only [bMulT_assoc]

lemma bComul_genE (i j : Fin n) :
    bComul cR (genE cR i j) =
      FreeMod.finSum (fun k : Fin n => FreeMod.tensor (genE cR i k) (genE cR k j)) := by
  simp only [bComul, genE, basisElem, lift_single_one, comulBasis, comulV, comulE,
    bMulT_one_mul, bMulT_mul_one, comulGenE]

lemma bComul_genV (r : Fin n) :
    bComul cR (genV cR r) =
      FreeMod.add
        (FreeMod.tensor (genV cR r) (unitElem cR n))
        (FreeMod.finSum (fun s : Fin n => FreeMod.tensor (genE cR r s) (genV cR s))) := by
  simp only [bComul, genV, basisElem, lift_single_one, comulBasis, comulV, comulE,
    bMulT_mul_one, comulGenV]

def counitE : WordE n → R
  | [] => cR.one
  | e :: h => if e.1 = e.2 then counitE h else cR.zero

def counitBasis : CrossBasis n → R
  | ([], h) => counitE cR h
  | (_ :: _, _) => cR.zero

def bCounit : FreeMod R (CrossBasis n) cR → R :=
  liftR (counitBasis cR)

lemma counitE_append (h₁ h₂ : WordE n) :
    counitE cR (h₁ ++ h₂) = cR.mul (counitE cR h₁) (counitE cR h₂) := by
  induction h₁ with
  | nil => simp only [List.nil_append, counitE, cR.one_mul]
  | cons e h₁ ih =>
    simp only [List.cons_append, counitE]
    split
    · exact ih
    · exact (ring_zero_mul cR _).symm

lemma bCounit_one : bCounit cR (unitElem cR n) = cR.one := by
  simp only [bCounit, unitElem, basisElem, liftR_single_one, counitBasis, counitE]

lemma bCounit_genV (r : Fin n) : bCounit cR (genV cR r) = cR.zero := by
  simp only [bCounit, genV, basisElem, liftR_single_one, counitBasis]

lemma bCounit_genE (i j : Fin n) :
    bCounit cR (genE cR i j) = if i = j then cR.one else cR.zero := by
  simp only [bCounit, genE, basisElem, liftR_single_one, counitBasis, counitE]

lemma bCounit_mul (x y : FreeMod R (CrossBasis n) cR) :
    bCounit cR (bMul cR x y) = cR.mul (bCounit cR x) (bCounit cR y) := by
  apply linearR_ext (φ := fun x => bCounit cR (bMul cR x y))
    (ψ := fun x => cR.mul (bCounit cR x) (bCounit cR y))
  · exact linearR_comp (liftR_linearR _) ((bMul_bilinear cR).1 y)
  · exact ⟨fun x₁ x₂ => by
        change cR.mul (liftR (counitBasis cR) (FreeMod.add x₁ x₂)) (bCounit cR y) = _
        rw [liftR_add, ring_right_distrib]; rfl,
      fun r x' => by
        change cR.mul (liftR (counitBasis cR) (FreeMod.smul r x')) (bCounit cR y) = _
        rw [liftR_smul, cR.mul_assoc]; rfl⟩
  · intro p
    apply linearR_ext (φ := fun y => bCounit cR (bMul cR (FreeMod.single p cR.one) y))
      (ψ := fun y => cR.mul (bCounit cR (FreeMod.single p cR.one)) (bCounit cR y))
    · exact linearR_comp (liftR_linearR _) ((bMul_bilinear cR).2 _)
    · exact ⟨fun y₁ y₂ => by
          change cR.mul (bCounit cR (FreeMod.single p cR.one)) (liftR (counitBasis cR) (FreeMod.add y₁ y₂)) = _
          rw [liftR_add, cR.left_distrib]; rfl,
        fun r y' => by
          change cR.mul (bCounit cR (FreeMod.single p cR.one)) (liftR (counitBasis cR) (FreeMod.smul r y')) = _
          rw [liftR_smul, ← cR.mul_assoc, cR.mul_comm _ r, cR.mul_assoc]; rfl⟩
    · intro q
      simp only [bMul, bilift_single_one, bCounit, liftR_single_one]
      cases p with | mk u₁ h₁ =>
      cases q with | mk u₂ h₂ =>
      cases u₁ with
      | cons a u₁' =>
        simp only [mulM, List.cons_append, counitBasis, ring_zero_mul]
      | nil =>
        cases u₂ with
        | cons b u₂' =>
          have hne : (crossWord h₁ (b :: u₂')).1 ≠ [] := by
            intro heq
            have hl := crossWord_length h₁ (b :: u₂')
            rw [heq] at hl
            simp at hl
          simp only [mulM, List.nil_append, counitBasis, ring_mul_zero]
          cases hcw : (crossWord h₁ (b :: u₂')).1 with
          | nil => exact absurd hcw hne
          | cons _ _ => rfl
        | nil =>
          simp only [mulM, List.nil_append, crossWord_nil_e, counitBasis, counitE_append]

lemma algebra_hom_ext {γ : Type} [DecidableEq γ]
    (mulA : FreeMod R γ cR → FreeMod R γ cR → FreeMod R γ cR)
    {f g : FreeMod R (CrossBasis n) cR → FreeMod R γ cR}
    (hf_lin : IsLinear f) (hg_lin : IsLinear g)
    (hf_mul : ∀ x y, f (bMul cR x y) = mulA (f x) (f y))
    (hg_mul : ∀ x y, g (bMul cR x y) = mulA (g x) (g y))
    (h_one : f (unitElem cR n) = g (unitElem cR n))
    (h_V : ∀ r : Fin n, f (genV cR r) = g (genV cR r))
    (h_E : ∀ i j : Fin n, f (genE cR i j) = g (genE cR i j))
    (x : FreeMod R (CrossBasis n) cR) : f x = g x := by
  have hV : ∀ u : WordV n, f (basisElem cR u []) = g (basisElem cR u []) := by
    intro u
    induction u with
    | nil => exact h_one
    | cons r u ih =>
      have hstep : basisElem cR (r :: u) [] = bMul cR (genV cR r) (basisElem cR u []) := by
        simp only [genV, bMul_basis, mulM, crossWord, List.singleton_append, List.append_nil]
      rw [hstep, hf_mul, hg_mul, h_V r, ih]
  have hE : ∀ h : WordE n, f (basisElem cR [] h) = g (basisElem cR [] h) := by
    intro h
    induction h with
    | nil => exact h_one
    | cons e h ih =>
      have hstep : basisElem cR [] (e :: h) = bMul cR (genE cR e.1 e.2) (basisElem cR [] h) := by
        simp only [genE, bMul_basis, mulM, crossWord, crossOne, List.nil_append, List.singleton_append]
      rw [hstep, hf_mul, hg_mul, h_E e.1 e.2, ih]
  apply linear_ext hf_lin hg_lin
  intro p
  cases p with | mk u h =>
  have hsplit : FreeMod.single (cR := cR) (u, h) cR.one =
      bMul cR (basisElem cR u []) (basisElem cR [] h) := by
    simp only [bMul_basis, mulM, crossWord_nil_e, List.append_nil, List.nil_append]
    rfl
  rw [hsplit, hf_mul, hg_mul, hV u, hE h]

set_option synthInstance.maxSize 2048 in
lemma bCoassoc (x : FreeMod R (CrossBasis n) cR) :
    FreeMod.reassoc (FreeMod.mapLeft (bComul cR) (bComul cR x)) =
      FreeMod.mapRight (bComul cR) (bComul cR x) := by
  let mul3 : FreeMod R (CrossBasis n × (CrossBasis n × CrossBasis n)) cR →
      FreeMod R (CrossBasis n × (CrossBasis n × CrossBasis n)) cR →
      FreeMod R (CrossBasis n × (CrossBasis n × CrossBasis n)) cR :=
    tensorMul2 (bMul cR) (bMulT cR)
  apply algebra_hom_ext cR mul3
    (f := fun x => FreeMod.reassoc (FreeMod.mapLeft (bComul cR) (bComul cR x)))
    (g := fun x => FreeMod.mapRight (bComul cR) (bComul cR x))
  · exact linear_comp reassoc_linear (linear_comp (mapLeft_linear _) (lift_linear _))
  · exact linear_comp (mapRight_linear _) (lift_linear _)
  · intro x y
    rw [bComul_mul]
    change FreeMod.reassoc (FreeMod.mapLeft (bComul cR)
        (tensorMul2 (bMul cR) (bMul cR) (bComul cR x) (bComul cR y))) =
      tensorMul2 (bMul cR) (tensorMul2 (bMul cR) (bMul cR))
        (FreeMod.reassoc (FreeMod.mapLeft (bComul cR) (bComul cR x)))
        (FreeMod.reassoc (FreeMod.mapLeft (bComul cR) (bComul cR y)))
    rw [mapLeft_tensorMul2 (bMul cR) (tensorMul2 (bMul cR) (bMul cR)) (bMul cR)
        (bMul_bilinear cR) (tensorMul2_bilinear (bMul cR) (bMul cR)) (bMul_bilinear cR)
        (bComul cR) (lift_linear _) (fun a b => bComul_mul cR a b),
      reassoc_tensorMul2 (bMul cR) (bMul cR) (bMul cR)
        (bMul_bilinear cR) (bMul_bilinear cR) (bMul_bilinear cR)]
  · intro x y
    rw [bComul_mul]
    change FreeMod.mapRight (bComul cR)
        (tensorMul2 (bMul cR) (bMul cR) (bComul cR x) (bComul cR y)) =
      tensorMul2 (bMul cR) (bMulT cR)
        (FreeMod.mapRight (bComul cR) (bComul cR x))
        (FreeMod.mapRight (bComul cR) (bComul cR y))
    rw [mapRight_tensorMul2 (bMul cR) (bMul cR) (bMulT cR)
        (bMul_bilinear cR) (bMul_bilinear cR) (bMulT_bilinear cR)
        (bComul cR) (lift_linear _) (fun a b => bComul_mul cR a b)]
  · simp only [bComul_one, mapLeft_tensor (bComul cR) (lift_linear _),
      mapRight_tensor (bComul cR) (lift_linear _), bComul_one, reassoc_tensor]
  · intro r
    simp only [bComul_genV, (mapLeft_linear _).1, (mapRight_linear _).1, reassoc_linear.1,
      linear_finSum (mapLeft_linear _), linear_finSum (mapRight_linear _),
      linear_finSum reassoc_linear,
      mapLeft_tensor (bComul cR) (lift_linear _), mapRight_tensor (bComul cR) (lift_linear _),
      bComul_genV, bComul_genE, bComul_one,
      tensor_bilinear.1 _ |>.1, tensor_bilinear.2 _ |>.1,
      linear_finSum (tensor_bilinear.1 _), linear_finSum (tensor_bilinear.2 _),
      reassoc_tensor, finSum_add, fm_add_assoc]
    congr 2
    rw [finSum_comm]
  · intro i j
    simp only [bComul_genE,
      linear_finSum (mapLeft_linear _), linear_finSum (mapRight_linear _),
      linear_finSum reassoc_linear,
      mapLeft_tensor (bComul cR) (lift_linear _), mapRight_tensor (bComul cR) (lift_linear _),
      bComul_genE,
      linear_finSum (tensor_bilinear.1 _), linear_finSum (tensor_bilinear.2 _),
      reassoc_tensor]
    rw [finSum_comm]

lemma bCounit_left (x : FreeMod R (CrossBasis n) cR) :
    FreeMod.counitLeft (bCounit cR) (bComul cR x) = x := by
  apply algebra_hom_ext cR (bMul cR)
    (f := fun x => FreeMod.counitLeft (bCounit cR) (bComul cR x)) (g := fun x => x)
  · exact linear_comp (counitLeft_linear _) (lift_linear _)
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x y
    rw [bComul_mul]
    exact counitLeft_tensorMul2 (bMul cR) (bMul_bilinear cR) (bCounit cR)
      (liftR_linearR _) (bCounit_mul cR) _ _
  · intro x y; rfl
  · simp only [bComul_one, counitLeft_tensor (bCounit cR) (liftR_linearR _),
      bCounit_one, fm_one_smul]
  · intro r
    simp only [bComul_genV, (counitLeft_linear _).1, linear_finSum (counitLeft_linear _),
      counitLeft_tensor (bCounit cR) (liftR_linearR _),
      bCounit_genV, bCounit_genE, fm_zero_smul, fm_zero_add]
    have hsum : FreeMod.finSum (fun s : Fin n =>
        FreeMod.smul (if r = s then cR.one else cR.zero) (genV cR s)) = genV cR r := by
      calc FreeMod.finSum (fun s : Fin n =>
            FreeMod.smul (if r = s then cR.one else cR.zero) (genV cR s))
          = FreeMod.finSum (fun s : Fin n => if s = r then genV cR s else FreeMod.zero) := by
            apply finSum_congr
            intro s
            by_cases hsr : s = r
            · rw [if_pos hsr.symm, if_pos hsr, fm_one_smul]
            · have hrs : r ≠ s := fun h => hsr h.symm
              rw [if_neg hrs, if_neg hsr, fm_zero_smul]
        _ = genV cR r := finSum_ite_eq r _
    exact hsum
  · intro i j
    simp only [bComul_genE, linear_finSum (counitLeft_linear _),
      counitLeft_tensor (bCounit cR) (liftR_linearR _), bCounit_genE]
    calc FreeMod.finSum (fun k : Fin n =>
          FreeMod.smul (if i = k then cR.one else cR.zero) (genE cR k j))
        = FreeMod.finSum (fun k : Fin n => if k = i then genE cR k j else FreeMod.zero) := by
          apply finSum_congr
          intro k
          by_cases hki : k = i
          · rw [if_pos hki.symm, if_pos hki, fm_one_smul]
          · have hik : i ≠ k := fun h => hki h.symm
            rw [if_neg hik, if_neg hki, fm_zero_smul]
      _ = genE cR i j := finSum_ite_eq i _

lemma bCounit_right (x : FreeMod R (CrossBasis n) cR) :
    FreeMod.counitRight (bCounit cR) (bComul cR x) = x := by
  apply algebra_hom_ext cR (bMul cR)
    (f := fun x => FreeMod.counitRight (bCounit cR) (bComul cR x)) (g := fun x => x)
  · exact linear_comp (counitRight_linear _) (lift_linear _)
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x y
    rw [bComul_mul]
    exact counitRight_tensorMul2 (bMul cR) (bMul_bilinear cR) (bCounit cR)
      (liftR_linearR _) (bCounit_mul cR) _ _
  · intro x y; rfl
  · simp only [bComul_one, counitRight_tensor (bCounit cR) (liftR_linearR _),
      bCounit_one, fm_one_smul]
  · intro r
    simp only [bComul_genV, (counitRight_linear _).1, linear_finSum (counitRight_linear _),
      counitRight_tensor (bCounit cR) (liftR_linearR _),
      bCounit_one, bCounit_genV, fm_one_smul, fm_zero_smul]
    have hzero : FreeMod.finSum (fun _ : Fin n => (FreeMod.zero : FreeMod R (CrossBasis n) cR)) =
        FreeMod.zero :=
      listSum_zero (List.finRange n)
    rw [hzero, fm_add_zero]
  · intro i j
    simp only [bComul_genE, linear_finSum (counitRight_linear _),
      counitRight_tensor (bCounit cR) (liftR_linearR _), bCounit_genE]
    calc FreeMod.finSum (fun k : Fin n =>
          FreeMod.smul (if k = j then cR.one else cR.zero) (genE cR i k))
        = FreeMod.finSum (fun k : Fin n => if k = j then genE cR i k else FreeMod.zero) := by
          apply finSum_congr
          intro k
          split
          · exact fm_one_smul _
          · exact fm_zero_smul _
      _ = genE cR i j := finSum_ite_eq j _

end BialgebraConstructions

end OMA.P_mo_242143

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := by
  intro R cR n
  refine ⟨{
    mul := OMA.P_mo_242143.bMul cR
    one := unitElem cR n
    comul := OMA.P_mo_242143.bComul cR
    counit := OMA.P_mo_242143.bCounit cR
    mul_bilinear := OMA.P_mo_242143.bMul_bilinear cR
    mul_assoc := OMA.P_mo_242143.bMul_assoc cR
    one_mul := OMA.P_mo_242143.bOne_mul cR
    mul_one := OMA.P_mo_242143.bMul_one cR
    comul_linear := OMA.P_mo_242143.lift_linear _
    counit_add := OMA.P_mo_242143.liftR_add _
    counit_smul := OMA.P_mo_242143.liftR_smul _
    coassoc := OMA.P_mo_242143.bCoassoc cR
    counit_left := OMA.P_mo_242143.bCounit_left cR
    counit_right := OMA.P_mo_242143.bCounit_right cR
    comul_one := OMA.P_mo_242143.bComul_one cR
    comul_mul := OMA.P_mo_242143.bComul_mul cR
    counit_one := OMA.P_mo_242143.bCounit_one cR
    counit_mul := OMA.P_mo_242143.bCounit_mul cR
  }, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂
    simp only [OMA.P_mo_242143.bMul_basis, OMA.P_mo_242143.mulM,
      OMA.P_mo_242143.crossWord, List.append_nil]
  · intro h₁ h₂
    simp only [OMA.P_mo_242143.bMul_basis, OMA.P_mo_242143.mulM,
      OMA.P_mo_242143.crossWord_nil_e, List.nil_append]
  · intro u h
    simp only [OMA.P_mo_242143.bMul_basis, OMA.P_mo_242143.mulM,
      OMA.P_mo_242143.crossWord_nil_e, List.append_nil, List.nil_append]
  · intro i j
    refine ⟨OMA.P_mo_242143.bComul_genE cR i j, OMA.P_mo_242143.bCounit_genE cR i j⟩
  · intro i j r
    dsimp only
    rw [OMA.P_mo_242143.bMul_genE_genV]
    exact (OMA.P_mo_242143.finSum_ite_eq r (fun k => basisElem cR [i] [(k, j)])).symm
  · intro r
    refine ⟨OMA.P_mo_242143.bComul_genV cR r, OMA.P_mo_242143.bCounit_genV cR r⟩
  · intro hne h2 heq
    dsimp only at heq
    rw [OMA.P_mo_242143.bMul_genE_genV, OMA.P_mo_242143.bMul_genV_genE] at heq
    have hc := congrArg (OMA.P_mo_242143.coeff ([⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩],
      [(⟨1, h2⟩, ⟨1, h2⟩)])) heq
    simp only [basisElem, OMA.P_mo_242143.coeff_single, ite_true] at hc
    split at hc
    · rename_i hpair
      have h01 : (⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ : Fin n) = ⟨1, h2⟩ := by
        simpa using congrArg (fun p : CrossBasis n => p.1.head?) hpair
      exact Nat.zero_ne_one (congrArg Fin.val h01)
    · exact hne hc
