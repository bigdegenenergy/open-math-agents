import OMAStatements.S_mo_29107

open OMA.S_mo_29107
open CategoryTheory Limits AlgebraicGeometry

namespace OMA.P_mo_29107

universe u

abbrev k : Type u := ULift.{u} ℚ

abbrev P : Type u := MvPolynomial (ℕ × Fin 3) k.{u}

noncomputable def eP (n : ℕ) : P.{u} := MvPolynomial.X (n, 0)
noncomputable def xP (n : ℕ) : P.{u} := MvPolynomial.X (n, 1)
noncomputable def yP (n : ℕ) : P.{u} := MvPolynomial.X (n, 2)

def relSet : Set P.{u} :=
  Set.range (fun n : ℕ => eP n ^ 2 - eP n) ∪
    Set.range (fun n : ℕ => eP n * xP n - xP n) ∪
    Set.range (fun n : ℕ => eP n * yP n)

noncomputable def I : Ideal P.{u} := Ideal.span relSet

def A : Type u := P.{u} ⧸ I.{u}

noncomputable instance : CommRing A.{u} :=
  inferInstanceAs (CommRing (P.{u} ⧸ I.{u}))

noncomputable def mkA : P.{u} →+* A.{u} := Ideal.Quotient.mk I.{u}

noncomputable def e (n : ℕ) : A.{u} := mkA (eP n)
noncomputable def x (n : ℕ) : A.{u} := mkA (xP n)
noncomputable def y (n : ℕ) : A.{u} := mkA (yP n)

lemma mkA_eq_zero_of_mem {p : P.{u}} (hp : p ∈ relSet) : mkA p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

lemma e_mul_e (n : ℕ) : e n * e n = e n := by
  have h : mkA (eP n ^ 2 - eP n) = 0 := mkA_eq_zero_of_mem (Or.inl (Or.inl ⟨n, rfl⟩))
  rw [map_sub, map_pow, sq, sub_eq_zero] at h
  exact h

lemma e_mul_x (n : ℕ) : e n * x n = x n := by
  have h : mkA (eP n * xP n - xP n) = 0 := mkA_eq_zero_of_mem (Or.inl (Or.inr ⟨n, rfl⟩))
  rw [map_sub, map_mul, sub_eq_zero] at h
  exact h

lemma e_mul_y (n : ℕ) : e n * y n = 0 := by
  have h : mkA (eP n * yP n) = 0 := mkA_eq_zero_of_mem (Or.inr ⟨n, rfl⟩)
  rw [map_mul] at h
  exact h

lemma one_sub_e_mul_y (n : ℕ) : (1 - e n) * y n = y n := by
  rw [sub_mul, one_mul, e_mul_y, sub_zero]

lemma one_sub_e_mul_x (n : ℕ) : (1 - e n) * x n = 0 := by
  rw [sub_mul, one_mul, e_mul_x, sub_self]

noncomputable def evalA {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R)
    (h1 : ∀ n, fe n * fe n = fe n)
    (h2 : ∀ n, fe n * fx n = fx n)
    (h3 : ∀ n, fe n * fy n = 0) : A.{u} →+* R :=
  Ideal.Quotient.lift I.{u}
    (MvPolynomial.eval₂Hom c (fun v : ℕ × Fin 3 =>
      match v.2 with
      | 0 => fe v.1
      | 1 => fx v.1
      | 2 => fy v.1))
    (fun p hp => by
      have hsub : I.{u} ≤ RingHom.ker (MvPolynomial.eval₂Hom c (fun v : ℕ × Fin 3 =>
          match v.2 with
          | 0 => fe v.1
          | 1 => fx v.1
          | 2 => fy v.1)) := by
        refine Ideal.span_le.mpr ?_
        rintro q ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩)
        · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, eP,
            MvPolynomial.eval₂Hom_X']
          rw [sq, h1 n, sub_self]
        · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, eP, xP,
            MvPolynomial.eval₂Hom_X', h2 n, sub_self]
        · simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul, eP, yP,
            MvPolynomial.eval₂Hom_X', h3 n]
      exact hsub hp)

@[simp]
lemma evalA_mkA {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R) (h1 h2 h3) (p : P.{u}) :
    evalA c fe fx fy h1 h2 h3 (mkA p) =
      MvPolynomial.eval₂Hom c (fun v : ℕ × Fin 3 =>
        match v.2 with
        | 0 => fe v.1
        | 1 => fx v.1
        | 2 => fy v.1) p := rfl

@[simp]
lemma evalA_C {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R) (h1 h2 h3) (a : k.{u}) :
    evalA c fe fx fy h1 h2 h3 (mkA (MvPolynomial.C a)) = c a := by
  simp

@[simp]
lemma evalA_e {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R) (h1 h2 h3) (n : ℕ) :
    evalA c fe fx fy h1 h2 h3 (e n) = fe n := by
  simp [e, eP]

@[simp]
lemma evalA_x {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R) (h1 h2 h3) (n : ℕ) :
    evalA c fe fx fy h1 h2 h3 (x n) = fx n := by
  simp [x, xP]

@[simp]
lemma evalA_y {R : Type*} [CommRing R] (c : k.{u} →+* R)
    (fe fx fy : ℕ → R) (h1 h2 h3) (n : ℕ) :
    evalA c fe fx fy h1 h2 h3 (y n) = fy n := by
  simp [y, yP]

lemma A_hom_ext {R : Type*} [CommRing R] {φ ψ : A.{u} →+* R}
    (hc : ∀ a : k.{u}, φ (mkA (MvPolynomial.C a)) = ψ (mkA (MvPolynomial.C a)))
    (he : ∀ n, φ (e n) = ψ (e n))
    (hx : ∀ n, φ (x n) = ψ (x n))
    (hy : ∀ n, φ (y n) = ψ (y n)) : φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a; exact hc a
  · rintro ⟨n, i⟩
    fin_cases i
    · exact he n
    · exact hx n
    · exact hy n

noncomputable def mkC : k.{u} →+* A.{u} := mkA.comp MvPolynomial.C

noncomputable def tau (n : ℕ) : A.{u} →+* A.{u} :=
  evalA mkC
    (fun m => if m = n then 1 - e n else e m)
    (fun m => if m = n then y n else x m)
    (fun m => if m = n then x n else y m)
    (fun m => by
      split_ifs with h
      · have := e_mul_e n; linear_combination this
      · exact e_mul_e m)
    (fun m => by
      split_ifs with h
      · exact one_sub_e_mul_y n
      · exact e_mul_x m)
    (fun m => by
      split_ifs with h
      · exact one_sub_e_mul_x n
      · exact e_mul_y m)

lemma tau_comp_tau (n : ℕ) : (tau n).comp (tau n) = RingHom.id A.{u} := by
  apply A_hom_ext
  · intro a; simp [tau, mkC]
  · intro m
    simp only [RingHom.comp_apply, RingHom.id_apply, tau, evalA_e]
    split_ifs with h
    · subst h; simp [evalA_e]
    · simp [evalA_e, h]
  · intro m
    simp only [RingHom.comp_apply, RingHom.id_apply, tau, evalA_x]
    split_ifs with h
    · subst h; simp [evalA_y]
    · simp [evalA_x, h]
  · intro m
    simp only [RingHom.comp_apply, RingHom.id_apply, tau, evalA_y]
    split_ifs with h
    · subst h; simp [evalA_x]
    · simp [evalA_y, h]

abbrev R_ring (n : ℕ) : Type u := Localization.Away (x n : A.{u})

noncomputable def fHom (n : ℕ) :
    Spec (CommRingCat.of (R_ring.{u} n)) ⟶ Spec (CommRingCat.of A.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap A.{u} (R_ring.{u} n)))

noncomputable def gHom (n : ℕ) :
    Spec (CommRingCat.of (R_ring.{u} n)) ⟶ Spec (CommRingCat.of A.{u}) :=
  fHom n ≫ Spec.map (CommRingCat.ofHom (tau n))

instance (n : ℕ) : IsOpenImmersion (fHom.{u} n) :=
  IsOpenImmersion.of_isLocalization (x n)

instance (n : ℕ) : IsIso (Spec.map (CommRingCat.ofHom (tau.{u} n))) := by
  have hi : Spec.map (CommRingCat.ofHom (tau n)) ≫ Spec.map (CommRingCat.ofHom (tau n)) =
      𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, tau_comp_tau]
    simp
  exact ⟨⟨Spec.map (CommRingCat.ofHom (tau n)), hi, hi⟩⟩

instance (n : ℕ) : Etale (fHom.{u} n) := inferInstance

instance (n : ℕ) : Etale (gHom.{u} n) := by
  dsimp [gHom]
  infer_instance

structure J : Type u where
  val : Option (ULift.{u} ℕ)

inductive JHom : J.{u} → J.{u} → Type u
  | id (i) : JHom i i
  | fst (n) : JHom ⟨some n⟩ ⟨none⟩
  | snd (n) : JHom ⟨some n⟩ ⟨none⟩

def JHom.comp {X Y Z : J.{u}} : JHom X Y → JHom Y Z → JHom X Z
  | .id _, g => g
  | f, .id _ => f

instance : SmallCategory J.{u} where
  Hom := JHom
  id := JHom.id
  comp := JHom.comp
  id_comp := by intro X Y f; cases f <;> rfl
  comp_id := by intro X Y f; cases f <;> rfl
  assoc := by intro W X Y Z f g h; cases f <;> cases g <;> cases h <;> rfl

noncomputable def F : J.{u} ⥤ Scheme.{u} where
  obj i := match i.val with
    | none => Spec (CommRingCat.of A.{u})
    | some n => Spec (CommRingCat.of (R_ring.{u} n.down))
  map {X Y} α := match α with
    | .id _ => 𝟙 _
    | .fst n => fHom n.down
    | .snd n => gHom n.down
  map_id X := by cases X with | mk v => cases v <;> rfl
  map_comp {X Y Z} f g := by
    match X, Y, Z, (f : JHom X Y), (g : JHom Y Z) with
    | _, _, _, .id _, _ => rfl
    | _, _, _, .fst _, .id _ => rfl
    | _, _, _, .snd _, .id _ => rfl

lemma F_etale : ∀ ⦃i j : J.{u}⦄ (α : i ⟶ j), Etale (F.map α) := by
  intro i j α
  match i, j, (α : JHom i j) with
  | _, _, .id _ => dsimp [F]; infer_instance
  | _, _, .fst _ => dsimp [F]; infer_instance
  | _, _, .snd _ => dsimp [F]; infer_instance

abbrev KPoly : Type u := Polynomial k.{u}
abbrev KPolyAway : Type u := Localization.Away (Polynomial.X : KPoly.{u})

noncomputable def i₀ :
    Spec (CommRingCat.of KPolyAway.{u}) ⟶ Spec (CommRingCat.of KPoly.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap KPoly.{u} KPolyAway.{u}))

instance : IsOpenImmersion i₀.{u} :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : KPoly.{u})

noncomputable abbrev L₂ : Scheme.{u} := Limits.pushout i₀.{u} i₀.{u}

noncomputable def ptK : Spec (CommRingCat.of k.{u}) :=
  ⟨⊥, Ideal.isPrime_bot⟩

noncomputable def ptZero : Spec (CommRingCat.of KPoly.{u}) :=
  (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k.{u})))).base ptK

lemma walkingSpan_zero_left_eq (f : WidePushoutShape.Hom WalkingSpan.zero WalkingSpan.left) :
    f = WidePushoutShape.Hom.init WalkingPair.left := by
  cases f; rfl

lemma walkingSpan_left_right_empty (f : WidePushoutShape.Hom WalkingSpan.left WalkingSpan.right) :
    False := by
  cases f

lemma walkingSpan_right_left_empty (f : WidePushoutShape.Hom WalkingSpan.right WalkingSpan.left) :
    False := by
  cases f

lemma pushout_inl_ne_inr_ptZero :
    (Limits.pushout.inl i₀.{u} i₀.{u}).base ptZero.{u} ≠
      (Limits.pushout.inr i₀.{u} i₀.{u}).base ptZero.{u} := by
  intro h
  have h1 : colimit.ι (span i₀.{u} i₀.{u}) WalkingSpan.left ptZero.{u} =
      colimit.ι (span i₀.{u} i₀.{u}) WalkingSpan.right ptZero.{u} := h
  obtain ⟨j, fi, fj, z, hz1, -⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (span i₀.{u} i₀.{u})
      (i := WalkingSpan.left) (j := WalkingSpan.right)
      (xi := ptZero.{u}) (xj := ptZero.{u})).mp h1
  cases j with
  | none =>
    rw [walkingSpan_zero_left_eq fi] at hz1
    dsimp [span] at hz1
    change i₀.{u}.base z = ptZero.{u} at hz1
    have hX : Polynomial.X ∈ ptZero.{u}.asIdeal := by
      change Polynomial.eval 0 Polynomial.X ∈ ptK.{u}.asIdeal
      simp [ptK]
    have hX2 : (algebraMap KPoly.{u} KPolyAway.{u}) Polynomial.X ∈ z.asIdeal := by
      rw [← hz1] at hX
      exact hX
    exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hX2
      (IsLocalization.Away.algebraMap_isUnit Polynomial.X))
  | some p =>
    cases p with
    | left => exact walkingSpan_left_right_empty fj
    | right => exact walkingSpan_right_left_empty fi

def A₁ (n : ℕ) : Type u := A.{u} ⧸ Ideal.span ({1 - e.{u} n} : Set A.{u})
def A₂ (n : ℕ) : Type u := A.{u} ⧸ Ideal.span ({e.{u} n} : Set A.{u})

noncomputable instance (n : ℕ) : CommRing (A₁.{u} n) :=
  inferInstanceAs (CommRing (A.{u} ⧸ Ideal.span ({1 - e.{u} n} : Set A.{u})))

noncomputable instance (n : ℕ) : CommRing (A₂.{u} n) :=
  inferInstanceAs (CommRing (A.{u} ⧸ Ideal.span ({e.{u} n} : Set A.{u})))

noncomputable def mk₁ (n : ℕ) : A.{u} →+* A₁.{u} n := Ideal.Quotient.mk _
noncomputable def mk₂ (n : ℕ) : A.{u} →+* A₂.{u} n := Ideal.Quotient.mk _

lemma mk₁_one_sub_e (n : ℕ) : mk₁ n (1 - e n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma mk₁_e (n : ℕ) : mk₁ n (e n) = 1 := by
  have h := mk₁_one_sub_e n
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

lemma mk₂_e (n : ℕ) : mk₂ n (e n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma mk₂_one_sub_e (n : ℕ) : mk₂ n (1 - e n) = 1 := by
  rw [map_sub, map_one, mk₂_e, sub_zero]

noncomputable def splitInv (n : ℕ) : A₁.{u} n × A₂.{u} n → A.{u} := fun p =>
  Quotient.liftOn p.1 (fun a => e n * a) (fun a b hab => by
    have hmem : a - b ∈ Ideal.span ({1 - e n} : Set A.{u}) :=
      Ideal.Quotient.eq.mp (Quotient.sound hab)
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have hmul : e n * (a - b) = 0 := by
      rw [hr]
      calc
        e n * ((1 - e n) * r) = (e n - e n * e n) * r := by ring
        _ = 0 := by rw [e_mul_e, sub_self, zero_mul]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul)) +
  Quotient.liftOn p.2 (fun b => (1 - e n) * b) (fun a b hab => by
    have hmem : a - b ∈ Ideal.span ({e n} : Set A.{u}) :=
      Ideal.Quotient.eq.mp (Quotient.sound hab)
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have hmul : (1 - e n) * (a - b) = 0 := by
      rw [hr]
      calc
        (1 - e n) * (e n * r) = (e n - e n * e n) * r := by ring
        _ = 0 := by rw [e_mul_e, sub_self, zero_mul]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul))

noncomputable def splitEquiv (n : ℕ) : A.{u} ≃+* A₁.{u} n × A₂.{u} n where
  toFun a := (mk₁ n a, mk₂ n a)
  invFun := splitInv n
  left_inv a := by
    change e n * a + (1 - e n) * a = a
    ring
  right_inv p := by
    rcases p with ⟨⟨a⟩, ⟨b⟩⟩
    ext
    · change mk₁ n (e n * a + (1 - e n) * b) = mk₁ n a
      rw [map_add, map_mul, map_mul, mk₁_e, mk₁_one_sub_e, one_mul, zero_mul, add_zero]
    · change mk₂ n (e n * a + (1 - e n) * b) = mk₂ n b
      rw [map_add, map_mul, map_mul, mk₂_e, mk₂_one_sub_e, zero_mul, one_mul, zero_add]
  map_mul' a b := by
    ext <;> simp
  map_add' a b := by
    ext <;> simp

noncomputable def splitIso (n : ℕ) :
    Spec (CommRingCat.of (A₁.{u} n)) ⨿ Spec (CommRingCat.of (A₂.{u} n)) ≅
      Spec (CommRingCat.of A.{u}) :=
  asIso (coprodSpec (A₁.{u} n) (A₂.{u} n)) ≪≫
    ⟨Spec.map (CommRingCat.ofHom (splitEquiv n).toRingHom),
     Spec.map (CommRingCat.ofHom (splitEquiv n).symm.toRingHom),
     by
       rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
       simp only [RingEquiv.toRingHom_eq_coe]
       convert Spec.map_id (CommRingCat.of (A₁.{u} n × A₂.{u} n))
       apply CommRingCat.hom_ext
       refine RingHom.ext fun p => ?_
       exact (splitEquiv n).apply_symm_apply p,
     by
       rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
       simp only [RingEquiv.toRingHom_eq_coe]
       convert Spec.map_id (CommRingCat.of A.{u})
       apply CommRingCat.hom_ext
       refine RingHom.ext fun a => ?_
       exact (splitEquiv n).symm_apply_apply a⟩

noncomputable def toA₁ (n : ℕ) : KPoly.{u} →+* A₁.{u} n :=
  Polynomial.eval₂RingHom ((mk₁ n).comp mkC) (mk₁ n (x n))

noncomputable def toA₂ (n : ℕ) : KPoly.{u} →+* A₂.{u} n :=
  Polynomial.eval₂RingHom ((mk₂ n).comp mkC) (mk₂ n (y n))

noncomputable def q (n : ℕ) : Spec (CommRingCat.of A.{u}) ⟶ L₂.{u} :=
  (splitIso n).inv ≫
    coprod.desc
      (Spec.map (CommRingCat.ofHom (toA₁ n)) ≫ Limits.pushout.inl i₀ i₀)
      (Spec.map (CommRingCat.ofHom (toA₂ n)) ≫ Limits.pushout.inr i₀ i₀)

lemma algebraMap_R_ring_one_sub_e (n : ℕ) :
    algebraMap A.{u} (R_ring.{u} n) (1 - e n) = 0 := by
  have hx : IsUnit (algebraMap A.{u} (R_ring.{u} n) (x n)) :=
    IsLocalization.Away.algebraMap_isUnit (x n)
  apply hx.mul_left_cancel
  rw [mul_zero, ← map_mul, mul_comm (x n), one_sub_e_mul_x, map_zero]

noncomputable def rFromA₁ (n : ℕ) : A₁.{u} n →+* R_ring.{u} n :=
  Ideal.Quotient.lift (Ideal.span {1 - e n}) (algebraMap A.{u} (R_ring.{u} n))
    (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, algebraMap_R_ring_one_sub_e, zero_mul])

noncomputable def rFromA₂ (n : ℕ) : A₂.{u} n →+* R_ring.{u} n :=
  Ideal.Quotient.lift (Ideal.span {e n}) ((algebraMap A.{u} (R_ring.{u} n)).comp (tau n))
    (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, RingHom.comp_apply, tau, evalA_e, if_pos rfl,
        algebraMap_R_ring_one_sub_e, zero_mul])

@[simp]
lemma rFromA₁_mk₁ (n : ℕ) (a : A.{u}) :
    rFromA₁.{u} n (mk₁.{u} n a) = algebraMap A.{u} (R_ring.{u} n) a := rfl

@[simp]
lemma rFromA₂_mk₂ (n : ℕ) (a : A.{u}) :
    rFromA₂.{u} n (mk₂.{u} n a) = algebraMap A.{u} (R_ring.{u} n) (tau.{u} n a) := rfl

lemma fHom_comp_splitIso_inv (n : ℕ) :
    fHom.{u} n ≫ (splitIso.{u} n).inv =
      Spec.map (CommRingCat.ofHom (rFromA₁.{u} n)) ≫ coprod.inl := by
  rw [Iso.comp_inv_eq]
  dsimp [splitIso]
  rw [Category.assoc, coprodSpec_inl_assoc, fHom, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1

lemma gHom_comp_splitIso_inv (n : ℕ) :
    gHom.{u} n ≫ (splitIso.{u} n).inv =
      Spec.map (CommRingCat.ofHom (rFromA₂.{u} n)) ≫ coprod.inr := by
  rw [Iso.comp_inv_eq]
  dsimp [splitIso]
  rw [Category.assoc, coprodSpec_inr_assoc, gHom, fHom, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 1

lemma fHom_comp_q (n : ℕ) : fHom.{u} n ≫ q.{u} n = gHom.{u} n ≫ q.{u} n := by
  let mid : KPolyAway.{u} →+* R_ring.{u} n :=
    IsLocalization.Away.lift (x := Polynomial.X)
      (g := (rFromA₁.{u} n).comp (toA₁.{u} n))
      (by
        simp only [RingHom.comp_apply, toA₁, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          rFromA₁_mk₁]
        exact IsLocalization.Away.algebraMap_isUnit (x.{u} n))
  have h1 : (rFromA₁.{u} n).comp (toA₁.{u} n) = mid.comp (algebraMap KPoly.{u} KPolyAway.{u}) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [mid, toA₁]
    · simp [mid, toA₁]
  have h2 : (rFromA₂.{u} n).comp (toA₂.{u} n) = mid.comp (algebraMap KPoly.{u} KPolyAway.{u}) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [mid, toA₁, toA₂, mkC, tau]
    · simp [mid, toA₁, toA₂, tau]
  calc
    fHom.{u} n ≫ q.{u} n
      = (fHom.{u} n ≫ (splitIso.{u} n).inv) ≫
          coprod.desc
            (Spec.map (CommRingCat.ofHom (toA₁.{u} n)) ≫ Limits.pushout.inl i₀.{u} i₀.{u})
            (Spec.map (CommRingCat.ofHom (toA₂.{u} n)) ≫ Limits.pushout.inr i₀.{u} i₀.{u}) := by
          dsimp [q]; rw [Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (rFromA₁.{u} n)) ≫
          (coprod.inl ≫
            coprod.desc
              (Spec.map (CommRingCat.ofHom (toA₁.{u} n)) ≫ Limits.pushout.inl i₀.{u} i₀.{u})
              (Spec.map (CommRingCat.ofHom (toA₂.{u} n)) ≫ Limits.pushout.inr i₀.{u} i₀.{u})) := by
          rw [fHom_comp_splitIso_inv, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom ((rFromA₁.{u} n).comp (toA₁.{u} n))) ≫
          Limits.pushout.inl i₀.{u} i₀.{u} := by
          rw [coprod.inl_desc, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    _ = Spec.map (CommRingCat.ofHom mid) ≫ i₀.{u} ≫ Limits.pushout.inl i₀.{u} i₀.{u} := by
          rw [h1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl
    _ = Spec.map (CommRingCat.ofHom mid) ≫ i₀.{u} ≫ Limits.pushout.inr i₀.{u} i₀.{u} := by
          rw [Limits.pushout.condition]
    _ = Spec.map (CommRingCat.ofHom ((rFromA₂.{u} n).comp (toA₂.{u} n))) ≫
          Limits.pushout.inr i₀.{u} i₀.{u} := by
          rw [h2, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl
    _ = Spec.map (CommRingCat.ofHom (rFromA₂.{u} n)) ≫
          (coprod.inr ≫
            coprod.desc
              (Spec.map (CommRingCat.ofHom (toA₁.{u} n)) ≫ Limits.pushout.inl i₀.{u} i₀.{u})
              (Spec.map (CommRingCat.ofHom (toA₂.{u} n)) ≫ Limits.pushout.inr i₀.{u} i₀.{u})) := by
          rw [coprod.inr_desc, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    _ = (gHom.{u} n ≫ (splitIso.{u} n).inv) ≫
          coprod.desc
            (Spec.map (CommRingCat.ofHom (toA₁.{u} n)) ≫ Limits.pushout.inl i₀.{u} i₀.{u})
            (Spec.map (CommRingCat.ofHom (toA₂.{u} n)) ≫ Limits.pushout.inr i₀.{u} i₀.{u}) := by
          rw [gHom_comp_splitIso_inv, Category.assoc]
    _ = gHom.{u} n ≫ q.{u} n := by
          dsimp [q]; rw [Category.assoc]

noncomputable def tauA₁ (m n : ℕ) (hmn : m ≠ n) : A₁.{u} n →+* A₁.{u} n :=
  Ideal.Quotient.lift (Ideal.span ({1 - e.{u} n} : Set A.{u})) ((mk₁.{u} n).comp (tau.{u} m)) (fun a ha => by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    rw [map_mul, RingHom.comp_apply, map_sub, map_one, tau, evalA_e,
      if_neg hmn.symm, mk₁_one_sub_e, zero_mul])

noncomputable def tauA₂ (m n : ℕ) (hmn : m ≠ n) : A₂.{u} n →+* A₂.{u} n :=
  Ideal.Quotient.lift (Ideal.span ({e.{u} n} : Set A.{u})) ((mk₂.{u} n).comp (tau.{u} m)) (fun a ha => by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨r, rfl⟩
    rw [map_mul, RingHom.comp_apply, tau, evalA_e, if_neg hmn.symm, mk₂_e, zero_mul])

@[simp]
lemma tauA₁_mk₁ (m n : ℕ) (hmn : m ≠ n) (a : A.{u}) :
    tauA₁.{u} m n hmn (mk₁.{u} n a) = mk₁.{u} n (tau.{u} m a) := rfl

@[simp]
lemma tauA₂_mk₂ (m n : ℕ) (hmn : m ≠ n) (a : A.{u}) :
    tauA₂.{u} m n hmn (mk₂.{u} n a) = mk₂.{u} n (tau.{u} m a) := rfl

lemma tau_comp_q_of_ne (m n : ℕ) (hmn : m ≠ n) :
    Spec.map (CommRingCat.ofHom (tau.{u} m)) ≫ q.{u} n = q.{u} n := by
  have hsplit : (splitIso.{u} n).hom ≫ Spec.map (CommRingCat.ofHom (tau.{u} m)) =
      coprod.map (Spec.map (CommRingCat.ofHom (tauA₁.{u} m n hmn)))
        (Spec.map (CommRingCat.ofHom (tauA₂.{u} m n hmn))) ≫ (splitIso.{u} n).hom := by
    apply coprod.hom_ext
    · dsimp [splitIso]
      simp only [Category.assoc]
      rw [coprodSpec_inl_assoc, coprod.inl_map_assoc, coprodSpec_inl_assoc]
      simp only [← Spec.map_comp]
      congr 1
    · dsimp [splitIso]
      simp only [Category.assoc]
      rw [coprodSpec_inr_assoc, coprod.inr_map_assoc, coprodSpec_inr_assoc]
      simp only [← Spec.map_comp]
      congr 1
  have h1 : (tauA₁.{u} m n hmn).comp (toA₁.{u} n) = toA₁.{u} n := by
    apply Polynomial.ringHom_ext
    · intro c; simp [toA₁, mkC, tau]
    · simp [toA₁, tau, hmn.symm]
  have h2 : (tauA₂.{u} m n hmn).comp (toA₂.{u} n) = toA₂.{u} n := by
    apply Polynomial.ringHom_ext
    · intro c; simp [toA₂, mkC, tau]
    · simp [toA₂, tau, hmn.symm]
  rw [← cancel_epi (splitIso.{u} n).hom]
  calc (splitIso.{u} n).hom ≫ Spec.map (CommRingCat.ofHom (tau.{u} m)) ≫ q.{u} n
      = ((splitIso.{u} n).hom ≫ Spec.map (CommRingCat.ofHom (tau.{u} m))) ≫ q.{u} n :=
          (Category.assoc _ _ _).symm
    _ = (coprod.map (Spec.map (CommRingCat.ofHom (tauA₁.{u} m n hmn)))
          (Spec.map (CommRingCat.ofHom (tauA₂.{u} m n hmn))) ≫ (splitIso.{u} n).hom) ≫ q.{u} n := by
          rw [hsplit]
    _ = coprod.map (Spec.map (CommRingCat.ofHom (tauA₁.{u} m n hmn)))
          (Spec.map (CommRingCat.ofHom (tauA₂.{u} m n hmn))) ≫ ((splitIso.{u} n).hom ≫ q.{u} n) :=
          Category.assoc _ _ _
    _ = (splitIso.{u} n).hom ≫ q.{u} n := by
        dsimp [q]
        rw [Iso.hom_inv_id_assoc]
        apply coprod.hom_ext
        · rw [coprod.inl_map_assoc, coprod.inl_desc,
            ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h1]
        · rw [coprod.inr_map_assoc, coprod.inr_desc,
            ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h2]

lemma fHom_comp_q_of_ne (m n : ℕ) (hmn : m ≠ n) : fHom.{u} m ≫ q.{u} n = gHom.{u} m ≫ q.{u} n := by
  rw [gHom, Category.assoc, tau_comp_q_of_ne m n hmn]

noncomputable def coconeL₂ (n : ℕ) : Cocone F.{u} where
  pt := L₂.{u}
  ι :=
    { app := fun i => match i with
        | ⟨none⟩ => q n
        | ⟨some m⟩ => fHom m.down ≫ q n
      naturality := by
        intro X Y α
        match X, Y, (α : JHom X Y) with
        | _, _, .id ⟨none⟩ => simp [F]
        | _, _, .id ⟨some m⟩ => simp [F]
        | _, _, .fst m => simp [F]
        | _, _, .snd m =>
          dsimp [F]
          rw [Category.comp_id]
          by_cases h : m.down = n
          · subst h; exact (fHom_comp_q m.down).symm
          · exact (fHom_comp_q_of_ne m.down n h).symm }

noncomputable def eps : A.{u} →+* k.{u} :=
  evalA (RingHom.id k.{u}) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => mul_one 1) (fun _ => mul_zero 1) (fun _ => mul_zero 1)

noncomputable def rho (N : ℕ) : A.{u} →+* KPoly.{u} × KPoly.{u} :=
  evalA (RingHom.prod Polynomial.C Polynomial.C)
    (fun m => if m = N then (1, 0) else (1, 1))
    (fun m => if m = N then (Polynomial.X, 0) else (0, 0))
    (fun m => if m = N then (0, Polynomial.X) else (0, 0))
    (fun m => by split_ifs <;> ext <;> simp)
    (fun m => by split_ifs <;> ext <;> simp)
    (fun m => by split_ifs <;> ext <;> simp)

lemma rho_eq_prod_eps_of_lt (N : ℕ) (H : P.{u})
    (hH : ∀ v ∈ H.vars, v.1 < N) :
    rho N (mkA H) = (Polynomial.C (eps (mkA H)), Polynomial.C (eps (mkA H))) := by
  change rho N (mkA H) = (RingHom.prod Polynomial.C Polynomial.C) (eps (mkA H))
  rw [rho, eps, evalA_mkA, evalA_mkA, MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr'
  · rw [RingHom.comp_id]
  · rintro ⟨m, i⟩ hm _
    have hmn : m ≠ N := ne_of_lt (hH (m, i) hm)
    fin_cases i <;> simp [hmn]
  · rfl

noncomputable def loc1 :
    Spec (CommRingCat.of KPolyAway.{u}) ⟶ Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) :=
  Spec.map (CommRingCat.ofHom ((algebraMap KPoly.{u} KPolyAway.{u}).comp (RingHom.fst _ _)))

noncomputable def loc2 :
    Spec (CommRingCat.of KPolyAway.{u}) ⟶ Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) :=
  Spec.map (CommRingCat.ofHom ((algebraMap KPoly.{u} KPolyAway.{u}).comp (RingHom.snd _ _)))

noncomputable def jRing (N : ℕ) : R_ring.{u} N →+* KPolyAway.{u} :=
  IsLocalization.Away.lift (x := x N)
    (g := ((algebraMap KPoly.{u} KPolyAway.{u}).comp (RingHom.fst _ _)).comp (rho N))
    (by
      change IsUnit (algebraMap KPoly.{u} KPolyAway.{u} (rho N (x N)).1)
      rw [rho, evalA_x, if_pos rfl]
      exact IsLocalization.Away.algebraMap_isUnit Polynomial.X)

@[simp]
lemma jRing_algebraMap (N : ℕ) (a : A.{u}) :
    jRing N (algebraMap A.{u} (R_ring.{u} N) a) =
      algebraMap KPoly.{u} KPolyAway.{u} (rho.{u} N a).1 :=
  IsLocalization.Away.lift_eq (x := x N) _ a

noncomputable def jHom (N : ℕ) :
    Spec (CommRingCat.of KPolyAway.{u}) ⟶ Spec (CommRingCat.of (R_ring.{u} N)) :=
  Spec.map (CommRingCat.ofHom (jRing N))

lemma loc1_comp_rho (N : ℕ) :
    loc1.{u} ≫ Spec.map (CommRingCat.ofHom (rho N)) = jHom N ≫ fHom N := by
  dsimp [loc1, jHom, fHom]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  refine RingHom.ext fun a => ?_
  simp

lemma loc2_comp_rho (N : ℕ) :
    loc2.{u} ≫ Spec.map (CommRingCat.ofHom (rho N)) = jHom N ≫ gHom N := by
  dsimp [loc2, jHom, gHom, fHom]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  apply A_hom_ext
  · intro c
    simp [rho, tau, mkC]
  · intro m
    simp only [RingHom.comp_apply, RingHom.coe_snd, rho, evalA_e, tau]
    split_ifs with h
    · subst h
      simp [rho, evalA_e]
    · simp [rho, evalA_e, h]
  · intro m
    simp only [RingHom.comp_apply, RingHom.coe_snd, rho, evalA_x, tau]
    split_ifs with h
    · subst h
      simp [rho, evalA_y]
    · simp [rho, evalA_x, h]
  · intro m
    simp only [RingHom.comp_apply, RingHom.coe_snd, rho, evalA_y, tau]
    split_ifs with h
    · subst h
      simp [rho, evalA_x]
    · simp [rho, evalA_y, h]

noncomputable def p1 :
    Spec (CommRingCat.of k.{u}) ⟶ Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) :=
  Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom (0 : k.{u})).comp (RingHom.fst _ _)))

noncomputable def p2 :
    Spec (CommRingCat.of k.{u}) ⟶ Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) :=
  Spec.map (CommRingCat.ofHom ((Polynomial.evalRingHom (0 : k.{u})).comp (RingHom.snd _ _)))

noncomputable def eps1A₁ (N : ℕ) : A₁.{u} N →+* k.{u} :=
  Ideal.Quotient.lift (Ideal.span ({1 - e.{u} N} : Set A.{u}))
    (((Polynomial.evalRingHom (0 : k.{u})).comp (RingHom.fst _ _)).comp (rho.{u} N))
    (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, RingHom.comp_apply, RingHom.comp_apply, map_sub, map_one,
        rho, evalA_e, if_pos rfl]
      simp)

noncomputable def eps2A₂ (N : ℕ) : A₂.{u} N →+* k.{u} :=
  Ideal.Quotient.lift (Ideal.span ({e.{u} N} : Set A.{u}))
    (((Polynomial.evalRingHom (0 : k.{u})).comp (RingHom.snd _ _)).comp (rho.{u} N))
    (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, RingHom.comp_apply, RingHom.comp_apply, rho, evalA_e, if_pos rfl]
      simp)

@[simp]
lemma eps1A₁_mk₁ (N : ℕ) (a : A.{u}) :
    eps1A₁.{u} N (mk₁.{u} N a) = Polynomial.eval 0 (rho.{u} N a).1 := rfl

@[simp]
lemma eps2A₂_mk₂ (N : ℕ) (a : A.{u}) :
    eps2A₂.{u} N (mk₂.{u} N a) = Polynomial.eval 0 (rho.{u} N a).2 := rfl

lemma p1_comp_rho_q (N : ℕ) :
    (p1.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ q.{u} N).base ptK.{u} =
      (Limits.pushout.inl i₀.{u} i₀.{u}).base ptZero.{u} := by
  have hp1 : p1.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ (splitIso.{u} N).inv =
      Spec.map (CommRingCat.ofHom (eps1A₁.{u} N)) ≫ coprod.inl := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    dsimp [splitIso, p1]
    rw [Category.assoc, coprodSpec_inl_assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 1
  have h0 : (eps1A₁.{u} N).comp (toA₁.{u} N) = Polynomial.evalRingHom (0 : k.{u}) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [toA₁, mkC, rho]
    · simp [toA₁, rho]
  have hmor : p1.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ q.{u} N =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k.{u}))) ≫
        Limits.pushout.inl i₀.{u} i₀.{u} := by
    dsimp [q]
    rw [reassoc_of% hp1, coprod.inl_desc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h0]
  rw [hmor]
  rfl

lemma p2_comp_rho_q (N : ℕ) :
    (p2.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ q.{u} N).base ptK.{u} =
      (Limits.pushout.inr i₀.{u} i₀.{u}).base ptZero.{u} := by
  have hp2 : p2.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ (splitIso.{u} N).inv =
      Spec.map (CommRingCat.ofHom (eps2A₂.{u} N)) ≫ coprod.inr := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    dsimp [splitIso, p2]
    rw [Category.assoc, coprodSpec_inr_assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 1
  have h0 : (eps2A₂.{u} N).comp (toA₂.{u} N) = Polynomial.evalRingHom (0 : k.{u}) := by
    apply Polynomial.ringHom_ext
    · intro c; simp [toA₂, mkC, rho]
    · simp [toA₂, rho]
  have hmor : p2.{u} ≫ Spec.map (CommRingCat.ofHom (rho.{u} N)) ≫ q.{u} N =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k.{u}))) ≫
        Limits.pushout.inr i₀.{u} i₀.{u} := by
    dsimp [q]
    rw [reassoc_of% hp2, coprod.inr_desc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, h0]
  rw [hmor]
  rfl

lemma disproof_aux :
    ¬ (∀ (J' : Type u) [SmallCategory J'] (F' : J' ⥤ Scheme.{u}),
      (∀ ⦃i j : J'⦄ (f : i ⟶ j), Etale (F'.map f)) → HasColimit F') := by
  intro hmain
  letI : HasColimit F.{u} := hmain J.{u} F.{u} F_etale.{u}
  let qS : Spec (CommRingCat.of A.{u}) ⟶ colimit F.{u} := colimit.ι F.{u} ⟨none⟩
  let u0 : Spec (CommRingCat.of A.{u}) :=
    (Spec.map (CommRingCat.ofHom eps.{u})).base ptK.{u}
  obtain ⟨R, v, hv_open, hu0_range, _⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := colimit F.{u}) (U := ⊤)
      (by trivial : qS.base u0 ∈ (⊤ : (colimit F.{u}).Opens))
  have hu0_mem : u0 ∈ qS ⁻¹ᵁ v.opensRange := by
    simpa [Scheme.Hom.opensRange] using hu0_range
  obtain ⟨_, ⟨_, ⟨h : A.{u}, rfl⟩, rfl⟩, hu0_h, hh_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hu0_mem (qS ⁻¹ᵁ v.opensRange).isOpen
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective h
  let N : ℕ := H.vars.sup Prod.fst + 1
  have hlt : ∀ w ∈ H.vars, w.1 < N := fun w hw => Nat.lt_succ_of_le (Finset.le_sup hw)
  have hrho : rho.{u} N (mkA H) =
      (Polynomial.C (eps.{u} (mkA H)), Polynomial.C (eps.{u} (mkA H))) :=
    rho_eq_prod_eps_of_lt N H hlt
  have heps_ne : eps.{u} (mkA H) ≠ 0 := by
    intro h0
    have hmem : mkA H ∈ u0.asIdeal := by
      change eps.{u} (mkA H) ∈ ptK.{u}.asIdeal
      rw [h0]
      exact Ideal.zero_mem _
    exact hu0_h hmem
  have hunit : IsUnit (rho.{u} N (mkA H)) := by
    rw [hrho]
    exact Prod.isUnit_iff.mpr ⟨(isUnit_iff_ne_zero.mpr heps_ne).map Polynomial.C,
      (isUnit_iff_ne_zero.mpr heps_ne).map Polynomial.C⟩
  let ιN : Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) ⟶
      Spec (CommRingCat.of A.{u}) :=
    Spec.map (CommRingCat.ofHom (rho.{u} N))
  have hrange : Set.range (ιN ≫ qS).base ⊆ Set.range v.base := by
    rintro _ ⟨z, rfl⟩
    have hz_h : ιN.base z ∈ PrimeSpectrum.basicOpen (mkA H) := by
      intro hmem
      have hmem' : rho.{u} N (mkA H) ∈ z.asIdeal := hmem
      exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' hunit)
    have hz_pre : ιN.base z ∈ qS ⁻¹ᵁ v.opensRange := hh_sub hz_h
    simpa [Scheme.Hom.opensRange] using hz_pre
  let φ : Spec (CommRingCat.of (KPoly.{u} × KPoly.{u})) ⟶ Spec R :=
    IsOpenImmersion.lift v (ιN ≫ qS) hrange
  have hφv : φ ≫ v = ιN ≫ qS := IsOpenImmersion.lift_fac v (ιN ≫ qS) hrange
  let ψ : R ⟶ CommRingCat.of (KPoly.{u} × KPoly.{u}) := Spec.preimage φ
  have hf_eq_g : fHom.{u} N ≫ qS = gHom.{u} N ≫ qS := by
    have w1 := colimit.w F.{u} (JHom.fst ⟨N⟩)
    have w2 := colimit.w F.{u} (JHom.snd ⟨N⟩)
    exact w1.trans w2.symm
  have hloc : loc1.{u} ≫ φ = loc2.{u} ≫ φ := by
    rw [← cancel_mono v, Category.assoc, Category.assoc, hφv,
      ← Category.assoc, ← Category.assoc,
      loc1_comp_rho, loc2_comp_rho,
      Category.assoc, Category.assoc, hf_eq_g]
  have hring : ((algebraMap KPoly.{u} KPolyAway.{u}).comp (RingHom.fst _ _)).comp ψ.hom =
      ((algebraMap KPoly.{u} KPolyAway.{u}).comp (RingHom.snd _ _)).comp ψ.hom := by
    have hspec : Spec.map (CommRingCat.ofHom (((algebraMap KPoly.{u} KPolyAway.{u}).comp
        (RingHom.fst _ _)).comp ψ.hom)) =
        Spec.map (CommRingCat.ofHom (((algebraMap KPoly.{u} KPolyAway.{u}).comp
        (RingHom.snd _ _)).comp ψ.hom)) := by
      calc Spec.map (CommRingCat.ofHom (((algebraMap KPoly.{u} KPolyAway.{u}).comp
            (RingHom.fst _ _)).comp ψ.hom))
          = loc1.{u} ≫ φ := by
              rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]; rfl
        _ = loc2.{u} ≫ φ := hloc
        _ = Spec.map (CommRingCat.ofHom (((algebraMap KPoly.{u} KPolyAway.{u}).comp
            (RingHom.snd _ _)).comp ψ.hom)) := by
              rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]; rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hinj : Function.Injective (algebraMap KPoly.{u} KPolyAway.{u}) :=
    IsLocalization.injective (R := KPoly.{u}) (S := KPolyAway.{u})
      (M := Submonoid.powers (Polynomial.X : KPoly.{u})) (by
        rintro w ⟨n, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero))
  have hfst_snd : (RingHom.fst KPoly.{u} KPoly.{u}).comp ψ.hom =
      (RingHom.snd KPoly.{u} KPoly.{u}).comp ψ.hom :=
    RingHom.ext fun r => hinj (RingHom.congr_fun hring r)
  have hp_phi : p1.{u} ≫ φ = p2.{u} ≫ φ := by
    rw [← Spec.map_preimage φ]
    dsimp [p1, p2]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
    refine RingHom.ext fun r => ?_
    change Polynomial.eval 0 ((RingHom.fst _ _).comp ψ.hom r) =
      Polynomial.eval 0 ((RingHom.snd _ _).comp ψ.hom r)
    rw [hfst_snd]
  have hp_qS : p1.{u} ≫ ιN ≫ qS = p2.{u} ≫ ιN ≫ qS := by
    rw [← hφv, ← Category.assoc, ← Category.assoc, hp_phi]
  let πN := colimit.desc F.{u} (coconeL₂.{u} N)
  have hqπ : qS ≫ πN = (coconeL₂.{u} N).ι.app ⟨none⟩ := colimit.ι_desc (coconeL₂.{u} N) ⟨none⟩
  have hp_qN_aux : p1.{u} ≫ ιN ≫ (coconeL₂.{u} N).ι.app ⟨none⟩ =
      p2.{u} ≫ ιN ≫ (coconeL₂.{u} N).ι.app ⟨none⟩ := by
    rw [← hqπ, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc p1.{u} ιN qS, Category.assoc p2.{u} ιN qS, hp_qS]
  have hp_qN : p1.{u} ≫ ιN ≫ q.{u} N = p2.{u} ≫ ιN ≫ q.{u} N := hp_qN_aux
  have hpt := congrArg (fun m => m.base ptK.{u}) hp_qN
  rw [p1_comp_rho_q, p2_comp_rho_q] at hpt
  exact pushout_inl_ne_inr_ptZero hpt

end OMA.P_mo_29107

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29107.main) :=
  OMA.P_mo_29107.disproof_aux
