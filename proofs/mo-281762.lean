import OMAStatements.S_mo_281762
import Mathlib.Tactic

open OMA.S_mo_281762

namespace OMA.P_mo_281762

theorem formula (D : BlowUpCohomologyData) (b : D.HX.H 1) :
    D.pi_pull.map 2 (D.j2.push (D.j2.pull.map 1 b)) =
      D.HW.add 2 (D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 b)))
        (D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 b)))) := by
  have scale (n : Nat) :
      D.HW.cup (D.pi_pull.map 1 b) (nsmulCohom D.HW 1 n (D.jE.push D.HE.one)) =
        D.jE.push (D.pE_pull.map 1 (nsmulCohom D.HY 1 n (D.iY_pull.map 1 b))) := by
    induction n with
    | zero =>
      simp only [nsmulCohom, D.pE_pull.map_zero, D.jE.push_zero]
      have h := D.jE.proj_formula (D.pi_pull.map 1 b) (D.HE.zero 0)
      have hz := D.HE.cup_add_right (D.jE.pull.map 1 (D.pi_pull.map 1 b))
        (D.HE.zero 0) (D.HE.zero 0)
      rw [D.HE.zero_add] at hz
      have hc := congrArg (fun z => D.HE.add 1 (D.HE.neg 1 (D.HE.cup
        (D.jE.pull.map 1 (D.pi_pull.map 1 b)) (D.HE.zero 0))) z) hz
      rw [← D.HE.add_assoc, D.HE.add_left_neg, D.HE.zero_add] at hc
      simp only [← hc, D.jE.push_zero] at h
      exact h.symm
    | succ n ih =>
      simp only [nsmulCohom, D.HW.cup_add_right, ih, D.pE_pull.map_add, D.jE.push_add]
      rw [← D.jE.proj_formula, D.sq_exc, D.HE.cup_one]
  conv_lhs => rw [← D.HZ.cup_one (D.j2.pull.map 1 b), D.j2.proj_formula,
    D.pi_pull.map_cup b (D.j2.push D.HZ.one), D.strict_transform_class, D.HW.cup_add_right, scale,
    ← D.j1.proj_formula, D.sq_strict, D.HY1.cup_one]

theorem obstruct (D : BlowUpCohomologyData) (b : D.HX.H 1)
    (hn : nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 b) ≠ D.HY.zero 1) :
    D.j1.push (D.pi1_pull.map 1 (D.j2.pull.map 1 b)) ≠
      D.pi_pull.map 2 (D.j2.push (D.pi1_pull_inv.map 1 (D.pi1_pull.map 1 (D.j2.pull.map 1 b)))) := by
  rw [D.pi1_left_inv]
  intro e
  have h := formula D b
  rw [e] at h
  apply hn
  refine (D.blowup_h4_inj (D.j2.push (D.j2.pull.map 1 b)) (D.j2.push (D.j2.pull.map 1 b))
    (nsmulCohom D.HY 1 D.mult (D.iY_pull.map 1 b)) (D.HY.zero 1) ?_).2
  rw [D.pE_pull.map_zero, D.jE.push_zero, D.HW.add_comm _ _ (D.HW.zero 2), D.HW.zero_add]
  exact h.symm

theorem mulzero (k : BaseField) (a : k.carrier) : k.mul a k.zero = k.zero := by
  have h : k.mul a k.zero = k.add (k.mul a k.zero) (k.mul a k.zero) := by
    rw [← k.left_distrib, k.zero_add]
  have e := congrArg (k.add (k.neg (k.mul a k.zero))) h
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at e
  exact e.symm

theorem cancel (k : BaseField) {a b c : k.carrier} (ha : a ≠ k.zero)
    (h : k.mul a b = k.mul a c) : b = c := by
  have e := congrArg (k.mul (k.inv a)) h
  simpa only [← k.mul_assoc, k.mul_comm (k.inv a), k.mul_inv_cancel _ ha, k.one_mul] using e

theorem reorder (k : BaseField) (a b c : k.carrier) :
    k.mul a (k.mul b c) = k.mul b (k.mul a c) := by
  rw [← k.mul_assoc, k.mul_comm a b, k.mul_assoc]

theorem proj_unique (k : BaseField) (u v : NonzeroVec k 1)
    (h : k.mul (u.1 0) (v.1 1) = k.mul (u.1 1) (v.1 0)) :
    (Quotient.mk (projSetoid k 1) u : ProjSpace k 1) = Quotient.mk _ v := by
  have aux (i j : Fin 2) (hi : u.1 i ≠ k.zero)
      (he : k.mul (u.1 i) (v.1 j) = k.mul (u.1 j) (v.1 i))
      (cover : ∀ l, l = i ∨ l = j) :
      Quotient.mk (projSetoid k 1) u = Quotient.mk _ v := by
    let c := k.mul (k.inv (u.1 i)) (v.1 i)
    have hc : ∀ l, v.1 l = k.mul c (u.1 l) := by
      intro l
      apply cancel k hi
      have e : k.mul (u.1 i) c = v.1 i := by
        simp only [c, ← k.mul_assoc, k.mul_inv_cancel _ hi, k.one_mul]
      rw [← k.mul_assoc, e, k.mul_comm (v.1 i)]
      rcases cover l with rfl | rfl
      · rfl
      · exact he
    apply Quotient.sound
    refine ⟨c, ?_, hc⟩
    intro hc0
    obtain ⟨l, hl⟩ := v.2
    apply hl
    rw [hc, hc0, k.mul_comm, mulzero]
  by_cases hu : u.1 0 = k.zero
  · have hu1 : u.1 1 ≠ k.zero := by
      intro hu1
      obtain ⟨i, hi⟩ := u.2
      fin_cases i <;> contradiction
    exact aux 1 0 hu1 h.symm (by decide)
  · exact aux 0 1 hu h (by decide)

def axis (k : BaseField) (i : Fin 2) : NonzeroVec k 1 :=
  ⟨fun j => if j = i then k.one else k.zero, ⟨i, by simpa using k.zero_ne_one.symm⟩⟩

theorem outside_unique (k : BaseField) (x : ProjSpace k 3) (u v : ProjSpace k 1)
    (hn : ¬ lineP3 k x) (hu : blowUpEq k x u) (hv : blowUpEq k x v) : u = v := by
  induction x using Quotient.inductionOn with | _ x =>
  induction u using Quotient.inductionOn with | _ u =>
  induction v using Quotient.inductionOn with | _ v =>
  change ¬ (x.1 2 = k.zero ∧ x.1 3 = k.zero) at hn
  change k.mul (x.1 2) (u.1 1) = k.mul (x.1 3) (u.1 0) at hu
  change k.mul (x.1 2) (v.1 1) = k.mul (x.1 3) (v.1 0) at hv
  apply proj_unique
  by_cases h2 : x.1 2 = k.zero
  · have h3 : x.1 3 ≠ k.zero := fun h3 => hn ⟨h2, h3⟩
    have zu : u.1 0 = k.zero := cancel k h3 (by rw [← hu, h2, k.mul_comm k.zero, mulzero, mulzero])
    have zv : v.1 0 = k.zero := cancel k h3 (by rw [← hv, h2, k.mul_comm k.zero, mulzero, mulzero])
    simp only [zu, zv, k.mul_comm k.zero, mulzero]
  · apply cancel k h2
    calc
      k.mul (x.1 2) (k.mul (u.1 0) (v.1 1)) =
          k.mul (u.1 0) (k.mul (x.1 3) (v.1 0)) := by rw [reorder k (x.1 2), hv]
      _ = k.mul (v.1 0) (k.mul (x.1 3) (u.1 0)) := by
        simp only [k.mul_assoc, k.mul_comm, reorder]
      _ = k.mul (x.1 2) (k.mul (u.1 1) (v.1 0)) := by
        rw [← hu]
        simp only [k.mul_assoc, k.mul_comm, reorder]

theorem strict_unique (k : BaseField) (x : ProjSpace k 3) (u v : ProjSpace k 1)
    (hu : blowUpEq k x u) (hv : blowUpEq k x v)
    (su : strictTransformH k ⟨(x,u),hu⟩) (sv : strictTransformH k ⟨(x,v),hv⟩) : u = v := by
  induction u using Quotient.inductionOn with | _ u =>
  induction v using Quotient.inductionOn with | _ v =>
  have eu : u.1 1 = k.zero := su.2
  have ev : v.1 1 = k.zero := sv.2
  exact proj_unique k u v (by simp only [eu, ev, k.mul_comm k.zero, mulzero])

def onAxis (k : BaseField) (x : ProjSpace k 3) (h : hyperplaneP3 k x) :
    BlowUpP3Line k := ⟨(x, Quotient.mk _ (axis k 0)), by
  induction x using Quotient.inductionOn with | _ x =>
  change x.1 3 = k.zero at h
  change k.mul (x.1 2) ((axis k 0).1 1) = k.mul (x.1 3) ((axis k 0).1 0)
  simp [axis, h, mulzero, k.mul_comm k.zero]⟩

def linePoint (k : BaseField) : NonzeroVec k 3 :=
  ⟨fun j => if j = 0 then k.one else k.zero, ⟨0, by simpa using k.zero_ne_one.symm⟩⟩

def onLine (k : BaseField) (i : Fin 2) : BlowUpP3Line k :=
  ⟨(Quotient.mk _ (linePoint k), Quotient.mk _ (axis k i)), by
    change k.mul ((linePoint k).1 2) ((axis k i).1 1) =
      k.mul ((linePoint k).1 3) ((axis k i).1 0)
    have h2 : (linePoint k).1 2 = k.zero := by simp [linePoint]
    have h3 : (linePoint k).1 3 = k.zero := by simp [linePoint]
    rw [h2, h3, k.mul_comm k.zero, k.mul_comm k.zero, mulzero, mulzero]⟩

def constCohom (A : Type) [CommRing A] : EvenCohomRing where
  H := fun _ => A
  zero := fun _ => 0
  add := fun _ => (· + ·)
  neg := fun _ => Neg.neg
  one := 1
  cup := (· * ·)
  add_assoc := fun _ => add_assoc
  zero_add := fun _ => zero_add
  add_comm := fun _ => add_comm
  add_left_neg := fun _ => neg_add_cancel
  cup_one := mul_one
  cup_add_right := mul_add

def constMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    GradedRingHom (constCohom A) (constCohom B) :=
  ⟨fun _ x => f x, fun _ => f.map_zero, fun _ => f.map_add, f.map_one, f.map_mul⟩

def firstGysin : GysinMap (constCohom ℤ) (constCohom (ℤ × ℤ)) where
  pull := constMap (RingHom.fst ℤ ℤ)
  push a := (a, 0)
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula := by
    intro _ _ b a
    change ℤ at a
    change (ℤ × ℤ) at b
    change (b.1 * a, 0) = (b.1 * a, b.2 * 0)
    rw [mul_zero]

def secondGysin : GysinMap (constCohom ℤ) (constCohom (ℤ × ℤ)) where
  pull := constMap (RingHom.snd ℤ ℤ)
  push a := (0, a)
  push_zero := rfl
  push_add _ _ := rfl
  proj_formula := by
    intro _ _ b a
    change ℤ at a
    change (ℤ × ℤ) at b
    change (0, b.2 * a) = (b.1 * 0, b.2 * a)
    rw [mul_zero]

def exampleData : BlowUpCohomologyData where
  HX := constCohom ℤ
  HY := constCohom ℤ
  HZ := constCohom ℤ
  HW := constCohom (ℤ × ℤ)
  HE := constCohom ℤ
  HY1 := constCohom ℤ
  pi_pull := constMap ((RingHom.id ℤ).prod (RingHom.id ℤ))
  iY_pull := constMap (RingHom.id ℤ)
  pE_pull := constMap (RingHom.id ℤ)
  pi1_pull := constMap (RingHom.id ℤ)
  pi1_pull_inv := constMap (RingHom.id ℤ)
  pi1_left_inv _ _ := rfl
  pi1_right_inv _ _ := rfl
  j1 := firstGysin
  j2 := ⟨constMap (RingHom.id ℤ), id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  jE := secondGysin
  sq_strict _ _ := rfl
  sq_exc _ _ := rfl
  mult := 1
  strict_transform_class := rfl
  blowup_h4_inj := by
    intro a c b d h
    change ℤ at a c b d
    change (a + 0, a + b) = (c + 0, c + d) at h
    have e : a = c := by simpa using congrArg Prod.fst h
    have h' := congrArg Prod.snd h
    change a + b = c + d at h'
    rw [e] at h'
    exact ⟨e, @add_left_cancel ℤ _ _ c b d h'⟩

end OMA.P_mo_281762

open OMA.P_mo_281762

theorem OMA.solution : type_of% @OMA.S_mo_281762.main := by
  refine ⟨fun D b => ⟨formula D b, obstruct D b⟩, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨x,u⟩,hu⟩ ⟨⟨y,v⟩,hv⟩ hn _ (e : x = y)
      subst y
      exact Subtype.ext (congrArg (Prod.mk x) (outside_unique k x u v hn hu hv))
    · intro x
      induction x using Quotient.inductionOn with | _ x =>
      intro h
      change ¬ (x.1 2 = k.zero ∧ x.1 3 = k.zero) at h
      let u : NonzeroVec k 1 := ⟨fun j => if j = 0 then x.1 2 else x.1 3, by
        by_cases e : x.1 2 = k.zero
        · exact ⟨1, by simpa using fun f => h ⟨e, f⟩⟩
        · exact ⟨0, by simpa using e⟩⟩
      exact ⟨⟨(Quotient.mk _ x, Quotient.mk _ u), by
        change k.mul (x.1 2) (u.1 1) = k.mul (x.1 3) (u.1 0)
        simpa [u] using k.mul_comm (x.1 2) (x.1 3)⟩, h, rfl⟩
    · rintro ⟨⟨x,u⟩,hu⟩ ⟨⟨y,v⟩,hv⟩ su sv (e : x = y)
      subst y
      exact Subtype.ext (congrArg (Prod.mk x) (strict_unique k x u v hu hv su sv))
    · exact fun x h => ⟨onAxis k x h, ⟨h, by change (axis k 0).1 1 = k.zero; simp [axis]⟩, rfl⟩
    · exact ⟨onLine k 0, ⟨by change (linePoint k).1 3 = k.zero; simp [linePoint],
        by change (axis k 0).1 1 = k.zero; simp [axis]⟩,
        by change (linePoint k).1 2 = k.zero ∧ (linePoint k).1 3 = k.zero; simp [linePoint]⟩
    · refine ⟨onLine k 1, ?_, fun h => k.zero_ne_one.symm ?_⟩
      · change (linePoint k).1 2 = k.zero ∧ (linePoint k).1 3 = k.zero
        simp [linePoint]
      · have e : (axis k 1).1 1 = k.zero := h.2
        simpa [axis] using e
    · rintro ⟨⟨x,u⟩,hu⟩
      induction x using Quotient.inductionOn with | _ x =>
      induction u using Quotient.inductionOn with | _ u =>
      change k.mul (x.1 2) (u.1 1) = k.mul (x.1 3) (u.1 0) at hu
      change x.1 3 = k.zero ↔
        (x.1 3 = k.zero ∧ u.1 1 = k.zero) ∨ (x.1 2 = k.zero ∧ x.1 3 = k.zero)
      refine ⟨fun h => ?_, fun h => h.elim And.left And.right⟩
      by_cases e : x.1 2 = k.zero
      · exact Or.inr ⟨e,h⟩
      · apply Or.inl
        refine ⟨h, cancel k e ?_⟩
        rw [hu, h, k.mul_comm k.zero, mulzero, mulzero]
  · refine ⟨exampleData, (1 : ℤ), rfl, ?_⟩
    change ((1 : ℤ), (0 : ℤ)) ≠ (1, 1)
    decide
