import OMAStatements.S_mo_207758
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.End

open OMA.S_mo_207758

namespace OMA.P_mo_207758

def asGroup (G : Grp) : Group G.Carrier where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

theorem nerve_ext {H G : Grp} {f g : NerveMap H G} (h : f.f1 = g.f1) : f = g := by
  have h₂ : f.f2 = g.f2 := by
    funext ⟨x, y⟩
    exact Prod.ext ((f.d2_comm x y).trans (h ▸ (g.d2_comm x y).symm))
      ((f.d0_comm x y).trans (h ▸ (g.d0_comm x y).symm))
  cases f
  cases g
  cases h
  cases h₂
  rfl

def nerveOf {H G : Grp} (f : GrpHom H G) : NerveMap H G :=
  ⟨f.toFun, fun p => (f.toFun p.1, f.toFun p.2), f.map_one,
    fun _ _ => rfl, fun x y => (f.map_mul x y).symm, fun _ _ => rfl,
    fun _ => by rw [f.map_one], fun _ => by rw [f.map_one]⟩

def htpyOf {H G : Grp} {f g : NerveMap H G} (a : G.Carrier)
    (h : ∀ x, G.mul (f.f1 x) a = G.mul a (g.f1 x)) : NerveHtpy f g :=
  ⟨a, fun x => G.mul (f.f1 x) a, fun _ => rfl, fun x => (h x).symm⟩

def conjSetoid (H G : Grp) : Setoid (GrpHom H G) := by
  letI := asGroup G
  refine ⟨HomConj, ⟨fun f => ⟨G.one, fun x => (G.mul_one _).trans (G.one_mul _).symm⟩, ?_, ?_⟩⟩
  · rintro f g ⟨a, ha⟩
    refine ⟨a⁻¹, fun x => ?_⟩
    change ∀ x, f.toFun x * a = a * g.toFun x at ha
    change g.toFun x * a⁻¹ = a⁻¹ * f.toFun x
    simpa only [← mul_assoc, mul_inv_cancel_right, inv_mul_cancel, one_mul] using
      (congrArg (fun t => a⁻¹ * (t * a⁻¹)) (ha x)).symm
  · rintro f g k ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun x => ?_⟩
    change ∀ x, f.toFun x * a = a * g.toFun x at ha
    change ∀ x, g.toFun x * b = b * k.toFun x at hb
    change f.toFun x * (a * b) = (a * b) * k.toFun x
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]

theorem class_exact {H G : Grp} {f g : GrpHom H G}
    (h : (Quot.mk _ f : ConjClass H G) = Quot.mk _ g) : HomConj f g :=
  @Quotient.exact _ (conjSetoid H G) f g h

noncomputable def autOf {G : Grp} (e : NerveSelfEquiv G) : GrpAut G := by
  letI := asGroup G
  let f := nervePi1 e.toMap
  have hi : Function.Injective f.toFun := by
    intro x y h
    have ht (z) : e.invMap.f1 (f.toFun z) * e.left_htpy.h0 = e.left_htpy.h0 * z :=
      (e.left_htpy.lower_tri z).trans (e.left_htpy.upper_tri z).symm
    exact mul_left_cancel ((ht x).symm.trans (by rw [h, ht]))
  have hs : Function.Surjective f.toFun := by
    intro x
    let a := e.right_htpy.h0
    refine ⟨e.invMap.f1 (a⁻¹ * (x * a)), mul_right_cancel (b := a) ?_⟩
    have ht (z) : f.toFun (e.invMap.f1 z) * a = a * z :=
      (e.right_htpy.lower_tri z).trans (e.right_htpy.upper_tri z).symm
    rw [ht, mul_inv_cancel_left]
  let E := Equiv.ofBijective f.toFun ⟨hi, hs⟩
  refine ⟨f, ⟨E.symm, hi ?_, fun x y => hi ?_⟩, E.left_inv, E.right_inv⟩
  · exact (E.right_inv G.one).trans f.map_one.symm
  · exact (E.right_inv _).trans ((congrArg₂ G.mul (E.right_inv x) (E.right_inv y)).symm.trans
      (f.map_mul _ _).symm)

@[simp] theorem aut_fun {G : Grp} (e : NerveSelfEquiv G) (x : G.Carrier) :
    (autOf e).toHom.toFun x = e.toMap.f1 x := by
  unfold autOf
  rfl

def selfOf {G : Grp} (a : GrpAut G) : NerveSelfEquiv G :=
  ⟨nerveOf a.toHom, nerveOf a.invHom,
    htpyOf G.one (fun x => by change G.mul (a.invHom.toFun (a.toHom.toFun x)) G.one = G.mul G.one x; rw [a.left_inv, G.mul_one, G.one_mul]),
    htpyOf G.one (fun x => by change G.mul (a.toHom.toFun (a.invHom.toFun x)) G.one = G.mul G.one x; rw [a.right_inv, G.mul_one, G.one_mul])⟩

def permGroup : Grp :=
  ⟨Equiv.Perm (Fin 3), 1, (· * ·), Inv.inv, mul_assoc, one_mul, mul_one,
    inv_mul_cancel, mul_inv_cancel⟩

theorem perm_center (z : Equiv.Perm (Fin 3)) (h : ∀ x : Equiv.Perm (Fin 3), x * z = z * x) :
    z = 1 := by
  have hz (i j : Fin 3) (hij : i ≠ j) : z i = i ∨ z i = j := by
    have he := congrArg (fun p : Equiv.Perm (Fin 3) => p i) (h (Equiv.swap i j))
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at he
    by_cases hi : z i = i
    · exact Or.inl hi
    by_cases hj : z i = j
    · exact Or.inr hj
    rw [Equiv.swap_apply_of_ne_of_ne hi hj] at he
    exact (hij (z.injective he)).elim
  apply Equiv.ext
  intro i
  change z i = i
  have others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j, k, hij, hik, hjk⟩ := others i
  rcases hz i j hij with he | he
  · exact he
  rcases hz i k hik with hf | hf
  · exact hf
  exact (hjk (he.symm.trans hf)).elim

def cup : MapToKA2 z2Grp z2Ab :=
  ⟨(· && ·), fun _ => rfl, fun g => by cases g <;> rfl,
    fun x y z => by cases x <;> cases y <;> cases z <;> rfl⟩

def twist : ProdSelfMap z2Grp z2Ab :=
  ⟨nerveId _, fun x y a => xor a (x && y),
    fun g => by cases g <;> rfl, fun g => by cases g <;> rfl,
    fun x y z a b c d => by
      cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [z2Ab, z2Grp]⟩

theorem obstruction (β : Bool → Bool) (h : β false = false) :
    true ≠ xor (β true) (xor (β false) (β true)) := by
  rw [h]
  cases β true <;> decide

end OMA.P_mo_207758

open OMA.P_mo_207758

theorem OMA.solution : type_of% @OMA.S_mo_207758.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro H G
    refine ⟨⟨Quot.lift nervePi1 ?_, fun _ => rfl, ?_, fun f => ⟨Quot.mk _ (nerveOf f), by cases f; rfl⟩⟩,
      ⟨Quot.lift (fun f => Quot.mk _ (nervePi1 f)) ?_, fun _ => rfl, ?_, ?_⟩⟩
    · rintro f g ⟨h, hh⟩
      congr 1
      apply nerve_ext
      funext x
      simpa [hh, G.mul_one, G.one_mul] using (h.lower_tri x).trans (h.upper_tri x).symm
    · intro x y
      induction x using Quot.ind with | mk f =>
      induction y using Quot.ind with | mk g =>
      intro h
      exact congrArg (Quot.mk _) (nerve_ext (congrArg GrpHom.toFun h))
    · rintro f g ⟨h⟩
      exact Quot.sound ⟨h.h0, fun x => (h.lower_tri x).trans (h.upper_tri x).symm⟩
    · intro x y
      induction x using Quot.ind with | mk f =>
      induction y using Quot.ind with | mk g =>
      intro h
      obtain ⟨a, ha⟩ := class_exact h
      exact Quot.sound ⟨htpyOf a ha⟩
    · intro y
      induction y using Quot.ind with | mk f =>
      exact ⟨Quot.mk _ (nerveOf f), by cases f; rfl⟩
  · intro G
    let forget : OutGrp G → ConjClass G G := Quot.lift (fun a => Quot.mk _ a.toHom)
      (fun _ _ h => Quot.sound h)
    let dnb : HomotopyAut G → OutGrp G := Quot.lift (fun e => Quot.mk _ (autOf e)) (by
      rintro f g ⟨h⟩
      exact Quot.sound ⟨h.h0, fun x => by
        rw [aut_fun, aut_fun]
        exact (h.lower_tri x).trans (h.upper_tri x).symm⟩)
    have hi : ∀ x y, dnb x = dnb y → x = y := by
      intro x y
      induction x using Quot.ind with | mk f =>
      induction y using Quot.ind with | mk g =>
      intro h
      have hc : (Quot.mk _ (autOf f).toHom : ConjClass G G) =
          Quot.mk _ (autOf g).toHom := congrArg forget h
      obtain ⟨a, ha⟩ := class_exact hc
      exact Quot.sound ⟨htpyOf a (fun x => by simpa only [aut_fun] using ha x)⟩
    refine ⟨dnb, ⟨hi, ?_⟩, ?_, fun _ _ hm x y h => hm x y (hi _ _ h)⟩
    · intro y
      induction y using Quot.ind with | mk a =>
      refine ⟨Quot.mk _ (selfOf a), Quot.sound ⟨G.one, fun x => ?_⟩⟩
      rw [aut_fun]
      exact (G.mul_one _).trans (G.one_mul _).symm
    · intro f g
      refine ⟨autOf f, autOf g, rfl, rfl, fun e h => Quot.sound ⟨G.one, fun x => ?_⟩⟩
      simp only [grpAutComp, aut_fun, h, nerveComp, G.mul_one, G.one_mul]
  · intro G
    refine ⟨fun h => ⟨h.h0, fun x => (h.lower_tri x).trans (h.upper_tri x).symm⟩,
      fun _ => rfl, ⟨?_, fun ⟨z, hz⟩ => ⟨htpyOf z hz, rfl⟩⟩⟩
    intro f g h
    have h₀ : f.h0 = g.h0 := congrArg Subtype.val h
    have hd : f.diag = g.diag := by
      funext x
      rw [← f.lower_tri, ← g.lower_tri, h₀]
    cases f
    cases g
    cases h₀
    cases hd
    rfl
  · refine ⟨permGroup, ?_, fun z => perm_center _ z.property, fun h => perm_center _ (fun x =>
      (h.lower_tri x).trans (h.upper_tri x).symm)⟩
    exact ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, by
      change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
        Equiv.swap 1 2 * Equiv.swap 0 1
      decide +kernel⟩
  · refine ⟨htpyOf (1, 0) (fun x => Prod.ext (Int.add_comm x.1 1) (Int.add_comm x.2 0)), ?_⟩
    change ((1, 0) : Int × Int) ≠ (0, 0)
    decide
  · refine ⟨cup, ?_⟩
    rintro ⟨β, h₀, h⟩
    exact obstruction β h₀ (h true true)
  · refine ⟨twist, ?_, rfl, fun a => by cases a <;> rfl, ?_⟩
    · have h : (prodSelfComp twist twist).onFiber = (prodSelfId z2Grp z2Ab).onFiber := by
        funext x y a
        cases x <;> cases y <;> cases a <;> rfl
      exact ProdSelfMap.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨rfl, h⟩
    · rintro ⟨_, β, h₀, h⟩
      exact obstruction β h₀ (h true true false)
