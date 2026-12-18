import OMAStatements.S_mo_137438
import Mathlib.Tactic

open OMA.S_mo_137438

namespace OMA.P_mo_137438

theorem categorical {G V : Type} (A : GroupAction G V) :
    isCategoricalQuotient A (coarseProj A) := by
  constructor
  · intro g x
    exact (Quotient.sound (s := orbitSetoid A) (a := x) (b := A.act g x) ⟨g, rfl⟩).symm
  · intro Z f hf
    refine ⟨Quotient.lift f (fun x y ⟨g, hg⟩ => by rw [← hg, hf g x]), fun _ => rfl, ?_⟩
    intro k hk
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact hk x

theorem coarseUnique {G V M : Type} (A : GroupAction G V) (π : V → M)
    (hp : isCategoricalQuotient A π) :
    ∃ φ : CoarseModuli A → M,
      ((∀ x, φ (coarseProj A x) = π x) ∧
       (∀ m1 m2, φ m1 = φ m2 → m1 = m2) ∧
       (∀ y, ∃ m, φ m = y)) ∧
      ∀ φ', (∀ x, φ' (coarseProj A x) = π x) → φ' = φ := by
  obtain ⟨φ, hφ, huniq⟩ := (categorical A).2 M π hp.1
  obtain ⟨ψ, hψ, _⟩ := hp.2 _ (coarseProj A) (categorical A).1
  have hleft x : ψ (φ x) = x := by
    induction x using Quotient.inductionOn with
    | _ x => exact (congrArg ψ (hφ x)).trans (hψ x)
  obtain ⟨_, _, huniq'⟩ := hp.2 M π hp.1
  have hright : (fun y => φ (ψ y)) = id :=
    (huniq' (fun y => φ (ψ y)) (fun x => (congrArg φ (hψ x)).trans (hφ x))).trans
      (huniq' id (fun _ => rfl)).symm
  exact ⟨φ, ⟨hφ, fun a b hab => (hleft a).symm.trans ((congrArg ψ hab).trans (hleft b)),
    fun y => ⟨ψ y, congrFun hright y⟩⟩, huniq⟩

theorem separation {G V I Z : Type} (A : GroupAction G V) (F : I → V → Z)
    (hF : ∀ i, isGInvariant A (F i)) :
    separatesOrbits A F ↔ Function.Injective (inducedModuliMap A F hF) := by
  constructor
  · intro hs a b hab
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact Quotient.sound (hs x y fun i => congrFun hab i)
  · intro hi x y h
    have he : inducedModuliMap A F hF (coarseProj A x) =
        inducedModuliMap A F hF (coarseProj A y) := funext h
    exact Quotient.exact (hi he)

section

variable {U : Type} (UG : AbelianUnitGroup U)

instance : Std.Associative UG.mul := ⟨UG.mul_assoc⟩
instance : Std.Commutative UG.mul := ⟨UG.mul_comm⟩

theorem right_id (a : U) : UG.mul a UG.one = a := by
  rw [UG.mul_comm, UG.one_mul]

theorem cancel_unit {a b c : U} (h : UG.mul a c = UG.mul b c) : a = b := by
  have he := congrArg (fun z => UG.mul (UG.inv c) z) h
  calc
    a = UG.mul (UG.inv c) (UG.mul a c) := by
      rw [UG.mul_comm a c, ← UG.mul_assoc, UG.mul_left_inv, UG.one_mul]
    _ = UG.mul (UG.inv c) (UG.mul b c) := he
    _ = b := by rw [UG.mul_comm b c, ← UG.mul_assoc, UG.mul_left_inv, UG.one_mul]

theorem inv_mul (a b : U) :
    UG.inv (UG.mul a b) = UG.mul (UG.inv a) (UG.inv b) := by
  apply cancel_unit UG (c := UG.mul a b)
  rw [UG.mul_left_inv]
  calc
    UG.one = UG.mul (UG.mul (UG.inv a) a) (UG.mul (UG.inv b) b) := by
      rw [UG.mul_left_inv, UG.mul_left_inv, UG.one_mul]
    _ = _ := by ac_rfl

end

theorem ratio_cocycle {G V U : Type} (A : GroupAction G V) (UG : AbelianUnitGroup U)
    {a b : G → V → U} (ha : isLinearization A UG a) (hb : isLinearization A UG b) :
    isLinearization A UG (ratioLin UG a b) := by
  constructor
  · intro x
    unfold ratioLin
    rw [ha.1, hb.1, UG.mul_comm, UG.mul_left_inv]
  · intro g h x
    unfold ratioLin
    rw [ha.2, hb.2, inv_mul]
    ac_rfl

end OMA.P_mo_137438

open OMA.P_mo_137438

theorem OMA.solution : type_of% @OMA.S_mo_137438.main := by
  refine ⟨?_, ?_, fun G V I Z A F hF => separation A F hF, ?_⟩
  · intro G V A
    refine ⟨A.act_one, ?_, ?_, ?_, ?_, categorical A, fun _ => coarseUnique A⟩
    · intro x g h hg hh
      change A.act g x = x at hg
      change A.act h x = x at hh
      change A.act (A.mul g h) x = x
      rw [A.act_mul, hh, hg]
    · intro x g hg
      change A.act g x = x at hg
      change A.act (A.inv g) x = x
      exact (congrArg (A.act (A.inv g)) hg).symm.trans
        (by rw [← A.act_mul, A.mul_left_inv, A.act_one])
    · rintro x y h g rfl
      unfold stab
      rw [A.act_mul, A.act_mul]
      have hinj (k : G) : Function.Injective (A.act k) :=
        (show Function.LeftInverse (A.act (A.inv k)) (A.act k) from
          fun z => by rw [← A.act_mul, A.mul_left_inv, A.act_one]).injective
      have he : A.act (A.inv h) (A.act h x) = x := by
        rw [← A.act_mul, A.mul_left_inv, A.act_one]
      constructor
      · intro hg
        exact (congrArg (A.act (A.inv h)) hg).trans he
      · intro hg
        exact hinj (A.inv h) (hg.trans he.symm)
    · intro x y
      exact ⟨Quotient.exact, fun h => Quotient.sound (s := orbitSetoid A) h⟩
  · intro G V U A UG
    refine ⟨?_, fun _ _ => ratio_cocycle A UG, ?_, ?_, ?_⟩
    · intro lam chi hl hc
      constructor
      · intro x
        unfold twistLin
        rw [hl.1, hc.1, UG.one_mul]
      · intro g h x
        unfold twistLin
        rw [hl.2, hc.2]
        ac_rfl
    · intro a b x ha hb hc
      have hr := ratio_cocycle A UG ha hb
      refine ⟨hr.1 x, fun g h => (hr.2 g h x).trans ?_⟩
      rw [hc g (A.act h x) x]
    · intro s
      constructor
      · intro x
        unfold coboundaryLin
        rw [A.act_one, UG.mul_comm, UG.mul_left_inv]
      · intro g h x
        unfold coboundaryLin
        rw [A.act_mul, UG.mul_assoc, ← UG.mul_assoc (UG.inv (s (A.act h x))),
          UG.mul_left_inv, UG.one_mul]
    · intro lam s
      have hc g x : UG.mul (coboundaryLin A UG s g x) (s x) = s (A.act g x) := by
        unfold coboundaryLin
        rw [UG.mul_assoc, UG.mul_left_inv, right_id]
      exact ⟨fun h g x => cancel_unit UG ((h g x).trans (hc g x).symm),
        fun h g x => (congrArg (fun u => UG.mul u (s x)) (h g x)).trans (hc g x)⟩
  · have hs : separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) := by
      intro x y h
      have he : x * x = y * y := h ()
      have hz : (x - y) * (x + y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with hz | hz
      · exact ⟨false, by change x = y; omega⟩
      · exact ⟨true, by change -x = y; omega⟩
    refine ⟨⟨rfl, rfl⟩, ?_, ?_, hs, fun hF _ _ h => (separation _ _ hF).mp hs h⟩
    · intro x hx g
      cases g
      · change x = x ↔ false = false
        simp
      · change -x = x ↔ true = false
        simp only [Bool.true_eq_false, iff_false]
        omega
    · intro g x
      cases g
      · rfl
      · change (-x) * (-x) = x * x
        ring
