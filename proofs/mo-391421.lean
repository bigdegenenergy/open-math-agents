import OMAStatements.S_mo_391421
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel

open OMA.S_mo_391421

namespace OMA.P_mo_391421

def algGroup (L : LieGroupData) : AddCommGroup L.Alg :=
  letI : Add L.Alg := ⟨L.algAdd⟩
  letI : Neg L.Alg := ⟨L.algNeg⟩
  letI : Zero L.Alg := ⟨L.algZero⟩
  { AddGroup.ofRightAxioms L.algAdd_assoc L.algAdd_zero L.algAdd_right_neg with
    add_comm := L.algAdd_comm }

theorem invInv (L : LieGroupData) (g : L.Carrier) : L.inv (L.inv g) = g := by
  calc
    L.inv (L.inv g) = L.mul (L.inv (L.inv g)) L.one := (L.mul_one _).symm
    _ = L.mul (L.inv (L.inv g)) (L.mul (L.inv g) g) := by rw [L.mul_left_inv]
    _ = g := by rw [← L.mul_assoc, L.mul_left_inv, L.one_mul]

theorem orbitCancel (L : LieGroupData) (a b c : L.Alg) :
    L.algAdd (L.algAdd a c) (L.algAdd b (L.algNeg c)) = L.algAdd a b := by
  letI := algGroup L
  change (a + c) + (b + -c) = a + b
  abel

theorem addSwap (L : LieGroupData) (a b c d : L.Alg) :
    L.algAdd (L.algAdd a b) (L.algAdd c d) = L.algAdd (L.algAdd a c) (L.algAdd b d) := by
  letI := algGroup L
  change (a + b) + (c + d) = (a + c) + (b + d)
  abel

theorem negAdd (L : LieGroupData) (a b : L.Alg) :
    L.algAdd (L.algNeg a) (L.algNeg b) = L.algNeg (L.algAdd a b) := by
  letI := algGroup L
  change -a + -b = -(a + b)
  abel

theorem connection_eq {G H : LieGroupData} {P : PrincipalBundle G}
    {EQ : EquivariantPrincipalBundle G H} (a b : AssocPrincipalConnection P EQ)
    (h : a.form = b.form) : a = b := by
  cases a
  cases b
  cases h
  rfl

end OMA.P_mo_391421

open OMA.P_mo_391421

theorem OMA.solution : type_of% @OMA.S_mo_391421.main := by
  intro G H P EQ ωP ωQ hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    change Quot.mk _ (p, EQ.Q.act q H.one) = Quot.mk _ (p, q)
    rw [EQ.Q.act_one]
  · intro x h₁ h₂
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    change Quot.mk _ (p, EQ.Q.act (EQ.Q.act q h₁) h₂) =
      Quot.mk _ (p, EQ.Q.act q (H.mul h₁ h₂))
    rw [EQ.Q.act_mul]
  · intro x h
    refine Quot.inductionOn x ?_
    rintro ⟨p, q⟩
    change Quot.mk _ (p, EQ.proj (EQ.Q.act q h)) = Quot.mk _ (p, EQ.proj q)
    rw [EQ.proj_actH]
  let raw : RawAssocTan P EQ → H.Alg := fun r =>
    H.algAdd (ωQ.form r.q r.vq) (ωQ.form r.q (EQ.fundG r.q (ωP.form r.p r.vp)))
  have respects : ∀ a b, AssocTanRel P EQ a b → raw a = raw b := by
    intro a b hab
    cases hab with
    | diag g =>
      dsimp only [raw]
      rw [hG, ωP.form_equiv, invInv, ← EQ.dActG_fundG, hG]
    | orbit ξ =>
      dsimp only [raw]
      rw [ωP.form_add, ωP.form_neg, ωP.form_fund, EQ.fundG_add, EQ.fundG_neg]
      simp only [ωQ.form_add, ωQ.form_neg]
      exact (orbitCancel H _ _ _).symm
  have onZero : ∀ p q vp vq, ωP.form p vp = G.algZero →
      raw ⟨p, q, vp, vq⟩ = ωQ.form q vq := by
    intro p q vp vq hp
    dsimp only [raw]
    rw [hp, EQ.fundG_zero, ωQ.form_zero, H.algAdd_zero]
  let ω : AssocPrincipalConnection P EQ :=
    { form := Quot.lift raw respects
      form_zero := by
        intro p q
        change raw ⟨p, q, P.space.tZero p, EQ.Q.space.tZero q⟩ = _
        rw [onZero _ _ _ _ (ωP.form_zero p), ωQ.form_zero]
      form_add := by
        intro p q a b c d
        change raw ⟨p, q, P.space.tAdd a b, EQ.Q.space.tAdd c d⟩ =
          H.algAdd (raw ⟨p, q, a, c⟩) (raw ⟨p, q, b, d⟩)
        dsimp only [raw]
        rw [ωP.form_add, EQ.fundG_add]
        simp only [ωQ.form_add]
        exact addSwap H _ _ _ _
      form_neg := by
        intro p q a b
        change raw ⟨p, q, P.space.tNeg a, EQ.Q.space.tNeg b⟩ = H.algNeg (raw ⟨p, q, a, b⟩)
        dsimp only [raw]
        rw [ωP.form_neg, EQ.fundG_neg]
        simp only [ωQ.form_neg]
        exact negAdd H _ _
      form_equiv := by
        intro τ h
        refine Quot.inductionOn τ ?_
        intro r
        change raw ⟨r.p, EQ.Q.act r.q h, r.vp, EQ.Q.dAct h r.vq⟩ = H.Ad (H.inv h) (raw r)
        dsimp only [raw]
        rw [← EQ.dActH_fundG]
        simp only [ωQ.form_equiv, H.ad_add]
      form_fund := by
        intro x ζ
        refine Quot.inductionOn x ?_
        rintro ⟨p, q⟩
        change raw ⟨p, q, P.space.tZero p, EQ.Q.fund q ζ⟩ = ζ
        rw [onZero _ _ _ _ (ωP.form_zero p), ωQ.form_fund] }
  refine ⟨ω, onZero, ?_⟩
  intro ω' hω'
  apply connection_eq
  funext τ
  refine Quot.inductionOn τ ?_
  rintro ⟨p, q, vp, vq⟩
  let ξ := ωP.form p vp
  let v := P.space.tAdd vp (P.space.tNeg (P.fund p ξ))
  let w := EQ.Q.space.tAdd vq (EQ.fundG q ξ)
  have hp : ωP.form p v = G.algZero := by
    dsimp only [v]
    rw [ωP.form_add, ωP.form_neg, ωP.form_fund, G.algAdd_right_neg]
  change ω'.form (assocTanMk P EQ p q vp vq) = ω.form (assocTanMk P EQ p q vp vq)
  have hs : assocTanMk P EQ p q vp vq = assocTanMk P EQ p q v w :=
    Quot.sound (AssocTanRel.orbit ⟨p, q, vp, vq⟩ ξ)
  rw [hs, hω' _ _ _ _ hp]
  exact (onZero _ _ _ _ hp).symm
