import OMAStatements.S_mo_420525
import Mathlib.Tactic

open OMA.S_mo_420525

namespace OMA.P_mo_420525

lemma abgrp_neg_neg (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
  calc G.neg (G.neg x) = G.add (G.neg (G.neg x)) G.zero := (G.add_zero _).symm
  _ = G.add (G.neg (G.neg x)) (G.add (G.neg x) x) := by rw [G.add_left_neg]
  _ = G.add (G.add (G.neg (G.neg x)) (G.neg x)) x := (G.add_assoc _ _ _).symm
  _ = x := by rw [G.add_left_neg, G.zero_add]

lemma torus_char (φ : TorusH1Coh) (h1 : torusKron φ torusA = 1)
    (h2 : torusKron φ torusB = 0) : φ = torusADual := by
  obtain ⟨va, vb, vd, h⟩ := φ
  simp only [torusKron, torusA, torusB] at h1 h2
  simp only [torusADual, TorusH1Coh.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

lemma torusH2_ext {x y : TorusH2} (h : x.chain = y.chain) : x = y := by
  cases x; cases y; cases h; rfl

lemma coh_ext {x y : TorusH1Coh} (h1 : x.va = y.va) (h2 : x.vb = y.vb) (h3 : x.vd = y.vd) :
    x = y := by
  cases x; cases y; simp only at h1 h2 h3; subst h1 h2 h3; rfl

abbrev intGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  add_assoc := fun x y z => Int.add_assoc x y z
  zero_add := fun x => Int.zero_add x
  add_zero := fun x => Int.add_zero x
  add_left_neg := fun x => Int.add_left_neg x
  add_comm := fun x y => Int.add_comm x y

def exK : KnotComplementData where
  H1X := intGrp
  H2Rel := intGrp
  H3Rel := intGrp
  H1CohX := intGrp
  H1Bdry := torusH1Grp
  H2Bdry := torusH2Grp
  H1CohBdry := torusH1CohGrp
  bdry2 := ⟨fun (n : Int) => ((0 : Int), n), fun a b => by
    show ((0 : Int), a + b) = ((0 : Int) + 0, a + b)
    simp⟩
  bdry3 := ⟨fun (n : Int) => (⟨⟨-n, n⟩, by
      show TorusC1.mk (-n + n) (-n + n) (-(-n + n)) = ⟨0, 0, 0⟩
      simp⟩ : TorusH2), fun a b => torusH2_ext (by
    show TorusC2.mk (-(a + b)) (a + b) = TorusC2.mk (-a + -b) (a + b)
    congr 1; omega)⟩
  iPush := ⟨fun (x : Int × Int) => x.1, fun _ _ => rfl⟩
  iStar := ⟨fun (n : Int) => (⟨n, 0, n, by omega⟩ : TorusH1Coh), fun a b =>
    coh_ext rfl (Int.add_zero 0).symm rfl⟩
  FPush1 := ⟨fun x => x, fun _ _ => rfl⟩
  FPush2 := ⟨fun x => x, fun _ _ => rfl⟩
  FStar := ⟨fun x => x, fun _ _ => rfl⟩
  kronX := fun (α x : Int) => α * x
  kronBdry := fun β x => torusKron β x
  capX := fun (α : Int) _ => α
  capBdry := fun β σ => torusCap β σ
  fundX := (1 : Int)
  muStar := (1 : Int)
  seifertClass := (1 : Int)
  kronX_zero_right := fun α => Int.mul_zero α
  kron_i_nat := fun α x => by
    show α * x.1 + 0 * x.2 = α * x.1
    simp
  kron_F_nat := fun _ _ => rfl
  capBdry_neg_right := fun β σ => by
    obtain ⟨⟨p, m⟩, h⟩ := σ
    obtain ⟨va, vb, vd, hv⟩ := β
    show ((-m) * vb + 0, (-p) * va + 0) = (-(m * vb + 0), -(p * va + 0))
    exact Prod.ext (by ring) (by ring)
  cap_F_nat := fun _ _ => rfl
  pd_almost_nat := fun α => by
    show ((0 : Int), α) = (-((1 : Int) * 0 + 0), -((-1) * α + 0))
    exact Prod.ext (by simp) (by ring)
  bdry3_fundX := torusH2_ext (by
    show TorusC2.mk (-1) 1 = TorusC2.mk (-1) (-(-1))
    rfl)
  exact_i_bdry2 := fun _ => rfl
  bdry2_inj := fun a b h => congrArg Prod.snd h
  bdry2_seifert := rfl
  kron_muStar_meridian := rfl

end OMA.P_mo_420525

open OMA.P_mo_420525 in
theorem OMA.solution : type_of% @OMA.S_mo_420525.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hφ p q
    have h := hφ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
    simp only [simplex3BdryOfCap, simplex3CapOfBdry]
    split_ifs <;> omega
  · refine ⟨?_, ?_, ?_, torus_char, ⟨by decide, rfl⟩, ?_⟩
    · intro σ
      obtain ⟨⟨p, m⟩, h⟩ := σ
      have h' := congrArg TorusC1.ca h
      dsimp only [torusBdry2] at h'
      refine ⟨p, ?_⟩
      show TorusC2.mk p m = TorusC2.mk p (-p)
      congr 1; omega
    · intro c
      obtain ⟨a, b, d⟩ := c
      simp only [torusProjH1, torusBdry2]
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h
        refine ⟨⟨-d, 0⟩, ?_⟩
        simp only [TorusC1.mk.injEq]
        refine ⟨by omega, by omega, by omega⟩
      · rintro ⟨⟨p, m⟩, h⟩
        simp only [TorusC1.mk.injEq] at h
        simp only [Prod.mk.injEq]
        refine ⟨by omega, by omega⟩
    · intro φ c
      obtain ⟨va, vb, vd, h⟩ := φ
      obtain ⟨a, b, d⟩ := c
      simp only [torusEvalChain, torusKron, torusProjH1]
      have : vd = va + vb := by omega
      subst this
      ring
    · refine ⟨fun x => ⟨x.2, -x.1, x.2 - x.1, by omega⟩, ?_, ?_⟩
      · intro φ
        obtain ⟨va, vb, vd, h⟩ := φ
        apply coh_ext
        · show (1 : Int) * va + 0 = va
          ring
        · show -((-1 : Int) * vb + 0) = vb
          ring
        · show (1 : Int) * va + 0 - ((-1 : Int) * vb + 0) = vd
          omega
      · intro x
        obtain ⟨x, y⟩ := x
        show ((-1 : Int) * (-x) + 0, (1 : Int) * y + 0) = (x, y)
        exact Prod.ext (by ring) (by ring)
  · intro K
    have hA : torusKron (K.FStar.toFun (K.iStar.toFun K.muStar)) torusA = 1 := by
      rw [K.kron_F_nat, K.kron_i_nat]; exact K.kron_muStar_meridian
    have hB : torusKron (K.FStar.toFun (K.iStar.toFun K.muStar)) torusB = 0 := by
      rw [K.kron_F_nat, K.kron_i_nat, ← K.bdry2_seifert, K.exact_i_bdry2, K.kronX_zero_right]
    have hF := torus_char _ hA hB
    have hcap : torusCap torusADual torusFund = torusB := by decide
    have hbd : K.bdry2.toFun (K.capX K.muStar K.fundX) = K.longitude := by
      rw [K.pd_almost_nat, K.bdry3_fundX, K.capBdry_neg_right, K.cap_F_nat, hF, abgrp_neg_neg,
        hcap]
      rfl
    have hseif : K.capX K.muStar K.fundX = K.seifertClass :=
      K.bdry2_inj _ _ (hbd.trans K.bdry2_seifert.symm)
    exact ⟨hF, hbd, hseif, fun s hs => K.bdry2_inj _ _ (hs.trans hbd.symm),
      K.kron_muStar_meridian⟩
  · refine ⟨exK, ?_⟩
    show (1 : Int) ≠ 0
    decide
