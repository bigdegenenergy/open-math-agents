import OMAStatements.S_mo_354280
import Mathlib

open OMA.S_mo_354280

namespace OMA.P_mo_354280

theorem iterLast {X : Type} (op : X → Option X) (k : Nat) (x : X) :
    iterOp op (k + 1) x = (iterOp op k x).bind op := by
  induction k generalizing x with
  | zero => cases h : op x <;> simp [iterOp, h]
  | succ k ih =>
    conv_lhs => rw [iterOp]
    conv_rhs => arg 1; rw [iterOp]
    cases h : op x with
    | none => rfl
    | some y => exact ih y

def Exact {X : Type} (op : X → Option X) (p : X → Int) :=
  ∀ x, 0 ≤ p x ∧ (op x = none ↔ p x = 0)

theorem exactOfStop {X : Type} {op : X → Option X} {p : X → Int}
    (h : ∀ x, 0 ≤ p x ∧ (iterOp op (p x).toNat x).isSome = true ∧
      iterOp op ((p x).toNat + 1) x = none) : Exact op p := by
  intro x
  obtain ⟨hp, hs, hn⟩ := h x
  refine ⟨hp, ?_⟩
  constructor
  · intro he
    by_contra hz
    have hk : (p x).toNat = (p x).toNat - 1 + 1 := by omega
    rw [hk, iterOp, he] at hs
    contradiction
  · intro hz
    rw [hz, Int.toNat_zero, iterLast] at hn
    exact hn

theorem travel {X : Type} {op rev : X → Option X} {p q : X → Int}
    (h : Exact op p)
    (delta : ∀ x y, op x = some y → p y = p x - 1 ∧ q y = q x + 1 ∧ rev y = some x)
    (k : Nat) (x : X) (hk : (k : Int) ≤ p x) :
    ∃ y, iterOp op k x = some y ∧ p y = p x - k ∧ q y = q x + k ∧
      iterOp rev k y = some x := by
  induction k generalizing x with
  | zero => exact ⟨x, by simp [iterOp]⟩
  | succ k ih =>
    cases he : op x with
    | none => have := (h x).2.mp he; omega
    | some z =>
      obtain ⟨hp, hq, hr⟩ := delta x z he
      obtain ⟨y, hy, hyp, hyq, hyrev⟩ := ih z (by omega)
      refine ⟨y, by simpa [iterOp, he] using hy, by omega, by omega, ?_⟩
      simp [iterLast rev k y, hyrev, hr]

theorem stopOfExact {X : Type} {op rev : X → Option X} {p q : X → Int}
    (h : Exact op p)
    (delta : ∀ x y, op x = some y → p y = p x - 1 ∧ q y = q x + 1 ∧ rev y = some x)
    (x : X) : (iterOp op (p x).toNat x).isSome = true ∧
      iterOp op ((p x).toNat + 1) x = none := by
  have := (h x).1
  obtain ⟨y, hy, hp, _, _⟩ := travel h delta (p x).toNat x (by omega)
  have hz : op y = none := (h y).2.mpr (by omega)
  simp [iterLast op (p x).toNat x, hy, hz]

section Strings

variable (B : AbstractCrystal affineSl2Datum) (i : Fin 2)

theorem eDelta (x y : B.Carrier) (hy : B.e i x = some y) :
    B.eps i y = B.eps i x - 1 ∧ B.phi i y = B.phi i x + 1 ∧ B.f i y = some x :=
  ⟨B.e_eps i x y hy, B.e_phi i x y hy, (B.f_iff_e i y x).mpr hy⟩

theorem fDelta (x y : B.Carrier) (hy : B.f i x = some y) :
    B.phi i y = B.phi i x - 1 ∧ B.eps i y = B.eps i x + 1 ∧ B.e i y = some x :=
  ⟨B.f_phi i x y hy, B.f_eps i x y hy, (B.f_iff_e i x y).mp hy⟩

theorem integrable (he : Exact (B.e i) (B.eps i)) (hf : Exact (B.f i) (B.phi i)) :
    IsIntegrableSl2At B i := by
  let C := {x : B.Carrier // B.eps i x = 0}
  let len (c : C) := (B.phi i c.val).toNat
  let top (x : B.Carrier) := (iterOp (B.e i) (B.eps i x).toNat x).getD x
  have up (x : B.Carrier) :
      B.eps i (top x) = 0 ∧ B.phi i (top x) = B.phi i x + B.eps i x ∧
        iterOp (B.f i) (B.eps i x).toNat (top x) = some x := by
    have := (he x).1
    obtain ⟨y, hy, hp, hq, hr⟩ := travel he (eDelta B i) (B.eps i x).toNat x (by omega)
    simp only [top, hy, Option.getD_some]
    exact ⟨by omega, by omega, hr⟩
  let encode (x : B.Carrier) : (c : C) × Fin (len c + 1) :=
    ⟨⟨top x, (up x).1⟩, ⟨(B.eps i x).toNat, by
      have := (up x).2.1
      have := (hf x).1
      have := (he x).1
      dsimp [len]
      omega⟩⟩
  let decode (s : (c : C) × Fin (len c + 1)) :=
    (iterOp (B.f i) s.2.val s.1.val).getD s.1.val
  have topStep (x y : B.Carrier) (h : B.e i x = some y) : top x = top y := by
    have := (he y).1
    have hd := B.e_eps i x y h
    have hk : (B.eps i x).toNat = (B.eps i y).toNat + 1 := by omega
    have hs := (stopOfExact he (eDelta B i) y).1
    dsimp [top]
    conv_lhs => rw [hk, iterOp, h]
    cases hz : iterOp (B.e i) (B.eps i y).toNat y with
    | none => simp [hz] at hs
    | some z =>
      change (iterOp (B.e i) (B.eps i y).toNat y).getD x = (some z).getD y
      simp only [hz, Option.getD_some]
  have encEq (x : B.Carrier) (c : C) (j : Fin (len c + 1))
      (ht : top x = c.val) (hj : (B.eps i x).toNat = j.val) :
      encode x = ⟨c, j⟩ := by
    have hc : (⟨top x, (up x).1⟩ : C) = c := Subtype.ext ht
    unfold encode
    cases hc
    congr
  refine ⟨C, len, encode, decode, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [decode, encode, (up x).2.2]
  · rintro ⟨c, j⟩
    have hj := j.isLt
    have hphi := (hf c.val).1
    have hc := c.property
    have hlt : (j.val : Int) ≤ B.phi i c.val := by dsimp [len] at hj; omega
    obtain ⟨y, hy, _, hq, hr⟩ := travel hf (fDelta B i) j.val c.val hlt
    have hidx : (B.eps i y).toNat = j.val := by omega
    simp only [decode, hy, Option.getD_some]
    exact encEq y c j (by simp [top, hidx, hr]) hidx
  · intro x
    generalize hx : encode x = s
    rcases s with ⟨c, ⟨k, hlt⟩⟩
    have hv := congrArg (fun z => z.2.val) hx
    change (B.eps i x).toNat = k at hv
    have hc := congrArg (fun z => z.1.val) hx
    change top x = c.val at hc
    cases h : B.e i x with
    | none =>
      have hz : (B.eps i x).toNat = 0 := by rw [(he x).2.mp h]; rfl
      have hk : k = 0 := hv.symm.trans hz
      cases hk
      rfl
    | some y =>
      have hh := B.e_eps i x y h
      have := (he y).1
      have hk : k = (B.eps i y).toNat + 1 := by omega
      cases k with
      | zero => omega
      | succ k =>
        let j : Fin (len c + 1) := ⟨k, Nat.lt_of_succ_lt hlt⟩
        exact congrArg some (encEq y c j ((topStep x y h).symm.trans hc)
          (show (B.eps i y).toNat = k by omega)).symm
  · intro x
    generalize hx : encode x = s
    rcases s with ⟨c, ⟨k, hlt⟩⟩
    have hv := congrArg (fun z => z.2.val) hx
    change (B.eps i x).toNat = k at hv
    have hc := congrArg (fun z => z.1.val) hx
    change top x = c.val at hc
    have hlen : len c = (B.phi i x + B.eps i x).toNat := by
      simp [len, ← hc, (up x).2.1]
    have := (he x).1
    have := (hf x).1
    cases h : B.f i x with
    | none =>
      have hz := (hf x).2.mp h
      have hn : ¬ k + 1 < len c + 1 := by omega
      simp [sl2DirectSumF, hn]
    | some y =>
      have hnz : B.phi i x ≠ 0 := by
        intro hz
        have heq := (hf x).2.mpr hz
        simp [h] at heq
      have hs : k + 1 < len c + 1 := by omega
      have hh := B.f_eps i x y h
      let j : Fin (len c + 1) := ⟨k + 1, hs⟩
      simp only [sl2DirectSumF, dif_pos hs, Option.map_some]
      exact congrArg some (encEq y c j ((topStep y x (fDelta B i x y h).2.2).trans hc)
        (show (B.eps i y).toNat = k + 1 by omega)).symm
  · intro x
    exact (Int.toNat_of_nonneg (he x).1).symm
  · intro x
    change B.phi i x = (((B.phi i (top x)).toNat - (B.eps i x).toNat : Nat) : Int)
    have hp := (hf x).1
    have ht := (up x).2.1
    have hk : (B.eps i x).toNat ≤ (B.phi i (top x)).toNat := by omega
    rw [Int.ofNat_sub hk, Int.toNat_of_nonneg (hf (top x)).1, Int.toNat_of_nonneg (he x).1, ht]
    omega

theorem exactOfIntegrable (h : IsIntegrableSl2At B i) :
    Exact (B.e i) (B.eps i) ∧ Exact (B.f i) (B.phi i) := by
  obtain ⟨C, len, enc, dec, _, _, he, hf, hp, hq⟩ := h
  constructor <;> intro x
  · rw [hp]
    refine ⟨Int.ofNat_zero_le _, ?_⟩
    have hh := he x
    generalize enc x = s at hh ⊢
    rcases s with ⟨c, ⟨k, hk⟩⟩
    cases k <;> cases hx : B.e i x <;> simp [hx, sl2DirectSumE] at hh ⊢ <;> omega
  · rw [hq]
    refine ⟨Int.ofNat_zero_le _, ?_⟩
    have hh := hf x
    generalize enc x = s at hh ⊢
    rcases s with ⟨c, ⟨k, hk⟩⟩
    change _ ↔ ((len c - k : Nat) : Int) = 0
    rw [show ((len c - k : Nat) : Int) = 0 ↔ ¬ k + 1 < len c + 1 by omega]
    by_cases hd : k + 1 < len c + 1 <;> cases hx : B.f i x <;>
      simp [hd, hx, sl2DirectSumF] at hh ⊢

end Strings

theorem proper (J : Fin 2 → Bool) :
    IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true) := by
  have quad (v : Fin 2 → Int) : rank2QuadForm affineSl2Datum v = 2 * (v 0 - v 1)^2 := by
    norm_num [rank2QuadForm, affineSl2Datum, affineSl2Cartan]
    <;> ring
  constructor
  · intro h hJ
    have hh := h (fun _ => 1) (by intro i hi; fin_cases i <;> simp_all)
      ⟨0, by decide⟩
    simp [quad] at hh
  · intro h v hv hn
    rw [quad]
    have hne : v 0 - v 1 ≠ 0 := by
      intro hz
      have h0 : v 0 = 0 := by
        cases ha : J 0
        · exact hv 0 ha
        · have hb : J 1 = false := by cases hb : J 1 <;> simp_all
          have := hv 1 hb
          omega
      have h1 : v 1 = 0 := by omega
      obtain ⟨i, hi⟩ := hn
      fin_cases i <;> exact hi (by assumption)
    exact mul_pos (by decide) (sq_pos_of_ne_zero hne)

theorem normalIff (B : AbstractCrystal affineSl2Datum) :
    IsKashiwaraNormal B ↔ IsSeminormalCrystal B := by
  constructor
  · intro h i x
    let J : Fin 2 → Bool := fun j => decide (i = j)
    have hJ : IsFiniteTypeSubset affineSl2Datum J := (proper J).mpr (by
      fin_cases i <;> decide)
    obtain ⟨he, hf⟩ := exactOfIntegrable B i (h J hJ i (by simp [J]))
    obtain ⟨h1, h2⟩ := stopOfExact he (eDelta B i) x
    obtain ⟨h3, h4⟩ := stopOfExact hf (fDelta B i) x
    exact ⟨(he x).1, (hf x).1, h1, h2, h3, h4⟩
  · intro h J hJ i hi
    exact integrable B i
      (exactOfStop (fun x => ⟨(h i x).1, (h i x).2.2.1, (h i x).2.2.2.1⟩))
      (exactOfStop (fun x => ⟨(h i x).2.1, (h i x).2.2.2.2.1, (h i x).2.2.2.2.2⟩))

def chainE (i : Fin 2) (x : Int × Bool) : Option (Int × Bool) :=
  if i.val = 0 then
    if x.2 then none else some (x.1 + 1, true)
  else
    if x.2 then some (x.1, false) else none

def chainF (i : Fin 2) (x : Int × Bool) : Option (Int × Bool) :=
  if i.val = 0 then
    if x.2 then some (x.1 - 1, false) else none
  else
    if x.2 then none else some (x.1, true)

def chainEps (i : Fin 2) (x : Int × Bool) : Int :=
  if (i.val == 0) == x.2 then 0 else 1

def chainWt (x : Int × Bool) : Int × Int × Int :=
  if x.2 then (1, -1, x.1) else (-1, 1, x.1)

def chain : AbstractCrystal affineSl2Datum where
  Carrier := Int × Bool
  wt := chainWt
  e := chainE
  f := chainF
  eps := chainEps
  phi := fun i x => 1 - chainEps i x
  phi_sub_eps := by
    rintro i ⟨a, b⟩
    fin_cases i <;> cases b <;> rfl
  e_wt := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;>
      simp [chainE] at h <;> subst y <;>
      simp [chainWt, affineSl2Datum, affineSl2Root] <;> omega
  e_eps := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;> simp [chainE] at h <;> subst y <;> rfl
  e_phi := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;> simp [chainE] at h <;> subst y <;> rfl
  f_wt := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;>
      simp [chainF] at h <;> subst y <;>
      simp [chainWt, affineSl2Datum, affineSl2Root] <;> omega
  f_eps := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;> simp [chainF] at h <;> subst y <;> rfl
  f_phi := by
    rintro i ⟨a, b⟩ y h
    fin_cases i <;> cases b <;> simp [chainF] at h <;> subst y <;> rfl
  f_iff_e := by
    rintro i ⟨a, b⟩ ⟨c, d⟩
    fin_cases i <;> cases b <;> cases d <;>
      simp [chainF, chainE, Prod.mk.injEq] <;> omega

theorem chainNormal : IsKashiwaraNormal chain := by
  have he (i) : Exact (chain.e i) (chain.eps i) := by
    rintro ⟨a, b⟩
    fin_cases i <;> cases b <;> simp [chain, chainE, chainEps]
  have hf (i) : Exact (chain.f i) (chain.phi i) := by
    rintro ⟨a, b⟩
    fin_cases i <;> cases b <;> simp [chain, chainF, chainEps]
  intro J hJ i hi
  exact integrable chain i (he i) (hf i)

theorem reachTrans {x y z} (h₁ : CrystalReach chain x y) (h₂ : CrystalReach chain y z) :
    CrystalReach chain x z := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem chainConnected : IsConnectedCrystal chain := by
  have aToB (a : Int) : CrystalStep chain (a, false) (a, true) := ⟨1, Or.inr rfl⟩
  have bToA (a : Int) : CrystalStep chain (a, true) (a, false) := ⟨1, Or.inl rfl⟩
  have up (a : Int) : CrystalStep chain (a, false) (a + 1, true) := ⟨0, Or.inl rfl⟩
  have down (a : Int) : CrystalStep chain (a, true) (a - 1, false) := ⟨0, Or.inr rfl⟩
  have h (a c : Int) : CrystalReach chain (a, false) (c, false) := by
    refine c.inductionOn' (motive := fun k => CrystalReach chain (a, false) (k, false))
      a (.refl _) ?_ ?_
    · intro k _ ih
      exact reachTrans ih (.step (up k) (.step (bToA _) (.refl _)))
    · intro k _ ih
      exact reachTrans ih (.step (aToB k) (.step (down k) (.refl _)))
  rintro ⟨a, b⟩ ⟨c, d⟩
  have hx : CrystalReach chain (a, b) (a, false) := by
    cases b
    · exact .refl _
    · exact .step (bToA _) (.refl _)
  have hy : CrystalReach chain (c, false) (c, d) := by
    cases d
    · exact .refl _
    · exact .step (aToB _) (.refl _)
  exact reachTrans hx (reachTrans (h a c) hy)

theorem chainNoHighest (b : chain.Carrier) : ¬ IsHighestWeight chain b := by
  rcases b with ⟨a, b⟩
  intro h
  cases b
  · have hh := h 0
    change some (a + 1, true) = none at hh
    contradiction
  · have hh := h 1
    change some (a, false) = none at hh
    contradiction

end OMA.P_mo_354280

open OMA.P_mo_354280

theorem OMA.solution : type_of% @OMA.S_mo_354280.main := by
  refine ⟨proper, normalIff, chain, ⟨(0, false)⟩, chainConnected, chainNormal,
    chainNoHighest, ?_⟩
  rintro B' ⟨b', hb'⟩ ⟨iso⟩
  apply chainNoHighest (iso.invFun b')
  intro i
  have hm := iso.map_e i (iso.invFun b')
  rw [iso.right_inv, hb' i] at hm
  cases h : chain.e i (iso.invFun b') <;> simp_all
