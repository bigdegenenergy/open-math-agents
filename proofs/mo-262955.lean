import OMAStatements.S_mo_262955
import Mathlib

open OMA.S_mo_262955

namespace OMA.P_mo_262955

abbrev group (M : IntMod) : AddCommGroup M.carrier :=
  letI : Add M.carrier := ⟨M.add⟩
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { AddGroup.ofLeftAxioms M.add_assoc M.zero_add
      (fun x => (M.add_comm _ _).trans (M.add_neg_cancel x)) with
    add_comm := M.add_comm }

lemma asAdd (M : IntMod) (x y : M.carrier) :
    M.add x y = (letI := group M; x + y) := rfl

lemma asZero (M : IntMod) : M.zero = (letI := group M; (0 : M.carrier)) := rfl

lemma asNeg (M : IntMod) (x : M.carrier) :
    M.neg x = (letI := group M; -x) := rfl

variable (L : HTypeLieAlg)

lemma ipZZero (z : L.Z.carrier) : L.ipZ z L.Z.zero = 0 := by
  have h := L.ipZ_add_left L.Z.zero L.Z.zero z
  rw [L.Z.zero_add] at h
  rw [L.ipZ_symm]
  omega

lemma diagonal (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipV (L.J z x) x = 0 := by
  rw [L.J_adj, L.bracket_self, ipZZero]

lemma skew (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -(L.ipV x (L.J z y)) := by
  have h := diagonal L z (L.V.add x y)
  rw [L.J_add_right, L.ipV_add_left, L.ipV_symm (L.J z x),
    L.ipV_symm (L.J z y), L.ipV_add_left, L.ipV_add_left] at h
  have hx : L.ipV x (L.J z x) = 0 := (L.ipV_symm _ _).trans (diagonal L z x)
  have hy : L.ipV y (L.J z y) = 0 := (L.ipV_symm _ _).trans (diagonal L z y)
  simp only [hx, hy, zero_add, add_zero] at h
  rw [L.ipV_symm y (L.J z x)] at h
  exact eq_neg_of_add_eq_zero_left h

lemma composition (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [L.ipV_symm, skew L z y, L.J_sq, L.ipV_symm y, L.ipV_smul_left, L.ipV_symm x]
  ring

lemma nondeg (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x := by
  rw [L.ipZ_symm, ← L.J_adj, composition]

lemma polar (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
      L.V.smul (-(2 * L.ipZ z w)) x := by
  letI := group L.V
  have h := L.J_sq (L.Z.add z w) x
  rw [L.J_add_left, L.J_add_left z w x, L.J_add_right, L.J_add_right,
    L.ipZ_add_left, L.ipZ_symm z (L.Z.add z w), L.ipZ_symm w (L.Z.add z w),
    L.ipZ_add_left, L.ipZ_add_left, L.ipZ_symm w z] at h
  rw [show -(L.ipZ z z + L.ipZ z w + (L.ipZ z w + L.ipZ w w)) =
    (-(L.ipZ z z) + -(L.ipZ w w)) + -(2 * L.ipZ z w) by ring,
    L.V.add_smul, L.V.add_smul, ← L.J_sq, ← L.J_sq] at h
  simp only [asAdd] at h ⊢
  apply add_left_cancel (a := L.J z (L.J z x) + L.J w (L.J w x))
  refine Eq.trans ?_ h
  abel

lemma brZeroL (x : L.V.carrier) : L.bracket L.V.zero x = L.Z.zero := by
  letI := group L.Z
  have h := L.bracket_add_left L.V.zero L.V.zero x
  rw [L.V.zero_add] at h
  simp only [asAdd, asZero] at h ⊢
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma brZeroR (x : L.V.carrier) : L.bracket x L.V.zero = L.Z.zero := by
  letI := group L.Z
  have h := L.bracket_add_right x L.V.zero L.V.zero
  rw [L.V.zero_add] at h
  simp only [asAdd, asZero] at h ⊢
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma brSwap (x y : L.V.carrier) : L.bracket y x = L.Z.neg (L.bracket x y) := by
  letI := group L.Z
  have h := L.bracket_self (L.V.add x y)
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right,
    L.bracket_self, L.bracket_self, L.Z.zero_add] at h
  simp only [asAdd, asZero, asNeg, add_zero] at h ⊢
  exact eq_neg_of_add_eq_zero_right h

lemma brNegR (x y : L.V.carrier) : L.bracket x (L.V.neg y) = L.Z.neg (L.bracket x y) := by
  letI := group L.Z
  have h := L.bracket_add_right x y (L.V.neg y)
  rw [L.V.add_neg_cancel, brZeroR] at h
  simp only [asAdd, asZero, asNeg] at h ⊢
  exact eq_neg_of_add_eq_zero_right h.symm

lemma smulZero (M : IntMod) (a : Int) : M.smul a M.zero = M.zero := by
  letI := group M
  have h := M.smul_add a M.zero M.zero
  rw [M.zero_add] at h
  simp only [asAdd, asZero] at h ⊢
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma brSmulR (a : Int) (x y : L.V.carrier) :
    L.bracket x (L.V.smul a y) = L.Z.smul a (L.bracket x y) := by
  letI := group L.Z
  rw [brSwap L (L.V.smul a y) x, L.bracket_smul_left]
  have h := L.Z.smul_add a (L.bracket y x) (L.bracket x y)
  have hz : L.Z.add (L.bracket y x) (L.bracket x y) = L.Z.zero := by
    rw [brSwap L y x, L.Z.add_neg_cancel]
  rw [hz, smulZero] at h
  simp only [asAdd, asNeg, asZero] at h ⊢
  exact (eq_neg_of_add_eq_zero_right h.symm).symm

lemma assoc (p q r : HTypeElem L) : hMul L (hMul L p q) r = hMul L p (hMul L q r) := by
  letI := group L.Z
  apply Prod.ext
  · exact L.V.add_assoc _ _ _
  · change L.Z.add (L.Z.add (hMul L p q).2 r.2) (L.bracket (L.V.add p.1 q.1) r.1) =
      L.Z.add (L.Z.add p.2 (hMul L q r).2) (L.bracket p.1 (L.V.add q.1 r.1))
    simp only [hMul, L.bracket_add_left, L.bracket_add_right]
    simp only [asAdd]
    abel

lemma comm (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  letI := group L.V
  letI := group L.Z
  have hv : L.V.add (L.V.add p.1 q.1) (L.V.neg p.1) = q.1 := by
    simp only [asAdd, asNeg]
    abel
  unfold hComm
  apply Prod.ext
  · change L.V.add (L.V.add (L.V.add p.1 q.1) (L.V.neg p.1)) (L.V.neg q.1) = _
    rw [hv, L.V.add_neg_cancel]
  · simp only [hMul, hInv, hv, L.bracket_add_left, brNegR, L.bracket_self]
    rw [brSwap L p.1 q.1, show (2 : Int) = 1 + 1 by rfl, L.Z.add_smul, L.Z.one_smul]
    simp only [asAdd, asNeg, asZero]
    abel

lemma center (hp : IsPosDef L) (hz : ∃ z : L.Z.carrier, z ≠ L.Z.zero) (p : HTypeElem L) :
    (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero := by
  letI := group L.Z
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hz
    have hb := congrArg Prod.snd (h (L.J z p.1, L.Z.zero))
    simp only [hMul, asAdd, asZero, zero_add, add_zero] at hb
    have hi := congrArg (L.ipZ z) (add_left_cancel hb)
    rw [← L.J_adj, ← L.J_adj, skew L z (L.J z p.1) p.1, composition] at hi
    exact hp.1 _ ((mul_eq_zero.mp (show L.ipZ z z * L.ipV p.1 p.1 = 0 by omega)).resolve_left
      (fun e => hz (hp.2 _ e)))
  · intro h q
    apply Prod.ext
    · exact L.V.add_comm _ _
    · simp only [hMul, h, brZeroL, brZeroR, L.Z.add_comm p.2 q.2]

lemma identities (p : HTypeElem L) :
    hMul L (hOne L) p = p ∧ hMul L p (hOne L) = p ∧
    hMul L p (hInv L p) = hOne L ∧ hMul L (hInv L p) p = hOne L := by
  letI := group L.V
  letI := group L.Z
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [hMul, hInv, hOne, brZeroL, brZeroR, brNegR, brSwap L p.1 (L.V.neg p.1),
      L.bracket_self] <;>
    simp only [asAdd, asZero, asNeg, zero_add, add_zero, add_neg_cancel, neg_add_cancel, neg_zero]

lemma ipRight (a : Int) (x y : L.V.carrier) :
    L.ipV x (L.V.smul a y) = a * L.ipV x y := by
  rw [L.ipV_symm x, L.ipV_smul_left, L.ipV_symm y]

lemma ipRightZ (a : Int) (x y : L.Z.carrier) :
    L.ipZ x (L.Z.smul a y) = a * L.ipZ x y := by
  rw [L.ipZ_symm x, L.ipZ_smul_left, L.ipZ_symm y]

lemma dilation (t : Int) (p q : HTypeElem L) :
    hDilate L t (hMul L p q) = hMul L (hDilate L t p) (hDilate L t q) ∧
    koranyi4 L (hDilate L t p) = (t * t) * (t * t) * koranyi4 L p ∧
    L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p := by
  refine ⟨Prod.ext (L.V.smul_add ..) ?_, ?_, ?_⟩
  · simp only [hDilate, hMul, L.Z.smul_add, L.bracket_smul_left, brSmulR, L.Z.mul_smul]
  · simp only [koranyi4, hDilate, L.ipV_smul_left, L.ipZ_smul_left, ipRight, ipRightZ]
    ring
  · simp only [kaplanGrad, koranyi4, L.ipV_add_left]
    rw [L.ipV_symm _ (L.V.add ..), L.ipV_symm _ (L.V.add ..)]
    simp only [L.ipV_add_left, L.ipV_smul_left, ipRight, diagonal, composition,
      L.ipV_symm p.1 (L.J p.2 p.1)]
    ring

abbrev ofModule (A : Type) [AddCommGroup A] : IntMod where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul Int

abbrev exampleAlg (A : Type) [AddCommGroup A] (B : A → A → Int)
    (hs : ∀ x y, B x y = B y x) (ha : ∀ x y z, B (x + y) z = B x z + B y z)
    (hm : ∀ (a : Int) x y, B (a • x) y = a * B x y) : HTypeLieAlg where
  V := ofModule (Fin 0 → Int)
  Z := ofModule A
  ipV := fun _ _ => 0
  ipZ := B
  ipV_symm := by simp
  ipV_add_left := by simp
  ipV_smul_left := by simp
  ipZ_symm := hs
  ipZ_add_left := ha
  ipZ_smul_left := hm
  bracket := fun _ _ => 0
  bracket_self := by simp
  bracket_add_left := fun _ _ _ => (add_zero (0 : A)).symm
  bracket_add_right := fun _ _ _ => (add_zero (0 : A)).symm
  bracket_smul_left := fun a _ _ => (smul_zero a).symm
  J := fun _ _ => 0
  J_add_left := fun _ _ _ => Subsingleton.elim _ _
  J_add_right := fun _ _ _ => Subsingleton.elim _ _
  J_smul_right := fun _ _ _ => Subsingleton.elim _ _
  J_adj := fun z _ _ => by
    change 0 = B z 0
    have h := ha 0 0 z
    rw [zero_add] at h
    rw [hs z 0]
    omega
  J_sq := fun _ _ => Subsingleton.elim _ _

abbrev heis : HTypeLieAlg :=
  exampleAlg Int (· * ·) (by intro; intros; ring) (by intros; ring)
    (by intros; simp only [Int.zsmul_eq_mul]; ring)

abbrev dot (x y : Int × Int × Int) : Int :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

abbrev quat : HTypeLieAlg :=
  exampleAlg (Int × Int × Int) dot (by intros; unfold dot; ring)
    (by intros; simp only [dot, Prod.fst_add, Prod.snd_add]; ring)
    (by
      intro a x y
      change (a * x.1) * y.1 + (a * x.2.1) * y.2.1 + (a * x.2.2) * y.2.2 = _
      unfold dot
      ring)

lemma pos (A : Type) [AddCommGroup A] (B : A → A → Int) hs ha hm
    (h : ∀ x, B x x = 0 → x = 0) : IsPosDef (exampleAlg A B hs ha hm) :=
  ⟨fun _ _ => Subsingleton.elim _ _, h⟩

end OMA.P_mo_262955

open OMA.P_mo_262955

theorem OMA.solution : type_of% @OMA.S_mo_262955.main := by
  refine ⟨fun L => ⟨skew L, polar L, composition L, nondeg L⟩,
    fun L => ⟨assoc L, identities L, comm L, ?_, center L⟩, dilation, ?_⟩
  · intro p q r
    rw [comm, comm, brZeroL]
    exact Prod.ext rfl (smulZero L.Z 2)
  · refine ⟨heis, quat, pos _ _ _ _ _ ?_, ⟨1, by decide, ?_⟩,
      pos _ _ _ _ _ ?_, ⟨(1, 0, 0), (0, 1, 0), (0, 0, 1),
        rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
    · intro x hx
      exact (mul_eq_zero.mp hx).elim id id
    · intro z
      exact ⟨z, by change z = z * 1; ring⟩
    · rintro ⟨x, y, z⟩ h
      change x * x + y * y + z * z = 0 at h
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
      simp [hx, hy, hz]
    · intro a b c h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun p => p.2.1) h
      have h₃ := congrArg (fun p => p.2.2) h
      change a * 1 + b * 0 + c * 0 = 0 at h₁
      change a * 0 + b * 1 + c * 0 = 0 at h₂
      change a * 0 + b * 0 + c * 1 = 0 at h₃
      exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩
