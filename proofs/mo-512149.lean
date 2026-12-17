import OMAStatements.S_mo_512149
import Mathlib

open OMA.S_mo_512149

namespace OMA.P_mo_512149


instance instAdd (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance instZero (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance instNeg (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  neg_add_cancel := fun a => by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg a
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem gA (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
@[simp] theorem gN (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
@[simp] theorem gZ (A : AbGrp) : A.zero = 0 := rfl

theorem addfun_zero {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) : f 0 = 0 := by
  have h0 := h 0 0
  simp only [gA, add_zero] at h0
  exact (add_eq_left.mp h0.symm)

theorem addfun_neg {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) (a : A.Carrier) : f (-a) = - f a := by
  have h1 := h a (-a)
  simp only [gA, add_neg_cancel, addfun_zero f h] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

@[simp] theorem hom_add {A B : AbGrp} (G : AbHom A B) (a b : A.Carrier) :
    G.toFun (a + b) = G.toFun a + G.toFun b := G.map_add a b
@[simp] theorem hom_zero {A B : AbGrp} (G : AbHom A B) : G.toFun 0 = 0 := G.map_zero
@[simp] theorem hom_neg {A B : AbGrp} (G : AbHom A B) (a : A.Carrier) :
    G.toFun (-a) = - G.toFun a := addfun_neg G.toFun G.map_add a

theorem altSum_succ (A : AbGrp) (n : Nat) (f : Fin (n+1) → A.Carrier) :
    altSum A (n+1) f = f ⟨0, Nat.zero_lt_succ n⟩ - altSum A n (fun i => f i.succ) := by
  simp only [altSum, gA, gN, sub_eq_add_neg]

@[simp] theorem altSum_zero' (A : AbGrp) (f : Fin 0 → A.Carrier) : altSum A 0 f = 0 := rfl

theorem altSum_sub (A : AbGrp) (n : Nat) (f g : Fin n → A.Carrier) :
    altSum A n (fun k => f k - g k) = altSum A n f - altSum A n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altSum_succ, altSum_succ, altSum_succ, ih]; abel

theorem altSum_const (A : AbGrp) (n : Nat) (a : A.Carrier) :
    altSum A n (fun _ => a) = if n % 2 = 0 then 0 else a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altSum_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n+1) % 2 = 1 := by omega
      simp [h, this]
    · have : (n+1) % 2 = 0 := by omega
      simp [h, this]

theorem hom_altSum {A B : AbGrp} (G : AbHom A B) (n : Nat) (f : Fin n → A.Carrier) :
    G.toFun (altSum A n f) = altSum B n (fun k => G.toFun (f k)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [altSum_succ, altSum_succ, sub_eq_add_neg, hom_add, hom_neg, ih, sub_eq_add_neg]

theorem allFalse_iff : ∀ (n : Nat) (f : Fin n → Bool), allFalse n f = true ↔ ∀ i, f i = false
  | 0, f => by simp [allFalse]
  | n + 1, f => by
    rw [allFalse, Bool.and_eq_true, allFalse_iff n, Fin.forall_fin_succ]
    simp

theorem allTrue_iff : ∀ (n : Nat) (f : Fin n → Bool), allTrue n f = true ↔ ∀ i, f i = true
  | 0, f => by simp [allTrue]
  | n + 1, f => by
    rw [allTrue, Bool.and_eq_true, allTrue_iff n, Fin.forall_fin_succ]
    rfl

def fc {n : Nat} (k : Fin (n + 1)) (σ : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => σ (if i.val < k.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
              else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem face_eq {p : Nat} (k : Fin (p + 2)) (σ : Fin (p + 2) → Bool) : face k σ = fc k σ := rfl

def vc {n : Nat} (b : Bool) (τ : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else τ ⟨i.val - 1, by have := i.isLt; omega⟩

def nil : Fin 0 → Bool := fun i => i.elim0

theorem fin0_eq (τ : Fin 0 → Bool) : τ = nil := funext (fun i => i.elim0)

@[simp] theorem vc_zero {n : Nat} (b : Bool) (τ : Fin n → Bool) (h : 0 < n + 1) :
    vc b τ ⟨0, h⟩ = b := rfl
@[simp] theorem vc_succ {n : Nat} (b : Bool) (τ : Fin n → Bool) (i : Fin n) :
    vc b τ i.succ = τ i := by
  simp [vc]

theorem vc_eta {n : Nat} (σ : Fin (n + 1) → Bool) : σ = vc (σ ⟨0, Nat.zero_lt_succ n⟩) (fun i => σ i.succ) := by
  funext i
  rcases i with ⟨_ | k, h⟩
  · rfl
  · simp [vc]

theorem fc_zero_vc {n : Nat} (b : Bool) (τ : Fin n → Bool) (h : 0 < n + 1) :
    fc ⟨0, h⟩ (vc b τ) = τ := by
  funext i
  simp [fc, vc]

theorem fc_succ_vc {n : Nat} (b : Bool) (τ : Fin (n + 1) → Bool) (k : Fin (n + 1)) :
    fc k.succ (vc b τ) = vc b (fc k τ) := by
  funext i
  rcases i with ⟨_ | j, hj⟩
  · simp [fc, vc]
  · simp only [fc, vc, Fin.val_succ]
    by_cases hjk : j < k.val
    · have h1 : j + 1 < k.val + 1 := by omega
      simp [h1, hjk]
    · have h1 : ¬ (j + 1 < k.val + 1) := by omega
      simp [h1, hjk]

@[simp] theorem allFalse_vc (n : Nat) (b : Bool) (τ : Fin n → Bool) :
    allFalse (n + 1) (vc b τ) = (!b && allFalse n τ) := by
  simp only [allFalse, vc_zero]
  congr 2

@[simp] theorem allTrue_vc (n : Nat) (b : Bool) (τ : Fin n → Bool) :
    allTrue (n + 1) (vc b τ) = (b && allTrue n τ) := by
  simp only [allTrue, vc_zero]
  congr 2

@[simp] theorem allFalse_nil : allFalse 0 nil = true := rfl
@[simp] theorem allTrue_nil : allTrue 0 nil = true := rfl

/-- generic simplicial coboundary -/
def dl (A : AbGrp) {n : Nat} (e : (Fin n → Bool) → A.Carrier) : (Fin (n + 1) → Bool) → A.Carrier :=
  fun σ => altSum A (n + 1) (fun k => e (fc k σ))

theorem dl_vc (A : AbGrp) {n : Nat} (e : (Fin (n + 1) → Bool) → A.Carrier) (b : Bool)
    (τ : Fin (n + 1) → Bool) : dl A e (vc b τ) = e τ - dl A (fun ρ => e (vc b ρ)) τ := by
  unfold dl
  rw [altSum_succ, fc_zero_vc]
  congr 2
  funext k
  rw [fc_succ_vc]

theorem dl_vc0 (A : AbGrp) (e : (Fin 0 → Bool) → A.Carrier) (b : Bool) (τ : Fin 0 → Bool) :
    dl A e (vc b τ) = e τ := by
  unfold dl
  rw [altSum_succ, fc_zero_vc]
  simp

theorem dl_sub (A : AbGrp) {n : Nat} (f g : (Fin n → Bool) → A.Carrier) (σ : Fin (n + 1) → Bool) :
    dl A (fun τ => f τ - g τ) σ = dl A f σ - dl A g σ := by
  unfold dl; exact altSum_sub A (n + 1) _ _

theorem dl_dl (A : AbGrp) : ∀ (n : Nat) (e : (Fin n → Bool) → A.Carrier) (σ : Fin (n + 2) → Bool),
    dl A (dl A e) σ = 0 := by
  intro n
  induction n with
  | zero =>
    intro e σ
    rw [vc_eta σ, dl_vc]
    have : (fun ρ => dl A e (vc (σ ⟨0, Nat.zero_lt_succ _⟩) ρ)) = e := by
      funext ρ; exact dl_vc0 A e _ ρ
    rw [this]; simp
  | succ m ih =>
    intro e σ
    rw [vc_eta σ, dl_vc]
    have : (fun ρ => dl A e (vc (σ ⟨0, Nat.zero_lt_succ _⟩) ρ)) =
        (fun ρ => e ρ - dl A (fun ρ' => e (vc (σ ⟨0, Nat.zero_lt_succ _⟩) ρ')) ρ) := by
      funext ρ; exact dl_vc A e _ ρ
    rw [this, dl_sub, ih]; simp



section cech
variable {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)

theorem cc_ext {p : Nat} {x y : CechCochain B C D p} (h1 : x.valU = y.valU) (h2 : x.valV = y.valV)
    (h3 : ∀ σ, x.valMix σ = y.valMix σ) : x = y := by
  cases x; cases y
  simp only [CechCochain.mk.injEq]
  exact ⟨h1, h2, funext h3⟩

theorem allF_fc {n : Nat} (k : Fin (n + 1)) (σ : Fin (n + 1) → Bool) (h : allFalse (n + 1) σ = true) :
    allFalse n (fc k σ) = true := by
  rw [allFalse_iff] at h ⊢; intro i; exact h _

theorem allT_fc {n : Nat} (k : Fin (n + 1)) (σ : Fin (n + 1) → Bool) (h : allTrue (n + 1) σ = true) :
    allTrue n (fc k σ) = true := by
  rw [allTrue_iff] at h ⊢; intro i; exact h _

theorem not_allF_of_allT {n : Nat} (σ : Fin (n + 1) → Bool) (h : allTrue (n + 1) σ = true) :
    allFalse (n + 1) σ = false := by
  rw [allTrue_iff] at h
  cases hf : allFalse (n + 1) σ
  · rfl
  · rw [allFalse_iff] at hf
    have := h ⟨0, Nat.zero_lt_succ n⟩; rw [hf] at this; exact absurd this (by decide)

theorem eq_constF {n : Nat} (σ : Fin n → Bool) (h : allFalse n σ = true) : σ = fun _ => false := by
  rw [allFalse_iff] at h; funext i; exact h i

theorem eq_constT {n : Nat} (σ : Fin n → Bool) (h : allTrue n σ = true) : σ = fun _ => true := by
  rw [allTrue_iff] at h; funext i; exact h i

theorem eval_diff {p : Nat} (x : CechCochain B C D p) (τ : Fin (p + 2) → Bool) :
    evalInD G L (cechDiff G L p x) τ = dl D (evalInD G L x) τ := by
  rcases hF : allFalse (p + 2) τ with _ | _
  · rcases hT : allTrue (p + 2) τ with _ | _
    · rw [show evalInD G L (cechDiff G L p x) τ = (cechDiff G L p x).valMix τ from by
        simp [evalInD, hF, hT]]
      simp [cechDiff, hF, hT]; rfl
    · rw [show evalInD G L (cechDiff G L p x) τ = L.toFun (cechDiff G L p x).valV from by
        simp [evalInD, hF, hT]]
      simp only [cechDiff, hom_altSum]
      unfold dl
      congr 1; funext k
      have h1 := allT_fc k τ hT
      have h2 := not_allF_of_allT (fc k τ) h1
      simp [evalInD, h1, h2]
  · rw [show evalInD G L (cechDiff G L p x) τ = G.toFun (cechDiff G L p x).valU from by
      simp [evalInD, hF]]
    simp only [cechDiff, hom_altSum]
    unfold dl
    congr 1; funext k
    simp [evalInD, allF_fc k τ hF]

theorem eval_zero {p : Nat} (τ : Fin (p + 1) → Bool) : evalInD G L (cechZero B C D p) τ = 0 := by
  unfold evalInD cechZero
  split_ifs <;> simp

theorem part3a (p : Nat) (x : CechCochain B C D p) :
    cechDiff G L (p + 1) (cechDiff G L p x) = cechZero B C D (p + 2) := by
  apply cc_ext
  · simp only [cechDiff, cechZero, altSum_const]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 2) % 2 = 0 := by omega
      have h2 : (p + 1 + 2) % 2 = 1 := by omega
      simp [h1, h2]
    · have h1 : (p + 2) % 2 = 1 := by omega
      have h2 : (p + 1 + 2) % 2 = 0 := by omega
      simp [h1, h2]
  · simp only [cechDiff, cechZero, altSum_const]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 2) % 2 = 0 := by omega
      have h2 : (p + 1 + 2) % 2 = 1 := by omega
      simp [h1, h2]
    · have h1 : (p + 2) % 2 = 1 := by omega
      have h2 : (p + 1 + 2) % 2 = 0 := by omega
      simp [h1, h2]
  · intro σ
    show (if allFalse (p + 1 + 2) σ || allTrue (p + 1 + 2) σ then D.zero
      else altSum D (p + 1 + 2) (fun k => evalInD G L (cechDiff G L p x) (face k σ))) = D.zero
    split_ifs
    · rfl
    · have : altSum D (p + 1 + 2) (fun k => evalInD G L (cechDiff G L p x) (face k σ)) =
          dl D (dl D (evalInD G L x)) σ := by
        unfold dl; congr 1; funext k; rw [face_eq, eval_diff]; rfl
      rw [this, dl_dl]; rfl

end cech


section cech2
variable {B C D : AbGrp} (G : AbHom B D) (L : AbHom C D)

theorem fin1_eq (σ : Fin 1 → Bool) : σ = vc (σ ⟨0, by decide⟩) nil := by
  funext i; fin_cases i; rfl

theorem fin2_eq (σ : Fin 2 → Bool) : σ = vc (σ ⟨0, by decide⟩) (vc (σ ⟨1, by decide⟩) nil) := by
  funext i; fin_cases i <;> rfl

theorem fin3_eq (σ : Fin 3 → Bool) :
    σ = vc (σ ⟨0, by decide⟩) (vc (σ ⟨1, by decide⟩) (vc (σ ⟨2, by decide⟩) nil)) := by
  funext i; fin_cases i <;> rfl

@[simp] theorem fc0_vc {n : Nat} (b : Bool) (τ : Fin n → Bool) : fc 0 (vc b τ) = τ := fc_zero_vc b τ _
@[simp] theorem fc1_vc {n : Nat} (b : Bool) (τ : Fin (n + 1) → Bool) :
    fc (1 : Fin (n + 2)) (vc b τ) = vc b (fc 0 τ) := by
  rw [← Fin.succ_zero_eq_one, fc_succ_vc]
@[simp] theorem fc2_vc {n : Nat} (b : Bool) (τ : Fin (n + 2) → Bool) :
    fc (2 : Fin (n + 3)) (vc b τ) = vc b (fc 1 τ) := by
  rw [← Fin.succ_one_eq_two, fc_succ_vc]
@[simp] theorem vc0' {n : Nat} (b : Bool) (τ : Fin n → Bool) : vc b τ 0 = b := rfl
@[simp] theorem vc1' {n : Nat} (b : Bool) (τ : Fin (n + 1) → Bool) : vc b τ (1 : Fin (n + 2)) = τ 0 := by
  rw [← Fin.succ_zero_eq_one, vc_succ]
@[simp] theorem allFalse0 (τ : Fin 0 → Bool) : allFalse 0 τ = true := rfl
@[simp] theorem allTrue0 (τ : Fin 0 → Bool) : allTrue 0 τ = true := rfl

theorem simplexVU_eq : simplexVU = vc true (vc false nil) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem fc0 {n : Nat} (b : Bool) (τ : Fin n → Bool) : fc 0 (vc b τ) = τ := fc_zero_vc b τ _

theorem part3b1 (x : CechCochain B C D 0) :
    descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x) := by
  simp only [descentProj1, simplexVU_eq, cechDiff, twoTermDiff, descentProj0, face_eq]
  simp [altSum_succ, fc_zero_vc, fc_succ_vc, evalInD, sub_eq_add_neg]

theorem part3b2 (bc : B.Carrier × C.Carrier) :
    descentProj0 (altIncl0 (D := D) bc) = bc ∧
    cechDiff G L 0 (altIncl0 (D := D) bc) = altIncl1 (twoTermDiff G L bc) := by
  refine ⟨rfl, ?_⟩
  apply cc_ext
  · simp [cechDiff, altIncl0, altIncl1, altSum_const]
  · simp [cechDiff, altIncl0, altIncl1, altSum_const]
  · intro σ
    rw [fin2_eq σ]
    generalize σ ⟨0, by decide⟩ = a
    generalize σ ⟨1, by decide⟩ = b
    cases a <;> cases b <;>
      simp [cechDiff, altIncl0, altIncl1, face_eq, altSum_succ, fc_zero_vc, fc_succ_vc, evalInD,
        twoTermDiff, sub_eq_add_neg]

theorem part3b3 (d : D.Carrier) :
    descentProj1 (altIncl1 (B := B) (C := C) d) = d ∧
    cechDiff G L 1 (altIncl1 (B := B) (C := C) d) = cechZero B C D 2 := by
  refine ⟨by simp [descentProj1, altIncl1, simplexVU_eq], ?_⟩
  apply cc_ext
  · simp [cechDiff, altIncl1, cechZero, altSum_const]
  · simp [cechDiff, altIncl1, cechZero, altSum_const]
  · intro σ
    rw [fin3_eq σ]
    generalize σ ⟨0, by decide⟩ = a
    generalize σ ⟨1, by decide⟩ = b
    generalize σ ⟨2, by decide⟩ = c
    cases a <;> cases b <;> cases c <;>
      simp [cechDiff, altIncl1, cechZero, face_eq, altSum_succ, fc_zero_vc, fc_succ_vc, evalInD,
        sub_eq_add_neg]

theorem part3c (x : CechCochain B C D 0) :
    cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero := by
  constructor
  · intro h
    rw [← part3b1, h]; simp [descentProj1, cechZero]
  · intro h
    simp only [twoTermDiff, descentProj0, gA, gN, gZ] at h
    apply cc_ext
    · simp [cechDiff, cechZero, altSum_const]
    · simp [cechDiff, cechZero, altSum_const]
    · intro σ
      rw [fin2_eq σ]
      generalize σ ⟨0, by decide⟩ = a
      generalize σ ⟨1, by decide⟩ = b
      have h' : L.toFun x.valV + -G.toFun x.valU = 0 := by
        have h2 := congrArg Neg.neg h
        simp only [neg_add, neg_neg, neg_zero] at h2
        rw [add_comm]; exact h2
      cases a <;> cases b <;>
        simp [cechDiff, cechZero, face_eq, altSum_succ, fc_zero_vc, fc_succ_vc, evalInD,
          sub_eq_add_neg, h, h']


theorem part3d (x : CechCochain B C D 1) (hx : cechDiff G L 1 x = cechZero B C D 2) :
    x = altIncl1 (descentProj1 x) ∧
    ((∃ bc : B.Carrier × C.Carrier, twoTermDiff G L bc = descentProj1 x) ↔
     (∃ y : CechCochain B C D 0, cechDiff G L 0 y = x)) := by
  have hU : x.valU = 0 := by
    have h := congrArg CechCochain.valU hx
    simpa [cechDiff, cechZero, altSum_const] using h
  have hV : x.valV = 0 := by
    have h := congrArg CechCochain.valV hx
    simpa [cechDiff, cechZero, altSum_const] using h
  have key : (cechDiff G L 1 x).valMix (vc true (vc false (vc true nil))) =
      x.valMix (vc false (vc true nil)) + x.valMix (vc true (vc false nil)) - L.toFun x.valV := by
    simp [cechDiff, face_eq, altSum_succ, evalInD, sub_eq_add_neg] <;> abel
  rw [hx, hV] at key
  simp only [cechZero, hom_zero, sub_zero] at key
  have hmix : x.valMix (vc false (vc true nil)) = - x.valMix (vc true (vc false nil)) :=
    eq_neg_of_add_eq_zero_left key.symm
  have hxeq : x = altIncl1 (descentProj1 x) := by
    apply cc_ext
    · simp [altIncl1, hU]
    · simp [altIncl1, hV]
    · intro σ
      rw [fin2_eq σ]
      generalize σ ⟨0, by decide⟩ = a
      generalize σ ⟨1, by decide⟩ = b
      cases a <;> cases b
      · rw [eq_constF (vc false (vc false nil)) (by simp)]
        rw [x.mix_pureU]; simp [altIncl1]
      · simp [altIncl1, descentProj1, simplexVU_eq, hmix]
      · simp [altIncl1, descentProj1, simplexVU_eq]
      · rw [eq_constT (vc true (vc true nil)) (by simp)]
        rw [x.mix_pureV]; simp [altIncl1]
  refine ⟨hxeq, ?_, ?_⟩
  · rintro ⟨bc, hbc⟩
    refine ⟨altIncl0 bc, ?_⟩
    rw [(part3b2 G L bc).2, hbc]; exact hxeq.symm
  · rintro ⟨y, hy⟩
    exact ⟨descentProj0 y, by rw [← part3b1, hy]⟩

theorem fc_const {n : Nat} (k : Fin (n + 1)) (b : Bool) : fc k (fun _ => b) = fun _ => b := rfl

theorem vc_constT {n : Nat} : vc true (fun (_ : Fin n) => true) = fun _ => true := by
  funext i; unfold vc; split <;> rfl

theorem allF_constF (n : Nat) : allFalse n (fun _ => false) = true := by
  rw [allFalse_iff]; intro; rfl
theorem allT_constT (n : Nat) : allTrue n (fun _ => true) = true := by
  rw [allTrue_iff]; intro; rfl

theorem cocyc {p : Nat} (x : CechCochain B C D (p + 2))
    (hx : cechDiff G L (p + 2) x = cechZero B C D (p + 3)) (σ : Fin (p + 4) → Bool) :
    dl D (evalInD G L x) σ = 0 := by
  rw [← eval_diff, hx, eval_zero]

theorem part3e (p : Nat) (x : CechCochain B C D (p + 2))
    (hx : cechDiff G L (p + 2) x = cechZero B C D (p + 3)) :
    ∃ y : CechCochain B C D (p + 1), cechDiff G L (p + 1) y = x := by
  have hxU : altSum B (p + 4) (fun _ => x.valU) = 0 := by
    have h := congrArg CechCochain.valU hx
    simpa [cechDiff, cechZero] using h
  have hxV : altSum C (p + 4) (fun _ => x.valV) = 0 := by
    have h := congrArg CechCochain.valV hx
    simpa [cechDiff, cechZero] using h
  have hEU : evalInD G L x (fun _ => false) = G.toFun x.valU := by
    simp [evalInD, allF_constF]
  have hEV : evalInD G L x (fun _ => true) = L.toFun x.valV := by
    simp [evalInD, allT_constT, not_allF_of_allT (n := p + 2) _ (allT_constT _)]
  let r : D.Carrier := evalInD G L x (vc true (fun _ => false)) - G.toFun x.valU
  let W : (Fin (p + 1) → Bool) → D.Carrier := fun ρ => if allFalse (p + 1) ρ = true then r else 0
  let F : (Fin (p + 2) → Bool) → D.Carrier := fun τ => evalInD G L x (vc true τ) - dl D W τ
  have hFU : F (fun _ => false) = G.toFun x.valU := by
    have hW : dl D W (fun _ => false) = altSum D (p + 2) (fun _ => r) := by
      unfold dl; congr 1; funext k; rw [fc_const]; simp [W, allF_constF]
    have hcone := cocyc G L x hx (vc true (fun _ => false))
    rw [dl_vc] at hcone
    have hc2 : dl D (fun ρ => evalInD G L x (vc true ρ)) (fun _ => false) =
        altSum D (p + 3) (fun _ => evalInD G L x (vc true (fun _ => false))) := by
      unfold dl; congr 1
    rw [hc2, hEU, altSum_const] at hcone
    show evalInD G L x (vc true (fun _ => false)) - dl D W (fun _ => false) = G.toFun x.valU
    rw [hW, altSum_const]
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 2) % 2 = 0 := by omega
      have h2 : (p + 3) % 2 = 1 := by omega
      simp only [h1, h2, if_true, sub_zero] at hcone ⊢
      simp at hcone
      exact (sub_eq_zero.mp hcone).symm
    · have h1 : (p + 2) % 2 = 1 := by omega
      simp only [h1, r]
      simp
  have hFV : F (fun _ => true) = L.toFun x.valV := by
    show evalInD G L x (vc true (fun _ => true)) - dl D W (fun _ => true) = L.toFun x.valV
    have hW : dl D W (fun _ => true) = altSum D (p + 2) (fun _ => 0) := by
      unfold dl; congr 1
    rw [hW, altSum_const, vc_constT, hEV]
    split <;> simp
  let y : CechCochain B C D (p + 1) :=
    { valU := x.valU
      valV := x.valV
      valMix := fun τ => if allFalse (p + 2) τ || allTrue (p + 2) τ then D.zero else F τ
      mix_pureU := by simp [allF_constF]
      mix_pureV := by simp [allT_constT] }
  have hey : ∀ τ, evalInD G L y τ = F τ := by
    intro τ
    rcases hF : allFalse (p + 2) τ with _ | _
    · rcases hT : allTrue (p + 2) τ with _ | _
      · simp [evalInD, hF, hT, y]
      · simp only [evalInD, hF, hT]
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [eq_constT τ hT, hFV]
    · simp only [evalInD, hF, if_true]
      rw [eq_constF τ hF, hFU]
  refine ⟨y, ?_⟩
  apply cc_ext
  · show altSum B (p + 1 + 2) (fun _ => x.valU) = x.valU
    rw [altSum_const] at hxU ⊢
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 1 + 2) % 2 = 1 := by omega
      simp [h1]
    · have h1 : (p + 1 + 2) % 2 = 0 := by omega
      have h2 : (p + 4) % 2 = 1 := by omega
      simp only [h2] at hxU
      simp [h1]; exact hxU.symm
  · show altSum C (p + 1 + 2) (fun _ => x.valV) = x.valV
    rw [altSum_const] at hxV ⊢
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · have h1 : (p + 1 + 2) % 2 = 1 := by omega
      simp [h1]
    · have h1 : (p + 1 + 2) % 2 = 0 := by omega
      have h2 : (p + 4) % 2 = 1 := by omega
      simp only [h2] at hxV
      simp [h1]; exact hxV.symm
  · intro σ
    show (if allFalse (p + 1 + 2) σ || allTrue (p + 1 + 2) σ then D.zero
      else altSum D (p + 1 + 2) (fun k => evalInD G L y (face k σ))) = x.valMix σ
    split_ifs with hc
    · rcases Bool.or_eq_true _ _ ▸ hc with h | h
      · rw [eq_constF σ h, x.mix_pureU]
      · rw [eq_constT σ h, x.mix_pureV]
    · have hF : allFalse (p + 3) σ = false := by
        cases h : allFalse (p + 3) σ <;> simp_all
      have hT : allTrue (p + 3) σ = false := by
        cases h : allTrue (p + 3) σ <;> simp_all
      have h1 : altSum D (p + 1 + 2) (fun k => evalInD G L y (face k σ)) = dl D F σ := by
        unfold dl; congr 1; funext k; rw [face_eq, hey]
      rw [h1]
      show dl D (fun τ => evalInD G L x (vc true τ) - dl D W τ) σ = x.valMix σ
      rw [dl_sub, dl_dl, sub_zero]
      have hcone := cocyc G L x hx (vc true σ)
      rw [dl_vc] at hcone
      rw [← sub_eq_zero.mp hcone]
      simp [evalInD, hF, hT]

end cech2


section dg

theorem tAdd (K : DgCat) {X Y : K.Obj} {a b : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) (x y : (K.Hom X Y a).Carrier) :
    cast e (x + y) = cast e x + cast e y := by subst h; rfl
theorem tNeg (K : DgCat) {X Y : K.Obj} {a b : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) (x : (K.Hom X Y a).Carrier) :
    cast e (-x) = -cast e x := by subst h; rfl
theorem tZero (K : DgCat) {X Y : K.Obj} {a b : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) :
    cast e (0 : (K.Hom X Y a).Carrier) = 0 := by subst h; rfl
theorem tt {α β γ : Type} (e1 : α = β) (e2 : β = γ) (x : α) :
    cast e2 (cast e1 x) = cast (e1.trans e2) x := by subst e1; subst e2; rfl
theorem tDiff (K : DgCat) {X Y : K.Obj} {a b : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) (x : (K.Hom X Y a).Carrier) :
    K.diff b (cast e x) =
      cast (congrArg (fun m => (K.Hom X Y m).Carrier) (congrArg (· + 1) h)) (K.diff a x) := by
  subst h; rfl
theorem tCompL (K : DgCat) {X Y Z : K.Obj} {a b i : Int} (h : a = b)
    (e : (K.Hom Y Z a).Carrier = (K.Hom Y Z b).Carrier) (g : (K.Hom Y Z a).Carrier)
    (f : (K.Hom X Y i).Carrier) :
    K.comp (cast e g) f =
      cast (congrArg (fun m => (K.Hom X Z m).Carrier) (congrArg (· + i) h)) (K.comp g f) := by
  subst h; rfl
theorem tCompR (K : DgCat) {X Y Z : K.Obj} {a b j : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) (g : (K.Hom Y Z j).Carrier)
    (f : (K.Hom X Y a).Carrier) :
    K.comp g (cast e f) =
      cast (congrArg (fun m => (K.Hom X Z m).Carrier) (congrArg (j + ·) h)) (K.comp g f) := by
  subst h; rfl
theorem tMap {K K' : DgCat} (F : DgFunctor K K') {X Y : K.Obj} {a b : Int} (h : a = b)
    (e : (K.Hom X Y a).Carrier = (K.Hom X Y b).Carrier) (x : (K.Hom X Y a).Carrier) :
    F.map (cast e x) =
      cast (congrArg (fun m => (K'.Hom (F.obj X) (F.obj Y) m).Carrier) h) (F.map x) := by
  subst h; rfl

theorem dAdd (K : DgCat) {X Y : K.Obj} (i : Int) (a b : (K.Hom X Y i).Carrier) :
    K.diff i (a + b) = K.diff i a + K.diff i b := K.diff_add i a b
theorem dZero (K : DgCat) {X Y : K.Obj} (i : Int) : K.diff i (0 : (K.Hom X Y i).Carrier) = 0 :=
  K.diff_zero i
theorem dNeg (K : DgCat) {X Y : K.Obj} (i : Int) (a : (K.Hom X Y i).Carrier) :
    K.diff i (-a) = -K.diff i a := addfun_neg (K.diff i) (K.diff_add i) a
theorem cAddL (K : DgCat) {X Y Z : K.Obj} {j i : Int} (g₁ g₂ : (K.Hom Y Z j).Carrier)
    (f : (K.Hom X Y i).Carrier) : K.comp (g₁ + g₂) f = K.comp g₁ f + K.comp g₂ f :=
  K.comp_add_left g₁ g₂ f
theorem cAddR (K : DgCat) {X Y Z : K.Obj} {j i : Int} (g : (K.Hom Y Z j).Carrier)
    (f₁ f₂ : (K.Hom X Y i).Carrier) : K.comp g (f₁ + f₂) = K.comp g f₁ + K.comp g f₂ :=
  K.comp_add_right g f₁ f₂
theorem cZeroL (K : DgCat) {X Y Z : K.Obj} {j i : Int} (f : (K.Hom X Y i).Carrier) :
    K.comp (0 : (K.Hom Y Z j).Carrier) f = 0 := K.comp_zero_left f
theorem cZeroR (K : DgCat) {X Y Z : K.Obj} {j i : Int} (g : (K.Hom Y Z j).Carrier) :
    K.comp g (0 : (K.Hom X Y i).Carrier) = 0 := K.comp_zero_right g
theorem cNegL (K : DgCat) {X Y Z : K.Obj} {j i : Int} (g : (K.Hom Y Z j).Carrier)
    (f : (K.Hom X Y i).Carrier) : K.comp (-g) f = -K.comp g f :=
  addfun_neg (fun g => K.comp g f) (fun a b => K.comp_add_left a b f) g
theorem cNegR (K : DgCat) {X Y Z : K.Obj} {j i : Int} (g : (K.Hom Y Z j).Carrier)
    (f : (K.Hom X Y i).Carrier) : K.comp g (-f) = -K.comp g f :=
  addfun_neg (fun f => K.comp g f) (fun a b => K.comp_add_right g a b) f
theorem mAdd {K K' : DgCat} (F : DgFunctor K K') {X Y : K.Obj} {i : Int} (a b : (K.Hom X Y i).Carrier) :
    F.map (a + b) = F.map a + F.map b := F.map_add a b
theorem mZero {K K' : DgCat} (F : DgFunctor K K') {X Y : K.Obj} (i : Int) :
    F.map (0 : (K.Hom X Y i).Carrier) = 0 := F.map_zero i
theorem mNeg {K K' : DgCat} (F : DgFunctor K K') {X Y : K.Obj} {i : Int} (a : (K.Hom X Y i).Carrier) :
    F.map (-a) = -F.map a := addfun_neg (F.map) (F.map_add) a

theorem zsignE (A : AbGrp) (j : Int) (a : A.Carrier) : zsign A j a = if j % 2 = 0 then a else -a := rfl

variable {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}

theorem hext {E₁ E₂ : HfpObj G L} {i : Int} {x y : HfpHom E₁ E₂ i} (h1 : x.mu = y.mu) (h2 : x.nu = y.nu)
    (h3 : x.gamma = y.gamma) : x = y := by
  cases x; cases y
  simp only [HfpHom.mk.injEq]
  exact ⟨h1, h2, h3⟩

theorem hMu {E₁ E₂ : HfpObj G L} {a b : Int} (h : a = b) (e : HfpHom E₁ E₂ a = HfpHom E₁ E₂ b)
    (x : HfpHom E₁ E₂ a) :
    (cast e x).mu = cast (congrArg (fun m => (B.Hom E₁.objB E₂.objB m).Carrier) h) x.mu := by
  subst h; rfl
theorem hNu {E₁ E₂ : HfpObj G L} {a b : Int} (h : a = b) (e : HfpHom E₁ E₂ a = HfpHom E₁ E₂ b)
    (x : HfpHom E₁ E₂ a) :
    (cast e x).nu = cast (congrArg (fun m => (C.Hom E₁.objC E₂.objC m).Carrier) h) x.nu := by
  subst h; rfl
theorem hGa {E₁ E₂ : HfpObj G L} {a b : Int} (h : a = b) (e : HfpHom E₁ E₂ a = HfpHom E₁ E₂ b)
    (x : HfpHom E₁ E₂ a) :
    (cast e x).gamma = cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
        (congrArg (· - 1) h)) x.gamma := by
  subst h; rfl

theorem part2a (E₁ E₂ : HfpObj G L) (i : Int)
    (mu : (B.Hom E₁.objB E₂.objB i).Carrier) (nu : (C.Hom E₁.objC E₂.objC i).Carrier) :
    D.diff i (hfpPhi E₁ E₂ i mu nu) = hfpPhi E₁ E₂ (i + 1) (B.diff i mu) (C.diff i nu) := by
  have g1 : D.diff 0 E₁.gluing = 0 := E₁.isEquiv.1
  have g2 : D.diff 0 E₂.gluing = 0 := E₂.isEquiv.1
  simp (disch := omega) only [hfpPhi, gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap,
    cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, D.leibniz,
    zsignE, ← G.map_diff, ← L.map_diff, g1, g2, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod,
    if_true]

theorem p1a (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpDiff (i + 1) (hfpDiff i x) = hfpZero E₁ E₂ (i + 1 + 1) := by
  have g1 : D.diff 0 E₁.gluing = 0 := E₁.isEquiv.1
  have g2 : D.diff 0 E₂.gluing = 0 := E₂.isEquiv.1
  apply hext
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.diff_diff]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.diff_diff]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.leibniz, D.diff_diff, ← G.map_diff, ← L.map_diff, g1, g2]
    all_goals abel

theorem p1b (E : HfpObj G L) : hfpDiff 0 (hfpId E) = hfpZero E E 1 := by
  apply hext
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.diff_id]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.diff_id]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, G.map_id, L.map_id, D.comp_id, D.id_comp]
    all_goals abel

theorem p1c (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpComp (hfpId E₂) x = cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.zero_add i).symm) x := by
  apply hext
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.id_comp]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.id_comp]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, L.map_id, D.id_comp]

theorem p1d (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpComp x (hfpId E₁) = cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.add_zero i).symm) x := by
  apply hext
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.comp_id]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.comp_id]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, G.map_id, D.comp_id]

theorem p1e (E₁ E₂ E₃ E₄ : HfpObj G L) (k j i : Int)
    (z : HfpHom E₃ E₄ k) (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i) :
    hfpComp z (hfpComp y x) =
      cast (congrArg (fun m => HfpHom E₁ E₄ m) (Int.add_assoc k j i))
        (hfpComp (hfpComp z y) x) := by
  apply hext
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.comp_assoc]
  · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.comp_assoc]
  · by_cases hk : k % 2 = 0 <;> by_cases hj : j % 2 = 0
    · have hkj : (k + j) % 2 = 0 := by omega
      simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.comp_assoc, G.map_comp, L.map_comp, hk, hj, hkj]
      all_goals abel
    · have hkj : ¬ (k + j) % 2 = 0 := by omega
      simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.comp_assoc, G.map_comp, L.map_comp, hk, hj, hkj]
      all_goals abel
    · have hkj : ¬ (k + j) % 2 = 0 := by omega
      simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.comp_assoc, G.map_comp, L.map_comp, hk, hj, hkj]
      all_goals abel
    · have hkj : (k + j) % 2 = 0 := by omega
      simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.comp_assoc, G.map_comp, L.map_comp, hk, hj, hkj]
      all_goals abel

theorem p1f (E₁ E₂ E₃ : HfpObj G L) (j i : Int)
    (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i) :
    hfpDiff (j + i) (hfpComp y x) =
      hfpAdd
        (cast (congrArg (fun m => HfpHom E₁ E₃ m)
            (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc]))
          (hfpComp (hfpDiff j y) x))
        (let term := cast (congrArg (fun m => HfpHom E₁ E₃ m) (Int.add_assoc j i 1).symm)
                       (hfpComp y (hfpDiff i x))
         if j % 2 = 0 then term else hfpNeg term) := by
  by_cases hj : j % 2 = 0
  · have h1 : ¬ (j + 1) % 2 = 0 := by omega
    have h2 : ¬ (j - 1) % 2 = 0 := by omega
    simp only [hj, if_true]
    apply hext
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.leibniz, hj, h1, h2]
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.leibniz, hj, h1, h2]
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.leibniz, D.comp_assoc, G.map_comp, L.map_comp,
        ← G.map_diff, ← L.map_diff, hj, h1, h2]
      all_goals abel
  · have h1 : (j + 1) % 2 = 0 := by omega
    have h2 : (j - 1) % 2 = 0 := by omega
    simp only [hj, if_false]
    apply hext
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, B.leibniz, hj, h1, h2]
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, C.leibniz, hj, h1, h2]
    · simp (disch := omega) only [gA, gN, gZ, tAdd, tNeg, tZero, tt, tDiff, tCompL, tCompR, tMap, cast_eq, dAdd, dNeg, dZero, cAddL, cAddR, cZeroL, cZeroR, cNegL, cNegR, mAdd, mZero, mNeg, zsignE, neg_zero, ite_self, add_zero, zero_add, Int.zero_emod, if_true, if_false, neg_neg, hMu, hNu, hGa, hfpZero, hfpAdd, hfpNeg, hfpId, hfpDiff, hfpComp, hfpPhi, neg_add_rev, D.leibniz, D.comp_assoc, G.map_comp, L.map_comp,
        ← G.map_diff, ← L.map_diff, hj, h1, h2]
      all_goals abel

theorem p2b (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpDiff i x = hfpZero E₁ E₂ (i + 1) ↔
        B.diff i x.mu = (B.Hom E₁.objB E₂.objB (i + 1)).zero ∧
        C.diff i x.nu = (C.Hom E₁.objC E₂.objC (i + 1)).zero ∧
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (Int.add_sub_cancel i 1).symm) (hfpPhi E₁ E₂ i x.mu x.nu) =
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
                    Int.add_comm (-1) 1, ← Int.add_assoc]))
          (D.diff (i - 1) x.gamma) := by
  constructor
  · intro h
    have h1 := congrArg HfpHom.mu h
    have h2 := congrArg HfpHom.nu h
    have h3 := congrArg HfpHom.gamma h
    simp only [hfpDiff, hfpZero] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    simp only [gA, gN, gZ] at h3
    exact (neg_add_eq_zero.mp h3).symm
  · rintro ⟨h1, h2, h3⟩
    apply hext
    · exact h1
    · exact h2
    · simp only [hfpDiff, hfpZero, gA, gN, gZ]
      rw [h3]; exact neg_add_cancel _

end dg

end OMA.P_mo_512149

theorem OMA.solution : type_of% @OMA.S_mo_512149.main := by
  refine ⟨fun B C D G L => ⟨OMA.P_mo_512149.p1a, OMA.P_mo_512149.p1b, OMA.P_mo_512149.p1c,
      OMA.P_mo_512149.p1d, OMA.P_mo_512149.p1e, OMA.P_mo_512149.p1f⟩,
    fun B C D G L E₁ E₂ i => ⟨OMA.P_mo_512149.part2a E₁ E₂ i, OMA.P_mo_512149.p2b E₁ E₂ i⟩,
    fun B C D G L => ⟨OMA.P_mo_512149.part3a G L, OMA.P_mo_512149.part3b1 G L,
      OMA.P_mo_512149.part3b2 G L, OMA.P_mo_512149.part3b3 G L, OMA.P_mo_512149.part3c G L,
      OMA.P_mo_512149.part3d G L, OMA.P_mo_512149.part3e G L⟩⟩
