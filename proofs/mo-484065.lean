import OMAStatements.S_mo_484065
import Mathlib

open OMA.S_mo_484065

namespace OMA.P_mo_484065

abbrev Rq : OMA.S_mo_484065.CommRing where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_neg := fun a => add_neg_cancel a
  add_comm := fun a b => add_comm a b
  mul_assoc := fun a b c => mul_assoc a b c
  one_mul := fun a => one_mul a
  mul_comm := fun a b => mul_comm a b
  left_distrib := fun a b c => mul_add a b c

theorem Rq_nat (k : ℕ) : (OMA.S_mo_484065.natCast Rq k : ℚ) = (k : ℚ) := by
  induction k with
  | zero => show (0 : ℚ) = _; simp
  | succ k ih =>
    show (OMA.S_mo_484065.natCast Rq k : ℚ) + 1 = _
    rw [ih]; push_cast; ring

theorem L4c : ∃ (R : OMA.S_mo_484065.CommRing) (half : R.Carrier),
    R.add half half = R.one ∧
    ∀ m : ℤ, R.add (OMA.S_mo_484065.intCast R m) (OMA.S_mo_484065.intCast R m) ≠ R.one := by
  refine ⟨Rq, (1 / 2 : ℚ), ?_, ?_⟩
  · show (1 / 2 : ℚ) + 1 / 2 = 1
    norm_num
  · intro m hm
    cases m with
    | ofNat k =>
      have h3 : (OMA.S_mo_484065.natCast Rq k : ℚ) + (OMA.S_mo_484065.natCast Rq k : ℚ) = 1 := hm
      rw [Rq_nat] at h3
      have h4 : ((2 * k : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by push_cast; linarith
      have h5 : 2 * k = 1 := by exact_mod_cast h4
      omega
    | negSucc k =>
      have h3 : -(OMA.S_mo_484065.natCast Rq (k + 1) : ℚ) +
          -(OMA.S_mo_484065.natCast Rq (k + 1) : ℚ) = 1 := hm
      rw [Rq_nat] at h3
      have : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith


theorem rMulOne (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem rAddZero (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem rRightDistrib (R : OMA.S_mo_484065.CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem rNegAdd (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm]; exact R.add_neg a

theorem rMulZero (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (rAddZero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
        (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [← h]
    _ = R.zero := R.add_neg _

theorem rZeroMul (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm]; exact rMulZero R a

instance instZ (R : OMA.S_mo_484065.CommRing) : Zero R.Carrier := ⟨R.zero⟩
instance instA (R : OMA.S_mo_484065.CommRing) : Add R.Carrier := ⟨R.add⟩
instance instN (R : OMA.S_mo_484065.CommRing) : Neg R.Carrier := ⟨R.neg⟩
instance instS (R : OMA.S_mo_484065.CommRing) : Sub R.Carrier := ⟨rsub R⟩

instance instCR (R : OMA.S_mo_484065.CommRing) : _root_.CommRing R.Carrier where
  add := R.add
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := R.add_assoc
  zero := R.zero
  zero_add := R.zero_add
  add_zero := rAddZero R
  neg := R.neg
  sub := rsub R
  sub_eq_add_neg := fun _ _ => rfl
  neg_add_cancel := rNegAdd R
  add_comm := R.add_comm
  mul := R.mul
  left_distrib := R.left_distrib
  right_distrib := rRightDistrib R
  zero_mul := rZeroMul R
  mul_zero := rMulZero R
  mul_assoc := R.mul_assoc
  one := R.one
  one_mul := R.one_mul
  mul_one := rMulOne R
  natCast := OMA.S_mo_484065.natCast R
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := OMA.S_mo_484065.intCast R
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  mul_comm := R.mul_comm

@[simp] theorem rAdd (R : OMA.S_mo_484065.CommRing) (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] theorem rMul (R : OMA.S_mo_484065.CommRing) (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] theorem rZero (R : OMA.S_mo_484065.CommRing) : R.zero = (0 : R.Carrier) := rfl
@[simp] theorem rOne (R : OMA.S_mo_484065.CommRing) : R.one = (1 : R.Carrier) := rfl
@[simp] theorem rNeg (R : OMA.S_mo_484065.CommRing) (a : R.Carrier) : R.neg a = -a := rfl
@[simp] theorem rSub (R : OMA.S_mo_484065.CommRing) (a b : R.Carrier) : rsub R a b = a - b := rfl
@[simp] theorem rInt (R : OMA.S_mo_484065.CommRing) (m : ℤ) :
    OMA.S_mo_484065.intCast R m = (m : R.Carrier) := rfl

theorem sumFin_eq (R : OMA.S_mo_484065.CommRing) :
    ∀ (n : ℕ) (f : Fin n → R.Carrier), sumFin R n f = ∑ i, f i
  | 0, f => by rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← sumFin_eq R n]; rfl

theorem sumFinInt_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFinInt n f = ∑ i, f i
  | 0, f => by rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← sumFinInt_eq n]; rfl

theorem comm3 {M : Type} [AddCommMonoid M] {n : ℕ} (g : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ b, ∑ c, ∑ a, g a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

theorem comm4 {M : Type} [AddCommMonoid M] {n : ℕ} (g : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ b, ∑ c, ∑ d, ∑ a, g a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact comm3 (fun a c d => g a b c d)

theorem L1a (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n) (f : Cochain0 R n)
    (a b c : Fin n) : cobdry1 R K (cobdry0 R K f) a b c = R.zero := by
  unfold cobdry1
  by_cases h : K.hasFace a b c = true
  · obtain ⟨h1, h2, h3⟩ := K.face_edges a b c h
    simp only [if_pos h, cobdry0, if_pos h1, if_pos h2, if_pos h3, rAdd, rSub, rZero]
    ring
  · simp only [if_neg h]

theorem L1b (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n) (α : Cochain1 R n)
    (a b c d : Fin n) : cobdry2 R K (cobdry1 R K α) a b c d = R.zero := by
  unfold cobdry2
  by_cases h : K.hasTet a b c d = true
  · obtain ⟨h1, h2, h3, h4⟩ := K.tet_faces a b c d h
    simp only [if_pos h, cobdry1, if_pos h1, if_pos h2, if_pos h3, if_pos h4, rAdd, rSub, rZero]
    ring
  · simp only [if_neg h]

theorem L1c (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n) (f : Cochain0 R n)
    (c : Chain1 n) : pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c) := by
  simp only [pair1, pair0, cobdry0, bdry1, sumFin_eq, sumFinInt_eq, rMul, rZero, rSub, rInt]
  have h : ∀ a b, (if K.hasEdge a b = true then ((c a b : ℤ) : R.Carrier) *
      (if K.hasEdge a b = true then f b - f a else 0) else 0)
      = (if K.hasEdge a b = true then ((c a b : ℤ) : R.Carrier) * f b else 0) -
        (if K.hasEdge a b = true then ((c a b : ℤ) : R.Carrier) * f a else 0) := by
    intro a b; split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib]
  push_cast
  simp only [sub_mul, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

theorem bdry2_zero {n : ℕ} (K : SimplicialComplex n) (c : Chain2 n) (u v : Fin n)
    (h : ¬ K.hasEdge u v = true) : bdry2 K c u v = 0 := by
  simp only [bdry2, sumFinInt_eq]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · simp
  · intro d _; rw [if_neg]; intro hf; exact h (K.face_edges _ _ _ hf).1
  · intro b _; rw [if_neg]; intro hf; exact h (K.face_edges _ _ _ hf).2.2
  · intro a _; rw [if_neg]; intro hf; exact h (K.face_edges _ _ _ hf).2.1

theorem bdry3_zero {n : ℕ} (K : SimplicialComplex n) (c : Chain3 n) (u v w : Fin n)
    (h : ¬ K.hasFace u v w = true) : bdry3 K c u v w = 0 := by
  simp only [bdry3, sumFinInt_eq]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · simp
  · intro e _; rw [if_neg]; intro hf; exact h (K.tet_faces _ _ _ _ hf).2.2.2
  · intro d _; rw [if_neg]; intro hf; exact h (K.tet_faces _ _ _ _ hf).2.2.1
  · intro b _; rw [if_neg]; intro hf; exact h (K.tet_faces _ _ _ _ hf).2.1
  · intro a _; rw [if_neg]; intro hf; exact h (K.tet_faces _ _ _ _ hf).1

theorem L1d (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n) (α : Cochain1 R n)
    (c : Chain2 n) : pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c) := by
  have hR : pair1 R K α (bdry2 K c) = ∑ u, ∑ v, ((bdry2 K c u v : ℤ) : R.Carrier) * α u v := by
    simp only [pair1, sumFin_eq]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : K.hasEdge u v = true
    · rw [if_pos h]; rfl
    · rw [if_neg h, bdry2_zero K c u v h]; simp
  rw [hR]
  simp only [pair2, cobdry1, bdry2, sumFin_eq, sumFinInt_eq, rAdd, rMul, rZero, rSub, rInt]
  have hL : ∀ a b d, (if K.hasFace a b d = true then ((c a b d : ℤ) : R.Carrier) *
      (if K.hasFace a b d = true then α b d - α a d + α a b else 0) else 0)
      = ((if K.hasFace a b d = true then ((c a b d : ℤ) : R.Carrier) * α b d else 0) -
        (if K.hasFace a b d = true then ((c a b d : ℤ) : R.Carrier) * α a d else 0)) +
        (if K.hasFace a b d = true then ((c a b d : ℤ) : R.Carrier) * α a b else 0) := by
    intro a b d; split_ifs <;> ring
  simp only [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  simp only [add_mul, sub_mul, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  congr 1
  congr 1
  · exact comm3 (fun a u v => if K.hasFace a u v = true then ((c a u v : ℤ) : R.Carrier) * α u v else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm

theorem L1e (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n) (β : Cochain2 R n)
    (c : Chain3 n) : pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c) := by
  have hR : pair2 R K β (bdry3 K c) =
      ∑ u, ∑ v, ∑ w, ((bdry3 K c u v w : ℤ) : R.Carrier) * β u v w := by
    simp only [pair2, sumFin_eq]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    by_cases h : K.hasFace u v w = true
    · rw [if_pos h]; rfl
    · rw [if_neg h, bdry3_zero K c u v w h]; simp
  rw [hR]
  simp only [pair3, cobdry2, bdry3, sumFin_eq, sumFinInt_eq, rAdd, rMul, rZero, rSub, rInt]
  have hL : ∀ a b d e, (if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) *
      (if K.hasTet a b d e = true then β b d e + β a b e - (β a d e + β a b d) else 0) else 0)
      = (((if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) * β b d e else 0) -
        (if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) * β a d e else 0)) +
        (if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) * β a b e else 0)) -
        (if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) * β a b d else 0) := by
    intro a b d e; split_ifs <;> ring
  simp only [hL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  simp only [add_mul, sub_mul, Finset.sum_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  congr 1
  congr 1
  congr 1
  · exact comm4 (fun a u v w =>
      if K.hasTet a u v w = true then ((c a u v w : ℤ) : R.Carrier) * β u v w else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact comm3 (fun b d e =>
      if K.hasTet a b d e = true then ((c a b d e : ℤ) : R.Carrier) * β a d e else 0)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_comm


theorem L2a (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n)
    (α₀ : Chain1 n) (f : Cochain0 R n) (α : Cochain1 R n)
    (h : ∀ a b : Fin n, K.hasEdge a b = true →
      α a b = R.add (OMA.S_mo_484065.intCast R (α₀ a b)) (cobdry0 R K f a b)) :
    HasCircularLift R K α f := by
  intro a b hab
  refine ⟨α₀ a b, ?_⟩
  rw [h a b hab]
  simp only [cobdry0, if_pos hab, rAdd, rSub, rInt]
  ring

theorem pair1_int (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n)
    (g : Fin n → Fin n → ℤ) (z : Chain1 n) :
    pair1 R K (fun a b => ((g a b : ℤ) : R.Carrier)) z =
      ((∑ a, ∑ b, if K.hasEdge a b = true then z a b * g a b else 0 : ℤ) : R.Carrier) := by
  simp only [pair1, sumFin_eq, rMul, rZero, rInt]
  push_cast
  rfl

theorem pair2_int (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n)
    (g : Fin n → Fin n → Fin n → ℤ) (z : Chain2 n) :
    pair2 R K (fun a b c => ((g a b c : ℤ) : R.Carrier)) z =
      ((∑ a, ∑ b, ∑ c, if K.hasFace a b c = true then z a b c * g a b c else 0 : ℤ) :
        R.Carrier) := by
  simp only [pair2, sumFin_eq, rMul, rZero, rInt]
  push_cast
  rfl

theorem L2b (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n)
    (α : Cochain1 R n) (θ : Cochain0 R n) (hθ : HasCircularLift R K α θ)
    (z : Chain1 n) (hz : IsCycle1 K z) :
    ∃ m : ℤ, pair1 R K α z = OMA.S_mo_484065.intCast R m := by
  classical
  choose m hm using hθ
  let m' : Fin n → Fin n → ℤ := fun a b => if h : K.hasEdge a b = true then m a b h else 0
  refine ⟨∑ a, ∑ b, if K.hasEdge a b = true then z a b * m' a b else 0, ?_⟩
  have e1 : pair1 R K α z =
      pair1 R K (fun a b => ((m' a b : ℤ) : R.Carrier)) z + pair1 R K (cobdry0 R K θ) z := by
    simp only [pair1, sumFin_eq]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases he : K.hasEdge a b = true
    · have hh := hm a b he
      simp only [rSub, rInt] at hh
      simp only [if_pos he, m', dif_pos he, cobdry0, rSub, rInt, rMul]
      rw [← hh]; ring
    · simp only [if_neg he]; simp
  have e2 : pair0 R θ (bdry1 K z) = 0 := by
    simp only [pair0, sumFin_eq]
    apply Finset.sum_eq_zero; intro a _; rw [hz a]; simp
  rw [e1, L1c, e2, pair1_int, add_zero]
  rfl

theorem L3a : IsCycle2 sphereS2 fundCycleS2 := by
  intro u v; fin_cases u <;> fin_cases v <;> rfl

theorem pairS2 (R : OMA.S_mo_484065.CommRing) (β : Cochain2 R 4) :
    pair2 R sphereS2 β fundCycleS2 = -β 0 1 2 + β 0 1 3 - β 0 2 3 + β 1 2 3 := by
  simp only [pair2, sumFin_eq, Fin.sum_univ_four, rMul, rZero, rInt]
  simp [sphereS2, fundCycleS2]
  ring

theorem L3b (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : ℤ, ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
      z a b c = d * fundCycleS2 a b c := by
  have e01 := hz 0 1
  have e02 := hz 0 2
  have e12 := hz 1 2
  simp only [bdry2, sumFinInt_eq, Fin.sum_univ_four] at e01 e02 e12
  simp [sphereS2] at e01 e02 e12
  refine ⟨z 1 2 3, ?_⟩
  intro a b c h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sphereS2, fundCycleS2] at h ⊢ <;> omega


theorem L3c (R : OMA.S_mo_484065.CommRing) (n : ℕ) (K : SimplicialComplex n)
    (Φ : Chain2 n → Chain2 4)
    (hΦ : ∀ z : Chain2 n, IsCycle2 K z → IsCycle2 sphereS2 (Φ z))
    (ω : Cochain2 R 4)
    (hω : pair2 R sphereS2 ω fundCycleS2 = R.one)
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ d : ℤ, pair2 R sphereS2 ω (Φ z) = OMA.S_mo_484065.intCast R d := by
  obtain ⟨d, hd⟩ := L3b (Φ z) (hΦ z hz)
  refine ⟨d, ?_⟩
  rw [pairS2] at hω
  have h1 : pair2 R sphereS2 ω (Φ z) =
      ((d : ℤ) : R.Carrier) * (-ω 0 1 2 + ω 0 1 3 - ω 0 2 3 + ω 1 2 3) := by
    have f012 := hd 0 1 2 rfl
    have f013 := hd 0 1 3 rfl
    have f023 := hd 0 2 3 rfl
    have f123 := hd 1 2 3 rfl
    simp only [pair2, sumFin_eq, Fin.sum_univ_four, rMul, rZero, rInt]
    simp [sphereS2, f012, f013, f023, f123, fundCycleS2]
    ring
  rw [h1, hω]; simp

theorem L3d (R : OMA.S_mo_484065.CommRing) (n : ℕ) (K : SimplicialComplex n)
    (β : Cochain2 R n) (β₀ : Chain2 n) (η : Cochain1 R n)
    (h : ∀ a b c : Fin n, K.hasFace a b c = true →
      β a b c = R.add (OMA.S_mo_484065.intCast R (β₀ a b c)) (cobdry1 R K η a b c))
    (z : Chain2 n) (hz : IsCycle2 K z) :
    ∃ m : ℤ, pair2 R K β z = OMA.S_mo_484065.intCast R m := by
  refine ⟨∑ a, ∑ b, ∑ d, if K.hasFace a b d = true then z a b d * β₀ a b d else 0, ?_⟩
  have e1 : pair2 R K β z =
      pair2 R K (fun a b c => ((β₀ a b c : ℤ) : R.Carrier)) z + pair2 R K (cobdry1 R K η) z := by
    simp only [pair2, sumFin_eq]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hf : K.hasFace a b d = true
    · simp only [if_pos hf, h a b d hf, rAdd, rMul, rInt]; ring
    · simp only [if_neg hf]; simp
  have e2 : pair1 R K η (bdry2 K z) = 0 := by
    simp only [pair1, sumFin_eq]
    apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
    rw [hz a b]; simp
  rw [e1, L1d, e2, add_zero]
  exact pair2_int R K β₀ z

theorem L4a (R : OMA.S_mo_484065.CommRing) (β : Cochain2 R 4) :
    (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
      ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
        β a b c = R.add (OMA.S_mo_484065.intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
    (∃ m : ℤ, pair2 R sphereS2 β fundCycleS2 = OMA.S_mo_484065.intCast R m) := by
  constructor
  · rintro ⟨β₀, η, h⟩
    exact L3d R 4 sphereS2 β β₀ η h fundCycleS2 L3a
  · rintro ⟨m, hm⟩
    rw [pairS2] at hm
    simp only [rInt] at hm
    refine ⟨fun a b c => if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then m else 0,
      fun a b => if a.val = 1 ∧ b.val = 2 then β 0 1 2 else if a.val = 1 ∧ b.val = 3 then β 0 1 3
        else if a.val = 2 ∧ b.val = 3 then β 0 2 3 else 0, ?_⟩
    intro a b c h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sphereS2] at h <;>
      simp [cobdry1, sphereS2] <;> linear_combination hm

def betaHalf (R : OMA.S_mo_484065.CommRing) (half : R.Carrier) : Cochain2 R 4 :=
  fun a b c => if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then half else R.zero

theorem L4b (R : OMA.S_mo_484065.CommRing) (half : R.Carrier)
    (hh : R.add half half = R.one)
    (hno : ∀ m : ℤ, R.add (OMA.S_mo_484065.intCast R m) (OMA.S_mo_484065.intCast R m) ≠ R.one) :
    ∃ β : Cochain2 R 4,
      IsCocycle2 R sphereS2 β ∧
      pair2 R sphereS2 β fundCycleS2 = half ∧
      ¬ (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
          ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
            β a b c = R.add (OMA.S_mo_484065.intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ∧
      ∀ (Φ : Chain2 4 → Chain2 4),
        (∀ z : Chain2 4, IsCycle2 sphereS2 z → IsCycle2 sphereS2 (Φ z)) →
        ∀ (ω : Cochain2 R 4),
          pair2 R sphereS2 ω fundCycleS2 = R.one →
          pair2 R sphereS2 ω (Φ fundCycleS2) ≠ pair2 R sphereS2 β fundCycleS2 := by
  have hp : pair2 R sphereS2 (betaHalf R half) fundCycleS2 = half := by
    rw [pairS2]; simp [betaHalf]
  refine ⟨betaHalf R half, ?_, hp, ?_, ?_⟩
  · intro a b c d; rfl
  · intro hc
    obtain ⟨m, hm⟩ := (L4a R _).1 hc
    rw [hp] at hm
    exact hno m (by rw [← hm]; exact hh)
  · intro Φ hΦ ω hω heq
    obtain ⟨d, hd⟩ := L3c R 4 sphereS2 Φ hΦ ω hω fundCycleS2 L3a
    rw [hp, hd] at heq
    exact hno d (by rw [heq]; exact hh)

end OMA.P_mo_484065

open OMA.P_mo_484065 in
theorem OMA.solution : type_of% @OMA.S_mo_484065.main := by
  refine ⟨fun R n K => ⟨L1a R K, L1b R K, L1c R K, L1d R K, L1e R K⟩,
    fun R n K => ⟨L2a R K, L2b R K⟩, ⟨L3a, L3b, L3c, L3d⟩, ⟨L4a, L4b, L4c⟩⟩
