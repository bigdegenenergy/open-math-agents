import OMAStatements.S_mo_512160
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Support

open OMA.S_mo_512160

namespace OMA.P_mo_512160

open TensorProduct

lemma koszulDiff_comp_self (A : Type) [CommRing A] (n : ℕ) (f : Fin n → A) (p : ℕ)
    (x : KoszulMod A n (p + 2)) :
    koszulDiff A n f p (koszulDiff A n f (p + 1) x) = 0 := by
  funext J
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let g : Fin n → Fin n → A := fun i j =>
    if hi : i ∉ J.1 then
      if hj : j ∉ insert i J.1 then
        (-1 : A) ^ ((J.1.filter (· < i)).card) * f i *
          ((-1 : A) ^ (((insert i J.1).filter (· < j)).card) * f j *
            x ⟨insert j (insert i J.1), by
              rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, J.2]⟩)
      else 0
    else 0
  have hsum :
      (∑ i : Fin n,
        if hi : i ∉ J.1 then
          (-1 : A) ^ ((J.1.filter (· < i)).card) * f i *
            ∑ j : Fin n,
              if hj : j ∉ insert i J.1 then
                (-1 : A) ^ (((insert i J.1).filter (· < j)).card) * f j *
                  x ⟨insert j (insert i J.1), by
                    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, J.2]⟩
              else 0
        else 0) = ∑ i : Fin n, ∑ j : Fin n, g i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J.1
    · simp [g, hi]
    · simp only [g, dif_pos hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  rw [hsum]
  have hsplit : ∀ i j : Fin n, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.not_gt]
    · have hii : g i i = 0 := by simp [g]
      simp [hii]
    · simp [hij, hij.not_gt]
  have hsplit_sum :
      (∑ i : Fin n, ∑ j : Fin n, g i j) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0 := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, g i j)
          = ∑ i : Fin n, ∑ j : Fin n, ((if i < j then g i j else 0) + (if j < i then g i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then g i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0 := by
        simp only [Finset.sum_add_distrib]
  rw [hsplit_sum]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then g i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then g j i else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    by_cases hi : i ∈ J.1
    · have hij_ins : i ∈ insert j J.1 := Finset.mem_insert_of_mem hi
      simp [g, hi, hij_ins]
    · by_cases hj : j ∈ J.1
      · have hji_ins : j ∈ insert i J.1 := Finset.mem_insert_of_mem hj
        simp [g, hj, hji_ins]
      · have hij_ne : i ≠ j := hij.ne
        have hji_ne : j ≠ i := hij.ne'
        have hj_ins : j ∉ insert i J.1 := by simp [hj, hji_ne]
        have hi_ins : i ∉ insert j J.1 := by simp [hi, hij_ne]
        have hf1 : (insert i J.1).filter (· < j) = insert i (J.1.filter (· < j)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hkj⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hk, hkj⟩
          · rintro (rfl | ⟨hk, hkj⟩)
            · exact ⟨Or.inl rfl, hij⟩
            · exact ⟨Or.inr hk, hkj⟩
        have hc1 : ((insert i J.1).filter (· < j)).card = (J.1.filter (· < j)).card + 1 := by
          rw [hf1, Finset.card_insert_of_notMem (by simp [hi])]
        have hf2 : (insert j J.1).filter (· < i) = J.1.filter (· < i) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hki⟩
            · exact absurd hki hij.not_gt
            · exact ⟨hk, hki⟩
          · rintro ⟨hk, hki⟩
            exact ⟨Or.inr hk, hki⟩
        have hx :
            x ⟨insert j (insert i J.1), by
              rw [Finset.card_insert_of_notMem hj_ins, Finset.card_insert_of_notMem hi, J.2]⟩ =
            x ⟨insert i (insert j J.1), by
              rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hj, J.2]⟩ :=
          congrArg x (Subtype.ext (Finset.insert_comm j i J.1))
        simp only [g, dif_pos hi, dif_pos hj, dif_pos hj_ins, dif_pos hi_ins, hc1, hf2, hx, pow_succ]
        ring
  · simp [hij]

abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n) ℤ

noncomputable def liftC {n : ℕ} : PolyRing n →ₐ[ℤ] PolyRing (n + 1) :=
  MvPolynomial.rename Fin.succ

noncomputable def coeffY {n : ℕ} (k : ℕ) : PolyRing (n + 1) →+ PolyRing n where
  toFun p := (MvPolynomial.finSuccEquiv ℤ n p).coeff k
  map_zero' := by simp
  map_add' x y := by simp

lemma liftC_X {n : ℕ} (j : Fin n) : liftC (MvPolynomial.X j) = MvPolynomial.X j.succ :=
  MvPolynomial.rename_X Fin.succ j

lemma finSuccEquiv_liftC {n : ℕ} (p : PolyRing n) :
    MvPolynomial.finSuccEquiv ℤ n (liftC p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [liftC, MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, liftC_X, MvPolynomial.finSuccEquiv_X_succ, hp]

lemma coeffY_liftC_mul {n : ℕ} (k : ℕ) (q : PolyRing n) (p : PolyRing (n + 1)) :
    coeffY k (liftC q * p) = q * coeffY k p := by
  simp only [coeffY, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, finSuccEquiv_liftC,
    Polynomial.coeff_C_mul]

lemma coeffY_X_zero_mul_zero {n : ℕ} (p : PolyRing (n + 1)) :
    coeffY 0 (MvPolynomial.X 0 * p) = 0 := by
  simp [coeffY, MvPolynomial.finSuccEquiv_X_zero]

lemma coeffY_X_zero_mul_succ {n : ℕ} (k : ℕ) (p : PolyRing (n + 1)) :
    coeffY (k + 1) (MvPolynomial.X 0 * p) = coeffY k p := by
  simp [coeffY, MvPolynomial.finSuccEquiv_X_zero]

lemma poly_eq_sum_range {n : ℕ} (p : PolyRing (n + 1)) (D : ℕ)
    (hD : (MvPolynomial.finSuccEquiv ℤ n p).natDegree < D) :
    p = ∑ k ∈ Finset.range D, liftC (coeffY k p) * MvPolynomial.X 0 ^ k := by
  apply (MvPolynomial.finSuccEquiv ℤ n).injective
  rw [map_sum]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hD]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coeffY, finSuccEquiv_liftC, MvPolynomial.finSuccEquiv_X_zero]

lemma eval_zero_liftC {n : ℕ} (q : PolyRing n) :
    MvPolynomial.eval (0 : Fin (n + 1) → ℤ) (liftC q) = MvPolynomial.eval (0 : Fin n → ℤ) q := by
  rw [liftC, MvPolynomial.eval_rename]
  rfl

lemma eval_zero_succ {n : ℕ} (p : PolyRing (n + 1)) :
    MvPolynomial.eval (0 : Fin (n + 1) → ℤ) p = MvPolynomial.eval (0 : Fin n → ℤ) (coeffY 0 p) := by
  have hp := poly_eq_sum_range p ((MvPolynomial.finSuccEquiv ℤ n p).natDegree + 1) (lt_add_one _)
  conv_lhs => rw [hp]
  rw [map_sum, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one]
    rw [eval_zero_liftC]
  · intro k _ hk
    simp [hk]
  · simp

def dropZero {n : ℕ} (I : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.succ ∈ I

lemma dropZero_map_succ {n : ℕ} (J : Finset (Fin n)) :
    dropZero (J.map (Fin.succEmb n)) = J := by
  ext j
  simp [dropZero]

lemma dropZero_insert_zero_map_succ {n : ℕ} (J : Finset (Fin n)) :
    dropZero (insert 0 (J.map (Fin.succEmb n))) = J := by
  ext j
  simp [dropZero, Fin.succ_ne_zero]

lemma map_succ_dropZero {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : 0 ∉ I) :
    (dropZero I).map (Fin.succEmb n) = I := by
  ext i
  cases i using Fin.cases with
  | zero => simp [dropZero, h0]
  | succ j => simp [dropZero]

lemma insert_zero_map_succ_dropZero {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : 0 ∈ I) :
    insert 0 ((dropZero I).map (Fin.succEmb n)) = I := by
  ext i
  cases i using Fin.cases with
  | zero => simp [dropZero, h0]
  | succ j => simp [dropZero]

lemma card_dropZero_of_notMem {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : 0 ∉ I) :
    (dropZero I).card = I.card := by
  rw [← Finset.card_map (Fin.succEmb n), map_succ_dropZero h0]

lemma card_dropZero_of_mem {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : 0 ∈ I) :
    (dropZero I).card + 1 = I.card := by
  have hnot : (0 : Fin (n + 1)) ∉ (dropZero I).map (Fin.succEmb n) := by simp
  rw [← Finset.card_map (Fin.succEmb n), ← Finset.card_insert_of_notMem hnot,
    insert_zero_map_succ_dropZero h0]

def part0 {A : Type} {n p : ℕ} (x : KoszulMod A (n + 1) p) : KoszulMod A n p :=
  fun J => x ⟨J.1.map (Fin.succEmb n), by rw [Finset.card_map, J.2]⟩

def part1 {A : Type} {n p : ℕ} (x : KoszulMod A (n + 1) (p + 1)) : KoszulMod A n p :=
  fun J => x ⟨insert 0 (J.1.map (Fin.succEmb n)), by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, J.2]⟩

def joinMod {A : Type} {n p : ℕ} (a : KoszulMod A n (p + 1)) (b : KoszulMod A n p) :
    KoszulMod A (n + 1) (p + 1) :=
  fun I =>
    if h0 : (0 : Fin (n + 1)) ∈ I.1 then
      b ⟨dropZero I.1, by have hc := card_dropZero_of_mem h0; omega⟩
    else
      a ⟨dropZero I.1, by rw [card_dropZero_of_notMem h0, I.2]⟩

lemma part0_joinMod {A : Type} {n p : ℕ} (a : KoszulMod A n (p + 1)) (b : KoszulMod A n p) :
    part0 (joinMod a b) = a := by
  funext J
  have h0 : (0 : Fin (n + 1)) ∉ J.1.map (Fin.succEmb n) := by simp
  simp only [part0, joinMod, dif_neg h0]
  exact congrArg a (Subtype.ext (dropZero_map_succ J.1))

lemma part1_joinMod {A : Type} {n p : ℕ} (a : KoszulMod A n (p + 1)) (b : KoszulMod A n p) :
    part1 (joinMod a b) = b := by
  funext J
  have h0 : (0 : Fin (n + 1)) ∈ insert 0 (J.1.map (Fin.succEmb n)) := by simp
  simp only [part1, joinMod, dif_pos h0]
  exact congrArg b (Subtype.ext (dropZero_insert_zero_map_succ J.1))

lemma koszul_ext_succ {A : Type} {n p : ℕ} {x y : KoszulMod A (n + 1) (p + 1)}
    (h0 : part0 x = part0 y) (h1 : part1 x = part1 y) : x = y := by
  funext I
  by_cases hmem : (0 : Fin (n + 1)) ∈ I.1
  · have h1J := congrFun h1 ⟨dropZero I.1, by have hc := card_dropZero_of_mem hmem; omega⟩
    have hx : part1 x ⟨dropZero I.1, by have hc := card_dropZero_of_mem hmem; omega⟩ = x I :=
      congrArg x (Subtype.ext (insert_zero_map_succ_dropZero hmem))
    have hy : part1 y ⟨dropZero I.1, by have hc := card_dropZero_of_mem hmem; omega⟩ = y I :=
      congrArg y (Subtype.ext (insert_zero_map_succ_dropZero hmem))
    rw [← hx, ← hy, h1J]
  · have h0J := congrFun h0 ⟨dropZero I.1, by rw [card_dropZero_of_notMem hmem, I.2]⟩
    have hx : part0 x ⟨dropZero I.1, by rw [card_dropZero_of_notMem hmem, I.2]⟩ = x I :=
      congrArg x (Subtype.ext (map_succ_dropZero hmem))
    have hy : part0 y ⟨dropZero I.1, by rw [card_dropZero_of_notMem hmem, I.2]⟩ = y I :=
      congrArg y (Subtype.ext (map_succ_dropZero hmem))
    rw [← hx, ← hy, h0J]

lemma part0_koszulDiff {A : Type} [CommRing A] {n p : ℕ} (f : Fin (n + 1) → A)
    (x : KoszulMod A (n + 1) (p + 1)) :
    part0 (koszulDiff A (n + 1) f p x) =
      koszulDiff A n (fun j => f j.succ) p (part0 x) + f 0 • part1 x := by
  funext J
  simp only [part0, part1, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Fin.sum_univ_succ]
  have hnot0 : (0 : Fin (n + 1)) ∉ J.1.map (Fin.succEmb n) := by simp
  have hcard0 : ((J.1.map (Fin.succEmb n)).filter (· < 0)).card = 0 := by simp
  rw [dif_pos hnot0, hcard0, pow_zero, one_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J.1
    · have hjs : j.succ ∈ J.1.map (Fin.succEmb n) := by simp [hj]
      simp [hj, hjs]
    · have hjs : j.succ ∉ J.1.map (Fin.succEmb n) := by simp [hj]
      have hfilt :
          ((J.1.map (Fin.succEmb n)).filter (· < j.succ)) = (J.1.filter (· < j)).map (Fin.succEmb n) := by
        ext k
        cases k using Fin.cases with
        | zero => simp
        | succ m => simp [Fin.succ_lt_succ_iff]
      have hc : ((J.1.map (Fin.succEmb n)).filter (· < j.succ)).card = (J.1.filter (· < j)).card := by
        rw [hfilt, Finset.card_map]
      have hx :
          x ⟨insert j.succ (J.1.map (Fin.succEmb n)), by
            rw [Finset.card_insert_of_notMem hjs, Finset.card_map, J.2]⟩ =
          x ⟨(insert j J.1).map (Fin.succEmb n), by
            rw [Finset.card_map, Finset.card_insert_of_notMem hj, J.2]⟩ := by
        refine congrArg x (Subtype.ext ?_)
        dsimp only
        exact (Finset.map_insert (Fin.succEmb n) j J.1).symm
      simp only [dif_pos hj, dif_pos hjs, hc, hx]

lemma part1_koszulDiff {A : Type} [CommRing A] {n p : ℕ} (f : Fin (n + 1) → A)
    (x : KoszulMod A (n + 1) (p + 2)) :
    part1 (koszulDiff A (n + 1) f (p + 1) x) =
      - koszulDiff A n (fun j => f j.succ) p (part1 x) := by
  funext J
  simp only [part1, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
  rw [Fin.sum_univ_succ]
  have hmem0 : (0 : Fin (n + 1)) ∈ insert 0 (J.1.map (Fin.succEmb n)) := by simp
  rw [dif_neg (not_not_intro hmem0), zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.1
  · have hjs : j.succ ∈ insert 0 (J.1.map (Fin.succEmb n)) := by simp [hj]
    simp [hj, hjs]
  · have hjs : j.succ ∉ insert 0 (J.1.map (Fin.succEmb n)) := by simp [hj, Fin.succ_ne_zero]
    have hfilt :
        (insert 0 (J.1.map (Fin.succEmb n))).filter (· < j.succ) =
          insert 0 ((J.1.filter (· < j)).map (Fin.succEmb n)) := by
      ext k
      cases k using Fin.cases with
      | zero => simp [Fin.succ_pos]
      | succ m => simp [Fin.succ_lt_succ_iff]
    have hnot0 : (0 : Fin (n + 1)) ∉ (J.1.filter (· < j)).map (Fin.succEmb n) := by simp
    have hc :
        ((insert 0 (J.1.map (Fin.succEmb n))).filter (· < j.succ)).card =
          (J.1.filter (· < j)).card + 1 := by
      rw [hfilt, Finset.card_insert_of_notMem hnot0, Finset.card_map]
    have hx :
        x ⟨insert j.succ (insert 0 (J.1.map (Fin.succEmb n))), by
          rw [Finset.card_insert_of_notMem hjs,
            Finset.card_insert_of_notMem (by simp), Finset.card_map, J.2]⟩ =
        x ⟨insert 0 ((insert j J.1).map (Fin.succEmb n)), by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm (Fin.succ_ne_zero _)]), Finset.card_map,
            Finset.card_insert_of_notMem hj, J.2]⟩ := by
      refine congrArg x (Subtype.ext ?_)
      dsimp only
      rw [Finset.insert_comm, Finset.map_insert]
      rfl
    simp only [dif_pos hj, dif_pos hjs, hc, hx, pow_succ]
    ring

noncomputable def liftMod {n p : ℕ} (c : KoszulMod (PolyRing n) n p) : KoszulMod (PolyRing (n + 1)) n p :=
  fun J => liftC (c J)

noncomputable def coeffMod {n p : ℕ} (k : ℕ) (a : KoszulMod (PolyRing (n + 1)) n p) :
    KoszulMod (PolyRing n) n p :=
  fun J => coeffY k (a J)

lemma coeffMod_add {n p : ℕ} (k : ℕ) (a b : KoszulMod (PolyRing (n + 1)) n p) :
    coeffMod k (a + b) = coeffMod k a + coeffMod k b := by
  funext J
  simp [coeffMod]

lemma coeffMod_X_zero_smul_zero {n p : ℕ} (a : KoszulMod (PolyRing (n + 1)) n p) :
    coeffMod 0 ((MvPolynomial.X 0 : PolyRing (n + 1)) • a) = 0 := by
  funext J
  exact coeffY_X_zero_mul_zero (a J)

lemma coeffMod_X_zero_smul_succ {n p : ℕ} (k : ℕ) (a : KoszulMod (PolyRing (n + 1)) n p) :
    coeffMod (k + 1) ((MvPolynomial.X 0 : PolyRing (n + 1)) • a) = coeffMod k a := by
  funext J
  exact coeffY_X_zero_mul_succ k (a J)

lemma koszulDiff_liftMod {n p : ℕ} (c : KoszulMod (PolyRing n) n (p + 1)) :
    koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) p (liftMod c) =
      liftMod (koszulDiff (PolyRing n) n MvPolynomial.X p c) := by
  funext J
  simp only [koszulDiff, liftMod, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.1
  · simp [hj]
  · simp only [dif_pos hj, map_mul, map_pow, map_neg, map_one, liftC_X]

lemma coeffMod_koszulDiff {n p : ℕ} (k : ℕ) (a : KoszulMod (PolyRing (n + 1)) n (p + 1)) :
    coeffMod k (koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) p a) =
      koszulDiff (PolyRing n) n MvPolynomial.X p (coeffMod k a) := by
  funext J
  simp only [coeffMod, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J.1
  · simp [hj]
  · simp only [dif_pos hj]
    have hX : (MvPolynomial.X j.succ : PolyRing (n + 1)) = liftC (MvPolynomial.X j) :=
      (liftC_X j).symm
    have hpow :
        ((-1 : PolyRing (n + 1)) ^ ((J.1.filter (· < j)).card)) =
          liftC ((-1 : PolyRing n) ^ ((J.1.filter (· < j)).card)) := by
      simp
    rw [hpow, hX, ← map_mul, coeffY_liftC_mul]

lemma mod_eq_sum_range {n p : ℕ} (a : KoszulMod (PolyRing (n + 1)) n p) (D : ℕ)
    (hD : ∀ J, (MvPolynomial.finSuccEquiv ℤ n (a J)).natDegree < D) :
    a = ∑ k ∈ Finset.range D, (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod k a) := by
  funext J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, liftMod, coeffMod]
  conv_lhs => rw [poly_eq_sum_range (a J) D (hD J)]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

noncomputable def modDegreeBound {n p : ℕ} (a : KoszulMod (PolyRing (n + 1)) n p) : ℕ :=
  (Finset.univ.sup fun J => (MvPolynomial.finSuccEquiv ℤ n (a J)).natDegree) + 1

lemma lt_modDegreeBound {n p : ℕ} (a : KoszulMod (PolyRing (n + 1)) n p)
    (J : { J : Finset (Fin n) // J.card = p }) :
    (MvPolynomial.finSuccEquiv ℤ n (a J)).natDegree < modDegreeBound a := by
  unfold modDegreeBound
  exact Nat.lt_succ_of_le
    (Finset.le_sup (f := fun J => (MvPolynomial.finSuccEquiv ℤ n (a J)).natDegree) (Finset.mem_univ J))

lemma eval_zero_koszulDiff_zero (n : ℕ) (y : KoszulMod (PolyRing n) n 1) :
    MvPolynomial.eval (0 : Fin n → ℤ)
      (koszulDiff (PolyRing n) n MvPolynomial.X 0 y ⟨∅, Finset.card_empty⟩) = 0 := by
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp

lemma koszul_exact_all (n : ℕ) :
    (∀ (p : ℕ) (x : KoszulMod (PolyRing n) n (p + 1)),
      koszulDiff (PolyRing n) n MvPolynomial.X p x = 0 →
      ∃ y : KoszulMod (PolyRing n) n (p + 2),
        koszulDiff (PolyRing n) n MvPolynomial.X (p + 1) y = x) ∧
    (∀ (x : KoszulMod (PolyRing n) n 0),
      MvPolynomial.eval (0 : Fin n → ℤ) (x ⟨∅, Finset.card_empty⟩) = 0 ↔
      ∃ y : KoszulMod (PolyRing n) n 1,
        koszulDiff (PolyRing n) n MvPolynomial.X 0 y = x) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro p x _
      refine ⟨0, ?_⟩
      funext I
      exfalso
      have hc : I.1.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_univ I.1
      rw [I.2, Finset.card_fin] at hc
      omega
    · intro x
      constructor
      · intro hx
        refine ⟨0, ?_⟩
        funext I
        have hI : I = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.eq_empty_of_isEmpty I.1)
        subst hI
        simp only [map_zero, Pi.zero_apply]
        set p := x ⟨∅, Finset.card_empty⟩
        have hc : p = MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0) p) := by
          apply (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).injective
          exact ((MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).commutes _).symm
        have hev : MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0) p =
            MvPolynomial.eval (0 : Fin 0 → ℤ) p := by
          conv_rhs => rw [hc]
          simp
        rw [hc, hev, hx, map_zero]
      · rintro ⟨y, rfl⟩
        exact eval_zero_koszulDiff_zero 0 y
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro p x hx
      have hpart0 :
          koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) p (part0 x) +
            (MvPolynomial.X 0 : PolyRing (n + 1)) • part1 x = 0 := by
        have h0 := congrArg part0 hx
        rw [part0_koszulDiff] at h0
        exact h0
      cases p with
      | zero =>
        have hc0 : koszulDiff (PolyRing n) n MvPolynomial.X 0 (coeffMod 0 (part0 x)) = 0 := by
          have h := congrArg (coeffMod 0) hpart0
          rw [coeffMod_add, coeffMod_koszulDiff, coeffMod_X_zero_smul_zero, add_zero] at h
          exact h
        obtain ⟨u0, hu0⟩ := ih.1 0 (coeffMod 0 (part0 x)) hc0
        have hc_succ : ∀ k : ℕ,
            coeffMod k (part1 x) =
              - koszulDiff (PolyRing n) n MvPolynomial.X 0 (coeffMod (k + 1) (part0 x)) := by
          intro k
          have h := congrArg (coeffMod (k + 1)) hpart0
          rw [coeffMod_add, coeffMod_koszulDiff, coeffMod_X_zero_smul_succ] at h
          exact eq_neg_of_add_eq_zero_right h
        let D := max (modDegreeBound (part0 x)) (modDegreeBound (part1 x))
        let u : KoszulMod (PolyRing (n + 1)) n 2 := liftMod u0
        let v : KoszulMod (PolyRing (n + 1)) n 1 :=
          ∑ k ∈ Finset.range D,
            (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod (k + 1) (part0 x))
        refine ⟨joinMod u v, koszul_ext_succ ?_ ?_⟩
        · rw [part0_koszulDiff, part0_joinMod, part1_joinMod]
          have hdu :
              koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) 1 u =
                liftMod (coeffMod 0 (part0 x)) := by
            simp only [u, koszulDiff_liftMod, hu0]
          have hXv :
              (MvPolynomial.X 0 : PolyRing (n + 1)) • v =
                ∑ k ∈ Finset.range D,
                  (MvPolynomial.X 0 ^ (k + 1) : PolyRing (n + 1)) •
                    liftMod (coeffMod (k + 1) (part0 x)) := by
            simp only [v, Finset.smul_sum, smul_smul, pow_succ']
          rw [hdu, hXv]
          have hsum :
              liftMod (coeffMod 0 (part0 x)) +
                  ∑ k ∈ Finset.range D,
                    (MvPolynomial.X 0 ^ (k + 1) : PolyRing (n + 1)) •
                      liftMod (coeffMod (k + 1) (part0 x)) =
                ∑ k ∈ Finset.range (D + 1),
                  (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod k (part0 x)) := by
            conv_rhs => rw [Finset.sum_range_succ', add_comm, pow_zero, one_smul]
          rw [hsum]
          refine (mod_eq_sum_range (part0 x) (D + 1) fun J => ?_).symm
          exact Nat.lt_succ_of_le (le_trans (le_of_lt (lt_modDegreeBound (part0 x) J))
            (le_max_left _ _))
        · rw [part1_koszulDiff, part1_joinMod]
          simp only [v, map_sum, map_smul, koszulDiff_liftMod, ← Finset.sum_neg_distrib]
          have hcongr :
              (∑ k ∈ Finset.range D,
                -((MvPolynomial.X 0 ^ k : PolyRing (n + 1)) •
                  liftMod (koszulDiff (PolyRing n) n MvPolynomial.X 0 (coeffMod (k + 1) (part0 x))))) =
                ∑ k ∈ Finset.range D,
                  (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod k (part1 x)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hc_succ k]
            funext J
            simp [liftMod]
          rw [hcongr]
          refine (mod_eq_sum_range (part1 x) D fun J => ?_).symm
          exact lt_of_lt_of_le (lt_modDegreeBound (part1 x) J) (le_max_right _ _)
      | succ p' =>
        have hpart1 :
            koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) p' (part1 x) = 0 := by
          have h1 := congrArg part1 hx
          rw [part1_koszulDiff] at h1
          change - koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) p' (part1 x) = 0 at h1
          exact neg_eq_zero.mp h1
        have hvf : ∀ k : ℕ, ∃ vk : KoszulMod (PolyRing n) n (p' + 2),
            koszulDiff (PolyRing n) n MvPolynomial.X (p' + 1) vk = coeffMod k (part1 x) := by
          intro k
          apply ih.1 p'
          rw [← coeffMod_koszulDiff, hpart1]
          funext J
          simp [coeffMod]
        choose vf hvf using hvf
        let D1 := modDegreeBound (part1 x)
        let v : KoszulMod (PolyRing (n + 1)) n (p' + 2) :=
          - ∑ k ∈ Finset.range D1, (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (vf k)
        have hdv :
            koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) (p' + 1) v =
              - part1 x := by
          simp only [v, map_neg, map_sum, map_smul, koszulDiff_liftMod]
          congr 1
          have hcongr :
              (∑ k ∈ Finset.range D1,
                (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) •
                  liftMod (koszulDiff (PolyRing n) n MvPolynomial.X (p' + 1) (vf k))) =
                ∑ k ∈ Finset.range D1,
                  (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod k (part1 x)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hvf k]
          rw [hcongr]
          exact (mod_eq_sum_range (part1 x) D1 (lt_modDegreeBound (part1 x))).symm
        let a' : KoszulMod (PolyRing (n + 1)) n (p' + 2) :=
          part0 x - (MvPolynomial.X 0 : PolyRing (n + 1)) • v
        have hda' :
            koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) (p' + 1) a' = 0 := by
          simp only [a', map_sub, map_smul, hdv, smul_neg, sub_neg_eq_add]
          exact hpart0
        have huf : ∀ k : ℕ, ∃ uk : KoszulMod (PolyRing n) n (p' + 3),
            koszulDiff (PolyRing n) n MvPolynomial.X (p' + 2) uk = coeffMod k a' := by
          intro k
          apply ih.1 (p' + 1)
          rw [← coeffMod_koszulDiff, hda']
          funext J
          simp [coeffMod]
        choose uf huf using huf
        let D2 := modDegreeBound a'
        let u : KoszulMod (PolyRing (n + 1)) n (p' + 3) :=
          ∑ k ∈ Finset.range D2, (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (uf k)
        have hdu :
            koszulDiff (PolyRing (n + 1)) n (fun j => MvPolynomial.X j.succ) (p' + 2) u = a' := by
          simp only [u, map_sum, map_smul, koszulDiff_liftMod]
          have hcongr :
              (∑ k ∈ Finset.range D2,
                (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) •
                  liftMod (koszulDiff (PolyRing n) n MvPolynomial.X (p' + 2) (uf k))) =
                ∑ k ∈ Finset.range D2,
                  (MvPolynomial.X 0 ^ k : PolyRing (n + 1)) • liftMod (coeffMod k a') := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [huf k]
          rw [hcongr]
          exact (mod_eq_sum_range a' D2 (lt_modDegreeBound a')).symm
        refine ⟨joinMod u v, koszul_ext_succ ?_ ?_⟩
        · rw [part0_koszulDiff, part0_joinMod, part1_joinMod, hdu]
          simp [a']
        · rw [part1_koszulDiff, part1_joinMod, hdv, neg_neg]
    · intro x
      constructor
      · intro hx
        set P := x ⟨∅, Finset.card_empty⟩
        have hx0 : MvPolynomial.eval (0 : Fin n → ℤ) (coeffY 0 P) = 0 := by
          rw [← eval_zero_succ P]
          exact hx
        let x0 : KoszulMod (PolyRing n) n 0 := fun _ => coeffY 0 P
        have hx0_eval : MvPolynomial.eval (0 : Fin n → ℤ) (x0 ⟨∅, Finset.card_empty⟩) = 0 := hx0
        obtain ⟨a0, ha0⟩ := (ih.2 x0).mp hx0_eval
        let D := (MvPolynomial.finSuccEquiv ℤ n P).natDegree + 1
        let a : KoszulMod (PolyRing (n + 1)) n 1 := liftMod a0
        let b : KoszulMod (PolyRing (n + 1)) n 0 := fun _ =>
          ∑ k ∈ Finset.range D, liftC (coeffY (k + 1) P) * MvPolynomial.X 0 ^ k
        refine ⟨joinMod a b, ?_⟩
        funext I
        have hI : I = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp I.2)
        subst hI
        have hpart0 :
            koszulDiff (PolyRing (n + 1)) (n + 1) MvPolynomial.X 0 (joinMod a b)
                ⟨∅, Finset.card_empty⟩ =
              part0 (koszulDiff (PolyRing (n + 1)) (n + 1) MvPolynomial.X 0 (joinMod a b))
                ⟨∅, Finset.card_empty⟩ := by
          simp [part0]
        rw [hpart0, part0_koszulDiff, part0_joinMod, part1_joinMod]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, koszulDiff_liftMod, ha0, liftMod, x0, b]
        have hmul :
            MvPolynomial.X 0 *
                ∑ k ∈ Finset.range D, liftC (coeffY (k + 1) P) * MvPolynomial.X 0 ^ k =
              ∑ k ∈ Finset.range D, liftC (coeffY (k + 1) P) * MvPolynomial.X 0 ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ']
          ring
        rw [hmul]
        have hsum :
            liftC (coeffY 0 P) +
                ∑ k ∈ Finset.range D, liftC (coeffY (k + 1) P) * MvPolynomial.X 0 ^ (k + 1) =
              ∑ k ∈ Finset.range (D + 1), liftC (coeffY k P) * MvPolynomial.X 0 ^ k := by
          conv_rhs => rw [Finset.sum_range_succ', add_comm, pow_zero, mul_one]
        rw [hsum]
        exact (poly_eq_sum_range P (D + 1) (by omega)).symm
      · rintro ⟨y, rfl⟩
        exact eval_zero_koszulDiff_zero (n + 1) y

lemma koszul_base_change (n : ℕ) (A : Type) [CommRing A] [Algebra (PolyRing n) A] (f : Fin n → A)
    (hf : ∀ i, algebraMap (PolyRing n) A (MvPolynomial.X i) = f i) :
    ∃ e : ∀ p : ℕ,
        (A ⊗[PolyRing n] KoszulMod (PolyRing n) n p) ≃ₗ[A] KoszulMod A n p,
      ∀ (p : ℕ) (z : A ⊗[PolyRing n] KoszulMod (PolyRing n) n (p + 1)),
        e p (LinearMap.lTensor A (koszulDiff (PolyRing n) n MvPolynomial.X p) z) =
          koszulDiff A n f p (e (p + 1) z) := by
  refine ⟨fun p => TensorProduct.piScalarRight (PolyRing n) A A { I : Finset (Fin n) // I.card = p }, ?_⟩
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a x =>
    funext J
    simp only [LinearMap.lTensor_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, koszulDiff, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J.1
    · simp [hi]
    · simp only [dif_pos hi, map_mul, map_pow, map_neg, map_one, hf i]
      ring

end OMA.P_mo_512160

theorem OMA.solution : type_of% @OMA.S_mo_512160.main :=
  ⟨OMA.P_mo_512160.koszulDiff_comp_self,
   OMA.P_mo_512160.koszul_exact_all,
   OMA.P_mo_512160.koszul_base_change⟩
