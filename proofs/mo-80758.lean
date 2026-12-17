import OMAStatements.S_mo_80758
import Mathlib

open OMA.S_mo_80758

namespace OMA.P_mo_80758

open PowerSeries

def mulF {R : Type} [CommRing R] {d : Nat} (p q : Fin (d+1) → R) : Fin (d+1) → R :=
  fun k => ∑ i : Fin (k.val+1),
    p ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩ *
    q ⟨k.val - i.val, by have := k.isLt; omega⟩

theorem mulF_coeff {R : Type} [CommRing R] {d : Nat} (p q : Fin (d+1) → R) (A B : R⟦X⟧)
    (hA : ∀ i : Fin (d+1), coeff i.val A = p i) (hB : ∀ i : Fin (d+1), coeff i.val B = q i)
    (k : Fin (d+1)) : mulF p q k = coeff k.val (A * B) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range (fun i => coeff i A * coeff (k.val - i) B)]
  unfold mulF
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := i.isLt
  have hk := k.isLt
  rw [hA ⟨i.val, by omega⟩, hB ⟨k.val - i.val, by omega⟩]

theorem inv_unique {R : Type} [CommRing R] {d : Nat} (p : Fin (d+1) → R)
    (hp : p ⟨0, Nat.zero_lt_succ d⟩ = 1) :
    ∃ q : Fin (d+1) → R, mulF p q = (fun k => if k.val = 0 then 1 else 0) ∧
      ∀ q', mulF p q' = (fun k => if k.val = 0 then 1 else 0) → q' = q := by
  let ext : (Fin (d+1) → R) → ℕ → R := fun f n => if h : n < d+1 then f ⟨n, h⟩ else 0
  have hext : ∀ f (i : Fin (d+1)), coeff i.val (mk (ext f)) = f i := by
    intro f i
    rw [coeff_mk]
    exact dif_pos i.isLt
  have hA0 : constantCoeff (mk (ext p)) = ((1 : Rˣ) : R) := by
    have := hext p ⟨0, Nat.zero_lt_succ d⟩
    rw [Units.val_one, ← coeff_zero_eq_constantCoeff_apply]
    rw [hp] at this
    exact this
  have hQ : mk (ext p) * invOfUnit (mk (ext p)) 1 = 1 := mul_invOfUnit _ _ hA0
  refine ⟨fun k => coeff k.val (invOfUnit (mk (ext p)) 1), ?_, ?_⟩
  · funext k
    rw [mulF_coeff p _ (mk (ext p)) (invOfUnit (mk (ext p)) 1) (hext p) (fun i => rfl) k, hQ,
      coeff_one]
  · intro q' hq'
    have hdvd : (X : R⟦X⟧) ^ (d+1) ∣ mk (ext p) * mk (ext q') - 1 := by
      rw [X_pow_dvd_iff]
      intro m hm
      have h := (mulF_coeff p q' (mk (ext p)) (mk (ext q')) (hext p) (hext q') ⟨m, hm⟩).symm
      rw [hq'] at h
      rw [map_sub, coeff_one]
      simp only at h
      rw [h]
      simp
    have hdvd2 : (X : R⟦X⟧) ^ (d+1) ∣ mk (ext q') - invOfUnit (mk (ext p)) 1 := by
      have e : mk (ext q') - invOfUnit (mk (ext p)) 1 =
          invOfUnit (mk (ext p)) 1 * (mk (ext p) * mk (ext q') - 1) := by
        have hQA : invOfUnit (mk (ext p)) 1 * mk (ext p) = 1 := by rw [mul_comm]; exact hQ
        calc _ = (invOfUnit (mk (ext p)) 1 * mk (ext p)) * mk (ext q')
                  - invOfUnit (mk (ext p)) 1 := by rw [hQA, one_mul]
          _ = _ := by ring
      rw [e]
      exact Dvd.dvd.mul_left hdvd _
    funext k
    have := (X_pow_dvd_iff.mp hdvd2) k.val k.isLt
    rw [map_sub, hext q' k, sub_eq_zero] at this
    exact this

theorem sumInt_eq (n : Nat) (f : Fin n → Int) : sumInt n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt, ih, Fin.sum_univ_castSucc]; rfl

theorem sumBool_eq (n : Nat) (f : Fin n → Bool) : sumBool n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBool, ih, Fin.sum_univ_castSucc]; rfl

theorem part1a : ∀ (d : Nat) (p : TruncPolyInt d), p ⟨0, Nat.zero_lt_succ d⟩ = 1 →
    ∃ q : TruncPolyInt d,
      truncPolyIntMul p q = truncPolyIntOne d ∧
      ∀ q' : TruncPolyInt d, truncPolyIntMul p q' = truncPolyIntOne d → q' = q := by
  intro d p hp
  have hmul : ∀ q : TruncPolyInt d, truncPolyIntMul p q = mulF (R := Int) p q :=
    fun q => funext fun k => sumInt_eq _ _
  have hone : truncPolyIntOne d = (fun k : Fin (d+1) => if k.val = 0 then (1:Int) else 0) := rfl
  obtain ⟨q, hq, hu⟩ := inv_unique (R := Int) p hp
  refine ⟨q, (hmul q).trans (hq.trans hone.symm), ?_⟩
  intro q' h
  exact hu q' ((hmul q').symm.trans (h.trans hone))

theorem part1b : ∀ (d : Nat) (p : TruncPolyZ2 d), p ⟨0, Nat.zero_lt_succ d⟩ = true →
    ∃ q : TruncPolyZ2 d,
      truncPolyZ2Mul p q = truncPolyZ2One d ∧
      ∀ q' : TruncPolyZ2 d, truncPolyZ2Mul p q' = truncPolyZ2One d → q' = q := by
  intro d p hp
  have hmul : ∀ q : TruncPolyZ2 d, truncPolyZ2Mul p q = mulF (R := Bool) p q :=
    fun q => funext fun k => sumBool_eq _ _
  have hone : truncPolyZ2One d = (fun k : Fin (d+1) => if k.val = 0 then (1:Bool) else 0) := by
    funext k
    by_cases h : k.val = 0 <;> simp [truncPolyZ2One, h] <;> rfl
  obtain ⟨q, hq, hu⟩ := inv_unique (R := Bool) p hp
  refine ⟨q, (hmul q).trans (hq.trans hone.symm), ?_⟩
  intro q' h
  exact hu q' ((hmul q').symm.trans (h.trans hone))

theorem part2a (ν : PontryaginBundle cp2CohomRing)
    (h : WhitneyPontryaginDual cp2TangentBundle ν) : ν.p 1 = (-3 : Int) := by
  have h1 := h 1 le_rfl
  have h0 : ν.p 0 = cp2CohomRing.one := ν.p_zero
  have e : ∀ a b : Int, 0 + 1 * a + 3 * b = 0 → b = 1 → a = -3 := by intros; omega
  exact e (ν.p 1) (ν.p 0) h1 h0

theorem part2b (H : GradedRing) (f : GradedRingHom H cp2CohomRing) (ν : PontryaginBundle H)
    (hw : WhitneyPontryaginDual cp2TangentBundle (pullbackPontryagin f ν)) :
    ¬ AdmitsOrientedSplitting 1 ν := by
  rintro ⟨_, η, e, _, hp, he⟩
  have h3 := part2a _ hw
  have h4 : f.toFun (4*1) (ν.p 1) = (-3 : Int) := h3
  rw [hp 1, he] at h4
  have h5 : f.toFun (2*1+2*1) (H.cup e e) = (-3 : Int) := h4
  rw [f.map_cup] at h5
  have key : ∀ x : Int, x * x = -3 → False := by intro x hx; nlinarith [mul_self_nonneg x]
  exact key (f.toFun (2*1) e) h5

end OMA.P_mo_80758

open OMA.P_mo_80758 in
theorem OMA.solution : type_of% @OMA.S_mo_80758.main := by
  refine ⟨⟨part1a, part1b⟩, ⟨fun ν h => ⟨part2a ν h, ?_⟩, part2b⟩, ?_, ?_, ?_⟩
  · intro hs
    obtain ⟨_, η, e, _, hp, he⟩ := hs
    have h3 := part2a ν h
    rw [hp 1, he] at h3
    have key : ∀ x : Int, x * x = -3 → False := by intro x hx; nlinarith [mul_self_nonneg x]
    exact key e h3
  · obtain ⟨q, hq, hu⟩ := part1b 2 cp2StiefelWhitney rfl
    have hw : truncPolyZ2Mul cp2StiefelWhitney (fun k => decide (k.val < 2)) = truncPolyZ2One 2 := by
      funext k
      fin_cases k <;> rfl
    have hqw := hu _ hw
    refine ⟨fun k => decide (k.val < 2), hw, rfl, rfl, rfl, fun w' h' => ?_⟩
    rw [hu w' h', hqw]
  · have hc : cwEulerChar 2 rp2Cells = 1 := by decide
    refine ⟨hc, fun dat => ?_⟩
    have w : (dat.eulerNum - 2 * 1) % 4 = 0 := dat.whitney_cong
    constructor <;> omega
  · intro T
    refine ⟨fun m n h => ?_, fun m n h => ?_, fun n hn => ⟨n-2, by omega, by omega, by omega⟩,
      fun n hn => ⟨n-3, by omega, by omega, by omega⟩⟩
    · have h1 := T.valid_dims _ _ _ h
      have h2 : ¬ (n - m = 1) := fun e => T.no_codim1 _ _ _ e h
      have h3 : ¬ (m < n - m) := fun e => T.no_high_codim _ _ _ e h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · have h1 := T.valid_dims _ _ _ h
      have h2 : ¬ (n - m = 1) := fun e => T.no_codim1 _ _ _ e h
      have h3 : ¬ (m < n - m) := fun e => T.no_high_codim _ _ _ e h
      have h4 : ¬ (n - m = 2) := fun e => T.no_orientable_codim2 _ _ e h
      have h5 : ¬ (n - m = m) := fun e => T.no_orientable_middle _ _ e h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
