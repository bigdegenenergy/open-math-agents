import OMAStatements.S_mo_163448
import Mathlib

open OMA.S_mo_163448

namespace OMA.P_mo_163448

abbrev E (d : ℕ) := AddMonoid.End (Lattice d)

lemma cast_apply {d : ℕ} (a : ℤ) (x : Lattice d) (i : Fin d) :
    (a : E d) x i = a * x i := by
  change (a • x) i = _
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]

lemma level_split {d : ℕ} (T : E d) (n : ℤ) (hn : n ≠ 0) (h : level T n) :
    ∃ A : E d, T - 1 = (n : E d) * A := by
  classical
  choose f hf using h
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · funext i
    have hi := hf 0 i
    simpa [map_zero, hn] using hi.symm
  · intro x y
    funext i
    have hi := hf (x + y) i
    simp only [map_add, Pi.add_apply] at hi ⊢
    apply mul_left_cancel₀ hn
    rw [mul_add, ← hf x i, ← hf y i, ← hi]
    ring
  · ext x i
    exact (hf x i).trans (cast_apply n (f x) i).symm

lemma scalar_kernel {d : ℕ} {a b : ℤ} (hb : 1 < b)
    (hc : ∀ v : ℤ, b ∣ a * v → b ∣ v) (C : E d)
    (x : Lattice d) (hx : ((a : E d) + (b : E d) * C) x = 0) : x = 0 := by
  let F : E d := (a : E d) + (b : E d) * C
  have divis : ∀ j : ℕ, ∀ y : Lattice d, F y = 0 → ∀ i, b ^ j ∣ y i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro y hy
      have hydiv (i : Fin d) : b ∣ y i := by
        apply hc
        refine ⟨-C y i, ?_⟩
        have hi : a * y i + b * C y i = 0 := by
          have hi := congrFun hy i
          change ((a : E d) y + (b : E d) (C y)) i = 0 at hi
          simpa only [Pi.add_apply, cast_apply] using hi
        linarith
      choose z hz using hydiv
      have hyz : y = (b : E d) z := funext fun i => (hz i).trans (cast_apply b z i).symm
      have hbz : F ((b : E d) z) = 0 := hyz ▸ hy
      have hz0 : F z = 0 := by
        funext i
        have hcomm := (Int.cast_commute (α := E d) b F).eq
        have hh : (b : E d) (F z) = 0 := by
          change ((b : E d) * F) z = 0
          rw [hcomm]
          exact hbz
        have hi : b * F z i = 0 := by simpa [cast_apply] using congrFun hh i
        exact (mul_eq_zero.mp hi).resolve_left (by omega)
      intro i
      obtain ⟨w, hw⟩ := ih z hz0 i
      exact ⟨w, by rw [hz, hw, pow_succ']; ring⟩
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (divis (x i).natAbs x hx i)
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by omega)

lemma expansion {R : Type*} [Ring R] (V : R) (k : ℕ) :
    ∃ B : R, (1 + V) ^ k - 1 =
      ((k : R) + (k.choose 2 : R) * V + B * V ^ 2) * V := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(k.choose 2 : R) + B + B * V, ?_⟩
    have hp : (1 + V) ^ k = ((k : R) + (k.choose 2 : R) * V + B * V ^ 2) * V + 1 :=
      sub_eq_iff_eq_add.mp hB
    rw [pow_succ, hp, Nat.choose_succ_succ k 1, Nat.choose_one_right]
    simp only [Nat.cast_add, Nat.cast_succ]
    noncomm_ring

lemma prime_kernel {d : ℕ} (n : ℤ) (hn : 3 ≤ n) (A : E d) (p : ℕ)
    (hp : p.Prime) (x : Lattice d)
    (hx : ((1 + (n : E d) * A) ^ p - 1) x = 0) : ((n : E d) * A) x = 0 := by
  let V : E d := (n : E d) * A
  obtain ⟨B, hB⟩ := expansion V p
  change ((1 + V) ^ p - 1) x = 0 at hx
  rw [hB] at hx
  let Q : E d := (p.choose 2 : E d) * A + B * (n : E d) * A ^ 2
  have hQ : (p.choose 2 : E d) * V + B * V ^ 2 = (n : E d) * Q := by
    simp only [V, Q, (Int.cast_commute (α := E d) n A).mul_pow, pow_two]
    simp only [mul_add, mul_assoc]
    rw [← mul_assoc (p.choose 2 : E d) (n : E d), ← mul_assoc B (n : E d),
      ← (Int.cast_commute n (p.choose 2 : E d)).eq, ← (Int.cast_commute n B).eq,
      mul_assoc, mul_assoc, ← mul_assoc B (n : E d), ← (Int.cast_commute n B).eq]
  have hz : ((p : E d) + (n : E d) * Q) (V x) = 0 := by
    rw [← hQ, ← add_assoc]
    exact hx
  by_cases hpn : (p : ℤ) ∣ n
  · obtain ⟨t, ht⟩ := hpn
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hncast : (n : E d) = (p : E d) * (t : E d) := by
      rw [ht, Int.cast_mul, Int.cast_natCast]
    by_cases hp2 : p = 2
    · have ht1 : 1 < t := by rw [hp2] at ht; omega
      have he : ((p : E d) + (n : E d) * Q) =
          (p : E d) * (1 + (t : E d) * Q) := by rw [hncast, mul_add (p : E d), mul_one, mul_assoc]
      rw [he] at hz
      apply scalar_kernel (a := 1) ht1 (by simp) Q (V x)
      funext i
      have hi : (p : ℤ) * (1 + (t : E d) * Q : E d) (V x) i = 0 := by
        have hi := congrFun hz i
        change (p : E d) ((1 + (t : E d) * Q : E d) (V x)) i = 0 at hi
        rw [← Int.cast_natCast (R := E d) p, cast_apply] at hi
        exact hi
      simpa using (mul_eq_zero.mp hi).resolve_left hp0
    · obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 2) (by decide) (by have := hp.two_le; omega)
      let D : E d := (c : E d) * A + B * (t : E d) * A ^ 2
      have hD : Q = (p : E d) * D := by
        simp only [Q, D, hc, Nat.cast_mul, hncast]
        simp only [mul_add, mul_assoc]
        rw [← mul_assoc B (p : E d), ← (Nat.cast_commute p B).eq, mul_assoc]
      have he : ((p : E d) + (n : E d) * Q) =
          (p : E d) * (1 + (n : E d) * D) := by
        rw [hD, (Nat.cast_commute p (n : E d)).symm.left_comm D]
        simp only [mul_add, mul_one]
      rw [he] at hz
      apply scalar_kernel (a := 1) (by omega : 1 < n) (by simp) D (V x)
      funext i
      have hi : (p : ℤ) * (1 + (n : E d) * D : E d) (V x) i = 0 := by
        have hi := congrFun hz i
        change (p : E d) ((1 + (n : E d) * D : E d) (V x)) i = 0 at hi
        rw [← Int.cast_natCast (R := E d) p, cast_apply] at hi
        exact hi
      simpa using (mul_eq_zero.mp hi).resolve_left hp0
  · have hc (v : ℤ) (hv : n ∣ (p : ℤ) * v) : n ∣ v := by
      have hn' : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
      rw [← hn', Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hv
      rw [← hn', Int.natCast_dvd]
      exact (hp.coprime_iff_not_dvd.mpr (by rwa [Int.natCast_dvd] at hpn)).symm.dvd_of_dvd_mul_left hv
    exact scalar_kernel (a := (p : ℤ)) (by omega : 1 < n) hc Q (V x) (by simpa only [Int.cast_natCast] using hz)

lemma periodic_kernel {d : ℕ} (n : ℤ) (hn : 3 ≤ n) (k : ℕ) :
    ∀ (T A : E d), T = 1 + (n : E d) * A → 0 < k →
    ∀ x : Lattice d, (T ^ k - 1) x = 0 → (T - 1) x = 0 := by
  induction k using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro T A hT _ x hx
    rw [hT] at hx ⊢
    convert prime_kernel n hn A p hp x hx using 2
    noncomm_ring
  | mul a b ia ib =>
    intro T A hT hk x hx
    obtain ⟨B, hB⟩ := expansion ((n : E d) * A) a
    let C : E d := (a : E d) + (a.choose 2 : E d) * ((n : E d) * A) +
      B * ((n : E d) * A) ^ 2
    have hTa : T ^ a = 1 + (n : E d) * (C * A) := by
      have he : T ^ a - 1 = C * ((n : E d) * A) := hT ▸ hB
      rw [← mul_assoc, ← (Int.cast_commute n C).eq, mul_assoc] at he
      exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    have hz := ib (T ^ a) (C * A) hTa (by exact Nat.pos_of_mul_pos_left hk) x
      (by rwa [← pow_mul])
    exact ia T A hT (Nat.pos_of_mul_pos_right hk) x hz

end OMA.P_mo_163448

open OMA.P_mo_163448

theorem OMA.solution : type_of% @OMA.S_mo_163448.main := by
  intro d k m n T hn hk hl hm
  obtain ⟨A, hA⟩ := level_split T n (by omega) hl
  have hT : T = 1 + (n : E d) * A := by rw [← hA]; noncomm_ring
  let D := T ^ k - 1
  let F := T - 1
  have hkern : ∀ x : Lattice d, D x = 0 → F x = 0 := periodic_kernel n hn k T A hT hk
  have hcomm : Commute D F := ((Commute.refl T).pow_left k).sub_right (Commute.one_right _)
    |>.sub_left (Commute.one_left _)
  have hpow : ∀ j : ℕ, ∀ x : Lattice d, (D ^ j) x = 0 → (F ^ j) x = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx
      rw [pow_succ'] at hx
      have hz : (D ^ j) (F x) = 0 := by
        change (D ^ j * F) x = 0
        rw [(hcomm.pow_left j).eq]
        exact hkern _ hx
      rw [pow_succ]
      exact ih _ hz
  apply AddMonoidHom.ext
  intro x
  change (F ^ m) x = 0
  apply hpow m x
  rw [show D ^ m = 0 from hm]
  rfl
