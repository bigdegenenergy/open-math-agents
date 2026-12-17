import OMAStatements.S_mo_322010
import Mathlib

open OMA.S_mo_322010

namespace OMA.P_mo_322010

def T (n : ℕ) (A : Mat2) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  !![(A.a11 : ZMod n), (A.a12 : ZMod n); (A.a21 : ZMod n), (A.a22 : ZMod n)]

lemma eqT {n : ℕ} {A B : Mat2} : MatEqMod n A B ↔ T n A = T n B := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 := (ZMod.intCast_eq_intCast_iff_dvd_sub B.a11 A.a11 n).2 h1
    have e2 := (ZMod.intCast_eq_intCast_iff_dvd_sub B.a12 A.a12 n).2 h2
    have e3 := (ZMod.intCast_eq_intCast_iff_dvd_sub B.a21 A.a21 n).2 h3
    have e4 := (ZMod.intCast_eq_intCast_iff_dvd_sub B.a22 A.a22 n).2 h4
    simp only [T, e1, e2, e3, e4]
  · intro h
    have h11 : T n A 0 0 = T n B 0 0 := by rw [h]
    have h12 : T n A 0 1 = T n B 0 1 := by rw [h]
    have h21 : T n A 1 0 = T n B 1 0 := by rw [h]
    have h22 : T n A 1 1 = T n B 1 1 := by rw [h]
    simp [T] at h11 h12 h21 h22
    exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h11.symm,
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h12.symm,
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h21.symm,
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h22.symm⟩

lemma mulT (n : ℕ) (A B : Mat2) : T n (matMul A B) = T n A * T n B := by
  simp only [T, matMul, Matrix.mul_fin_two]
  push_cast
  rfl

lemma idT (n : ℕ) : T n matId = 1 := by
  rw [Matrix.one_fin_two]
  simp [T, matId]

lemma eqMod_refl (n : ℕ) (A : Mat2) : MatEqMod n A A := eqT.2 rfl

lemma isUnitT {n : ℕ} {A : Mat2} (h : IsUnitMod n (matDet A)) : IsUnit (T n A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u, hu⟩ := h
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hu
  push_cast at h0
  have hd : (T n A).det = ((matDet A : ℤ) : ZMod n) := by
    simp [T, Matrix.det_fin_two_of, matDet]
  rw [hd]
  have e : ((matDet A : ℤ) : ZMod n) * (u : ZMod n) = 1 := by linear_combination h0
  exact ⟨⟨_, _, e, by rw [mul_comm]; exact e⟩, rfl⟩

lemma unitMod_mul {n : ℕ} {d1 d2 : ℤ} (h1 : IsUnitMod n d1) (h2 : IsUnitMod n d2) :
    IsUnitMod n (d1 * d2) := by
  obtain ⟨u1, k1, hk1⟩ := h1
  obtain ⟨u2, k2, hk2⟩ := h2
  exact ⟨u1 * u2, k1 * d2 * u2 + k2, by linear_combination (d2 * u2) * hk1 + hk2⟩

lemma unit_of_primes {n : ℕ} {d : ℤ}
    (H : ∀ q : ℕ, q.Prime → q ∣ n → (q : ℤ) ∣ d → False) : IsUnitMod n d := by
  have hc : Nat.Coprime d.natAbs n :=
    Nat.coprime_of_dvd (fun k hk h1 h2 => H k hk h2 (Int.natCast_dvd.mpr h1))
  have : IsCoprime d (n : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hc
  obtain ⟨u, v, huv⟩ := this
  exact ⟨u, -v, by linear_combination huv⟩

lemma cartan_comm (δ φ a b a' b' : ℤ) :
    matMul (cartanMat δ φ a b) (cartanMat δ φ a' b') =
      matMul (cartanMat δ φ a' b') (cartanMat δ φ a b) := by
  simp only [matMul, cartanMat, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma cartan_mul (δ φ a b a' b' : ℤ) :
    matMul (cartanMat δ φ a b) (cartanMat δ φ a' b') =
      cartanMat δ φ (a * a' - φ * b * b') (a * b' + b * a' + δ * b * b') := by
  simp only [matMul, cartanMat, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma conj_sq (δ : ℤ) : matMul (conjMat δ) (conjMat δ) = matId := by
  simp only [matMul, conjMat, matId, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma conj_formula (δ φ a b : ℤ) :
    matMul (matMul (conjMat δ) (cartanMat δ φ a b)) (conjMat δ) =
      cartanMat δ φ (a + δ * b) (-b) := by
  simp only [matMul, conjMat, cartanMat, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma comm_iff (n : ℕ) (δ φ a b : ℤ) :
    MatEqMod n (matMul (cartanMat δ φ a b) (conjMat δ))
        (matMul (conjMat δ) (cartanMat δ φ a b)) ↔
      ((n : ℤ) ∣ 2 * b ∧ (n : ℤ) ∣ δ * b) := by
  constructor
  · rintro ⟨-, -, h3, h4⟩
    refine ⟨?_, ?_⟩
    · convert h3 using 1; (try simp only [matMul, cartanMat, conjMat]); ring
    · convert h4 using 1; (try simp only [matMul, cartanMat, conjMat]); ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : (matMul (cartanMat δ φ a b) (conjMat δ)).a11 -
          (matMul (conjMat δ) (cartanMat δ φ a b)).a11 = -(δ * b) := by
        simp only [matMul, cartanMat, conjMat]; ring
      rw [e]; exact dvd_neg.mpr h2
    · have e : (matMul (cartanMat δ φ a b) (conjMat δ)).a12 -
          (matMul (conjMat δ) (cartanMat δ φ a b)).a12 = φ * (2 * b) - δ * (δ * b) := by
        simp only [matMul, cartanMat, conjMat]; ring
      rw [e]; exact dvd_sub (h1.mul_left φ) (h2.mul_left δ)
    · convert h1 using 1; (try simp only [matMul, cartanMat, conjMat]); ring
    · convert h2 using 1; (try simp only [matMul, cartanMat, conjMat]); ring

lemma hcc (n : ℕ) (δ : ℤ) : T n (conjMat δ) * T n (conjMat δ) = 1 := by
  rw [← mulT, conj_sq, idT]

lemma hcc' (n : ℕ) (δ : ℤ) (z : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    T n (conjMat δ) * (T n (conjMat δ) * z) = z := by
  rw [← mul_assoc, hcc, one_mul]

lemma Kcomm (n : ℕ) (δ φ a b a' b' : ℤ) :
    T n (cartanMat δ φ a b) * T n (cartanMat δ φ a' b') =
      T n (cartanMat δ φ a' b') * T n (cartanMat δ φ a b) := by
  rw [← mulT, ← mulT, cartan_comm]

lemma conjK (n : ℕ) (δ φ a b : ℤ) :
    T n (conjMat δ) * (T n (cartanMat δ φ a b) * T n (conjMat δ)) =
      T n (cartanMat δ φ (a + δ * b) (-b)) := by
  rw [← mul_assoc, ← mulT, ← mulT, conj_formula]

lemma cart_comm' {n : ℕ} {δ φ : ℤ} {A B : Mat2} (hA : InCartan n δ φ A)
    (hB : InCartan n δ φ B) : T n A * T n B = T n B * T n A := by
  obtain ⟨a, b, hA1, -⟩ := hA
  obtain ⟨a', b', hB1, -⟩ := hB
  rw [eqT.1 hA1, eqT.1 hB1, Kcomm]

lemma part1a (n : ℕ) (δ φ : ℤ) : IsAbelianMod n (InCartan n δ φ) := by
  intro A B hA hB
  rw [eqT, mulT, mulT]
  exact cart_comm' hA hB

lemma outer_mul {n : ℕ} {δ φ : ℤ} {A B D1 D2 : Mat2} (hD1 : InCartan n δ φ D1)
    (hD2 : InCartan n δ φ D2) (hA : MatEqMod n A (matMul D1 (conjMat δ)))
    (hB : MatEqMod n B (matMul D2 (conjMat δ))) : InCartan n δ φ (matMul A B) := by
  obtain ⟨a1, b1, h1, u1⟩ := hD1
  obtain ⟨a2, b2, h2, u2⟩ := hD2
  refine ⟨a1 * (a2 + δ * b2) - φ * b1 * (-b2),
    a1 * (-b2) + b1 * (a2 + δ * b2) + δ * b1 * (-b2), ?_, ?_⟩
  · rw [eqT, mulT, eqT.1 hA, eqT.1 hB, mulT, mulT, eqT.1 h1, eqT.1 h2, ← cartan_mul, mulT,
      ← conjK]
    simp only [mul_assoc]
  · have hdet : matDet (cartanMat δ φ (a1 * (a2 + δ * b2) - φ * b1 * (-b2))
        (a1 * (-b2) + b1 * (a2 + δ * b2) + δ * b1 * (-b2))) =
        matDet (cartanMat δ φ a1 b1) * matDet (cartanMat δ φ a2 b2) := by
      simp only [matDet, cartanMat]; ring
    rw [hdet]
    exact unitMod_mul u1 u2

lemma abel_crit {n : ℕ} {δ φ : ℤ} {G : Mat2 → Prop}
    (hN : ∀ A, G A → InNormalizer n δ φ A)
    (hfix : ∀ A, G A → InCartan n δ φ A → T n A * T n (conjMat δ) = T n (conjMat δ) * T n A)
    (hfix2 : ∀ A B, G A → G B → InCartan n δ φ (matMul A B) →
      T n (matMul A B) * T n (conjMat δ) = T n (conjMat δ) * T n (matMul A B)) :
    IsAbelianMod n G := by
  intro A B hA hB
  rw [eqT, mulT, mulT]
  rcases hN A hA with hAc | ⟨D1, hD1, hAD⟩ <;> rcases hN B hB with hBc | ⟨D2, hD2, hBD⟩
  · exact cart_comm' hAc hBc
  · have fA := hfix A hA hAc
    rw [eqT.1 hBD, mulT]
    calc T n A * (T n D2 * T n (conjMat δ)) = (T n A * T n D2) * T n (conjMat δ) := by simp only [mul_assoc]
      _ = (T n D2 * T n A) * T n (conjMat δ) := by rw [cart_comm' hAc hD2]
      _ = T n D2 * (T n A * T n (conjMat δ)) := by simp only [mul_assoc]
      _ = T n D2 * (T n (conjMat δ) * T n A) := by rw [fA]
      _ = T n D2 * T n (conjMat δ) * T n A := by simp only [mul_assoc]
  · have fB := hfix B hB hBc
    rw [eqT.1 hAD, mulT]
    calc T n D1 * T n (conjMat δ) * T n B = T n D1 * (T n (conjMat δ) * T n B) := by simp only [mul_assoc]
      _ = T n D1 * (T n B * T n (conjMat δ)) := by rw [fB]
      _ = (T n D1 * T n B) * T n (conjMat δ) := by simp only [mul_assoc]
      _ = (T n B * T n D1) * T n (conjMat δ) := by rw [cart_comm' hD1 hBc]
      _ = T n B * (T n D1 * T n (conjMat δ)) := by simp only [mul_assoc]
  · have hZ := outer_mul hD1 hD2 hAD hBD
    have hf := hfix2 A B hA hB hZ
    rw [mulT, eqT.1 hAD, eqT.1 hBD, mulT, mulT] at hf
    rw [eqT.1 hAD, eqT.1 hBD, mulT, mulT]
    obtain ⟨a1, b1, h1, -⟩ := hD1
    obtain ⟨a2, b2, h2, -⟩ := hD2
    rw [eqT.1 h1, eqT.1 h2] at hf ⊢
    have h3 := congrArg (· * T n (conjMat δ)) hf
    simp only [mul_assoc, hcc, hcc', mul_one] at h3
    simp only [mul_assoc]
    rw [h3]
    calc T n (conjMat δ) * (T n (cartanMat δ φ a1 b1) * (T n (conjMat δ) *
          T n (cartanMat δ φ a2 b2)))
        = (T n (conjMat δ) * (T n (cartanMat δ φ a1 b1) * T n (conjMat δ))) *
            T n (cartanMat δ φ a2 b2) := by simp only [mul_assoc]
      _ = T n (cartanMat δ φ (a1 + δ * b1) (-b1)) * T n (cartanMat δ φ a2 b2) := by rw [conjK]
      _ = T n (cartanMat δ φ a2 b2) * T n (cartanMat δ φ (a1 + δ * b1) (-b1)) := by rw [Kcomm]
      _ = T n (cartanMat δ φ a2 b2) * (T n (conjMat δ) * (T n (cartanMat δ φ a1 b1) *
            T n (conjMat δ))) := by rw [conjK]

lemma fix_of_cond {n : ℕ} {δ φ : ℤ} {A : Mat2} {a b : ℤ}
    (hA : MatEqMod n A (cartanMat δ φ a b)) (h : (n : ℤ) ∣ 2 * b ∧ (n : ℤ) ∣ δ * b) :
    T n A * T n (conjMat δ) = T n (conjMat δ) * T n A := by
  have := eqT.1 ((comm_iff n δ φ a b).2 h)
  rw [mulT, mulT] at this
  rw [eqT.1 hA, this]

lemma part2 (n : ℕ) (δ φ : ℤ) (G : Mat2 → Prop) (hG : IsSubgroupOfNormalizer n δ φ G)
    (hout : ∃ C : Mat2, InCartan n δ φ C ∧ G (matMul C (conjMat δ))) :
    (IsAbelianMod n G ↔
        ∀ a b : Int, G (cartanMat δ φ a b) → ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ δ * b)) := by
  obtain ⟨hcl, hN, -, hmul, -⟩ := hG
  obtain ⟨C0, hC0, hG0⟩ := hout
  constructor
  · intro hab a b hK
    apply (comm_iff n δ φ a b).1
    have h := eqT.1 (hab _ _ hK hG0)
    simp only [mulT] at h
    have hu : IsUnit (T n C0) := by
      obtain ⟨a', b', h', u'⟩ := hC0
      rw [eqT.1 h']; exact isUnitT u'
    have hKC : T n (cartanMat δ φ a b) * T n C0 = T n C0 * T n (cartanMat δ φ a b) := by
      obtain ⟨a', b', h', -⟩ := hC0
      rw [eqT.1 h', Kcomm]
    rw [eqT, mulT, mulT]
    apply hu.mul_left_cancel
    calc T n C0 * (T n (cartanMat δ φ a b) * T n (conjMat δ))
        = (T n (cartanMat δ φ a b) * T n C0) * T n (conjMat δ) := by
          rw [hKC]; simp only [mul_assoc]
      _ = T n (cartanMat δ φ a b) * (T n C0 * T n (conjMat δ)) := by simp only [mul_assoc]
      _ = T n C0 * T n (conjMat δ) * T n (cartanMat δ φ a b) := h
      _ = T n C0 * (T n (conjMat δ) * T n (cartanMat δ φ a b)) := by simp only [mul_assoc]
  · intro hc
    have hfix : ∀ A, G A → InCartan n δ φ A →
        T n A * T n (conjMat δ) = T n (conjMat δ) * T n A := by
      rintro A hA ⟨a, b, hAK, -⟩
      exact fix_of_cond hAK (hc a b (hcl A _ hAK hA))
    exact abel_crit hN hfix (fun A B hA hB hZ => hfix _ (hmul A B hA hB) hZ)

lemma part3 (n : ℕ) (δ φ : ℤ) (hn : 1 ≤ n) (hδ : δ = 0 ∨ δ = 1) :
    (IsAbelianMod n (InNormalizer n δ φ) ↔
      (n = 1 ∨ (n = 2 ∧ (δ = 0 ∨ (2 : Int) ∣ φ)))) := by
  constructor
  · intro habel
    have hcN : InNormalizer n δ φ (conjMat δ) := by
      refine Or.inr ⟨matId, ⟨1, 0, ?_, ⟨1, ?_⟩⟩, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matId, cartanMat]
      · simp [matDet, cartanMat]
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matMul, matId, conjMat]
    have W : ∀ a b, IsUnitMod n (matDet (cartanMat δ φ a b)) →
        ((n : ℤ) ∣ 2 * b ∧ (n : ℤ) ∣ δ * b) := by
      intro a b hu
      exact (comm_iff n δ φ a b).1 (habel _ _ (Or.inl ⟨a, b, eqMod_refl _ _, hu⟩) hcN)
    have hle : ∀ m : ℕ, (n : ℤ) ∣ (m : ℤ) → m ≠ 0 → n ≤ m := fun m h hm =>
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Int.natCast_dvd_natCast.mp h)
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · left; rfl
      · right
        refine ⟨rfl, ?_⟩
        rcases hδ with rfl | rfl
        · left; rfl
        · right
          by_contra hφ
          have hu : IsUnitMod 2 (matDet (cartanMat 1 φ 0 1)) := by
            refine ⟨1, ?_⟩
            have e : matDet (cartanMat 1 φ 0 1) * 1 - 1 = φ - 1 := by
              simp only [matDet, cartanMat]; ring
            rw [e]; push_cast; omega
          have := (W 0 1 hu).2
          push_cast at this
          try omega
    · exfalso
      by_cases hodd : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 2
      · obtain ⟨p, hp, ⟨m, rfl⟩, hp2⟩ := hodd
        have hm0 : m ≠ 0 := by rintro rfl; simp at hn3
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp2' : ¬ (p : ℤ) ∣ 2 := by
          intro h
          have h' : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) h'
          have := hp.two_le
          omega
        have hg : ∀ t : ℤ, matDet (cartanMat δ φ (1 + (m : ℤ) * t) m) - 1 =
            (m : ℤ) * (2 * t + δ + m * t * t + δ * m * t + φ * m) := by
          intro t; simp only [matDet, cartanMat]; ring
        have ht : ∃ t : ℤ, (p : ℤ) ∣ m ∨ ¬ (p : ℤ) ∣ matDet (cartanMat δ φ (1 + (m : ℤ) * t) m) := by
          by_cases hpm : (p : ℤ) ∣ m
          · exact ⟨0, Or.inl hpm⟩
          · by_contra hall
            push_neg at hall
            have h0 := (hall 0).2
            have h1 := (hall 1).2
            have h2 := (hall 2).2
            have hsum : (p : ℤ) ∣ 2 * ((m : ℤ) * m) := by
              have := dvd_add (dvd_sub h2 (h1.mul_left 2)) h0
              have e : matDet (cartanMat δ φ (1 + (m : ℤ) * 2) m) -
                  2 * matDet (cartanMat δ φ (1 + (m : ℤ) * 1) m) +
                  matDet (cartanMat δ φ (1 + (m : ℤ) * 0) m) = 2 * ((m : ℤ) * m) := by
                simp only [matDet, cartanMat]; ring
              rw [← e]; exact this
            rcases hpZ.dvd_or_dvd hsum with h | h
            · exact hp2' h
            · rcases hpZ.dvd_or_dvd h with h | h <;> exact hpm h
        obtain ⟨t, ht⟩ := ht
        have hqm : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m →
            (q : ℤ) ∣ matDet (cartanMat δ φ (1 + (m : ℤ) * t) m) → False := by
          intro q hq hm hqg
          have h1 : (q : ℤ) ∣ matDet (cartanMat δ φ (1 + (m : ℤ) * t) m) - 1 := by
            rw [hg]; exact hm.mul_right _
          have h2 : (q : ℤ) ∣ 1 := by have := dvd_sub hqg h1; simpa using this
          have h3 : q ∣ 1 := by exact_mod_cast h2
          exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
        have hu : IsUnitMod (p * m) (matDet (cartanMat δ φ (1 + (m : ℤ) * t) m)) := by
          apply unit_of_primes
          intro q hq hqd hqg
          rcases (Nat.Prime.dvd_mul hq).1 hqd with hqp | hqm'
          · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp
            subst this
            rcases ht with h | h
            · exact hqm q hq h hqg
            · exact h hqg
          · exact hqm q hq (Int.natCast_dvd_natCast.mpr hqm') hqg
        have := (W _ _ hu).1
        push_cast at this
        have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
        exact hp2' ((mul_dvd_mul_iff_right hmz).1 this)
      · push_neg at hodd
        have hunit : ∀ d : ℤ, ¬ (2 : ℤ) ∣ d → IsUnitMod n d := by
          intro d hd
          apply unit_of_primes
          intro q hq hqn hqd
          have := hodd q hq hqn
          subst this
          exact hd (by exact_mod_cast hqd)
        rcases hδ with rfl | rfl
        · obtain ⟨r, hr⟩ := Int.even_mul_succ_self φ
          have e : matDet (cartanMat 0 φ (φ + 1) 1) = 2 * (r + φ) + 1 := by
            simp only [matDet, cartanMat]; linear_combination hr
          have := (W (φ + 1) 1 (hunit _ (by rw [e]; omega))).1
          have := hle 2 (by simpa using this) (by norm_num)
          omega
        · have e : matDet (cartanMat 1 φ 1 2) = 2 * (2 * φ + 1) + 1 := by
            simp only [matDet, cartanMat]; ring
          have := (W 1 2 (hunit _ (by rw [e]; omega))).2
          have := hle 2 (by simpa using this) (by norm_num)
          omega
  · intro h
    have hfixall : ∀ A, InCartan n δ φ A →
        T n A * T n (conjMat δ) = T n (conjMat δ) * T n A := by
      rintro A ⟨a, b, hAK, hu⟩
      apply fix_of_cond hAK
      rcases h with rfl | ⟨rfl, h2⟩
      · simp
      · refine ⟨by push_cast; exact dvd_mul_right _ _, ?_⟩
        rcases hδ with rfl | rfl
        · simp
        · rcases h2 with h2 | hφ
          · norm_num at h2
          · by_contra hb
            push_cast at hb
            obtain ⟨j, hj⟩ := hφ
            have hb' : b = 2 * (b / 2) + 1 := by omega
            obtain ⟨r, hr⟩ := Int.even_mul_succ_self a
            obtain ⟨u, k, hk⟩ := hu
            have key : matDet (cartanMat 1 φ a b) = 2 * (r + (b / 2) * a + j * b * b) := by
              simp only [matDet, cartanMat]; linear_combination (b * b) * hj + a * hb' + hr
            rw [key] at hk
            push_cast at hk
            have h3 : (2 : ℤ) * ((r + (b / 2) * a + j * b * b) * u - k) = 1 := by
              linear_combination hk
            generalize (r + (b / 2) * a + j * b * b) * u - k = X at h3
            omega
    exact abel_crit (G := InNormalizer n δ φ) (fun A h => h) (fun A _ hA => hfixall A hA)
      (fun A B _ _ hZ => hfixall _ hZ)

lemma part4 :
    (IsAbelianMod 2 (InNormalizer 2 0 1) ∧
     IsAbelianMod 2 (InNormalizer 2 1 2) ∧
     ¬ IsAbelianMod 2 (InNormalizer 2 1 1)) := by
  refine ⟨(part3 2 0 1 (by norm_num) (Or.inl rfl)).2 (Or.inr ⟨rfl, Or.inl rfl⟩),
    (part3 2 1 2 (by norm_num) (Or.inr rfl)).2 (Or.inr ⟨rfl, Or.inr (by norm_num)⟩), ?_⟩
  intro h
  rcases (part3 2 1 1 (by norm_num) (Or.inr rfl)).1 h with h | ⟨-, h | h⟩
  · omega
  · norm_num at h
  · norm_num at h

end OMA.P_mo_322010

theorem OMA.solution : type_of% @OMA.S_mo_322010.main := by
  refine ⟨?_, OMA.P_mo_322010.part2, OMA.P_mo_322010.part3, OMA.P_mo_322010.part4⟩
  intro n δ φ
  refine ⟨OMA.P_mo_322010.part1a n δ φ, ?_, ?_, OMA.P_mo_322010.comm_iff n δ φ⟩
  · rw [OMA.P_mo_322010.conj_sq]; exact OMA.P_mo_322010.eqMod_refl _ _
  · intro a b; rw [OMA.P_mo_322010.conj_formula]; exact OMA.P_mo_322010.eqMod_refl _ _
