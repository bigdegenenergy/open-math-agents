import OMAStatements.S_mo_479841
import Mathlib

open OMA.S_mo_479841

namespace OMA.P_mo_479841

theorem add_zero' {K : Type} (R : FrobRing K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem mul_one' {K : Type} (R : FrobRing K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem right_distrib' {K : Type} (R : FrobRing K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel' {K : Type} (R : FrobRing K) {a b c : K} (h : R.add a b = R.add a c) :
    b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2

theorem zero_mul' {K : Type} (R : FrobRing K) (a : K) : R.mul R.zero a = R.zero := by
  apply add_left_cancel' R (a := R.mul R.zero a)
  rw [← right_distrib', R.zero_add, add_zero']

theorem mul_zero' {K : Type} (R : FrobRing K) (a : K) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm]; exact zero_mul' R a

def toCR {K : Type} (R : FrobRing K) : CommRing K where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  add_comm := R.add_comm
  neg_add_cancel := R.neg_add_cancel
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := mul_one' R
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  zero_mul := zero_mul' R
  mul_zero := mul_zero' R
  mul_comm := R.mul_comm
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)
  npow := @npowRec K ⟨R.one⟩ ⟨R.mul⟩

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    have h := sumFin_eq (fun i : Fin n => f i.castSucc)
    rw [Fin.sum_univ_castSucc, ← h]
    rfl

theorem key (q : ℕ) (F g1 gSt : Fin (q + 1) → ℤ) (hc : ∀ i j, g1 i = g1 j)
    (hs : ∑ i, gSt i = 0) (h : ∀ i, F i = g1 i + gSt i) (i : Fin (q + 1)) :
    ((q + 1 : ℕ) : ℤ) * g1 i = ∑ j, F j := by
  have e1 : ∑ j, F j = ∑ j, g1 j + ∑ j, gSt j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => h j)
  have e2 : ∑ j, g1 j = ∑ _j : Fin (q + 1), g1 i := Finset.sum_congr rfl (fun j _ => hc j i)
  rw [e1, hs, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem lef_eq {N D r : ℕ} (irred : Fin r → Fin N → ℤ) (mult : Fin (D + 1) → Fin r → ℕ)
    (g : Fin N) :
    lefschetzChar irred mult g =
      ∑ ρ, (∑ i : Fin (D + 1), altSign i.val * (mult i ρ : ℤ)) * irred ρ g := by
  simp only [lefschetzChar, degChar, sumFin_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem inner_comb {N r : ℕ} (G : FinGroup N) (irred : Fin r → Fin N → ℤ)
    (hO : IsOrthonormal G irred) (c : Fin r → ℤ) (ρ : Fin r) :
    innerZ G (fun g => ∑ ρ', c ρ' * irred ρ' g) (irred ρ) = N * c ρ := by
  have hO' : ∀ a b, ∑ g, irred a g * irred b (G.inv g) = if a = b then (N : ℤ) else 0 := by
    intro a b; rw [← sumFin_eq]; exact hO a b
  simp only [innerZ, sumFin_eq]
  calc ∑ g, (∑ ρ', c ρ' * irred ρ' g) * irred ρ (G.inv g)
      = ∑ ρ', c ρ' * ∑ g, irred ρ' g * irred ρ (G.inv g) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    _ = ∑ ρ', c ρ' * (if ρ' = ρ then (N : ℤ) else 0) := by
        exact Finset.sum_congr rfl (fun ρ' _ => by rw [hO'])
    _ = N * c ρ := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring

theorem inner_right {N r : ℕ} (G : FinGroup N) (χ : Fin N → ℤ) (c : Fin r → ℤ)
    (irred : Fin r → Fin N → ℤ) :
    innerZ G χ (fun g => ∑ ρ, c ρ * irred ρ g) = ∑ ρ, c ρ * innerZ G χ (irred ρ) := by
  simp only [innerZ, sumFin_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem sq_sum_one {r : ℕ} (s : Fin r → ℕ) :
    (∑ ρ, (s ρ : ℤ) * (s ρ : ℤ) = 1) ↔ ∃ ρ, s ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → s ρ' = 0 := by
  constructor
  · intro h
    by_cases hz : ∀ ρ, s ρ = 0
    · simp [hz] at h
    push_neg at hz
    obtain ⟨ρ, hρ⟩ := hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ρ)] at h
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.erase ρ, (s x : ℤ) * (s x : ℤ) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have ha : (1 : ℤ) ≤ s ρ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hρ
    have hle : (s ρ : ℤ) ≤ 1 := by nlinarith
    have hs1 : s ρ = 1 := by omega
    refine ⟨ρ, hs1, fun ρ' hne => ?_⟩
    have hzero : ∑ x ∈ Finset.univ.erase ρ, (s x : ℤ) * (s x : ℤ) = 0 := by
      rw [hs1] at h; push_cast at h; linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at hzero
    have := hzero ρ' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
    have h0 : (s ρ' : ℤ) = 0 := mul_self_eq_zero.1 this
    exact_mod_cast h0
  · rintro ⟨ρ, h1, h0⟩
    rw [Finset.sum_eq_single ρ (fun b _ hb => by simp [h0 b hb]) (by simp)]
    simp [h1]

instance decEqSL2 : DecidableEq (SL2Mat F4) := fun x y =>
  match x, y with
  | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ =>
    if h : a = a' ∧ b = b' ∧ c = c' ∧ d = d' then
      isTrue (by obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl, rfl⟩)

instance fintypeF4 : Fintype F4 :=
  ⟨{F4.z0, F4.z1, F4.w, F4.w2}, fun x => by cases x <;> simp⟩

def drPts : Fin 6 → F4 × F4
  | ⟨0, _⟩ => (.z1, .w)
  | ⟨1, _⟩ => (.z1, .w2)
  | ⟨2, _⟩ => (.w, .z1)
  | ⟨3, _⟩ => (.w, .w2)
  | ⟨4, _⟩ => (.w2, .z1)
  | ⟨5, _⟩ => (.w2, .w)

end OMA.P_mo_479841

open OMA.P_mo_479841 in
theorem OMA.solution : type_of% @OMA.S_mo_479841.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R
    letI := toCR R
    have hadd : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have hmul : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have hneg : ∀ a : K, R.neg a = -a := fun _ => rfl
    have hzero : R.zero = 0 := rfl
    have hone : R.one = 1 := rfl
    have Fadd : ∀ a b : K, R.F (a + b) = R.F a + R.F b := R.F_add
    have Fmul : ∀ a b : K, R.F (a * b) = R.F a * R.F b := R.F_mul
    have F0 : R.F 0 = 0 := R.F_zero
    have F1 : R.F 1 = 1 := R.F_one
    have Fneg : ∀ a : K, R.F (-a) = -R.F a := by
      intro a
      have h := Fadd (-a) a
      rw [neg_add_cancel, F0] at h
      linear_combination -h
    simp only [IsSL2Fixed, sl2MatOne, sl2MatMul, sl2MatInv, frobSub, dlDet, sl2Act,
      IsCoxeterTorus, OnDrinfeldCurve, torusAct, hadd, hmul, hneg, hzero, hone]
    refine ⟨⟨F1, F0, F0, F1, by ring⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro g h hg hh
      obtain ⟨ga, gb, gc, gd, gdet⟩ := hg
      obtain ⟨ha, hb, hc, hd, hdet⟩ := hh
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Fadd, Fmul, ga, gb, gc, gd, ha, hb, hc, hd]
      · simp only [Fadd, Fmul, ga, gb, gc, gd, ha, hb, hc, hd]
      · simp only [Fadd, Fmul, ga, gb, gc, gd, ha, hb, hc, hd]
      · simp only [Fadd, Fmul, ga, gb, gc, gd, ha, hb, hc, hd]
      · linear_combination (h.a * h.d - h.b * h.c) * gdet + hdet
    · intro g hg
      obtain ⟨ha, hb, hc, hd, hdet⟩ := hg
      exact ⟨hd, by rw [Fneg, hb], by rw [Fneg, hc], ha, by linear_combination hdet⟩
    · intro g p hg
      obtain ⟨ha, hb, hc, hd, hdet⟩ := hg
      simp only [Fadd, Fmul, ha, hb, hc, hd]
      linear_combination (R.F p.1 * p.2 - p.1 * R.F p.2) * hdet
    · rw [F1]; ring
    · intro t1 t2 h1 h2
      rw [Fmul]
      linear_combination (t2 * R.F t2) * h1 + h2
    · intro t p ht hp
      simp only [Fmul]
      linear_combination (R.F p.1 * p.2 - p.1 * R.F p.2) * ht + hp
    · intro g t p
      simp only [Prod.mk.injEq]
      constructor <;> ring
    · intro p q hp hq
      constructor
      · intro h
        obtain ⟨t, ht⟩ : ∃ t, t = R.F p.1 * q.2 - R.F p.2 * q.1 := ⟨_, rfl⟩
        have e1 : t * p.1 = q.1 := by
          rw [ht]; linear_combination (R.F p.1) * h + q.1 * hp
        have e2 : t * p.2 = q.2 := by
          rw [ht]; linear_combination (R.F p.2) * h + q.2 * hp
        have htor : t * R.F t = 1 := by
          have hq' := hq
          rw [← e1, ← e2, Fmul, Fmul] at hq'
          linear_combination hq' - (t * R.F t) * hp
        refine ⟨t, htor, Prod.ext e1 e2, fun t' ht' => ?_⟩
        have h1 : t' * p.1 = q.1 := congrArg Prod.fst ht'
        have h2 : t' * p.2 = q.2 := congrArg Prod.snd ht'
        linear_combination (R.F p.1) * (h2 - e2) - (R.F p.2) * (h1 - e1) - (t' - t) * hp
      · rintro ⟨t, -, htq, -⟩
        subst htq
        show p.1 * (t * p.2) = p.2 * (t * p.1)
        ring
  · intro q σ hσ
    have hb : Function.Bijective σ := ⟨fun a b h => hσ.1 a b h, hσ.2⟩
    have hq : ((q + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    simp only [IsSteinberg, sumFin_eq]
    refine ⟨fun f hf i j => hf _ _, fun f hf => by rw [hb.sum_comp f]; exact hf, ?_, ?_⟩
    · intro f hc hs i
      have h := key q f f (fun _ => 0) hc (by simp) (fun j => by simp) i
      rw [hs] at h
      exact (mul_eq_zero.1 h).resolve_left hq
    · intro f
      refine ⟨fun _ => ∑ j, f j, fun i => ((q + 1 : ℕ) : ℤ) * f i - ∑ j, f j,
        fun _ _ => rfl, ?_, fun i => by ring, ?_, ?_⟩
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      · intro g1 gSt hc hs h
        have hk : ∀ i, g1 i = ∑ j, f j := fun i => by
          have := key q _ g1 gSt hc hs h i
          rw [← Finset.mul_sum] at this
          exact mul_left_cancel₀ hq this
        refine ⟨fun i => hk i, fun i => ?_⟩
        have := h i
        rw [hk i] at this
        show gSt i = ((q + 1 : ℕ) : ℤ) * f i - ∑ j, f j
        linarith
      · intro h1 hSt hc hs h
        have hk : ∀ i, h1 i = ∑ j, f j := fun i => by
          have := key q _ h1 hSt hc hs h i
          rw [← Finset.mul_sum, hb.sum_comp f] at this
          exact mul_left_cancel₀ hq this
        refine ⟨fun i => hk i, fun i => ?_⟩
        have := h i
        rw [hk i] at this
        show hSt i = ((q + 1 : ℕ) : ℤ) * f (σ i) - ∑ j, f j
        linarith
  · intro N D r G irred hN0 hO
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast hN0.ne'
    have hI : ∀ (mult : Fin (D + 1) → Fin r → ℕ) ρ,
        innerZ G (lefschetzChar irred mult) (irred ρ) =
          N * ∑ i, altSign i.val * (mult i ρ : ℤ) := by
      intro mult ρ
      rw [show lefschetzChar irred mult = fun g =>
          ∑ ρ', (∑ i : Fin (D + 1), altSign i.val * (mult i ρ' : ℤ)) * irred ρ' g from
          funext (lef_eq irred mult)]
      exact inner_comb G irred hO _ ρ
    have hsgn : ∀ k, altSign k * altSign k = 1 := by
      intro k; unfold altSign; split_ifs <;> norm_num
    have hsne : ∀ k, altSign k ≠ 0 := by
      intro k; unfold altSign; split_ifs <;> norm_num
    simp only [sumFin_eq]
    refine ⟨fun mult ρ => hI mult ρ, ?_, ?_, ?_⟩
    · intro mult hd
      refine ⟨fun ρ i hi => ?_, fun ρ hz => ?_⟩
      · have hs : ∑ j, altSign j.val * (mult j ρ : ℤ) = altSign i.val * (mult i ρ : ℤ) := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            have : mult j ρ = 0 := by
              by_contra hne
              exact hj (hd ρ j i (Nat.pos_of_ne_zero hne) hi)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ i) h
        have e : innerZ G (lefschetzChar irred mult) (irred ρ) =
            altSign i.val * N * (mult i ρ : ℤ) := by
          rw [hI, hs]; ring
        refine ⟨e, ?_⟩
        rw [e]
        exact mul_ne_zero (mul_ne_zero (hsne _) hN) (by exact_mod_cast hi.ne')
      · rw [hI]; simp [hz]
    · intro mult d hconc
      have hs : ∀ ρ, ∑ j, altSign j.val * (mult j ρ : ℤ) = altSign d.val * (mult d ρ : ℤ) := by
        intro ρ
        apply Finset.sum_eq_single d
        · intro j _ hj; simp [hconc j hj ρ]
        · intro h; exact absurd (Finset.mem_univ d) h
      have hρ : ∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
          N * (mult d ρ : ℤ) := by
        intro ρ; rw [hI, hs]; linear_combination (N * (mult d ρ : ℤ)) * hsgn d.val
      have hLfun : lefschetzChar irred mult = fun g =>
          ∑ ρ', (∑ i : Fin (D + 1), altSign i.val * (mult i ρ' : ℤ)) * irred ρ' g :=
        funext (lef_eq irred mult)
      have hLL : innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
          N * ∑ ρ, (mult d ρ : ℤ) * (mult d ρ : ℤ) := by
        rw [(congrArg (innerZ G (lefschetzChar irred mult)) hLfun).trans
          (inner_right G _ _ irred), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [hI, hs]
        linear_combination (N * (mult d ρ : ℤ) * (mult d ρ : ℤ)) * hsgn d.val
      refine ⟨hρ, hLL, ?_⟩
      rw [hLL, ← sq_sum_one (mult d)]
      constructor
      · intro h; exact mul_left_cancel₀ hN (h.trans (mul_one _).symm)
      · intro h; rw [h, mul_one]
    · intro hD hr
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      refine ⟨fun _ _ => 0, fun i _ => if i.val < 2 then 1 else 0, ?_, ?_⟩
      · intro h
        have := congrFun (congrFun h 0) ⟨0, hr⟩
        simp at this
      · have hc2 : ∑ i : Fin (D' + 1 + 1),
            altSign i.val * ((if i.val < 2 then 1 else 0 : ℕ) : ℤ) = 0 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
          · simp [altSign, Fin.val_succ]
          · intro i _
            rw [if_neg (by simp only [Fin.val_succ]; omega)]
            simp
        intro g
        rw [lef_eq, lef_eq]
        simp only [hc2]
        simp
  · refine ⟨?_, ?_, ?_, ⟨drPts, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSL2Fixed; decide +kernel
    · intro g
      cases g with
      | mk a b c d =>
        revert a b c d
        unfold IsSL2Fixed
        decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold OnDrinfeldCurve; decide +kernel
    · unfold OnDrinfeldCurve; decide +kernel
    · unfold IsCoxeterTorus; decide +kernel
    · unfold IsOrthonormal; decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
