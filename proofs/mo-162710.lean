import OMAStatements.S_mo_162710
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

open OMA.S_mo_162710

namespace OMA.P_mo_162710

lemma pow_mod_n {R : Type*} [Monoid R] {ζ : R} {n : ℕ} (h : ζ ^ n = 1) (m : ℕ) :
    ζ ^ m = ζ ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, h, one_pow, one_mul]

lemma toPrim {K : Type} [Field K] {n : ℕ} {ζ : K} (hn : 1 ≤ n) (h : IsPrimitiveNthRoot n ζ) :
    IsPrimitiveRoot ζ n := by
  refine ⟨h.1, fun l hl => ?_⟩
  rw [pow_mod_n h.1] at hl
  by_contra hd
  have : 0 < l % n := Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
  exact h.2 _ this (Nat.mod_lt _ (by omega)) hl

lemma mat_eq {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (μ : Fin n → ℕ) :
    weylCoxeterMat n ζ μ = Matrix.vandermonde (fun i => ζ ^ μ i) := by
  ext i j
  simp only [weylCoxeterMat, Matrix.vandermonde, Matrix.of_apply]
  rw [← pow_mul, mul_comm]

lemma inj_of {K : Type} [Field K] {n : ℕ} {ζ : K} (hp : IsPrimitiveRoot ζ n) (μ : Fin n → ℕ)
    (hμ : Function.Injective (fun i => μ i % n)) : Function.Injective (fun i => ζ ^ μ i) := by
  intro a b hab
  simp only at hab
  rw [pow_mod_n hp.pow_eq_one (μ a), pow_mod_n hp.pow_eq_one (μ b)] at hab
  exact hμ (hp.pow_inj (Nat.mod_lt _ (Fin.pos a)) (Nat.mod_lt _ (Fin.pos a)) hab)

lemma rho_inj (n : ℕ) : Function.Injective (fun i => rhoWeight n i % n) := by
  intro a b h
  simp only [rhoWeight] at h
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

lemma denom_ne {K : Type} [Field K] {n : ℕ} {ζ : K} (hn : 1 ≤ n) (h : IsPrimitiveNthRoot n ζ) :
    weylCoxeterDenom n ζ ≠ 0 := by
  unfold weylCoxeterDenom
  rw [mat_eq]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (inj_of (toPrim hn h) _ (rho_inj n))

lemma p1a : ∀ (n : ℕ) (K : Type) [Field K] (ζ : K),
      1 ≤ n → IsPrimitiveNthRoot n ζ → weylCoxeterDenom n ζ ≠ 0 := by
  intro n K _ ζ hn h
  exact denom_ne hn h

lemma char_zero_case {K : Type} [Field K] {n : ℕ} {ζ : K} (h1 : ζ ^ n = 1) (μ : Fin n → ℕ)
    (hni : ¬ Function.Injective (fun i => μ i % n)) : weylCoxeterChar n ζ μ = 0 := by
  have hv : ¬ Function.Injective (fun i => ζ ^ μ i) := by
    intro hv; apply hni; intro a b hab; simp only at hab
    apply hv; simp only; rw [pow_mod_n h1 (μ a), pow_mod_n h1 (μ b), hab]
  unfold weylCoxeterChar; rw [mat_eq]
  have : (Matrix.vandermonde fun i => ζ ^ μ i).det = 0 := by
    by_contra hd; exact hv (Matrix.det_vandermonde_ne_zero_iff.mp hd)
  rw [this, zero_div]

lemma char_inj_case {K : Type} [Field K] {n : ℕ} {ζ : K} (hn : 1 ≤ n)
    (h : IsPrimitiveNthRoot n ζ) (μ : Fin n → ℕ)
    (hi : Function.Injective (fun i => μ i % n)) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
      weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K) := by
  let τ : Fin n → Fin n := fun i => ⟨μ i % n, Nat.mod_lt _ (Fin.pos i)⟩
  have hτ : Function.Injective τ := by
    intro a b hab; apply hi; simpa [τ] using congrArg Fin.val hab
  have hb : Function.Bijective (fun i => Fin.rev (τ i)) :=
    Finite.injective_iff_bijective.mp (Fin.rev_injective.comp hτ)
  let π := Equiv.ofBijective _ hb
  have hπ : ∀ i : Fin n, rhoWeight n (π i) = μ i % n := by
    intro i
    simp only [rhoWeight, π, Equiv.ofBijective_apply, Fin.val_rev, τ]
    have := Nat.mod_lt (μ i) (Fin.pos i)
    omega
  refine ⟨π, hπ, ?_⟩
  have hM : weylCoxeterMat n ζ μ = (weylCoxeterMat n ζ (rhoWeight n)).submatrix π id := by
    ext i j
    simp only [weylCoxeterMat, Matrix.submatrix_apply, id, hπ]
    have hj : (ζ ^ j.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow]
    rw [pow_mul, pow_mul, ← pow_mod_n hj]
  unfold weylCoxeterChar
  have hD := denom_ne hn h
  rw [hM, Matrix.det_permute, mul_div_assoc]
  unfold weylCoxeterDenom at hD ⊢
  rw [div_self hD, mul_one]

lemma p1b : ∀ (n : ℕ) (K : Type) [Field K] (ζ : K) (μ : Fin n → ℕ),
      1 ≤ n → IsPrimitiveNthRoot n ζ →
      (¬ Function.Injective (fun i => μ i % n) → weylCoxeterChar n ζ μ = 0) ∧
      (Function.Injective (fun i => μ i % n) →
        ∃ π : Equiv.Perm (Fin n),
          (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
          weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K)) ∧
      (weylCoxeterChar n ζ μ = 0 ∨ weylCoxeterChar n ζ μ = 1 ∨ weylCoxeterChar n ζ μ = -1) := by
  intro n K _ ζ μ hn h
  refine ⟨char_zero_case h.1 μ, char_inj_case hn h μ, ?_⟩
  by_cases hi : Function.Injective (fun i => μ i % n)
  · obtain ⟨π, _, hc⟩ := char_inj_case hn h μ hi
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · right; left; rw [hc, hs]; simp
    · right; right; rw [hc, hs]; simp
  · left; exact char_zero_case h.1 μ hi

lemma p1c : ∀ (n : ℕ) (R : Type) [CommRing R] (ζ : R) (k : Fin n),
      1 ≤ n → ζ ^ n = 1 →
      (coxeterShiftMat R n).mulVec (fourierVec n ζ k) = (ζ ^ k.val) • (fourierVec n ζ k) := by
  intro n R _ ζ k hn h1
  funext i
  simp only [Matrix.mulVec, dotProduct, coxeterShiftMat, fourierVec, Pi.smul_apply, smul_eq_mul,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩]
  · rw [if_pos rfl]
    have hk : (ζ ^ k.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]
    show ζ ^ ((i.val + 1) % n * k.val) = ζ ^ k.val * ζ ^ (i.val * k.val)
    rw [pow_mul', pow_mul' ζ i.val k.val, ← pow_succ', ← pow_mod_n hk]
  · intro b _ hb
    rw [if_neg]
    intro hc; apply hb; ext; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma p2a : ∀ (F : Type) [Field F] (a : F), a ≠ 0 →
      ∃ g g_inv : Matrix (Fin 2) (Fin 2) F,
        g * g_inv = 1 ∧ g_inv * g = 1 ∧ g * unip2 (1 : F) * g_inv = unip2 a := by
  intro F _ a ha
  refine ⟨!![a, 0; 0, 1], !![a⁻¹, 0; 0, 1], ?_, ?_, ?_⟩ <;>
    simp [unip2, Matrix.one_fin_two, ha]

set_option maxHeartbeats 0 in
lemma p2b : ¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 3),
        g.det = 1 ∧ g * unip2 (1 : ZMod 3) = unip2 (2 : ZMod 3) * g := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3a1 : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 3, p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3a2' : ∀ σ : Equiv.Perm (Fin 3),
        ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2), (A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p) ∧
          ∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2), (B.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 B p = σ p) → B = A := by
  decide +kernel

lemma p3a2 : ∀ σ : Equiv.Perm (Fin 3),
        ∃! A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p := by
  intro σ
  obtain ⟨A, hA, hu⟩ := p3a2' σ
  exact ⟨A, hA, hu⟩

set_option maxHeartbeats 0 in
lemma p3a3 : ∀ i j : Fin 3, charInner (irrepGL2F2 i) (irrepGL2F2 j) = if i = j then 6 else 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3a4 : ∑ i : Fin 3, (irrepGL2F2 i 1) ^ 2 = 6 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3a5 : ∀ σ : Equiv.Perm (Fin 3), (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
        ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b1 : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 4, p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b2 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 →
        ((∀ p : Fin 4, p1ActionF3 A p = p) ↔ A = 1 ∨ A = -1) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b3 : ∀ σ : Equiv.Perm (Fin 4),
        ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 A p = σ p := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b4 : ∀ i j : Fin 5, charInner (irrepPGL2F3 i) (irrepPGL2F3 j) = if i = j then 24 else 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b5 : ∑ i : Fin 5, (irrepPGL2F3 i 1) ^ 2 = 24 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p3b6 : ∀ σ : Equiv.Perm (Fin 4), (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
        ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1 := by
  decide +kernel

lemma p4a : ∀ (K : Type) [Field K], (-1 : K) ≠ 1 → ∀ d : ℕ,
      weylCoxeterChar 2 (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) =
        if d % 2 = 0 then 1 else 0 := by
  intro K _ hK d
  have h2 : (1 : K) + 1 ≠ 0 := by
    intro h; apply hK; linear_combination -h
  unfold weylCoxeterChar weylCoxeterDenom
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [weylCoxeterMat, rhoWeight]
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    have : (-1 : K) ^ (d + 1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    rw [this, sub_neg_eq_add, div_self h2]
  · rw [if_neg hd]
    have : (-1 : K) ^ (d + 1) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
    rw [this, sub_self, zero_div]

lemma p4b1 : cycle5 ∈ alt5 ∧ cycle5 * cycle5 ∈ alt5 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma p4b2 : ¬ ∃ g : Equiv.Perm (Fin 5), g ∈ alt5 ∧ g * cycle5 * g⁻¹ = cycle5 * cycle5 := by
  decide +kernel

def rep5 : Fin 5 → Equiv.Perm (Fin 5) :=
  ![1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2, cycle5, cycle5 * cycle5]

def cls5 (g : Equiv.Perm (Fin 5)) : Fin 5 :=
  if g = 1 then 0 else if g * g = 1 then 1 else if g * g * g = 1 then 2 else
  if (∃ h : Equiv.Perm (Fin 5), h * cycle5 * h⁻¹ = g ∧ Equiv.Perm.sign h = 1) then 3 else 4

set_option maxHeartbeats 0 in
lemma conjA : ∀ g : Equiv.Perm (Fin 5), Equiv.Perm.sign g = 1 →
    ∃ h : Equiv.Perm (Fin 5), h * rep5 (cls5 g) * h⁻¹ = g ∧ Equiv.Perm.sign h = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma rep_mem : ∀ k : Fin 5, Equiv.Perm.sign (rep5 k) = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma cls_inv : ∀ g : Equiv.Perm (Fin 5), Equiv.Perm.sign g = 1 → cls5 g⁻¹ = cls5 g := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma card_cls : ∀ k : Fin 5,
    ((Finset.univ.filter (fun g : Equiv.Perm (Fin 5) => Equiv.Perm.sign g = 1)).filter
      (fun g => cls5 g = k)).card = ![1, 15, 20, 12, 12] k := by
  decide +kernel

lemma p4b3 : ¬ ∃ χ : alt5 → ℤ, IsClassFun alt5 χ ∧ χ 1 = 3 ∧ charInner χ χ = 60 := by
  rintro ⟨χ, hc, h1, h2⟩
  let x : Fin 5 → ℤ := fun k => χ ⟨rep5 k, rep_mem k⟩
  have hval : ∀ g : alt5, χ g = x (cls5 g.1) := by
    intro g
    obtain ⟨h, hh, hs⟩ := conjA g.1 g.2
    have := hc ⟨h, hs⟩ ⟨rep5 (cls5 g.1), rep_mem _⟩
    show χ g = χ ⟨rep5 (cls5 g.1), rep_mem _⟩
    rw [← this]
    congr 1
    apply Subtype.ext
    simp [hh]
  have hS : charInner χ χ = ∑ g : alt5, x (cls5 g.1) ^ 2 := by
    unfold charInner
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [hval g, hval g⁻¹]
    have : (g⁻¹ : alt5).1 = g.1⁻¹ := rfl
    rw [this, cls_inv g.1 g.2]; ring
  let s := Finset.univ.filter (fun g : Equiv.Perm (Fin 5) => Equiv.Perm.sign g = 1)
  have hsub : ∑ g : alt5, x (cls5 g.1) ^ 2 = ∑ g ∈ s, x (cls5 g) ^ 2 := by
    refine (Finset.sum_subtype s (fun g => ?_) (fun g => x (cls5 g) ^ 2)).symm
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have hfib : ∑ g ∈ s, x (cls5 g) ^ 2 =
      ∑ k : Fin 5, ((s.filter (fun g => cls5 g = k)).card : ℤ) * x k ^ 2 := by
    rw [← Finset.sum_fiberwise s cls5 (fun g => x (cls5 g) ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : ∀ g ∈ s.filter (fun g => cls5 g = k), x (cls5 g) ^ 2 = x k ^ 2 :=
      fun g hg => by rw [(Finset.mem_filter.mp hg).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hx0 : x 0 = 3 := by
    rw [← h1]
    show χ ⟨rep5 0, rep_mem 0⟩ = χ 1
    rfl
  have c0 : (s.filter (fun g => cls5 g = 0)).card = 1 := card_cls 0
  have c1 : (s.filter (fun g => cls5 g = 1)).card = 15 := card_cls 1
  have c2 : (s.filter (fun g => cls5 g = 2)).card = 20 := card_cls 2
  have c3 : (s.filter (fun g => cls5 g = 3)).card = 12 := card_cls 3
  have c4 : (s.filter (fun g => cls5 g = 4)).card = 12 := card_cls 4
  rw [hS, hsub, hfib, Fin.sum_univ_five, c0, c1, c2, c3, c4, hx0] at h2
  push_cast at h2
  generalize x 1 = a at h2
  generalize x 2 = b at h2
  generalize x 3 = c at h2
  generalize x 4 = e at h2
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have hc1 : c ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have hc2 : -2 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have he1 : e ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have he2 : -2 ≤ e := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg e]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e <;> norm_num at h2

end OMA.P_mo_162710

open OMA.P_mo_162710
theorem OMA.solution : type_of% @OMA.S_mo_162710.main := by
  exact ⟨p1a, p1b, p1c, p2a, p2b, ⟨p3a1, p3a2, p3a3, p3a4, p3a5⟩,
    ⟨p3b1, p3b2, p3b3, p3b4, p3b5, p3b6⟩, p4a, ⟨p4b1, p4b2, p4b3⟩⟩
