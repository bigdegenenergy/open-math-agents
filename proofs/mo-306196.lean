import OMAStatements.S_mo_306196
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block

open OMA.S_mo_306196

namespace OMA.P_mo_306196

noncomputable section

section GeneralTheory

theorem lang_equiv_hasTrivialMonoidH1 (G : Type) [Group G] (φ : G →* G) :
    HasTrivialMonoidH1 G φ ↔ ∀ A : G, ∃ B : G, B = A * φ B := by
  constructor
  · intro h A
    let c : ℕ → G := Nat.rec 1 (fun _ prev => A * φ prev)
    have hc : IsMonoidOneCocycle G φ c := by
      refine ⟨rfl, fun m n => ?_⟩
      induction m with
      | zero => simp [c]
      | succ m ih =>
        rw [Nat.succ_add]
        change A * φ (c (m + n)) = (A * φ (c m)) * (φ^[m + 1]) (c n)
        rw [ih, map_mul, mul_assoc, Function.iterate_succ_apply']
    obtain ⟨B, hB⟩ := h c hc
    refine ⟨B, ?_⟩
    have h1 : 1 = B⁻¹ * A * φ B := by simpa [c] using hB 1
    have h2 : B⁻¹ * (A * φ B) = 1 := by rw [← mul_assoc]; exact h1.symm
    exact inv_mul_eq_one.mp h2
  · intro h c hc
    obtain ⟨B, hB⟩ := h (c 1)
    refine ⟨B, fun n => ?_⟩
    suffices hstep : B = c n * (φ^[n]) B by
      rw [mul_assoc, ← hstep, inv_mul_cancel]
    induction n with
    | zero => simp [hc.1]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.add_comm n 1, hc.2 1 n, Function.iterate_one,
        mul_assoc, ← map_mul, ← ih, ← hB]

theorem hasTrivialMonoidH1_of_exact (N G Q : Type) [Group N] [Group G] [Group Q]
    (φN : N →* N) (φG : G →* G) (φQ : Q →* Q)
    (ι : N →* G) (π : G →* Q)
    (_hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hexact : ∀ g : G, g ∈ π.ker ↔ ∃ x : N, ι x = g)
    (hι_eq : ∀ x : N, ι (φN x) = φG (ι x))
    (hπ_eq : ∀ g : G, π (φG g) = φQ (π g))
    (hN : HasTrivialMonoidH1 N φN) (hQ : HasTrivialMonoidH1 Q φQ) :
    HasTrivialMonoidH1 G φG := by
  rw [lang_equiv_hasTrivialMonoidH1] at hN hQ ⊢
  intro A
  obtain ⟨Bq, hBq⟩ := hQ (π A)
  obtain ⟨B₀, hB₀⟩ := hπ Bq
  have hker : B₀⁻¹ * A * φG B₀ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hπ_eq, hB₀, mul_assoc, ← hBq, inv_mul_cancel]
  obtain ⟨x, hx⟩ := (hexact _).mp hker
  obtain ⟨y, hy⟩ := hN x
  refine ⟨B₀ * ι y, ?_⟩
  calc
    B₀ * ι y = B₀ * ι (x * φN y) := by rw [← hy]
    _ = B₀ * (ι x * ι (φN y)) := by rw [map_mul]
    _ = B₀ * ((B₀⁻¹ * A * φG B₀) * φG (ι y)) := by rw [hx, hι_eq]
    _ = A * (φG B₀ * φG (ι y)) := by group
    _ = A * φG (B₀ * ι y) := by rw [map_mul]

theorem hasTrivialMonoidH1_of_surjective (G Q : Type) [Group G] [Group Q]
    (φG : G →* G) (φQ : Q →* Q) (π : G →* Q)
    (hπ : Function.Surjective π)
    (hπ_eq : ∀ g : G, π (φG g) = φQ (π g))
    (hG : HasTrivialMonoidH1 G φG) :
    HasTrivialMonoidH1 Q φQ := by
  rw [lang_equiv_hasTrivialMonoidH1] at hG ⊢
  intro Aq
  obtain ⟨A, rfl⟩ := hπ Aq
  obtain ⟨B, hB⟩ := hG A
  refine ⟨π B, ?_⟩
  calc
    π B = π (A * φG B) := by rw [← hB]
    _ = π A * φQ (π B) := by rw [map_mul, hπ_eq]

theorem hasTrivialMonoidH1_prod (G₁ G₂ : Type) [Group G₁] [Group G₂]
    (φ₁ : G₁ →* G₁) (φ₂ : G₂ →* G₂) :
    HasTrivialMonoidH1 (G₁ × G₂) (φ₁.prodMap φ₂) ↔
      HasTrivialMonoidH1 G₁ φ₁ ∧ HasTrivialMonoidH1 G₂ φ₂ := by
  rw [lang_equiv_hasTrivialMonoidH1, lang_equiv_hasTrivialMonoidH1, lang_equiv_hasTrivialMonoidH1]
  constructor
  · intro h
    constructor
    · intro A₁
      obtain ⟨B, hB⟩ := h (A₁, 1)
      exact ⟨B.1, congr_arg Prod.fst hB⟩
    · intro A₂
      obtain ⟨B, hB⟩ := h (1, A₂)
      exact ⟨B.2, congr_arg Prod.snd hB⟩
  · rintro ⟨h₁, h₂⟩ ⟨A₁, A₂⟩
    obtain ⟨B₁, hB₁⟩ := h₁ A₁
    obtain ⟨B₂, hB₂⟩ := h₂ A₂
    exact ⟨(B₁, B₂), Prod.ext hB₁ hB₂⟩

end GeneralTheory

section ToriAndAdditive

lemma charP_of_expChar_prime (K : Type) [Field K] (p : ℕ) [hK : ExpChar K p] (hp : Nat.Prime p) :
    CharP K p := by
  cases hK with
  | zero => exact absurd rfl hp.ne_one
  | prime _ => assumption

lemma pow_cast_eq_zero (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) : ((p ^ r : ℕ) : K) = 0 := by
  haveI : CharP K p := charP_of_expChar_prime K p hp
  rw [CharP.cast_eq_zero_iff K p]
  exact dvd_pow_self p (Nat.ne_of_gt hr)

lemma prime_pow_ge_two {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r) : 2 ≤ p ^ r := by
  calc
    2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr

theorem hasTrivialMonoidH1_Ga (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) :
    HasTrivialMonoidH1 (Multiplicative K)
      (AddMonoidHom.toMultiplicative (iterateFrobenius K p r).toAddMonoidHom) := by
  rw [lang_equiv_hasTrivialMonoidH1]
  intro a
  let a' : K := Multiplicative.toAdd a
  let f : Polynomial K :=
    Polynomial.C 1 * Polynomial.X ^ (p ^ r) + Polynomial.C (-1 : K) * Polynomial.X + Polynomial.C a'
  have hdeg : f.natDegree = p ^ r := by
    have hq : 2 ≤ p ^ r := prime_pow_ge_two hp hr
    have h1 : (Polynomial.C (-1 : K) * Polynomial.X + Polynomial.C a').natDegree ≤ 1 := by
      calc
        (Polynomial.C (-1 : K) * Polynomial.X + Polynomial.C a').natDegree
            ≤ max (Polynomial.C (-1 : K) * Polynomial.X).natDegree (Polynomial.C a').natDegree :=
          Polynomial.natDegree_add_le _ _
        _ ≤ 1 := max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
          (by simp)
    have hlt : (Polynomial.C (-1 : K) * Polynomial.X + Polynomial.C a').natDegree <
        (Polynomial.C (1 : K) * Polynomial.X ^ (p ^ r)).natDegree := by
      rw [Polynomial.C.map_one, one_mul, Polynomial.natDegree_X_pow]
      omega
    dsimp only [f]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.C.map_one, one_mul, Polynomial.natDegree_X_pow]
  have hf_deg : 1 ≤ f.natDegree := by
    rw [hdeg]
    exact le_trans (by decide) (prime_pow_ge_two hp hr)
  have hf_sep : f.Separable :=
    Polynomial.separable_C_mul_X_pow_add_C_mul_X_add_C 1 (-1) a'
      (pow_cast_eq_zero K p r hp hr) isUnit_one.neg
  obtain ⟨b, hb⟩ := hsep f hf_deg hf_sep
  refine ⟨Multiplicative.ofAdd b, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_ofAdd]
  have hev : b ^ p ^ r + (-1) * b + a' = 0 := by
    simpa [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] using hb
  change b = a' + b ^ p ^ r
  linear_combination -hev

theorem hasTrivialMonoidH1_Gm (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) :
    HasTrivialMonoidH1 Kˣ (Units.map (iterateFrobenius K p r).toMonoidHom) := by
  rw [lang_equiv_hasTrivialMonoidH1]
  intro a
  let m : ℕ := p ^ r - 1
  have hq : 2 ≤ p ^ r := prime_pow_ge_two hp hr
  have hm_pos : 1 ≤ m := by omega
  have hm_add : m + 1 = p ^ r := Nat.sub_add_cancel (by omega)
  have hm_cast : (m : K) = -1 := by
    have h0 : ((p ^ r : ℕ) : K) = 0 := pow_cast_eq_zero K p r hp hr
    have h1 : ((m + 1 : ℕ) : K) = 0 := by rw [hm_add]; exact h0
    push_cast at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hm_unit : IsUnit (m : K) := by
    rw [hm_cast]
    exact isUnit_one.neg
  let u : Kˣ := a⁻¹
  let f : Polynomial K := Polynomial.X ^ m - Polynomial.C (u : K)
  have hf_deg : 1 ≤ f.natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact hm_pos
  have hf_sep : f.Separable := Polynomial.separable_X_pow_sub_C_unit u hm_unit
  obtain ⟨b, hb⟩ := hsep f hf_deg hf_sep
  have hbm : b ^ m = (u : K) := by
    have : b ^ m - (u : K) = 0 := by
      simpa [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hb
    exact sub_eq_zero.mp this
  have hb_ne : b ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hbm
    exact u.ne_zero hbm.symm
  refine ⟨Units.mk0 b hb_ne, ?_⟩
  ext
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe,
    Units.val_mk0]
  change b = (a : K) * b ^ (p ^ r)
  symm
  calc
    (a : K) * b ^ (p ^ r) = (a : K) * b ^ (m + 1) := by rw [hm_add]
    _ = (a : K) * (b ^ m * b) := by rw [pow_succ]
    _ = (a : K) * ((a : K)⁻¹ * b) := by rw [hbm]; simp only [u, Units.val_inv_eq_inv_val]
    _ = b := by rw [← mul_assoc, mul_inv_cancel₀ a.ne_zero, one_mul]

theorem hasTrivialMonoidH1_torus (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (d : ℕ) :
    HasTrivialMonoidH1 (Fin d → Kˣ) (torusEndo d (iterateFrobenius K p r)) := by
  rw [lang_equiv_hasTrivialMonoidH1]
  intro v
  have hGm := (lang_equiv_hasTrivialMonoidH1 Kˣ _).mp (hasTrivialMonoidH1_Gm K p r hp hr hsep)
  choose b hb using fun i : Fin d => hGm (v i)
  refine ⟨b, funext fun i => ?_⟩
  exact hb i

end ToriAndAdditive

section TriangularGroups

lemma isUpperTriangular_iff_blockTriangular {n : ℕ} {K : Type} [Field K]
    (M : Matrix (Fin n) (Fin n) K) :
    IsUpperTriangular M ↔ M.BlockTriangular id :=
  Iff.rfl

lemma isUpperTriangular_mul_diag {n : ℕ} {K : Type} [Field K]
    {M N : Matrix (Fin n) (Fin n) K} (hM : IsUpperTriangular M) (hN : IsUpperTriangular N)
    (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hM i k hlt, zero_mul]
    · rw [hN k i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

def subgroupB (n : ℕ) (K : Type) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := { g | IsUpperTriangular g.val }
  mul_mem' ha hb := (isUpperTriangular_iff_blockTriangular _).mpr <|
    ((isUpperTriangular_iff_blockTriangular _).mp ha).mul
      ((isUpperTriangular_iff_blockTriangular _).mp hb)
  one_mem' := (isUpperTriangular_iff_blockTriangular _).mpr Matrix.blockTriangular_one
  inv_mem' {a} ha := by
    letI : Invertible a.val := a.invertible
    rw [Set.mem_setOf_eq, Matrix.GeneralLinearGroup.coe_inv]
    exact (isUpperTriangular_iff_blockTriangular _).mpr
      (Matrix.blockTriangular_inv_of_blockTriangular
        ((isUpperTriangular_iff_blockTriangular _).mp ha))

lemma mem_subgroupB {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ subgroupB n K ↔ IsUpperTriangular g.val :=
  Iff.rfl

lemma subgroupB_map_mem {n : ℕ} {K : Type} [Field K] (φ : K →+* K)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g ∈ subgroupB n K) :
    Matrix.GeneralLinearGroup.map φ g ∈ subgroupB n K := by
  intro i j hij
  change φ (g.val i j) = 0
  rw [hg i j hij, map_zero]

def subgroupU (n : ℕ) (K : Type) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := { g | IsUnitriangular g.val }
  mul_mem' {a b} ha hb := by
    refine ⟨subgroupB n K |>.mul_mem ha.1 hb.1, fun i => ?_⟩
    change (a.val * b.val) i i = 1
    rw [isUpperTriangular_mul_diag ha.1 hb.1 i, ha.2 i, hb.2 i, mul_one]
  one_mem' := ⟨(subgroupB n K).one_mem, fun i => by
    change (1 : Matrix (Fin n) (Fin n) K) i i = 1
    exact Matrix.one_apply_eq i⟩
  inv_mem' {a} ha := by
    have hinv : IsUpperTriangular a⁻¹.val := (subgroupB n K).inv_mem ha.1
    refine ⟨hinv, fun i => ?_⟩
    have hmul : (a.val * a⁻¹.val) i i = 1 := by
      have : a.val * a⁻¹.val = 1 := a.mul_inv
      rw [this]
      exact Matrix.one_apply_eq i
    rw [isUpperTriangular_mul_diag ha.1 hinv i, ha.2 i, one_mul] at hmul
    exact hmul

lemma mem_subgroupU {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ subgroupU n K ↔ IsUnitriangular g.val :=
  Iff.rfl

lemma subgroupU_map_mem {n : ℕ} {K : Type} [Field K] (φ : K →+* K)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g ∈ subgroupU n K) :
    Matrix.GeneralLinearGroup.map φ g ∈ subgroupU n K := by
  refine ⟨subgroupB_map_mem φ g hg.1, fun i => ?_⟩
  change φ (g.val i i) = 1
  rw [hg.2 i, map_one]

lemma ga_exists_solution (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (a : K) :
    ∃ b : K, b = a + iterateFrobenius K p r b := by
  have hGa := (lang_equiv_hasTrivialMonoidH1 (Multiplicative K) _).mp
    (hasTrivialMonoidH1_Ga K p r hp hr hsep)
  obtain ⟨b, hb⟩ := hGa (Multiplicative.ofAdd a)
  refine ⟨Multiplicative.toAdd b, ?_⟩
  have := congr_arg Multiplicative.toAdd hb
  simpa using this

noncomputable def gaSolve (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (a : K) : K :=
  Classical.choose (ga_exists_solution K p r hp hr hsep a)

lemma gaSolve_spec (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (a : K) :
    gaSolve K p r hp hr hsep a = a + iterateFrobenius K p r (gaSolve K p r hp hr hsep a) :=
  Classical.choose_spec (ga_exists_solution K p r hp hr hsep a)

noncomputable def unitriDiag (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : ℕ → Fin n → Fin n → K
  | 0, i, j => if i = j then 1 else 0
  | d + 1, i, j =>
      if i.1 + (d + 1) = j.1 then
        gaSolve K p r hp hr hsep
          (∑ k : Fin n, if i < k ∧ k ≤ j then
            A i k * iterateFrobenius K p r (unitriDiag K p r hp hr hsep A d k j) else 0)
      else unitriDiag K p r hp hr hsep A d i j

lemma unitriDiag_lt (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i j : Fin n) (hji : j < i) :
    unitriDiag K p r hp hr hsep A d i j = 0 := by
  induction d with
  | zero => simp [unitriDiag, ne_of_gt hji]
  | succ d ih =>
    simp only [unitriDiag]
    split_ifs with h
    · exfalso; have : i.1 < j.1 := by omega
      exact absurd hji (not_lt_of_gt this)
    · exact ih

lemma unitriDiag_eq (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    unitriDiag K p r hp hr hsep A d i i = 1 := by
  induction d with
  | zero => simp [unitriDiag]
  | succ d ih =>
    simp only [unitriDiag]
    split_ifs with h
    · omega
    · exact ih

lemma unitriDiag_stabilize (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i j : Fin n) (hd : j.1 - i.1 ≤ d) :
    unitriDiag K p r hp hr hsep A (d + 1) i j = unitriDiag K p r hp hr hsep A d i j := by
  simp only [unitriDiag]
  split_ifs with h
  · omega
  · rfl

lemma unitriDiag_ge (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {d₁ d₂ : ℕ} (i j : Fin n)
    (h1 : j.1 - i.1 ≤ d₁) (h12 : d₁ ≤ d₂) :
    unitriDiag K p r hp hr hsep A d₂ i j = unitriDiag K p r hp hr hsep A d₁ i j := by
  induction h12 with
  | refl => rfl
  | @step m hm ih =>
    rw [unitriDiag_stabilize K p r hp hr hsep A m i j (le_trans h1 hm), ih]

theorem hasTrivialMonoidH1_subgroupU (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (n : ℕ) :
    HasTrivialMonoidH1 (subgroupU n K)
      (restrictEndo (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r))
        (subgroupU n K) (subgroupU_map_mem _)) := by
  rw [lang_equiv_hasTrivialMonoidH1]
  intro A
  let φ := iterateFrobenius K p r
  let Bmat : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => unitriDiag K p r hp hr hsep A.1.val n i j
  have hB_upper : IsUpperTriangular Bmat := fun i j hij =>
    unitriDiag_lt K p r hp hr hsep A.1.val n i j hij
  have hB_diag : ∀ i : Fin n, Bmat i i = 1 := fun i =>
    unitriDiag_eq K p r hp hr hsep A.1.val n i
  have hB_unitri : IsUnitriangular Bmat := ⟨hB_upper, hB_diag⟩
  have hB_det : Bmat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hB_upper]
    simp [hB_diag]
  have hB_det_ne : Bmat.det ≠ 0 := by rw [hB_det]; exact one_ne_zero
  let Bgl := Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hB_det_ne
  have hB_mem : Bgl ∈ subgroupU n K := hB_unitri
  refine ⟨⟨Bgl, hB_mem⟩, ?_⟩
  ext i j
  change Bmat i j = (A.1.val * Bmat.map φ) i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.map_apply]
  have hA_unitri : IsUnitriangular A.1.val := A.2
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hsum : (∑ k : Fin n, A.1.val i k * φ (Bmat k j)) =
        φ (Bmat i j) + ∑ k : Fin n,
          (if i < k ∧ k ≤ j then A.1.val i k * φ (Bmat k j) else 0) := by
      have hsplit : ∀ k : Fin n, A.1.val i k * φ (Bmat k j) =
          (if k = i then φ (Bmat i j) else 0) +
            (if i < k ∧ k ≤ j then A.1.val i k * φ (Bmat k j) else 0) := by
        intro k
        rcases lt_trichotomy k i with hki | rfl | hki
        · rw [hA_unitri.1 i k hki, zero_mul, if_neg (ne_of_lt hki),
            if_neg (fun ⟨h1, _⟩ => absurd h1 (not_lt_of_gt hki)), zero_add]
        · rw [if_pos rfl, hA_unitri.2 k, one_mul,
            if_neg (fun ⟨h1, _⟩ => lt_irrefl k h1), add_zero]
        · rw [if_neg (ne_of_gt hki), zero_add]
          by_cases hkj : k ≤ j
          · rw [if_pos ⟨hki, hkj⟩]
          · have hjk : j < k := lt_of_not_ge hkj
            rw [if_neg (fun ⟨_, h2⟩ => hkj h2)]
            have : Bmat k j = 0 := hB_upper k j hjk
            rw [this, map_zero, mul_zero]
      rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    rw [hsum]
    let d := j.1 - i.1 - 1
    have hd_succ : d + 1 = j.1 - i.1 := Nat.sub_add_cancel (by omega)
    have hid : i.1 + (d + 1) = j.1 := by omega
    have hB_ij : Bmat i j = unitriDiag K p r hp hr hsep A.1.val (d + 1) i j := by
      apply unitriDiag_ge K p r hp hr hsep A.1.val i j
      · omega
      · omega
    have hB_kj : ∀ k : Fin n, i < k ∧ k ≤ j →
        Bmat k j = unitriDiag K p r hp hr hsep A.1.val d k j := by
      intro k hk
      apply unitriDiag_ge K p r hp hr hsep A.1.val k j
      · have hk1 : i.1 < k.1 := hk.1
        have hk2 : k.1 ≤ j.1 := hk.2
        omega
      · omega
    have hsum_d : (∑ k : Fin n, if i < k ∧ k ≤ j then A.1.val i k * φ (Bmat k j) else 0) =
        ∑ k : Fin n, if i < k ∧ k ≤ j then
          A.1.val i k * φ (unitriDiag K p r hp hr hsep A.1.val d k j) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [hB_kj k hk]
      · rfl
    rw [hsum_d]
    have heval : Bmat i j = gaSolve K p r hp hr hsep
        (∑ k : Fin n, if i < k ∧ k ≤ j then
          A.1.val i k * φ (unitriDiag K p r hp hr hsep A.1.val d k j) else 0) := by
      rw [hB_ij]
      simp only [unitriDiag, hid, ↓reduceIte]
      rfl
    conv_lhs => rw [heval]
    rw [gaSolve_spec K p r hp hr hsep, add_comm]
    congr 1
    exact congrArg φ heval.symm
  · rw [hB_diag i]
    rw [Finset.sum_eq_single i]
    · rw [hA_unitri.2 i, hB_diag i, map_one, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA_unitri.1 i k hlt, zero_mul]
      · rw [hB_upper k i hgt, map_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hB_upper i j hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [hA_unitri.1 i k hki, zero_mul]
    · have hik : i ≤ k := le_of_not_gt hki
      have hjk : j < k := lt_of_lt_of_le hij hik
      rw [hB_upper k j hjk, map_zero, mul_zero]

theorem hasTrivialMonoidH1_subgroupB (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) (n : ℕ) :
    HasTrivialMonoidH1 (subgroupB n K)
      (restrictEndo (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r))
        (subgroupB n K) (subgroupB_map_mem _)) := by
  let φ := iterateFrobenius K p r
  have hdiag_ne : ∀ g ∈ subgroupB n K, ∀ i : Fin n, g.val i i ≠ 0 := by
    intro g hg i hzero
    have hdet : g.val.det = ∏ j : Fin n, g.val j j := Matrix.det_of_isUpperTriangular hg
    have hdet0 : g.val.det = 0 := by
      rw [hdet]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact Matrix.GeneralLinearGroup.det_ne_zero g hdet0
  let ι : subgroupU n K →* subgroupB n K :=
    { toFun := fun g => ⟨g.1, ((mem_subgroupU g.1).mp g.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let π : subgroupB n K →* (Fin n → Kˣ) :=
    { toFun := fun g i => Units.mk0 (g.1.val i i) (hdiag_ne g.1 g.2 i)
      map_one' := by ext i; change (1 : Matrix (Fin n) (Fin n) K) i i = 1; simp
      map_mul' := fun a b => by
        ext i
        change (a.1.val * b.1.val) i i = a.1.val i i * b.1.val i i
        exact isUpperTriangular_mul_diag a.2 b.2 i }
  have hι_inj : Function.Injective ι := fun a b hab =>
    Subtype.ext (congr_arg (fun x : subgroupB n K => x.1) hab)
  have hπ_surj : Function.Surjective π := by
    intro v
    let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (v i : K)
    have hD_upper : IsUpperTriangular D :=
      (isUpperTriangular_iff_blockTriangular _).mpr (Matrix.blockTriangular_diagonal _)
    have hD_det : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (v i).ne_zero
    let g : Matrix.GeneralLinearGroup (Fin n) K :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero D hD_det
    refine ⟨⟨g, hD_upper⟩, ?_⟩
    ext i
    simp [π, g, D]
  have hexact : ∀ g : subgroupB n K, g ∈ π.ker ↔ ∃ x : subgroupU n K, ι x = g := by
    intro g
    constructor
    · intro hg
      have hdiag : ∀ i : Fin n, g.1.val i i = 1 := by
        intro i
        have := congr_arg (fun f => (f i : K)) (MonoidHom.mem_ker.mp hg)
        exact this
      exact ⟨⟨g.1, (mem_subgroupU g.1).mpr ⟨(mem_subgroupB g.1).mp g.2, hdiag⟩⟩, Subtype.ext rfl⟩
    · rintro ⟨x, rfl⟩
      rw [MonoidHom.mem_ker]
      ext i
      exact ((mem_subgroupU x.1).mp x.2).2 i
  exact hasTrivialMonoidH1_of_exact (subgroupU n K) (subgroupB n K) (Fin n → Kˣ)
    (restrictEndo (Matrix.GeneralLinearGroup.map φ) (subgroupU n K) (subgroupU_map_mem _))
    (restrictEndo (Matrix.GeneralLinearGroup.map φ) (subgroupB n K) (subgroupB_map_mem _))
    (torusEndo n φ) ι π hι_inj hπ_surj hexact
    (fun _ => rfl) (fun _ => by ext i; rfl)
    (hasTrivialMonoidH1_subgroupU K p r hp hr hsep n)
    (hasTrivialMonoidH1_torus K p r hp hr hsep n)

end TriangularGroups

section GL2AndReductions

theorem hasTrivialMonoidH1_SL_of_GL (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (n : ℕ) (hn : 1 ≤ n)
    (hGL : HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K)
      (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r))) :
    HasTrivialMonoidH1 (Matrix.SpecialLinearGroup (Fin n) K)
      (Matrix.SpecialLinearGroup.map (iterateFrobenius K p r)) := by
  let φ := iterateFrobenius K p r
  rw [lang_equiv_hasTrivialMonoidH1] at hGL ⊢
  intro A
  obtain ⟨B₀, hB₀⟩ := hGL (Matrix.SpecialLinearGroup.toGL A)
  let d : K := B₀.val.det
  have hd_ne : d ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero B₀
  have hd_eq : d = φ d := by
    have hdet := congr_arg Matrix.det (congr_arg Units.val hB₀)
    have hA : (Matrix.SpecialLinearGroup.toGL A).val.det = 1 := A.prop
    have hφB : (Matrix.GeneralLinearGroup.map φ B₀).val.det = φ d := by
      change (B₀.val.map φ).det = φ B₀.val.det
      exact (RingHom.map_det φ B₀.val).symm
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hA, one_mul, hφB] at hdet
    exact hdet
  let i0 : Fin n := ⟨0, hn⟩
  let Mmat : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal fun i => if i = i0 then d⁻¹ else 1
  have hM_det : Mmat.det = d⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hM_det_ne : Mmat.det ≠ 0 := by rw [hM_det]; exact inv_ne_zero hd_ne
  let M : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Mmat hM_det_ne
  have hM_fix : Matrix.GeneralLinearGroup.map φ M = M := by
    ext i j
    change φ (Mmat i j) = Mmat i j
    simp only [Mmat, Matrix.diagonal_apply]
    split_ifs with hij h0
    · rw [map_inv₀, ← hd_eq]
    · exact map_one φ
    · exact map_zero φ
  let Bmat : Matrix (Fin n) (Fin n) K := B₀.val * M.val
  have hB_det : Bmat.det = 1 := by
    change (B₀.val * Mmat).det = 1
    rw [Matrix.det_mul, hM_det]
    exact mul_inv_cancel₀ hd_ne
  refine ⟨⟨Bmat, hB_det⟩, ?_⟩
  apply Matrix.SpecialLinearGroup.toGL_injective
  have hB_toGL : Matrix.SpecialLinearGroup.toGL ⟨Bmat, hB_det⟩ = B₀ * M := by
    ext i j; rfl
  have hmap_toGL : Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map φ ⟨Bmat, hB_det⟩) =
      Matrix.GeneralLinearGroup.map φ (B₀ * M) := by
    ext i j; rfl
  rw [map_mul, hB_toGL, hmap_toGL, map_mul, hM_fix, ← mul_assoc, ← hB₀]

theorem hasTrivialMonoidH1_PGL_of_GL (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (n : ℕ)
    (hGL : HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K)
      (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r))) :
    ∃ (φP : (Matrix.GeneralLinearGroup (Fin n) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) →*
        (Matrix.GeneralLinearGroup (Fin n) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))),
      (∀ g, φP (QuotientGroup.mk g) =
        QuotientGroup.mk (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r) g)) ∧
      HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K ⧸
        Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) φP := by
  let φ := iterateFrobenius K p r
  let φP := QuotientGroup.map
    (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))
    (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))
    (Matrix.GeneralLinearGroup.map φ)
    (Matrix.GeneralLinearGroup.map_center_le φ)
  refine ⟨φP, fun _ => rfl, ?_⟩
  exact hasTrivialMonoidH1_of_surjective
    (Matrix.GeneralLinearGroup (Fin n) K)
    (Matrix.GeneralLinearGroup (Fin n) K ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))
    (Matrix.GeneralLinearGroup.map φ) φP
    (QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)))
    QuotientGroup.mk_surjective (fun _ => rfl) hGL

theorem hasTrivialMonoidH1_GL2 (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hr : 1 ≤ r) (hsep : IsSeparablyClosedField K) :
    HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin 2) K)
      (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r)) := by
  let φ := iterateFrobenius K p r
  rw [lang_equiv_hasTrivialMonoidH1]
  intro A
  have hB2 := (lang_equiv_hasTrivialMonoidH1 (subgroupB 2 K) _).mp
    (hasTrivialMonoidH1_subgroupB K p r hp hr hsep 2)
  by_cases hb0 : A.val 0 1 = 0
  · let Smat : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
    have hS_det : Smat.det ≠ 0 := by
      simp [Smat, Matrix.det_fin_two]
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero Smat hS_det
    have hS_fix : Matrix.GeneralLinearGroup.map φ S = S := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, Smat]
    have hS_inv : S⁻¹ = S := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, Smat, Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
          Matrix.det_fin_two, Matrix.adjugate_fin_two]
    let A' := S⁻¹ * A * Matrix.GeneralLinearGroup.map φ S
    have hA'_upper : A' ∈ subgroupB 2 K := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceLT] at hij ⊢
      · exfalso; exact absurd hij (by decide)
      · exfalso; exact absurd hij (by decide)
      · dsimp only [A']
        rw [hS_inv, hS_fix]
        change (Smat * A.val * Smat) 1 0 = 0
        simp [Smat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb0]
      · exfalso; exact absurd hij (by decide)
    obtain ⟨B', hB'⟩ := hB2 ⟨A', hA'_upper⟩
    refine ⟨S * B'.1, ?_⟩
    have hB'val : B'.1 = A' * Matrix.GeneralLinearGroup.map φ B'.1 := congr_arg Subtype.val hB'
    calc
      S * B'.1 = S * (A' * Matrix.GeneralLinearGroup.map φ B'.1) := congr_arg (S * ·) hB'val
      _ = S * ((S⁻¹ * A * Matrix.GeneralLinearGroup.map φ S) *
            Matrix.GeneralLinearGroup.map φ B'.1) := rfl
      _ = A * (Matrix.GeneralLinearGroup.map φ S * Matrix.GeneralLinearGroup.map φ B'.1) := by
            group
      _ = A * Matrix.GeneralLinearGroup.map φ (S * B'.1) := by rw [map_mul]
  · let a := A.val 0 0
    let b := A.val 0 1
    let c := A.val 1 0
    let d := A.val 1 1
    let q := p ^ r
    have hq_ge : 2 ≤ q := prime_pow_ge_two hp hr
    have hq_zero : (q : K) = 0 := pow_cast_eq_zero K p r hp hr
    let f : Polynomial K :=
      Polynomial.C b * Polynomial.X ^ (q + 1) - Polynomial.C d * Polynomial.X ^ q +
        Polynomial.C a * Polynomial.X - Polynomial.C c
    have hdeg : f.natDegree = q + 1 := by
      have htail : (-Polynomial.C d * Polynomial.X ^ q + Polynomial.C a * Polynomial.X - Polynomial.C c).natDegree ≤ q := by
        have h1 : (-Polynomial.C d * Polynomial.X ^ q).natDegree ≤ q := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (-d) q
        have h2 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le a _).trans (by simp)
        have h3 : (Polynomial.C c).natDegree ≤ 0 := by simp
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans h3 (by omega)))
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (le_trans h2 (by omega)))
      have hlead : (Polynomial.C b * Polynomial.X ^ (q + 1)).natDegree = q + 1 := by
        rw [Polynomial.natDegree_C_mul_X_pow (q + 1) b hb0]
      have hrewrite : f = Polynomial.C b * Polynomial.X ^ (q + 1) +
          (-Polynomial.C d * Polynomial.X ^ q + Polynomial.C a * Polynomial.X - Polynomial.C c) := by
        simp only [f]
        ring
      rw [hrewrite, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hlead
      · rw [hlead]; omega
    have hf_deg : 1 ≤ f.natDegree := by rw [hdeg]; omega
    have hderiv : Polynomial.derivative f = Polynomial.C b * Polynomial.X ^ q + Polynomial.C a := by
      have hq1 : ((q + 1 : ℕ) : K) = 1 := by push_cast; rw [hq_zero, zero_add]
      have hd1 : Polynomial.derivative (Polynomial.C b * Polynomial.X ^ (q + 1)) =
          Polynomial.C b * Polynomial.X ^ q := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, hq1]
        simp
      have hd2 : Polynomial.derivative (Polynomial.C d * Polynomial.X ^ q) = 0 := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, hq_zero]
        simp
      have hd3 : Polynomial.derivative (Polynomial.C a * Polynomial.X) = Polynomial.C a := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      simp only [f, map_sub, map_add, hd1, hd2, hd3, Polynomial.derivative_C, sub_zero, add_zero]
    have hdet_ne : a * d - b * c ≠ 0 := by
      have h := Matrix.GeneralLinearGroup.det_ne_zero A
      simpa [Matrix.det_fin_two, a, b, c, d] using h
    have hf_sep : f.Separable := by
      apply (Polynomial.separable_def' f).mpr
      let Δ := a * d - b * c
      refine ⟨Polynomial.C (Δ⁻¹ * b), Polynomial.C (-Δ⁻¹) * (Polynomial.C b * Polynomial.X - Polynomial.C d), ?_⟩
      rw [hderiv]
      have hid : Polynomial.C (Δ⁻¹ * b) * f +
          Polynomial.C (-Δ⁻¹) * (Polynomial.C b * Polynomial.X - Polynomial.C d) *
            (Polynomial.C b * Polynomial.X ^ q + Polynomial.C a) =
          Polynomial.C (Δ⁻¹ * Δ) := by
        simp only [f, Δ, map_mul, map_sub, map_neg]
        ring
      rw [hid, inv_mul_cancel₀ hdet_ne, map_one]
    obtain ⟨t, ht⟩ := hsep f hf_deg hf_sep
    have ht_eq : c + d * t ^ q = (a + b * t ^ q) * t := by
      have hev : b * t ^ (q + 1) - d * t ^ q + a * t - c = 0 := by
        simpa [f, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using ht
      have hp1 : t ^ (q + 1) = t ^ q * t := pow_succ t q
      linear_combination -hev + b * hp1
    let Pmat : Matrix (Fin 2) (Fin 2) K := !![1, 0; t, 1]
    have hP_det : Pmat.det ≠ 0 := by simp [Pmat, Matrix.det_fin_two]
    let P := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hP_det
    have hP_inv : P⁻¹.val = !![1, 0; -t, 1] := by
      rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pmat, Matrix.det_fin_two, Matrix.adjugate_fin_two]
    let A' := P⁻¹ * A * Matrix.GeneralLinearGroup.map φ P
    have hA'_upper : A' ∈ subgroupB 2 K := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only at hij ⊢
      · exfalso; exact absurd hij (by decide)
      · exfalso; exact absurd hij (by decide)
      · change (P⁻¹.val * A.val * (P.val.map φ)) 1 0 = 0
        rw [hP_inv]
        have hP00 : (P.val.map φ) 0 0 = 1 := by
          change φ (Pmat 0 0) = 1; simp [Pmat]
        have hP10 : (P.val.map φ) 1 0 = t ^ q := by
          change φ (Pmat 1 0) = t ^ q; simp [Pmat]; rfl
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        change (-t * a + 1 * c) * 1 + (-t * b + 1 * d) * t ^ q = 0
        linear_combination ht_eq
      · exfalso; exact absurd hij (by decide)
    obtain ⟨B', hB'⟩ := hB2 ⟨A', hA'_upper⟩
    refine ⟨P * B'.1, ?_⟩
    have hB'val : B'.1 = A' * Matrix.GeneralLinearGroup.map φ B'.1 := congr_arg Subtype.val hB'
    calc
      P * B'.1 = P * (A' * Matrix.GeneralLinearGroup.map φ B'.1) := congr_arg (P * ·) hB'val
      _ = P * ((P⁻¹ * A * Matrix.GeneralLinearGroup.map φ P) *
            Matrix.GeneralLinearGroup.map φ B'.1) := rfl
      _ = A * (Matrix.GeneralLinearGroup.map φ P * Matrix.GeneralLinearGroup.map φ B'.1) := by
            group
      _ = A * Matrix.GeneralLinearGroup.map φ (P * B'.1) := by rw [map_mul]

theorem hasTrivialMonoidH1_GL_iff_invariant_basis (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (n : ℕ) :
    HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K)
      (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r)) ↔
    ∀ A : Matrix.GeneralLinearGroup (Fin n) K,
      ∃ B : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ j : Fin n,
          A.val.mulVec (fun i => iterateFrobenius K p r (B.val i j)) = fun i => B.val i j := by
  rw [lang_equiv_hasTrivialMonoidH1]
  refine forall_congr' fun A => exists_congr fun B => ?_
  constructor
  · intro hB j
    ext i
    have hij := congr_arg (fun g : Matrix.GeneralLinearGroup (Fin n) K => g.val i j) hB
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij.symm
  · intro hB
    ext i j
    have hij := congr_fun (hB j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij.symm

end GL2AndReductions

section DisconnectedCounterexamples

theorem not_hasTrivialMonoidH1_id (F : Type) [Group F] [Nontrivial F] :
    ¬ HasTrivialMonoidH1 F (MonoidHom.id F) := by
  intro h
  rw [lang_equiv_hasTrivialMonoidH1] at h
  obtain ⟨A, hA⟩ := exists_ne (1 : F)
  obtain ⟨B, hB⟩ := h A
  have : 1 * B = A * B := by simpa [one_mul] using hB
  exact hA (mul_right_cancel this).symm

def subgroupO (n : ℕ) (K : Type) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := { g | IsOrthogonal g.val }
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * (a.val * b.val) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.val.transpose a.val b.val,
      ha, Matrix.one_mul, hb]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) K).transpose * 1 = 1
    rw [Matrix.transpose_one, Matrix.one_mul]
  inv_mem' {a} ha := by
    change a⁻¹.val.transpose * a⁻¹.val = 1
    have hleft : a⁻¹.val * a.val = 1 := by
      change (a⁻¹ * a).val = 1
      rw [inv_mul_cancel]; rfl
    have hright : a.val * a⁻¹.val = 1 := by
      change (a * a⁻¹).val = 1
      rw [mul_inv_cancel]; rfl
    calc
      a⁻¹.val.transpose * a⁻¹.val = a⁻¹.val.transpose * (1 * a⁻¹.val) := by rw [Matrix.one_mul]
      _ = a⁻¹.val.transpose * ((a.val.transpose * a.val) * a⁻¹.val) := by rw [ha]
      _ = (a⁻¹.val.transpose * a.val.transpose) * (a.val * a⁻¹.val) := by
            simp only [Matrix.mul_assoc]
      _ = (a.val * a⁻¹.val).transpose * (a.val * a⁻¹.val) := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hright, Matrix.transpose_one, Matrix.one_mul]

lemma mem_subgroupO {n : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ subgroupO n K ↔ IsOrthogonal g.val :=
  Iff.rfl

lemma subgroupO_map_mem {n : ℕ} {K : Type} [Field K] (φ : K →+* K)
    (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : g ∈ subgroupO n K) :
    Matrix.GeneralLinearGroup.map φ g ∈ subgroupO n K := by
  change (g.val.map φ).transpose * (g.val.map φ) = 1
  have ht : (g.val.map φ).transpose = g.val.transpose.map φ := by
    ext i j; rfl
  rw [ht, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul]
  change RingHom.mapMatrix φ (g.val.transpose * g.val) = 1
  rw [hg, map_one]

theorem not_hasTrivialMonoidH1_subgroupO (K : Type) [Field K] (p r : ℕ) [ExpChar K p]
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (_hr : 1 ≤ r) (n : ℕ) (hn : 1 ≤ n) :
    ¬ HasTrivialMonoidH1 (subgroupO n K)
      (restrictEndo (Matrix.GeneralLinearGroup.map (iterateFrobenius K p r))
        (subgroupO n K) (subgroupO_map_mem _)) := by
  let φ := iterateFrobenius K p r
  have : CharP K p := charP_of_expChar_prime K p hp
  have h2_ne : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hneg1_ne_one : (-1 : K) ≠ 1 := by
    intro h
    apply h2_ne
    linear_combination -h
  intro hO
  rw [lang_equiv_hasTrivialMonoidH1] at hO
  let i0 : Fin n := ⟨0, hn⟩
  let Amat : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal fun i => if i = i0 then (-1 : K) else 1
  have hA_det : Amat.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hA_det_ne : Amat.det ≠ 0 := by rw [hA_det]; exact neg_ne_zero.mpr one_ne_zero
  let Agl := Matrix.GeneralLinearGroup.mkOfDetNeZero Amat hA_det_ne
  have hA_orth : Agl ∈ subgroupO n K := by
    change Amat.transpose * Amat = 1
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [Amat, Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte,
          Matrix.one_apply_eq]
        split_ifs <;> ring
      · intro k _ hki
        simp only [Amat, Matrix.transpose_apply, Matrix.diagonal_apply, if_neg hki, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Matrix.one_apply_ne hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k = i
      · subst hki
        simp only [Amat, Matrix.transpose_apply, Matrix.diagonal_apply, ↓reduceIte,
          if_neg hij, mul_zero]
      · simp only [Amat, Matrix.transpose_apply, Matrix.diagonal_apply, if_neg hki, zero_mul]
  obtain ⟨B, hB⟩ := hO ⟨Agl, hA_orth⟩
  have hB_det_sq : B.1.val.det ^ 2 = 1 := by
    have horth : B.1.val.transpose * B.1.val = 1 := B.2
    have hdet := congr_arg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  have hB_det_pm : B.1.val.det = 1 ∨ B.1.val.det = -1 := sq_eq_one_iff.mp hB_det_sq
  have hφB_det : φ B.1.val.det = B.1.val.det := by
    rcases hB_det_pm with h1 | h1 <;> rw [h1]
    · exact map_one φ
    · rw [map_neg, map_one]
  have hdet_eq : B.1.val.det = Amat.det * φ B.1.val.det := by
    have hval := congr_arg Matrix.det (congr_arg Units.val (congr_arg Subtype.val hB))
    have hdet_map : (B.1.val.map φ).det = φ B.1.val.det := (RingHom.map_det φ B.1.val).symm
    change B.1.val.det = (Amat * B.1.val.map φ).det at hval
    rw [Matrix.det_mul, hdet_map] at hval
    exact hval
  rw [hφB_det, hA_det] at hdet_eq
  have hB_det_ne : B.1.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero B.1
  have h1_eq_neg1 : (1 : K) = -1 := by
    apply mul_right_cancel₀ hB_det_ne
    rw [one_mul]
    exact hdet_eq
  exact hneg1_ne_one h1_eq_neg1.symm

end DisconnectedCounterexamples

end

end OMA.P_mo_306196

theorem OMA.solution : type_of% @OMA.S_mo_306196.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_306196.lang_equiv_hasTrivialMonoidH1
  · exact OMA.P_mo_306196.hasTrivialMonoidH1_of_exact
  · exact OMA.P_mo_306196.hasTrivialMonoidH1_of_surjective
  · exact OMA.P_mo_306196.hasTrivialMonoidH1_prod
  · intro K _ p r _ hp hr hsep
    refine ⟨OMA.P_mo_306196.hasTrivialMonoidH1_Ga K p r hp hr hsep,
      OMA.P_mo_306196.hasTrivialMonoidH1_Gm K p r hp hr hsep,
      OMA.P_mo_306196.hasTrivialMonoidH1_torus K p r hp hr hsep⟩
  · intro K _ p r _ hp hr hsep φ n
    refine ⟨⟨OMA.P_mo_306196.subgroupU n K,
        OMA.P_mo_306196.subgroupU_map_mem _,
        fun g => OMA.P_mo_306196.mem_subgroupU g,
        OMA.P_mo_306196.hasTrivialMonoidH1_subgroupU K p r hp hr hsep n⟩,
      ⟨OMA.P_mo_306196.subgroupB n K,
        OMA.P_mo_306196.subgroupB_map_mem _,
        fun g => OMA.P_mo_306196.mem_subgroupB g,
        OMA.P_mo_306196.hasTrivialMonoidH1_subgroupB K p r hp hr hsep n⟩⟩
  · intro K _ p r _ hp hr hsep φ
    have hGL2 := OMA.P_mo_306196.hasTrivialMonoidH1_GL2 K p r hp hr hsep
    refine ⟨hGL2, OMA.P_mo_306196.hasTrivialMonoidH1_SL_of_GL K p r 2 (by decide) hGL2,
      fun n hn => ⟨fun hGL =>
        ⟨OMA.P_mo_306196.hasTrivialMonoidH1_SL_of_GL K p r n hn hGL,
         OMA.P_mo_306196.hasTrivialMonoidH1_PGL_of_GL K p r n hGL⟩,
        OMA.P_mo_306196.hasTrivialMonoidH1_GL_iff_invariant_basis K p r n⟩⟩
  · exact OMA.P_mo_306196.not_hasTrivialMonoidH1_id
  · intro K _ p r _ hp hp2 hr φ n hn
    exact ⟨OMA.P_mo_306196.subgroupO n K,
      OMA.P_mo_306196.subgroupO_map_mem _,
      fun g => OMA.P_mo_306196.mem_subgroupO g,
      OMA.P_mo_306196.not_hasTrivialMonoidH1_subgroupO K p r hp hp2 hr n hn⟩
