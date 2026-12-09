import OMAStatements.S_mo_129277

open OMA.S_mo_129277

namespace OMA.P_mo_129277
open scoped RealInnerProductSpace

lemma spec {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hs : A.IsSymmetric) (m M : ℝ)
    (hb : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (w : EuclideanSpace ℝ (Fin n)) :
    m * ⟪w, w⟫ ≤ ⟪A w, w⟫ ∧ ⟪A w, A w⟫ - (m + M) * ⟪A w, w⟫ + m * M * ⟪w, w⟫ ≤ 0 := by
  set b := hs.eigenvectorBasis rfl
  have hAb : ∀ i, A (b i) = (hs.eigenvalues rfl i) • b i := fun i => by
    exact hs.apply_eigenvectorBasis rfl i
  have key : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, y⟫ = ∑ i, ⟪x, b i⟫ * ⟪b i, y⟫ :=
    fun x y => (b.sum_inner_mul_inner x y).symm
  have hAwb : ∀ i, ⟪A w, b i⟫ = hs.eigenvalues rfl i * ⟪w, b i⟫ := by
    intro i; rw [hs w (b i), hAb, real_inner_smul_right]
  have e1 : ⟪w, w⟫ = ∑ i, ⟪w, b i⟫ ^ 2 := by
    rw [key]; refine Finset.sum_congr rfl fun i _ => ?_; rw [real_inner_comm (b i) w]; ring
  have e2 : ⟪A w, w⟫ = ∑ i, hs.eigenvalues rfl i * ⟪w, b i⟫ ^ 2 := by
    rw [key]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hAwb, real_inner_comm (b i) w]; ring
  have e3 : ⟪A w, A w⟫ = ∑ i, (hs.eigenvalues rfl i) ^ 2 * ⟪w, b i⟫ ^ 2 := by
    rw [key]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (A w) (b i), hAwb]; ring
  constructor
  · rw [e1, e2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have := (hb i).1
    nlinarith [sq_nonneg ⟪w, b i⟫]
  · rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos; intro i _
    have h1 := (hb i).1; have h2 := (hb i).2
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sq_nonneg ⟪w, b i⟫)]

lemma cg_exists {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (m : ℝ) (hm : 0 < m) (hpos : ∀ w, m * ⟪w, w⟫ ≤ ⟪A w, w⟫)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n)) :
    ∃ x, x ∈ K ∧ ∀ y ∈ K, ⟪r - A x, y⟫ = 0 := by
  let f : K →ₗ[ℝ] K := (K.orthogonalProjectionOnto).toLinearMap ∘ₗ A ∘ₗ K.subtype
  have hf : ∀ x : K, ((f x : K) : EuclideanSpace ℝ (Fin n)) = K.starProjection (A x) :=
    fun x => by simp [f, Submodule.coe_orthogonalProjectionOnto_apply]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : K.starProjection (A x) = 0 := by rw [← hf, hx]; rfl
    have h1 : ⟪A x, (x : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
      have := Submodule.starProjection_inner_eq_zero (K := K) (A x) x x.2
      rwa [h0, sub_zero] at this
    have h2 : ⟪(x : EuclideanSpace ℝ (Fin n)), x⟫ = 0 := by
      have := hpos x
      have := real_inner_self_nonneg (x := (x : EuclideanSpace ℝ (Fin n)))
      nlinarith
    simpa using h2
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) (K.orthogonalProjectionOnto r)
  refine ⟨x, x.2, fun y hy => ?_⟩
  have e : K.starProjection (A x) = K.starProjection r := by
    rw [← hf, hx, Submodule.coe_orthogonalProjectionOnto_apply]
  have h1 := Submodule.starProjection_inner_eq_zero (K := K) r y hy
  have h2 := Submodule.starProjection_inner_eq_zero (K := K) (A x) y hy
  rw [e] at h2
  have : r - A x = (r - K.starProjection r) - (A x - K.starProjection r) := by abel
  rw [this, inner_sub_left, h1, h2, sub_zero]

lemma gm_exists {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r : EuclideanSpace ℝ (Fin n)) :
    ∃ y, y ∈ K ∧ ∀ z ∈ K, ‖r - A y‖ ≤ ‖r - A z‖ := by
  obtain ⟨y, hy, hyp⟩ := Submodule.mem_map.mp ((K.map A).starProjection_apply_mem r)
  refine ⟨y, hy, fun z hz => ?_⟩
  have hmem : A y - A z ∈ K.map A :=
    (K.map A).sub_mem (Submodule.mem_map_of_mem hy) (Submodule.mem_map_of_mem hz)
  have hperp : ⟪r - A y, A y - A z⟫ = 0 := by
    have := Submodule.starProjection_inner_eq_zero (K := K.map A) r _ hmem
    rwa [← hyp] at this
  have e : r - A z = (r - A y) + (A y - A z) := by abel
  have h2 : ‖r - A z‖ ^ 2 = ‖r - A y‖ ^ 2 + ‖A y - A z‖ ^ 2 := by
    rw [e, norm_add_sq_real, hperp]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg ‖A y - A z‖])

lemma gm_orth {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r xg : EuclideanSpace ℝ (Fin n))
    (hxg : xg ∈ K) (h : ∀ y ∈ K, ‖r - A xg‖ ≤ ‖r - A y‖) (y : EuclideanSpace ℝ (Fin n))
    (hy : y ∈ K) : ⟪r - A xg, A y⟫ = 0 := by
  set g := r - A xg with hg
  set a := ⟪g, A y⟫ with ha
  set b := ‖A y‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  set c := a / (b + 1) with hc
  have key := h (xg + c • y) (K.add_mem hxg (K.smul_mem _ hy))
  have e : r - A (xg + c • y) = g - c • A y := by
    rw [hg, map_add, map_smul]; abel
  rw [e] at key
  clear_value g
  have k2 : ‖g‖ ^ 2 ≤ ‖g - c • A y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [norm_sub_sq_real g (c • A y), real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← ha, ← hb] at k2
  have hca : c * (b + 1) = a := by rw [hc]; field_simp
  have hca2 : c * a = c ^ 2 * (b + 1) := by rw [← hca]; ring
  have h3 : c ^ 2 * (b + 2) ≤ 0 := by linarith
  have h4 : c ^ 2 ≤ 0 := by nlinarith [sq_nonneg c]
  have hc0 : c = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg c))
  rw [← hca, hc0, zero_mul]

lemma alg (m M R q p s : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q)
    (hs0 : 0 ≤ s) (hpw : m * s ≤ p) (hsp : q - (m + M) * p + m * M * s ≤ 0)
    (hcs : (-(q * p)) * (-(q * p)) ≤ R * (q ^ 2 * s - q * p ^ 2)) :
    4 * (m * M) * q ≤ (M - m) ^ 2 * R := by
  have hmM0 : 0 < m * M := by nlinarith
  rcases eq_or_lt_of_le hq0 with hq' | hq'
  · rw [← hq']; nlinarith
  have h3 : q * p ^ 2 ≤ R * (q * s - p ^ 2) := by
    have : q * (q * p ^ 2) ≤ q * (R * (q * s - p ^ 2)) := by
      calc q * (q * p ^ 2) = (-(q * p)) * (-(q * p)) := by ring
        _ ≤ R * (q ^ 2 * s - q * p ^ 2) := hcs
        _ = q * (R * (q * s - p ^ 2)) := by ring
    exact le_of_mul_le_mul_left this hq'
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le (le_trans (mul_nonneg hm.le hs0) hpw) with hp' | hp'
    · exfalso
      have h1 : m * s = 0 := by linarith [mul_nonneg hm.le hs0]
      have : s = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      rw [this, ← hp'] at hsp
      linarith
    · exact hp'
  have hsp' : m * M * s ≤ (m + M) * p - q := by linarith
  have h4a := mul_le_mul_of_nonneg_left h3 hmM0.le
  have h4b := mul_le_mul_of_nonneg_left hsp' (mul_nonneg hR0 hq0)
  have h5 : 4 * (q * ((m + M) * p - q) - m * M * p ^ 2) ≤ (M - m) ^ 2 * p ^ 2 := by
    nlinarith [sq_nonneg ((m + M) * p - 2 * q)]
  have h6 := mul_le_mul_of_nonneg_left h5 hR0
  have h7 : (4 * (m * M) * q) * p ^ 2 ≤ ((M - m) ^ 2 * R) * p ^ 2 := by
    linarith [h4a, h4b, h6]
  exact le_of_mul_le_mul_right h7 (by positivity)

end OMA.P_mo_129277

open scoped RealInnerProductSpace
open OMA.P_mo_129277 in
theorem OMA.solution : type_of% @OMA.S_mo_129277.main := by
  refine ⟨?_, ?_⟩
  · intro n A hs m M hm hmM hb r k
    set K := krylov A r k
    have hspec := spec A hs m M hb
    refine ⟨cg_exists A m hm (fun w => (hspec w).1) K r, gm_exists A K r, ?_⟩
    rintro xc xg ⟨hxcK, hxc⟩ ⟨hxgK, hxg⟩
    set rg := r - A xg with hrg
    set w := xg - xc with hwdef
    have hw : w ∈ K := K.sub_mem hxgK hxcK
    have hrc : r - A xc = rg + A w := by rw [hrg, hwdef, map_sub]; abel
    have o1 : ⟪rg, A w⟫ = 0 := gm_orth A K r xg hxgK hxg w hw
    have o2 : ⟪rg, w⟫ = -⟪A w, w⟫ := by
      have := hxc w hw; rw [hrc, inner_add_left] at this; linarith
    have hpw := (hspec w).1
    have hsp := (hspec w).2
    have hs0 : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
    refine ⟨hxg xc hxcK, ?_, ?_⟩
    · set R := ‖rg‖ ^ 2 with hR
      set q := ⟪A w, A w⟫ with hq
      set p := ⟪A w, w⟫ with hp
      set s := ⟪w, w⟫ with hsdef
      have hR0 : 0 ≤ R := by positivity
      have hq0 : 0 ≤ q := real_inner_self_nonneg
      have hrcn : ‖r - A xc‖ ^ 2 = R + q := by
        rw [hrc, norm_add_sq_real, o1, ← real_inner_self_eq_norm_sq (A w)]; ring
      -- Cauchy-Schwarz with u = q • w - p • A w
      have hcs := real_inner_mul_inner_self_le rg (q • w - p • A w)
      have i1 : ⟪rg, q • w - p • A w⟫ = -(q * p) := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, o1, o2]; ring
      have i2 : ⟪q • w - p • A w, q • w - p • A w⟫ = q ^ 2 * s - q * p ^ 2 := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm (A w) w]; simp only [hp, hq, hsdef]; ring
      rw [i1, i2, real_inner_self_eq_norm_sq, ← hR] at hcs
      have hmM0 : 0 < m * M := by nlinarith
      have main4 := alg m M R q p s hm hmM hR0 hq0 hs0 hpw hsp hcs
      have hsq := Real.sq_sqrt hmM0.le
      have hsq0 := Real.sqrt_nonneg (m * M)
      apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by linarith) (norm_nonneg rg))
        two_ne_zero).mp
      rw [mul_pow, mul_pow, mul_pow, hsq, hrcn, ← hR]
      linarith [main4]
    · intro sol hsol
      set e := sol - xc with he
      have hAe : A e = r - A xc := by rw [he, map_sub, hsol]
      have hcw : ⟪A e, w⟫ = 0 := by rw [hAe]; exact hxc w hw
      have hx : sol - xg = e - w := by rw [he, hwdef]; abel
      have expand : ⟪e - w, A (e - w)⟫ = ⟪e, A e⟫ - 2 * ⟪A e, w⟫ + ⟪A w, w⟫ := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hs e w,
          real_inner_comm (A e) w, real_inner_comm (A w) w]; ring
      show ⟪e, A e⟫ ≤ ⟪sol - xg, A (sol - xg)⟫
      rw [hx, expand, hcw]
      nlinarith [mul_nonneg hm.le hs0]
  · intro t ht
    have ht0 : 0 < t := by linarith
    have ht2 : 0 < t ^ 2 - 1 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold cgStep; field_simp; ring
    · intro a
      have h : residualSq t a - residualSq t (gmStep t) = (t ^ 2 + t ^ 4) * (a - gmStep t) ^ 2 := by
        unfold residualSq gmStep; field_simp; ring
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ t ^ 2 + t ^ 4) (sq_nonneg (a - gmStep t))]
    · have h : residualSq t (gmStep t) = (t ^ 2 - 1) ^ 2 / (t ^ 2 + 1) := by
        unfold residualSq gmStep; field_simp; ring
      rw [h]; positivity
    · unfold residualSq cgStep gmStep; field_simp; ring
    · have hc : energySq t (cgStep t) = (t ^ 2 - 1) ^ 2 / (2 * t ^ 2) := by
        unfold energySq cgStep; field_simp; ring
      have hg : energySq t (gmStep t) = (t ^ 2 - 1) ^ 2 * (t ^ 4 + 1) / (t ^ 2 * (t ^ 2 + 1) ^ 2) := by
        unfold energySq gmStep; field_simp; ring
      rw [hc, hg, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 < (t ^ 2 - 1) ^ 4 * t ^ 2 * 2 * t ^ 2 := by positivity
      nlinarith [h1]
