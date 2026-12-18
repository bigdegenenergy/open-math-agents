import OMAReductions.R_mo_421334_R2

/- Credit: @bigdegenenergy -/

open Matrix OMA.S_mo_421334
open scoped BigOperators

private lemma rayleigh_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.IsHermitian) (t : ℝ)
    (ht : ∀ i, h.eigenvalues i ≤ t) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ t * (v ⬝ᵥ v) := by
  let U := h.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  have hd : (diagonal (fun i => t - h.eigenvalues i)).PosSemidef :=
    PosSemidef.diagonal (fun i => sub_nonneg.mpr (ht i))
  have hc : C (diagonal (fun i => t - h.eigenvalues i)) = t • (1 : Matrix ι ι ℝ) - A := by
    have he : diagonal (fun i => t - h.eigenvalues i) =
        t • (1 : Matrix ι ι ℝ) - diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
      ext i l
      by_cases e : i = l <;> simp [e, RCLike.ofReal]
    rw [he, map_sub, map_smul, map_one]
    congr 1
    exact h.spectral_theorem.symm
  have hp : (t • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
    rw [← hc]
    exact hd.mul_mul_conjTranspose_same (U : Matrix ι ι ℝ)
  have hq := hp.dotProduct_mulVec_nonneg v
  have hs : star v = v := by ext i; exact star_trivial _
  rw [hs, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at hq
  exact sub_nonneg.mp hq

private lemma kernel_lt_of_gt (j n : ℕ) (hjn : j < n) (x y : Fin (2 ^ j))
    (hyx : y.val < x.val) : 0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
  have hne : x ≠ y := fun e => by cases e; exact (lt_irrefl _ hyx)
  let d : ℝ := (x.val : ℝ) - (y.val : ℝ)
  have hd0 : 0 < d := sub_pos.mpr (by exact_mod_cast hyx)
  have hdj : d < (2 : ℝ) ^ j := by
    have hx : (x.val : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast x.isLt
    have hy : 0 ≤ (y.val : ℝ) := by positivity
    dsimp [d]
    linarith
  have hdn : d < (2 : ℝ) ^ n := hdj.trans (pow_lt_pow_right₀ (by norm_num) hjn)
  have hpj : 0 < (2 : ℝ) ^ j := by positivity
  have hpn : 0 < (2 : ℝ) ^ n := by positivity
  have hpd : 0 < Real.pi * d := mul_pos Real.pi_pos hd0
  have hsin (m : ℕ) (hm : d < (2 : ℝ) ^ m) : 0 < Real.sin (Real.pi * d / (2 : ℝ) ^ m) := by
    have hm0 : 0 < (2 : ℝ) ^ m := by positivity
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos hpd hm0)
      ((div_lt_iff₀ hm0).mpr (mul_lt_mul_of_pos_left hm Real.pi_pos))
  have hden : (2 : ℝ) ^ n * Real.sin (Real.pi * d / (2 : ℝ) ^ n) < Real.pi * d := by
    have h := (lt_div_iff₀ hpn).mp (Real.sin_lt (div_pos hpd hpn))
    rwa [mul_comm] at h
  have hM : M₁ j x y = Real.sin (Real.pi * d / (2 : ℝ) ^ j) / (Real.pi * d) := by
    simp [M₁, hne, d]
  have hN : M₂ j n x y = Real.sin (Real.pi * d / (2 : ℝ) ^ j) /
      ((2 : ℝ) ^ n * Real.sin (Real.pi * d / (2 : ℝ) ^ n)) := by
    simp only [M₂, Matrix.of_apply, if_neg hne, ← show d = (x.val : ℝ) - (y.val : ℝ) from rfl]
    ring
  rw [hM, hN]
  exact ⟨div_pos (hsin j hdj) hpd,
    div_lt_div_of_pos_left (hsin j hdj) (mul_pos hpn (hsin n hdn)) hden⟩

private lemma strict_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : ∀ a : ι, ∃ b : ι, b ≠ a) {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card ι))
    (hk : k.val = 0) (hpos : ∀ x y, 0 < A x y) (hle : ∀ x y, A x y ≤ B x y)
    (hlt : ∀ x y, x ≠ y → A x y < B x y) : hA.eigenvalues₀ k < hB.eigenvalues₀ k := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let v : ι → ℝ := ⇑(hA.eigenvectorBasis (e k))
  let w : ι → ℝ := fun x => |v x|
  have hev : A *ᵥ v = hA.eigenvalues₀ k • v := by
    have he : hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
      change hA.eigenvalues₀ (e.symm (e k)) = _
      rw [Equiv.symm_apply_apply]
    simpa only [he] using hA.mulVec_eigenvectorBasis (e k)
  have hn : ∃ a, v a ≠ 0 := by
    by_contra! h
    have hz : hA.eigenvectorBasis (e k) = 0 := by
      apply PiLp.ext
      intro x
      exact h x
    have hh := hA.eigenvectorBasis.orthonormal.norm_eq_one (e k)
    simp [hz] at hh
  obtain ⟨a, ha⟩ := hn
  have hn' : ∃ b, b ≠ a ∧ v b ≠ 0 := by
    by_contra! h
    obtain ⟨b, hb⟩ := hι a
    have hx : (A *ᵥ v) b = 0 := by
      rw [hev, Pi.smul_apply, h b hb, smul_zero]
    change (∑ i, A b i * v i) = 0 at hx
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [h i hi, mul_zero]) (by simp)] at hx
    exact (mul_ne_zero (hpos b a).ne' ha) hx
  obtain ⟨b, hb, hb'⟩ := hn'
  have hprod (x y : ι) : v x * (A x y * v y) ≤ w x * (A x y * w y) := by
    calc
      _ = (v x * v y) * A x y := by ring
      _ ≤ |v x * v y| * A x y := mul_le_mul_of_nonneg_right (le_abs_self _) (hpos x y).le
      _ = _ := by dsimp [w]; rw [abs_mul]; ring
  have hq : v ⬝ᵥ (A *ᵥ v) < w ⬝ᵥ (B *ᵥ w) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hterm (x y : ι) : v x * (A x y * v y) ≤ w x * (B x y * w y) :=
      (hprod x y).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hle x y) (abs_nonneg _)) (abs_nonneg _))
    refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => hterm x y) ⟨b, by simp, ?_⟩
    refine Finset.sum_lt_sum (fun y _ => hterm b y) ⟨a, by simp, ?_⟩
    exact (hprod b a).trans_lt (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (hlt b a hb) (abs_pos.mpr ha)) (abs_pos.mpr hb'))
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [dotProduct, w, ← abs_mul]
    exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (mul_self_nonneg (v x))
  have hu := rayleigh_bound hB (hB.eigenvalues₀ k) (fun i =>
    hB.eigenvalues₀_antitone (show k ≤ e.symm i from hk.trans_le (Nat.zero_le _))) w
  rw [hev, dotProduct_smul, smul_eq_mul, ← hw] at hq
  have hn0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  by_contra! hf
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hf hn0)) (hq.trans_le hu)

theorem OMA.solution : OMA.R_mo_421334_R2.H1 := by
  intro j n hj hjn h₁ h₂ k hk
  have hn : 1 < (2 : ℕ) ^ j := by
    simpa using (pow_lt_pow_right₀ (a := (2 : ℕ)) (by decide) (show 0 < j by omega))
  have hι (a : Fin (2 ^ j)) : ∃ b : Fin (2 ^ j), b ≠ a := by
    let z : Fin (2 ^ j) := ⟨0, by omega⟩
    let o : Fin (2 ^ j) := ⟨1, hn⟩
    by_cases ha : z = a
    · refine ⟨o, ?_⟩
      rw [← ha]
      intro hz
      have hh : (1 : ℕ) = 0 := congrArg Fin.val hz
      omega
    · exact ⟨z, ha⟩
  have ho (x y : Fin (2 ^ j)) (hne : x ≠ y) :
      0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hh := kernel_lt_of_gt j n hjn y x hxy
      rw [show M₁ j y x = M₁ j x y by simpa using h₁.apply x y,
        show M₂ j n y x = M₂ j n x y by simpa using h₂.apply x y] at hh
      exact hh
    · exact kernel_lt_of_gt j n hjn x y hyx
  have hd (x : Fin (2 ^ j)) : M₁ j x x = M₂ j n x x := by simp [M₁, M₂]
  refine strict_comparison hι h₁ h₂ k hk (fun x y => ?_) (fun x y => ?_) (fun x y h => (ho x y h).2)
  · by_cases h : x = y
    · subst y
      simp [M₁]
    · exact (ho x y h).1
  · by_cases h : x = y
    · subst y
      exact (hd x).le
    · exact (ho x y h).2.le
