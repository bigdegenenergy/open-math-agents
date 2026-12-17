import OMAStatements.S_mo_438009

open OMA.S_mo_438009
open Filter
open scoped UpperHalfPlane Topology

namespace OMA.P_mo_438009

lemma wp_shift (τ σ : ℍ) (k : ℤ) (h : (σ : ℂ) = (τ : ℂ) + k) (z : ℂ) :
    wp σ z = wp τ z := by
  have hl : (periods σ).lattice = (periods τ).lattice := by
    ext w
    simp only [PeriodPair.mem_lattice]
    change (∃ m n : ℤ, (m : ℂ) * (σ : ℂ) + (n : ℂ) * 1 = w) ↔
      (∃ m n : ℤ, (m : ℂ) * (τ : ℂ) + (n : ℂ) * 1 = w)
    rw [h]
    constructor
    · rintro ⟨m, n, hm⟩
      refine ⟨m, m * k + n, ?_⟩
      push_cast
      linear_combination hm
    · rintro ⟨m, n, hm⟩
      refine ⟨m, n - m * k, ?_⟩
      push_cast
      linear_combination hm
  unfold wp PeriodPair.weierstrassP
  rw [hl]

lemma wp_upper_shift (hp : 0 < (2 : ℕ)) (τ : ℍ) (r k : ℤ) (z : ℂ) :
    wp (upper 2 hp (r + 2 * k) τ) z = wp (upper 2 hp r τ) z := by
  apply wp_shift _ _ k
  change ((τ : ℂ) + (↑(r + 2 * k) : ℂ)) / 2 = ((τ : ℂ) + (r : ℂ)) / 2 + k
  push_cast
  ring

lemma point_zero (N : ℕ) (b : ℤ) (τ : ℍ) :
    torsionPoint N 0 b τ = (b : ℂ) / N := by
  simp [torsionPoint]

lemma infinity_two (hp : 0 < (2 : ℕ)) {N : ℕ} (hN : 0 < N) (b : ℤ) (τ : ℍ) :
    let x := scale 2 hp τ
    wp x (torsionPoint N
      (0 * Nat.gcdA 2 (N ^ 2) + b * N * -Nat.gcdB 2 (N ^ 2))
      (0 * N + b * 2) x) = wp x (2 * ((b : ℂ) / N)) := by
  dsimp only
  let x := scale 2 hp τ
  let k : ℤ := b * -Nat.gcdB 2 (N ^ 2)
  have hcast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he :
      torsionPoint N (0 * Nat.gcdA 2 (N ^ 2) + b * N * -Nat.gcdB 2 (N ^ 2))
        (0 * N + b * 2) x = 2 * ((b : ℂ) / N) + (k : ℂ) * (x : ℂ) := by
    simp only [torsionPoint, zero_mul, zero_add, k]
    push_cast
    field_simp
    ring
  have hk : (k : ℂ) * (x : ℂ) ∈ (periods x).lattice :=
    PeriodPair.mem_lattice.mpr ⟨k, 0, by simp [periods]⟩
  change wp x _ = wp x _
  rw [he]
  exact (periods x).weierstrassP_add_coe _ ⟨_, hk⟩

lemma hecke_two (hp : 0 < (2 : ℕ)) {N : ℕ} (hN : 0 < N) (b : ℤ) (τ : ℍ) :
    heckeValue 2 hp N 0 b τ =
      (wp (upper 2 hp 0 τ) ((b : ℂ) / N) +
        wp (upper 2 hp (N : ℤ) τ) ((b : ℂ) / N)) / 2 +
      if 2 ∣ N then 0 else 2 * wp (scale 2 hp τ) (2 * ((b : ℂ) / N)) := by
  simp only [heckeValue, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, Nat.cast_ofNat, point_zero]
  split_ifs
  · rfl
  · rw [infinity_two hp hN]

lemma recip_not_mem (τ : ℍ) {N : ℕ} (hN : 1 < N) :
    (1 : ℂ) / (N : ℂ) ∉ (periods τ).lattice := by
  intro h
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp h
  change (m : ℂ) * (τ : ℂ) + (n : ℂ) * 1 = 1 / (N : ℂ) at he
  have hi := congrArg Complex.im he
  simp only [mul_one, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.div_natCast_im, Complex.one_im, zero_div] at hi
  have hm : m = 0 := by
    exact_mod_cast (mul_eq_zero.mp hi).resolve_right τ.im_pos.ne'
  subst m
  have hr := congrArg Complex.re he
  simp at hr
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hlt : (1 : ℝ) / (N : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hN)
  have hr' : (n : ℝ) = 1 / (N : ℝ) := by simpa [one_div] using hr
  rw [← hr'] at hpos hlt
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hpos
  have hnlt : n < (1 : ℤ) := by exact_mod_cast hlt
  omega

lemma wp_pole_limit (τ : ℍ) (f : ℕ → ℂ) (hf : Tendsto f atTop (𝓝 0))
    (hn : ∀ n, f n ≠ 0) :
    Tendsto (fun n => (f n) ^ 2 * wp τ (f n)) atTop (𝓝 1) := by
  let L := periods τ
  have hc := (L.analyticAt_weierstrassPExcept 0).continuousAt.tendsto.comp hf
  have ht := ((hf.pow 2).mul hc).add (tendsto_const_nhds (x := (1 : ℂ)))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at ht
  refine ht.congr fun n => ?_
  symm
  simpa [hn n, wp, L] using
    L.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem L.lattice) (f n)

lemma incompatible (hp : 0 < (2 : ℕ)) (τ : ℍ)
    (F : ℍ → ℂ → ℂ)
    (hF : ∀ (N : ℕ) (a b : ℤ) (t : ℍ), 0 < N →
      torsionPoint N a b t ∉ (periods t).lattice →
      F t (torsionPoint N a b t) = heckeValue 2 hp N a b t) : False := by
  let z : ℕ → ℂ := fun n => (1 : ℂ) / ((2 * n + 3 : ℕ) : ℂ)
  have hz (n : ℕ) : z n ≠ 0 := by
    dsimp [z]
    exact div_ne_zero one_ne_zero (by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega))
  have htReal : Tendsto (fun n : ℕ => (2 : ℝ) * n + 3) atTop atTop :=
    tendsto_atTop_mono
      (fun n => by have hn : (0 : ℝ) ≤ n := by positivity
                   linarith)
      tendsto_natCast_atTop_atTop
  have ht : Tendsto z atTop (𝓝 0) := by
    simpa [z, one_div, Nat.cast_add, Nat.cast_mul] using
      (tendsto_inv_atTop_zero.comp htReal).ofReal
  have htwice : Tendsto (fun n => 2 * z n) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 : ℂ)
  have hrel (n : ℕ) :
      (z n) ^ 2 * wp (upper 2 hp 1 τ) (z n) -
        (z n) ^ 2 * wp (upper 2 hp 0 τ) (z n) +
        (2 * z n) ^ 2 * wp (scale 2 hp τ) (2 * z n) = 0 := by
    let N : ℕ := 2 * n + 3
    have hN : 1 < N := by dsimp [N]; omega
    have hd : ¬ 2 ∣ N := by dsimp [N]; omega
    have hd' : 2 ∣ 2 * N := dvd_mul_right 2 N
    have harg : (2 : ℂ) / ((2 * N : ℕ) : ℂ) = z n := by
      change (2 : ℂ) / ((2 * N : ℕ) : ℂ) = 1 / (N : ℂ)
      push_cast
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp
    have hnot : z n ∉ (periods τ).lattice := recip_not_mem τ hN
    have h₁ := hF N 0 1 τ (by omega) (by simpa [point_zero, z, N] using hnot)
    have h₂ := hF (2 * N) 0 2 τ (by omega) (by
      rw [point_zero, show ((2 : ℤ) : ℂ) = 2 by norm_num, harg]
      exact hnot)
    rw [hecke_two hp (by omega), if_neg hd] at h₁
    rw [hecke_two hp (by omega), if_pos hd'] at h₂
    simp only [point_zero, Int.cast_one, Int.cast_ofNat, harg] at h₁ h₂
    change F τ (z n) = _ at h₂
    have hLow : (N : ℤ) = 1 + 2 * ((n : ℤ) + 1) := by push_cast [N]; ring
    have hHigh : (↑(2 * N : ℕ) : ℤ) = 0 + 2 * (N : ℤ) := by push_cast; ring
    rw [hLow, wp_upper_shift] at h₁
    rw [hHigh, wp_upper_shift] at h₂
    have he := h₂.symm.trans h₁
    change (_ + _) / 2 + 0 = (_ + _) / 2 + 2 * wp (scale 2 hp τ) (2 * z n) at he
    linear_combination -(2 * (z n) ^ 2) * he
  have hlim :=
    ((wp_pole_limit (upper 2 hp 1 τ) z ht hz).sub
      (wp_pole_limit (upper 2 hp 0 τ) z ht hz)).add
      (wp_pole_limit (scale 2 hp τ) (fun n => 2 * z n) htwice
        (fun n => mul_ne_zero (by norm_num) (hz n)))
  simp only [sub_self, zero_add] at hlim
  have hzero : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 1) :=
    hlim.congr hrel
  exact one_ne_zero (tendsto_nhds_unique hzero tendsto_const_nhds)

end OMA.P_mo_438009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438009.main) := by
  intro h
  have hp : Nat.Prime 2 := Nat.prime_two
  obtain ⟨F, hF⟩ := h 2 hp
  exact OMA.P_mo_438009.incompatible hp.pos ⟨Complex.I, by norm_num⟩ F hF
