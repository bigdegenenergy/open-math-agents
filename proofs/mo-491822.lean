import OMAStatements.S_mo_491822

open OMA.S_mo_491822

theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq _ _ τ hreal him Φ hext hcentral hpos
  let z : ℂ := τ ⟨q, hq⟩
  have hreal' : 0 < z.re := hreal
  have him' : z.im = 0 := him
  have hne : z ≠ 0 := by
    intro hz
    simpa [hz] using hreal'
  have hinv_re : 0 ≤ z⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg (le_of_lt hreal') (Complex.normSq_nonneg z)
  have hinv_im : z⁻¹.im = 0 := by rw [Complex.inv_im, him', neg_zero, zero_div]
  have hqval : Φ q = z := hext ⟨q, hq⟩
  refine ⟨z⁻¹ • Φ, ?_, ?_, ?_, ?_⟩
  · change z⁻¹ * Φ q = 1
    rw [hqval, inv_mul_cancel₀ hne]
  · intro a _ _
    change z⁻¹ * Φ a = z⁻¹ * τ a
    rw [hext a]
  · intro a ha _ _ T _ _
    change z⁻¹ * Φ (a * T) = z⁻¹ * Φ (T * a)
    rw [hcentral a ha T]
  · intro T
    obtain ⟨hre, himT⟩ := hpos T
    change 0 ≤ (z⁻¹ * Φ (star T * T)).re ∧ (z⁻¹ * Φ (star T * T)).im = 0
    constructor
    · simpa [Complex.mul_re, hinv_im] using mul_nonneg hinv_re hre
    · simp [Complex.mul_im, himT, hinv_im]
