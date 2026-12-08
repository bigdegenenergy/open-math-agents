import OMAStatements.S_mo_96267

open OMA.S_mo_96267

private theorem gain_id (k c s : ℝ) (hs : c^2+s^2=1) :
    gainSquared k c s - 1 = k*(1-c)*(k*(2+3*(1-c))-2*(1-c)) := by
  have h : s^2 = 1-c^2 := by linarith
  unfold gainSquared
  rw [h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_96267.main := by
  refine ⟨?_, ?_, gain_id, ?_, ?_, ?_, ?_⟩
  · intro u J p v h
    exact h.hasLineDerivAt v
  · intro a b c d
    constructor
    · intro h
      have h1 := h (1, 0)
      have h2 := h (0, 1)
      have ha := congrArg Prod.fst h1
      have hc := congrArg Prod.snd h1
      have hb := congrArg Prod.fst h2
      have hd := congrArg Prod.snd h2
      simp [jacobianApply, determinantApply] at ha hb hc hd
      subst b
      subst c
      simp at ha hd
      have hd' : d = a := hd.trans ha.symm
      subst d
      have hh : a*(a-1)=0 := by nlinarith
      rcases mul_eq_zero.mp hh with h0 | h1
      · left
        simp [h0]
      · have h' : a = 1 := by linarith
        right
        simp [h']
    · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) v <;>
        simp [jacobianApply, determinantApply]
  · intro k c s hk hc hs
    have hkc : 0 < k*(1-c) := mul_pos hk (sub_pos.mpr hc)
    have hd : 0 < 2+3*(1-c) := by linarith
    have hg := gain_id k c s hs
    have hiff : gainSquared k c s ≤ 1 ↔ k*(2+3*(1-c))-2*(1-c) ≤ 0 := by
      constructor
      · intro h
        have hh : k*(1-c)*(k*(2+3*(1-c))-2*(1-c)) ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hh hkc
      · intro h
        have hh := mul_nonpos_of_nonneg_of_nonpos hkc.le h
        linarith
    rw [hiff, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  · intro k η hk hη
    let t := min (η/2) (min 1 (k/2))
    have ht : 0 < t := by
      dsimp [t]
      exact lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have htη : t ≤ η/2 := min_le_left _ _
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htk : t ≤ k/2 := (min_le_right _ _).trans (min_le_right _ _)
    let c := 1-t
    have hc : 0 ≤ 1-c^2 := by
      dsimp [c]
      nlinarith [mul_nonneg ht.le (show 0 ≤ 2-t by linarith)]
    let s := Real.sqrt (1-c^2)
    have hs : c^2+s^2=1 := by
      dsimp [s]
      rw [Real.sq_sqrt hc]
      ring
    have hct : 1-c=t := by dsimp [c]; ring
    refine ⟨c,s,hs,by rw [hct]; exact ht,by rw [hct]; linarith,?_⟩
    have hg := gain_id k c s hs
    rw [hct] at hg
    have hp : 0 < k*(2+3*t)-2*t := by
      nlinarith [mul_nonneg hk.le ht.le]
    have := mul_pos (mul_pos hk ht) hp
    linarith
  · intro a b center x y lo hi ha hb hab hlc hch hlx hxh hly hyh
    have h : 0 ≤ 1-a-b := by linarith
    unfold firstOrder
    constructor
    · nlinarith [mul_nonneg h (sub_nonneg.mpr hlc),
        mul_nonneg ha (sub_nonneg.mpr hlx), mul_nonneg hb (sub_nonneg.mpr hly)]
    · nlinarith [mul_nonneg h (sub_nonneg.mpr hch),
        mul_nonneg ha (sub_nonneg.mpr hxh), mul_nonneg hb (sub_nonneg.mpr hyh)]
  · intro n w e q h
    dsimp
    have heq : energyAlong w e q h - energyAlong w e q 0 =
        h*(2*(∑ i, w i*e i*q i)+h*(∑ i, w i*(q i)^2)) := by
      unfold energyAlong
      rw [← Finset.sum_sub_distrib]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    refine ⟨heq, ?_⟩
    intro hh hB
    rw [lt_div_iff₀ hB]
    constructor
    · intro hE
      have hneg : h*(2*(∑ i, w i*e i*q i)+h*(∑ i, w i*(q i)^2)) < 0 := by linarith
      have := neg_of_mul_neg_right hneg hh.le
      linarith
    · intro hA
      have hneg : 2*(∑ i, w i*e i*q i)+h*(∑ i, w i*(q i)^2) < 0 := by linarith
      have := mul_neg_of_pos_of_neg hh hneg
      linarith
