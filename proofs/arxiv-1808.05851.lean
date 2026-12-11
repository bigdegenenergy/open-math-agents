import OMAStatements.S_arxiv_1808_05851

open OMA.S_arxiv_1808_05851
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851.main := by
  classical
  intro K V _ _ _ _ p m _ _ hm ω _ hω
  let j : Fin m := ⟨0, hm⟩
  have constSum (v : V) : (∑ _i : Fin m, v) = (m : K) • v := by
    simp [Nat.cast_smul_eq_nsmul]
  constructor
  · intro h hd
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hc := (CharP.cast_eq_zero_iff K p m).2 hd
    have hs : (∑ _i : Fin m, v) = 0 := by rw [constSum, hc, zero_smul]
    have hz := h (fun _ => v) hs (fun y hy => by
      change (∑ i, ω v (y i)) = 0
      rw [← map_sum (ω v), hy, map_zero])
    exact hv (congrFun hz j)
  · intro hd x hx h
    have hc := (CharP.cast_eq_zero_iff K p m).not.mpr hd
    have he (i : Fin m) : x i = x j := by
      apply sub_eq_zero.mp
      apply hω.1
      intro v
      have hs (a : Fin m) : (∑ k : Fin m, if a = k then v else 0) = v := by
        simp
      have hb (a : Fin m) :
          (∑ k : Fin m, ω (x k) (if a = k then v else 0)) = ω (x a) v := by
        simp only [apply_ite, map_zero]
        simp
      let y : Fin m → V := fun k => (if i = k then v else 0) - (if j = k then v else 0)
      have hy : (∑ k, y k) = 0 := by
        dsimp [y]
        rw [Finset.sum_sub_distrib, hs, hs, sub_self]
      have hz := h y hy
      simp only [y, map_sub, Finset.sum_sub_distrib, hb] at hz
      simpa only [LinearMap.BilinForm.sub_left] using hz
    have hxj : x j = 0 := by
      rw [show x = fun _ => x j from funext he, constSum] at hx
      exact (smul_eq_zero.mp hx).resolve_left hc
    exact funext fun i => (he i).trans hxj
