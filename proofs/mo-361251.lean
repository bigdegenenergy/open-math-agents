import OMAStatements.S_mo_361251

open OMA.S_mo_361251
open Polynomial

namespace OMA.P_mo_361251

lemma quadratic_discr (p : ℤ[X]) (hp : p.Monic) (hd : p.natDegree = 2) :
    p.discr = p.coeff 1 ^ 2 - 4 * p.coeff 0 := by
  have hdegree : p.degree = 2 := by
    rw [← Nat.cast_two, degree_eq_iff_natDegree_eq_of_pos (by decide)]
    exact hd
  have hlead : p.coeff 2 = 1 := hd ▸ (coeff_natDegree.trans hp)
  rw [discr_of_degree_eq_two hdegree, hlead, mul_one]

lemma odd_square (a : ℤ) (ha : a % 2 = 1) : a ^ 2 ≡ 1 [ZMOD 8] := by
  rw [Int.modEq_iff_dvd]
  have h : a = 4 * (a / 4) + 1 ∨ a = 4 * (a / 4) + 3 := by omega
  generalize a / 4 = k at h
  rcases h with rfl | rfl
  · exact ⟨-2 * k ^ 2 - k, by ring⟩
  · exact ⟨-2 * k ^ 2 - 3 * k - 1, by ring⟩

end OMA.P_mo_361251

open OMA.P_mo_361251

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hc (i : ℕ) : f.coeff i ≡ g.coeff i [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    simpa only [coeff_map, Int.coe_castRingHom] using
      congrArg (fun p : (ZMod 2)[X] => p.coeff i) hmap
  rw [quadratic_discr f hf hfd, Int.odd_iff] at hodd
  have hfOdd : f.coeff 1 % 2 = 1 := by
    by_contra hn
    have hz : f.coeff 1 % 2 = 0 := by omega
    rw [Int.sub_emod, Int.mul_emod 4 (f.coeff 0), pow_two,
      Int.mul_emod (f.coeff 1) (f.coeff 1), hz] at hodd
    norm_num at hodd
  have hgOdd : g.coeff 1 % 2 = 1 := (hc 1).eq.symm.trans hfOdd
  rw [quadratic_discr f hf hfd, quadratic_discr g hg hgd]
  exact ((odd_square _ hfOdd).trans (odd_square _ hgOdd).symm).sub
    ((hc 0).mul_left' (c := 4))
