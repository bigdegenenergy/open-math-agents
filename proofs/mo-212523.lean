import OMAStatements.S_mo_212523

open OMA.S_mo_212523

namespace OMA.P_mo_212523

lemma split_sum (N : ℤ) (hn : 0 ≤ N) (f : ℤ → ℂ) :
    (∑ m ∈ Finset.Icc (-N) N, f m) =
      f 0 + ∑ m ∈ Finset.Icc 1 N, (f m + f (-m)) := by
  let s : Finset ℤ := Finset.Icc 1 N
  have he : Finset.Icc (-N) N = insert 0 (s ∪ s.image fun m => -m) := by
    ext m
    simp only [s, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hm
      by_cases h0 : m = 0
      · exact Or.inl h0
      · by_cases hp : 0 < m
        · exact Or.inr (Or.inl ⟨by omega, hm.2⟩)
        · exact Or.inr (Or.inr ⟨-m, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | hm | ⟨x, hx, rfl⟩) <;> omega
  have hz : (0 : ℤ) ∉ s ∪ s.image (fun m => -m) := by
    simp [s, Finset.mem_image]
  have hd : Disjoint s (s.image fun m => -m) := by
    rw [Finset.disjoint_left]
    intro m hm hi
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hi
    have h1 := Finset.mem_Icc.mp hm
    have h2 := Finset.mem_Icc.mp hx
    omega
  have hinj : ∀ x ∈ s, ∀ y ∈ s, -x = -y → x = y := by
    intros
    omega
  rw [he, Finset.sum_insert hz, Finset.sum_union hd, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]

end OMA.P_mo_212523

theorem OMA.solution : type_of% @OMA.S_mo_212523.main := by
  intro nmax U P a b hP hC hU hZ φ
  simp only [Complex.ofReal_sum, Complex.ofReal_add]
  apply Finset.sum_congr rfl
  intro n hn
  let f : ℤ → ℂ := fun m =>
    U n m * (P n m : ℂ) * Complex.exp (((m : ℝ) * φ : ℝ) * Complex.I)
  change (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f m) = _
  rw [OMA.P_mo_212523.split_sum _ (by positivity)]
  have hzero : f 0 = ((a n 0 * P n 0 : ℝ) : ℂ) := by
    simp [f, hZ]
  rw [hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  dsimp [f]
  rw [hC n m, hP n m, hU n m hm1]
  simp only [Int.cast_neg, neg_mul, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;>
    simp only [Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring
