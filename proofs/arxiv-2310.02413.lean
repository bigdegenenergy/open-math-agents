import OMAStatements.S_arxiv_2310_02413

open OMA.S_arxiv_2310_02413
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02413.main := by
  intro r hr s x₀ hdvd hsq
  have hr0 : r ≠ 0 := by omega
  have hp : Prime (X - C x₀) := prime_X_sub_C x₀
  let I : Ideal (Polynomial ℂ) := Ideal.span {X - C x₀}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hs : s ∈ I := Ideal.mem_span_singleton.2 hdvd
  let f : Polynomial (Polynomial ℂ) := X ^ r - C s
  have hm : f.Monic := monic_X_pow_sub_C s hr0
  have hdeg : f.natDegree = r := natDegree_X_pow_sub_C
  have hcoeff : ∀ n < r, f.coeff n = -(if n = 0 then s else 0) := by
    intro n hn
    simp [f, coeff_sub, coeff_X_pow, coeff_C, Nat.ne_of_lt hn]
  have he : f.IsEisensteinAt I := by
    apply hm.isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro n hn
      rw [hdeg] at hn
      rw [hcoeff n hn]
      split_ifs
      · exact I.neg_mem hs
      · simp
    · have hrpos : 0 < r := by omega
      rw [hcoeff 0 hrpos, if_pos rfl, Ideal.neg_mem_iff]
      change s ∉ (Ideal.span ({X - C x₀} : Set (Polynomial ℂ))) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hsq
  exact he.irreducible hI hm.isPrimitive (by rw [hdeg]; omega)
