import OMAStatements.S_mo_57629
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_57629

theorem OMA.solution : type_of% @OMA.S_mo_57629.main := by
  intro n hn A
  classical
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  let fiber (j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => σ i = j
  have same (j k : Fin n) : (fiber j).card = (fiber k).card := by
    refine Finset.card_equiv ((Equiv.refl (Fin n)).equivCongr (Equiv.swap j k)) ?_
    intro σ
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.equivCongr_apply_apply, Equiv.refl_symm, Equiv.refl_apply]
    have hswap : (Equiv.swap j k) (σ i) = (Equiv.swap j k) j ↔ σ i = j :=
      (Equiv.swap j k).injective.eq_iff
    simpa only [Equiv.swap_apply_left] using hswap.symm
  have total : n.factorial = ∑ j : Fin n, (fiber j).card := by
    calc
      n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by
        rw [Fintype.card_perm, Fintype.card_fin]
      _ = _ := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ i)
        (fun _ _ => Finset.mem_univ _)
  have count (j : Fin n) : (fiber j).card = (n - 1).factorial := by
    have hmul : n.factorial = n * (fiber j).card := by
      rw [total]
      simp only [fun k : Fin n => same k j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Nat.nsmul_eq_mul]
    have hfac : n.factorial = n * (n - 1).factorial := by
      simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)
    exact Nat.eq_of_mul_eq_mul_left hn (hmul.symm.trans hfac)
  rw [← Finset.sum_fiberwise' Finset.univ (fun σ : Equiv.Perm (Fin n) => σ i) (A i),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  change (∑ _σ ∈ fiber j, A i j) = _
  rw [Finset.sum_const, count, nsmul_eq_mul]
