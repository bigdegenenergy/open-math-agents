import OMAStatements.S_mo_323762

open OMA.S_mo_323762

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323762.main) := by
  rintro ⟨W, ringW, nontrivialW, x, d, A, gradedA, w, hcomm, hx, hd, hw⟩
  letI : Ring W := ringW
  letI : Nontrivial W := nontrivialW
  letI : GradedRing A := gradedA
  have hdx : d * x ∈ A w := by
    simpa only [add_zero] using SetLike.mul_mem_graded hd hx
  have hxd : x * d ∈ A w := by
    simpa only [zero_add] using SetLike.mul_mem_graded hx hd
  have h₁ : (1 : W) ∈ A w := hcomm ▸ (A w).sub_mem hdx hxd
  exact hw (DirectSum.degree_eq_of_mem_mem A h₁ (SetLike.one_mem_graded A) one_ne_zero)
