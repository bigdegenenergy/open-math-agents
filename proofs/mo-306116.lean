import OMAStatements.S_mo_306116
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Finite

open OMA.S_mo_306116

namespace OMA.P_mo_306116

theorem constant_of_exact (g : smoothFunR4) (hg : g ∈ omega0R4) (x y : R4) :
    g.1 x = g.1 y := by
  obtain ⟨β, hβ, he⟩ := hg
  have hs : Differentiable ℝ g.1 := (show ContDiff ℝ ⊤ g.1 from g.2).differentiable (by simp)
  have hclosed : extDeriv (fun z : R4 => g.1 z • stdSympForm) = 0 := by
    rw [← he]
    exact extDeriv_extDeriv hβ le_top
  have hgrad (z : R4) : fderiv ℝ g.1 z = 0 := by
    let e (i : Fin 4) : R4 := Pi.single i 1
    have hformula (v : Fin 3 → R4) :
        ∑ j : Fin 3, (-1 : ℝ) ^ j.val *
          (stdSympForm (j.removeNth v) * fderiv ℝ g.1 z (v j)) = 0 := by
      have h := congrArg (fun F : R4 → R4 [⋀^Fin 3]→L[ℝ] ℝ => F z v) hclosed
      change extDeriv (fun t : R4 => g.1 t • stdSympForm) z v = 0 at h
      rw [extDeriv_apply ((hs z).smul_const stdSympForm)] at h
      simpa only [ContinuousAlternatingMap.smul_apply,
        fderiv_mul_const (hs z), ContinuousLinearMap.smul_apply, smul_eq_mul,
        zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    have hsymp (v : Fin 2 → R4) : stdSympForm v =
        (v 0 0 * v 1 1 - v 0 1 * v 1 0) + (v 0 2 * v 1 3 - v 0 3 * v 1 2) := rfl
    have hb (i : Fin 4) : fderiv ℝ g.1 z (e i) = 0 := by
      fin_cases i
      · simpa [Fin.sum_univ_three, Fin.removeNth, Fin.succAbove, hsymp, e,
          Pi.single_apply] using hformula ![e 0, e 2, e 3]
      · simpa [Fin.sum_univ_three, Fin.removeNth, Fin.succAbove, hsymp, e,
          Pi.single_apply] using hformula ![e 1, e 2, e 3]
      · simpa [Fin.sum_univ_three, Fin.removeNth, Fin.succAbove, hsymp, e,
          Pi.single_apply] using hformula ![e 2, e 0, e 1]
      · simpa [Fin.sum_univ_three, Fin.removeNth, Fin.succAbove, hsymp, e,
          Pi.single_apply] using hformula ![e 3, e 0, e 1]
    ext v
    have hv : (∑ i, v i • e i) = v := by
      simpa [e, ← Pi.single_smul', smul_eq_mul] using Finset.univ_sum_single v
    rw [← hv]
    simp [hb]
  exact congr_fun (eq_of_fderiv_eq hs (differentiable_const (g.1 y))
    (fun z => by simp [hgrad z]) y rfl) x

theorem quotient_infinite (hconst : ∀ g ∈ omega0R4, ∀ x y : R4, g.1 x = g.1 y) :
    ¬ Module.Finite ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) := by
  intro hfinite
  let f : Polynomial ℝ →ₗ[ℝ] smoothFunR4 :=
    { toFun := fun p => ⟨fun x => p.eval (x 0) * x 1, by
        change ContDiff ℝ ⊤ (fun x : R4 => p.eval (x 0) * x 1)
        have hp : ContDiff ℝ ⊤ (fun t : ℝ => p.eval t) := by
          simpa [Polynomial.aeval_def] using (Polynomial.contDiff_aeval (n := ⊤) (𝕜 := ℝ) p)
        exact (hp.comp (contDiff_apply ℝ ℝ 0)).mul (contDiff_apply ℝ ℝ 1)⟩
      map_add' := fun p q => Subtype.ext (funext fun x => by
        change (p + q).eval (x 0) * x 1 = p.eval (x 0) * x 1 + q.eval (x 0) * x 1
        rw [Polynomial.eval_add, add_mul])
      map_smul' := fun c p => Subtype.ext (funext fun x => by
        change (c • p).eval (x 0) * x 1 = c * (p.eval (x 0) * x 1)
        rw [Polynomial.eval_smul, smul_eq_mul, mul_assoc]) }
  let P := constSmoothFunR4 ⊔ omega0R4
  have hP : P ≤ constSmoothFunR4 := sup_le le_rfl hconst
  have hf : Function.Injective (P.mkQ.comp f) := by
    apply (injective_iff_map_eq_zero _).2
    intro p hp
    have hh : f p ∈ constSmoothFunR4 := hP ((Submodule.Quotient.mk_eq_zero P).mp hp)
    apply Polynomial.zero_of_eval_zero
    intro t
    have he := (show ∀ x y : R4, (f p).1 x = (f p).1 y from hh) ![t, 1, 0, 0] 0
    simpa [f] using he
  letI : Module.Finite ℝ (Polynomial ℝ) := Module.Finite.of_injective _ hf
  letI : Finite ℕ := (Polynomial.basisMonomials ℝ).linearIndependent.finite
  exact not_finite ℕ

end OMA.P_mo_306116

open OMA.P_mo_306116

theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  refine ⟨?_, constant_of_exact, quotient_infinite constant_of_exact⟩
  intro Ω _ _ d wedge hd2 hleib ω hω k
  let A := omegaSubmodule d wedge ω k
  let Z := omegaCocycles d wedge ω (k + 1)
  let K := LinearMap.ker (d (k + 1))
  let B := (omegaCoboundaries d wedge ω k).comap Z.subtype
  let C := (LinearMap.range (d k)).comap K.subtype
  have hex (a : Ω k) : d k a ∈ omegaSubmodule d wedge ω (k + 1) := by
    refine ⟨wedge a ω, ?_⟩
    simpa [hω] using (hleib k 2 a ω).symm
  let D : Ω k →ₗ[ℝ] Z := (d k).codRestrict Z fun a => ⟨hex a, hd2 k a⟩
  let J : Z →ₗ[ℝ] K := Z.inclusion (inf_le_right)
  have hD (a : Ω k) : D a ∈ B ↔ ∃ b ∈ A, d k b = d k a := Iff.rfl
  have hJ (a : Z) : J a ∈ C ↔ ∃ b, d k b = a.1 := Iff.rfl
  have hi : LinearMap.ker (d k) ⊔ A ≤ B.comap D := by
    apply sup_le
    · intro a ha
      exact (hD a).2 ⟨0, A.zero_mem, by rw [map_zero, LinearMap.mem_ker.mp ha]⟩
    · intro a ha
      exact (hD a).2 ⟨a, ha, rfl⟩
  have hj : B ≤ C.comap J := by
    rintro a ⟨b, _, hb⟩
    exact (hJ a).2 ⟨b, hb⟩
  let ι := Submodule.mapQ (LinearMap.ker (d k) ⊔ A) B D hi
  let π := Submodule.mapQ B C J hj
  refine ⟨fun a _ => hex a, ι, π, ?_, ?_, fun _ => rfl, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    intro ha
    obtain ⟨b, hb, he⟩ := (hD a).1 ((Submodule.Quotient.mk_eq_zero B).mp ha)
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker (d k) ⊔ A)).mpr (Submodule.mem_sup.mpr
      ⟨a - b, LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]), b, hb, sub_add_cancel _ _⟩)
  · ext q
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      rw [← hu]
      exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero C).mpr ((hJ (D b)).2 ⟨b, rfl⟩))
    · intro ha
      obtain ⟨b, hb⟩ := (hJ a).1 ((Submodule.Quotient.mk_eq_zero C).mp (LinearMap.mem_ker.mp ha))
      exact ⟨Submodule.Quotient.mk b, congrArg Submodule.Quotient.mk (Subtype.ext hb)⟩
  · intro c
    constructor
    · rintro ⟨q, rfl⟩ a ha
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hab : a - J b ∈ C := (Submodule.Quotient.eq C).mp ha
      obtain ⟨t, ht⟩ := (show ∃ t, d k t = a.1 - b.1 from hab)
      have hsum := (omegaSubmodule d wedge ω (k + 1)).add_mem (hex t) b.2.1
      change a.1 ∈ omegaSubmodule d wedge ω (k + 1)
      simpa [ht, sub_add_cancel] using hsum
    · intro hc
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact ⟨Submodule.Quotient.mk ⟨a.1, hc a rfl, a.2⟩, rfl⟩
