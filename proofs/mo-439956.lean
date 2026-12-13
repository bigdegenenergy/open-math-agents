import OMAStatements.S_mo_439956
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Torsion.Free

open OMA.S_mo_439956

theorem OMA.solution : type_of% @OMA.S_mo_439956.main := by
  intro cross conjVec dot cliff
  have hindex (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  have hsquare : ∀ v ψ, cliff v (cliff v ψ) = (-(dot (conjVec v) v)) • ψ := by
    rintro v ⟨⟨a, b⟩, ⟨c, d⟩⟩
    apply Prod.ext <;> apply Prod.ext
    · simp only [cliff, dot, conjVec, cross, Prod.smul_def, smul_eq_mul]
      ring
    · funext i
      rcases hindex i with rfl | rfl | rfl <;>
        simp only [cliff, dot, conjVec, cross, Prod.smul_def, Pi.smul_apply, smul_eq_mul] <;>
        ring
    · funext i
      rcases hindex i with rfl | rfl | rfl <;>
        simp only [cliff, dot, conjVec, cross, Prod.smul_def, Pi.smul_apply, smul_eq_mul] <;>
        ring
    · simp only [cliff, dot, conjVec, cross, Prod.smul_def, smul_eq_mul]
      ring
  have hswap : ∀ v p m, (cliff v (p, 0)).1 = 0 ∧ (cliff v (0, m)).2 = 0 := by
    rintro v ⟨a, b⟩ ⟨c, d⟩
    constructor <;> apply Prod.ext
    · simp [cliff, dot]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · simp [cliff, dot]
  refine ⟨hsquare, hswap, ?_, ?_⟩
  · intro A
    exact (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
  · rintro D lam ⟨p, m⟩ hlam hψ hplus hminus hkill
    let e : Fin 3 → ℂ := fun _ => 1
    have hnorm : -(dot (conjVec e) e) ≠ 0 := by
      norm_num [dot, conjVec, e, star_one]
    have hcliffzero : cliff e 0 = 0 :=
      Prod.ext (hswap e 0 0).1 (hswap e 0 0).2
    have hvanish : cliff e (p, m) = 0 → (p, m) = 0 := by
      intro hc
      have h := hsquare e (p, m)
      rw [hc, hcliffzero] at h
      exact (smul_eq_zero_iff_right hnorm).mp h.symm
    constructor
    · intro hp
      apply hψ
      apply hvanish
      change p = 0 at hp
      subst p
      refine Prod.ext ?_ (hswap e 0 m).2
      have h := hminus e m
      rw [hkill e] at h
      exact (smul_eq_zero_iff_right hlam).mp h
    · intro hm
      apply hψ
      apply hvanish
      change m = 0 at hm
      subst m
      refine Prod.ext (hswap e p 0).1 ?_
      have h := hplus e p
      rw [hkill e] at h
      exact (smul_eq_zero_iff_right hlam).mp h
