import OMAStatements.S_mo_231065
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_231065

namespace OMA.P_mo_231065

variable {K I : Type*} [Field K] {u v w : I → K}

theorem dep2_iff : LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a, b, hn, h⟩ i j
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        exact hn (by simp [ha, hb])
      have hv (r : I) : v r = 0 := by
        simpa [ha, hb] using h r
      simp [plucker2, hv]
    · apply (mul_eq_zero.mp (_ : a * plucker2 u v i j = 0)).resolve_left ha
      unfold plucker2
      linear_combination v j * h i - v i * h j
  · intro h
    classical
    by_cases hu : ∃ i, u i ≠ 0
    · obtain ⟨i, hi⟩ := hu
      refine ⟨v i, -u i, ?_, fun j => ?_⟩
      · intro he
        exact hi (by simpa using congrArg Prod.snd he)
      · have hij := h i j
        unfold plucker2 at hij
        linear_combination -hij
    · refine ⟨1, 0, by simp, fun i => ?_⟩
      have hi : u i = 0 := by
        by_contra hne
        exact hu ⟨i, hne⟩
      simp [hi]

theorem dep3_iff : LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a, b, c, hn, h⟩ i j k
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc : c ≠ 0 := by
          intro hc
          exact hn (by simp [ha, hb, hc])
        have hw (r : I) : w r = 0 := by
          simpa [ha, hb, hc] using h r
        simp [plucker3, hw]
      · apply (mul_eq_zero.mp (_ : b * plucker3 u v w i j k = 0)).resolve_left hb
        unfold plucker3
        linear_combination
          (u k * w j - u j * w k) * h i +
          (u i * w k - u k * w i) * h j +
          (u j * w i - u i * w j) * h k
    · apply (mul_eq_zero.mp (_ : a * plucker3 u v w i j k = 0)).resolve_left ha
      unfold plucker3
      linear_combination
        (v j * w k - v k * w j) * h i -
        (v i * w k - v k * w i) * h j +
        (v i * w j - v j * w i) * h k
  · intro h
    classical
    by_cases huv : ∀ i j : I, plucker2 u v i j = 0
    · obtain ⟨a, b, hn, hab⟩ := dep2_iff.mpr huv
      refine ⟨a, b, 0, ?_, fun i => by simpa using hab i⟩
      intro he
      exact hn (congrArg (fun p : K × K × K => (p.1, p.2.1)) he)
    · push_neg at huv
      obtain ⟨i, j, hij⟩ := huv
      refine ⟨v i * w j - v j * w i, w i * u j - w j * u i,
        plucker2 u v i j, ?_, fun k => ?_⟩
      · intro he
        exact hij (congrArg (fun p : K × K × K => p.2.2) he)
      · have hijk := h i j k
        unfold plucker2 plucker3 at *
        linear_combination hijk

end OMA.P_mo_231065

open OMA.P_mo_231065

theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I inst u v w
    refine ⟨dep2_iff, dep3_iff, fun huv => ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨a, b, hn, h⟩
      apply huv
      refine ⟨a + b, b, ?_, fun i => ?_⟩
      · intro he
        have hb : b = 0 := congrArg Prod.snd he
        have ha : a + b = 0 := congrArg Prod.fst he
        exact hn (by simp_all)
      · linear_combination h i
    · rintro ⟨a, b, hn, h⟩
      apply huv
      refine ⟨b, a + b, ?_, fun i => ?_⟩
      · intro he
        have hb : b = 0 := congrArg Prod.fst he
        have ha : a + b = 0 := congrArg Prod.snd he
        exact hn (by simp_all)
      · linear_combination h i
    · intro i j k
      unfold plucker3
      ring
  · intro K I inst u0 w v3 t i j k
    unfold plucker3
    ring
  · intro K I inst p0 w1 w2 q1 q2 ε lam i j k
    constructor <;> unfold plucker3 <;> ring
  · intro K I inst p0 w q t1 t2 t3 i j k
    unfold plucker3
    ring
