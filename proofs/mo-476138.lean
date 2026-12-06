import OMAStatements.S_mo_476138

open OMA.S_mo_476138
open MeasureTheory

namespace OMA.P_mo_476138

theorem shift_add (n m : ℤ) (x : Base) :
    shift (n + m) x = shift n (shift m x) := by
  simp [shift, Int.cast_add, add_assoc]

theorem shift_pres (n : ℤ) :
    MeasurePreserving (shift n) (Measure.count : Measure Base) Measure.count := by
  have hm : Measurable (shift n) := measurable_of_countable _
  refine ⟨hm, ?_⟩
  have hinv (x : Base) : shift (-n) (shift n x) = x := by
    rw [← shift_add, neg_add_cancel]
    simp [shift]
  have hinj : Function.Injective (shift n) := by
    intro x y h
    simpa only [hinv] using congrArg (shift (-n)) h
  have hsurj : Function.Surjective (shift n) := by
    intro x
    refine ⟨shift (-n) x, ?_⟩
    rw [← shift_add, add_neg_cancel]
    simp [shift]
  ext s hs
  rw [Measure.map_apply hm hs, ← Measure.count_injective_image hinj,
    Set.image_preimage_eq s hsurj]

def potential (x : Base) : ℝ := if x.1 = 0 then 0 else 1

def firstC (n : ℤ) (x : Base) : ℝ := potential (shift n x) - potential x

def secondC (n : ℤ) (_ : Base) : ℝ := n

def eqv : (Base × ℝ) ≃ (Base × ℝ) where
  toFun x := (x.1, potential x.1 + x.2)
  invFun x := (x.1, x.2 - potential x.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  right_inv x := by
    apply Prod.ext
    · rfl
    · dsimp
      ring

end OMA.P_mo_476138

open OMA.P_mo_476138

theorem OMA.solution : type_of% @OMA.S_mo_476138.main := by
  refine ⟨shift_pres, firstC, secondC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m x
    simp only [firstC, shift_add]
    ring
  · intro n m x
    simp [secondC, Int.cast_add]
  · intro h
    have he := congrFun (congrFun h (1 : ℤ)) ((0 : ZMod 2), false)
    have hn : (1 : ZMod 2) ≠ 0 := by decide
    norm_num [firstC, potential, shift, hn] at he
  · intro h
    have he := congrFun (congrFun h (1 : ℤ)) ((0 : ZMod 2), false)
    norm_num [secondC] at he
  · refine ⟨eqv, ?_, ?_, ?_⟩
    · change Measurable (fun x : Base × ℝ => (x.1, potential x.1 + x.2))
      exact measurable_fst.prodMk ((measurable_of_countable potential).comp measurable_fst |>.add measurable_snd)
    · change Measurable (fun x : Base × ℝ => (x.1, x.2 - potential x.1))
      exact measurable_fst.prodMk (measurable_snd.sub ((measurable_of_countable potential).comp measurable_fst))
    · intro n x
      apply Prod.ext
      · rfl
      · change potential (shift n x.1) + (0 + x.2) =
          (potential (shift n x.1) - potential x.1) + (potential x.1 + x.2)
        ring
  · rintro ⟨e, he⟩
    let x : Base × ℝ := ((0, false), 0)
    have hz : ((2 : ℤ) : ZMod 2) = 0 := by decide
    have hf : skew 0 2 x = x := by
      change (((↑(2 : ℤ) : ZMod 2) + x.1.1, x.1.2), (0 : ℝ) + x.2) = x
      rw [hz]
      simp
    have hh := he 2 x
    rw [hf] at hh
    have hh2 := congrArg Prod.snd hh
    change (e x).2 = (↑(2 : ℤ) : ℝ) + (e x).2 at hh2
    norm_num at hh2 <;> linarith
  · intro F h n x
    exact ⟨h n x.1, h n x.1⟩
