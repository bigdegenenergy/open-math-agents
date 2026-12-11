import OMAStatements.S_mo_212920

open OMA.S_mo_212920 unitInterval

namespace OMA.P_mo_212920

lemma delay_zero : delay 0 = 0 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (0 : ℝ) - 1) = 0
  exact Set.projIcc_of_le_left zero_le_one (by norm_num)

lemma delay_one : delay 1 = 1 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) = 1
  exact Set.projIcc_of_right_le zero_le_one (by norm_num)

noncomputable def tailParam : C(I × I, I) where
  toFun x := Set.projIcc 0 1 zero_le_one
    ((x.1 : ℝ) + (1 - (x.1 : ℝ)) * (x.2 : ℝ))
  continuous_toFun := by fun_prop

lemma tail_zero (t : I) : tailParam (t, 0) = t := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    ((t : ℝ) + (1 - (t : ℝ)) * 0) = t
  simp [Set.projIcc_of_mem zero_le_one t.property]

lemma tail_one (t : I) : tailParam (t, 1) = 1 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    ((t : ℝ) + (1 - (t : ℝ)) * 1) = 1
  exact Set.projIcc_of_right_le zero_le_one (by linarith)

lemma zero_tail (s : I) : tailParam (0, s) = s := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    (0 + (1 - 0) * (s : ℝ)) = s
  simp [Set.projIcc_of_mem zero_le_one s.property]

lemma one_tail (s : I) : tailParam (1, s) = 1 := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one
    (1 + (1 - 1) * (s : ℝ)) = 1
  exact Set.projIcc_of_right_le zero_le_one (by norm_num)

end OMA.P_mo_212920

open OMA.P_mo_212920

theorem OMA.solution : type_of% @OMA.S_mo_212920.main := by
  intro E A B _ _ _ p f hp
  let g : C(PathPullback p f, E) :=
    ⟨fun z => z.val.1, by fun_prop⟩
  let H : C(I × PathPullback p f, B) :=
    ⟨fun x => x.2.val.2.2 x.1, by fun_prop⟩
  obtain ⟨L, hL0, hL⟩ := hp (PathPullback p f) g H (fun z => z.property.1)
  have hproj (t : I) (z : PathPullback p f) :
      p (L (t,z)) = z.val.2.2 (delay t) := hL t z
  have h1 (z : PathPullback p f) : p (L (1,z)) = f z.val.2.1 := by
    rw [hproj, delay_one, z.property.2]
  let r : C(PathPullback p f, StrictPullback p f) :=
    ⟨fun z => ⟨(L (1,z), z.val.2.1), h1 z⟩, by fun_prop⟩
  refine ⟨r, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    have hs (t : I) (z : StrictPullback p f) :
        p (L (t,comparison p f z)) = f z.val.2 := by
      rw [hproj]
      exact z.property
    refine ⟨{
      toFun := fun x => ⟨(L (x.1,comparison p f x.2), x.2.val.2), hs x.1 x.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      apply Subtype.ext
      change (L (0,comparison p f z), z.val.2) = z.val
      rw [hL0]
      rfl
    · intro z
      rfl
  · apply ContinuousMap.Homotopic.symm
    let K : C((I × PathPullback p f) × I, B) :=
      ⟨fun x => x.1.2.val.2.2 (tailParam (delay x.1.1,x.2)), by fun_prop⟩
    have hk (t : I) (z : PathPullback p f) (s : I) :
        K.curry (t,z) s = z.val.2.2 (tailParam (delay t,s)) := rfl
    have hb (t : I) (z : PathPullback p f) :
        K.curry (t,z) 0 = p (L (t,z)) ∧ K.curry (t,z) 1 = f z.val.2.1 := by
      constructor
      · rw [hk, tail_zero, hproj]
      · rw [hk, tail_one, z.property.2]
    refine ⟨{
      toFun := fun x => ⟨(L x, x.2.val.2.1, K.curry x), hb x.1 x.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      apply Subtype.ext
      change (L (0,z), z.val.2.1, K.curry (0,z)) = z.val
      rw [hL0]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · ext s
          rw [hk, delay_zero, zero_tail]
    · intro z
      apply Subtype.ext
      change (L (1,z), z.val.2.1, K.curry (1,z)) =
        (L (1,z), z.val.2.1, ContinuousMap.const I (p (L (1,z))))
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · ext s
          rw [hk, delay_one, one_tail, ContinuousMap.const_apply, h1, z.property.2]
